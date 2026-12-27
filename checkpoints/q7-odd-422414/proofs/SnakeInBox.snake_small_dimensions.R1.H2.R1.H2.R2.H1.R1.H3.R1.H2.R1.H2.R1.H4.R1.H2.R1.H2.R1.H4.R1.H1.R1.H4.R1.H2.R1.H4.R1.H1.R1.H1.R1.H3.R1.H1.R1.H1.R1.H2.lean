import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 105562780467216) (lf 141838208024582) (lf 141838208024582)) (lf 15637749897) (lf 127008023109831) (lf 1630361895557480490)) (node (node (lf 43433863536651) (lf 117660629778496) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446953) (lf 113813011087502) (lf 16712114389)) (node (lf 118209782145159) (lf 31339772796967) (lf 53332287348821) (lf 3326245)) (node (lf 1318945) (lf 35738221912093) (lf 106390194929471084095537232) (lf 3211609))) (node (node (node (lf 11208351879) (lf 128653061865496) (lf 11208351879) (lf 11208351879)) (lf 129204227498123) (lf 15638012041) (lf 132507057873069)) (node (node (lf 44533509398543) (lf 126458467762266) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607913) (lf 63228026216531) (lf 16712106168)) (node (lf 828750302635278484) (lf 35737953558581) (lf 51133398212635) (lf 3277107)) (node (lf 123705863938193) (lf 12684992669) (lf 16242229475) (lf 3424615))) (node (node (node (lf 2885804043) (lf 1523770) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 120410282221707) (lf 13577380161132188794928)) (node (lf 82814444134824463330082835) (lf 11289920813158069854226) (lf 1089990970954121427) (lf 8657969217)) (node (lf 120407060603019) (lf 101717107875993) (lf 53332555816989) (lf 3277117)) (node (lf 30239724216359) (lf 11806492703664571285536) (lf 127558852591782) (lf 3482023))) (node (node (node (lf 15944059559947) (lf 113261912113206) (lf 15944059559947) (lf 15944059559947)) (lf 1360112928808026126) (lf 7315628109) (lf 134706483585203)) (node (lf 117108525703317) (lf 4094074931) (lf 1098999269653364884) (lf 3244303)) (node (lf 85837127663781805736280084) (lf 1414163272303001642) (lf 123709890863261) (lf 3211591)) (node (lf 1035927981128999046) (lf 1630279) (lf 136904835915977) (lf 3187075)))) (node (node (node (node (lf 9799024774) (lf 128652524994576) (lf 9799024774) (lf 9799024774)) (lf 58827026571307) (lf 963883583378350214) (lf 129207851638955)) (node (node (lf 113809185431691) (lf 128655746220096) (lf 113809185431691) (lf 113809185431691)) (lf 97318524526737) (lf 62127843434569) (lf 2039929)) (node (lf 1253401) (lf 1396146674501828646) (lf 66526426882121) (lf 3162411)) (node (lf 35736342732817) (lf 12953559227) (lf 1843420) (lf 3490139))) (node (node (node (lf 13356032135) (lf 1277980) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430763) (lf 58829174317131) (lf 16175177933)) (node (node (lf 97317584773263) (lf 126458870415456) (lf 97317584773263) (lf 97317584773263)) (lf 8855301943827497320616) (lf 12470512451469814947858) (lf 16443482301)) (node (lf 1269787) (lf 66524816023607) (lf 12765570287405265141786) (lf 3424567)) (node (lf 123708011454617) (lf 1581231) (lf 57731273482279) (lf 3309929))) (node (node (node (lf 5033517067) (lf 1785946) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 129206509461643) (lf 132506990739632)) (node (lf 10403111059) (lf 133603213615283) (lf 1744981) (lf 3195139)) (node (lf 981870491076804746) (lf 136902151184565) (lf 123709890978005) (lf 3440961)) (node (lf 56628540203047) (lf 12953526449) (lf 62129454243913) (lf 3424627))) (node (node (node (lf 112709673787531) (lf 128655075131446) (lf 112709673787531) (lf 112709673787531)) (lf 11745452175) (lf 14832738445) (lf 134156727763122)) (node (lf 30238247673875) (lf 7852236853) (lf 48934106488855) (lf 3162391)) (node (lf 121506572230805) (lf 12685107355) (lf 8265136760400524181660) (lf 3359055)) (node (lf 3825606697) (lf 47834057990151) (lf 136905372803241) (lf 3383707)))) (node (node (node (node (lf 4764852231) (lf 1245208) (lf 4764852231) (lf 4764852231)) (lf 58827026554891) (lf 5436416071) (lf 129207784521898)) (node (node (lf 113811198697611) (lf 119860592590926) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849705) (lf 62128917192781) (lf 66527500640313)) (node (lf 84628054252200188107210772) (lf 12416639155) (lf 66526963769417) (lf 3408175)) (node (lf 53328528744465) (lf 12685107373) (lf 15101296800) (lf 3375457))) (node (node (node (lf 110511187370119) (lf 123155772080156) (lf 110511187370119) (lf 110511187370119)) (lf 3288703019) (lf 58829174300683) (lf 1974385)) (node (node (lf 792721505079378060) (lf 128658296356966) (lf 792721505079378060) (lf 792721505079378060)) (lf 1466419) (lf 118211795902611) (lf 16376365244)) (node (lf 50031738724379) (lf 66524816023605) (lf 990912328639266970) (lf 3211577)) (node (lf 368681) (lf 105565600006318) (lf 1612345848116297766) (lf 3539307))) (node (node (node (lf 13624254603) (lf 1966192) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 1053962173263995018) (lf 1990771)) (node (lf 14161240211) (lf 133603213598867) (lf 6241853525) (lf 3293443)) (node (lf 1286173) (lf 136902151184537) (lf 14832853205) (lf 3547567)) (node (lf 127005338443943) (lf 106115288670369) (lf 66528037642313) (lf 3309941))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 12322848423588720623686) (lf 66528306159669)) (node (lf 10256632912558071889926) (lf 16443154611) (lf 12617996332616565440534) (lf 3391773)) (node (lf 121508719730837) (lf 846779546229620890) (lf 6376087639) (lf 3162451)) (node (lf 12416524455) (lf 12027736546106405347334) (lf 1117020816129196200) (lf 3506559)))) (node (node (node (node (lf 9597689991) (lf 113259898847256) (lf 9597689991) (lf 9597689991)) (lf 10994736881380184383498) (lf 7047094345) (lf 1639370194860736556)) (node (node (lf 927837190414786694) (lf 131955220676686) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766673) (lf 50033618231379) (lf 13872528070709319761976)) (node (lf 101715094462601) (lf 12282388631) (lf 103972048106303450790821912) (lf 3522863)) (node (lf 88521223381137) (lf 106115557073053) (lf 194621209362531) (lf 3162467))) (node (node (node (lf 900812294115631238) (lf 133051376877596) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 120410416455883) (lf 62129722499121)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 133605361377491) (lf 8658034801)) (node (lf 10404368996933625331722) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3473723)) (node (lf 1482921) (lf 35738221944865) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 11476885643) (lf 131953073193006) (lf 11476885643) (lf 11476885643)) (lf 25841409253391) (lf 7315497035) (lf 1666395641519685682)) (node (lf 46731190542357) (lf 1089973376486105234) (lf 16443416787) (lf 3482023)) (node (lf 51131384569883) (lf 1531963) (lf 14832853149) (lf 3260741)) (node (lf 127005338427527) (lf 1679561) (lf 13282196226605859799080) (lf 3424633))) (node (node (node (lf 1171471) (lf 131953878499386) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 13893189830) (lf 136905641320661)) (node (lf 100615582834823) (lf 16443220149) (lf 14430126230) (lf 3195173)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 53332555800657) (lf 3424599)) (node (lf 11879653513) (lf 113812943986823) (lf 59930564976683) (lf 1179664))))) (node (node (node (node (node (lf 1138823) (lf 113259361976336) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 118211393151111) (lf 130307900334283)) (node (node (lf 43433863536647) (lf 119859653066816) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446929) (lf 53331750412365) (lf 16712114357)) (node (lf 819738705199775878) (lf 31339772796951) (lf 53332287348809) (lf 3162407)) (node (lf 18143888220177) (lf 11658617006051033448476) (lf 106390194929471084095537184) (lf 3359067))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 129204361715851) (lf 127556839325832) (lf 15906726093)) (node (node (lf 82209907429036952849072140) (lf 128657491050586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030800529) (lf 50033618214931) (lf 16712007864)) (node (lf 828746454143238280) (lf 66524279136309) (lf 12765570287955625001034) (lf 3309875)) (node (lf 123708011454621) (lf 7084401006900703232156) (lf 16242262243) (lf 3457383))) (node (node (node (lf 5033287691) (lf 1572928) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 129206375243915) (lf 13577380161131920359472)) (node (lf 10134659219) (lf 11289920815357093109778) (lf 981902380739747986) (lf 8657838145)) (node (lf 120409073885339) (lf 136901614297257) (lf 53332555767837) (lf 3350935)) (node (lf 56628003282983) (lf 11806492703664302850080) (lf 127008761233574) (lf 3506545))) (node (node (node (lf 24740957921293) (lf 119858981978166) (lf 24740957921293) (lf 24740957921293)) (lf 11879702699) (lf 14832738507) (lf 133605898215603)) (node (lf 954862087250813074) (lf 7852171315) (lf 1761367) (lf 3490065)) (node (lf 85837127663781805736280076) (lf 1414163272303001626) (lf 15101304989) (lf 3342663)) (node (lf 3288670247) (lf 47834058006599) (lf 136904835915945) (lf 3219847)))) (node (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1035941177416278150) (lf 129758144512202)) (node (node (lf 96216999387271) (lf 131954281152576) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849709) (lf 62128917192783) (lf 66528306077753)) (node (lf 31338296188951) (lf 1396146674501828630) (lf 66526426882073) (lf 3244331)) (node (lf 53328528777233) (lf 103916399665309) (lf 15101296800) (lf 3539291))) (node (node (node (lf 13745036271623) (lf 105563585773596) (lf 13745036271623) (lf 13745036271623)) (lf 1053937981860438154) (lf 58829979623499) (lf 16175177901)) (node (node (lf 6493974569610265067656) (lf 128657893703776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855234388183685070992) (lf 12470512453668838203410) (lf 15906611389)) (node (lf 32437539397651) (lf 66524279136297) (lf 121510733439131) (lf 3473719)) (node (lf 123708011454609) (lf 1532087) (lf 57731273252903) (lf 3342697))) (node (node (node (lf 9597722763) (lf 1835104) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 129207314768011) (lf 16175169712)) (node (lf 12013723795) (lf 133602810945683) (lf 5973385299) (lf 3227907)) (node (lf 981886983818403986) (lf 136901614280857) (lf 123709890977997) (lf 3473729)) (node (lf 56628003266567) (lf 12953526433) (lf 62129454243881) (lf 3506547))) (node (node (node (lf 95118293049483) (lf 131953610063926) (lf 95118293049483) (lf 95118293049483)) (lf 792729753094504590) (lf 1062970472097464460) (lf 133605831098546)) (node (lf 47832447000599) (lf 12416622771) (lf 12617996333166656897094) (lf 3277079)) (node (lf 121506572230797) (lf 103916399648923) (lf 6510338139) (lf 3457359)) (node (lf 7046832169) (lf 56630151012359) (lf 132506789159081) (lf 3408255)))) (node (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 5973286983) (lf 1941613)) (node (node (lf 113811198697607) (lf 123159127523406) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783057) (lf 62128917192777) (lf 13872528070710125199448)) (node (lf 84122774184073) (lf 101717107957927) (lf 53332287234073) (lf 3440943)) (node (lf 53330676293657) (lf 12685107357) (lf 1859683) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 58829979607051) (lf 70926084186217)) (node (node (lf 792721505079378056) (lf 131956831289446) (lf 792721505079378056) (lf 792721505079378056)) (lf 32439284441139) (lf 133605361361107) (lf 15839494332)) (node (lf 50031738707987) (lf 35737953443865) (lf 120960977617050) (lf 3359035)) (node (lf 434217) (lf 1581121) (lf 1612345848116068390) (lf 3178861))) (node (node (node (lf 10403045515) (lf 1982578) (lf 10403045515) (lf 10403045515)) (lf 26941189349415) (lf 1679437) (lf 63228563054643)) (node (lf 14161436819) (lf 837769598330101906) (lf 7852466261) (lf 3326211)) (node (lf 33537319477275) (lf 136901614182553) (lf 121510733455517) (lf 3178821)) (node (lf 100616656707719) (lf 869298094524989600) (lf 66528037642281) (lf 3342709))) (node (node (node (lf 112711552966797) (lf 123157785346106) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 12322848423588720623630) (lf 1675403390463148084)) (node (lf 10256777027746147745798) (lf 12685090997) (lf 118211661586583) (lf 3522845)) (node (lf 121508719730829) (lf 1548349) (lf 6376087631) (lf 3342675)) (node (lf 11342766217) (lf 12027736550504451858438) (lf 1117024664621220008) (lf 3539327)))) (node (node (node (node (lf 11208302727) (lf 119856968712216) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 7047159881) (lf 1639371844329504812)) (node (node (lf 927837190347636870) (lf 136353267253326) (lf 927837190347636870) (lf 927837190347636870)) (lf 132504104607917) (lf 63227757764691) (lf 136905641238713)) (node (lf 101715094446217) (lf 12282290327) (lf 1794139) (lf 3211569)) (node (lf 106113677893785) (lf 12953559213) (lf 194621209395299) (lf 3309923))) (node (node (node (lf 900812294652502150) (lf 136349911810076) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 129206509478091) (lf 62129454063665)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 63225878470707) (lf 120410953375891) (lf 8658034785)) (node (lf 102814874558611) (lf 101717107974297) (lf 1810525) (lf 3506491)) (node (lf 1482925) (lf 35737953509409) (lf 127558852821190) (lf 3375473))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 6241787981) (lf 1666395090623021106)) (node (lf 86321931657363) (lf 1089973376620322962) (lf 14295916693) (lf 3514795)) (node (lf 33537319477269) (lf 33539064487979) (lf 15101305045) (lf 3293509)) (node (lf 127005875298439) (lf 1745097) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 25839664226311) (lf 133053390143546) (lf 25839664226311) (lf 25839664226311)) (lf 62125695688721) (lf 113813011087502) (lf 136905641320629)) (node (lf 118207768879239) (lf 16443154581) (lf 118211594469526) (lf 3227941)) (node (lf 8117414157133615939724) (lf 33539064504349) (lf 53332555800609) (lf 3473751)) (node (lf 15637815465) (lf 127008023060679) (lf 1630362445917470794) (lf 95667175669776))))) (node (node (node (node (node (lf 1204359) (lf 119856431841296) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 127007486173319) (lf 130307900334251)) (node (node (lf 9961593089371192508422) (lf 123158187999296) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 91882494649641645356941328) (lf 62127843434573) (lf 16443416757)) (node (lf 963853893275631750) (lf 31339772698647) (lf 66526963769431) (lf 3211559)) (node (lf 35736342732825) (lf 11658630518499183001628) (lf 106390194929471084095471648) (lf 3391835))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 1663051) (lf 15906726061)) (node (node (lf 82209907429036952849072136) (lf 131956025983066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607889) (lf 63227757748243) (lf 136905574121656)) (node (lf 828750302635278472) (lf 35737953558569) (lf 12765570287955625000986) (lf 3359031)) (node (lf 106113677861009) (lf 1581243) (lf 1892455) (lf 3506535))) (node (node (node (lf 2885902347) (lf 1687630) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 129207314800843) (lf 132507057856689)) (node (lf 10403094675) (lf 133602945179827) (lf 1089988771796639890) (lf 3162371)) (node (lf 120409073868939) (lf 136901614297241) (lf 53332555702301) (lf 3375425)) (node (lf 56628540153895) (lf 12953559225) (lf 1908841) (lf 3539313))) (node (node (node (lf 42333143965709) (lf 123157516910646) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 15906480331) (lf 134156727894226)) (node (lf 954862087519248530) (lf 4094107701) (lf 48934106587207) (lf 3522833)) (node (lf 121506840682651) (lf 1414163272302936090) (lf 14832803997) (lf 3162443)) (node (lf 3825541159) (lf 56630151028807) (lf 128108608430249) (lf 3416479)))) (node (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 1035945575462789254) (lf 129758144512170)) (node (node (lf 113809185431687) (lf 133053792796736) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783081) (lf 53331750412305) (lf 66528305946681)) (node (lf 48932092846103) (lf 1396146674501730326) (lf 66526963769429) (lf 3309867)) (node (lf 53330676293661) (lf 12685107381) (lf 15101296800) (lf 3244381))) (node (node (node (lf 84122371432583) (lf 113260167282716) (lf 84122371432583) (lf 84122371432583)) (lf 1053944578930204810) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 720655664502898824) (lf 131956428636256) (lf 720655664502898824) (lf 720655664502898824)) (lf 8855301943827497320592) (lf 120410953392339) (lf 16376496348)) (node (lf 50029725442067) (lf 66524279136281) (lf 121510733373595) (lf 3506487)) (node (lf 864779649611399312) (lf 1532079) (lf 56631493189671) (lf 3391851))) (node (node (node (lf 10403029131) (lf 1884262) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 981897982156300426) (lf 16175136944)) (node (lf 14161207443) (lf 133603213631667) (lf 6241820755) (lf 3260675)) (node (lf 981886983818403978) (lf 106115288604825) (lf 15101305051) (lf 3506497)) (node (lf 10847144907794660253702) (lf 12953460897) (lf 66527500755017) (lf 3539315))) (node (node (node (lf 112710479093899) (lf 136351656640566) (lf 112710479093899) (lf 112710479093899)) (lf 1450033) (lf 1695823) (lf 2007157)) (node (lf 47832446984211) (lf 12685058227) (lf 12617996333166656897046) (lf 3490073)) (node (lf 103914386137229) (lf 12550824107) (lf 6510338135) (lf 3490127)) (node (lf 7046897705) (lf 56630687883271) (lf 136904835670185) (lf 3441023)))) (node (node (node (node (lf 4764917767) (lf 102264782405656) (lf 4764917767) (lf 4764917767)) (lf 10994520702001000833034) (lf 7047028807) (lf 62129722712141)) (node (node (lf 783705509597364358) (lf 126457662455886) (lf 783705509597364358) (lf 783705509597364358)) (lf 132504104607919) (lf 62128917192721) (lf 13872528070710125199416)) (node (lf 101715094462613) (lf 101717107957911) (lf 66526963769369) (lf 3457327)) (node (lf 53330676293649) (lf 106115557138589) (lf 63229100089443) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 128653330300956) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 12175328513094859710474) (lf 62129722695761)) (node (node (lf 792721505079361672) (lf 136354877866086) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225610018867) (lf 120410819158163) (lf 134156258083004)) (node (lf 50031738707979) (lf 66524816023593) (lf 120960977551514) (lf 3391803)) (node (lf 160532187676712) (lf 35738222010417) (lf 1612345298024710182) (lf 3244397))) (node (node (node (lf 11476787339) (lf 2031736) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 5436448843) (lf 1666395641519816786)) (node (lf 7748434236364146507923) (lf 1089973376620331187) (lf 7852499029) (lf 3350935)) (node (lf 51129505521691) (lf 7084382990303170461848) (lf 14832853197) (lf 3195205)) (node (lf 127005875314855) (lf 630857) (lf 13282160193960348811304) (lf 3252619))) (node (node (node (lf 918828891648401546) (lf 126456320278586) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688745) (lf 12322848423588720590862) (lf 1675405039931916340)) (node (lf 100615582834835) (lf 12416622741) (lf 14430126278) (lf 3293473)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 6376054863) (lf 3359063)) (node (lf 15637749927) (lf 118211393167559) (lf 1925227) (lf 83572547584016)))) (node (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 15638012103) (lf 16175177963)) (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 63228026200147) (lf 16712106216)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 51133398278219) (lf 3309873)) (node (lf 123705863938201) (lf 12953559197) (lf 133606435250403) (lf 3342691))) (node (node (node (lf 1138699) (lf 1425454) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 113813212455051) (lf 13577380161132188991568)) (node (lf 5570224147) (lf 63225610002451) (lf 133605092909203) (lf 8658034753)) (node (lf 120407060603027) (lf 136901614297269) (lf 53332555817045) (lf 3522875)) (node (lf 12081004712) (lf 11806492703664571351088) (lf 127558852821158) (lf 3441009))) (node (node (node (lf 13624500363) (lf 102266795671606) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 7315529805) (lf 134706483716307)) (node (lf 117108257235091) (lf 1482805) (lf 16443482325) (lf 3547567)) (node (lf 51131384602653) (lf 33539064422427) (lf 123709890928797) (lf 3342661)) (node (lf 819750800968704134) (lf 1745101) (lf 132506789404873) (lf 3506553))) (node (node (node (lf 43431850270727) (lf 136351925076026) (lf 43431850270727) (lf 43431850270727)) (lf 62126769446957) (lf 13893189774) (lf 16443662549)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 14430027926) (lf 3260709)) (node (lf 8117414155484147122316) (lf 33539064438813) (lf 53332555735073) (lf 3490135)) (node (lf 12416524425) (lf 118210990497927) (lf 1630362445917470762) (lf 100065222246416))))) (node (node (node (node (node (lf 1204363) (lf 123154966773776) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 127008023044231) (lf 130307900137643)) (node (node (lf 96216999387275) (lf 126456722931776) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783085) (lf 53331750412361) (lf 1117027414004367540)) (node (lf 963870385950048390) (lf 30239992635415) (lf 53332287348761) (lf 3309863)) (node (lf 53328528777241) (lf 106115557187741) (lf 106390194929471083827036192) (lf 3473755))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 837765199746654346) (lf 50033081294923) (lf 130307900154029)) (node (node (lf 97316511015053) (lf 136354072559706) (lf 97316511015053) (lf 97316511015053)) (lf 7084346957107568115856) (lf 63228026183699) (lf 16443613405)) (node (lf 828750302635262088) (lf 35737953558553) (lf 12765570287955624935450) (lf 3408183)) (node (lf 123705863905425) (lf 1581239) (lf 57731273482311) (lf 3211625))) (node (node (node (lf 5033385995) (lf 1753174) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 120410416439435) (lf 16175169768)) (node (lf 14161191059) (lf 102816485367955) (lf 1089990970819895442) (lf 3187075)) (node (lf 837755303000948874) (lf 106115288703129) (lf 12839352759550854397980) (lf 3408193)) (node (lf 30239724199943) (lf 12953559201) (lf 66528037642343) (lf 3391859))) (node (node (node (lf 86321394720907) (lf 126456051843126) (lf 86321394720907) (lf 86321394720907)) (lf 97318524477583) (lf 15906611405) (lf 134156727894194)) (node (lf 1237015) (lf 7852204085) (lf 48934106587159) (lf 3490067)) (node (lf 103914386186389) (lf 1414162721943142426) (lf 14832738461) (lf 3342667)) (node (lf 7046766631) (lf 56630687948871) (lf 136905372803273) (lf 3359103)))) (node (node (node (node (lf 2617368583) (lf 85772107743256) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 1646665) (lf 129758144315562)) (node (node (lf 113811198713999) (lf 136352327729216) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 62127843434513) (lf 70926621024313)) (node (lf 48932092846089) (lf 1396146124410372118) (lf 66526426865689) (lf 3359023)) (node (lf 35736342700049) (lf 103916399599773) (lf 1843360) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 119857237147676) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 50033081278475) (lf 1080994218401956012)) (node (node (lf 792713258540826760) (lf 136354475212896) (lf 792713258540826760) (lf 792713258540826760)) (lf 8855301943827497287824) (lf 133605092925651) (lf 16376496316)) (node (lf 32437539397643) (lf 35737953542169) (lf 120960977617098) (lf 3522871)) (node (lf 1008911880453062800) (lf 1499311) (lf 1612345848116297798) (lf 3457387))) (node (node (node (lf 11476770955) (lf 1917034) (lf 11476770955) (lf 11476770955)) (lf 8707709976289488486540) (lf 1053955576194228362) (lf 132506990739632)) (node (lf 12013756563) (lf 133602945163411) (lf 7852433491) (lf 3285391)) (node (lf 981886983751221386) (lf 136902151184553) (lf 123709890977949) (lf 3522881)) (node (lf 10847144912192706764806) (lf 106115557171361) (lf 66527500754985) (lf 3277173))) (node (node (node (lf 95118293082253) (lf 105565599039546) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 44535523139655) (lf 66528306159701)) (node (lf 47832446984199) (lf 12148170901) (lf 12617996333166656798742) (lf 3244315)) (node (lf 121506572181645) (lf 12550824091) (lf 6510338127) (lf 3539279)) (node (lf 11879653543) (lf 12027664488512367419398) (lf 1080992019110232232) (lf 3473791)))) (node (node (node (node (lf 4765048839) (lf 105563317338136) (lf 4765048839) (lf 4765048839)) (lf 10994736874783114616842) (lf 5973352521) (lf 62129722712109)) (node (node (lf 927837190414786698) (lf 128656685744206) (lf 927837190414786698) (lf 927837190414786698)) (lf 132503030849681) (lf 1728595) (lf 13872528070710125068344)) (node (lf 101715631349911) (lf 12416639143) (lf 103971162662587912732344344) (lf 3506479)) (node (lf 10625612834976674545680) (lf 12953559221) (lf 194620672491619) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 131951865233436) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 12175328519691929477130) (lf 62129722695729)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 63225475784723) (lf 133604958691475) (lf 25636634718)) (node (lf 10404224881745549475850) (lf 66524816023577) (lf 990912328639266970) (lf 3440955)) (node (lf 1417385) (lf 35738222010401) (lf 128108608643271) (lf 3342701))) (node (node (node (lf 13624270987) (lf 105564793733166) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 6241755211) (lf 1666395641519816754)) (node (lf 15944596496403) (lf 1089971177462849682) (lf 14832804051) (lf 3449251)) (node (lf 51129237069845) (lf 9150449853405433594024) (lf 121510733389981) (lf 3227973)) (node (lf 127004935774343) (lf 178126521466952) (lf 13282196222757367775272) (lf 3375481))) (node (node (node (lf 918828892453707914) (lf 128655343566906) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622097) (lf 12322848423038629232654) (lf 16712114419)) (node (lf 118207768879251) (lf 16443187381) (lf 118211594469526) (lf 3178789)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 1843297) (lf 3408215)) (node (lf 12416589993) (lf 127007486189767) (lf 59930565173291) (lf 85771570872336)))) (node (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 129205167038635) (lf 13490512009) (lf 132507057873101)) (node (node (lf 26940249612303) (lf 123159932829786) (lf 26940249612303) (lf 26940249612303)) (lf 106114751733905) (lf 63227623530515) (lf 136905574121656)) (node (lf 720660063086346376) (lf 1515577) (lf 51133398278171) (lf 3162419)) (node (lf 106113677893777) (lf 12685058205) (lf 15705358563) (lf 3359079))) (node (node (node (lf 1812062219) (lf 1490998) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 129207314784459) (lf 13577380161132188991536)) (node (lf 3422773267) (lf 63225878437907) (lf 133605361344659) (lf 8657969249)) (node (lf 102814874558603) (lf 136902151184567) (lf 53332555817037) (lf 3244349)) (node (lf 1368103) (lf 11806492703664571351072) (lf 1044962122311188646) (lf 3457393))) (node (node (node (lf 7453250302387237781643) (lf 105565330604086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899384334) (lf 5436448781) (lf 134706483716275)) (node (lf 99516339658901) (lf 3825639475) (lf 14832803989) (lf 3383707)) (node (lf 51131384569877) (lf 32439015923739) (lf 15101305037) (lf 3162439)) (node (lf 1035923583082487942) (lf 14228750536) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 43433863553039) (lf 113262583201856) (lf 43433863553039) (lf 43433863553039)) (lf 35737416572945) (lf 13893157006) (lf 16443662517)) (node (lf 118209782145171) (lf 1499191) (lf 118211594469526) (lf 3309861)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 53332287299617) (lf 3539287)) (node (lf 15637881001) (lf 127007083520135) (lf 1630362445917274154) (lf 102264245534736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215a45ec4b909e9 0x200242bc27b0506 0x1fee42b87fb04f2 0x215e245856f08e1) (w 0x1e7a45fc0fb0011 0x1f6c389479f8fd2 0x22ba461c7a11183 0x1d12462c8a90b8e)) (q (w 0x145441148c78fd2 0x11f2464c8bb115a 0x1b743a748cb811e 0x215428a88108e9f) (w 0x233e3ed87d8919b 0xf0c34a88d18e92 0x23562ce85ba91a7 0x1c3a46bc4bd0011))) (q (q (w 0x1f6c3c948d98fd2 0x236e2c387d98fb2 0x1ada46ec5c70d25 0x1f5a36fc6df0fce) (w 0x1fa43c848df8fd2 0x238e3f487e691c3 0x161c472c6b70f22 0x23a63cf87d691cf)) (q (w 0x1fe2399c7e90e65 0x1bfa475c851092a 0xf5c0da875b0f1e 0x1e8e36c87a291db) (w 0x238c3eb48ef8b6a 0x23c646e86b711c7 0x1c92387c8c70e1d 0x111429748df91be)))) (q (q (q (w 0x23d60fa85f291e7 0x1eea47bc01f08fd 0x23ee3f388f98fd2 0x18643ab87d50f69) (w 0x1e5c37148fd87ae 0x23fe0e4825a8dc7 0x1ada480c2790785 0x3ec27e49038fe2)) (q (w 0x212c2b58848920b 0x2426107825c920f 0x243641e890b9082 0xf0c2c386910c85) (w 0x1a463a287910f76 0x1c7a487c2d10011 0x6d416086f70fc2 0x244619483088e3f))) (q (q (w 0x244e13a85d30c7d 0x1aba48ac2eb05a5 0x1d1248bc23f0486 0x187432349198e66) (w 0x247630e860e9237 0x6f248fc6770cd1 0xea441e4921868e 0x24961ce88429247)) (q (w 0x1d34493c7970f29 0x1dae3e0876a9253 0x24ae42586c31085 0x1c5c3b6c7970ed9) (w 0x1b5e36b8728925b 0x22497c5711091 0x24ce09e89318282 0x1e0a49ac13f0011))))) (q (q (q (q (w 0x24de3c887838fd2 0x1cd239dc6db0e75 0x1cec3c449398fca 0x24ee20084788e77) (w 0xf7a3f6c7ed0d6d 0x248249ec55f0ab6 0x10e429a4921869a 0x12fc004493f8aaa)) (q (w 0x162a4a1c44b1283 0x1b6438a49458a9a 0x534003814a928f 0x21142ba88468297) (w 0x1c963f48724829b 0x1d524a4c8df0619 0x145c1eb87810fc6 0x1de63ed87788a2f))) (q (q (w 0x1f5c3bac7e90ee9 0x1c543e087ee9297 0x253612f87158d6e 0xf7a38cc6dd0e31) (w 0x141442a494f8aaa 0x254e3ba879092a3 0x21944428329115d 0x1cc43f186f892ab)) (q (w 0x1e542c24731836a 0x1b3c39046db8db6 0xf5a161c6fd0586 0xd340de46cf8ea6) (w 0x6d436a87008e43 0x1c0633b86a08dab 0x13e24abc56d1095 0x19dc33349598976)))) (q (q (q (w 0x25762ce860c92b7 0x1e123f4c7e90ed1 0x1dde3bb895f8fca 0x258642186bd10a9) (w 0x1a724b1c3f508fd 0x1b0444749658cee 0x1aec42a49678d72 0x1afc45749699096)) (q (w 0x18a4325496b8d72 0x221435d888e92db 0x1b0c35e88ae92df 0x2304394496f92de) (w 0x11e402b80948e53 0x24bc42348c188fe 0x25c6223852e925f 0x1adc1e088c70fcd))) (q (q (w 0x20e41bc887a918f 0x25ce2e385b290f7 0x211a19cc7310671 0x1654427473192ae) (w 0x5da4bac85312af 0x12c427c49778aae 0x7bc0fa864c92f3 0x1fc63cb87f092f7)) (q (w 0x25ac45686bb1175 0x25f636c87be92d7 0x183a4bfc5dd0845 0x11fa4c0c23f0496) (w 0x9dc1e14983880a 0x1f263ed87c8930b 0xa9a4c3c4ad09ed 0x224004498983ee)))))) (q (q (q (q (q (w 0xf7a4c6c08d1317 0x1f94393498f895a 0x108a4c9c7c71323 0x1f5c34c499583fe) (w 0x266611e81bc932f 0x9824cdc1f70379 0x1f8436247298e52 0x6d400086f7133b)) (q (w 0x26861048211133f 0x1f1a4d1c66f0d2d 0x83c13049a58fca 0x97438783c0934f) (w 0x1b1c36280008e1f 0x1b1e013847e8d8b 0x237e18688df0d31 0x1cd44d4c7e50e21))) (q (q (w 0xc9c19488268e6b 0x21f4107885a9357 0x1b7636e873c90b7 0x184239ec1c90b69) (w 0x12024d6c05900b6 0x15c30849af888a 0xca41e149b180aa 0x125413d86429367)) (q (w 0x26de30e860c936b 0x1d2a3b4c8f90ed1 0x15bc42246d98db2 0x19b4356474b9096) (w 0x1b6636c87be91f3 0x1efe33683730d61 0x210a4dcc61d0d59 0x26f642a89bb8652)))) (q (q (q (w 0x14bc4a7c551129d 0x270607b84f6937f 0x1f1a4e1c5c50845 0x184c47c47c79352) (w 0x19b435848f98caa 0x1eba4e3c53b138b 0xbe435649c98f82 0xbe434349cb8d66)) (q (w 0xd8a4e6c6b30d5a 0x83c2ff49cf8576 0x274e3f287ac93a3 0x19b435749d58e4e) (w 0x276617682d293af 0x1aca4edc4d90989 0x1b741b049dd8c26 0x27862ee864693bf))) (q (q (w 0xc223d6c9a90f59 0x9b432649a98392 0x279626e86b293c7 0x1dc63a987e10ee1) (w 0x14e23b2c7e10ec9 0x1a0435849e7888a 0x216413b880a93d3 0x223a42cc25104f2)) (q (w 0xfdc23f49eb865a 0x27be1fa84fc93db 0x1e824f8c4b90a71 0xfd41ef47a18fb6) (w 0x152e2a583de8fb7 0x17c24f9c3f508f1 0x27d6323864b03f6 0xf7a3c2c9910f09))))) (q (q (q (q (w 0x15242a5499189ae 0xabc0db82ac8a93 0xabe47c85fa855b 0xd522a5c5c50d45) (w 0x7fc2f748f985d6 0x17fa4fbc69d0d42 0x251c12e49f99392 0x44ce875293f7)) (q (w 0xae44cf499d87ae 0xe640ba49fd8566 0x164c33349ff80d6 0x280e24a85869403) (w 0x13e23e1c7970f85 0x13743324a058972 0x28262228478940f 0x1a72505c54d0d61))) (q (q (w 0x7fc3504a0d8bda 0xb0c0da4a0f8d3a 0x11a623480ae8587 0x1a5a166c2cd0cd5) (w 0x160a471c6b711c6 0x257c3f548e591ca 0x284e35b85231423 0xaec29287850615)) (q (w 0x10bc4ce47858942 0x16c2274427884e 0x1a1a217c5330a5e 0x1a4a227c2f10cc2) (w 0x192250ac5c50cda 0x107c01d4a178542 0x176c3264a19803a 0x128c24c899c9437)))) (q (q (q (w 0x28762e2864c8947 0xf0c34c8a1f84da 0x1e5c4814a21866e 0x1f043c34a238f12) (w 0x10b430085230f5e 0x145446d86988f5f 0x6401d47c18b8e 0x13fa00cc0b50162)) (q (w 0x14c23e403b8802 0x24dc2c148db80b6 0x1d0c3b34a258a4a 0x1d9e00084350da6) (w 0x289e21d86230c15 0x18f23cac7c30f29 0x6f22e4c5c90926 0x18840de47c38c4a))) (q (q (w 0x28ae1a781bc9453 0x161a516c48b0c79 0x7bc0ef4a2f890e 0x1adc3f8877c9463) (w 0x1fae3f586b68fe3 0xf5a519c243044d 0xb408e475d8eba 0x28de0658102946b)) (q (w 0x160251cc1a90b1d 0x1df23f3c7e711c2 0x894487477d8f2e 0x238636e87f2844b) (w 0x1cba51dc6b706ce 0xc2c3f9872f8ea2 0x3ac1968a3d8d6e 0x13d401384f8947f))))))) (q (q (q (q (q (q (w 0x11f401184789483 0x290420584f49487 0x291e2458640948b 0x1ada524c2e70ce5) (w 0x1f843a948fb91f6 0x16ba3a9c3d70f32 0x1de42764a4b8b8e 0x7c43514a4d8f26)) (q (w 0x199a527c5e30b7a 0x7542de4a518622 0x1d5c1eb4a538bc6 0x29561a581bc8eaf) (w 0x16ec2de80290811 0x16ec47a85c294af 0x29662ed869c91eb 0x1ab252dc02108fd))) (q (q (w 0xf8427d4a5d8cee 0x1d6e3ad83d689f7 0x1a4a52fc23911f9 0x1f9c35b4a618fb2) (w 0x1dc63b883d68fcf 0x14e23c4c7970f11 0x238435b4a63828a 0x29962e285ae91c3)) (q (w 0x1132533c0e109c1 0x29a6306860b00ba 0x6f2470c8e106c5 0x28442924a6b8536) (w 0x17143244a118d6e 0x29be1f3847094db 0x22538c3e710ad 0x100427a4a738196)))) (q (q (q (w 0x29de2ed864694eb 0x1a8253cc3270785 0x1ae446e433f867e 0x25e607b897891bb) (w 0x244a4bfc3f712fd 0x1afc50149138d72 0x28962b58a249407 0x1a423e0c6bb0f81)) (q (w 0xebc41e46918d7a 0x1b46368800094f7 0x2369c6d30001 0x1b2c00046c98d92) (w 0x636680008d97 0x6d2060c6e70181 0x1be40da46cd8dee 0x1bde37d81b48dcf))) (q (q (w 0x6d237cc6fd0369 0x1d541eb41b58dfe 0xf5e3ac83d68df7 0x1ada37ec7f30d6d) (w 0x1f9437846b78fde 0x1bb63cb86ec8de3 0x1b92060c7970181 0x1d4437946e58ea2)) (q (w 0x1bfe3f087988de7 0x1ba23a8c7e10ebd 0x1f8438146e98fc2 0x1c263f087088e07) (w 0x1b9a364c7e30d91 0x1f8c37d46e78fc6 0x1b2e3ea86ca8df7 0x1d5a37bc7d50ded))))) (q (q (q (q (w 0x1ee400047558faa 0x1be63dc86f88003 0x1bd21ebc7b907ad 0x1e3c36846f58f1e) (w 0x1d5e3c7875a8da3 0x113a369c7430da5 0x15c43c2444f89b2 0x1d6623185888e87)) (q (w 0xb4a3adc3e108f1 0x10b4537475f83b6 0x1e3e18a89148f0b 0x6f23cbc01b03bd) (w 0xde41df4799848a 0x1f56233864a8f73 0x1f862e685cf11d9 0x6f23f1c6df0e89))) (q (q (w 0x110429a47e58542 0x1a5c4a584ec8fdf 0x1f9614d87e48fe7 0x27d2537c72f0615) (w 0x135c5034a7d8c52 0x199c26c866a940f 0x11e402b845094ff 0x92c3174a8188fe)) (q (w 0x19e452c4a838d62 0xfa41f1899c950b 0x2a2606984c2950f 0x1664545c6d30f39) (w 0x2a3e0d0858c951b 0x1a62548c7e30785 0x1714549c3c311a2 0x2a56325864704da)))) (q (q (q (w 0xac454bc4970cd1 0x28061588a009533 0x14ca54dc3cd0c99 0xefa54ec129092e) (w 0x3ac3f94a9f8e9e 0x28ae1a48a2a8fe7 0x1962550c7e3077d 0x13643584aa38562)) (q (w 0x2a9e1c986b0954b 0x1fca554c0eb09d9 0xf8c21347f3865a 0x1d5c3d443e387d2) (w 0x2aae30e8a688f53 0x2ab637387a70ba9 0x6f2557ca8b0b2d 0xbcc0de4ab1872a))) (q (q (w 0x2a0e54186ac9567 0x1a043564ab58d02 0xf0c36c8642956f 0xbe617c86b29573) (w 0x5fc0bd80c501c5 0x13fe01184fe81c7 0x12a255dc4630c15 0x10b429144a98ee2)) (q (w 0x284e2168a128ee3 0x1f9a1f9c01107e5 0x7b42ea47e78916 0x15942b383de8bab) (w 0x196a55fc6b3157b 0x12bc5334ac18b26 0x1b543db4a678cfa 0xa8c14e81bc9587)))))) (q (q (q (q (q (w 0x2b1e0c983be958b 0x13f427a80cd098d 0xfec2ee85ba9593 0x2b3620e86469597) (w 0xfce23983f308e1 0x11da567c2a50c99 0x2b461f484ef001a 0x1a62569c59d0c15)) (q (w 0x12bc3324a499492 0x29243494ad58cfa 0x2b5e07e84fc9493 0x199a56cc3fb0b81) (w 0x115c2384adb8cfe 0x343694add88b6 0x2b7e23a84710086 0x13bc05e84ab0ee6))) (q (q (w 0x175434b44ab89d6 0xe7c0de45d58d26 0x1d543c685468ee7 0x11c402184368a8f) (w 0x118452f443788ea 0x1e362e3863d0c86 0x17ea570c3e109f9 0xf4a571c46108ae)) (q (w 0x1b543d54ae5854a 0x2ba61fd84f495cf 0x80a575c14113e1 0x10742de42038066) (w 0x29342c14aed8b86 0x2b4c2318a68949b 0x101c27e4aef8b3a 0x2bce56684f495e3)))) (q (q (q (w 0x2bca57ac2b10615 0x19743574af38c3a 0x2be63a283c295ef 0x2bee07d80f70011) (w 0x29a257ec0db01a9 0x3442624af795ee 0x1c2614aff8a6a 0xf9c2754b01889a)) (q (w 0xf6c1fd8ac89607 0x2c1e24b8658960b 0x49409380c301c9 0x2c261c881bc8187) (w 0x2c2e47187bf077d 0x2c362ab855307bd 0x1c2e37b870b042d 0x10de21b87650d9d))) (q (q (w 0x192a36dc6db1205 0xa40ee4b0f854a 0x125c21282ae9623 0x16ea157c5330a6a) (w 0x13f2588c5bd1622 0xc7c3504b1387f6 0x1a8c18b8b10962b 0xf7a18bc5bd149e)) (q (w 0x17842dd4b178bce 0x2c6e4c88a449633 0x1aca57fcaff0a5d 0x6f258ec6251302) (w 0x188c1ef4b1f86a6 0x2c8e1a886a29643 0x1aca592c13d0a65 0x2ca63098b27873a))))) (q (q (q (q (w 0x1a0c595c38d0d61 0x1fb43e48654965b 0x2cc62e285ba965f 0x1aca599ca4f0379) (w 0x1a8a59ac6250742 0x18742f4864903ee 0x2ce60198124966f 0x1a0c0de4b3b86a6)) (q (w 0xe7c1d081bc967b 0x2c0e2508b02967f 0x1f243f64b418fe2 0x2d1650781bc9687) (w 0x1ac25a3c29d0c9d 0x11942974b498496 0x1d4c2cc4b4b88ce 0x2ac61cc8ab08ea7))) (q (q (w 0x2d3633d82c90cd1 0x15a25a7c06f0155 0x19dc52e86af0726 0x2d4e31586ae96a3) (w 0x2a263328a890ccd 0x2bfa5aac4010b75 0x10ec1ef4b578872 0x1d8c1ea83f096b3)) (q (w 0x11c05c86d30ece 0x13ac2918525002a 0x78c476476389da 0x100c47b84fc96b7) (w 0xf6c34089f696bb 0x1206044848096bf 0x10d636787650869 0x1aba3b2c68107bd)))) (q (q (q (w 0x141c5544b618c4a 0x2ad655a83de9553 0xf7a5abc3dd16ad 0x2c7a55bc94f156e) (w 0x2c3429a4b1f8696 0x13ac00a83f096c7 0x12843b14b6589da 0xf6c1fa8ac88ec7)) (q (w 0x2da602a847c96cf 0x2db62248b6b8c22 0x3525b7c3f708f1 0x1f642c14b7181ba) (w 0x5c3b083ee8fb3 0x1bea1f7c5b10df6 0xe5c0de4b738922 0xf6c2b44b758736))) (q (q (w 0x9f414086d496ef 0x173c0e285b096f3 0x2dee1ce86b08b9f 0x11f20a2c1450011) (w 0x12dc1ef4b7d884a 0x2e062e285c096ff 0x13e25c1c0cf0a65 0x11f25c2c4bd01fe)) (q (w 0x10ec23c4b878876 0x2e2e0fb864c9713 0x2e361ec83f51501 0x285a5c7c09508f9) (w 0x19b43344b918bbe 0x264623189909727 0x1e443ba87830ec5 0xac432d47638b06)))))))) (q (q (q (q (q (q (q (w 0x2e5e3ab87d0972b 0x2c92109c2130c01 0x10142e04b25897e 0x33453a4b9983b6) (w 0x161a5cdc40109fa 0x18a44e64a6194c2 0x18ac0de4b9d87ba 0x2e861a986a2973f)) (q (w 0xfdc58c4ba38bc6 0x2e960f781dc9633 0xf0a5d3c46508f1 0x1d142c386990c76) (w 0x1fb436f8927119e 0x1e543214ba99206 0x2eb61fc847e9757 0x13aa5d7c4a109d9))) (q (q (w 0x12f427a4bb18942 0x1cec1b24bb387ea 0x2ede1fa84f4976b 0x1a0c3504bb98972) (w 0x2ef61e586a29777 0x1aba5dfc67f0d61 0x1b741b24bc18cfe 0x2f16397830c9787)) (q (w 0x28aa3a1c0eb0e85 0xd3c3514bc78c56 0x2f2e2a685889793 0x14925e6c2490d5d) (w 0x3340044bcf8262 0x100c27e4bd1804a 0x2f5619b886c97a7 0x1c7a5ebc59d0c21)))) (q (q (q (w 0x1f6c27e4bd9817e 0x15842ae83de97b7 0xefa2b0c5890abb 0x27a2197c375065e) (w 0x9cc0da49e98aca 0x99c5d24bdd84de 0x150451242678042 0x2e9617686b0944b)) (q (w 0x2f7e29a80d10a5d 0x29225f0c2670b79 0x7e450c4a49972e 0x2a4a50cc0ad0162) (w 0x16ca549c2790b8e 0x5fa474c69911d2 0x625cbc17b018a 0x2f8e05a82010842))) (q (q (w 0x2f9612282490d65 0x23720f0c1f503c1 0x19ec33348dd919e 0x9143254be78592) (w 0x2fae46d800897d3 0x24fc5f6c3f707bd 0x11c422c863c97df 0x1eec3d2876d090a)) (q (w 0x7244914bf18f3e 0x2fd61d6883c97e7 0x13e25fbc18b1051 0x253c2994bf98192) (w 0x2ff60df825e97f7 0x1cc25ffc66b10a5 0x2fe40044c0189ea 0x2fe62998c010806))))) (q (q (q (q (w 0x225cdcb9b0011 0x20fa600c0910126 0x2d740044c038392 0x11e43a54c05888e) (w 0x19544c9830c980f 0x1a74351866d063e 0x253c46d85349327 0x301c20183f50012)) (q (w 0x241c39884bb0e96 0x1d2c39884bb180a 0x25c45fc4403920e 0x100c483874b0e62) (w 0x2fe45db894e97f3 0x100c483874b0e62 0x1cc6145864a8807 0x19943a5c2f105a5))) (q (q (w 0x12e433549078cd6 0x1994178866a97f3 0x8cc4cf4c058972 0x3014169866a980f) (w 0x7d40ee4c058972 0x267a604c5bb0b86 0x36c0904c0b838e 0x303e2c98600981b)) (q (w 0x182a608c73506c1 0x17fa519c6111466 0x170a609c25d0f5a 0x107c08f4c158802) (w 0x30661fd83de982f 0x267a60dc4011811 0x15a20e5c1cb0386 0x307635886af08ce)))) (q (q (q (w 0x196260fc27b0ffd 0x1c243664c218576 0x308e4d286588e13 0xc22612c71904b5) (w 0x9e453c4c278576 0x30a620085c094f3 0xc22615c41d09f9 0xd52616c7450e4a)) (q (w 0x1a8450782f3079e 0x30466088260879f 0x30be01080230b85 0x2fea618c4d70989) (w 0x2fea619c3df0966 0x2a961ed8551154a 0x114261ac3f71279 0x299434e4c3788c6))) (q (q (w 0x30e62ca88a294cb 0x267a61dc41d0819 0x582030c06100c6 0x195a031c12d01ae) (w 0x179c32340d78b2a 0x18941c886ae825b 0x283c48a82eb037a 0x199c33280d30d42)) (q (w 0x11943084c3d8cee 0x1fc3fc4c3f8c1a 0x212a621c8451883 0x9e44214c458916) (w 0x31262478642988f 0x18324d4c9a91079 0x9e443f46218c42 0x312e31e863f0916)))))) (q (q (q (q (q (w 0x210c626c18d1051 0x28b635f8a2c989f 0x1c324efc9df0df9 0x85610a8c518da2) (w 0x314e29584d7098d 0x1a5a62ac66710a5 0xc4c1ab47d98fb2 0x1022189c1f105d6)) (q (w 0x16742e1435795da 0x221c1f3888098af 0x316626b84c29103 0x47a4f2c9e50d0d) (w 0x2d243564c5b8062 0x3176227852b1693 0x183262fc62b0e61 0x318e10d8c618c4a))) (q (q (w 0x319624684951131 0x319e41d8515101d 0x1f060c884950f81 0x11c2634c61d0c91) (w 0x12f427c4c6b885a 0x31be1a481bc98db 0x18ba638c6770d5d 0x18be35786b108ce)) (q (w 0x31ce27c8a410205 0x22c63ac0870011 0x31e652e885298ef 0x163a63dc1410a69) (w 0x122c2c24c7d8302 0x32062e3863e98ff 0xa8c0de4c8384f2 0x321e01a811e990b)))) (q (q (q (w 0x178418b4c89834a 0x7c40f783d29917 0x323e3a886cc991b 0xbe630e82f91371) (w 0x51a648c62b17d1 0xe343574c9380b6 0x11545ad4c958d06 0x16142d885fb046e)) (q (w 0x1e8c4e483c3077e 0x1adc289874f0f22 0x1b0c47286fd0dbe 0xd2c4218811031a) (w 0x1a844ba831f0692 0x15dc20182dd17ce 0x167c34e85c5109e 0x15a42648a59109a))) (q (q (w 0x5442bb853b0a36 0x2d6c49e884a96b7 0x253c55e88491052 0x119c341864d0bce) (w 0x325430e8613165a 0x2d6e341869c965b 0x325459686450d39 0x7dc3524b2d8d06)) (q (w 0x17a4323864d0d4e 0x32562f48b8a8d4b 0x1a8a5a1cb430cad 0x6f45c5c5e91716) (w 0x2d0a596cb2d192f 0x20fc42682bb12ea 0x168c0f883430b7a 0x19b42f48b370d46))))) (q (q (q (q (w 0x2cb4420867710a6 0x1b0c5e488428687 0x15dc20185e90686 0x1a045074343941e) (w 0x212c35285889687 0x24f435843438686 0x105c28384a88d4b 0x160c15d845f01b2)) (q (w 0x18c0b181610b0a 0x1bc44938363179e 0x1d1c3a687330f06 0xde409883bf0e8a) (w 0x253c55e88491052 0x1b0c0c986b10a76 0x20fc35284031096 0xd2c19e88431022))) (q (q (w 0x1a0c18f82f30692 0x187435740638bce 0x2d6c03186a081b3 0x21041a181bd0d06) (w 0x19944294063965a 0xd0e1a7869e82c3 0x212220bc3f71501 0x25d4426445f885a)) (q (w 0x1a9621685268953 0x20f2378c1430a65 0x1420547478436 0x1ac2596c4c71592) (w 0x294461e4c99873e 0x6cc1604a518b3a 0x1b443838723039e 0xd841b2800f017e)))) (q (q (q (w 0x2364399825b04ba 0x6ce10783bd0e8a 0x1ccc12e803f06c9 0xef40d9874511b2) (w 0x83c2fe41b3841e 0xb4c0038a328583 0x8940de81d503a2 0x1674332866b0cf6)) (q (w 0x1fc63f884ea8e47 0x2cce2ce867b1665 0x34c004859d16d9 0x10142ce8b330cce) (w 0x2421d8b7e9667 0x2ccc121822115a6 0x22599c3f7080a 0x30fc22483df096e))) (q (q (w 0x10142ce8b330c22 0x178c2de4b3387ee 0x189c39181bd16ff 0xf7c61f843b15a6) (w 0x2ccc33286790cf6 0x189e1fb84050b3a 0x1c8e21d862315a5 0xd84414837302f9)) (q (w 0x1fac51d89390262 0x210430e88510d72 0x8141128059009e 0x242248ad30c22) (w 0x136c25b8849125e 0x29fc1588a070966 0x19f433242258b3a 0x1c8c1ef8225096f))))))) (q (q (q (q (q (q (w 0x10141fb862710aa 0x1022112c59d0802 0x744576862789f2 0x8942ce81bd044e) (w 0x1074313472380ba 0x1c8c0db821b1622 0x34c16582cf0196 0x189e112859d000a)) (q (w 0x177c35987990c95 0x6dc1d782268e47 0x19fc16987230be6 0x2bbc22683dd1512) (w 0xffc2038a570c0e 0x89402e86270012 0x12cc25b47238b3a 0x10fc3ccc3df096f))) (q (q (w 0x189c00483ff0e46 0xdb61b6805d0b3a 0x189e20480050985 0x189a391c40711ad) (w 0x29a2313c3df087e 0x189c1ec83ff1282 0xdb43358a7f0e46 0x8942ce860700ba)) (q (w 0x189e225800886db 0x97a391c9431601 0x31043fd8477125a 0x14416980af074a) (w 0x250621280071362 0x25042268b830011 0x7bc0ea81d1107a 0x18943538851037a)))) (q (q (q (w 0x199433582f10c3a 0x2bb40a681bf0e46 0xf6c1fd83ff083e 0x1834112884507c2) (w 0x1c8e2ce836d187e 0x16741b68c3f0f32 0xc56a84088f33 0x1c8c1ef8799089a)) (q (w 0x8942ce836d187e 0x2c842ce8ad486db 0x2922226c36d15a6 0x1f5c31e8489090a) (w 0x13ac3bd877512fa 0x136c09188110a16 0x199435c81ff092e 0x187433e88510be6))) (q (q (w 0x740138b210992 0x211c52b84090b8a 0x19444248573089a 0x89442283e10b3a) (w 0xdb4569861310aa 0x2b4c25b8b20889b 0x1136226859d06da 0x96c621826d015d)) (q (w 0x193442844b784c2 0x1fe46208475091e 0xb1456d4723815e 0x7bc0de8b110f33) (w 0x12dc38b876d0e46 0x26c4111804f107a 0x2b4c121884507c2 0x10741b68611040a))))) (q (q (q (q (w 0xfec112814d083e 0x16742268aed037e 0x33c3538536896f 0x14de25f86650cd6) (w 0x48c408850b0fe5 0x19ac24b8bd1018e 0x74441f8a3305a2 0x6f435c81f103aa)) (q (w 0x90c30e867f10a2 0x19b42ce861115a6 0x12dc00485371512 0x107c5768847029a) (w 0x11341ed83fb07fe 0x167442a836d15a6 0x245c4ae414d844a 0xb1452981bd0c4a))) (q (q (w 0x167433b8c3d0cce 0x8962c4840283e3 0x6f20a6c1f10299 0x88c1108c090f32) (w 0x16742e181f50006 0x89a110c14d11aa 0x34c164800903b2 0xdb633f86650cce)) (q (w 0x170c0fa8243037a 0x8840a688d50b3a 0x170c0dd836c87ff 0xdb6110814d0b3a) (w 0x3022226c75f0011 0x170c2268005059e 0x12de29d86b2889b 0x1ae448187890a46)))) (q (q (q (w 0xffc569842510a2 0x24bc42a8497047e 0x21243338677097a 0x86c226866b097e) (w 0xdb40de821f0442 0x23542ce85c303ea 0x28e44254537829a 0xca424a88111086)) (q (w 0x1eec34a8643065a 0x96c38988d9119e 0x2bc41f87f904f6 0x10840048c2f03b6) (w 0x21442f985370d72 0x19b433b88550c96 0x87c41e844d0cce 0x6f411e82410436))) (q (q (w 0x81411083ff06da 0x170c0fa81bf0b8a 0x86e0a688d50b3a 0x1b5428787d30ce5) (w 0x244c34c869504e2 0x1c944be87d70c7e 0x204419683090e56 0x94460480250246)) (q (w 0x20fc35c85c3037e 0x123c05787f88443 0x1eec31f863d04da 0x212442285730dbe) (w 0x250c4d8844900a2 0x88441e81d90012 0xac416282eb05de 0xb7433f86650cce)))))) (q (q (q (q (q (w 0x17cc0de86b90842 0x1874312885510a2 0x7d42e2865103e2 0x18440a688d50b86) (w 0x167410d860d0c26 0x7c62f083de83b3 0x170c0fa82cb0f85 0x86c306814d11aa)) (q (w 0x1f0a0ecc1d90b3a 0x18340ec86670cfe 0x23542e181f50436 0x53a0a6c59d029a) (w 0xc6c27e41d980b6 0x886222847c8437 0x2a42120c6a310a9 0xdb60c986c3064e))) (q (q (w 0xffe2ca88ef0d6d 0x1136282850b1039 0x11344138507115d 0x198406982d8889b) (w 0x125c335450f85e2 0x13d420e8a448a6f 0x1c4e07e88468cc3 0x199406583190e95)) (q (w 0xc6653f84af09f2 0x11f238bc14d10a5 0x1932391c3d908a2 0xeac420474b8bd2) (w 0x1f0e20f80388ebf 0x1fce3fc81951095 0x1eec29d89dd0c81 0x23be24586df0fce)))) (q (q (q (w 0x162a489c6230d65 0x37c09349178a9e 0x250e33682fc9283 0x2502342c68507bd) (w 0x10840934a538696 0x3446294a578be2 0x2c863f988429603 0x1e12599c571175d)) (q (w 0x15cc58147858ae6 0x2e0e35f8c7e9607 0x2b1a5d7c6b91905 0x15cc5a04ac78d86) (w 0x23c635c88f09683 0x2b423d7c5730f5d 0x1afc3f34ad18aea 0x310635f8c4a8fcf))) (q (q (w 0x2a52530c6bb14c1 0x1af45104a958d7a 0x1d8e2b587629443 0x262477c56f11dd) (w 0x172204bc0970006 0x159453340998d7e 0x299e2b68aa88b93 0x2e0a2b8c5711761)) (q (w 0x1b0453c4aa98ade 0x1f9e2b787e694f3 0x2a4a509c5731425 0x1ae43c64a938d82) (w 0x23be35f88ee8f1b 0x11d25c1c379118d 0x15b41f3848d00fe 0x13fe00f84fe8adb))))) (q (q (q (q (w 0x2ec60018005028d 0x23b2625c53b0a65 0x16542d84c538476 0xa42dc81e098ff) (w 0x320e1f385b283c3 0x20aa64dc40b09f9 0x2bb42f94c9d830e 0x6ac3fc45f38b7a)) (q (w 0x122c2478c9f9096 0x30cc4a787ee9943 0x328e26b85888fdf 0x89a652c0430da1) (w 0x329e306860b00ba 0x175a03ec07d0149 0x123c44945d795ce 0x158c3584ca9900e))) (q (q (w 0x32b62b888489957 0x17142e3869f10a9 0x32c61d186b0995f 0x11f21abc3570b85) (w 0x10b43004cb38892 0x32de315864a996b 0x204265cc4d909f1 0x18ac35947138e26)) (q (w 0x32f60cf88289977 0x32fe31589e516a5 0x1d02660c5951099 0xb2442947418df2) (w 0x331625c86649987 0x6f2663c4b91481 0x112c5314cc98066 0x332e5bc875c94c7)))) (q (q (q (w 0x1ac2666c9e50d5d 0x195a667c44f1602 0xe3458444a98952 0x334e07e881099a3) (w 0x27d266ac27b0ff1 0x125c6254cd78c26 0x33661f388449897 0x213a255c3e70955)) (q (w 0x1a8a0a6c853029a 0x237a66dc34f0bc6 0x237e196850b01d6 0x31ba66ec2bb0615) (w 0x1a821a1c69f0686 0x7244304c6f86aa 0x25b41ef4cdf912a 0x1a8c2f386a10d02))) (q (q (w 0x338414d806299c3 0x338e2ed8b1099c3 0x1f1e32b87c704b5 0xc225e3cbc719c1) (w 0x16540e482c113aa 0x133c3d449d58576 0x10540f585d908b2 0x16d4300865b0cae)) (q (w 0x83c4ea825b0b62 0x27243d189470b2a 0xc2439389a50e56 0x3382395c1c90576) (w 0x1a6c5a947a99456 0xa6c67086490d37 0x1ea65e387a90736 0x1b6a5e3c0e709f1))))))))) (q (q (q (q (q (q (q (q (w 0x13403a4ce18d76 0x239a672c17f02f2 0x4c44144ce78d76 0x33ae2b9884499d3) (w 0x24b612e892d08e5 0x33b630984250bfd 0x22d2612cc250df9 0x22f2677c86d0392)) (q (w 0x1046034cf1883a 0xf4a603c25f04b6 0x19b45004cf3863e 0x1e8434a89110b62) (w 0x2b6a500c8cf0dae 0x87c6304cf58592 0x33de13c83c098c3 0x85a67cc2b9061d))) (q (q (w 0x85e1b08363008a 0xc1a5833d0205 0x12846104cfb800e 0x33f633686a09843) (w 0x216642c87fb1115 0x242443481c91161 0x7dc154486984be 0x1b0435e88ba99ff)) (q (w 0x2b40fc82a89a03 0xca45484d038162 0x341606584f89523 0x2c3a683c3e708e9) (w 0x2ed42934b0f8c3a 0x2b1e19b8ac6976b 0x6f2684c0410431 0x97a144c289051e)))) (q (q (q (w 0x28ba147c25b1a12 0x7b42eb4a2f8a22 0x97400781ce8baf 0x4c0e641cf84b6) (w 0xcac19186d49a13 0x343609d80089a17 0x73a687c06702e9 0x16c2688c6cd0e06)) (q (w 0x2344c14d138392 0x23f623088fc9307 0x2f4268ac9c90bf9 0x11145214bd1888e) (w 0x3466223847c9a2f 0x7445bf4d1b8112 0x2f0e5e186fc96ff 0x183a68ec43b0c1d))) (q (q (w 0x27d268fc61f087e 0x1840514d21959a 0x28e1418c4880c3 0x348e3358a7f0985) (w 0x1a82692c3990e41 0x31a2693c67b0692 0x12446654c698bbe 0x34ae286875c9a53)) (q (w 0x2f3a696c91307bd 0x133c33a4d2f8a82 0x1c0e38186cc9a63 0x1932583c66d160d) (w 0x19dc3584d338bce 0x34de353869c9a6b 0x1b6a69cc37d0d99 0x10542ec4d3b8a82))))) (q (q (q (q (w 0xc2269ec5b10b6a 0x163a69fc32b0382 0x7044fe4d418356 0x350e103820d038e) (w 0x277a6a2c5110b01 0x166c2da49df841e 0x165a6a3c79d0022 0x196a6a4c6cd0dfe)) (q (w 0x165c698c6571a62 0x1b3436a86ff0fa6 0x35362ce8c3c9a97 0x6d42cb86710cad) (w 0x34c1694d4f8f36 0x354e33e86b09aa3 0x14626aac61d0c95 0x183a28cc6fb0f02))) (q (q (w 0x2c5a3c0c23d0492 0x18b6325864d0c5a 0x1aba58bc20f06c1 0x196a6abc2f705e6) (w 0x3d40044d598b2a 0x357601a81229ab7 0x357e1b9853b0d61 0x1a5434c84d30ce5)) (q (w 0x2b0e561861a9ac3 0x19326b1c4590c35 0x1f4c6984d658bba 0xafe0e586d5057e) (w 0x359e36586e10109 0x1a8a55fc9e1157d 0x18026b4c3450bc2 0x35ae2ca87eb13a6)))) (q (q (q (w 0x27426b6c5eb07bd 0x1cd41b249d1885a 0x250239ac20f1212 0x9dc4d94d6f8676) (w 0x35c633488529367 0xf0a6b9c5df0c99 0xe0a13fc32504fe 0xf9c39e43838e82)) (q (w 0x198e3318c3c8e83 0x35d61ef85ed0d45 0x1962316c29d0c59 0x108401c465999fa) (w 0x200c245880a9aef 0x178c2e0480398ca 0x319613688c69017 0x204a2f6c5ed07bd))) (q (q (w 0x205a409c9ab17aa 0x20424d5c9ab13d6 0x9e446349eb81d6 0x35e61a586a097ab) (w 0x19dc5444d7b8d06 0x34763118d1c9afb 0x2d126bfc27910a1 0x2d643054d818cee)) (q (w 0x23ee47d86429b07 0x2af41ef86290d65 0x25360e4894c9b0b 0xffa6adc0f91ab5) (w 0x1c3a6c3c1c907ce 0x32ea387c27700fe 0xca43fe4d898722 0xefc13b87fd901a)))))) (q (q (q (q (q (w 0x17ac3264d8b8782 0x291e13c8a469b1b 0x2aa26c7c44b0c1d 0x2aa23caca470f2a) (w 0x210a5d5c48b1756 0x24a44804d918786 0x150c3ae4d939552 0xdfc36a45438a8a)) (q (w 0x365e33b88529b2b 0x32ea6ccc70110a5 0x7bc3244cbb8742 0x20fc1948aa08c93) (w 0x176c3514d9b90aa 0x257c22a85269b3b 0x115629f87eb0db6 0x5226cfc06f02f5))) (q (q (w 0x31920a4c003000a 0xbc40de4c6586e6 0xc002814e9b43 0x369603881769b47) (w 0x367a6d3c6810d41 0x2e5c0ec4d9f8742 0x37c08e4b9788d6 0x37c1cf81789b53)) (q (w 0x216e42d88b89b57 0x31c259cc3411671 0x4826d6c6250742 0x9e45484daf81be) (w 0xa8c6b94db18d7a 0x36361518d8c9b67 0xc3a6dac2dd17b9 0x19c05647298e52)))) (q (q (q (w 0x2f563608bd49b6f 0x23825cbcb9702f5 0x1bbc09b4db98576 0x170442641378d96) (w 0x6340ca87f69b77 0x36f60e4884c8fef 0x121c6a24dbf8612 0xd2c33d86a09a8b)) (q (w 0x1fa43ba84aa9b83 0x320e0e48c829b87 0x1a626e2c9dd0bfd 0x371e36183290a0a) (w 0x372643083291135 0x372e1a985e30d3d 0x1aca6e6c0e10241 0x128432d4dcf8ab2))) (q (q (w 0x6345c14dd18576 0x1bc1274dd38d86 0x1e5e0f987969bab 0x226ebca7f10a5) (w 0x34c48a4dd980ce 0x1b426edc6650cce 0x28b26eec133026a 0xa12598c3e11662)) (q (w 0x188c6c14ddf8c6e 0x126c4ce4d8387be 0x378e2a0882a9bc3 0x31fa6f2c1fb1331) (w 0x2c0c4584de78392 0xe6c65f4897912e 0x22dc3d488b89163 0x37ae28288e29bd3))))) (q (q (q (q (w 0x37b60dd83970c5d 0x97c66accd510a1 0x24344274def8e32 0x21e410788b69be3) (w 0x2fde5fb87f89be7 0x21e2608c20f1821 0x122c4284879983e 0x34961a38d24983f)) (q (w 0x20cc6fac5950581 0x37e60c988109bef 0x61e40881871051 0x226a5c8c61d1721) (w 0x21f240cc8190a2a 0xcf45dd4dfb8a2a 0x37f61f085c0867b 0x2b4e5eb824315a5))) (q (q (w 0x204240acdfb1029 0x122c4644dfb8a0e 0x15dc2c185851032 0x1fe40c888109033) (w 0x67c14c83d29193 0x38062228a329bff 0x22c2524c4d51491 0x187465348b18376)) (q (w 0x38165b68a329c07 0x5fa703c48b11cd 0xe64035824f07a2 0xf46231805e849f) (w 0x5f26ffc3991bfd 0x93c02c839900d6 0x93e20084fc82fb 0x29d45828bd11275)))) (q (q (q (w 0x2f462f9840111ea 0x18ba4cbc6df132d 0xe6c5b04bcd979a 0x38262e3899696c3) (w 0xe6c31289e516c1 0x1a1e65c868693cb 0x35ca65cc4b910a5 0x124c5244e0b8542)) (q (w 0x239447887d70922 0x29262e386df19ce 0xf4a706c2490555 0x2cca707c19b1562) (w 0x26c0584e118efa 0x385613683d29c27 0x77a4dac5c71369 0x171c47d4e178052))) (q (q (w 0x38660e58c2491f7 0x16f2157c595055d 0xf4a70dc1d503f6 0x216270ec3870336) (w 0x15d4683485984a2 0x31ae2b98c6a9a0f 0x34ba051c6c10145 0x1ea4458456b8ad6)) (q (w 0x27960dd89e49163 0x28ba480c6c11201 0x1ae46404a2f8ade 0x34be35d8d449903) (w 0x32fa4dac6b91369 0x1b0c6c94cbf8376 0x361e2ba8d869a8b 0x28ba6c9c5751b85))))))) (q (q (q (q (q (q (w 0x15bc6974a2f8d76 0x15ce2b986a48adf 0x291a352c6bf1755 0x1af44d94a478d82) (w 0x2a4635e8a909367 0x12aa3cac6c10f29 0x4c451244ab8aea 0x20e46fb88348aeb)) (q (w 0x2eae26c86ac944b 0x1a12337c66f11d9 0x34be4a786b1173a 0x20426e1c5a70d25) (w 0x33644264df78a16 0x388632986009c3f 0x83c6f9827b1011 0x384670889029be7))) (q (q (w 0x2282711c48f1a0d 0x2372712c8330262 0x2fdc42548dd8a0a 0x1a5408786929c4f) (w 0x1ef437288cf014a 0x171c2478c490f8a 0x43e6338830814b 0x2f3a2d4c5a91849)) (q (w 0x1ccc3c183631532 0x93c0fa8bd08dcb 0x14ba127cb55182a 0x2ba41ef47838972) (w 0x2154478884c8f8b 0x2944224a9990a2 0x215442688110ff2 0x2966218cd510a2)))) (q (q (q (w 0x204441481830ff1 0x2d566fb88548307 0x15ca337c6710cdd 0x4c42a08aa9126e) (w 0x2f466748848926f 0x2562633c31f1c29 0x122c68340ff81fe 0x341e6fc884292b3)) (q (w 0x20026fbc1f303bd 0x311c12d4e158322 0x38ae2228bde9c53 0x2d8a659c0891965) (w 0x23ec4264e2d8282 0x38c613c857f1c5f 0x1ad2719c3a71085 0x38de5d78e358c26))) (q (q (w 0x38e61fa893f07bd 0x214c4238e111091 0x19b429d8e369c23 0x1b7c47888e50f76) (w 0x293271bcbd506e6 0x14e429a84970a76 0xcd41988c52949b 0x1a444808baf0922)) (q (w 0x1b7c5ea87450f76 0x38dc286851104f2 0xd455e8d9e975f 0x2132629c0ad1a06) (w 0x20f41d38843175e 0x19c0448c52975f 0x21142458e2e98a7 0x341c590882918a6))))) (q (q (q (q (w 0x15dc4218279031a 0x205a629c181107a 0x314c5d74e159c2a 0x1dcc0bc4c53874e) (w 0xcc01a8abd1b3e 0x36c0cc811c9c5f 0x38ee5c280089c6f 0x38dc71ec0db1c5d)) (q (w 0x341c590882901ea 0x15dc4cb831f0012 0x23ec2bf85c70302 0x9e45d7818d109a) (w 0x20f41d38c531c66 0xd455e86b498a7 0x2c40568d03048a 0x1b7c3dd8c810c26))) (q (q (w 0x28c46fb80ae8d6b 0x38fe27c8846815f 0x19b435a4e418a0a 0x2c840a5884d1532) (w 0x20f413c85771a0e 0xeac4218baf0302 0x314c029804d074e 0x38c6718883c8d6b)) (q (w 0x63435a81411051 0x314c4218baf1c62 0x133c21a46b5874e 0x2122721c5270a4a) (w 0x390c0048829027a 0x1e245e1820d041e 0x15f424584910926 0x382447d8903076e)))) (q (q (q (w 0x1ad442688411532 0x20f413c81291c62 0x314c4218baf031a 0x211a35ac3a70756) (w 0x16b423b4a9989da 0x1ad442845ad84c2 0x2ebe25786688d6b 0x220a629c19902e9)) (q (w 0xebc35a4de39bc6 0x6046878c4e8d6b 0x343e16c82ed05de 0x14ca708c5051c21) (w 0x34346274e318ab2 0x265c1bb87e09a1b 0x1d1419b8ac7065e 0xd4056432f8dbe))) (q (q (w 0x1ad635a8854958f 0x124c26582df1995 0xefc472845511c2 0x374c0988d3b0ad6) (w 0x1b7c3a283790a82 0x2612265c9030f12 0xf6c64d47e38fc6 0x1745b44c9b898e)) (q (w 0x2da62508d5880bb 0x2112665c3db13e9 0x35664268b039606 0x214c2b883e11502) (w 0x239429d8b9d1c87 0x240c3be88470a0a 0xcbc4204e458d6a 0x14f407e88431022)))))) (q (q (q (q (q (w 0x131a197c8e50a7e 0xb0427c86131756 0x1c427884112ea 0x1fac4e9832f12eb) (w 0xe9c41e88e50a76 0x274c4ba4bab909a 0x135c4bac84d0fd6 0x14546698e41098e)) (q (w 0x20f40038e451756 0x2cd47014bab8756 0x15045b68d591072 0x240c472877d0a76) (w 0x20e642385050b42 0x213264dcc9b09f1 0x356664d832f865e 0x39162d0800716da))) (q (q (w 0x14546698b6d1935 0x168400383a71c8a 0x1ad41d58bab1072 0x14846e24839875e) (w 0x83c4ef8a3b06e6 0x1d7c5d5c84f0a76 0x141447287eb13a6 0x211c3afcd230562)) (q (w 0x371641e859f000e 0x213a5d5c2b11755 0xf7a722c8451426 0x2eac18e4e4794fa) (w 0x18ac51881bd03ee 0x391c61586470c9a 0x239419788410f32 0x1fac4e9859f0d6a)))) (q (q (q (w 0x391a5d5c3a7107a 0x392e4228e49971a 0x31ac7254e4d9426 0x240c3b68e4d0af2) (w 0x392e42784fd07c2 0x14546698e41092e 0x37142cf83191756 0xebc35a83ab1072)) (q (w 0x37162f581bc9073 0x246a690c61d1a41 0x233c29d89b9142a 0x183a50ac7ed11ca) (w 0x2b34205844900ba 0x14544238cd309fa 0x1ad430e8a150a0a 0x15c442944499072))) (q (q (w 0x391a41cca8107c2 0x211a726c81112f2 0x39344c64e439c86 0x11f442180951442) (w 0xc7c6c84a21971a 0x19341368a31063a 0x34c2588e471856 0x28865108c9b09f2)) (q (w 0x2e742288e43065e 0x1d1435a85830a76 0x1df436f87d70f22 0xeac22483a71206) (w 0x36467268008971b 0x47c09181991311 0x18ac32680c7144a 0x107c26388110c26))))) (q (q (q (q (w 0x13f41ed8acd1856 0x390424b856b1b22 0x141428a884719a6 0x1e244e98841171a) (w 0x112435a89030fd6 0x26261d5883d074e 0x2a043d38cd90ba9 0xf6420783e10df6)) (q (w 0x125c723866d09d6 0xb3c3358a7f0cce 0x1ad431888470012 0x160c29e853f0b3e) (w 0x1f5c481877d0f22 0x175622489890dbe 0x175419788d709f1 0xe9c1d589890892))) (q (q (w 0x141471d8846865f 0xcbe4c48449065e 0x380c4db823f197d 0xcbc1d585a10bab) (w 0x141450a46fb8d6a 0x2e1419786b5108e 0xcbe22486fb0012 0x11e41ec846513e9)) (q (w 0xebc19744499502 0xed42d4432f9092 0x184c6f586930582 0xdcc35886b30cda) (w 0x274c36f87d70a0a 0x2f622d4c20f0fd6 0xd94198833504de 0x16a455088c713be)))) (q (q (q (w 0x14ec50a88a3041e 0x21c437e88e50dba 0x211c53d85050ca2 0xd96450888305fe) (w 0x16a636f87451615 0x1f244e982af1111 0x1fb43f58a150a76 0x1bee443888d11ca)) (q (w 0x192a3d3c41f0815 0x30ec32648d78d56 0xabc410498988f2 0x2a6240fc81f104a) (w 0x77a410c0e701fa 0xbc45d2482592f6 0x34c53fc2d9144b 0x207c4108825063a))) (q (q (w 0x16a424b831f066e 0x1bec472853b0a66 0x1f24481877d065e 0x17543f589d30fda) (w 0xe9c1d586b50b42 0x102c3098acc8df7 0x13f416084ad1c72 0x222466985951c82)) (q (w 0x274c443886f111a 0x1ad42d085d50fd6 0xe9c2828847107a 0xcbc1d586fb0a2a) (w 0x14546698e409043 0x1a1a54cc505108e 0xc7c358812305f6 0x9b41e083c306e6)))))))) (q (q (q (q (q (q (q (w 0x30ac27e864d083e 0x2e7440f83df01fa 0x1a34551831c903f 0x30ac4a74aa1863e) (w 0x2a8443d4aa38c9a 0x2a8c13683c10786 0x207c2ac8cd3104a 0x208454c8497095a)) (q (w 0x1bec2828515108e 0x1fac3a287c913a6 0x1ad42ea86df0fda 0x1bee19783ab0b42) (w 0x48a157c2af109d 0xebc37d481f883e 0x2086440887e8df7 0x211c25c8cd309f1))) (q (q (w 0x21ee47285050a2a 0x6f446385eb13c5 0x1ab4358862b06e6 0xc7c412831d089e) (w 0x111c3f788210b52 0x13b407384eb0a6a 0x12e4481877d108e 0x1e642998497074e)) (q (w 0x141450a80090b3e 0x14cc25f84b9108e 0x1fbe35a832f0df6 0x1bec3f7853b10f5) (w 0x2252197c3af065e 0x225c5818529085a 0x356237dc8530942 0x53c02981d908fa)))) (q (q (q (w 0x21241d583a7065e 0x21245ce8e428fdf 0x23943be853b0fde 0x20f23f7c6b51206) (w 0x390458083af12ea 0x141442385150e26 0xeac19787ef029e 0x10341ec88388fdf)) (q (w 0x1e243be86fb0892 0x390409488491206 0xcbc3f780c901a2 0x288237dc8470d6a) (w 0x1ad40038b9d08a2 0x1b7c3eb87450df6 0x34472088e50a76 0xe9c19787ef0192))) (q (q (w 0xebc2ea46fb875e 0xeac35a85a10df6 0x1d5c6da88c68df7 0x104431583730746) (w 0x13ac35686b11042 0x2bfc24b89db0992 0x16c0a088db0a5e 0x1df429d88470012)) (q (w 0x2394473845b1206 0x1bec35a832f14f6 0x35aa264c3ab074e 0x21bc4468889041e) (w 0x209418e47ef910e 0x1fbc2d48839863e 0xebc06480cf107a 0x239429d8bdf084a))))) (q (q (q (q (w 0x1bec35a832f0992 0x1032264c3ab074e 0xcdc2d447ef903e 0x223240fc7131086) (w 0x21ee443886f1bea 0xc7c1b98ccf0639 0x22362d488c71103 0x223443dc87b1111)) (q (w 0x30ac412864d04da 0x138c1d3883d103e 0xf7c30987eb13a6 0x2fac21784ad139a) (w 0xe8a40fcb9d075e 0x3fc40f488985e6 0xeac19788e50a76 0x3fe35a86fb0992))) (q (q (w 0x21ec46388810785 0x2094615864d04da 0x2e744e683df0c26 0x1d144e9852b095a) (w 0x1c4c36f87eb09f2 0x145442383af107a 0xcbc1d380ff0a0a 0x3fe37d83ab0d6a)) (q (w 0xbe4359813d0745 0x182c398852d0012 0x3fc30e85d5135a 0xe9c2d083ab0df6) (w 0x1d7a07fc32f0d6a 0x211c41e83650b3e 0x33c068866a86cb 0xebc2cf83650993)))) (q (q (q (w 0x3fc19786b5074e 0x2b545d543658756 0xd9407f83ab1092 0x12bc725452d8b3e) (w 0x1ad454c8cd3092e 0x145407f884906ca 0xcba1b2c3af0a5a 0x32c20a2c365028a)) (q (w 0xc7c18e844f18ba 0x13ac07388210b52 0x236c297849709da 0x2094004805b0282) (w 0x1fb447287790a76 0x211c2cf87990a0a 0xcbc07f8365028a 0x205a0a2c6b5074e))) (q (q (w 0x145440a810f1ba6 0x193c07e826d11ca 0x253c35384f919e2 0x16c0a0852f0a76) (w 0x12e466282cd0012 0x1ad42bb83a7028a 0x3fc2cf83650992 0x238a087c3af065e)) (q (w 0x16448e41459072 0x1ad4197800900b6 0x19b40a2410f821e 0x32406886691c82) (w 0xcbc35a810f019e 0x1fd207fc3af01fe 0x2112087c1950326 0x10320a2c84f0ae6)))))) (q (q (q (q (q (w 0x22422480ad083e 0x214c5a08844859b 0xb34197c849109a 0x15dc5908c4f00ce) (w 0x141407f86b50302 0xb3600483a7108e 0xcbc2248c170819 0x211c07a80db0a0a)) (q (w 0xe9c1668d07189e 0xb3607f81810d6a 0x1ad416683ab0ba9 0x2b1459042cd8b42) (w 0x343c18e43658aee 0x2bc1b283ab0676 0x326c03380890162 0x15dc59081810012))) (q (q (w 0x2be68380fd189e 0x36c07e8e2f023d 0x2c8462782cd015e 0x1ad42bb83a71a0e) (w 0x3432057c0ff0302 0x47a166cc4f027e 0x24206841f018a 0x39c2ea88db0892)) (q (w 0x211c7088505065e 0xb3468385a10302 0x2446d8c9a865f 0x13e21b2cd0701fa) (w 0x3f41b2844f81a2 0xe9c0578d07065e 0x3862057c0ff0d6a 0x4cc1dc837706ea)))) (q (q (q (w 0x83c1588a3b13be 0x21242cf884f1a46 0xb1433f8a96865f 0x192c1f38ac509d6) (w 0xcbc30e8cb3108a 0x211c28288431082 0x1fb43bc85771642 0xb1601e83a7109a)) (q (w 0x1ab4238866d1b85 0x184c29d857b0afa 0x10b44e88a130c02 0x392427c8845092e) (w 0x1b7c3eb884f041e 0x1adc3b587eb13a6 0x30ac48d432f9092 0x21042e4832f1c8e))) (q (q (w 0x1ad400482c501fa 0x3fc4268c4f1a0e 0x4d42944365874e 0x1bac23c8001084a) (w 0x212442080f1108a 0x13b41f083ed07ce 0x12f4423850509d6 0x3d406d80d5092e)) (q (w 0x257c1b280b7059e 0xeac3f687eb0ef2 0x341c627884d0212 0x3fc1d382ff107a) (w 0x24741974365815e 0xb1407e88410b92 0x1ad400481d900b2 0xb344268c4f1a0e))))) (q (q (q (q (w 0x1a5a02cc3a701fe 0x4720ecc31f1726 0x39040ec831d1bee 0x33c06480c501a2) (w 0x20f436f87d700b2 0xe9c05783651a0e 0x2d8a02cc0ff0302 0x111c23c40af8882)) (q (w 0xf841f3884503b3 0x15642ea82ae858b 0x1fac3e489d310a6 0x1ad42d083ab0fda) (w 0x3fc02c884d189e 0xb143f842af874e 0x125c25c88470a0a 0xb164268c4f1c62))) (q (q (w 0x12fc16780f515f9 0x341c15782c50012 0xe9c07f8059189e 0xe9c02c8c4f1266) (w 0x62c400405981fe 0x16207fc7f71056 0x12946f042af875e 0xb3e1588536858b)) (q (w 0xcbe223809108f9 0x21221b2c93f1569 0x4045e944c999d6 0x100c2a682248203) (w 0x183c3c082268a5b 0x153429945378c96 0x193e33e8bae8afb 0x11e237dc05708fd)))) (q (q (q (w 0x13cc37d873189e6 0x1e6649e85888ebf 0x13cc29c47f18806 0x1fde220852e8feb) (w 0x1d7e27a875f0011 0x2e6a40ac41d0815 0x10ba40fc47f00ae 0x309c42047f78fee)) (q (w 0x209614187f89043 0x1ec241cc3e109e9 0x27ac42347b194de 0x99400d81dc90f7) (w 0x19342e0842312f6 0x2d9c49e401b8bba 0x100c112892f0992 0x2d743af42258a5a))) (q (q (w 0x1fc41fa8bb313de 0x14b4264892f044a 0x99608b8700844b 0x100e1ee84b3085d) (w 0x199a264cc191179 0x14b63508a0f11f2 0x176c2de81ef0e95 0x1524201474b99c6)) (q (w 0x1fc620289ae8ebf 0x47c09282f501c9 0x217e4d5885e9103 0x13f2446c2251b35) (w 0x2122011c023003e 0x232442548979c8a 0x10b46748bb49193 0x23e6427820f044a))))))) (q (q (q (q (q (q (w 0x1c3e402820f0e1d 0x201a48ec67b14b1 0x43e087881d031e 0x8940e4871504c1) (w 0x192c2f48a28831f 0x119c4fa47158c9a 0x25d626b8a44925f 0x1e0623187810fa9)) (q (w 0xb4a4bdc4970f89 0x68c2c749ab897a 0xfae1f58426935f 0x19924edc0cb0f1d) (w 0x26aa4f1c69d0b6e 0x1a8433286670692 0x278c27a433f867e 0x1dc63b8884e9357))) (q (q (w 0x20d24f1c0330169 0x257c1128a13179e 0x213a50ac2250fd6 0x2124510cce90ae6) (w 0x894514c7eb12be 0x170410d801a94df 0x211210dc5dd07f6 0x8942b1853b1452)) (q (w 0x1fac4af8a209453 0x29bc4224a21844a 0x2a5e0d3858e94df 0x259e4b38d011115) (w 0x28a2482c3fd1209 0x215c4184a2992c2 0x13d409883e1106e 0x257c3b684970ae6)))) (q (q (q (w 0x10b43f58903142a 0x15ac4164a15844a 0x212a416c8931122 0x25bc5104aa1989e) (w 0x28a4424853b108a 0x2a8e10d8abc9443 0x13e448380cb0cd5 0x2bf454c885495fb)) (q (w 0x2a8c2cf8897092e 0xd6429d884b11ca 0x8945108a2912de 0x13e407e8afc9533) (w 0x167c44b8b01892e 0x14ec4258d071546 0x28a4510896f06b2 0x167c57e4a999532))) (q (q (w 0x125c27c87c501fa 0x249c4258819112e 0x206611283591206 0x20623b8c2250ee1) (w 0x20662b285670a76 0x1f1424b8a230ee1 0x15942b3896f0a76 0x2c046834771844a)) (q (w 0x167c1ac884b112e 0x14ec40c88450ee2 0x2a645108a2912de 0x3dc08f47719092) (w 0xcdc389481981b6 0x21541bc8d9b077e 0x125c27c88431052 0x1bf44af874f0a4a))))) (q (q (q (q (w 0x89467484e30fd6 0x28864b0853b0e27 0x2884514c5631095 0x119c56a85689443) (w 0x212254ccaef0b3a 0xf645bb4a219442 0x14ec38988489547 0x1c4e510857712de)) (q (w 0x2bcc6aa8c6515ed 0x2c0642182250c3a 0x2c04581cc1f1089 0x2af4580c2250db6) (w 0x159c2bb896f0a76 0x1c4e3b88a210e26 0x15a2510cb030db5 0x24f4522892f09ae))) (q (q (w 0x2dde2c78aa29617 0x2e1630e8aef1616 0x2f3a5c6c58f1531 0x288e11288311446) (w 0x14ec5228497127a 0x2e6e6748a109727 0x1dc45c68b771725 0x28a651487130302)) (q (w 0x25bc4b385631709 0x28a42c7889e96ef 0x1dc4389818116ee 0x28b452f86429453) (w 0x122c3f385c70a1a 0x20ec41b88330ade 0x1eec3c48bcf105a 0x15dc36f89030f22)))) (q (q (q (w 0x313c389482d844a 0x43c70a4a5f9452 0x7dc0fc82a3024e 0xe7c0b883a1037a) (w 0xf7c5798d5515ee 0x159c2bb81810c3a 0xd44a0410f8aca 0x7d418981bd170b)) (q (w 0x199c5908d0711aa 0xfec2e186250d4e 0x15dc0c08aef0b3a 0xc4e13c83bc83eb) (w 0x5cc055802318e9 0x1a5441e866d0d5e 0x184c13683bb04f2 0x1eec3eb8a2d0c86))) (q (q (w 0x214458186df0b8e 0x15dc590884510aa 0x6046838819109a 0x341c01a8843044a) (w 0x15dc0c08b771642 0x297c0878abd03ea 0x43e3b887131452 0x22b455086c1077d)) (q (w 0xac44ad859f0bb6 0x1e2c3a286dd06c6 0x4c41bc85730dca 0x227c44988851062) (w 0x5ce11286771156 0x99433383150a59 0x1784615859f0b1e 0x19dc34e8701127a)))))) (q (q (q (q (q (w 0x213c49b885083eb 0x176c42288491052 0x1a74380831f02e6 0x43c0fa853b0cee) (w 0x212447c884482e7 0x24541b983af107a 0x2b5433384bd183a 0x14ec0b9859f148a)) (q (w 0x7d455186770e02 0x7d45508359021e 0x12f43c74173821e 0x30ac2cf86610cce) (w 0xd640b98abd0bc2 0x43c33b869d0e02 0xc5633b8a5082e7 0x1e2c1bc86c1153d))) (q (q (w 0x1494414884310a2 0x604424822519d2 0x14ec49e85e70b1e 0x1c0418f86770d3a) (w 0xbcc4c083a28dcb 0x1b945518c1d1322 0x125c380867706b2 0x32a455c43a389ae)) (q (w 0x1b9644288ad0d82 0x2c0435f86c31115 0x36b40de47139096 0x1c4c4258d070696) (w 0x158c2b38abd0bce 0x5cc18a86610746 0x1a7450787010a76 0x3102087c10f0cee)))) (q (q (q (w 0x212a0b9c9010db2 0x25a453743159a0e 0x86c49e43a38a76 0xd9a1d1c3a30e27) (w 0x1e2c36e884f041e 0x21241128ce90a4a 0x199c33282b1092e 0xea441e83a30b3e)) (q (w 0xb4a1d1c10f0a76 0x199e27c866901ee 0x28da3b8c20f0f5d 0x13e452086690cce) (w 0x21241128b9a8ccf 0x1e3c35c88548f1f 0xd644288667092e 0x1f142cf46679bda))) (q (q (w 0xf6c1ec86650f5f 0xe8c1d386669117 0x225a1d1c10f0a76 0x158c29d866792d2) (w 0xe8c55e888b092e 0xf7c3f287d48747 0x43c1d1867f0cfa 0x1dc42d6884c9117)) (q (w 0x213c422820f085a 0x1e2c3c387190ed6 0x8946218ce90a4a 0x167c57e84971092) (w 0x2a8c2c7821b0356 0xea441e853b1116 0x43a10dc359021e 0x213a10dc21b074e))))) (q (q (q (q (w 0x21244b58845142a 0x16b610d853b127a 0x21423b8c7af15f9 0x1e3c3c5c8550d72) (w 0xf641ac8771092e 0x14ec10d85ad074e 0x86e1d1867d021e 0x14ec3b884970ccd)) (q (w 0x159c2b1867d06b2 0x43c1d383a30436 0xe8e1e68d548437 0x2a8c58545ad8b1e) (w 0x199e30e8aef0b5a 0x31cc33680cb0cd1 0x6040d581a9014a 0x29627c87c50b1e))) (q (q (w 0x2bb427e80251811 0x1e3a012c59d07f6 0x156c3c580a5092e 0xea441e853b0abe) (w 0x296087821b0cce 0x21244b5882d1445 0x125c26b856908a6 0x2945518a99148a)) (q (w 0x86c2fa853b0cce 0x2bcc1ef40a5821e 0x2132333c61d15ee 0x1e8442a88511496) (w 0xf842c982250fda 0x25ac1ac84f515fa 0xf7c01285630cce 0x2942b38565073a)))) (q (q (q (w 0x1dc610d810f0752 0x72428683eb0b65 0x212c09987e70b8e 0x2154428884d107e) (w 0x1e243d085230a4a 0x25ac42289030fda 0x1dc424b8849044a 0x199c1ef840f004a)) (q (w 0x158c2b38565073a 0xea441e853b014a 0x43c1d3810f0436 0x86e6748362814b) (w 0x16dc1ef84d709e9 0x31c42cf84670bc2 0xd240de8b7516c2 0x1c0434e8a0f067e))) (q (q (w 0xd6408780a50cee 0x2a8c54c892e814b 0xcfe6748144821f 0x6f42cf85e30685) (w 0x20440c288288687 0x24bc58d43eb9086 0x1e3e05288408ee3 0x31ca3d7c3a51081)) (q (w 0x3ec578482d9a0a 0x13ee24b84fa9117 0x8942168a1308ee 0x7460e8880a9127) (w 0x1a92405c93502e9 0x6742c746a584f2 0x23e61948a0091ab 0x1fb4497c6d71b7d)))))))))) (q (q (q (q (q (w 0x7244354935844a 0x283c63749919166 0x280626b84dd169a 0x9e432188f90f79) (w 0xb3c49a4a158b8e 0x20f429d859f112e 0x210c42a8329075a 0x20fc4b0878f0e26)) (q (w 0x125c4b38896859f 0x156c2af853b0f8a 0x39c57a4713859e 0x1bf427c866b0e5e) (w 0x89429d8a13092e 0x167c194884f0f8b 0x21244b388551086 0x20fc3898845059e))) (q (q (w 0x1f541368a90859f 0xfc10a4713844a 0x15cc1c082570026 0xefc4888893196a) (w 0x27244af80e7017a 0x28f43a7872f0ed6 0x1bf435b87eb1522 0x213c11283291426)) (q (w 0x281c32785930562 0x20a429d87130ad2 0x25bc052884310aa 0x29642282cf1542) (w 0xb742468ac51009 0x233c4938d610b0a 0x1d5c3a4874d0fa2 0x1714288850d0786)))) (q (q (q (w 0x1f543238a9504da 0x89429d845308ce 0x1c945e3830a842b 0xac445383290e8a) (w 0x2d4c6b981bc8703 0xf0c1df826d06e6 0x137432782c90702 0xca410a856909ae)) (q (w 0x2944538883113e 0x1e3c3288aa1108a 0x2882052c2cf12de 0x25bc550884b044a) (w 0xb3c29d80a5042b 0x14344ce40a5907e 0x160c04180810176 0x97c488830d0b9a))) (q (q (w 0x236439288f9124e 0xf0c3a287490e9a 0xe0611283290392 0x167c56a8aa31c8d) (w 0x23b2052c2cf014a 0x1c4e28885cd8a1a 0x14ec16780a50429 0xeb401283de814b)) (q (w 0x167454c8ad50abe 0x371448d42158f1e 0x1dc4333838d0722 0x1d22167c55b0abe) (w 0x218466f890111f2 0x23e23b8c8950b8e 0x1d2442681c90b8e 0x214442a83291202))))) (q (q (w 0xb3c1d6883d12ce 0x210c05282150f1e 0x6243fc42cf907e 0x31f416747d19052) (w 0x37243b88898859f 0xdfc2e647719136 0x1e4c1df85830ade 0x11a22b7c2250e92)) (q (w 0x13f4205801d0046 0x15bc36b830d01ce 0x9b442c827304de 0x22b419481c90702) (w 0x14ec45d88371166 0xe064b7877108a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,60452784991338113027678348),(13,1085494517279801526),(17,14429577351),(18,73450914551753090765602990),(29,1040449725517127830),(44,5030607089438461857925034515636318),(46,13892935819),(48,370240508544743051130977787889309098033158),(49,16712081580),(62,673463562802440916150167601159),(75,113261375783055),(76,13577312604388663763017),(81,13577312602188029632529),(82,41210997074288818996771518285279051932),(87,8080597252170094690443),(96,129660319644891343849947155),(97,64079857652130375701569672),(107,13651113095330943262770),(108,134156593750204),(113,544757697290793403921059741836),(127,864776900026572833),(128,118211393020039),(135,337600488174585536581824105815003727765660),(150,136905372827849),(155,2139948428184489377798),(162,12766200854575686836250),(164,119857237680263),(165,119859250954395),(166,15503081578),(176,134155586912370),(185,34231515393912578560979619022712987680),(190,584374196584054767858239045771),(193,85772108693537),(195,85772108308513),(199,4722830383870988599310),(217,174243515532930815350438074963846827999279),(218,222104838832168),(229,31131758528153741401669642),(231,747804643539490373091471999016),(232,1121523314097250473),(236,120410416398475),(240,128106460790951),(248,1121524415823773900),(250,75264598442596511663186112),(257,70124486732194071539032209),(265,13355924648406880313355),(266,4929207435329440567276729204654236),(267,777516413555760094553181634604),(269,11585257889863274291250),(272,129207314800782),(274,95),(288,15570763896),(295,74962330121229603585056975),(306,1121529908683808919),(307,100067437764751),(319,96718788228417418722279441),(324,98967926202513),(327,747805852612901954708832616486),(342,1080969475564880016),(343,614087779472288341232139903070),(351,4125801216374029101897993369744333886535819274),(352,13355929156955920621615),(353,34456525915544702910005266),(354,34759827421229969580310534),(358,7084391982655930638369),(359,41210997052005898289634673337094815900),(380,132506923532469),(393,96718788444595699669467183),(394,123158188458017),(395,1121523866068074670),(396,1094498968695120058),(407,120410416210059),(412,36269877760486248263516184),(414,16711606453),(415,104580717400719211002290235),(417,75264635336085756714582188),(427,8523413693231168536710),(434,616566683747363393474754314394),(438,3579091724402445123609),(448,835858323136972492378651237572616839160711815155085795911945599442976),(449,2250764014361208225820),(465,132506923311265),(487,9187577530932499062936),(488,66800715464475091397607563),(491,220457719136328),(497,27506272508047443628711954),(501,105563586494497),(503,59485062437019035034756677438475403335),(505,6775131975356348764950071230414920),(511,38689869460746878073749542),(513,8966171583096624423118),(523,8634116677870653374665),(531,27506161805062804009533446),(535,8634067138824709456076),(538,32039633624114613744893962),(539,55497418992198156086805039802011418694),(548,74962293200719308108980422),(550,1117015863091470423),(551,118207903088787),(554,38689205319406831163146266),(559,119853948723275),(576,932356186828841099),(593,27506272503542194532073478),(596,111834567592453638510764082),(597,56831271426894235342291427456484769871),(603,15839232093),(612,8966158071747718054092),(613,2596428233036211833611294427316253),(637,118207566995527),(639,118211594018951),(647,134704335896755),(651,29017503578551973036228632),(652,36271058496239748084465688),(662,75264635376617603538010264),(667,72846488553441174274556042),(673,1837521980522823709),(675,3431499767861029175324),(676,123709890977992),(677,16711614569),(686,123709890822301),(688,15101132957),(693,12765583798204147130397),(694,100949106403997718168330257),(696,12618090910408166268998),(697,12765628834750780792858),(698,316941969865886788397945847837),(702,123709756686490),(724,544732307376330441674763730976),(726,132506923573441),(740,1094492921246490777),(743,13208413748962376736809),(746,74962330125735402235445422),(747,36271648864101102483046444),(758,1121524414548639913),(761,9150666051479267508390),(784,1085496717980573866),(787,1058466322579603590),(790,1121528812594897041),(791,1099010266178748588),(804,1085497268139008167),(807,133605092925618),(812,13651712112015071395890),(816,1049465171444646094),(817,9187573052623585460403),(819,4929222291818727117477766762168508),(823,36574323099411523991601192),(834,134703866249397),(835,9150688575523980214422),(840,8356652372349728772538716756770848),(845,9187564044323275612333),(850,279805884528888647386187292704),(858,614090803521052000414520320094),(859,28455207006),(866,213856219643910),(867,113809588076679),(868,216055242899462),(869,218254266155014),(870,213308745809960),(871,213310893555784),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,3449143),(876,3023169),(877,4722803383716721328160),(878,3547451),(879,27717009502),(881,3514641),(882,39881383643388024099338071821437501472),(883,216057524879400),(884,3186967),(886,3514649),(888,990912328639144093),(889,3547421),(890,3318049),(891,218256548134952),(892,220455571390504),(893,113813078196363),(894,28992077918),(895,3187043),(896,16712097976),(897,162181455118376),(900,164380478373928),(901,32038452888361113923944458),(903,296750152655395844265341631511431131553824),(905,36573585112554983955726376),(906,1121528814138458288),(907,15772475506),(908,3547439),(911,34456378341592113233592338),(912,869296444989079705),(913,8634058125027780444298),(914,3383607),(916,16624574905800796888285198),(917,2434173912501107104681488659439663),(919,3547447),(920,968389932254576791),(921,3383611),(922,32340979549718945017839630),(925,2842939),(926,13208332681418425950255),(928,108202661326189092844003375),(929,2332704912893443004169322554933273),(931,129204227498030),(933,9187564043226314096814),(935,3547457),(936,3187015),(937,4206317070399232901192),(938,218258695880776),(939,222656742391880),(940,15101173963),(941,13893189703),(942,224306009833544),(943,73450877631245545411035336),(945,174243681666147888533857810186315397447712),(946,136905641001160),(947,32039412254177976394006534),(948,3023183),(949,3481935),(950,3514703),(952,337600488154290742136174141885434380541984),(953,103915392925853),(954,3383639),(955,2842967),(956,3449175),(958,3514711),(960,1085496717645291693),(961,1094495670428688586),(962,100949254004974105169363023),(964,3514715),(965,16644964481),(966,7464226349789387355817909219360840),(967,8966113035201688486074),(970,279807093454708262015361998880),(971,126455515504777),(972,1843400),(975,3383655),(976,3449191),(977,3481959),(979,1035941177348661382),(980,16712081601),(982,2973999),(983,1581114),(984,1634837454752464918),(988,96718788228419618752167965),(991,14764908605),(992,299615645461932319828600889361),(993,896308694488260742),(994,40379884743771726766759737421214449719),(995,287236849347309189185243791398),(996,3449203),(1000,85771571175457),(1002,132505983885488),(1004,2596448045819348736855267885908000),(1005,968390482010407111),(1008,36573880323514957748928556),(1009,38689094508318756245340177),(1010,132504104632497),(1011,508960090381549647),(1012,3383631),(1013,27918336094),(1014,28186771550),(1015,569517102945257196904988704902),(1016,8671010166567827783815),(1017,123154966519841),(1018,8080642289268698595479),(1019,8634067138824709456011),(1021,864786795631353905),(1022,9150404794861318774800),(1025,1080977169931051089),(1029,465521977957035217378201403526),(1033,1116992773347090489),(1034,1049465170840576134),(1036,7932820613957418115208),(1039,8523364149786775699590),(1040,11437819058456290058278),(1042,79172421034033),(1046,968389380820852888),(1052,14430126151),(1067,12322934001327489499206),(1068,1080969473349263407),(1069,9150639005139001606187),(1071,9150449851754151936057),(1076,747786514375139103323181146126),(1084,8855274904080005603375),(1085,117657945169943),(1088,64078972100324597892792456),(1092,7084401006901038776476),(1093,127008022667399),(1094,9150404786065225777184),(1099,8634058124473125273682),(1112,133057081778349),(1118,133605361377478),(1119,968358042658816138),(1120,932353986194964614),(1121,2941231),(1122,9150621011627119288416),(1123,4722789856972772868128),(1124,123155504037921),(1125,113813010899089),(1126,136349643186265),(1127,3449209),(1128,3088705),(1129,316949224343213728106459562016),(1130,15100780697),(1131,132505983754416),(1132,3383599),(1133,13892804747),(1134,127243907148985244444270679),(1135,38690090808156164995727385),(1136,4722789854223926706202),(1137,4722911482202540408888),(1138,4722803383716721393696),(1139,4722803383716452892704),(1140,316949223900487379383126261798),(1141,131951059804241),(1143,6936484731804904448048),(1144,4464634545523806421080),(1145,1058466873409683663),(1146,9150666051479267770566),(1147,113812742267015),(1148,8539496120686536751460355525763110),(1149,38690090848697360352673840),(1150,4021867640762111950892),(1151,11142297321521979711530),(1152,11806425149669892284448),(1153,28723642462),(1154,118210990121095),(1155,8966135548799832473746),(1156,11142315338119512449038),(1157,11142671148878353784846),(1158,11142671185715952746510),(1159,1094477525801844870),(1160,11437526296992653131814),(1161,129207381893308),(1162,837771247731761298),(1163,123709756276893),(1164,2629947),(1165,16175161576),(1166,1121529914053157045),(1167,136905506832562),(1168,106115288629401),(1169,1581102),(1170,12684861504),(1171,3514721),(1172,2892097),(1173,15033958529),(1174,232756908816962640674497576974),(1175,15533194368767754649647),(1176,986374640459989126),(1177,120407060603014),(1179,279806791223248854758038175773),(1180,3416379),(1181,127008023109834),(1182,15101305032),(1183,120410416455834),(1184,6789217058629136621704),(1185,6936804533563976482933),(1186,15101288608),(1187,3481903),(1188,1697887849535553558),(1189,3088727),(1190,38689426680315922522431502),(1191,14832853192),(1192,136345952133207),(1193,2892119),(1194,9150593972441799458873),(1195,128650578813027),(1196,100949475365906288218857486),(1197,136905506963634),(1198,1094504467595583658),(1199,3416411),(1200,16644571265),(1201,118211393167502),(1202,16712098024),(1204,16644833409),(1205,136355549806721),(1206,16174915760),(1207,136354475802753),(1208,990912328639307915),(1209,13208413754460270542886),(1210,8486497687635838484680),(1211,66196252509633430609363084),(1212,118211795427475),(1213,1040449725651320915),(1214,3481969),(1215,1085494517682479240),(1216,129206173802669),(1217,127007485730951),(1218,96718788228417968880746513),(1219,986406530189934742),(1220,72846267097939447437983878),(1221,932325396946477190),(1222,113809252556943),(1223,986406530055766216),(1224,8855473083357954695207),(1225,616564261504849560192244039702),(1226,905332389169143944),(1227,4722911475605470642232),(1228,98967926169768),(1229,101716906614956),(1231,1918659564040838266886),(1232,32340684347767820887670790),(1233,113643749955256794804297784),(1234,3416435),(1235,11142315338119445266446),(1236,11437765008663691845682),(1237,9187577560622601789650),(1238,129207784136843),(1239,15101075613),(1240,129207784038539),(1241,96718529974000387191210001),(1242,111225640025575111036100625),(1243,132506923581610),(1244,134156593750236),(1245,105561236906039),(1246,136352327213111),(1247,120410617757896),(1248,968389381894381715),(1249,110514207260777),(1250,14765490293),(1251,12617424989),(1252,3481963),(1253,15839494325),(1254,1117025764334338260),(1255,11585073225236054728730),(1256,109411771653779054783848495),(1257,3416427),(1258,284758853980834193189330411567),(1259,15839232117),(1260,851282596369686674),(1261,102266997989527),(1262,14765490285),(1263,38689574254271261716135983),(1264,132506990731465),(1265,6494015110253986848908),(1266,1117025764267008173),(1267,1058466323049865370),(1268,136903493386397),(1269,83568722632727),(1270,127007486189710),(1271,118211393167510),(1272,1094495120404332698),(1273,118211393175753),(1274,1117025214578606280),(1275,1121530463741853896),(1276,1914089222441615402),(1277,1914056233065988110),(1278,17833685210871661313736710),(1279,58337054090517623562469515),(1280,616567589962081218488046108824),(1281,106389641527148872540094481),(1282,133605361377430),(1284,129207314800838),(1285,134155519877308),(1286,136905573867689),(1287,16712106153),(1288,4722789871818260496410),(1289,4722848418613416312911),(1290,40377896820011732515123147396130136102),(1291,1085497268139204777),(1292,7342524800849396482188),(1293,136905372786864),(1294,16174678121),(1295,16174096433),(1298,14765433011),(1299,129207784562893),(1301,136902151184556),(1302,13577312604388730871887),(1303,12987052816778052313120),(1304,1035925232752582790),(1305,8670987639222433071242),(1306,55616491349509745386070151),(1308,15101075609),(1309,4722789853673566847002),(1310,4722789852024635015190),(1311,38690090763120168722120729),(1313,13893189767),(1314,1035946125889749192),(1315,111225344855148633803726895),(1316,2596448045215476163393457832525856),(1317,13208413754460270772294),(1318,36391713812676230963383885471431262230),(1319,136904701657257),(1321,9187293788211378331784),(1322,1121498023584923801),(1323,614088687900872197106937569428),(1324,136905574195431),(1325,113812742398087),(1326,136905507045596),(1328,299616552193190518950048956448),(1329,1058466323049701515),(1330,13208990287230585815110),(1331,12618009843415447429145),(1332,8707921672962785788108),(1333,1085473625149415592),(1334,132506990280809),(1336,100949475365906288218857546),(1337,98416425255046),(1338,127008023134415),(1339,136905372827879),(1340,96718234826095207838384153),(1341,1499182),(1342,1117025214175748296),(1343,1089992068586430610),(1344,1053962173465329862),(1345,1099010266179010764),(1346,1121529914053157077),(1347,26297235985448724523532298),(1348,9003105606939157643476),(1349,195164521971718),(1350,4206317070394803175430),(1351,123709823361169),(1352,4464535439940503601184),(1353,299615645461891771489036132384),(1354,72846488039968136470396960),(1355,15100747921),(1357,132506721984673),(1358,120960976576539),(1359,15975456864322930016288),(1360,123158188490785),(1361,1008927827197239452),(1362,120410818969754),(1363,134155184070813),(1364,12987016787981905813536),(1365,8892389113699881304268),(1366,33853797224871843798024232),(1367,3911169165215450349574),(1368,106115557032093),(1369,103916265373864),(1370,9187559541275551695048),(1371,1121526064285843656),(1373,1062978719844114637),(1374,14832697501),(1375,1085497268072054941),(1376,1666456664415027250),(1377,4132561606655254822952),(1378,132503232192657),(1379,7416311777693990502540),(1380,1089990971021230278),(1381,1085494518957662409),(1382,132506990485703),(1383,132506721984657),(1384,103375480398456633684475911),(1385,1094503917571096749),(1386,133605831139541),(1387,118210789040281),(1388,1044962121573015718),(1389,133605830860978),(1390,12322848430735546228806),(1391,1012735900909727103666564030482),(1392,14429634631),(1393,1630361895557636173),(1394,8892199941622528737425),(1395,198465338834984),(1396,127008023134409),(1397,8966104026352293486731),(1398,127008761258150),(1401,1085496717242679497),(1404,15200693613226860347424),(1405,118207768879242),(1406,8966135551550222188726),(1407,8929215044004330766538),(1409,131955220553809),(1410,1089998118048161993),(1411,1666466566462398514),(1412,103916399657128),(1414,121510733349021),(1415,132506923311249),(1416,8560329705972183711912),(1417,127008023060630),(1418,16712106041),(1419,11585037196439035723823),(1420,1121523315976560841),(1422,129207381868717),(1423,136901614207129),(1424,123158188392481),(1425,136904768495769),(1426,1094495670428213395),(1427,129757137608861),(1428,120959232352365),(1429,134155184070837),(1430,599232500292500700848365093064),(1431,4722888963654916227154),(1432,911193692718559914615343013959),(1433,12618090910408166268950),(1434,129207381631133),(1435,136905372819625),(1436,6752269527285920612497),(1437,9187239745015581425809),(1438,136905640738984),(1439,12684951709),(1440,38689869442725882091987023),(1441,16711852201),(1442,136905573695660),(1443,1085497268139040913),(1444,16376365229),(1445,130306826453197),(1446,1121529911972421813),(1447,53199119357155448965939336),(1448,616567590515533094590562795707),(1449,134156593365165),(1450,136349643120727),(1451,8929215044004330725581),(1452,1058462474557808840),(1453,16712007861),(1454,14430101639),(1455,136905305669845),(1456,134156190752941),(1457,986399382491603098),(1458,6937391252185562137352696987500616),(1459,1089990971021189321),(1460,111829881547431942942285874),(1461,1058470171139195019),(1462,129207784562827),(1463,127007486197961),(1464,64383048328715367900954771),(1465,14499649802025552191560),(1466,12953559208),(1468,1842034374364004401),(1469,134155184119965),(1470,13892698187),(1471,1121523315976298665),(1472,127006881923177),(1473,38689094508320405579890717),(1474,60755311652693745165607057),(1475,129206509478030),(1476,129206509478086),(1477,16712081577),(1479,7637861869307659632774),(1480,1085496718316282025),(1482,1666430276136091730),(1483,4787193425973100968219013121548428),(1484,1044962121035997319),(1486,1117025764669882573),(1487,132507057422504),(1488,136904768299161),(1489,136904701190297),(1491,130306021105862),(1492,2596448044912654372142095438118944),(1494,113812943519879),(1496,102265051635847),(1497,1094492920844198035),(1498,232760536037143348928926007322),(1499,118211594543305),(1500,1094495120404373705),(1501,16711614645),(1502,136904768495777),(1503,133605428265141),(1504,133606502006965),(1505,4722789854223926640666),(1506,1950089428668301334),(1508,136904768495785),(1509,1843419),(1510,1099010266178748593),(1511,104575551798932480008347677),(1512,119857236893723),(1513,118211392749703),(1514,4169387534761486311456),(1515,1094503917571096746),(1517,968390482010407062),(1518,1819489987075645487),(1519,120960977551507),(1520,8560329705972183736463),(1521,8596975459854200217740),(1522,14765400237),(1523,1121529913046163637),(1524,132506990387373),(1526,1040448076048335047),(1527,8523382166934332694682),(1528,888879638002563292213115723846),(1529,106109784743975),(1530,1531950),(1531,85771571437601),(1532,1094498968963571890),(1533,120410617741466),(1534,1360178899908419598),(1535,124258908258418),(1536,113811198722191),(1537,100062470725671),(1538,73450582456316567458594962),(1539,6125438744705404038538038238920710),(1540,8523413684433464967302),(1541,136189122091238943723326947338),(1542,6789122481387425939603),(1543,1630427866859126826),(1544,32340979549720044529565710),(1545,32644945066119525420056590),(1546,1040455773166624934),(1548,1040449725651321031),(1549,69823804979453883109982342),(1550,9003020034147788226716),(1552,111829918476942290041921591),(1553,1878064824006098994),(1554,4722789847626051567654),(1555,11437499272096421175334),(1556,1044962121573064870),(1557,128107534688406),(1558,1445686270402904102),(1559,127008760782983),(1560,1089992620221554834),(1561,1094495119666118810),(1562,1040455223813464263),(1563,1053963823470960778),(1564,8634058074443668545626),(1565,1049465171377447046),(1566,1121529913650462902),(1567,129207784546474),(1569,113259361722383),(1570,123152886276175),(1571,105560699969583),(1572,111225898279992691517685777),(1573,120406858768467),(1574,85768417058849),(1575,105563586043937),(1576,164378196393990),(1577,56825306493165181198278796),(1578,134155586650226),(1579,1094503917571063974),(1580,995415378779332754),(1581,7416311777694326096007),(1583,16174669997),(1584,129207784399021),(1585,129207784300717),(1587,869298092913401905),(1588,1085496718316142761),(1589,12322906976431257542726),(1590,133605092409491),(1592,136905507045564),(1593,968389380820631698),(1595,96217066512527),(1596,136905037152370),(1597,990912328102027403),(1598,1843233),(1599,13208386729564038815782),(1600,13577348635934797389872),(1601,108202698242195238399959087),(1602,1085466478122467473),(1603,7416311777694326096017),(1604,7416460396482029322385),(1605,1121523315976511662),(1606,869298093518282912),(1607,179773641162792),(1608,16174784685),(1609,914332989407846546),(1610,136905372410025),(1611,136905372369068),(1612,134155184021661),(1613,599232500292500697545736077446),(1614,7084252339176946802713),(1615,106113677393936),(1616,869283246352506959),(1617,15101239507),(1618,1823999081979174918),(1619,8707921672960638042284),(1620,8265069165717538734161),(1621,134155519623325),(1622,12618554794363924963398),(1623,1098979471732318311),(1625,129206508986507),(1626,13355924648408021327914),(1627,16174678189),(1628,120410953375858),(1629,132505916514461),(1630,106113677795356),(1631,1117025764669620397),(1632,126451555590243),(1633,102816485367922),(1635,133605361377415),(1636,810742501195522185),(1637,1117025214578606293),(1638,1117025764334076084),(1640,12685107368),(1642,131951059410991),(1643,1117025214175707245),(1645,136904701386921),(1646,11437499272096421175318),(1647,8486430115490425069607),(1648,4464548966684787605536),(1649,75264524642109965081100456),(1650,544755279439118145865691332752),(1651,4464548966684519170080),(1652,85768014356507),(1654,1630433370859986986),(1655,9150620988537844391975),(1656,1094502817254269129),(1657,869298093987987513),(1658,133605830910133),(1659,96718788444595699669393440),(1660,11437247068317056942099),(1661,1121498024188764299),(1662,16711614581),(1663,8855301948225745174700),(1665,594269253716565678909459382412),(1667,105563317608481),(1668,10847144907794660253719),(1669,1842038771873669164),(1672,6125540256393235927987932551790632),(1673,13208337187768711438383),(1674,1914089222441812010),(1675,129207314800775),(1676,120410415939723),(1677,120410415964299),(1678,129206509478058),(1679,1085496717511073962),(1680,1117025214511497415),(1682,869298644347756697),(1683,136905506693301),(1684,279803768429039432424491483185),(1685,15053088153034193207368),(1686,1058466872939839676),(1687,74962330125726604397609141),(1688,112443752355270242096021554),(1689,136905372541104),(1690,136905506914492),(1691,136905104359645),(1692,14314948153214964662301),(1693,38689205319406831364472861),(1694,891425031574052344718489354278),(1695,11437526291494759424041),(1696,15101075601),(1697,2176963526717933445159),(1698,279803768724178326555694850080),(1699,1010267275124060900622499700743),(1700,3911169165217732329512),(1701,7504788693721075031186426613301288),(1702,1121529913650503862),(1703,8195009592078595304595239553302568),(1704,950361788171845811),(1705,133605428469948),(1706,16175161520),(1707,15839207605),(1709,100615582834826),(1710,7416419864085382987921),(1711,16375324733),(1712,931043344366741608341088698420),(1713,1639371844329496620),(1714,132506654941360),(1715,2877773149089082458118),(1716,1121523314298642585),(1717,38689869460746878073782314),(1718,1085495617529675945),(1719,6752323570481717518472),(1720,134154512908402),(1721,132506654736553),(1722,1121512869139513513),(1723,1049431081818857606),(1724,136905573703833),(1725,16711590041),(1726,9187573047676253159636),(1727,131945757810735),(1728,136905506586796),(1729,1058470171474780360),(1730,1085484071852146845),(1731,316947410622438421332469669935),(1732,132505916629165),(1733,6490985146439458115534816635379744),(1734,132504641413265),(1735,1062978719373934731),(1737,8376917447770257617167462351634511),(1738,15089729419808250069021),(1739,16712114290),(1740,16711614578),(1742,136905372786872),(1743,8117346603139205382289),(1744,134702188298408),(1745,119859250946183),(1746,66498483964537087903039633),(1747,16711852216),(1748,55617266144289887205113992),(1749,8117382631936224346265),(1750,1121529913650028701),(1751,6789217058629136621718),(1752,36574175430877293685628960),(1753,132506654679185),(1755,5903665248452677296264),(1756,38689869402176441069002778),(1757,127556637737062),(1758,126447528566823),(1760,136905506594969),(1763,113643491624268673533354039),(1764,9150512902143969075257),(1765,1121530463137374361),(1766,7859141725703172726934),(1767,129757070459037),(1768,111829881506892948957519927),(1770,71333560125763489681875089),(1771,124259109585010),(1772,707145415577936006),(1773,9003105606937009922230),(1774,1824007880823758854),(1775,752700490988200218579823820816),(1777,8043645193034236928064),(1778,128105185681579),(1779,108203104088588605979025455),(1780,1053948423730757738),(1782,1099010266178789557),(1783,15975961310911032246286),(1784,11142887365099632590862),(1785,594281947880267333963476230187),(1788,83569393803297),(1789,83569393999959),(1790,127558852329543),(1791,869295894763380881),(1792,71032730817082911062605962),(1793,8892389113697733558444),(1794,8670987641972285980846),(1795,38689795628729638756933664),(1796,38690090848697360352739384),(1797,132506654875817),(1798,8855504605810728960144),(1799,7121271971551621914777),(1801,510084495341827310257418879110),(1803,1035937327380496551),(1805,1040455771018895529),(1806,7121285486749087408281),(1807,126457662332999),(1808,109412029908191688335450154),(1809,100949475365900790123339790),(1810,8486484144393913065499),(1811,123155772473377),(1812,11142698173774585741350),(1813,1058466873409659027),(1814,986399382491603083),(1816,120410617389210),(1817,1499200),(1818,134155184078957),(1819,55616380669045303061651592),(1820,8080642294766793973914),(1822,48362825755862776908226697),(1823,14094090326),(1827,1117025214175805640),(1828,614091105900292572029304602831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23143a481c911f1 0xca46a289011152 0x2a8c29d838110aa 0x1a921c0c96f0ee2) (w 0x2194433886b0b8e 0x43c3b8838110da 0x25d41d68569107a 0x29410a878f0a76)) (q (w 0x2a841678aa312de 0x2122052c843059e 0x225a087c84f0f8a 0x15942b3853b12f6) (w 0xb3e052856312de 0x25bc167859f021d 0x215441f8329108a 0x2852087c0a50ac6))) (q (q (w 0x213458188510392 0xeb441e80251096 0x215441f810f0cce 0xe4c2b28567157a) (w 0x2942b1896f0f1e 0x89450840259086 0x1e3c1d28024814b 0x43e22f884e804b)) (q (w 0x3344167c677141d 0x19dc3c78a01183a 0x30721c0c02503ea 0x1e3c4ba845f9612) (w 0x11a655180250cee 0x11a44d584d708bd 0xe043808a0f0696 0x9433b878f03ea)))) (q (q (q (w 0x18140a4837083eb 0x9941e78c710206 0x30ac25e86630b1e 0x1e3c49e869d0cc2) (w 0x7d461e82150cee 0xe445a24149804a 0x2a8c4ba8c1d071a 0x85433b878f0292)) (q (w 0x1e3c1d2802503ea 0x45408b880a8293 0x14b41688c2b120a 0x18bc2cf824d12b6) (w 0x1a742f085e70e02 0x214208bc6770726 0x216442186e502e6 0x5940b58be31642))) (q (q (w 0xd2c67f883d06e2 0x18140de83ad0592 0x184c08b8c3d0c4a 0x1714380831f141a) (w 0x19dc34e85e70ac6 0x2d441d28393157a 0x5242b385650ac6 0x1e3c1d5878f004a)) (q (w 0x29144ba8b2c804b 0x8943ec4117804a 0x59611284ea8293 0x160a0b5c2250b0d) (w 0x8942934173844a 0x856112852483eb 0x1612126c2250a45 0x8942c04265844a))))) (q (q (q (q (w 0xe0611284ee8593 0x13b21e7c22509e1 0x894294445f844a 0x13ae112869088d3) (w 0x11d2239c22508e5 0x8942384475844a 0x11de112847688e3 0x280a276c22511c9)) (q (w 0x89451e44ef844a 0x148e1128a3e89e3 0x238a292c2250dbd 0x89437e4527844a) (w 0x14b611287ec8a53 0x240a2b7c2250fd5 0x89435b4581844a 0xfce11283f28b07))) (q (q (w 0x28ea2c2c22515bd 0x89456e4587844a 0x10de11284368b9b 0x239a331c22516c9) (w 0x8945f84667844a 0x1a961128bce8d23 0x2cba1ffc22507fd 0x89453046b7844a)) (q (w 0x1b9611287c08dbf 0x2e0a1b6c22506d9 0x89436d46fd844a 0x1d2611288f08db7) (w 0x23823b8c2251259 0x8945da478f844a 0x1f061128a908f27 0x33823e2c22519cd)))) (q (q (q (w 0x8944ef47d9844a 0x1fb611288c68fd7 0x35aa405c2251a75 0x8946124837844a) (w 0x2186112894c90b3 0x2f0a22ac22508a9 0x8946d84867844a 0x224e1128bd490db)) (q (w 0x292244ac2251b71 0x8947044899844a 0x22ce11289969153 0xaba02cc22500b1) (w 0x8943f142af844a 0x1ad611286b48fc7 0x2ea245dc2251c0d 0x89447d48c5844a))) (q (q (w 0x23861128a4c918f 0x16a2265c2250995 0x17a45e44225844a 0x238e3be83808b53) (w 0x245243dc87b107d 0x72439443118622 0x239648e81bc8e53 0x1a74351867b1335)) (q (w 0x34cc09685e70492 0x2f143bf48e7927a 0x387c41f83cf0392 0x239c2c4477f909a) (w 0xf342c748ed90a6 0x23c6212824c879b 0xd5247cc06702ed 0x83c3b848fb85ee)))))) (q (q (q (q (q (w 0x22423f4771885a 0x99423086409207 0x241624887910f76 0x1a8418e83ab0a1d) (w 0x120c29f82648a1f 0x247661585ee922b 0x24b600180070209 0x80a49ac1e504b5)) (q (w 0x7560ea85df0682 0x80e53b82491435 0x34424a6c20f0c31 0xdd41de4967926a) (w 0x83436881b50642 0x9740e081c7040e 0x25be3a7871904be 0x14142c089270591))) (q (q (w 0x158c2c5497b8d76 0x266e0448db6932f 0x2924cec20f0b0d 0x128423449ab8942) (w 0x1a8417986b093bf 0x1b0442842f38d06 0x18c42a4a019086 0x281e4e581bc9407)) (q (w 0x2a02506c25f1079 0x179c69b4a11986a 0xec250ac94f025a 0x2a423f4a21863a) (w 0x28a63258acd1447 0x1f1e0e482bb0f8d 0x2a3a409c81310bd 0xaec187485f8ac6)))) (q (q (q (w 0x28ee330869c946f 0x18742174a3d94b2 0x2cb42604a3f8c52 0x2906315812c8983) (w 0x1a245008a03127a 0x24ae495858912c2 0x168a4b0c5e91741 0x17a44b28a4f166e)) (q (w 0x280410181bc9403 0x2be2500ca590d06 0x325459e4a458a4a 0x191c351869d0c56) (w 0x29242f48b9e9493 0x2936484884e8bd3 0xdc44a38a519082 0x10f402f80790b06))) (q (q (w 0x1a041ef88db14b3 0x24ac16b869b0d42 0xa2c41e824704da 0x8f463885a1136e) (w 0x17a464b8c910c96 0x296252fca490bce 0xf7c46d83ab05b2 0x2966638892b0d02)) (q (w 0x297c52c869b0d41 0xa2c41e824704da 0x8f463885a1136e 0x325c64880090c96) (w 0x1a6e52485e70bd2 0x1a041ef8463171d 0x1c2f386af0d66 0x21d4430885c94b3))))) (q (q (q (q (w 0x296434d486990d2 0x32441458a49053a 0x1a6e2f4864b192e 0x290c5f28a15186d) (w 0x31c42d089b70006 0x1a6c325823d1922 0x8522f4c5e9192e 0x6ec031469b8942)) (q (w 0x1ac22f4c5e9142b 0x12841e74a49929e 0x17a650085e894b3 0x26dc3c0823f0d65) (w 0x17a44224a5f8c56 0x29be4be858294c3 0x1902548cdc910fd 0x1df41e742838506))) (q (q (w 0x2ae6611856e9533 0x2ca54fca9f0a51 0x160a56ec08b005a 0x7c08f49f993f2) (w 0x212449b884e95bf 0x2114420884b10a2 0x16dc34e49379052 0x6e40dd82a895df)) (q (w 0x1a7447d86a28553 0x2bc64e4858291f7 0x11f423f843917d9 0x125624a826495eb) (w 0x5aa161c2e10585 0x17140514af78916 0x2be62a081f48147 0x2c060dd86830c5d)))) (q (q (q (w 0x2ab2584cd651279 0xc0469e4aad83d6 0x2c6e3b685809617 0x191c13685c511a5) (w 0x99c23f48d38c96 0x10b44fc45bf8b7e 0x14ac06884c293f3 0x251c2c14b2d89ae)) (q (w 0x9846f98878965f 0x140c3ae487984be 0x2c6c3c24b378a02 0x5ac4a98b328f0b) (w 0x4c457c49538a0e 0xde449587ec95f3 0x16025a2c3b30312 0x592471c3e711c6))) (q (q (w 0x324c29944a38946 0x24ac2b74b518a5e 0xb2e165885296cb 0x21ba578caf10c01) (w 0x21525bbc87d0652 0x210a5c1c8430f82 0x20fa5c6c92b148a 0xaec2c34b839706)) (q (w 0x2e3e13c825a8b0f 0x8b25c9c49708d1 0x9ac02e82430c0e 0x90e36c8a46845b) (w 0x181e359823f0c19 0x11f423f81e10459 0xa5c047864d0c96 0x12c03b41e1875e))))))) (q (q (q (q (q (q (w 0x1b662228b6a845b 0x48a121c24319ed 0x66464341238062 0x35540fd891a96d7) (w 0x17962f284229737 0x2d25cfc13b02e9 0x1afc4254ba1834a 0x26942544ba590a2)) (q (w 0x1fe2254c85316ca 0x117a5d4c8511892 0x14b43bc84ed1896 0x29661f38a589757) (w 0x20d25d7cc4710a1 0x24ac2c040d781ae 0x136626c84c6976b 0x110c3074bc38d42))) (q (q (w 0x2c8409f88f8978f 0x22b247cc1811542 0x2c82401c8031952 0x11d2456c1810156) (w 0x3ac1c04bc9891e 0x2f325eac507179f 0x2ec429a4bd98cee 0x77c70b8a5a9763)) (q (w 0x296e617809483bf 0x2d5a5f2c08f08fd 0x35b43264b578aaa 0x2fb6616890097d7) (w 0x29261ed86811491 0x2fea0b9c50502e5 0x4125f8c3db095a 0x19a225cc4bf0972)))) (q (q (q (w 0x230260bc67d0966 0x38c45504c1d9206 0xa7c1a683d2983f 0x30963e888429847) (w 0x2982616c6770cc9 0x1ea44954a618f52 0x87e10f8620985f 0x2e72310c1a51845)) (q (w 0x1b0467b4c238aaa 0x75615181d48d83 0x2bda24ac6bf0929 0x1aec1574af78d7e) (w 0x1fde4b887f6855f 0x162482c6bf1209 0x1aec0a440598d76 0x25c61ed89748293))) (q (q (w 0x3072121c6c30485 0x1ae446349758006 0x231636188c4918f 0x234a11ac2351299) (w 0x63426548d38d7a 0x89635e82248997 0xf061d9892b0781 0x22a2157c689055d)) (q (w 0x1a2402c46b98d72 0x1af635f88ba80b3 0x522265c6c30995 0x119c63841498a0a) (w 0x26ec41f46c38d62 0x22ee1378aac9153 0x14ca4a6c47d0049 0x2efa1b4c3690d52))))) (q (q (q (q (w 0x387c4b94aad872e 0x211c42a8851109a 0x229471188a0977f 0x2132402c89d100a) (w 0x387c0b2489d918e 0x2a260128a88914b 0x228c448870f1105 0x276c334470f9256)) (q (w 0x192c6f2864693b7 0x5fa30fcc3f0c3e 0x52e0a7814b009a 0x19262ef86490b79) (w 0x19aa60ec32d0a4d 0x53a335c4bd05a2 0x5ec550414f80a6 0x22a442a4c358302))) (q (q (w 0x21765bb885c986f 0x2aaa5bbcce910cd 0xcb4372461f8c3e 0x215440888510ff2) (w 0x1b96425884d107e 0x92e69a824b14b9 0x210c412c82510a1 0x30fe07b8e3694bb)) (q (w 0x310632581fb0c8d 0x326206ac0f701a9 0x52c0bc4c478cfe 0x312e1f381648297) (w 0x30c629a8c310a71 0xd9a62ec4471c59 0x128415d84690e76 0x22140c4880686cf)))) (q (q (q (w 0x2baa07fc0ff1062 0x2604638473b8896 0x115c21b48078c4a 0x8c4385498188e2) (w 0x8c61b18361008a 0x1c2e408833710a9 0x2bae41483790435 0x1bee1fa86fb13e5)) (q (w 0x27ce2828cc7108d 0x211c43d850b11c5 0x2e7e06d8b9e98cb 0x22e045802d169d) (w 0xb6a632cc651021 0x20943f64c6f8196 0x13e42dc850e98eb 0x143e07e834509fa))) (q (q (w 0x16e6429859f1af9 0x7c2643c4751089 0x214a0f8c55f0ab6 0x158c4144c9598e2) (w 0x49417a811e992f 0x8b611680b285eb 0x219a654c62b13c1 0x1efc6104cb1841e)) (q (w 0x33164d28939139e 0x210a148c29118d1 0xa0a63ac92b18ea 0x2b41564283891e) (w 0x207c49d4247848e 0xfbc2d742ad96ba 0x207e1fa8b5887df 0x128459987770d49)))))) (q (q (q (q (q (w 0x203454b88ae8eef 0x6140c4818d104e 0x834040818e8313 0x22be0768cf8904f) (w 0x2d660f681e50b61 0x2aca303c6250c0d 0x2ace69a8701059e 0x1a82667c5651aa5)) (q (w 0x6144184cd39bb6 0x21dc2ca88749063 0x3366282866690eb 0x11da670c20f11fd) (w 0x2e6c1534ce78eda 0x24c41e42a79aaa 0x33ae1258ab28127 0x2aee30e8abb1555))) (q (q (w 0x342c45984e90619 0x1e8c2d8859b0f3a 0x33de294872f0b06 0x1e4a67cc2011aed) (w 0x6443334cff885a 0xe9c18a4191891a 0x29be53786429a03 0x2c82682c26d1489)) (q (w 0x2da44274d0d874e 0x211c687c84d1092 0x215413c889c9a47 0x35fc522489d90a2) (w 0x1b0e33b86c29a67 0x146bd870105b1 0x10ee21d8a329a6f 0x3e41d58d370639)))) (q (q (q (w 0xebc0ef4d37868a 0x74e69b81d303b6 0x20f41d3892b1a65 0x29fe53f831c83bf) (w 0x14ec23f8d350052 0x141d3892b09da 0x8453f40298d8e 0x14ec0148d35003e)) (q (w 0x24ac1b98dfb09da 0xeac4238005074e 0x224c428402983a6 0x38cc425802914ff) (w 0x77a014c3af107a 0xebc7198029063e 0x77e1d385e88053 0x325e1bc8c970b11))) (q (q (w 0x20f471981df14fe 0x34ce63e8841075e 0x34ca69bca9707d5 0x7c3634d338756) (w 0x34cc08080288d8f 0x74c680402983be 0x36a2014cd330052 0x1bc05641d38676)) (q (w 0x34ce59c81bc83bf 0xb455081d303be 0xe9c0c08d0d011a 0x136c08f41df81f2) (w 0x77e0ef8d009a1b 0x340606680c913cd 0x34ee49586bb1bd1 0x10f4034805d00bd))))) (q (q (q (q (w 0x22034c08911b6 0x291246dcbdf1762 0x7fc2f94bb184f2 0x24a457b41ff8b7a) (w 0x1aa433449299202 0x216c67f46a993b2 0xab242dc87d1172 0x2f7e01282ad8802)) (q (w 0x19e427c89db0d41 0x33fe1ef89db895e 0x3122577caef09e9 0xac03e47698ed2) (w 0x71c03d82608057 0x312636c8e0080fb 0xcce13983331489 0xa9e1538c91197d))) (q (q (w 0x2f3a69ec32d0619 0x4d43694bcf8a16 0x354e17c81bc9a8b 0x35660fd81ef0b81) (w 0x2f2253ec3d914f9 0x4c441547698ed2 0xadc24f865a9ad7 0x1ecc3da86c50eaa)) (q (w 0x7ac31b861b1586 0x105402180110472 0x1c6463f826110b2 0x26942c187a30a52) (w 0x165457884590ade 0xade58d8c6a8087 0x127e2c4854d17bd 0x186e67581f112c9)))) (q (q (q (w 0x60431bc99707d5 0x1ed62638c728f67 0x36046698b610b3d 0x349c1d3861b0cee) (w 0x31ce30989d09637 0x85262bcc5710a5 0x1aba10ac57b09ce 0x1e1c1b989c918e6)) (q (w 0x83c21685730f26 0x20c1f484748f0f 0x14042bd824d084e 0x1b3a1f4c5030afe) (w 0x852367c53d0a7e 0x312c1f483cf0172 0x120c16443e987ce 0x1b0c429453f8a7e))) (q (q (w 0x11fc0388a188d87 0x286661e88528f27 0x132240ecdf91039 0x214a2a9c5570aa6) (w 0x2a7455c455797f2 0x212a54ec2bb0b0e 0x20fa5fcc8550f8a 0x2192394c84d0e52)) (q (w 0x21aa432c86b0d7e 0x5aa411c82301d6 0x153450846bb8d76 0x1afe35f8d3a9423) (w 0x213c10787af1255 0x31ce3f2892a987b 0x22aa669c3a51255 0x230c6f346bf8d7e)))))))) (q (q (q (q (q (q (q (w 0x171434f48c391fe 0x1ea44b44d3b9186 0x24aa6bec92b1aef 0x36466be8d7f879a) (w 0x366e03c847f1885 0xbc416a8bd90f15 0xe9c6c883a5179a 0x2fac6d04bcd9256)) (q (w 0x1e2c325862b0c52 0x2c243c54bd98cfa 0x2f6433286b10b3e 0xe9c16a82d301a6) (w 0x2f6649583a5179a 0x10742cf84491511 0x2a262ad893d1612 0x21ec20e8d9b0e51))) (q (q (w 0x34c27c893d1612 0x193454482db18de 0xf4c50581a90356 0xbac1788a250c5e) (w 0x30f41d38bd90376 0x24ac1d28bcd0562 0x2c0458d82d48e53 0xe941d387290f52)) (q (w 0x21ec3d847299256 0x164c18f83510bfa 0x184c27c86650e02 0x19dc63880cb01a6) (w 0x219458082d505a6 0xe9415883a712d6 0x92332c6bf1256 0x199235fc8bd0892)))) (q (q (q (w 0x30f449587291aee 0xb54380878a8ccb 0x24ac1d383a5078a 0x2132380c66505da) (w 0x1ce44a388ff1ae6 0x20fc42081bd06c2 0xe6c63983730562 0xe241768c3d0e02)) (q (w 0x1ca649583a70cca 0x20441f08a971b35 0x2134196868f0b66 0x20fc12b8d730612) (w 0x21322d9c92b074e 0x16cc60881c91c16 0x1ce439b87a30dae 0x280c42081bd06c2))) (q (q (w 0xdcc158883f109e 0x30f4380839b18e6 0xe9c332838905da 0x35f42d9c7291256) (w 0x19dc1a18c2c8d1f 0xe6c4ec82d501a6 0x24ac1d3896b0712 0x19942d9868f05da)) (q (w 0x2a0420e8a9a81a7 0x24ac49e854d0b1e 0x35f42c488450abe 0x17c420e844885ab) (w 0x9843d685fc8713 0x192a20ec1c90b2a 0x11264958bc114d6 0x130c06383c905f9))))) (q (q (q (q (w 0x282c2ad80250cd2 0x34c0de867f155a 0x35f4224862b1256 0x1dfa2d9c2d508da) (w 0x31c17e831f10f6 0x125c2618b091472 0x156c01288470cd2 0xe9c33f8aad1416)) (q (w 0xb54236892b01a6 0x18ac2d981bd1afa 0x16246be40d38892 0x33a43c3884e85fb) (w 0xcb44ea444985aa 0x228c45388a11036 0x1ea41d3844910c6 0x28e43d786131256))) (q (q (w 0x15342b186a71612 0x35f449582fd0a76 0x2122069c0d310a6 0x1c444e9884f13a2) (w 0x11b461e8c4304ba 0xa94136861305aa 0x304a17ec92b01a6 0x21c43ff842d00fe)) (q (w 0xe945e582fd10ee 0x184c069826d054a 0x35f416a8c3d1256 0x24ac1e6864a81a7) (w 0xcfe19f884885fb 0x2dd46be80d305f9 0x327c2c640d39256 0xbf62bb892b00fe)))) (q (q (q (w 0x214a1e6ce0b1255 0x10741ed88490ebe 0x21043098beb13a2 0x11b41d2864b12da) (w 0x98438889d3109e 0xb541e6884d0392 0x35f406982a1107e 0xf3661e892b074e)) (q (w 0xf345f5855b05f9 0x24ac15082d512da 0x2e94069c0d31afa 0x164c3298bfe85ab) (w 0x19b469d42fd892e 0x18cc39587c7063e 0x230c38889d30bfa 0x335434488ff0b2a))) (q (q (w 0x322c0698c3d109a 0xe941288d411082 0x168c2c4893d1256 0xe9416a8b1b10a6) (w 0xe9c41f884f1256 0x19dc1a142d59256 0x1e2a1a1c85312b6 0x37b2069c0d305aa)) (q (w 0x24f469642d58cfe 0xf1c6d38bbd0bc2 0x24ac069858f0796 0x8141b38848879b) (w 0x2d9c35388470c1a 0x10942c483df0d42 0x2db45e88a330876 0x369c42081a31892)))))) (q (q (q (q (q (w 0x2c6c2d088530796 0x163c0698cd304a2 0x37ba1b3c3cd1256 0x1f3432c441d9b7a) (w 0xaec42384a1083a 0x205221dcc431082 0x2b243da8bbd000a 0x20144484449874e)) (q (w 0x112420e843b0ede 0x2c6c42983cb1b4e 0x310c61783cd19a6 0x24ac2c781ab06ce) (w 0x24ac1d3883f1796 0x34c6aa878a86cf 0x329a069cd7f06ce 0x14ec6624367874a))) (q (q (w 0x24ac51c80d2879b 0x24ac3d48ba501a7 0x10ee48f8852883b 0x11260c08ae51191) (w 0x34e069841d12d1 0x248a20ec7a91601 0x214a069c92b01a6 0x20945c645b398da)) (q (w 0x18ce61b85f19086 0x2392329c55f1421 0x34dc61246598406 0x22ca334caa10ccb) (w 0x174424486430776 0x19de06985250f76 0x6f2347c81d102d 0x36c004470180de)))) (q (q (q (w 0xc4e06983128e23 0x11ca394c0d314dd 0xc8411843e387c6 0x1d4a118c1e90576) (w 0x17fc25084990c2a 0x16043c48af1049a 0x126606985831392 0x1a7a395c95d10a5)) (q (w 0x2c0c53785c50d06 0x350442580d310a2 0x310c13682a50692 0x1cde33680d88693) (w 0x145460e89c709d9 0x194416c473981a6 0x19ee33d885285b3 0x214a33fc67f10a5))) (q (q (w 0x243c429459d8b3a 0x168e32885a28ea7 0x214a32fc65f10a5 0x34c1e1465d8cba) (w 0xef606983bc8787 0x131a16bc65105ad 0x34c0b544c78ca2 0x19f633e885282d7)) (q (w 0x1a6234bc0d30d2d 0x34c349469981a6 0x1a5606986948d27 0x214a257c4af10a5) (w 0x194426244b38966 0x12fe25f8852898b 0x190225ec4bd10a5 0x34c31e464181a6))))) (q (q (q (q (w 0x18fe069863e8c7b 0xb22132c0d304c9 0x194416d42c981a6 0x19e633c885285b7) (w 0xefa168c2d110a5 0x34c32143bf81a6 0x1d7e4f888528c87 0x268a2d0c6510b41)) (q (w 0x34c276476f81a6 0x13c606984f089db 0x2732291c0d30a45 0x1944564477f8ca2) (w 0x1e2e54288528f0f 0x14923d6cad510a5 0x34c293452581a6 0x17262e488528a4f))) (q (q (w 0x14b2294c0d30a51 0x34c2b7452d81a6 0x160606985808adf 0x284a2c1c0d30b05) (w 0x194458247af81a6 0x1ed645e88528f63 0x2d9a3e3c65115fd 0x34c5a047ff8ca2)) (q (w 0x205e3288b9c900b 0x214a40ecbb310a5 0x2c9442948259772 0x1d8e069876290c7) (w 0x199a432cc0510a5 0x2f9c429466781a6 0x2246619885290ef 0xffa348c0d30d21)))) (q (q (q (w 0x34c35b43ff81a6 0x22864ad88528d6f 0x1bf20d9c0d30365 0x331c42946fd81a6) (w 0x1b6e06986da9147 0x214a45ec651197d 0x2b6c42943198632 0x237e06988de9187)) (q (w 0x214a472c6511999 0x241c429490f969a 0x1e3e069878e920f 0x214a48fca0510a5) (w 0x33c4429492b99ea 0x1fae06987ea92b7 0x214a3f6c0d30fd9 0x3534429495d9a6a))) (q (q (w 0x25ae0698d6092d3 0x214a405c0d31015 0x34c41b49a397ae 0x21660698858906f) (w 0x2612446c0d31119 0x34c430498581a6 0x1156069845490c3 0x9fa433c0d310cd)) (q (w 0x34c6c3427f81a6 0x23a606988e8938f 0x22524e6cad310a5 0x34c44c489581a6) (w 0x93e328824e9133 0x2792343c6510d0d 0x194469749d58ca2 0x15d6069857493cb))))))) (q (q (q (q (q (q (w 0x22ca458c6511161 0x34c3f148b381a6 0x1ad606986b48fc7 0x1752327c64f10a5) (w 0x34c47045d58ca2 0x27c63288c2291c3 0x214a502c6511935 0x34c0c74025804a)) (q (w 0x282e57e8852831f 0x214a201c40310a5 0x36b442947838f06 0x132626488529423) (w 0x225a052c0d30149 0x34c48a489781a6 0x26ae06989aa922b 0x25ba509c0d31489))) (q (q (w 0x34c434496f81a6 0x130632884c090d3 0x214a522cc2d10a5 0x239c429496592ca) (w 0x29ae693885291cf 0x161a537c0d3165d 0x34c3dc458781a6 0x2a160698d8a8f73)) (q (w 0x238a4a9c0d312a5 0x34c57848e381a6 0x27e606989f89513 0x5ca3c2c0d30f09) (w 0x34c5d5417381a6 0x2b263288bc29537 0x2d5a569c0d31751 0x19442544ad58ca2)))) (q (q (q (w 0x2ae60698ab88953 0x214a56dcc1710a5 0x194426c44b98972 0x25364a6885289b3) (w 0x214a572c6511861 0x2acc429424b8496 0x201e40388529567 0x214a578cd8110a5)) (q (w 0x311c4294aad955a 0x2a7e0698a9e95fb 0xa0a57fc0d318c9 0x34c4ce428381a6) (w 0x2c160698c1c933b 0x214a167c2cf10a5 0x1cec42949f393e6 0x19ae33588528e77))) (q (q (w 0x209a584c0d316ed 0x2f7c429482781a6 0x2cbe0698d04964b 0xcca5a0cccf10a5) (w 0x34c658433381a6 0x1aa63548852969b 0xa9a5abc0d31761 0x33ac42942a78ca2)) (q (w 0x276e4ed88528ca3 0x33da0c8c0d30321 0x34c3b44b6781a6 0x2dde0698cd88ed3) (w 0xada021c0d30085 0x127c42942b781a6 0x186e30d8852893f 0x14fa58dcb1b10a5))))) (q (q (q (q (w 0x33fc429453f81a6 0x154e2a98852971b 0x214a069c0d31539 0x2f0442946bf8d7e) (w 0xb5616a8852953b 0x214a32cc65910a5 0x1fec50648539b82 0x1ff63fe88008ff7)) (q (w 0x1a8a43ccc4310f1 0x328c263450f8a1e 0x2e762ca8cb4941b 0x33725d2c327153d) (w 0x1a125d4c7450e4a 0x1a1635986b10c52 0x2eae2c185951a29 0x227e44f8505114d))) (q (q (w 0x214442588eb0c81 0x213c4ab82c09763 0x171c63f4bb3909a 0x2ef603c847e9773) (w 0x34c25e0c4931a51 0xaec2784bc38f9e 0x2f5e15d899c979b 0x1f1a5ecc1311355)) (q (w 0x1f1e1ee843f0aaa 0x2ccc5efc7790a59 0x2fae26f812097cf 0xf4a602c9210241) (w 0x284c4424c119242 0x24f455e80ff12aa 0xa6c1458b110bba 0x1924325826d053a)))) (q (q (q (w 0x9fc6ca46499b2e 0x223c4068b370782 0x13b43a285051076 0x304e2bb80ff0a4a) (w 0x27841ef8abd08a6 0x211c136829d0536 0x8bc33e8b250c96 0x19263248d970a76)) (q (w 0x92c64a824511ad 0x256e4ad864691af 0x1b7c548848d0ff9 0x234a36fc5050292) (w 0x171436f888512aa 0x26ec0a446df8c8e 0x1abc33688551096 0xa7414d824501fe))) (q (q (w 0x15342ac853b0c56 0x256c31588470c96 0x1aca07fc62b129e 0x18ac07f81499922) (w 0x1ff6446884281ff 0x3fe31588d701fd 0xa2c41e807f10c1 0x29044a7495584da)) (q (w 0x26ee315814892b7 0x324445e495b92b6 0x3fe07f895b182f 0x62644781891075) (w 0x23924adc3a11179 0x192a60ec1bb0722 0x30b63158c238536 0xa7465b4c2f9642)))))) (q (q (q (q (q (w 0x2d1a617cc7d185e 0x2af465d45e78bce 0x2af25a3c62b0bce 0x221a520ccbb1482) (w 0x29044ad4c3199c2 0x30c63e08c3092b7 0x1afa619c7c11085 0x5cc423802507ea)) (q (w 0x1e445a088851b0a 0x1acc29d85630a4a 0x30bc1d0862b12b6 0x32da35fca4101fe) (w 0x30bc35f8329165e 0x30f614e864a8d7f 0x9fc1908ce10705 0x2a14406898504ee))) (q (q (w 0x14a43a78719187a 0x1afc44788b9116a 0x8bc17f8c5f107a 0x18ac5208151185e) (w 0x2d044f08d8484ff 0x256c13f83a10c56 0x1e84689888684ff 0x191c2e2852d0f82)) (q (w 0x160a35fc5930e56 0x26162d888b98f46 0x22d467786470b8a 0x26dc39585930d7e) (w 0x9b41458999107a 0x6ec17f827f1aaa 0x256c5208c2f036e 0x9fe3158c230c56)))) (q (q (q (w 0x1f3c3d58b0b1a61 0xc8419286f90daa 0x1afc597864a8d7f 0x30bc315822f0c62) (w 0x1cae29687c90f42 0x2aac3d5c46d14c1 0x255440448b594be 0x2984315864b0c5a)) (q (w 0x21d41c886af0d02 0x1a24315872b0b2a 0x210c07f85a1116a 0x2a7c437472b985a) (w 0x22f460e885d06e6 0x1cac42648098c56 0x30b461782ff1012 0x221c1bc88948e57))) (q (q (w 0x1afa404ce251066 0x4c410289b71872 0x1ee44e783610652 0x30bc117863106f2) (w 0x1b743a782bb0b42 0x14b43e487a10a52 0x9fc616872b1012 0x20ce616884301fe)) (q (w 0x35a41ac5951069 0x1abc45e866d116a 0x20d435f40d78c56 0x8fc54f89b70652) (w 0x20cc41580d706e6 0x14b43d087c91012 0x18c42d0872b0576 0x30b413f8c2f045e))))) (q (q (q (q (w 0x35ac44140d781fe 0x4c609888a6847f 0x1afe34a88d1077d 0x1cae548889b10fe) (w 0x35e06b8203182d 0x20ea35fc3290d7d 0x216a098c6bf0262 0xd64395870f0dbe)) (q (w 0x1b7e32385c5107a 0x11ec03c8735109d 0x30bc36f86490b6e 0xa2c41e829d04da) (w 0x118c3c0853b185a 0x27d459288470c8e 0x15a406b8aa3192a 0x1acc07f86af09ba))) (q (q (w 0x9fc3158cb7048a 0x4c411f464985fe 0x30bc32385c50c92 0x3fc06b8c95185a) (w 0x18ac65b824504fe 0x91453686be8263 0x18ac6c486b310fa 0x2cbc5364245985e)) (q (w 0xbfc43e885d0d7e 0x1f5413687ec8c93 0xe4435784dd0ad2 0x30bc07f862b0c92) (w 0x4c41228c2d04fe 0x2c946098846848b 0xa742b489f508a6 0x192c55184dd04da)))) (q (q (q (w 0x378c1c886b30d5e 0x8bc122886f110a 0x30b413f80ff0c56 0x18ac46b813101ae) (w 0x2fa45a9413181ae 0x4c6098866d0c56 0x92a122c31f1b31 0x1ec3b3456991ce)) (q (w 0x255410680650572 0x58c1b181f510c2 0x221c4008c3111fe 0x220c415888f047e) (w 0x1c6437986dd12be 0x3fc294856f0fda 0x4c42b4827f185e 0xa74136853b01ae))) (q (q (w 0x30b465b828b107a 0x194654893c80cb 0x19631581490262 0x21bc64889d711a5) (w 0x1ee315887d10ba 0x1a5407fc5c50c8d 0x19b429688cf0293 0x19403d83910d5e)) (q (w 0x4c42b4862b185e 0x30dc61682ff01ae 0x30b409880d70ad2 0x26f454f406585fe) (w 0x4c42b48065111e 0x1966178c2d01ae 0x223c61e87e31019 0x30bc29688cf0292))))))))) (q (q (q (q (q (q (q (q (w 0x1abc62f883d0cda 0x18ac0328373192a 0xbfc61b8c2d01ae 0xdcc06b8c95185a) (w 0xc22032c62b00ca 0x250203dc30b1a12 0x35e01a81811aae 0x125c25082cb1ae1)) (q (w 0x35c30e86a7112e 0x211c2ac88490a76 0x2c8455e80351032 0x193206bc3150302) (w 0x5d423e8389014e 0x294c17a897f0192 0x18ac3558451037a 0x36c2ac80070c3a))) (q (q (w 0x2af46c68567006a 0x295c6ab81bc814f 0x192c323812d053a 0x6046c680a713c2) (w 0xc5406d8b21157a 0x1bc05a40a781ae 0x36340de40d7853a 0x2af401a80a701ae)) (q (w 0x29e0c08b21062a 0x10841c4809b0165 0x36146b28acf0bd6 0x1415283a91aaa) (w 0x4b61ce87a9000e 0x36c0ba80c91809 0x30bc09688c900ea 0x15642b380a7073a)))) (q (q (q (w 0x1d600381810aca 0xa941ef80351741 0x326152896c814f 0x210428287771ae1) (w 0x29cc07b8847074a 0x1544602884901ce 0x29c06e84d709ba 0x280c4258829030e)) (q (w 0x389c61780c900ee 0x1400380751542 0x332203ac53b0302 0x24841e98127072e) (w 0xd4116407789be 0x61c03b83df014e 0x389c06482a51096 0x1de5508c2f0302))) (q (q (w 0x14a40e4872f1041 0x1a9c2cf884d18aa 0x15941ef864b1aca 0xea441e831f0ace) (w 0x355422480750622 0xe7446483a5054a 0x29e1d3883f00ee 0x41c18683fb1b79)) (q (w 0x32629480270e5e 0x263463b8adf0135 0x2d4059816f00ce 0x191406484228137) (w 0x20fc61b80e71aae 0x20f46b782f51282 0x18c04d8297158a 0x2c8418a803501ae))))) (q (q (q (q (w 0x159c1ef80750302 0x9204dc0770aca 0x107c08388c10f0e 0xd1c4a081210062) (w 0xa5415287e501be 0x30bc60883a707be 0x60404d839d014e 0x159c2ac856500ea)) (q (w 0x2bb4426407580ee 0x216203bc1bf0392 0x83c03b830918ce 0xaec294872f1246) (w 0xe9c41f81810b46 0x15942b383df073a 0x105c422409b909e 0x2c944238499021e))) (q (q (w 0x212429d81c9109a 0x512053c84f081e 0x27f401e81350e46 0xc241868079001a) (w 0x1e2413a8271134e 0x160442c87190e5e 0x213c10788490a52 0x216413683d3063e)) (q (w 0x604053884f041e 0x20f4427820f0a76 0x20fc420809b0752 0xf7c428839d074e) (w 0x1d42ac85650ace 0x141435c409b874a 0x21ec1a88854814f 0xe9c18f830d014e)))) (q (q (q (w 0x25cc1038b668193 0x9b442a88590b8e 0x211c06483d31b32 0x1cbc0e4839d0302) (w 0x20fc29687a10a52 0x2ef443040c9874e 0x4b61ce83d304da 0x13e423c849711e1)) (q (w 0x4b418f830d01ce 0x1e24064802507ea 0x72429485810e5e 0x21341d289231082) (w 0x20fc29d81810e2e 0xf7c42885591092 0xe9c2fa85650ace 0x131c06381208193))) (q (q (w 0x39c08584f91022 0x724613830f063e 0xaec0c085290e5e 0x4b664681dc818f) (w 0x31c42683fb0f0d 0x1f40cb40c787be 0x184437a8ddd040a 0x164c2fa85970f36)) (q (w 0xfa4702884480fb 0x9342c9842500fa 0x26ac2508dd114ce 0x14ec42080c7108e) (w 0x94442481510766 0x1df43b685290e32 0x14b43e485810f12 0x26c0648923074a)))))) (q (q (q (q (q (w 0x15941d3883f00ea 0x302203ec5670ab2 0x4b204dc0031832 0x1f442540c7874e) (w 0x3262b183150ac6 0x2212096c1931061 0x4b6347812d193a 0x31f4098c1871095)) (q (w 0x28e461240c98192 0x3220a2c0c91c4e 0x30a0a4c145152e 0x21241a680330aa2) (w 0xe6c1cb821b037a 0x58e1d2884106e6 0x13c4187832b1815 0x4946bd80e710aa))) (q (q (w 0x64e16e85290e5e 0x4ac103894f006a 0x1e3c1b08849025e 0x1b7442088290436) (w 0x71c187421b8a52 0x13e436880e7045b 0x2f6424b84a7108e 0x14a439782bb014a)) (q (w 0x211a11fc587041a 0x125c252884d15d2 0x39c18780c10392 0x253c01a8193024a) (w 0x34fc0da823f1092 0x161c1068d7b10aa 0x86c1be815302b6 0x20a429d82dd068e)))) (q (q (q (w 0x20f4294872f0b02 0xe9442082bb0752 0x52455083a7107e 0x3060c080c9028a) (w 0x7242d181ff1099 0xd4461389d5037e 0x6f414c83d3063e 0x1b740b186210182)) (q (w 0xea441e85290e5e 0x20fc1d288410576 0x52403a8aa1074e 0x3060a280c90302) (w 0x312a0a2c57d183d 0x1dd42458d93099e 0x155c065891e8293 0x135435b415b90ca))) (q (q (w 0x128433141638936 0x7fe36787510327 0x86e56e8dd90161 0xc3c11fc72f0a51) (w 0xbe017811c84ff 0x2ae2145c329077d 0x1d3c1de42958942 0x2f0436d430b8a52)) (q (w 0xcae29d8aa88623 0x60a1b3c3a906cd 0x27ea1c4cc251472 0x210c3fc858304ee) (w 0x2c821c8c079131a 0x15c39843e99316 0x105e00f80cd0012 0xb9412f81c30671))))) (q (q (q (q (w 0x1f8c3f68233128e 0x4141c881090b06 0x1e44268059082e 0x20f413b801f05fe) (w 0x1fe40ca80cd1802 0x323a02cc3a71086 0x5c1f8823303ca 0xf3c12e825f0a06)) (q (w 0x1de44a382e508be 0x14b42c187e30fda 0x1fe424b819504ee 0x211c2d283a71086) (w 0x24ec41e807901ce 0x11b4004805700b2 0x5e066801f1802 0x9dc5a288d51051))) (q (q (w 0x300408287f9107a 0x210c066801f131a 0xa45aa4059874e 0x11fa19cc0091ab6) (w 0x1de41e7839187c2 0x125c42383f18a5a 0x19e4261441781ce 0x11ec22386a11592)) (q (w 0x1de41e783e10112 0x108642384970a5a 0xd14210801707e1 0x39c42582af10aa) (w 0x356c07c8847092e 0x16420b43f1819a 0x1661d5884107e2 0xce41f8cbdf08bd)))) (q (q (q (w 0x125c0738059125a 0xfc202cc847019a 0xfc642388550a0a 0x171422f894b0d31) (w 0xa45cc88550e16 0x39c49681050672 0xe9c42180cd092e 0x25d202cc059108e)) (q (w 0x14b43bc83cf07c2 0x211c02c8d5b075e 0x2f4202cc0e7092e 0x212429d80a50ac6) (w 0xeac25c88410b12 0x16408080fd092e 0x4140ec8786820b 0x164080800909e6))) (q (q (w 0x11fa082cca3019a 0x41442584f3002e 0x24279890300b2 0x5e06680590202) (w 0x5da02cc5c50c85 0x1602080c05100b6 0x1b1c08341059532 0x5da00bc017019a)) (q (w 0x33545d843398336 0x33447b8008882f 0x2182210c01709e6 0x404550445199aa) (w 0x2b1c1ef41018302 0x224240843d00a2 0x210c61b8b5680a3 0x13cc4ba443d90a2))))))) (q (q (q (q (q (q (w 0x11fa22fc0170842 0x13cc210845f0122 0x10865db8017802e 0x5d222fc01709e9) (w 0x66c1d383390d52 0x1e8460185b488f7 0x282c2c9884d0a5a 0x12061d2883d074e)) (q (w 0x20fc42081c9146d 0x126629686d7109a 0x20f41d383a50902 0xea407383e114ea) (w 0xc083845f002e 0x1db423a4481874e 0x310c24dc581108a 0x13d41f089230973))) (q (q (w 0x49c01988030987 0x157449081bd098e 0xce41ca8399004a 0xf74036897702ea) (w 0x248a19cc19b07b2 0xe9c27985c10932 0x20f2261c4c301ce 0x12c1f0826b0972)) (q (w 0x12bc23d84f5009e 0x41c19c83df0986 0xe9c00181030902 0x7e470e85611006) (w 0xdc019820103e6 0xc08181190902 0x131c0124037874e 0x19c1d482aa8097)))) (q (q (q (w 0x383c558817500d6 0x40c0cd8119006e 0x248201bc3a70006 0x66c01b812713fe) (w 0xde1d380030206 0xe94027c7b10931 0x21a2100c3a7004a 0x20f42d1809b14de)) (q (w 0x2194264859e8137 0x80422583a50136 0x310c02f846307be 0x37fc41e809702f6) (w 0xe9c143806b047a 0x8060cd83d304da 0x26a143ccb91c61 0xe9c00184410c4e))) (q (q (w 0xce60b785348137 0x5ec58687f50845 0xa1c1d2809b0672 0x7ec13680e10226) (w 0xf4c06f81bd051a 0x5ea04dc19b022a 0xf7a143c06d07a2 0x8141d28287009e)) (q (w 0xe9c294871904ba 0x97a027c19b01ce 0x1db438c847519be 0xf841fd85810a52) (w 0x1b440183df0846 0x13c012817b0b16 0x20f404b8c430136 0x6f431081fb051a))))) (q (q (q (q (w 0x39c1e9826d0402 0x454240819b020e 0xdc07080df0226 0x13e1d380030206) (w 0x20fc036c4511099 0x26e41e8c43074e 0x2ac404d83fb0bc9 0x1db423988448137)) (q (w 0x8a402f84250b02 0x200c41e8c43012e 0x23d41f084b88403 0x110c02f846b0c0a) (w 0x25c41e8cdb0402 0xf7c41f806d1006 0x20f4621858b0136 0x2ac41cc819b074e))) (q (q (w 0x120408383a9070e 0xc08180e10226 0x13c0b68171074e 0xa7c5d0406d806e) (w 0x13c558816d00da 0xc08180370226 0x33546f84037874e 0x1b641e8c43009f)) (q (w 0x213204bc5290e32 0xf8424d409b90c2 0xe9c41f809b0b82 0x9b441e8c431006) (w 0x5a42c5816d87a6 0x7ec14681ef024e 0xd3431083d303f2 0xaec42041718336)))) (q (q (q (w 0x5f40f7c02509e2 0x504073831f022a 0x163c0b6417d827e 0x66c1558e0d02fa) (w 0xe9c0b8800303ba 0x4540f7814a82db 0x5b20bec0e7063e 0x66c0be83d30752)) (q (w 0xdc0a0813f073a 0xc08381030902 0x5b61d3883f074e 0xf7c3d889cd012d) (w 0x3840de809b08d6 0x33e4093894102d2 0x3834136804d02da 0x310c41f817d07a6))) (q (q (w 0x5c41d4819b107a 0x12041ce810700b6 0x40c01b8141027e 0x2aa02dc3a70006) (w 0x52a04bc1190792 0x2b406f8035157a 0x16c04b8dff037a 0x5c402680530336)) (q (w 0xdc0a0813f073a 0xe9c00181030902 0x16e1ce83d2806f 0x25e0cd834d0542) (w 0x26e00180391281 0x107c27a85590095 0xf641ed8ce5024e 0xa6c0de80df0136)))))) (q (q (q (q (q (w 0x2ac40cd8e0f054a 0x5040be883e8097 0x24841d2806b02ea 0x25c558804b022a) (w 0x40c0cd8481006e 0xde1d38003020e 0xdec69c404b917e 0x4bc09587eb0d8a)) (q (w 0x7040e38bd70576 0x25e0758d3c80d7 0x36ea04dc3e308e9 0x6fc1f085ab0b8a) (w 0xcb404b8bcf1166 0x1df4294872f1022 0x389c0b940eb8b02 0x21ec4a941039096))) (q (q (w 0x194208ac811108e 0x5a642a81198a76 0x1a244238b5501d5 0x5b61828a1281d7) (w 0x5c6586813d02f1 0xf0c0bec26d1aa9 0x75c62b41ef8652 0x111441289be83f7)) (q (w 0x154455a42019972 0xa3632985888453 0x2c52150c5e111f5 0xaae55c84f10cda) (w 0x196a19cc0250ca1 0x1eda1c3c5af09f6 0x2dc21e4c6191a16 0x263c27c43d18962)))) (q (q (q (w 0xc461dc831087c7 0x8e413c82731585 0x6160c287b88847 0x114604180810d89) (w 0xa5617082e90529 0x3752170cabb05f1 0x141435d446b8742 0x12065bb885488f7)) (q (w 0xada0b5c50702d5 0xade2bc86cf0826 0x2b62170c2e10c3d 0x7f409044139856) (w 0x67606d819d1032 0x22dc0feca6f1211 0x3dc27c4499907a 0x12c61b983608937))) (q (q (w 0x1ee2015c02b00c1 0x125c56040619752 0x25a261cc1b0973 0x12f406a44cf8392) (w 0x137e5e2852881ab 0x13ce435883d1322 0xda0f0c3ad03c1 0xe5c20e4037800e)) (q (w 0x14e0298d18875b 0x210441482770df9 0x20f433488430ff2 0xf041ae825c883b) (w 0x2442ac841c89f7 0xeac1d38d1b08fa 0x25d2048c4470a6a 0x14c048441d87ee))))) (q (q (q (q (w 0x1fe413b8df08123 0x210a2a8c83d1086 0x2a7c421456194fe 0x15a647586da8acb) (w 0x30ec0b2869d12a1 0x21522bcc84707c2 0x21443fc884d136a 0x5943bd897d0afb)) (q (w 0x215441e884b0a0a 0x179414d864c8bcb 0x232409283511242 0x211c0c0832f07d2) (w 0x30ec1f08091020e 0x10340038497083e 0xa6e68c80890006 0x60e0c088810305))) (q (q (w 0x60c48b829b0a71 0x111c20683db083e 0x1c08381810112 0x76468c80910006) (w 0xa6e0c089168307 0x14d4197841d0a91 0x2dbc62e440d888e 0x111c0c1840d1c4e)) (q (w 0x2c320c1cd190112 0x22471385350df6 0x60e22381831a32 0x60c2c6854f0711) (w 0x60e68c80890302 0xe262a684470a69 0x7662568e3903b1 0x14e2206c08919a9)))) (q (q (q (w 0x21520ecc44703b2 0x211c2c089270206 0x29dc537804e8207 0x31741ef84670206) (w 0xcbc41e847907ee 0xe2468c808900f2 0x14d426b853b03b2 0x1032027c4470a72)) (q (w 0x1c64434826d1312 0xcbc41e80030a52 0x2440ec8d1900f2 0x212a027c04f088e) (w 0x220443d844d11c2 0x2fbc61d841f12ca 0x41c42383890306 0x1c57280910006))) (q (q (w 0x253c29c84d703b2 0x11e422385350ab2 0x2242ac83a5035e 0x111c29a83891a32) (w 0x1df42bc404f809e 0x11e41f085b50f4a 0x20fc425884d0392 0x268c2c9865d107a)) (q (w 0x2b9424b804f0db2 0x1541c481d90a72 0x111c00380031a32 0xe029832f0122) (w 0x13e0018e2b0011 0x25ca029ccb90a65 0x1fc12e408995c2 0x22e463f409184ee)))))))) (q (q (q (q (q (q (q (w 0x41e5c98bfe8207 0x13a42c285cd166d 0x2d5435c418381da 0x7662188212835f) (w 0x1161b0804506c5 0x84e4b282cf1239 0x5fa197cd17009d 0x86a1b1c06f0742)) (q (w 0x31dc6278d070302 0x2ca10dc5771642 0xedc1b043898066 0x14a436b86dd19ba) (w 0x2eaa206c2bb0a5a 0x15ec4d5441d8086 0xf9c67385808863 0x88e1118d8e888f))) (q (q (w 0x13ac18f85c50481 0x9062928a130e52 0x2bdc172841b0bad 0x1d143c883c10786) (w 0x190449289dc8837 0x14ec2a087bb1052 0x214458186db0a4a 0x119e39c8810889b)) (q (w 0x13a64e789190515 0x13ae1cf8abd0d09 0x1b6a112c53b0449 0x1db4241847308ae) (w 0xb417a44578b02 0xa5c10d454981f6 0x1f44e28b048437 0x20fc42a88cd030e)))) (q (q (q (w 0x61c1ce8577074e 0x15e60e4830c8a9f 0x1ae42e28acf10a1 0x20744c645859166) (w 0x21322c6c0b10032 0x309a2dac1c9055a 0x248c2c685b5047e 0xd3c515806f0532)) (q (w 0x23241d3883f063e 0x42c187423f8302 0x1cbc085c2bb184e 0x213a2c6c5b50a52) (w 0x1e411389a71a3a 0x9446ff879300d2 0x17b22dac5290e32 0x1a8435181bd0cf2))) (q (q (w 0x19ec6b845d794d6 0x7242da42cb8596 0x2f8c0f98c29109a 0xb2c0de829f016a) (w 0x1c43c9898d097a 0x37fc491858d0bae 0x61c1d28841047e 0xe9c41f81811192)) (q (w 0x11d20f9c54f0aee 0x1ca43b685c51bfa 0x97c0df823f8b02 0x218438c884d0597) (w 0x214458183490a52 0x6f41e9844904da 0x21141d3883f1562 0x15dc0c3892303e6))))) (q (q (q (q (w 0xd262a78a2b0302 0xa7c224c92507a5 0x61c1d98a2b0692 0x6042a785771192) (w 0x1cec4518e128693 0x940ad85530b3e 0x62071c9db01c6 0x42c0e4884d1626)) (q (w 0x2f3429480e70e5e 0xa646ff831f01c6 0x6ec0db839900de 0x21041d489230692) (w 0x7cc4648187074a 0xe9c41f81810a9e 0xd3c1e940198aee 0xbac6b840e3853e))) (q (q (w 0x64408410b85ee 0x81c106899e8033 0x217c00c884a830f 0x646a081308033) (w 0x6463e88c88033 0x7ce01b80088033 0xd3461f804b0249 0xbae0c080190066)) (q (w 0xf4c0a5811b0165 0x36c1b181bc85ef 0xd3e01180088693 0x2ac21b1c70102f5) (w 0xbac0de454f85d6 0x6042a783d3068e 0xd3c5a745538032 0x2d21a7c009005a)))) (q (q (q (w 0xd3c0a081750236 0xf4c00c855300de 0x5c21a7c1810a9e 0xd3c07b80db1912) (w 0x5c60c080190a9e 0x6f4037844f18a5 0x2af21a7c0f701b6 0x2d2227c14b16d6)) (q (w 0x53c1b1454f82de 0x113c08d854f05ee 0x12c1e98347069e 0x641e98347069e) (w 0x2ac40b882eb0302 0x28d208dc3a505d6 0x3dc090417181f6 0xdc09042f781be))) (q (q (w 0x37c0b882f70012 0x60400c81bd068e 0xde08d829905d6 0x72404480e70619) (w 0x3dc4a78b508113 0x32e43da891f07f6 0x43c57c88488237 0x1c5c15688450236)) (q (w 0x1cbc3d08089109a 0x1604294852d0f12 0x39c343411b9052 0xaec06084f10d62) (w 0xe9c41f831f0236 0xa641e9835110aa 0xe9442083a9107a 0x6431081bd0302)))))) (q (q (q (q (q (w 0x46e63e884b006e 0x6f408d8c2f10a1 0xf1408dc0190c42 0xbae1cd811a8533) (w 0x49c32780dd13b1 0xe9401983a70186 0x46c01b8181037a 0x37600c829905d6)) (q (w 0x4a45e88bf10185 0x21040198373112a 0xdc0c081bd074a 0x6414c82eb0236) (w 0x30e1d3883f01ba 0x3767018b910b41 0xa9408dc39707a5 0x30c0c08019068e))) (q (q (w 0xd1c0c0811a8533 0x213208dc0190186 0x195c64085930be6 0x1ac4359866d0c26) (w 0xe9c41f82bb0182 0x320442642eb90aa 0x2a7416a86130e2e 0xbec0b842f7872e)) (q (w 0x30417586b103ba 0x14b43dd87c905ee 0xe5c6bd88550a4a 0x46c13682931082) (w 0xd1c0dc83a70302 0xa6442880190186 0x195a01bc3a5006e 0x250a061cd3f1a92)))) (q (q (q (w 0x165c05b865705b6 0x1b54366879d0d8a 0x5340e081c71a86 0x242412f820d040e) (w 0x14b438c87c904ba 0x2184420884d0a52 0x7ca08dc2dd107e 0x4845ae817181ee)) (q (w 0x20f462180df068e 0xe9c41e83a50236 0xe541e9826d01be 0xd1c63e80371c4e) (w 0x46e1d481810032 0x3ec490802f0379 0x389c0b88018805f 0x389a0b8cc7d006e))) (q (q (w 0xe946d141b99a4a 0x4740fc83d283e7 0x1f0c4e041f9869a 0x2406881f91032) (w 0x5fc02681f302e2 0x389c00c818102f2 0x482026cc7d006e 0x5c455881f3869a)) (q (w 0x389c0268399005e 0x6408d8c7d006e 0x24cc713404d8302 0x5c40dc812083f3) (w 0x640c08399005e 0x46c63e80371c4e 0x744c383de8243 0xbc039811f0062))))) (q (q (q (q (w 0x5e40bf81f901f6 0x640c0804d0242 0x46c63e80371c4e 0xc607d8c5a805f) (w 0xe2026c41f09f9 0x640c0804d03e6 0x60408f8171006e 0x2af201cc01902e2)) (q (w 0x60401780390062 0x31f401b8e270032 0x30bc39083d2805f 0x1f947138181073a) (w 0x31f401b80190236 0x13f400e8cf88073 0xd44591804b024a 0x6401780db0302))) (q (q (w 0xbe63e80371c4e 0x6600c80fb02e1 0x12e4018c43190d 0x1db402582ad0af9) (w 0xf8429285810f76 0xe400c802f09fa 0x31f401b83a9107a 0x21ca00ccc7d1096)) (q (w 0x3ca017c8ab03fa 0x265201bc0010dd6 0x1bc1ef81bd07fa 0x8c056403980e2) (w 0x2c82011c181005a 0x604011804b8b1e 0x163c18a40238032 0x640c08023009b)))) (q (q (q (w 0x1360c0804c8047 0x5bc01840738032 0xe2018c5910aba 0x1524092811f01c2) (w 0x3ec0188b21005a 0x640c0802300e6 0x8c2c78aa08047 0xfaa011c0190302)) (q (w 0x14c2018c31510be 0x2201cc4bb027a 0x2a84011803918f6 0x177456c40fb8032) (w 0x9b41338861109a 0x2b405a883d00f2 0x2403381810436 0xc5401a8aa10046))) (q (q (w 0x46e17f80191642 0x11d432183e11385 0x2b405a807904da 0x1db408d88510916) (w 0x212c29285810f76 0x8c00480670302 0x2c8418a80351542 0x20f208dc019108a)) (q (w 0x9b430786b5005e 0x92406b8079010e 0xd1405680b5047a 0x13f409281bd07f6) (w 0x20fc07e81d31672 0xd403381810236 0xc5908315161a 0x2a84011800901f6))))))) (q (q (q (q (q (w 0x2dac58640878032 0x3ec04380f701b6 0x645908aa1062a 0x12ec09e8144810f) (w 0x9fa07dc0191542 0x3f441f82bb00ee 0x7dc41e812501ce 0x6f401a80ab0512)) (q (w 0x3846cf85a307be 0x15c220805301be 0x19c08081410896 0x60407d80090ab2) (w 0x2c8455083150046 0x1de04380191082 0x6433240878536 0x213a03bc077010e))) (q (q (w 0x2252043c841169a 0xedc5e640ab97a2 0x34471e40fb912a 0x6442141019032) (w 0x48621089ee8237 0x5be00c81810095 0xf7a0b8c08f1079 0x24058897900e2)) (q (w 0x8c0c0805d04c6 0x5bc04780191542 0x12f4034800880bb 0x165418c8a0b07be) (w 0x18fc309860d109e 0xebc02e826b04da 0x25cc52581bf0b26 0xf840f088510b8e)))) (q (q (q (w 0x1eec011808f08fe 0x5bc29687a10a4a 0x17663e884d10aa 0xec40dcc2af1095) (w 0x215402e80190046 0x2064004405d98fa 0x2a8402e80351336 0x8c00c818118fa)) (q (w 0x640b7803102de 0x20f41d7883e8063 0x173c337865680bb 0xf9456b883f0576) (w 0x185430b8a4b07c2 0x5be29687a10b2a 0x2bec205810109ed 0x29a422183d90012))) (q (q (w 0x2a8401181810c16 0x17ea080c0191642 0x5be2ca842d02de 0x1ae434a84d30a2d) (w 0x22141dd84850912 0x184c5168c810c7a 0x171c0b7884f0202 0x21242d0810909c6)) (q (w 0x14943eb87bb10aa 0x21345b289a513a6 0x31f400c8841108a 0x214403b803100e6) (w 0x184c665877e8203 0x213c2ca842d0bf6 0x168403a88171556 0x21345b289d31092))))) (q (q (q (q (w 0x6463e8101108a 0x16ca080c03100ee 0x367c0de416f81ee 0x2b417a81f7029e) (w 0x102c20f8125016a 0x1dc012818109fa 0x1cc0b7800900ce 0x40433480230062)) (q (w 0x20f20f0c0191642 0x9b4144807910c2 0x37c08980b5015a 0xcc59f41f380ce) (w 0x5dc0bf814f015a 0x3f441f81f302ef 0x2134004806703c2 0x19a401181811642))) (q (q (w 0x5bc03b80250032 0x164401880730202 0x6040188101004a 0xd455e403180ee) (w 0x2a8418a81811336 0x5bc00440739642 0xc54011802500e6 0x1ce00c81810b1e)) (q (w 0x163c55087ff1579 0x40603980190302 0x3f418f8bcd107d 0x205450286a301ce) (w 0x25c401a87871032 0x8c0398101022e 0x163c18a8b211542 0x1a8a039c0190302)))) (q (w 0x2f3418f8ac90cc2 0x281407380fd107e 0x2dac26041018046 0x3dc06d897909f2) (w 0xc545908aa10202 0x3446d241018032 0x36c4bc84f907be 0xd181ee)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,14698537099),(11,14161666199),(12,14429986849),(13,1085494517279801526),(17,14429511713),(18,995415378846400626),(20,136903090692231),(21,3033010250484760710086934307056586841747759118),(23,70730425426523139070091278),(24,1117019165855006753),(27,3172948079714691530758),(28,8117553798961654112403),(29,1040449725517127830),(33,284759156212289103443089768486),(34,1414163272303001611),(37,105563854864417),(38,12886147105),(39,1058466873409659014),(40,64080706283422559432220811),(41,990912328974418034),(44,1657452763560935472),(45,869295894964732061),(46,442414),(48,284745856257174233466464870422),(49,16712081580),(50,16174653495),(52,113813211979915),(53,34760565182894980355907613),(54,91282754872015458261123216),(57,75264118768699951364399137),(58,132506185343009),(59,120410953170977),(61,767611684168065468537604784168),(62,8265136746652936970273),(67,1053944571412996122),(68,7261870225915882372859095769604143),(69,435807790716356108556700885127),(72,11142189240628413808657),(73,113809051148334),(75,11437526309087280939033),(76,13577312604388663763017),(77,826971452515142071626267508750),(81,13577853039091116417041),(82,50583642456090),(83,4464621029226963460152),(85,8043483040905179914295),(87,8080597252170094690443),(96,121506504794145),(97,4126059831970073725397927969633190445918314540),(99,7121289984850552684678),(100,14832304161),(104,544758604427789899019886682257),(105,66499000275189672045895722),(106,64986330538815023928729714),(107,8892109854235006476424),(108,134156593750204),(110,596758130448736629617025425523),(113,9187347846800874930321),(117,117657945710647),(125,34759015656392787813941270),(127,16175169641),(128,5050889511435226857711867615731745),(129,517972787999858726),(130,47834259308566),(131,104580422126690152271659034),(133,115461137539186),(135,128657490829387),(138,529893348547263388981547106336),(140,16711041117),(141,14428930081),(144,14430101705),(145,7416419864085382987911),(150,1008911880117485601),(152,123155772538913),(155,2139948428184489377798),(162,986403780001218593),(164,68623768606604394096035635098511138895),(165,544759510679549847462585991314),(166,15503081578),(167,981886983751221391),(173,8338914727845095194738),(176,134155586912370),(177,517967839459205205),(178,1540279456911474758),(180,8053997661),(181,12986944724889504055321),(182,2398324453952643661847),(184,113809185431598),(185,12987052816778924843040),(187,36558191909940840008919933349398716556),(190,16175161393),(193,6774564996098088503714114320130071),(194,11806208973589243469849),(195,17833574512392270791196678),(196,1116998271174115361),(199,463901001343385614),(200,436897547668365329),(201,6937391256114866212516770131591240),(206,68010010214469245141696659),(215,74959009171303100767199288),(217,18943669410322057190275958781503733807),(218,222104838832168),(220,1035951071879544953),(229,31131758528153741401669642),(231,747804643539490373091471999016),(232,1121523314097250473),(233,55315034689386229911437448),(234,8892371075658583056529),(236,13355924648407215857675),(239,1008920128266493985),(247,96722957958226299228446752),(248,1121524415823880413),(250,1558296054712582170),(253,8671010155020405497970),(255,56826829549478661405584010258208637000),(256,1058466323385409650),(257,136905372786861),(265,9187559539076192452722),(266,856683826994317094600625569815),(267,777516413555760094553181634604),(271,1085496717980688557),(272,129207314800782),(273,1062978719373975691),(274,4464530948985931104288),(276,75264487762128770334032072),(278,11437229051170372370439),(280,52174531574125303540517569615538561070),(282,13429720619805338624043),(287,69821590910728050070388750),(288,4169401053807041183776),(289,279807093454649707523289243680),(290,16711041081),(291,594269253827255157698803646600),(293,136903963025522),(294,1558296054712647754),(295,74962256293718162583183475),(306,1585320401323032608),(321,13577312604387052888081),(323,507612241893141447603477659787),(324,98967926202513),(325,11806461178467179749408),(326,128658364440783),(327,747805852612901954708832616486),(328,1085496718316134569),(330,517963990765641781),(336,75264155572101810371231896),(339,74962293205202014062116979),(340,1080969475833340078),(341,9186996507748172447766),(342,15503909071),(343,1035928528602734689),(347,117269752542751101043810383),(351,4125801216374029101897993369744333886535819274),(352,13355929156955920621615),(353,34456636623030742931537938),(354,34759827421229969580310534),(356,1585320401323098192),(357,747785603363776922936389525518),(358,7084391982655930638369),(359,16711491698),(360,102816350888050),(362,1080992566382862450),(363,819754100241612915),(364,837768498751094899),(368,1085496717980942542),(377,16711909557),(379,911196411584475190588783599664),(380,132506923532469),(382,97863179329587),(389,35738154893360),(392,279803768724200844554167287857),(393,11806425149670160793647),(394,123158188458017),(395,1121523866068074670),(405,12987503185538090393632),(407,129207382008015),(409,292759817054060569),(412,1121516168412774514),(414,16711606453),(415,104580717454789898616406075),(417,75264266216530858271408242),(420,544748025146276650297196699793),(427,8523413693231168536710),(434,616566683747363393474754314394),(435,1062978719843885228),(436,1103502319323422907),(438,436884901674221593),(448,1540279456911376406),(449,2250764014361208225820),(451,7505377983404543734616880419979314),(452,6494015110253986848910),(456,13892698183),(465,132506923311265),(470,136904902713525),(478,1441187618913452080),(479,1441187618913452064),(480,1441187618913386528),(481,1441187618644951072),(484,36574027910973946985898028),(486,1032476752812825342963425402906),(487,1540278906820018198),(488,64987621918987124745617555),(491,220457719136328),(497,986406529585971350),(500,67707483715237151939543073),(503,7261360160768925175141195976376392),(504,1117010361842286614),(505,827042477460455760500823244872),(511,517972787932479526),(513,8634067138824910782578),(518,34759015656392788417978390),(521,1040449724912812182),(523,13577884625315765780527),(525,560805281397815644977811022260677948833824),(526,34760565381062160053256230),(529,4021732517377980375087),(531,27506161805062804009533446),(535,8634067138824709456076),(536,34760196392147388622708762),(538,32039633624114613744893962),(539,6774587278111916776881606179225670),(541,136903291977842),(542,9150666030035836985376),(547,463918595677175822),(548,7121271971551085043776),(550,72543149672335314746998816),(552,1751943688910684175),(554,436899196801646618),(555,436892599731879950),(559,118211393142935),(563,6936660385385115213856),(564,1558295504352788506),(565,8707655931444491165841),(568,1504246261309063238),(569,1504246261309063182),(570,1504246261309030414),(571,1504245711217672206),(573,12987052816778589241376),(576,1116946039740956704),(586,12987016787981905428497),(588,72544183036792158325964814),(589,118211594100883),(591,127008694263922),(593,6936809416135599331503817682403334),(596,8634112159971267207218),(597,56831271426894235342291427456484769871),(599,118211795902578),(600,1414234190802993194),(601,120410819158130),(603,15839232093),(604,1666456670857748530),(607,120410684416114),(609,61481480574048798025138995563043119154),(610,963886882650996851),(611,981901281160478835),(612,8523382168583935721586),(613,4169401059854355226653),(615,93696215596118192817561625),(620,1103501769634365555),(623,30790016876566),(628,299616248522722925113529073690),(629,132504574402717),(630,53332488683552),(631,12987016787981636993041),(632,30790016974870),(633,72544035498902454085812246),(637,6491118808599484406086204083363854),(639,118211594018951),(647,9187518998431128805529),(652,36271058496239748084465688),(657,544983387359035417),(658,413),(659,66528238829624),(660,432),(662,420),(667,72846488553441174274556042),(671,12986944727089064566861),(673,1837521980522823709),(675,3431499767861029175324),(677,16711614569),(680,91282533321924393475112974),(683,1017933926738837618),(688,1080969467712102432),(690,105557143257120),(692,1080943081916432416),(693,12765583798204147130397),(694,100949106403997718168330257),(695,416),(696,12618090910408166268998),(697,12765628834750780792858),(698,29319808829438023770046493),(700,11437445227251558113302),(702,111230326070596808081154095),(704,428),(705,424),(706,7121096300925222060088),(707,517946396431958042),(718,129208120270962),(720,15436898419),(721,15705333875),(724,136905372475561),(726,132506923573441),(729,118207567519858),(732,75264266383184937621291122),(735,70126220951337874474057905),(740,968391028410359922),(742,1504253408134668358),(743,13208413748962376736809),(746,74962293205220706565341299),(755,9187564045973415370897),(756,136905372590272),(760,1080969473349320736),(761,9150666051479267508390),(771,129207784669357),(781,136904701649010),(790,1121528812594897041),(791,1099010266178748588),(793,9150666030035837780000),(795,1013415480013291553),(798,1657386792527921232),(799,1657386792527921200),(800,1657386792527724592),(801,1657386792259289136),(807,118211795632242),(808,16711909490),(812,1121528813869924466),(815,134705409581170),(816,1049465171444646094),(819,53332220182560),(820,12886179873),(821,1017931725836279922),(827,36574175403863393710907425),(828,136905641074802),(829,136905640812658),(830,16443416690),(831,16443154546),(834,1085488469898657973),(835,9150688560678224183411),(840,13245271208861257801798),(841,1693419988130267224),(842,1693419988130267192),(843,1693419988130136120),(844,1693419987324829752),(845,12765664863547799822362),(850,12765561280206010277917),(858,9150666050926625734753),(860,544997684231733304),(862,508960090113040416),(864,11806425149670160719904),(865,136902956515442),(868,216055242899462),(869,218254266155014),(870,213308745809960),(871,1747449987975569480),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,3449143),(877,53332488618016),(878,3547451),(881,3514641),(882,74962256289213461229142160),(883,216057524879400),(884,3186967),(886,3514649),(888,990912328639144093),(890,3318049),(891,218256548134952),(892,220455571390504),(894,292766414593589277),(895,3187043),(897,162181455118376),(900,164380478373928),(901,136349642924089),(904,707149264137044102),(905,36573585112554983955726376),(906,1121528814138458288),(907,15772475506),(908,3547439),(911,34456378341592113233592338),(914,3383607),(916,62129386946608),(919,3547447),(921,3383611),(923,132506923270261),(924,6936520760599708434457),(926,13208332681418425950255),(928,108202661326189092844003375),(929,2332704912893443004169322554933273),(931,129204227498030),(932,544999334170386520),(933,9187564043226314096814),(935,3547457),(936,3187015),(937,842271545871089778),(938,218258695880776),(939,222656742391880),(940,15101173963),(941,13893189703),(942,224306009833544),(943,986406529451376754),(945,19109802627395240610011181250073182240),(946,136905641001160),(948,34155991682703462462791694),(949,3481935),(950,3514703),(951,13872496542212319518776),(952,264946674421302480245042307086),(953,103915392925853),(954,3383639),(956,3449175),(958,3514711),(961,990912328974811250),(962,3948067152569081397327),(964,3514715),(965,1121528813870293106),(966,7464226349789387355817909219360840),(967,32989308665882),(970,279807093454708262015361998880),(971,126455515504777),(972,1843400),(975,3383655),(976,3449191),(977,3481959),(979,1035941177348661382),(980,16712081601),(981,16712081615),(982,124259244089458),(983,481935743771099215),(984,1040451375120064627),(985,123707944271905),(988,11806208973589243494429),(991,14764908605),(992,544971292731113504),(993,896308694488260742),(994,544988887132012576),(995,1058466323318284403),(996,3449203),(1000,85771571175457),(1004,544988887400448032),(1005,968390482010407111),(1008,36573880323514957748928556),(1009,292764765259038737),(1010,132504104632497),(1011,508960090381549647),(1012,3383631),(1013,481918149437308975),(1014,35738154827808),(1015,569517102945257196904988704902),(1016,8671010166567827783815),(1017,123154966519841),(1019,1053963273782313099),(1021,91280983714334314741415950),(1022,1116998272918454304),(1023,981902930159935603),(1026,4243215057748501389391),(1027,1121525513388925042),(1029,436899197002973213),(1033,1116998272919207993),(1036,7932820613957418115208),(1038,968387732828217458),(1039,8670938105125499658439),(1040,11437819058456290058278),(1041,8855256894083166822423),(1043,3800385095994014294027),(1046,968389380820852888),(1051,517972787932512298),(1052,14430126151),(1065,136901345615986),(1067,12322934001327489499206),(1068,26391433527334),(1071,15100780689),(1072,463901001410535438),(1073,990912325082046578),(1075,32989308600346),(1078,4464621008333423632416),(1083,1121520564580032626),(1084,747788327911550634073107324966),(1085,117659959230487),(1092,7084401006901038776476),(1093,127008022667399),(1094,1116992767508578336),(1096,986400482003206258),(1097,508942496047685664),(1098,517946946456313882),(1100,36574212409954727564607520),(1102,9150666050919712956463),(1103,9150593986729276547159),(1104,136904365719666),(1106,12618608887587232473170),(1108,105565331071033),(1110,67706930240855147390500897),(1111,11437373171306787553299),(1112,132504104575091),(1113,66527433523256),(1117,277330306866150151540777033775),(1118,1117025211356913779),(1121,124256962101362),(1122,36574175444400737622622240),(1123,544997684231667760),(1124,123155504037921),(1125,113813010899089),(1126,136349643186265),(1130,15100780697),(1132,3383599),(1133,8117553791813754781834),(1134,127243907148985244444270679),(1135,4464580488031405129753),(1137,463919145969901590),(1138,1117022462577901683),(1140,36573843430029008950460454),(1141,131951059804241),(1142,136905372737650),(1143,6936484731804904448048),(1144,1558357077675171922),(1145,1058466873409683663),(1148,67707963330605608711839777),(1150,4021867640762111950892),(1151,11142297321521979711530),(1152,11806425149669892284448),(1154,15200626076826045120544),(1155,8338874179505261527154),(1157,11142671148878353784846),(1158,11142671185715952746510),(1159,1121511768487010418),(1160,11437526296992653131814),(1161,129207381893308),(1162,12986944727088460570656),(1165,16175161576),(1167,120410952876146),(1169,1581102),(1170,12684861504),(1171,3514721),(1172,279803768576604373966018437152),(1173,124257364779122),(1175,15533194368767754649647),(1176,986374640459989126),(1178,11142090152090762821673),(1179,594281949282553230761127018528),(1180,3416379),(1181,127008023109834),(1182,15101305032),(1183,120410416455834),(1186,15101288608),(1187,3481903),(1188,1697887849535553558),(1190,8154442783509445722226),(1191,14832853192),(1195,128650578813027),(1196,100949475365906288218857486),(1198,136903963148402),(1199,3416411),(1200,136905372278937),(1201,118211393167502),(1202,16712007794),(1203,6125540257300004097690147737665578),(1204,1121525515335155826),(1205,113652751966364216383176756),(1206,16174915760),(1207,1072075721242671580855396352014),(1209,13208413754460270542886),(1213,544988887400505424),(1214,3481969),(1216,6774587279018832520536411041497158),(1217,127007485730951),(1218,57181517660198),(1222,113809252556943),(1223,986406530055766216),(1225,616564261504849560192244039702),(1227,15100805277),(1229,7637672708777528352904),(1230,481917599077490714),(1231,1918659564040838266886),(1232,32340684347767820887670790),(1233,1058472919582457970),(1234,3416435),(1235,11142315338119445266446),(1236,11437765008663691845682),(1237,517964540790104090),(1238,129207784136843),(1239,15101075613),(1240,129207784038539),(1241,96718529974000387191210001),(1243,132506923581610),(1244,134156593750236),(1245,16175038637),(1247,120410617757896),(1251,34760565381070958293868591),(1252,3481963),(1253,15839494325),(1255,11585073225236054728730),(1256,109411771653779054783848495),(1257,3416427),(1258,1117021913157574771),(1262,14765490285),(1263,12765664862997775466522),(1264,132506990731465),(1265,6494015110253986848908),(1266,74962293133148819010527347),(1267,1058466323049865370),(1268,136903493386397),(1269,83568722632727),(1270,127007486189710),(1272,1117025213437550707),(1273,8080281956762583310425),(1274,1117025214578606280),(1275,1121530463741853896),(1276,486447589735653418),(1277,1914056233065988110),(1278,17833685210871661313736710),(1280,16712081639),(1281,16174645368),(1283,129757137436840),(1284,129207314800838),(1286,1013429777086955635),(1287,16712106153),(1288,1121525511442636914),(1289,35737886392352),(1290,16712081589),(1291,1085497268139204777),(1292,1121525514999611506),(1293,136905372786864),(1294,16174678121),(1295,16174096433),(1296,58035302359057819988443286),(1297,932353986396430481),(1298,14765433011),(1299,129207784562893),(1300,8892393606853006991505),(1301,136902151184556),(1302,13577312604388730871887),(1303,12987052816778052313120),(1304,1035925232752582790),(1305,8670987639222433071242),(1308,15101075609),(1309,9187577553474702426318),(1310,9187577559522016379086),(1311,8892398117600668303566),(1313,13893189767),(1314,136904365981810),(1315,111225344855148633803726895),(1316,136903896244412),(1318,11142887295272188502030),(1319,136904701657257),(1320,11142887365091176865806),(1322,1121498023584923801),(1324,103367400792108542871592982),(1325,8523413671236775043210),(1326,131954281414705),(1329,1058466323049701515),(1330,13208990287230585815110),(1331,12618009843415447429145),(1336,100949475365906288218857546),(1340,96718234826095207838384153),(1341,1499182),(1342,136355616964813),(1344,1053962173465329862),(1345,1099010266179010764),(1347,26297235985448724523532298),(1348,58830449360938),(1349,195164521971718),(1350,4206317070394803175430),(1351,123709823361169),(1353,299615645461891771489036132384),(1354,72846488039968136470396960),(1355,15100747921),(1357,66194370657973198062354454),(1358,129754990026866),(1359,35738154893344),(1360,123158188490785),(1362,120410818969754),(1363,134155184070813),(1364,12987016787981905813536),(1366,120959232548978),(1367,3911169165215450349574),(1369,136903963017330),(1370,9187559541275551695048),(1371,1121526064285843656),(1372,63779392602162),(1374,14832697501),(1375,1085497268072054941),(1376,1666456664415027250),(1377,4132561606655254822952),(1378,132503232192657),(1381,1085494518957662409),(1382,132506990485703),(1383,132506721984657),(1384,103375480398456633684475911),(1385,13577884581332616077360),(1386,986405980031524979),(1389,120410818887794),(1393,1630361895557636173),(1394,8080637785666051260531),(1395,198465338834984),(1397,11585257889863609835570),(1398,127008761258150),(1399,9187577554025263587538),(1400,136901278662770),(1401,1085496717242679497),(1402,1040451924674601102),(1403,12987016787981637378080),(1404,12765583798203610259485),(1405,118207768879242),(1406,120958427046002),(1407,7896026202250874249295),(1408,1121528264315601077),(1409,131955220553809),(1411,1666466566462398514),(1412,702611573675876394),(1414,121510733349021),(1415,132506923311249),(1416,8560329705972183711912),(1417,127008023060630),(1419,11585037196439035723823),(1420,1121523315976560841),(1421,1121520015226912882),(1422,129207381868717),(1423,136901614207129),(1424,123158188392481),(1425,136904768495769),(1426,1040453024588947570),(1427,129757137608861),(1428,120959232352365),(1429,134155184070837),(1430,121510397894811),(1432,911193692718559914615343013959),(1433,12618090910408166268950),(1434,129207381631133),(1435,1837521980254511180),(1436,6752269527285920612497),(1437,9187239745015581425809),(1438,136905640738984),(1439,12684951709),(1440,117110606110834),(1441,16711852201),(1443,1121528809977520273),(1444,16376365229),(1445,130306826453197),(1446,481918149437284378),(1448,8117553796211801292946),(1450,136349643120727),(1451,508942495779250208),(1452,1612345298024603689),(1453,16712007861),(1454,14430101639),(1455,136905305669845),(1456,134156190752941),(1457,986399382491603098),(1458,3408064),(1460,111829881547431942942285874),(1461,7416298266895443984529),(1462,129207784562827),(1463,127007486197961),(1465,14499649802025552191560),(1466,12953559208),(1467,544988887064903712),(1468,1842034374364004401),(1469,134155184119965),(1470,13892698187),(1471,1121523315976298665),(1472,127006881923177),(1473,1116998272918356000),(1474,60755311652693745165607057),(1475,129206509478030),(1476,129206509478086),(1477,16712081577),(1478,9187446934790850691186),(1479,11142342363015744405542),(1480,1085496718316282025),(1482,1666430276136091730),(1483,4787193425973100968219013121548428),(1485,16175161513),(1486,109412029908202684592807978),(1487,56826413324833400894414988),(1489,136904701190297),(1490,292766964819165209),(1491,130306021105862),(1493,517973337956999210),(1494,113812943519879),(1495,131954280636463),(1496,13577884625315765780528),(1497,109416420787241579843117103),(1498,3506368),(1500,108203325485551235583762470),(1501,16711614645),(1502,13893156879),(1503,108208011521560239842902054),(1505,120906233092572646318964786),(1507,1062978718434410635),(1508,12322933991431280402446),(1509,1843419),(1511,12618117929805699014681),(1512,119857236893723),(1513,118211392749703),(1514,12618009843414642122777),(1515,4243233054552609906714),(1517,968390482010407062),(1518,1819489987075645487),(1520,8560329705972183736463),(1522,113812742463633),(1523,517963990832963606),(1525,8154420248466060157078),(1526,279794095989347741577211330592),(1528,120410953392282),(1529,106109784743975),(1530,1531950),(1531,85771571437601),(1532,1117015858796429344),(1533,120410617741466),(1534,1360178899908419598),(1535,124258908258418),(1539,6125438744705404038538038238920710),(1540,8523413684433464967302),(1542,6789122481387425939603),(1543,1630427866859126826),(1546,1040455773166624934),(1548,1040449725651321031),(1549,69823804979453883109982342),(1552,111829918476942290041921591),(1555,11437499272096421175334),(1557,128107534688406),(1561,864757652599996448),(1562,67707963330606158870315041),(1563,136352328237113),(1565,1049465171377447046),(1568,16175169705),(1569,113259361722383),(1570,123152886276175),(1572,8670987648569691291822),(1573,12618036865563303231567),(1574,85768417058849),(1576,164378196393990),(1578,134155586650226),(1580,995415378779332754),(1584,129207784399021),(1585,129207784300717),(1588,1085496718316142761),(1589,12322906976431257542726),(1594,1080969473349353504),(1596,136905037152370),(1598,1843233),(1601,108202698242195238399959087),(1602,1085466478122467473),(1604,7416460396482029322385),(1609,914332989407846546),(1610,136905036890226),(1611,123699420700731),(1612,134155184021661),(1615,106113677393936),(1616,869283246352506959),(1618,1823999081979174918),(1619,8707921672960638042284),(1621,134155519623325),(1622,12618554794363924963398),(1623,1098979471732318311),(1625,129206508986507),(1628,120410953375858),(1629,132505916514461),(1630,106113677795356),(1632,126451555590243),(1633,102816485367922),(1640,12685107368),(1642,131951059410991),(1643,1117025214175707245),(1645,136904701386921),(1646,11437499272096421175318),(1648,91277847448039477437923375),(1649,75264524642109965081100456),(1652,85768014356507),(1654,1630433370859986986),(1657,869298093987987513),(1661,1121498024188764299),(1662,16711614581),(1664,1058466322848080019),(1665,594269253716565678909459382412),(1670,7859263322892843270280),(1671,111834272426527463511351346),(1672,6125540256393235927987932551790632),(1673,13208337187768711438383),(1675,129207314800775),(1678,129206509478058),(1679,1085496717511073962),(1680,1117025214511497415),(1681,111834272426527470155358258),(1685,15053088153034193207368),(1688,112443752355270242096021554),(1689,55314997849942927288221841),(1695,11437526291494759424041),(1696,15101075601),(1698,15089846512297909043206),(1699,1010267275124060900622499700743),(1701,7504788693721075031186426613301288),(1703,8195009592078595304595239553302568),(1704,950361788171845811),(1705,1085496717577912488),(1706,16175161520),(1708,127006882013353),(1710,7416419864085382987921),(1711,16375324733),(1713,1639371844329496620),(1714,132506654941360),(1715,2877773149089082458118),(1716,1121523314298642585),(1718,1085495617529675945),(1720,134154512908402),(1722,1121512869139513513),(1724,136905573703833),(1725,16711590041),(1729,1058470171474780360),(1739,16712114290),(1740,16711614578),(1742,136905372786872),(1743,8117346603139205382289),(1749,8117382631936224346265),(1751,6789217058629136621718),(1753,132506654679185),(1755,5903665248452677296264),(1763,113643491624268673533354039),(1765,1121530463137374361),(1766,7859141725703172726934),(1767,129757070459037),(1768,111829881506892948957519927),(1771,124259109585010),(1774,1824007880823758854),(1775,752700490988200218579823820816),(1779,108203104088588605979025455),(1790,127558852329543),(1791,869295894763380881),(1793,8892389113697733558444),(1797,132506654875817),(1805,1040455771018895529),(1807,126457662332999),(1808,109412029908191688335450154),(1812,11142698173774585741350),(1813,1058466873409659027),(1816,120410617389210),(1818,134155184078957),(1819,55616380669045303061651592),(1822,48362825755862776908226697),(1823,14094090326),(1827,1117025214175805640),(1828,614091105900292572029304602831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f426c83e114c9 0x2cfc0a5411789f2 0x1e8408b811302df 0x213c01985950a5a) (w 0x3440048cb31336 0x2a8401181010ffe 0x1cc18a884d1642 0x640c0858f1082)) (q (w 0x1cc32880770062 0xc6018884100ee 0x6045b58abd01a1 0x2062039c0db01ee) (w 0x2c840ce84fd0f86 0x8c00c818100e6 0x1ce00c866901ee 0xab401287b11579))) (q (q (w 0x31f4550803100ee 0xd1428741018032 0x676144883c822f 0x5fc27c80e1098d) (w 0x225407d837301ce 0x2cfc0bd417f8302 0x20fc08d817f0252 0x1dc0c08ba3022e)) (q (w 0x1cc00480671082 0x4045908aa10046 0x45e018801918fa 0x33740998013006d) (w 0xaec194817f1222 0x424271883f0236 0x24033803d1082 0x2c84550802300e6)))) (q (q (q (w 0x2124294872f0202 0xde00c8c7d00ee 0x13e426380e102dd 0x1dc0c080fd1672) (w 0x1cc63e8b211542 0x215201ec1010032 0xde01e8117006e 0x5da01ec2971079)) (q (w 0x2403380770302 0x2c84550802300e6 0x3f6080801918fa 0x1264017848b0ee1) (w 0x20f44d182a3109e 0x1e402b8055167e 0x2d4056826d0512 0x212442081810226))) (q (q (w 0xc4156884500ee 0x8c039800900ce 0x3f406f80371642 0xbe00c8c7d1542) (w 0xcc05a81f70249 0x19c0c0802f167e 0x2c8401180730012 0xbe00c8c7d1542)) (q (w 0x6f41ef8249172d 0x2b40588033006a 0x3840178c35029e 0x19c08080fd01be) (w 0x31f45508b210012 0x1dc01180190302 0xbe00c804d00e6 0x2401a80571b6d))))) (q (q (q (q (w 0x14c3af849b161a 0x8c0c081431972 0x645908aa1062a 0x36c06a4031805e) (w 0x8c00487530276 0x645508315005e 0x941c98c34806f 0x1c011805f07d2)) (q (w 0xdc033813f0062 0x64550802f1642 0x37c1c5817480bf 0x1de01980ac80e7) (w 0x1cc10e8055037a 0xdc09f8b2100ce 0xbc00c83151542 0x1f6c02840b18302))) (q (q (w 0x5d4143802501c2 0x1dc0de838f02f6 0x1cc058805f00ae 0xc401b813f00ce) (w 0x2a8418a802f0302 0xdc2018c0191642 0x15e1d5803785ae 0x2e7c004813f043a)) (q (w 0x6040dd806f071e 0x2a8418a802f0046 0x17e01880191642 0x604017807300ad) (w 0x4fc00380310726 0xbc00c83151542 0x1c02a80ac800f 0x4fc03981bd0066)))) (q (q (q (w 0x2a8418a802f0302 0x1e02f80191642 0x1cc0de8033023d 0x2409d80f701b6) (w 0xbc0118181000e 0x645908aa1062a 0xb1c1e8400780be 0x2dac01983df037a)) (q (w 0x206409d80f701b6 0x1c03380710012 0xc545508b2100be 0xbc01180190302) (w 0x1144366400798fa 0x8e18f86a28033 0x213a017c2ed02e9 0xc641e884117ae))) (q (q (w 0x216427d803f0395 0x14a438c85250e8a 0x15e55681bc80ab 0xcb402fca1d1165) (w 0x1ce10388fc80df 0x1de405846f15f1 0x4440ab815f139d 0x1cb439386ed1272)) (q (w 0x441ff40ad99ba 0x7a449a400f801e 0x25942f0894e8023 0x74441e40b18ca2) (w 0xc3c15882fc816b 0x13b206ac1c90e82 0xddc4b340df844a 0x3de1bb83c081c3)))))) (q (q (q (q (q (w 0x7fa07ec59d05c1 0x199c3be85710822 0x2122080c58109da 0x211c4268845100a) (w 0x44e3c5862c8223 0x21c208bcd9716c1 0x195c32a82bb0942 0x4fe215824c8237)) (q (w 0x33740a7c3b50461 0x286c14b87f882af 0x57e4228b03091a 0x2cda0b7c34b1b5d) (w 0x17a09fc57b027e 0x2314428417584da 0x5de4218855186e 0x21520bdc4930ccd))) (q (q (w 0xee4421417f9772 0x29a0e5c2bb06c2 0x109a0e8c855186e 0x141444c41e189a6) (w 0x7ce265882883d3 0x7de33f839f01b1 0x7e6158849717fd 0x166a0fec70300f5)) (q (w 0xcdc0c241ff9516 0x86e30e8abe830b 0x211a10eccbb140d 0x1d3c1e04225855a) (w 0x31a432a826d0f9a 0x8c610e866d06e6 0x355415385b71445 0x9261d785d51236)))) (q (q (q (w 0x2af435884eb0d0d 0x32ec57e81bc84c7 0x2a407a8bea84cf 0x11fc17c881b07be) (w 0x2418f83371712 0x2a542db8ac51306 0x35541538cb313c2 0x187445388831236)) (q (w 0x9242c740a9913e 0x6fc03c89a68493 0x872135c5c308fe 0x136c0a5421d8c3a) (w 0x13e43d880d1098e 0x141411240d18332 0x122c20d86428297 0x1d1407b827f8f76))) (q (q (w 0x18741d7853681ef 0xcba143c003088a 0x6fc7144289929e 0xa5e0168d0c8527) (w 0x50429980af131d 0x27c44c7842e8533 0x173214dc5a31596 0x1932151c4611662)) (q (w 0x2672153c5dd0b7e 0x26fc09484251c42 0xb1e24b820f17f6 0x32e42ac8a3f0c95) (w 0x218c3fb800885af 0x6a16dccb90ab2 0x164c62a42eb87f6 0x6e1fb801a85eb))))) (q (q (q (q (w 0x2bd217ec35f061d 0x14443c64319811e 0x1e3219bc7bb0a1a 0x1af45548a2f0a1a) (w 0x358c54443478916 0x1f4c698835b0bfa 0xdd41bb86d50f6e 0x17f21a6c52d0f92)) (q (w 0x40a105c20b0472 0x284c1a681eb03c6 0x1d521a7c595153e 0x258c1ef43638a7a) (w 0x1b543e9896a8717 0x167c3d68e48871f 0xf7c615864c872b 0xe663e0826d12da))) (q (q (w 0xe6e30e8af313e9 0x2433e8bad1c8d 0x14ec197416182c2 0x32e41cd432f82e6) (w 0xa245668478873f 0x1f62144c4450c3a 0xcde29286bd066e 0xebe1ea845b0f19)) (q (w 0x1c42385090ced 0xa5e14b8008878b 0x36ac08e83410691 0x4f406d8e3d01ea) (w 0xc540c081df0012 0x4760018b211542 0x1eec3de814911b9 0x2e2c32c41498a0a)))) (q (q (q (w 0x19ec1a5869e8683 0xf4632f8a208697 0xf5619282810785 0x2ba1f2c31f1b39) (w 0x8f46aa40af8282 0x28f211ec9b71c06 0x264a1f4ccb91b2e 0x13d407381bf092e)) (q (w 0x17841fd8b130b82 0x1a840b3888887d7 0x2fc425684e10c4a 0xf7c55b86811492) (w 0x125c5774167929e 0x164c32b865b0cda 0x2a0c5a586ac87f7 0x195c32d866d092e))) (q (q (w 0x13f42568c1887fb 0x75c0de440b89f2 0x104633c86a083af 0x106e0df8b811165) (w 0x107e1078a8d1511 0x2822210c5590181 0x972213cb0d07ee 0x61e2948719030e)) (q (w 0x9b412984b107a5 0x10be3368ab88857 0x82a220c425083d 0x2e9c540420b8b32) (w 0x156459344438c96 0x113c6768534889f 0x9c44fe445b8ab2 0x33cc186427584ea))))))) (q (q (q (q (q (q (w 0x11be67081c904da 0x1b6a217c497085d 0x5ea1d7c491075e 0xbf40c7417b8a22) (w 0xfb44d042fd8392 0x172c15e82b5083a 0x14943dd83ae890b 0xfd422f8bda875f)) (q (w 0x12bc1ef43f587be 0x39c43d812109f2 0x12fc2d08a3288bf 0x279c110898d011e) (w 0x16a244c003088a 0xd7c184805b863e 0x1cbc430818f04da 0x21340e48bd10a52))) (q (q (w 0x12660068d668923 0x4d41d4883d0922 0x11b405c88411092 0x1b546a34491813a) (w 0x23fc008827104ea 0xc3c16f82bb06be 0x20f417e81c9061a 0x212442883a9026a)) (q (w 0x1cbc38c8841109a 0x2c3c29687a10a52 0x4a424484910bea 0x196c2c98c488023) (w 0x279c1108497011e 0x3bc5578dd085fb 0xec5e984c286bf 0x1694073835f108e)))) (q (q (q (w 0xb9c0c3403b8576 0x1b842cb80850cae 0x10ac36986cb0f3a 0xc3c18f81e5038e) (w 0xea441e803b19ba 0xbf44248133026a 0x442d2814d0576 0x1b7439783a70bea)) (q (w 0x210429687c90a52 0x46094846d013a 0x21601f80b90931 0x2cc1ef80351021) (w 0x211c24b843914ce 0x155c6eb8bff08fa 0x21418782b10576 0x33840c7826d00f2))) (q (q (w 0xea441e820f0392 0x213c236809d1082 0x11ba0c3c59f109a 0x83c0c78085124a) (w 0x61c5e883a9107a 0x16043be83b3109a 0x2104294872f0e32 0x213c425846d013a)) (q (w 0x1ac22041878022 0xf7c4148b6f025e 0xdcc49f845b154a 0x269c0e38307162e) (w 0x1c6423680b9010a 0x15bc4e985290dba 0x83c2d28129013a 0xc7c21540b9907a))))) (q (q (q (q (w 0xbf629486dd09e2 0x83c2b789d308b5 0x4a4420883d06bf 0x27f43ce820a8857) (w 0x71c17e806b0da6 0x1c6448689a703c6 0x20f42b789d30a52 0x2c5c1b98aa48883)) (q (w 0x13746b844918dba 0xac415d84b30a66 0x110403c8af50922 0x10ac414812f0256) (w 0x14a41d4883d0172 0x1694094884f1082 0xa5460a88468173 0x18e436d42958b46))) (q (q (w 0x107c2cc85210582 0x8dc14281b5052a 0x377458b879b0e3a 0x78c0df81c7060e) (w 0xecc042890d134e 0x14a436e871908da 0x1694427856f13a6 0x21641e81350266)) (q (w 0x27f415d879b0415 0x78c0e382fd1bba 0x14a438c890d134e 0x20f409a856f13a6) (w 0xc34136805a8417 0x82c6b381c704b6 0xea441e820f010a 0x21245e88133026a)))) (q (q (q (w 0x213c0c385a50172 0x14a439787190022 0x212c236809d1082 0x215459188108023) (w 0x16dc423832f17aa 0x164c39e884d0802 0x249c3be883d1892 0xf8429687a10b02)) (q (w 0x212c50483a900b7 0x7d404c8362810b 0xe1421286130e7e 0xb9442886110c1a) (w 0x309c11e8205040e 0xecc2d088950b0e 0x213441e81c91082 0xfe43888c888267))) (q (q (w 0xe2c23f83df10f6 0x32cc07383a7170e 0x9d40778846830f 0xf4c18f83090b66) (w 0x21840c7826d041a 0x21440c38079131a 0xe740998b41161e 0x1cbc2c0878902a2)) (q (w 0x210429287bb0a52 0x21341d4883d0392 0x139c71f413381ce 0x15ac2a0849709da) (w 0x16043c481331052 0x212c07384551082 0x4ce00880851092 0x215442882f70379)))))) (q (q (q (q (q (w 0x366413682a5053e 0x61e1ce8dff07a6 0xf8442a897310a1 0x125c23c843b161e) (w 0x20a457c856b084a 0x1eec2c08789030e 0xc7c29687a10a4a 0xc3c18682b10576)) (q (w 0x1cbc42681c90266 0x212442588410a52 0x4ce1d4883d010a 0xee01d80ed0449) (w 0x30c34685750709 0x1bdc39f82bb1a96 0x6d436884a705ca 0x33740e381e505ca))) (q (q (w 0x81c106803b061e 0x53444a82bb0b0e 0xea441e81330b4a 0x14a439783a70766) (w 0x21042fa852d0f92 0x4404288491096 0x215428285848077 0x211c43d83d306a2)) (q (w 0x11bc0ad826d0606 0xe9c426859f19c2 0x2104294872f0e32 0xb046ef8694810b) (w 0x164c33688550e36 0x2ffc6b8843b0dce 0x12fc11b81e30602 0x1e44c6890d134e)))) (q (q (q (w 0x1c641d98adb15ea 0x274c29287d70a52 0xac441e809d0ade 0x214061c8410566) (w 0x2f5c4ce8b4d06e6 0x213c00888411096 0x21601d83a9107a 0x63c24c8433020d)) (q (w 0x2f5c426859f08de 0x267415c82b1041e 0x4ce30984b6820f 0x10cc0fa81c78bfe) (w 0x212418389a70932 0x71a105c2b9041e 0x211c1f881730a3a 0xab442a88491096))) (q (q (w 0x14ec05241c7909e 0x71c21d895d092e 0x15bc4e98581124e 0xdcc083820b1092) (w 0x83c4ce8b4d0562 0x11b4420884917ae 0x1cbc38c85810f12 0x2742b789d30a52)) (q (w 0x440428923109e 0xea404a40118076 0xee00182211a2e 0x14ec36d861d11d5) (w 0x164c32d849711e6 0x161c10286110c1e 0x210429687c90576 0x2acc42a4085888a))))) (q (q (q (q (w 0x211c29d832f163a 0x249c14482010ad2 0x1b6a04ac4450b02 0x5644d3825b0142) (w 0x2c5c22d882900d6 0x1b7438c8923041e 0x1fe42b789d30a52 0x212c42082bb0252)) (q (w 0x2ddc5014107909e 0x3354050884700ca 0x167c670818f02b6 0x83c3fc83a7109a) (w 0x6c2b441c79082 0xfc412583428037 0x12fc42382d301de 0x14c55686d3092e))) (q (q (w 0x6c29d85430a66 0x20a4097812b038e 0x103c491820f08b6 0x1c641d3893f1122) (w 0x21042b789d30a52 0x89200dc1290076 0x8962c0892702e6 0x164c2128a5b08f9)) (q (w 0x6a11bc2c10bfe 0x212c01d884f020e 0x2f5c491401b8022 0x9443098236820f) (w 0x14ec1124237841e 0x8dc64a86b310aa 0x248c5a681c706e6 0x15bc4e985290e32)))) (q (q (q (w 0x6c08388410006 0x2104425803b109e 0x14ec594401b8022 0x202c36d86411052) (w 0x1eec475885119aa 0x12dc112403b8a4a 0x3742d0885516ea 0x187411e87a91162)) (q (w 0x944424884b0076 0x4400d82379246 0x164c07f85b084b7 0x1e8401d861d047a) (w 0x21340e482510a5a 0x212c12d89230e2e 0x3fe008801b1092 0x16540e480430e79))) (q (q (w 0x14b43d0884d1766 0x10e107856f13a6 0x2ae42ff866d1c69 0x274c29d851f0a42) (w 0x1ea442a425b8ade 0x96c36d822511d6 0x2c5c1b9820f0086 0x210429486dd0576)) (q (w 0x212c42081071246 0x2dda12dc84f1092 0x33840c788470142 0x2104107884d072a) (w 0x382c0de40a190aa 0x284112853b155a 0xec3d4806510aa 0x1fe442485290e32)))))))) (q (q (q (q (q (q (q (w 0x96c13ac9230143 0x4442580ff109e 0x18741b340118036 0xe9c008883e8037) (w 0x2aa41f389808023 0x3fe28185010916 0x1e9a00dc0650035 0x211c09284fd003a)) (q (w 0x1af408680ff1022 0x249c3b6884d108a 0x96e18f80e70b02 0x146c12d801b10a1) (w 0xaec18785a10bea 0x2104294872f184e 0x26212dc84d0392 0xd1c28c8ca70c26))) (q (q (w 0x14ec29e81830c0e 0x2c0c35e8aa9021a 0x21341d485f510a2 0x245429287bb0eda) (w 0x212c2c089271092 0x309c12d82e1108a 0x14a415d872f061e 0x2104425884d0392)) (q (w 0x26600885a11246 0x126a086cb030901 0x2b044d6425b8976 0x112c2978535092e) (w 0x1132142c25b0012 0x24543ab8d4f04e2 0x211c44582851092 0x434466817b1a7e)))) (q (q (q (w 0x16942fa83b310aa 0x14a439788410576 0x1af4268852d0f92 0x249c4288aa90a76) (w 0x6f2144c8450b02 0x1f2417983fb0c0e 0xbf402c42958a5a 0x60c408830f1646)) (q (w 0x1cbc2c0876d0a0e 0x16629287bb0a52 0x336c02c8295108d 0x1af4554853b0512) (w 0x212c04c88511606 0x160449388410576 0x16600888451246 0x164c5ba87370cad))) (q (q (w 0x16400dcb910036 0x210415d852d0f92 0x185c36a40598132 0x1344516875d0ce2) (w 0x5ec2e78ae30cae 0x255c35e8aa90b8e 0x213442888550576 0x16044938841108a)) (q (w 0x1f243d085250f76 0x2662b789d30a5a 0xa2602c8011109e 0x2564281800f0589) (w 0x19b424b8a3b108e 0x76457186570cb6 0xaec35e8aa912ae 0x2104422884d10a2))))) (q (q (q (q (w 0x1f242c089270eda 0x7662b789d30a5a 0x164008884f0512 0x2660ec80988513) (w 0xfca144c2891095 0x212408782b70ea2 0xa6214ac5810eda 0xa54063800915da)) (q (w 0x5ec423888b01b6 0x168c42a810d119a 0x14ec35e8b030b4a 0x160449388511552) (w 0x277431e40c7908a 0x5e406383170b8a 0x14ec1b981591052 0xaec55483610252))) (q (q (w 0x2144581820f17ae 0xea44918841108a 0x160449385a3109e 0x14943dd85290dba) (w 0x212c14480590022 0x4ac00c89a6818f 0x2f5c035837b06fa 0x14a438c82bb0fd6)) (q (w 0x27443098abe8033 0x4a4107845b1092 0x1fac1b9856f13a6 0x2f5c69f80191052) (w 0x10c294872f0576 0x21542d48ce28033 0x210442280430032 0x168c06383a91246)))) (q (q (q (w 0x441d38059109e 0x53419b884c8033 0x35408240598bea 0x209c45781ff01de) (w 0x17d40e483e70e82 0x14b43d085290e5e 0xb6c12d8c92818f 0x14ec42380530f06)) (q (w 0x1b6c5bb88cd13e6 0x1b6a029c8550d7a 0x2144422805902d2 0x1cf202cc84b1606) (w 0x56c65c85931072 0x14b43d080c7108e 0x21341d388451082 0x99a063c9230e2e))) (q (q (w 0x17144148025142e 0x1d042d88077108e 0x187411e85930e7a 0x21340e488451082) (w 0x16043c488490e2e 0x164063852d0f42 0x16642589230752 0x14c03bc1190db5)) (q (w 0x4cc4fc40c790a2 0xe74424884b0db6 0x2c0c0638937108a 0x213c10788451096) (w 0x27844df40c79082 0xb045448613084a 0x56c65c85930b3e 0x3562b789d3041e)))))) (q (q (q (q (q (w 0x25b45678d6d0379 0x1fe42018aad054a 0x2ddc0b9848d0a76 0x19442a80d5108e) (w 0x211449183a70f52 0x3564208581124e 0xe7454e87e50c95 0x27e457c86131052)) (q (w 0x1e2406a8849021e 0x213c10780c70b02 0x2104425884500b2 0x20fc00880191246) (w 0x67c0424011874e 0xc29a88db0252 0x23c02d4019888a 0x125411087f91412))) (q (q (w 0x160449380190a76 0x66428884b0022 0x124c024849d0869 0x2be42b5858708aa) (w 0x1e244148ce91016 0x67c11b40498b02 0x17d423680110092 0x2124428884b1082)) (q (w 0x171c1f740198032 0x211c156884d12ae 0x13bc23d84d10a8a 0x1fe44758829092a) (w 0x249c23681a50336 0x5ec29687a10b02 0x93c426404990a2 0xcb429186b9108e)))) (q (q (q (w 0x21540248811119a 0x210415d88510b46 0x195c4ab884c8093 0x2a0c55a866d1632) (w 0x125429d88db0872 0x168c0d2819b0ff2 0x1f242c0892710a2 0x10a02dc0030a5a)) (q (w 0x21044278923055a 0x4a45f28030810b 0x5ac54d83e111d6 0x211c43d850717aa) (w 0xe9c02d8811010a 0x249c3be88410576 0x6442580490b02 0x1094465405b8022))) (q (q (w 0x20a45e88af90062 0x16043c48841033e 0x255c32b40319092 0xab44fb884d0cda) (w 0x21629687c90ffe 0x202c414819b022a 0x16c424803111d6 0x12442082bb074e)) (q (w 0x6600880191096 0x211c426888b0509 0x214442a810d066e 0x14ec29687c9108a) (w 0xc62fa8b030db6 0x96c350842f16a1 0x13942cb865a8093 0x140c3ab84370f36))))) (q (q (q (q (w 0xd44024884701fe 0x202c2a288490062 0x249c3b6819b1052 0x14ec29687c90b02) (w 0x1af458186db09a2 0x1262fa884510a2 0x67c2a38cd51209 0x19d202dc85102a2)) (q (w 0x39c55c8cdd05ce 0xf8427a84fd092e 0x15141eb84370f9e 0x149415d805b1052) (w 0x14a439785810eda 0x214435e86db09a2 0x202c65e803a80b7 0x211c1d4883d00b6))) (q (q (w 0x204428385130a2a 0x210415d8b030092 0x17d442288510d7a 0xee00c884b0022) (w 0x20a4491806b10f1 0x210400881a50336 0xec42785290e32 0x19b406940498032)) (q (w 0x6f441e8b49041e 0xeb466d82950752 0x204446685070a26 0x210404c85a50092) (w 0x14ec42288510d7a 0x644258b030db6 0x34a00cc03b109e 0x20f410787eb0f7e)))) (q (q (q (w 0x212201dc2bb0752 0x23ac04a88291016 0x1612024c1a50336 0x2134372805b865a) (w 0x1c5c42a88cd1022 0x640088049074e 0x21346578d128093 0x164c1e587a110a2)) (q (w 0x28646cb852d1246 0x441d3804912d2 0x212c00c80590032 0x66c13a89368093) (w 0x211c466815b034a 0x441d381e91132 0x21442cf884f0032 0x16642688550092))) (q (q (w 0x184c40881a5082d 0x14ec1e386b30e72 0x31c29282250f76 0x20f4024801110aa) (w 0x12600c80590752 0x1664508d511489 0x12400883cb1b31 0x4200cc84b0032)) (q (w 0x248a024c0190746 0x119a035c8410086 0x282047c19b073a 0x14a438c8923038e) (w 0x256024884f00d6 0x69440888cd00b5 0x1943d48a03012a 0x16e42680190022))))))) (q (q (q (q (q (q (w 0x211c424806b02b5 0x20a424684811016 0xe9c0d2819b0ff2 0x1242cf884f0022) (w 0x643d4805b108a 0x1fe42e28ace812b 0x233419681911166 0x1ea450180951022)) (q (w 0x16c422801900ca 0x1940478a0280b7 0xa9a047c0190022 0x2ab44f285a307ee) (w 0x212470581bd072e 0xe9c112853b0a82 0xa6a04aca030f52 0x99414a88470a76))) (q (q (w 0x1fe42468bf90902 0x21142c089270b4a 0x2044466806e8133 0xa52037c2a5034a) (w 0x2fe4240826501aa 0x1bc3fc8099091a 0x249c04a8845145e 0x12442780110b02)) (q (w 0x280c3d4805b0b4a 0x23c414801900ca 0x357c35240119096 0x6641488490156) (w 0x14b439787a10111 0x22ca024c9230a52 0x171c02488470a16 0x6a4408832d109a)))) (q (q (q (w 0x12642a88510b1e 0xe1a02dc06b109d 0x255c15d8cdd01ce 0x1f243d085290e5e) (w 0x124008406f8a5a 0x111400188da8113 0x33546218860811f 0x68c04780959246)) (q (w 0x21346a0854d128a 0x28609087988133 0x2c6c063c3cd1355 0x28404a40d3908e) (w 0x163c0d18bd101a6 0x35042b780991092 0xff204ac841109a 0xeb402c89570576))) (q (q (w 0x26642083a70a9a 0x26bc0508bd101a5 0x26442488410ade 0x167c29687c9109a) (w 0x33450640a1812a 0xf8427e84f51636 0x123c3c28c6b108e 0x26442480a1108a)) (q (w 0x21344278d410ff2 0x16043b6859f10a2 0x25604a852d0f92 0xc32044c0110112) (w 0x29f422f832d17e6 0x213451c806b1022 0x14a4397884f10aa 0x26a2035c3a70b5a))))) (q (q (q (q (w 0x2f441d4846903f2 0x16c0ad8849021e 0x68c4088aff065a 0x1ac422858f0352) (w 0x160429487890e5e 0xe9c420884d10aa 0x4404485ad0b3e 0x102a035c0890f52)) (q (w 0x211c07383c71226 0xaec2a6852309e2 0x204419688410e2e 0x22642a858f0352) (w 0x21ec5aa80ad0e85 0xcb442083a7108e 0xaa04cc8551022 0x1cbc1bd80e91a7e))) (q (q (w 0x328466a8c430dc6 0x160429480ab09e2 0x26415688451246 0xcb4044884917a2) (w 0x6ac64f88111052 0xaec2c781a90346 0x1ac00885770e2e 0xae42a88511082)) (q (w 0x3aa036c3a900d9 0x6ac0368855055a 0x14a438c858f0352 0xae03580110056) (w 0x89a036c25103b9 0x944115408984a2 0x28612883b08133 0x20f2055c2691079)))) (q (q (q (w 0x94458840ad9196 0x34e1288a32819b 0x306a06ac2511811 0x944681410d84a2) (w 0x46612885d4822b 0x8f2090c2511891 0x944518413384a2 0x56e128879682b3)) (q (w 0x20f20b4c2510e95 0x318c41e416b96fe 0x66e12882a88323 0x91a045c08b1079) (w 0x9443fd419f84a2 0x6ae12884f2834b 0x20f20e3c2510aa1 0x94406e415f82be))) (q (q (w 0x776111883c81bb 0x20f20f4c25107a1 0x94405441f98522 0x30e12880c28153) (w 0x211a0ffc3191079 0x4845df4223800e 0x14b43d089230392 0x89e42680070b42)) (q (w 0x253c68080c51911 0xc7c0c3808f028e 0x1f5c2be86990912 0x20442d8879f0f76) (w 0x72409088df0b26 0x14140c080031246 0x215442885c70446 0x444258227109a)))))) (q (q (q (q (q (w 0x23a434883c8811f 0x8e449181c91906 0x2c0c0a48a2d0c86 0x17d404788451c3e) (w 0x21442e382230a0a 0x89c28d884d10aa 0x20a2047c0111096 0x18fc57c826d0892)) (q (w 0x18340698613084a 0x261465985930112 0x2d840e4857d177e 0x257c18f866d1246) (w 0x29c3a487bb0f42 0x2124292852d0ade 0xecc42885c7011e 0x213442080070302))) (q (q (w 0x88c42588550a0a 0x2e6c0de408f8022 0x187403a89cb018b 0x23e047801100ca) (w 0x211418f854b1905 0x88c2d08121184e 0x51e42681c91082 0x164c5158caf1309)) (q (w 0x45e6cb8a19022e 0xe9c49181c9028e 0x1e84294872f109a 0x214404780110a5a) (w 0x249403e86b0828f 0x3084063866d17a2 0x212442582230766 0x248c0e48117018f)))) (q (q (q (w 0x14b43e4856f074e 0x21344208851028e 0x23c3d4808f0022 0x25cc03c8390811f) (w 0x248c0e489a7177e 0x213c426800710a2 0x14b43d085290e32 0x2154420808f0022)) (q (w 0x17fc03c8b7c822f 0x248c0e4820f134e 0x21344208c410c26 0x274c2948719109e) (w 0x19455681bd0ade 0x14cc0678bfe828f 0x51c4528497120e 0x1de42cf83a700ea))) (q (q (w 0x16c42a85050a5a 0x88c425808f022e 0x7461d405b8022 0x1fe42218acf0166) (w 0x269c1368079013e 0x60449181c919c2 0x1c64427884d000e 0x44420808f0a52)) (q (w 0x128a00ec05b022e 0x2b4449184870102 0x10b429f8785088e 0x212400e88451c3e) (w 0x212c42a850500b6 0x14943c8884f109a 0x16043b6852d0ef2 0x7604780110446))))) (q (q (q (q (w 0x16e1d382d500b1 0x167c42789230086 0x1ea400e8841011e 0x1284155401d803a) (w 0x48425c88f28087 0x1bd41388d4e811f 0x544492819711de 0x14b43e482230a0a)) (q (w 0x5740aa878e813f 0x27c13d88ee819f 0x1f9c0678829124a 0x31c210808f108a) (w 0x148c39787c91a7e 0xecc294852d0ade 0xaec2fa89230b4a 0x141400e87171082))) (q (q (w 0x23e00882231096 0x187406e8075140d 0x444ea808f10a2 0x215400e87171246) (w 0x38c59e86b0811f 0x27e1d98925166a 0x33e2f087650d41 0x4c206ec3511646)) (q (w 0x108406e88c9013e 0x15bc3e480c70f8e 0x1c5c00381810a5a 0x4400e8841011e) (w 0x20a4094835e811f 0x2f5c3f58153018e 0x1f242b7884f0576 0x125c1f8409f8a5a)))) (q (q (q (w 0x149c2c98303120e 0x184c4ce866d0582 0x113c094813d0d62 0xecc492845b00fa) (w 0x213c1078007074e 0x2154282856f13a6 0x23c04f82231096 0x37600889231082)) (q (w 0x38e4ce81530fd5 0x210405c80c31699 0x5740aa80868173 0x19403a8056810f) (w 0x21c4bd8b031c16 0x20a45fb80e30172 0x74111818101ba 0x27c42a884f1096))) (q (q (w 0x444918841011e 0x11f45f083d280af 0x2114212831f0b8a 0x17fc29386930b26) (w 0x184c33682c113f2 0x249403e86b30d62 0x83c0c083a70766 0x15bc4e985250fae)) (q (w 0x21e111884b0a0a 0x109419f875b0701 0x38c2b983730416 0x2c240c58af90a82) (w 0x213c107882917a2 0x14b43bc85290e32 0x14142b789d312be 0x21c42482231096))))))))) (q (q (q (q (q (q (q (q (w 0x7442a80571092 0x23c491884f1082 0x108401d40578022 0x213c420801d0162) (w 0x7602b808f0022 0x14b43e480c70add 0x1f41b98b088077 0xb043098c79192a)) (q (w 0x1ea401d805b0b26 0x2104427820f1096 0x23c491856f13a6 0x7442480570022) (w 0x164c6e8859c8023 0xe9c008883e803b 0x2dea01dcbcb0023 0x16043c480190ac6))) (q (q (w 0x211c61084a10cda 0x1f244208849055a 0x1ac00887170a5a 0x44035828d0076) (w 0x15e1f0841a8033 0x60402dc58f0021 0x16b402440198032 0x31f401540498022)) (q (w 0x14b43e4801b0022 0x210402487170576 0x4463e806a8037 0x123c03f82ca8057) (w 0x2543fc892304f6 0x443d48d4110a2 0x14a438c8019108a 0x127a00dc01b0033)))) (q (q (q (w 0xec5e880eb020e 0x215402d81a30352 0x4400d8841109e 0xe9c41f80190056) (w 0x9f417481b48023 0x1a5414583af0eae 0x143428883c307aa 0x1ae43a287d70446)) (q (w 0x444218525014e 0xbfc61b88510b8e 0x444258855109a 0x133462540198bea) (w 0x2bdc16482230956 0x1f743f48775124e 0x6e2e386990fae 0x7bc6aa803d1641))) (q (q (w 0x168408c85250e8a 0x64008884310aa 0x7bc29287448057 0x7dc562864a8077) (w 0x210c4258c4d1642 0x14943a281ef0c3a 0x210c42a80190056 0xdd41c740198022)) (q (w 0x2a7c3eb828104fa 0xae19485250f82 0x246a024c5051529 0x16e28288b30b8a) (w 0x20a2035cd2108fd 0x1f62f8837910be 0xec043c843153e 0x6417f8c371086))))) (q (q (q (q (w 0x19a2047c0111082 0x23a04ac181132e 0x6642a801918fa 0x1a8c3508b070cc1) (w 0x28444298af0811f 0x29e0088842813f 0x111411080ab0c21 0x289c5af83df0ffe)) (q (w 0x2c7c6ba40ab8b42 0x6640b789e9037a 0x20a407389eb14ba 0xdcc42087b919ba) (w 0x1d140088a9f1426 0x2c6294872f0a4a 0x5c42d382211959 0x34c430c8bb10c7e))) (q (q (w 0x1b543e787b7166e 0x24143f683770df2 0x212c4268851029e 0xc9419088410576) (w 0x289c05588470162 0x1a242fa85a10322 0x2d944d28939014e 0x1df429287bb0022)) (q (w 0x2205cc0190b02 0x84c40e8cfb0126 0x2e346cc8af1129a 0x325436186250c06) (w 0x2a7a049c6510402 0x28640498373048a 0x13b428083108127 0x21041ba884b10a2)))) (q (q (q (w 0x284c1b9895d0a76 0x24c4238245153e 0x6405382ff0172 0x13e45838a0e8127) (w 0x55c17980e7037a 0x2c0c55482410a76 0x17d44258851108a 0x445b289a51272)) (q (w 0x14a439785250f22 0xaec2d081910032 0x2e605380931082 0x2aa407f818314b1) (w 0x21444228b030d7a 0x2e4423884b109a 0x1db429287910bea 0x2e604985810efa))) (q (q (w 0x2e44258b0300ed 0x2572049c0190126 0x6f205cc53b06e6 0x2122061c16f1676) (w 0x3ec09481450086 0x60406180e7002e 0x31e0c882bb0446 0x81430981cb0c81)) (q (w 0x29c421286110c16 0x212c06388451606 0x2c8411180a70b42 0x24e45508841062a) (w 0x1db429287bb16ca 0x24c42688510b02 0x2a8404f80190022 0x640088093062a)))))) (q (q (q (q (q (w 0xbfc00880a08127 0xf7a049c093018f 0x2d5a06ec7ff16be 0x2ec62840e3848a) (w 0x10400682330432 0x23fc6138309061a 0x49a07dc1c910c2 0x3ec18940ff8e22)) (q (w 0x2bac41740fb84f2 0xde42c485630a9a 0xaec058814f0fda 0x29c42085290dba) (w 0x17d40558a27108e 0x16840c880930032 0x27dc615869c8157 0x13e424b8ab90cda))) (q (q (w 0x23c18f8cdd01ce 0x14a439788410576 0x2ac00c852d0f92 0x17c454b89ea811f) (w 0x2ae294872f19ba 0xde441488d51021 0xc9c0a787ed0163 0x210429486dd0156)) (q (w 0x44053808f108e 0x4404a80930bea 0x201c0de408f8126 0x7d424b84250216) (w 0x21244208bd1014a 0x158c2a685810f12 0x366432882cf0a76 0x31c0498019011e)))) (q (q (q (w 0x24e05d830c811f 0x23c052c06500c5 0x14140bb40198032 0x211c047c8551096) (w 0x2ee0bb884a8157 0x2ae00882ff0155 0x342083c019055a 0x39c414853b0062)) (q (w 0xdcc1bc87d9119a 0x2c0c05d85f109e2 0x22a44258843111a 0x4400c82ff10aa) (w 0x2ac08388410576 0x210c03e888c8063 0xbfc42a88a91082 0xc6018807d8022))) (q (q (w 0xddc1ba81e303f9 0x1cbc54f8a13184e 0x112055c2bb0a52 0x1c1436486e706ee) (w 0x174c3388821039a 0x24e439780ef01da 0x14a427888b30a4e 0x34615d801116ca)) (q (w 0x342083c4271c55 0x169442580d18a0a 0x215445480310446 0x210c420885105fe) (w 0x252085c0110032 0xc408581178022 0x7e43b9821a8063 0x1874024410b80ca))))) (q (q (q (q (w 0x104c68f83e28233 0x24441b081bf040a 0x39c5e887250e66 0x1ee403084e90e8a) (w 0x211c085882906f2 0xbfc42a88a90232 0x42e42582bb1086 0x212c085805b0445)) (q (w 0x42e17f88551152 0x1942b181f91aa5 0x1ec0d882168233 0x4c36887070e1a) (w 0x4ac39287331222 0x1842748745025e 0x46441483790f72 0xaec42a85a50bea))) (q (q (w 0x2104421810b18fa 0x6417f88551152 0x161a018c0310022 0x6d412c86d1007e) (w 0xdd46138d3f12de 0x1cbc07780ed06ee 0x14a427882230616 0x210c5ab82790576)) (q (w 0x215445488511082 0x2b92030c2ff0022 0x184018407b888a 0x1d140f7885480c3) (w 0x42e05380610a4a 0x353a08cc0ef0459 0x4e40a881891a7e 0x46436586d10dde)))) (q (q (q (w 0x1e3c1b08045040e 0x129433680d906e6 0x1f2432d801d0cae 0x14a4296872f0dba) (w 0xaec11185a50bea 0x210401881330b26 0x6400880610216 0x2102018c0190e2e)) (q (w 0x28405385a50156 0x11617f80110032 0x11418f8bbb0379 0x64050816b0322) (w 0x11617f80110062 0xc400883eb02cd 0x101c05a40618032 0xe458e8009037a))) (q (q (w 0x10fc0ee89cb11b6 0x28403086230aaa 0xbfc00880310032 0x189455b40398b26) (w 0x169405540618bc2 0x1a8c03081bc816b 0xc9c4088d7b1746 0x1f1c42080b5063e)) (q (w 0xc400c80a10072 0x11405382ff0022 0x2d2426b8aee8073 0x1863d883df0d02) (w 0x1a8a05acb4307bd 0xc9c05540cf819e 0x3662d28d7b1022 0x16942f180230155))))))) (q (q (q (q (q (q (w 0x118c59a81f28217 0x18943a380610c1e 0x214406c810b037a 0x23c430740d99092) (w 0x18943a383a1096e 0x20446bd8ba3037a 0x1df43c48aeb14ce 0x12843e687cb0dba)) (q (w 0xaec06c8847003a 0x11401c88411092 0xc400c80a1014e 0x7642582ff0022) (w 0x1940fc8b5b0379 0x44050801d0bb6 0x7600c803105fe 0x2d201cc2790c7d))) (q (q (w 0xbfc05040458f62 0x18943a3846a816b 0x35ec0ce8ba3037a 0x4459083151542) (w 0x7600e80190062 0x35ec09680c91931 0x1f2408d40d98d06 0x28400e410b8a5a)) (q (w 0x1a7200ec2ff0022 0x6f434182f303e2 0x7c406640a1949e 0x2840db81910c0e) (w 0x46e5e5801c8143 0xbcc49e8d7b0541 0x19b40854127837a 0x283c095c8470217)))) (q (q (q (w 0x740508593008a 0x64018811b05fe 0xc7c0088564808b 0x244c1b985e30d46) (w 0x7409380450abe 0x4417f80190062 0x188c09586ac825b 0x164c08d80450abe)) (q (w 0xbfc00c801d0142 0x6401881270062 0x11600e801105fe 0x11602280070259) (w 0x211c2c9810b1691 0x28408d804500c2 0xbfc00c8031003a 0x1784085869c824f))) (q (q (w 0x1844238127127a 0xc400e80a10b26 0x11408d82ff0032 0x157c3ac8b1c8063) (w 0x7600e80450062 0x2952018cb79166d 0x37f2022cd9d1746 0x7438b4061837e)) (q (w 0x171c03740198032 0x30dc0478851108e 0x4442a884d1082 0x8a200ec01905fe) (w 0x18ec2d7406f87b6 0x13b441484e50dfa 0xff429d85590db6 0x255c32d88510f42))))) (q (q (q (q (w 0x213a050c52d0f92 0x7400c884b03b2 0x1bc3ed84f48217 0xf6421c89be8237) (w 0x6400484bb0236 0x46e00e8b5d0006 0x29c42680a11095 0xaec08d88470032)) (q (w 0x211a050c10b1082 0x28400e8d0f010a 0x14b43e488410576 0xff200ec10b0032) (w 0xaec6e888490842 0x213c42688410b2a 0x14b43e4801d0446 0x64427401d8032))) (q (q (w 0x15341fe8cc1010b 0x7400c852d0f92 0x27da050c8410576 0x2da433688470ffe) (w 0x217c575410b8cae 0xbfc00886331092 0x46c08588488237 0x29c42680850b2a)) (q (w 0x14b43e485290dba 0x210415d80a1003a 0x4461b8086810b 0xaec691408785fe) (w 0x21c51d852d0f92 0x196c32b84970cda 0x1f2415d884f1982 0x28442080850a5a)))) (q (q (q (w 0x2152042c019003a 0x21e29287450516 0x760428c7d0039 0x268437c82bd1785) (w 0x28656a8ab4810b 0x2ac17f8011186d 0x17dc1b0410b8b4a 0x1eec51680f7076a)) (q (w 0x1a84336865710a2 0x1714422884f1096 0x1b7429282ad0046 0xaec29687c90a52) (w 0x16940558329063e 0x29c420810b0032 0x33f46104023803a 0x14b43e48ad51092))) (q (q (w 0xc407b411b908e 0x114c08d884515ee 0x211c4258851019e 0xc7c29287910046) (w 0x169405583210652 0x7405388410216 0x1a8c05187f88047 0x21444088845152e)) (q (w 0x6429287bb051a 0xc7c0858023064e 0x169405388410156 0x3444284023803a) (w 0x4442a8c371096 0x29c00e85a505fe 0xc601188410446 0x88c09f8d450429)))))) (q (q (q (q (q (w 0x28c1c88cac8147 0x10c07780ed1096 0x2af405088490942 0x2a840b880311632) (w 0x168c008884f0fe6 0x88c00380a7003a 0xaec2c087890efa 0x31f400c80231082)) (q (w 0x22c49840a38046 0xd240de819d1b3e 0x604424842101b2 0x22e18a8aa10fe6) (w 0x4d442b82a3150d 0x3b44ef84d51096 0x3084021842d0f5e 0x5ac428808b0942))) (q (q (w 0x444278031108a 0x88c053801d0b46 0x1e243b685250f76 0x8c42082bb0b02) (w 0x28c00c852d0f92 0x8e0118011012a 0x33a018c0110879 0xc442082ad0236)) (q (w 0x240418f82ff003a 0x29c01185250e8a 0x212c07b88448117 0x14942d282790116) (w 0x8c0188689014e 0x214442082ff003a 0x224c53c80b0803b 0x210442885250e8a)))) (q (q (q (w 0x7601180a7003a 0x1312018c94f06c9 0x38c40bc84db01b6 0x7044cf408b8ab2) (w 0x2e3c1ba837701da 0x2f5c3f5803f081a 0x1c644278a4d041e 0x14a439782bb0232)) (q (w 0x214413c82230032 0x7401180a71082 0x1641768b00803b 0x7400c82ff1142) (w 0x249c1958c788047 0x1b04121874d0c26 0x14ec3098794807f 0xfc1b9895d192a))) (q (q (w 0xe0c117862e807f 0x17844b2405986e6 0x372c59f895d157a 0x11ca055cd970147) (w 0xa0c03f848f0bf2 0x171c015407f8122 0x2104421884d10aa 0xae4288011003a)) (q (w 0x2132048c4d50fc1 0xbfc111884b03a2 0xae428802b0022 0x2c0c18880530529) (w 0x14341ba8a13108a 0x30dc42a817b0296 0x23c42780bb111a 0x210400c88431096))))) (q (q (q (q (w 0xbfc01585a50022 0x2b2029c851003a 0x2af454186ad08ca 0x19b4047c17113da) (w 0x6744f140ad8a4e 0x2d2457e8071037a 0x1f9c29d81811506 0x149c33680ad108a)) (q (w 0x212c42a8c370a0a 0xbfc5508b21062a 0x14c00e802b0446 0x25ea038c0110032) (w 0x19cc16084d50c6a 0x1be437f87cf0b32 0x149c1ba83770d9a 0x371c28283130ba6))) (q (q (w 0x210c4258855186e 0x1f5c3a2822305fe 0x1c42b789d30a4a 0xac2d280111082) (w 0x64029884f003a 0x2e463a402b90a2 0x10440ff40538ad2 0x132c3dc8849063e)) (q (w 0x1d146cb808f1052 0x57c03b40718a4a 0x212c421805300e2 0x8c2cf88410022) (w 0x2144015801d0032 0x2a84051831480a7 0x746cb801100a6 0x6401580230b3e)))) (q (q (q (w 0xfc422402b818e 0xfe421884b10a2 0xaa029c057179d 0x186c2cf405780fa) (w 0x7400c80570046 0x7601581170056 0x17c374850501e5 0x1f041bb826d0d9a)) (q (w 0x1cbc4888013010e 0x7415d84f10a52 0x371c01e8a1c8027 0x2f400982231642) (w 0x19c42ca81c50cb6 0x213c42584a9109a 0x1f5c17f8c3709e2 0x244429687c90a4a))) (q (q (w 0x6400e85290e5e 0xaec053801110aa 0x17142de40139082 0x168c08582231b8e) (w 0x6fc29287d71096 0x64294872f1222 0x5d2011c2bb10aa 0x8c009836d0a2a)) (q (w 0x212c420801d014e 0x4442a82ff186e 0x20a43368caa8027 0x42c1b983790952) (w 0x29c0088019010e 0x31f400988410576 0xd6c27840138026 0xe6408780e70bfe)))))))) (q (q (q (q (w 0x17241fa884505ae 0x25b441488470c26 0x1414466826d0c96 0x37c50989d306f2) (w 0x215417f856f111a 0x21044258c37109e 0x29c008801905fe 0x17a009c013003a)) (q (w 0x21545908505007a 0x4c111884b186e 0x4e00e801105fe 0x29c4208c971119) (w 0x3aa00cc2ff0026 0x1c42a866911aa 0x2d400880130032 0x141406f40138022))) (q (q (w 0xb0415882f48033 0x1ab41b986130fd6 0xf7c33e80238d62 0xae6b2896d157a) (w 0xce201ecae70bb1 0x194501405787d2 0x4c052801c80e3 0xcb402980968027)) (q (w 0x16043be85290e5e 0x14e009805c803b 0x84a02ec013107d 0x253c0504077802e) (w 0x1be1ee806e80fb 0x31f4043c1df0371 0x664092408f90aa 0x1ad4475802d01f2)))) (q (w 0x1c2c41488d51096 0x2d5c46386fd063e 0x2104421884d04f2 0x14c008885110aa) (w 0x25e02e808f00ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(1,14698537099),(3,1761313),(7,517972787932028935),(8,1581242),(9,1523767),(11,14161666199),(12,4464548962834684772384),(13,20106885910747251165523153251834912824),(14,8522940745993075220505),(17,109416789677086507937521711),(18,995415378846400626),(20,136903090692231),(21,7342829033442800290548007785947183),(23,54710497992602620552970380),(24,75264487762128769931346074),(27,465521978768795551508016021619),(28,13577312604388730609711),(29,8892389055965251952672),(30,36271907132028932963270696),(31,616566683378365446756130742304),(33,75259875432023017860251670),(34,1121528813869957273),(36,596758430023459518457370312736),(37,105563854864417),(38,12886147105),(39,1058466873409659014),(40,64080706283422559432220811),(41,1523758),(42,140207136345683326276755943755684906229778),(43,1121528812796493938),(44,604187283353793429863921942556),(45,8892389055967399698488),(46,1523894),(47,1085464275340427320),(48,127558851551271),(49,16712081580),(50,16174653495),(52,113813211979915),(53,9150670557278186889358),(54,819747502366441519),(55,1121528264315855061),(56,16174219319),(57,269902968529905427266192924715),(58,132506185343009),(59,75264487744112172667101298),(61,71032472540147878844317811),(62,616566683747358887126347874419),(63,7464753769368126177029977337618449),(66,4125801216374110231535199050606415046567591942),(67,8486511194034660122657),(68,837764100167647279),(69,542282421675042377043832676467),(71,1117019165318111265),(72,299616854461565931801964609580),(73,11437233557519047376915),(74,15101067297),(75,1117024664419950778),(76,1053936882281431087),(77,826971452515142071626267508750),(79,1121525510368862322),(82,16712081463),(83,1523776),(84,1520415935617376625646042108273414870430166127646421147680),(85,1121523311345606770),(87,986401031759044747),(96,121506504794145),(97,75261978671634284522160273),(98,132506923204780),(100,14832304161),(102,8560329705972183662639),(103,136904701477048),(105,8670987639222432776239),(106,8523413684433464639535),(107,8892109854235006476424),(110,616566683599780431486799937651),(111,4464548963384440586272),(112,411078048215947592297046454630857218318378),(113,9186992021191646371872),(117,117657945710647),(125,435612943369210359391100203294945976967215),(126,8892389116448660373618),(127,55616491367525792491831430),(128,284757040223115862520848039968),(129,517972787999858726),(130,47834259308566),(131,8671010166567827906707),(134,69823804979453883109654575),(135,128657490829387),(136,8486484176286730051672),(137,9187564043222757023858),(138,594269253642724651172554178607),(142,67707963452213796720271393),(144,8670987648569691291695),(145,7416419864085382987911),(153,1085496717980680239),(155,2139948428184489377798),(165,1040445321497026649),(166,15503081578),(172,1035925232282550319),(173,126455045496879),(176,41210956499567602241238179512975442034),(177,517967839459205205),(178,1540279456911474758),(180,9187564043226314096687),(182,2398324453952643661847),(185,12987052816778924843040),(190,16175161393),(191,108208010958545957809872934),(194,11806461178467112427545),(199,463901001343385614),(201,6937391256114866212516770131591240),(205,1080969475833339951),(207,594269253827250646951142686767),(210,91280983579209279060885518),(213,72544035498868365467181078),(215,74959009171303100767199288),(217,18943669410322057190275958781503733807),(227,91282533321924391461052430),(231,747804643539490373091471999016),(233,55315034689386229911437448),(234,8892371075658583056529),(235,1040430481513177223),(239,1008920128266493985),(240,289705475539051487867500118022),(244,4969752435707797175563102075109423),(247,96722957958226299228446752),(253,8671010155020405497970),(256,1058466323385409650),(257,136905372786861),(266,856683826994317094600625569815),(270,1085496717577879709),(271,1085496717980688557),(273,704545),(274,8523328073703642333216),(280,22381931382691479006605939656571324265010551070752),(282,13429720619805338624043),(287,69821590910728050070388750),(288,4169401053807041183776),(292,41210956511948514344768848051442212979),(293,136903963025522),(294,1558296054712647754),(305,614091105199181172742953287795),(309,747785607533313106172325617711),(319,68457675951880885720917222853313921056),(323,8892389109850852245687),(327,747805852612901954708832616486),(329,11142698203465828917290),(331,527426233476203905599208038538),(342,15503909071),(343,1035928528602734689),(351,4125801216374029101897993369744333886535819274),(353,34456636623030742931537938),(354,34759827421229969580310534),(355,896334784510454822244691959855),(358,7084391982655930638369),(359,16711491698),(360,102816350888050),(364,837768498751094899),(373,1085494518219350198),(380,132506923532469),(389,35738154893360),(393,11806425149670160793647),(394,123158188458017),(409,292759817054060569),(412,1121516168412774514),(414,16711606453),(415,104580717454789898616406075),(416,136905372786802),(421,1121523862712033394),(422,60150000983179944355979436267078639656),(423,60150000983179944356001954265081249824),(427,8523413693231168536710),(436,1103502319323422907),(438,436884901674221593),(449,2250764014361208225820),(452,6494015110253986848910),(458,614091105900292572029304561778),(461,9150670557278186954962),(463,74962293205222907803525234),(478,1441187618913452080),(479,1441187618913452064),(480,1441187618913386528),(482,4464621016031213133857),(487,1540278906820018198),(490,11806425149669825126432),(498,136905372786745),(504,1117010361842286614),(506,118211728761036),(511,517972787932479526),(517,1040451924875903126),(526,34760565381062160053256230),(529,4021732517377980375087),(536,34760196392147388622708762),(541,136903291977842),(542,9150666030035836985376),(547,463918595677175822),(552,1751943688910684175),(555,436892599731879950),(568,1504246261309063238),(570,1504246261309030414),(571,1504245711217672206),(578,156548666299549981261885659244764787499046),(591,127008694263922),(599,118211795902578),(603,15839232093),(612,8523382168583935721586),(615,93696215596118192817561625),(623,30790016876566),(629,132504574402717),(630,53332488683552),(639,118211594018951),(658,413),(659,66528238829624),(660,432),(662,420),(673,1837521980522823709),(683,1017933926738837618),(688,1080969467712102432),(694,100949106403997718168330257),(695,416),(696,12618090910408166268998),(698,29319808829438023770046493),(700,11437445227251558113302),(704,428),(705,424),(718,129208120270962),(720,15436898419),(721,15705333875),(732,75264266383184937621291122),(743,13208413748962376736809),(755,9187564045973415370897),(756,136905372590272),(761,9150666051479267508390),(781,136904701649010),(795,1013415480013291553),(800,1657386792527724592),(807,118211795632242),(808,16711909490),(820,12886179873),(821,1017931725836279922),(830,16443416690),(834,1085488469898657973),(841,1693419988130267224),(843,1693419988130136120),(844,1693419987324829752),(845,12765664863547799822362),(871,1747449987975569480),(872,222652312666118),(874,224853617901608),(875,3449143),(888,990912328639144093),(900,164380478373928),(901,136349642924089),(905,36573585112554983955726376),(906,1121528814138458288),(907,15772475506),(908,3547439),(911,34456378341592113233592338),(916,62129386946608),(919,3547447),(935,3547457),(937,842271545871089778),(945,19109802627395240610011181250073182240),(948,34155991682703462462791694),(949,3481935),(950,3514703),(951,13872496542212319518776),(958,3514711),(964,3514715),(976,3449191),(977,3481959),(981,16712081615),(985,123707944271905),(992,544971292731113504),(994,544988887132012576),(996,3449203),(1000,85771571175457),(1004,544988887400448032),(1009,292764765259038737),(1013,481918149437308975),(1014,35738154827808),(1015,569517102945257196904988704902),(1016,8671010166567827783815),(1022,1116998272918454304),(1033,1116998272919207993),(1039,8670938105125499658439),(1041,8855256894083166822423),(1046,968389380820852888),(1051,517972787932512298),(1065,136901345615986),(1068,26391433527334),(1071,15100780689),(1072,463901001410535438),(1075,32989308600346),(1078,4464621008333423632416),(1083,1121520564580032626),(1085,117659959230487),(1097,508942496047685664),(1102,9150666050919712956463),(1104,136904365719666),(1108,105565331071033),(1110,67706930240855147390500897),(1113,66527433523256),(1117,277330306866150151540777033775),(1118,1117025211356913779),(1121,124256962101362),(1126,136349643186265),(1130,15100780697),(1132,3383599),(1137,463919145969901590),(1138,1117022462577901683),(1140,36573843430029008950460454),(1142,136905372737650),(1148,67707963330605608711839777),(1151,11142297321521979711530),(1152,11806425149669892284448),(1157,11142671148878353784846),(1159,1121511768487010418),(1160,11437526296992653131814),(1165,16175161576),(1167,120410952876146),(1171,3514721),(1172,279803768576604373966018437152),(1173,124257364779122),(1175,15533194368767754649647),(1181,127008023109834),(1187,3481903),(1188,1697887849535553558),(1191,14832853192),(1195,128650578813027),(1198,136903963148402),(1199,3416411),(1200,136905372278937),(1206,16174915760),(1213,544988887400505424),(1214,3481969),(1217,127007485730951),(1232,32340684347767820887670790),(1234,3416435),(1238,129207784136843),(1240,129207784038539),(1241,96718529974000387191210001),(1243,132506923581610),(1244,134156593750236),(1245,16175038637),(1251,34760565381070958293868591),(1252,3481963),(1257,3416427),(1263,12765664862997775466522),(1266,74962293133148819010527347),(1268,136903493386397),(1274,1117025214578606280),(1277,1914056233065988110),(1280,16712081639),(1281,16174645368),(1289,35737886392352),(1290,16712081589),(1292,1121525514999611506),(1293,136905372786864),(1295,16174096433),(1298,14765433011),(1299,129207784562893),(1300,8892393606853006991505),(1303,12987052816778052313120),(1313,13893189767),(1314,136904365981810),(1315,111225344855148633803726895),(1320,11142887365091176865806),(1324,103367400792108542871592982),(1326,131954281414705),(1329,1058466323049701515),(1340,96718234826095207838384153),(1341,1499182),(1348,58830449360938),(1351,123709823361169),(1353,299615645461891771489036132384),(1355,15100747921),(1359,35738154893344),(1360,123158188490785),(1363,134155184070813),(1374,14832697501),(1377,4132561606655254822952),(1378,132503232192657),(1385,13577884581332616077360),(1389,120410818887794),(1394,8080637785666051260531),(1398,127008761258150),(1400,136901278662770),(1405,118207768879242),(1406,120958427046002),(1407,7896026202250874249295),(1408,1121528264315601077),(1409,131955220553809),(1414,121510733349021),(1420,1121523315976560841),(1424,123158188392481),(1426,1040453024588947570),(1429,134155184070837),(1430,121510397894811),(1433,12618090910408166268950),(1434,129207381631133),(1439,12684951709),(1440,117110606110834),(1443,1121528809977520273),(1446,481918149437284378),(1450,136349643120727),(1451,508942495779250208),(1452,1612345298024603689),(1457,986399382491603098),(1458,3408064),(1460,111829881547431942942285874),(1462,129207784562827),(1463,127007486197961),(1465,14499649802025552191560),(1470,13892698187),(1473,1116998272918356000),(1474,60755311652693745165607057),(1476,129206509478086),(1479,11142342363015744405542),(1482,1666430276136091730),(1486,109412029908202684592807978),(1490,292766964819165209),(1493,517973337956999210),(1494,113812943519879),(1495,131954280636463),(1497,109416420787241579843117103),(1498,3506368),(1502,13893156879),(1507,1062978718434410635),(1508,12322933991431280402446),(1518,1819489987075645487),(1523,517963990832963606),(1526,279794095989347741577211330592),(1530,1531950),(1532,1117015858796429344),(1533,120410617741466),(1534,1360178899908419598),(1539,6125438744705404038538038238920710),(1542,6789122481387425939603),(1543,1630427866859126826),(1557,128107534688406),(1561,864757652599996448),(1563,136352328237113),(1569,113259361722383),(1570,123152886276175),(1573,12618036865563303231567),(1580,995415378779332754),(1584,129207784399021),(1598,1843233),(1602,1085466478122467473),(1610,136905036890226),(1618,1823999081979174918),(1622,12618554794363924963398),(1625,129206508986507),(1628,120410953375858),(1633,102816485367922),(1640,12685107368),(1643,1117025214175707245),(1672,6125540256393235927987932551790632),(1678,129206509478058),(1685,15053088153034193207368),(1689,55314997849942927288221841),(1701,7504788693721075031186426613301288),(1706,16175161520),(1708,127006882013353),(1710,7416419864085382987921),(1714,132506654941360),(1715,2877773149089082458118),(1716,1121523314298642585),(1720,134154512908402),(1724,136905573703833),(1729,1058470171474780360),(1739,16712114290),(1740,16711614578),(1753,132506654679185),(1763,113643491624268673533354039),(1766,7859141725703172726934),(1767,129757070459037),(1771,124259109585010),(1779,108203104088588605979025455),(1805,1040455771018895529),(1807,126457662332999),(1812,11142698173774585741350),(1819,55616380669045303061651592),(1822,48362825755862776908226697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c2c3f1885f0ff1 0x286008884311aa 0x204413b8a970ff1 0x20a41bc81850782) (w 0x210442a80530142 0x4429287451086 0x1ae03580968143 0xdcc2d081e90d5d)) (q (w 0xc7c3f681330c3a 0x843fc87e304ee 0x210c035801f011a 0x14c050884b055e) (w 0x4c41f8855012e 0x335c2ff401f8022 0x274c5d68a43084a 0x28442582af16ca))) (q (q (w 0x4c41f8855012e 0x14c00f884f041e 0x71a010c0111082 0x7c0108079011a) (w 0x1c64050884b055e 0x4c41f88550a52 0x20fa00fc01100a6 0x7e009801f011e)) (q (w 0xe4394845d0469 0x1edc2cb86570d16 0x344436a835b0f3a 0xcd43dd87190f92) (w 0x14a4296837506ee 0x9e44498b570a4a 0x20a411889b88043 0x1d8c2ba853b096e)))) (q (q (q (w 0xa1c2c980a90942 0x211c23681330c3a 0x2144425814b055a 0x20fc2fa87170042) (w 0x210c00980530b4a 0x4400f88551082 0x4c124883e8073 0x2144008801f0e2e)) (q (w 0x210c2fa87170042 0x7c2d288551082 0xe4008801300a6 0x1c641ba80e08073) (w 0x9e4294889316ae 0x83c2d2885100d7 0x1094607408d909e 0x83c200893b04d6))) (q (q (w 0xfdc1638164811f 0x404135884907c2 0x1df42d2846d0b46 0x274c29487190b02) (w 0x1fb204bc84f0ade 0x1a4c20c88bb01c2 0x8c00c866d0662 0x18c410785a5012e)) (q (w 0x14a438c85250fae 0x213c3e2856f13a6 0x274c29d808f108e 0x14a42b782250e32) (w 0x210c01c808d109e 0x52c00980531082 0x8e0088855003e 0x8e01180a11095))))) (q (q (q (q (w 0x1bac12e820d0001 0x5423f80f100f2 0x21245f3857107c2 0x32cc00480b7020e) (w 0x2c8442581090296 0x215418a8aa103be 0x7c38b82231082 0x16043be884304f2)) (q (w 0x8c02985290e32 0x31f40088013107e 0x1d410e40398046 0x754046c0111542) (w 0x4c41f83151642 0xe4428801f0046 0x8c0c0858f0022 0x17cc70d83888073))) (q (q (w 0x164c5be8a88811f 0x60418a8b21011e 0x21445c78079037e 0x14a438c8843041e) (w 0x214413c8a5118fa 0x1c644218841003e 0x14c01c884f0a52 0x44009883f0046)) (q (w 0x15c41f0826a811f 0x2bf456240978b46 0x47442480970056 0x16043be822300ea) (w 0x15bc4e985290e32 0x2865908aa1109e 0x28204bc0971091 0x215400f884b0296)))) (q (q (q (w 0x8c02980391082 0x23c0088013107e 0x7e01181810b1e 0xdd41bb835d00a9) (w 0x9e444989df016e 0x214442688490012 0x2d94069895f084a 0x289c06e884716da)) (q (w 0x7c02e80290022 0x210402985a10242 0x2dbc4a74023814e 0x33a01cc445009e) (w 0xc7c03582051a3a 0x7c2d2801316ae 0xd14067404f80a6 0x2104027885080ab))) (q (q (w 0xdcc2b0404f814e 0xcf45788625192a 0x7c02e80530022 0xf7a011c04f0046) (w 0x373401a87ef1712 0x2407a8e3701b6 0x1c0c080291966 0xc541a28b211542)) (q (w 0x1a459a80888053 0x14c02a85671a3a 0x2c845508315003e 0x8c00f805d0052) (w 0x8e0118c7d0022 0xde43098dcf1051 0x274c1b988411766 0x8c0088b651126)))))) (q (q (q (q (q (w 0xa6053885100a6 0x70c4d28433057d 0x2d9454482e506ee 0x83c50987ed10b2) (w 0x255c424884f04f2 0x29c4208851109a 0x8c00f86890022 0x2142014c02900a6)) (q (w 0x44014884301c6 0x1942014c053003e 0x83c035403598b2 0x21044218851109e) (w 0x4c00880290b4a 0x3662014c0530046 0x2df441b404f868a 0x2104427820f109a))) (q (q (w 0x14a438c8a5100f2 0x210c42882790046 0x25a02ac0530022 0x1714394807d0afe) (w 0x6fc02a8b190b7a 0x14a442c877d0e32 0x1c00f85a30b02 0x214413c80290446)) (q (w 0x213c10780111086 0x212c42080530046 0x7c02e8315009e 0xa463e80110052) (w 0x8c00885e88047 0x6fc42c401f803e 0x97c03084748047 0x122c13c82408053)))) (q (q (q (w 0x29c428884b108a 0x6ba02ac01f00a6 0x17654b88550e16 0x2b4c0d285ab1791) (w 0x20a442f8c430ff2 0x214413c889306f2 0x29c420884d108a 0x160c4be89470ed6)) (q (w 0x14c00f80550022 0x83c010814c80c3 0x210442185a500d6 0x14c008801310aa) (w 0x203a010c85100c2 0x310c42f858f034e 0x7c19981e504be 0x2d5c13c8583128e))) (q (q (w 0x1a46a5814c80d3 0xde41bb820f06b6 0x2104449806b06ea 0x169402a8013014e) (w 0x14b43e4868900c2 0x8642880530042 0x14a02ac7690ff1 0x210c4258b03113a)) (q (w 0x88a030c011003e 0x44426884300ba 0x15202ec0610042 0x9e402e88451886) (w 0x387c42685c700a6 0x7c42a80210446 0x1ca02ac0111086 0x6fc2c9885902c6))))) (q (q (q (q (w 0x5941f085c10b76 0xa40408083058a 0x291c39484610b8a 0x1dac3be805304f2) (w 0xf144bd87bb128e 0x1c5c29285830b02 0x4442188410bea 0x141400f8b03108a)) (q (w 0x17601082231096 0x344419883750615 0x83c39486170ba6 0x251c0298279148e) (w 0x174427858312fa 0x2154009884b1606 0x4442288431082 0x17602a85a5003e))) (q (q (w 0x840c08a970c6d 0x2ff202ec05d0022 0x310c2c1823f128e 0x123c52e805500a6) (w 0x44422805d0ff2 0x22b202ac851003e 0x14e202ec15b02b2 0x41442484970896)) (q (w 0x16043be83e714b2 0xbbc01740618446 0x184073831d05b2 0x6044d689b100ba) (w 0x2134550801f108a 0x4c41f8315068a 0xbe00880090b42 0x2124212814115c9)))) (q (q (q (w 0x213c1078b9d106e 0x1c0048067005e 0x2104550801f108a 0x4442685831392) (w 0x3e40168124805f 0xc541a28181005e 0x4c010883f0022 0x17bc351402f80aa)) (q (w 0x36c71b8d5d0066 0xd14550802f01ea 0x8441f8011062a 0x366402980550026) (w 0x20fc0088315068a 0x163c02a80130042 0x12a017c0210302 0x12e01081810022))) (q (q (w 0xd5c18e85931729 0x8143118bc680bb 0x128402e81bf1c52 0x37341ef80af1092) (w 0x14c1a280070302 0x14b43e48583128e 0x20fc6b4801f0446 0x154428802f0026)) (q (w 0x440108aa1062a 0x3114394405d8096 0x29c2e082790b8a 0x14c004805d0636) (w 0x20fc6b48409108a 0x154428802f0026 0x7c00883150096 0x303202ec021000e))))))) (q (q (q (q (q (q (w 0x2a840c0805d01ea 0x154009883f068a 0x1760108011062a 0xb418e81d305b1) (w 0x60400281db01f2 0x170a002c013107e 0x213c2d1820f0526 0x35a4002840900ba)) (q (w 0xbc0038583128e 0x7c4208aa10096 0x4418a834510a2 0x1540098021107e) (w 0x20fc18a804f00a6 0x4401080550026 0x8601081810b1e 0x3e40e980d71a65))) (q (q (w 0x235442582af005a 0x4c41f88550042 0x13ac19d8b84805f 0x20fc0ea88bd037a) (w 0x75459f80210026 0x84009883f005e 0x284c16e80e08097 0xac1368ac50fda)) (q (w 0x2d942c189d3128e 0x4442180210026 0x21040a6820f0b4a 0x20fc017804b14f6) (w 0x120c048402b8026 0x149c459826f06ea 0x284c54f8bf909da 0xbe53d884b10aa)))) (q (q (q (w 0x213442f884b119a 0x21144208013107e 0x210c015870b003e 0x233402f404b8022) (w 0x359455e8a8f1096 0x1c2c42a8a1304da 0x84015804b009f 0x2132015c0111086)) (q (w 0x2104009883f005e 0x210c385801f108a 0x440d0884b119a 0x664027802b0332) (w 0x4442180210056 0xcd41bb87128057 0x115c3f68bf90662 0x123413b88550fc6))) (q (q (w 0x1fe462188451096 0x444218841003e 0x235438587e2805f 0x1fe44218053005e) (w 0x212a015c0110056 0x120c695402f952e 0x28bc2a187d909da 0x1fe436a8a971096)) (q (w 0xcc419a827704de 0x2ed454f87ed124e 0x2104421837910aa 0x1c2c00f8011108a) (w 0xac4148379153e 0x4402988411086 0xee402388668057 0x834040825d088e))))) (q (q (q (q (w 0x2f407886eb0002 0x238c3be87191896 0x4c0088bb50a52 0xabc282800b0446) (w 0x4c41f88551096 0x7c42288431082 0x2134029802b0446 0x1f42000c1090022)) (q (w 0x4023c8d5152e 0x13401580111086 0xef2000c0110056 0x8442188b3143e) (w 0x215428285250e8a 0x8c1ab404b8022 0x7c42785a3041e 0x140468023800e))) (q (q (w 0x2104025831f0776 0x212c55082231086 0x4441f8b2103aa 0x16f2002c0210026) (w 0x17142d1802303b6 0xee41db88b300b6 0x210c4208021000a 0x212c2828013107e)) (q (w 0x1600888550446 0x2fc13782730e3d 0x1fac5a681b305c6 0x34440f388588047) (w 0x8c1bb83750772 0x14a438c85271166 0x2fc3684023841e 0x2d3404080830e0e)))) (q (q (q (w 0xcd448581cf0fd6 0x83c01183bb076e 0x212c2828005029a 0x210c42088550026) (w 0x14a438c85a50446 0x11c00f8011108a 0x14c01580111086 0x44015804d0002)) (q (w 0x1fac16f8ac28003 0x2d64300834d0852 0x255c5d9820f069e 0x18c099822f109e) (w 0x210434480210c62 0x274c42688451086 0x160c3d1801116ca 0x15c002c5a1003e))) (q (q (w 0x840008053003e 0x400280528027 0x1c544a7833e800b 0x2d1c14e853b0bce) (w 0x18c0dd824b0c56 0x21040008021003e 0x14c2b687f9000a 0x257c423884d108a)) (q (w 0x160c3b5801116ca 0x23b2009c01f0026 0x84009884b000a 0x280401040058002) (w 0x18a002c001000a 0x2a845908013968e 0x400280110042 0x600281810b1e)))))) (q (q (q (q (q (w 0x2912002c3310845 0xd640004011806a 0x861d28000803f 0x2fd400040239086) (w 0xd666180008057 0x2025c38d0001 0x50c000404f8ea6 0x1561b5800080a7)) (q (w 0x202bc13b0001 0xe4c000405d86e2 0x1861d5800080bf 0x2031c36f0001) (w 0x21dc000406985a2 0x1ce378800080d7 0xa3a040ca630001 0x243c0004089803e))) (q (q (w 0x23e4958000811b 0x2048c01f0705 0x7c09b409799a2 0x28e16680008143) (w 0x2053c3690001 0x318400040a991f2 0x2be10f8000815b 0x2058c66b0001)) (q (w 0x2cac00040b5954e 0x601b80008173 0x16201bc01f0585 0x141400d401f803e) (w 0x213442a8b03186e 0x257200dc851108a 0x20fa02ac0550a56 0x15452240599866)))) (q (q (q (w 0x24bc29640559142 0x215445480fa8177 0x251c36b8843109a 0x14942c1852d0e8a) (w 0x17205fc83f0056 0x2dc60340c78562 0x1c2404440b78002 0x23fc1ea80898466)) (q (w 0x17d4426883f0392 0xb942c189470e8a 0x8c13c889316ae 0x2da067c02b0a4a) (w 0x21841ea8205001e 0x20fc42781c911fe 0xdcc17280cf109a 0x8c4498b5704f2))) (q (q (w 0x14942c18745128e 0x2b40de40b78056 0x2de05b8850819f 0x34615a83210611) (w 0x401980cb1c6d 0x81418f80cf00ba 0x17d44218b8f01f6 0x14943a288510b42)) (q (w 0x14b436b8583128e 0x2a8402f83151642 0x20fc04a884d0392 0x40c2428b688003) (w 0x2124000884f07fe 0x213402f808b0392 0x60404a8aa1062a 0x214441f8223000e))))) (q (q (q (q (w 0x2dc0158b65134a 0x17c04540018042 0x60404a8aa1062a 0x5f43f6408b800e) (w 0x187447283731086 0xefa05bc0010042 0x23941b987ed000a 0x2eac544861308b2)) (q (w 0x31a002c5250e8a 0x141848373040a 0x22a43fe89570392 0x213441f8855109e) (w 0x2dc29686d71086 0x20fa002c02b0042 0x4002868900e2 0xad41918308800b))) (q (q (w 0x7ac104803c80e3 0x212a01ec861031e 0x210c408805b008e 0x215401084cf1152) (w 0x14b436b883f0446 0xc52023c02b109a 0x11c2c7802112c2 0x6042d080af037a)) (q (w 0x3b44d0841c808f 0x1c42e788a9061a 0x14b436b85830f46 0x16e0e483ff07da) (w 0x16c0688bbd0079 0x21141f080211086 0x379c4e383ff082a 0x1b5c023884f12ae)))) (q (q (q (w 0x7242c1852d0f46 0x14111883f109a 0x600086310056 0x24041928089171d) (w 0x724002c2791126 0x8442688511086 0x14943a2800105ba 0x17d40158583128e)) (q (w 0x2f432d4047907e 0x3c4d082bd061e 0x210c13c8b8f10c2 0x7246f385cb0042) (w 0x2134428884f12ae 0x160c3d1894705ba 0x20fc29687c90dae 0x11e000802b008e))) (q (q (w 0x160a02dc1c910b1 0x9b402d407193f6 0x21344db8d55040a 0x20fc02385a10056) (w 0xc2450a8c368113 0x814010805d0562 0x72429686d700b6 0x544d040b78096)) (q (w 0x2444186841d057a 0x213c5018c3707fe 0x8450a884304e6 0x6ec42681c9016e) (w 0x1b5c023800105ba 0x20fc01580890a5a 0x1d42b180c0808f 0x162c05480988113)))))))) (q (q (q (q (q (q (q (w 0x289405c805d05f6 0x12c010808905f2 0x60400081bb0056 0x35e405f4099808e) (w 0xbc451288510192 0x12c2fa809900ba 0x11e02380210002 0x11c1028baf00b5)) (q (w 0x8404c883f0056 0x5fc05f4047909a 0x213458081c910a2 0x160c3d1804b0042) (w 0x441f8099008e 0x7bc50140018056 0x3440028851015e 0x14b43a289470dae))) (q (q (w 0x210c2fa85250b06 0xac42681c90042 0xffa023c83f0b42 0x7b4042404b883a) (w 0x3c12a87c11426 0x14b43d08de70f92 0x724068804b0412 0x1b42007c5290e5e)) (q (w 0x244418682bd002a 0x9e45ee803d0652 0x1c64068800f04be 0x12c10885290e5e) (w 0x14b43d08de7082a 0x255c01181c907fe 0x11c015884d109e 0x9e4603400f907e)))) (q (q (q (w 0x14943a2889307aa 0x97a01ec5290e32 0x9fc425404782da 0x9743fc8209152e) (w 0x9e4436807f1022 0x1eec3a2802b14f2 0x149400785a50046 0x16043b685290e32)) (q (w 0x10a011c851109e 0x11c424804b8602 0x9e458c807d04be 0x211c421843d1202) (w 0x8c42282ad0042 0x1d142d1800f10a2 0xac29487190a4a 0x43c4f281bc8047))) (q (q (w 0x94c2de85ff0bbe 0xac42785a3037e 0x11e136864b0c26 0x5423b840b021d) (w 0x98418482bd1342 0x98c414837f008e 0x1db4294872f0e32 0x213c2b789d30b02)) (q (w 0x84421827300ca 0xdcc136896d0056 0x64017401581ce 0x30dc00a884710f6) (w 0x2e0c1368d650ffa 0x26cc3fc85a302d2 0x14943a280651406 0x3c01088430056))))) (q (q (q (q (w 0x11c18640158046 0x274c294872f002a 0x1ff41b98c370ade 0x5a45c1826d1aca) (w 0x8401580650b46 0x212a00ac023001e 0x14ec2ad884702e6 0x6f44c18685021a)) (q (w 0xf7c00a88451b66 0x9b43fc8d6512da 0x2e0c42189b306e6 0x5a40108a030ffa) (w 0x168c007802300ca 0xac29287910e8a 0xaf465285fe802b 0xc24309800d17ba))) (q (q (w 0x954325830d01a2 0x2e0c421826d04ae 0x3c0b48021186e 0x274c294872f0b46) (w 0x54015884f0ade 0x212c58182408047 0x29e413c8811152e 0x214429287451086)) (q (w 0xbe010802b1886 0xf2023c023002a 0xf3c006830501da 0x2124250847f07c2) (w 0x240458c807d0642 0x844238843087a 0x8c4288047055a 0x1d143be801500f2)))) (q (q (q (w 0x3c01585250b02 0x280a006c83f0b46 0x8442180650076 0xc046a54015801a) (w 0x1c643e48233000a 0x1c419283210e8a 0x149429488930a5a 0xac13c87c11426)) (q (w 0x8442185f50b4a 0x54428800f001a 0x8c00a802e8047 0xe63f88038805f) (w 0x14423816d0095 0xc843a28719055a 0x284c2928529087a 0x1e401780391092))) (q (q (w 0x5442882790046 0x842fa802b1086 0x18441f800f001a 0x22c0298aa0801b) (w 0x2d8a007c00d012a 0xa5a00ac05316de 0xf7c03984b5002e 0x2c840018181161a)) (q (w 0x1ea011c3151542 0x14c0068007020e 0x168c304805c805f 0x11e400480d500ae) (w 0x27a415880511306 0x604015805f0086 0x20fc18a8aa11642 0x88c250810507c2)))))) (q (q (q (q (q (w 0x80c0224039801a 0x67c6ac81bc8077 0xaf40f0403d8166 0x196c0b28471081e) (w 0x164c1f084090caa 0x128403680cd0b82 0x1f242c0877d0eda 0x19c07f40438a5a)) (q (w 0xcc0c0802b022a 0x1c02181b706a6 0x212418a8aa11642 0x1c64014808300f2) (w 0x17142c0876d0a52 0x3c13c82230e52 0x214441f88451606 0x210c006884b0056))) (q (q (w 0xf401380c28067 0xb4059819b033e 0x2a8459081810066 0x1c640148079062a) (w 0x17142c0876d0a52 0x212c581800d0e52 0x2114421885104f2 0x114404d40278056)) (q (w 0x25ec3b780ed0d9e 0x30dc1f883c50a0a 0x1db43eb802710aa 0x212425085810a4a) (w 0x88c003883f001e 0xac4288843001a 0x1844258b03108a 0x21242188110804f)))) (q (q (q (w 0x88c003812900a6 0xb603080008053 0x10e42d18b190045 0x345508015005e) (w 0x36c71e811e802b 0x32cc4c180a30012 0x212c0c0803901ce 0x3418a8aa11642)) (q (w 0x932011c0151092 0x15ec10a80a10866 0xf3c65680ed01de 0x213c4c180d507c2) (w 0x2c8441f80230b46 0x1df4421884b031a 0x128401585810f12 0x3411180151092))) (q (q (w 0x2dcc320401580c2 0x2440c9823b0ec2 0x1744174800f1092 0xc4c34b876f0ba6) (w 0x63441f8c371b8e 0x16043be884304f2 0x1f5c3dd85290e9e 0x1414236802b0a4a)) (q (w 0x212c006822310aa 0x1694013801500c2 0xa4016400f90a2 0x3400acaa11096) (w 0x3b45994023801e 0x2c34d8d670af6 0x14c05180411092 0x4430805b0252))))) (q (q (q (q (w 0x212c0ca8aa1107e 0x1e243be884304f2 0x88c01588510b02 0x11b4007884d001a) (w 0x2d2000c0610046 0x2e34b866d0112 0x141461b85250fae 0x2a8418a803b10aa)) (q (w 0x212c00682230002 0x3400a800f80c2 0x40098aa0802b 0x2a009c00d1642) (w 0x21542828087186e 0x14943eb80150026 0x212c5508001001e 0x3463e800d0446))) (q (q (w 0x2cb402e40018042 0x1abc01a808d0c0a 0xb3c328809706aa 0x2e50c8d971b32) (w 0x312006c8cd1251 0xe7c01282f91376 0x438b400f8002 0x36006884a8027)) (q (w 0xd0442a88cd01bd 0x204441f83270002 0xfc0068850802b 0xc54000802b002a) (w 0x20fc193884b108a 0x137a006c8111086 0xda00ac811064e 0x2e941b680bb04de)))) (q (q (q (w 0x72400a80e90666 0xac000800d109a 0x20fc193884b062a 0x127a006c8111086) (w 0x3a418640158002 0x213405d81c9006e 0x2e94397826f002a 0x429483331426)) (q (w 0x20fc40883270056 0x23b400e8854802b 0x7457f884c803b 0x2144476885516aa) (w 0x400a884716ae 0x204419388450056 0x3442187b3107e 0x4476400d80c2))) (q (q (w 0x2d5c41181aa802b 0x41568076803b 0x8c416843a8047 0x11fa011c00100c2) (w 0xfd2012c47d103e 0x1e412e82051a3a 0x193a012c02b004a 0x236401284af105a)) (q (w 0x210c13c89010e8a 0xac42880231026 0x8e000800d00c2 0x8c00080610015) (w 0x2bb40eb80d48017 0x375c0568d8307ee 0x184015859d1186 0x7442340258002))))))) (q (q (q (q (q (w 0x6f420281fa803b 0x23c5b680ad009e 0x96000859d004a 0x210c00588130039) (w 0x3401280610056 0x5c615400b8046 0x18744fa891b0736 0x215200ec0250f56)) (q (w 0x8e30e884b0092 0x9e40988471086 0x27d451485630359 0x1eac013858f0b12) (w 0x94005861d003a 0x32005c00d00c2 0x38c4214027855a 0xa600088510056))) (q (q (w 0x204c0158b571085 0xb6428802900c2 0x155c0b084ff009d 0x17a41ca80031972) (w 0xb4013859f0162 0x2e005800d0002 0x9e41f80eb10a9 0x3601685e90019)) (q (w 0x184006800b004d 0x802005c021009a 0x189464a400d8002 0x214c1678af1012e) (w 0x2bea013c00b0002 0x2c65c891f0102 0x6c425402d8002 0x146c000802d108e)))) (q (q (q (w 0x1200dc0270026 0x164a387450642 0x214442a85051525 0x210c61b884b109a) (w 0xac00d800d108e 0x8a006c0270026 0xb44238843186e 0x360308027001a)) (q (w 0x160c5ab81c90009 0x20fc42688510a4a 0x17d401580131086 0x9407e400580c2) (w 0x7400740138002 0x210c61b8023108e 0x1400680270026 0x72401b8910800b))) (q (q (w 0x160308004801b 0x1fe413b80271705 0x210c002800b152e 0x27a002c0610056) (w 0x1a62007c00b0002 0x1d435940139292 0x1046b3401b8c3a 0xf9c38c825f11fe)) (q (w 0x23a43ef80ef01da 0x7242e38dc70026 0x213461b82790a0a 0x214442187171096) (w 0x17c00788550036 0x27400086690056 0x14111883f1642 0x16002806118fa))))) (q (q (q (q (w 0xd2c50d81131909 0x3e00580010bb6 0x4e02f855912b9 0x1a400880770671) (w 0x4600088a1148a 0x1fe413b83e51425 0x210c0158029001e 0x48c18f8bec801f)) (q (w 0x5c00480e50062 0x4c02a82b100d2 0x2284522800300de 0x210c005803f0022) (w 0x4002859f00d6 0x2144015884d0392 0xe41f800f014a 0x32e403182eb17f5))) (q (q (w 0x155435940098002 0x35c405384c90c52 0x465c800915b6 0x4006802a8013) (w 0x39c2bc400d8dae 0x211c004891f109a 0x10f429686d70032 0x20fc42180010056)) (q (w 0xf7a004c855186e 0x2c944b686b10cfa 0x2442007c0011aca 0x21340e4800d0126) (w 0x1b5c00c8847001e 0x9b4137827306e6 0x10f402c87fd0a5a 0x212c61b88550012)))) (q (q (q (w 0xac0018843107e 0x2ac2dc400380c2 0x2c009805f1682 0xc0008669000e) (w 0xba400f4007800a 0x54442883130ba6 0x14943a288430cd2 0x30dc45985270cda)) (q (w 0x212c28280050056 0xc111800710aa 0x2403a80b48013 0x30dc33485270cda) (w 0x1c42a884b0a0a 0xe03080030446 0x1942003c0010c35 0x153400840018002))) (q (w 0x1c2cf80150002 0x210c3fc82771706 0x14005802b152e 0x1840018c7d0006) (w 0x42 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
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
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3903,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1012 82),Z1789,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z316,Z4068,Z316,Z316⟩,Z1200,(R (R Z2010 u111 111) u119 119),(R u126 Z3003 126)⟩,⟨Z558,Z1343,Z2224,Z3496⟩,⟨Z777,Z1514,Z2456,Z3726⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1059,(R u98 Z1841 98),Z2783⟩,⟨⟨Z363,Z4127,Z363,Z363⟩,Z1226,Z2076,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z614 u108 108),Z1395,Z2285,Z3559⟩,⟨Z818,(R u126 Z1546 126),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3787⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3965 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),Z1887,(R Z2883 u55 55)⟩,⟨Z429,(R Z1259 u17 17),(R Z2111 u97 97),(R u63 Z3273 63)⟩,⟨Z653,Z1428,Z2333,Z3602⟩,⟨Z922,(R Z1630 u31 31),(R (R Z2645 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨Z249,Z4038,Z249,Z249⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z1922 34),Z2948⟩,⟨Z498,(R u18 Z1293 18),(R Z2166 u108 108),Z3385⟩,⟨Z694,(R (R Z1469 u31 31) u61 61),Z2370,Z3644⟩,⟨(R Z967 u81 81),Z1746,Z2681,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3913,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1027,(R Z1794 u97 97),Z2745⟩,⟨⟨Z330,Z4074,Z330,Z330⟩,Z1211,Z2017,Z3071⟩,⟨Z565,(R (R Z1363 u31 31) u59 59),Z2231,Z3517⟩,⟨Z791,(R u126 Z1530 126),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3940 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1071 u81 81),Z1855,(R u126 Z2793 126)⟩,⟨⟨Z387,Z4135,Z387,Z387⟩,Z1230,(R Z2088 u33 33),(R u126 Z3222 126)⟩,⟨Z618,Z1401,(R Z2302 u61 61),Z3575⟩,⟨Z822,(R u127 (R u95 Z1588 95) 127),Z2598,Z3799⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3971 u15 15) u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),Z1894,(R (R Z2907 u119 119) u128 128)⟩,⟨(R u65 Z443 65),Z1268,Z2117,Z3319⟩,⟨(R Z666 u79 79),Z1433,Z2356,Z3616⟩,⟨Z935,(R u95 Z1637 95),Z2653,Z3837⟩⟩,⟨⟨⟨Z277,Z4045,Z277,Z277⟩,(R u95 Z1169 95),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z515,(R u18 Z1306 18),Z2179,Z3422⟩,⟨Z704,(R u95 Z1476 95),Z2377,Z3680⟩,⟨(R u18 Z981 18),Z1764,Z2691,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3919 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z342,Z4104,Z342,Z342⟩,Z1215,Z2025,Z3091⟩,⟨Z588,(R u95 Z1368 95),Z2240,Z3538⟩,⟨Z795,(R u126 Z1535 126),(R (R (R Z2487 u104 104) u108 108) u128 128),Z3758⟩⟩,⟨⟨⟨Z176,Z3952,Z176,Z176⟩,(R u18 Z1077 18),Z1868,Z2859⟩,⟨⟨(R Z403 u104 104),Z4153,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1235,Z2094,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z628,Z1407,(R Z2324 u111 111),Z3582⟩,⟨(R u18 Z890 18),(R u95 (R Z1600 u79 79) 95),(R (R Z2616 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3977 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,(R Z1903 u97 97),Z2912⟩,⟨(R u65 Z450 65),Z1280,(R u34 Z2128 34),Z3325⟩,⟨Z671,Z1439,(R u126 Z2361 126),Z3620⟩,⟨Z950,Z1649,Z2664,Z3848⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,Z1186,(R Z1979 u55 55),Z2969⟩,⟨(R Z533 u15 15),(R u82 Z1323 82),(R Z2196 u59 59),Z3452⟩,⟨Z716,(R Z1498 u125 125),(R u63 Z2394 63),Z3697⟩,⟨(R u82 Z998 82),(R Z1769 u33 33),(R Z2697 u114 114),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3928,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1048 u17 17),(R u34 Z1811 34),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R Z351 u79 79),Z4110,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1222,Z2065,(R Z3096 u59 59)⟩,⟨Z599,(R u95 Z1379 95),Z2247,Z3543⟩,⟨Z814,Z1540,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3765⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3958,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),Z1880,Z2875⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,Z2102,(R u63 Z3269 63)⟩,⟨(R Z640 u15 15),Z1418,(R (R Z2328 u111 111) u125 125),Z3594⟩,⟨(R u82 Z907 82),Z1620,Z2630,Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4030,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1141,(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61)⟩,⟨Z472,(R Z1286 u81 81),(R u98 Z2151 98),Z3335⟩,⟨Z681,Z1447,(R u126 Z2365 126),Z3637⟩,⟨Z962,(R u98 Z1735 98),(R Z2673 u50 50),Z3860⟩⟩,⟨⟨⟨Z300,Z4061,Z300,Z300⟩,Z1191,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2994⟩,⟨Z546,(R u82 Z1332 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3489⟩,⟨Z720,Z1503,Z2446,Z3719⟩,⟨(R u82 Z1008 82),Z1779,Z2710,(R (R Z3897 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3906,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,Z1790,Z2732⟩,⟨⟨Z319,Z4069,Z319,Z319⟩,Z1202,Z2013,(R u126 Z3004 126)⟩,⟨(R Z559 u79 79),Z1344,Z2228,Z3498⟩,⟨Z788,(R Z1525 u62 62),Z2458,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1065,(R (R Z1850 u104 104) u108 108),(R u126 Z2787 126)⟩,⟨⟨Z377,Z4128,Z377,Z377⟩,Z1227,Z2077,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z615 u108 108),Z1398,(R Z2297 u61 61),Z3560⟩,⟨Z819,Z1547,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3789⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3966 u15 15) u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z1888,(R Z2884 u55 55)⟩,⟨(R u65 Z434 65),(R Z1260 u17 17),(R Z2112 u97 97),(R u63 Z3274 63)⟩,⟨Z654,Z1429,Z2342,Z3613⟩,⟨Z924,(R Z1631 u31 31),(R (R Z2646 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,(R u95 Z1157 95),(R u98 Z1936 98),Z2958⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),Z2170,Z3397⟩,⟨Z695,(R (R Z1470 u31 31) u61 61),(R u126 Z2371 126),Z3651⟩,⟨(R u18 Z971 18),Z1751,Z2682,Z3868⟩⟩⟩,⟨⟨⟨⟨Z88,Z3914,Z88,Z88⟩,Z1032,(R Z1795 u97 97),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z332,Z4075,Z332,Z332⟩,Z1212,Z2019,Z3086⟩,⟨Z571,(R (R Z1364 u31 31) u59 59),Z2233,Z3521⟩,⟨Z792,Z1532,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨Z146,Z3946,Z146,Z146⟩,(R Z1072 u81 81),Z1860,(R u126 Z2794 126)⟩,⟨⟨Z400,Z4136,Z400,Z400⟩,Z1231,(R Z2089 u33 33),(R u126 Z3223 126)⟩,⟨Z624,Z1403,Z2309,Z3577⟩,⟨Z823,(R u127 (R u95 Z1592 95) 127),Z2604,Z3800⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3972 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),Z1898,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨(R u65 Z446 65),Z1271,(R u34 Z2119 34),Z3321⟩,⟨(R Z667 u79 79),Z1436,Z2357,Z3617⟩,⟨Z936,(R u95 Z1638 95),Z2654,Z3840⟩⟩,⟨⟨⟨Z281,Z4046,Z281,Z281⟩,(R Z1178 u119 119),(R Z1955 u104 104),(R (R Z2964 u123 123) u125 125)⟩,⟨Z522,(R u82 Z1316 82),(R Z2191 u59 59),Z3427⟩,⟨Z706,Z1479,(R u63 Z2385 63),Z3684⟩,⟨(R u18 Z983 18),Z1765,Z2692,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,(R u34 Z1801 34),Z2753⟩,⟨⟨Z345,Z4105,Z345,Z345⟩,Z1216,Z2028,(R Z3092 u59 59)⟩,⟨Z593,Z1369,Z2241,Z3539⟩,⟨Z796,(R u126 Z1536 126),Z2488,Z3760⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,(R u18 Z1081 18),Z1872,Z2870⟩,⟨⟨(R Z404 u104 104),Z4154,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1236,Z2096,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z637,Z1411,(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨(R u18 Z891 18),Z1606,(R (R Z2619 u55 55) u59 59),Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3978 u15 15) u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1130,Z1905,Z2932⟩,⟨(R u65 Z452 65),(R Z1282 u81 81),(R u34 Z2131 34),Z3327⟩,⟨Z674,Z1440,Z2362,Z3632⟩,⟨Z951,(R Z1658 u128 128),Z2665,Z3849⟩⟩,⟨⟨⟨Z293,Z4056,Z293,Z293⟩,Z1187,(R Z1982 u55 55),(R (R Z2990 u50 50) u62 62)⟩,⟨(R Z534 u15 15),(R u82 Z1325 82),Z2211,Z3458⟩,⟨Z717,Z1500,(R u63 Z2396 63),Z3706⟩,⟨(R u82 Z999 82),(R Z1770 u33 33),(R Z2699 u114 114),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,(R u34 Z1813 34),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R Z352 u79 79),Z4112,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1223,Z2067,Z3112⟩,⟨Z605,(R u95 Z1384 95),Z2276,Z3546⟩,⟨Z815,(R u126 Z1541 126),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3773⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3959,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),Z1881,Z2878⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1248,Z2103,(R u63 Z3270 63)⟩,⟨Z650,Z1423,Z2329,Z3595⟩,⟨(R u82 Z910 82),Z1623,(R (R Z2641 u119 119) u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61)⟩,⟨Z486,(R Z1287 u81 81),(R u98 Z2152 98),Z3337⟩,⟨Z683,Z1452,(R u126 Z2367 126),Z3639⟩,⟨Z963,(R u98 Z1736 98),Z2678,Z3861⟩⟩,⟨⟨⟨Z306,Z4062,Z306,Z306⟩,Z1192,(R (R Z2006 u104 104) u111 111),Z2995⟩,⟨Z547,(R u82 Z1334 82),(R (R Z2220 u108 108) u123 123),Z3491⟩,⟨Z721,Z1506,Z2448,Z3721⟩,⟨(R u82 Z1009 82),Z1780,(R (R Z2721 u55 55) u61 61),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z1791,Z2733⟩,⟨⟨(R Z322 u15 15),Z4070,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1208,Z2014,(R u126 Z3010 126)⟩,⟨(R Z560 u79 79),Z1349,Z2229,Z3500⟩,⟨Z789,(R Z1526 u62 62),Z2459,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,Z1852,(R u126 Z2788 126)⟩,⟨⟨Z378,Z4129,Z378,Z378⟩,Z1228,Z2080,(R (R Z3123 u108 108) u128 128)⟩,⟨(R Z616 u108 108),Z1399,(R Z2299 u61 61),Z3572⟩,⟨Z820,(R u127 (R u95 Z1583 95) 127),Z2594,Z3791⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3969 u15 15) u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z1892,Z2898⟩,⟨(R u65 Z437 65),Z1265,(R Z2114 u97 97),Z3317⟩,⟨Z664,Z1430,Z2344,Z3614⟩,⟨Z926,(R u95 Z1633 95),Z2647,Z3832⟩⟩,⟨⟨⟨Z262,Z4041,Z262,Z262⟩,(R u95 Z1160 95),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),Z2172,Z3399⟩,⟨Z701,(R (R Z1471 u31 31) u61 61),(R u126 Z2374 126),Z3661⟩,⟨(R u18 Z972 18),Z1752,Z2683,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3916,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,(R Z1796 u97 97),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z333,Z4076,Z333,Z333⟩,Z1213,Z2020,Z3087⟩,⟨Z575,(R (R Z1366 u31 31) u59 59),Z2235,Z3524⟩,⟨Z793,(R u126 Z1533 126),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨Z172,Z3949,Z172,Z172⟩,(R Z1074 u81 81),Z1866,Z2795⟩,⟨⟨(R Z401 u104 104),Z4137,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1232,Z2091,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z625,Z1404,Z2311,Z3578⟩,⟨(R Z824 u79 79),(R u127 (R u95 Z1594 95) 127),Z2610,Z3803⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3975 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),(R Z1900 u97 97),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨(R u65 Z447 65),Z1274,(R u34 Z2122 34),Z3323⟩,⟨(R Z668 u79 79),Z1437,(R u126 Z2358 126),Z3618⟩,⟨(R Z940 u17 17),(R u95 Z1640 95),Z2655,Z3841⟩⟩,⟨⟨⟨Z282,Z4048,Z282,Z282⟩,Z1182,Z1958,Z2965⟩,⟨Z528,(R u82 Z1319 82),(R Z2193 u59 59),Z3437⟩,⟨Z714,(R u95 Z1484 95),(R u63 Z2388 63),Z3686⟩,⟨(R u18 Z985 18),Z1766,Z2693,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3924,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1044 u17 17),(R u34 Z1802 34),Z2756⟩,⟨⟨(R Z347 u79 79),Z4108,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1217,Z2031,(R Z3093 u59 59)⟩,⟨Z594,Z1370,Z2242,Z3540⟩,⟨Z797,Z1538,Z2499,Z3762⟩⟩,⟨⟨⟨Z185,Z3956,Z185,Z185⟩,(R u18 Z1083 18),(R Z1875 u33 33),Z2871⟩,⟨⟨(R Z405 u104 104),Z4156,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1239,Z2097,(R u126 (R Z3228 u125 125) 126)⟩,⟨Z638,Z1412,(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1617,(R (R Z2620 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3979 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61)⟩,⟨Z455,(R Z1283 u81 81),(R u34 Z2134 34),Z3328⟩,⟨Z675,Z1441,(R u126 Z2363 126),Z3633⟩,⟨Z952,(R u34 Z1719 34),(R Z2670 u50 50),Z3854⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4059,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1189,(R Z1983 u55 55),(R (R Z2991 u50 50) u62 62)⟩,⟨Z541,(R u82 Z1328 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3473⟩,⟨Z718,Z1501,(R u63 Z2399 63),Z3716⟩,⟨(R u82 Z1000 82),Z1777,Z2700,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,(R u98 Z1828 98),(R u126 Z2781 126)⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,Z1224,Z2070,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z612,(R Z1391 u123 123),Z2281,Z3550⟩,⟨Z816,(R u126 Z1542 126),Z2525,Z3774⟩⟩,⟨⟨⟨Z194,(R (R Z3963 u15 15) u79 79),Z194,Z194⟩,(R u82 Z1103 82),Z1882,(R Z2880 u55 55)⟩,⟨(R u1 Z421 1),Z1251,Z2106,(R u63 Z3271 63)⟩,⟨Z651,Z1424,Z2330,Z3596⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1628 u31 31),(R (R Z2642 u119 119) u123 123),Z3828⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4034,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z1917 34),Z2946⟩,⟨Z489,Z1288,(R u98 Z2160 98),Z3339⟩,⟨Z687,Z1455,Z2368,Z3641⟩,⟨(R Z964 u81 81),(R u98 Z1739 98),Z2679,Z3863⟩⟩,⟨⟨⟨Z307,Z4063,Z307,Z307⟩,Z1197,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u126 Z2997 126)⟩,⟨Z548,Z1337,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3493⟩,⟨Z722,Z1508,Z2450,Z3722⟩,⟨(R u82 Z1010 82),Z1781,(R (R Z2722 u55 55) u61 61),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3909,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,Z1792,Z2736⟩,⟨⟨Z329,Z4073,Z329,Z329⟩,Z1210,Z2016,(R Z3015 u114 114)⟩,⟨(R Z564 u79 79),Z1355,Z2230,Z3505⟩,⟨Z790,Z1529,Z2460,Z3738⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1070 u81 81),Z1854,Z2789⟩,⟨⟨Z382,Z4131,Z382,Z382⟩,Z1229,Z2083,(R u126 Z3220 126)⟩,⟨(R Z617 u108 108),Z1400,(R Z2300 u61 61),Z3574⟩,⟨Z821,(R u127 (R u95 Z1586 95) 127),Z2597,Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3970 u15 15) u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),Z1893,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨(R u65 Z441 65),Z1267,(R Z2115 u97 97),Z3318⟩,⟨(R Z665 u79 79),Z1432,(R Z2354 u62 62),Z3615⟩,⟨Z934,(R u95 Z1635 95),Z2652,Z3835⟩⟩,⟨⟨⟨Z275,Z4044,Z275,Z275⟩,Z1161,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z512,(R u18 Z1303 18),Z2174,Z3408⟩,⟨Z703,(R (R Z1473 u31 31) u61 61),(R u126 Z2375 126),Z3670⟩,⟨(R u18 Z974 18),Z1763,Z2690,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3918,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,Z1799,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z336,Z4077,Z336,Z336⟩,Z1214,Z2021,Z3089⟩,⟨Z585,(R (R Z1367 u31 31) u59 59),Z2239,Z3536⟩,⟨Z794,Z1534,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨Z175,Z3951,Z175,Z175⟩,Z1076,Z1867,(R Z2802 u114 114)⟩,⟨⟨(R Z402 u104 104),Z4139,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1233,Z2093,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z626,Z1406,(R (R Z2323 u111 111) u125 125),Z3579⟩,⟨(R Z827 u79 79),(R u127 (R u95 Z1597 95) 127),(R (R Z2615 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3976 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1126,(R Z1901 u97 97),(R (R Z2911 u104 104) u128 128)⟩,⟨(R u65 Z449 65),Z1277,(R u34 Z2125 34),Z3324⟩,⟨(R Z670 u79 79),Z1438,Z2359,Z3619⟩,⟨(R Z941 u17 17),Z1644,Z2656,Z3847⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,Z1184,Z1959,Z2968⟩,⟨Z532,(R u82 Z1322 82),(R Z2195 u59 59),Z3445⟩,⟨Z715,(R u95 Z1485 95),(R u63 Z2390 63),Z3688⟩,⟨(R u82 Z997 82),(R Z1768 u33 33),(R Z2696 u114 114),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3925,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1046 u17 17),(R u34 Z1810 34),Z2757⟩,⟨⟨(R Z350 u79 79),Z4109,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1218,Z2064,(R Z3094 u59 59)⟩,⟨Z597,(R u95 Z1372 95),Z2245,Z3542⟩,⟨(R Z798 u15 15),(R u126 Z1539 126),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩⟩,⟨⟨⟨Z187,Z3957,Z187,Z187⟩,(R u18 Z1087 18),(R Z1877 u33 33),Z2872⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,Z1245,Z2100,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z639 u15 15),Z1413,(R Z2327 u125 125),Z3593⟩,⟨(R u82 Z906 82),Z1618,Z2623,Z3817⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4019,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61)⟩,⟨Z460,(R Z1285 u81 81),(R u98 Z2148 98),Z3333⟩,⟨Z678,Z1442,Z2364,Z3635⟩,⟨Z953,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2671 u50 50),Z3858⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4060,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1190,(R Z1984 u55 55),(R u126 Z2992 126)⟩,⟨Z542,(R u82 Z1329 82),(R (R Z2218 u108 108) u111 111),Z3488⟩,⟨Z719,Z1502,Z2435,Z3718⟩,⟨(R u82 Z1007 82),Z1778,Z2707,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1058,(R u98 Z1829 98),Z2782⟩,⟨⟨Z361,Z4124,Z361,Z361⟩,Z1225,Z2074,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z613 u108 108),Z1394,Z2283,Z3553⟩,⟨Z817,(R u126 Z1545 126),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3784⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3964 u15 15) u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z1886,(R Z2881 u55 55)⟩,⟨(R u1 Z423 1),Z1254,Z2109,(R u63 Z3272 63)⟩,⟨Z652,Z1427,Z2331,Z3601⟩,⟨Z917,(R Z1629 u31 31),(R Z2643 u119 119),Z3829⟩⟩,⟨⟨⟨Z244,Z4035,Z244,Z244⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z1918 34),Z2947⟩,⟨Z497,(R u18 Z1290 18),(R u98 Z2161 98),Z3341⟩,⟨Z690,Z1464,(R u126 Z2369 126),Z3642⟩,⟨(R Z966 u81 81),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2680,Z3864⟩⟩,⟨⟨⟨Z310,Z4067,Z310,Z310⟩,Z1199,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u126 Z2998 126)⟩,⟨Z554,Z1341,(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨Z723,Z1512,Z2453,Z3724⟩,⟨(R u82 Z1011 82),Z1782,(R (R Z2724 u55 55) u61 61),Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
