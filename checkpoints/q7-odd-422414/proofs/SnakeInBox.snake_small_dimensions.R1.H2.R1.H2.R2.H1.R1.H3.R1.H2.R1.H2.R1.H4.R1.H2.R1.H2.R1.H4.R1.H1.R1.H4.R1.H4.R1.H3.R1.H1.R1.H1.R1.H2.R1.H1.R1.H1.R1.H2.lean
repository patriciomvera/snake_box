import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (lf 1171471) (lf 1085498367919587504) (lf 1171471) (lf 1171471)) (node (lf 11879686315) (lf 1056881) (lf 11879686315) (lf 11879686315)) (node (lf 4362543129) (lf 126456722931776) (lf 4362543129) (lf 4362543129)) (lf 1761367)) (node (node (lf 119307817394327) (lf 974951) (lf 119307817394327) (lf 119307817394327)) (node (lf 1071953480082866318) (lf 85772107743256) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (lf 16913268892)) (node (node (lf 4362346513) (lf 576525631274942552) (lf 4362346513) (lf 4362346513)) (node (lf 132504104607913) (lf 123155772080156) (lf 132504104607913) (lf 132504104607913)) (lf 4362592311) (lf 130857454854310)) (node (node (lf 127005875314855) (lf 1056863) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443220149) (lf 126456051843126) (lf 16443220149) (lf 16443220149)) (lf 106115489988768) (lf 7584210991))) (node (node (node (lf 5301985295) (lf 16510779635) (lf 5301985295) (lf 5301985295)) (node (lf 15906250925) (lf 8657838145) (lf 15906250925) (lf 15906250925)) (node (lf 106115288719513) (lf 1835104) (lf 106115288719513) (lf 106115288719513)) (lf 135254427492502)) (node (node (lf 51679194169358) (lf 7986896983) (lf 51679194169358) (lf 51679194169358)) (node (lf 62126769446959) (lf 1245208) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115557187765) (lf 138553498501216) (lf 106115557187765) (lf 106115557187765)) (lf 778327)) (node (node (lf 106113677893777) (lf 8389615731) (lf 106113677893777) (lf 106113677893777)) (node (lf 63225878470707) (lf 105564793733166) (lf 63225878470707) (lf 63225878470707)) (lf 4228341807) (lf 7584161895)) (node (node (lf 126456052383911) (lf 1007679) (lf 126456052383911) (lf 126456052383911)) (node (lf 4353710854812276670486) (lf 105565599039546) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 15973613775) (lf 7449927759))) (node (node (node (lf 114909770817679) (lf 16510771378) (lf 114909770817679) (lf 114909770817679)) (node (lf 4058562945234340462606) (lf 105562780467216) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 1531963) (lf 2064508) (lf 1531963) (lf 1531963)) (lf 53332287348761)) (node (node (lf 1318945) (lf 7986667575) (lf 1318945) (lf 1318945)) (node (lf 132503030849709) (lf 126454038577176) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100906021037) (lf 133057014022256) (lf 139100906021037) (lf 139100906021037)) (lf 576514084926324768)) (node (node (lf 123708011454609) (lf 8255332411) (lf 123708011454609) (lf 123708011454609)) (node (lf 102266796671155) (lf 131953073193006) (lf 102266796671155) (lf 102266796671155)) (lf 4722659250934311747616) (lf 8389533805)) (node (node (lf 12416589993) (lf 778303) (lf 12416589993) (lf 12416589993)) (node (lf 101717107859607) (lf 123157785346106) (lf 101717107859607) (lf 101717107859607)) (lf 1712209) (lf 16175194319))) (node (node (node (lf 5838921751) (lf 16443654324) (lf 5838921751) (lf 5838921751)) (node (lf 131403519221927) (lf 123154966773776) (lf 131403519221927) (lf 131403519221927)) (node (lf 12685107379) (lf 123159664394326) (lf 12685107379) (lf 12685107379)) (lf 15034163352)) (node (node (lf 6509830173) (lf 16577781975) (lf 6509830173) (lf 6509830173)) (node (lf 132503030849681) (lf 102265050841116) (lf 132503030849681) (lf 132503030849681)) (lf 139101174472877) (lf 123709555343520)) (node (node (lf 1482925) (lf 576529479968391228) (lf 1482925) (lf 1482925)) (node (lf 12685058227) (lf 1490998) (lf 12685058227) (lf 12685058227)) (lf 106115557171361) (lf 1957999)) (node (node (lf 102816082665643) (lf 1056893) (lf 102816082665643) (lf 102816082665643)) (node (lf 1107986675685179542) (lf 138550948364346) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 132506252353743) (lf 16040714415)))) (node (node (node (node (lf 3154255887) (lf 1085498367919390896) (lf 3154255887) (lf 3154255887)) (node (lf 12684992683) (lf 1056865) (lf 12684992683) (lf 12684992683)) (node (lf 106115288719541) (lf 133053792796736) (lf 106115288719541) (lf 106115288719541)) (lf 4353854988144777674774)) (node (node (lf 1532061) (lf 974935) (lf 1532061) (lf 1532061)) (node (lf 1071953480082833550) (lf 95667712540696) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 35738222026781) (lf 126458870415456) (lf 35738222026781) (lf 35738222026781)) (lf 6510338135)) (node (node (lf 6509830161) (lf 576525631274942520) (lf 6509830161) (lf 6509830161)) (node (lf 132504104607889) (lf 126454307012636) (lf 132504104607889) (lf 132504104607889)) (lf 4362592303) (lf 135255501365414)) (node (node (lf 127005875364007) (lf 1056831) (lf 127005875364007) (lf 127005875364007)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (lf 106115221553312) (lf 909415))) (node (node (node (lf 113811198713999) (lf 135256306770098) (lf 113811198713999) (lf 113811198713999)) (node (lf 15906349229) (lf 85771570872336) (lf 15906349229) (lf 15906349229)) (node (lf 106115288703129) (lf 1884262) (lf 106115288703129) (lf 106115288703129)) (lf 16510541974)) (node (node (lf 51681207517206) (lf 7986896951) (lf 51681207517206) (lf 51681207517206)) (node (lf 62125695688721) (lf 113259898847256) (lf 62125695688721) (lf 62125695688721)) (node (lf 106115557187757) (lf 131956831289446) (lf 106115557187757) (lf 106115557187757)) (lf 778319)) (node (node (lf 123708011454621) (lf 1024123) (lf 123708011454621) (lf 123708011454621)) (node (lf 102816619602099) (lf 1425454) (lf 102816619602099) (lf 102816619602099)) (lf 516155) (lf 15638249640)) (node (node (lf 11879653543) (lf 974959) (lf 11879653543) (lf 11879653543)) (node (lf 101717107957927) (lf 1523770) (lf 101717107957927) (lf 101717107957927)) (lf 13960339598) (lf 7449927727))) (node (node (node (lf 1237015) (lf 2007157) (lf 1237015) (lf 1237015)) (node (lf 97318524510375) (lf 1179664) (lf 97318524510375) (lf 97318524510375)) (node (lf 549473243426676786) (lf 117661569302606) (lf 549473243426676786) (lf 549473243426676786)) (lf 5973401625)) (node (node (lf 2214830105) (lf 16577880295) (lf 2214830105) (lf 2214830105)) (node (lf 106114751783081) (lf 131951596797976) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115557138589) (lf 138554706460786) (lf 106115557138589) (lf 106115557138589)) (lf 576514084926259232)) (node (node (lf 1008894837687255184) (lf 1007675) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 133053122248883) (lf 133052584837166) (lf 133053122248883) (lf 133053122248883)) (lf 4722659250934311682080) (lf 139104396091565)) (node (node (lf 15637881001) (lf 4722915986902753198142) (lf 15637881001) (lf 15637881001)) (node (lf 828762948696850582) (lf 126456320278586) (lf 828762948696850582) (lf 828762948696850582)) (lf 62128917192783) (lf 16175194287))) (node (node (node (lf 118209782161559) (lf 16913440948) (lf 118209782161559) (lf 118209782161559)) (node (lf 96218744414351) (lf 126453501706256) (lf 96218744414351) (lf 96218744414351)) (node (lf 12685107371) (lf 126458199326806) (lf 12685107371) (lf 12685107371)) (lf 2072801)) (node (node (lf 2214797329) (lf 16577781943) (lf 2214797329) (lf 2214797329)) (node (lf 106114751766673) (lf 105563585773596) (lf 106114751766673) (lf 106114751766673)) (lf 139101174472861) (lf 135805324288167)) (node (node (lf 12081004712) (lf 576529479968325692) (lf 12081004712) (lf 12081004712)) (node (lf 16443154611) (lf 113261912113206) (lf 16443154611) (lf 16443154611)) (lf 106115557105825) (lf 925807)) (node (node (lf 11678351531) (lf 8658067569) (lf 11678351531) (lf 11678351531)) (node (lf 1515577) (lf 1572928) (lf 1515577) (lf 1515577)) (lf 123709085573265) (lf 4722875450107926216784)))) (node (node (node (node (lf 5301739535) (lf 1085498367650955440) (lf 5301739535) (lf 5301739535)) (node (lf 15906218155) (lf 8657969249) (lf 15906218155) (lf 15906218155)) (node (lf 101717107974297) (lf 1687630) (lf 101717107974297) (lf 101717107974297)) (lf 16510550231)) (node (node (lf 1523868) (lf 974903) (lf 1523868) (lf 1523868)) (node (lf 1071952929991475342) (lf 100065759117336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 68723839311931) (lf 131956428636256) (lf 68723839311931) (lf 68723839311931)) (lf 6510338127)) (node (node (lf 6510092321) (lf 576525631274811448) (lf 6510092321) (lf 6510092321)) (node (lf 8855234388183685070992) (lf 100067235512366) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 532543) (lf 135255904018598)) (node (node (lf 100067236446375) (lf 1007735) (lf 100067236446375) (lf 100067236446375)) (node (lf 4353710855362368127014) (lf 133053121708086) (lf 4353710855362368127014) (lf 4353710855362368127014)) (lf 56630687948871) (lf 909391))) (node (node (node (lf 11678122127) (lf 135256306770098) (lf 11678122127) (lf 11678122127)) (node (lf 1433647) (lf 100065222246416) (lf 1433647) (lf 1433647)) (node (lf 106115288604825) (lf 1966192) (lf 106115288604825) (lf 106115288604825)) (lf 1777753)) (node (node (lf 51681207517198) (lf 7986798679) (lf 51681207517198) (lf 51681207517198)) (node (lf 106114751783085) (lf 117657945423896) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557187741) (lf 133056342933606) (lf 106115557187741) (lf 106115557187741)) (lf 1843297)) (node (node (lf 106113677861009) (lf 8389615675) (lf 106113677861009) (lf 106113677861009)) (node (lf 133602945179827) (lf 117659421818926) (lf 133602945179827) (lf 133602945179827)) (lf 516151) (lf 16108036264)) (node (node (lf 12416524455) (lf 974911) (lf 12416524455) (lf 12416524455)) (node (lf 101717107957911) (lf 113262180548666) (lf 101717107957911) (lf 101717107957911)) (lf 130855844044942) (lf 7449731119))) (node (node (node (lf 3691192343) (lf 8389566579) (lf 3691192343) (lf 3691192343)) (node (lf 97318524510351) (lf 113259361976336) (lf 97318524510351) (lf 97318524510351)) (node (lf 549473243359494186) (lf 126457662455886) (lf 549473243359494186) (lf 549473243359494186)) (lf 6510288921)) (node (node (lf 2214830097) (lf 16577880279) (lf 2214830097) (lf 2214830097)) (node (lf 106114751783057) (lf 133051108442136) (lf 106114751783057) (lf 106114751783057)) (lf 139101174472885) (lf 4722803383716452892704)) (node (node (lf 1417385) (lf 576529479968391276) (lf 1417385) (lf 1417385)) (node (lf 133053390684339) (lf 138550143057966) (lf 133053390684339) (lf 133053390684339)) (lf 4722659250934043246624) (lf 16108069036)) (node (node (lf 1400875) (lf 2023663) (lf 1400875) (lf 1400875)) (node (lf 1107986675685277862) (lf 131953878499386) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 62127843434513) (lf 16040911055))) (node (node (node (lf 12215058583) (lf 2023543) (lf 12215058583) (lf 12215058583)) (node (lf 131403384971431) (lf 133050571571216) (lf 131403384971431) (lf 131403384971431)) (node (lf 12550824107) (lf 131955757547606) (lf 12550824107) (lf 12550824107)) (lf 1843357)) (node (node (lf 4362346521) (lf 16577650871) (lf 4362346521) (lf 4362346521)) (node (lf 132504104607917) (lf 1277980) (lf 132504104607917) (lf 132504104607917)) (lf 9298010295745849426076) (lf 135255904026855)) (node (node (lf 1368103) (lf 139104597409980) (lf 1368103) (lf 1368103)) (node (lf 12685090997) (lf 117659958689846) (lf 12685090997) (lf 12685090997)) (lf 106115490054320) (lf 7584211047)) (node (node (lf 12483657899) (lf 8658067553) (lf 12483657899) (lf 12483657899)) (node (lf 4362543159) (lf 113262583201856) (lf 4362543159) (lf 4362543159)) (lf 132505178595473) (lf 4722875450107926216752)))) (node (node (node (node (lf 43433863553039) (lf 1990771) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685025453) (lf 8657969217) (lf 12685025453) (lf 12685025453)) (node (lf 106115288719529) (lf 1753174) (lf 106115288719529) (lf 106115288719529)) (lf 14497276054)) (node (node (lf 1319069) (lf 7986896999) (lf 1319069) (lf 1319069)) (node (lf 1450033) (lf 102264782405656) (lf 1450033) (lf 1450033)) (node (lf 68723839311901) (lf 133055940280416) (lf 68723839311901) (lf 68723839311901)) (lf 794719)) (node (node (lf 106113677893785) (lf 576525630469505080) (lf 106113677893785) (lf 106113677893785)) (node (lf 1466419) (lf 102266258800686) (lf 1466419) (lf 1466419)) (lf 4228341815) (lf 1908841)) (node (node (lf 126455515512999) (lf 1007711) (lf 126455515512999) (lf 126455515512999)) (node (lf 4353710855362368126998) (lf 138550679928886) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 1695823) (lf 909359))) (node (node (node (lf 13825605775) (lf 16376553650) (lf 13825605775) (lf 13825605775)) (node (lf 4058562945784431853582) (lf 102264245534736) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 833265998702641304) (lf 1982578) (lf 833265998702641304) (lf 833265998702641304)) (lf 6510288983)) (node (node (lf 423372451980951566) (lf 7986798647) (lf 423372451980951566) (lf 423372451980951566)) (node (lf 97318524526737) (lf 123155503644696) (lf 97318524526737) (lf 97318524526737)) (node (lf 139101174472891) (lf 138553901154406) (lf 139101174472891) (lf 139101174472891)) (lf 436900846807679008)) (node (node (lf 123708011454617) (lf 1007731) (lf 123708011454617) (lf 123708011454617)) (node (lf 133603213631667) (lf 126455514972206) (lf 133603213631667) (lf 133603213631667)) (lf 516143) (lf 1941613)) (node (node (lf 15637749927) (lf 909407) (lf 15637749927) (lf 15637749927)) (node (lf 135802102669491) (lf 117660227125306) (lf 135802102669491) (lf 135802102669491)) (lf 15973605518) (lf 16175194343))) (node (node (node (lf 5838675991) (lf 139104664576181) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221931) (lf 117657408552976) (lf 131403519221931) (lf 131403519221931)) (node (lf 103916399648939) (lf 131955220676686) (lf 103916399648939) (lf 103916399648939)) (lf 123709622509721)) (node (node (lf 4362346525) (lf 16577880247) (lf 4362346525) (lf 4362346525)) (node (lf 132504104607919) (lf 138548666662936) (lf 132504104607919) (lf 132504104607919)) (lf 106115557073053) (lf 15101272273)) (node (node (lf 1482921) (lf 4722929499901061333052) (lf 1482921) (lf 1482921)) (node (lf 12416622771) (lf 102266795671606) (lf 12416622771) (lf 12416622771)) (lf 106115557171377) (lf 16913375404)) (node (node (lf 3959808043) (lf 2015470) (lf 3959808043) (lf 3959808043)) (node (lf 1107986675685277846) (lf 133053390143546) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 62128917192721) (lf 16040911023))) (node (node (node (lf 14362542231) (lf 974963) (lf 14362542231) (lf 14362542231)) (node (lf 1071953480082866342) (lf 138548129792016) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 103366643826858) (lf 133055269191766) (lf 103366643826858) (lf 103366643826858)) (lf 2072733)) (node (node (lf 6509830169) (lf 7852466233) (lf 6509830169) (lf 6509830169)) (node (lf 106114751733905) (lf 117658213859356) (lf 106114751733905) (lf 106114751733905)) (lf 4362592315) (lf 1108016365787996326)) (node (node (lf 100617059377319) (lf 1056891) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443187381) (lf 123157516910646) (lf 16443187381) (lf 16443187381)) (lf 106115490054304) (lf 7584211023)) (node (node (lf 12483674283) (lf 8658067521) (lf 12483674283) (lf 12483674283)) (node (lf 3825655833) (lf 123158187999296) (lf 3825655833) (lf 3825655833)) (lf 132506252353681) (lf 4722875450107926020144)))))
set_option maxRecDepth 65536 in
private def p2577932 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77e0ee81df0629 0xcd619581e1059d 0xcd40ee81eb05a1 0xcde0e48322866b) (w 0x55219cc06f0399 0x63c12240a98152 0x5260a482c882ab 0xb2611082230635)) (q (w 0xcee0ed81e30655 0xcf6111822505b9 0xcfe110822505c1 0xa621a0c077011d) (w 0xb1a020c0450082 0x6d2163c143027e 0x37c10d4343831e 0x9e40e4824681bf))) (q (q (w 0x21412e43458442 0x42c02d43478106 0xd2e11c82768693 0x58a09fc13f02a5) (w 0x8c17541538182 0xd260868348869b 0x6121a7c063013d 0x8f407b4351846a)) (q (w 0xd56111832086a7 0x58216dc22505b5 0x3f417f4357815a 0x88c18c435985be) (w 0xd76056805a86b7 0x92412c435f85aa 0xd7c05982d486c3 0xd8e11182ee86bf)))) (q (q (q (w 0xd721b2c23704ed 0x20408f435d8166 0xc0a1b3c12b02ba 0x2dc0ae4303843e) (w 0xdae0ec827686d3 0xdb609c80bd02c1 0xd7404c80d901e9 0xd760d483068133)) (q (w 0x48e17981230585 0x2c41018085013d 0x8f40c5436f82f2 0xdce0e5820086e3) (w 0xdd602f80b30145 0xdde14082830649 0xde609480cb023d 0xdee0ed81e705a1))) (q (q (w 0x43a1bec2150489 0x44a1bfc05500b2 0x74412a41138192 0xe060b8816c84ab) (w 0x1f212dc1d104b5 0x4f40ae43838102 0xe1602a80570182 0x5721c3c0fd05f5)) (q (w 0x71c1234389820e 0xe360c982468717 0x5ba0ffc1d103fd 0x724121438f83ea) (w 0xe4e06381148723 0x7ea0fec1c903f9 0x5e40b4439583a2 0x3740b0439783e2))))) (q (q (q (q (w 0x1c4087439982c6 0x57a1cdc16102be 0x21c0af439d820e 0x5dc0da439f82c6) (w 0xb14001828c836b 0xe860678210851b 0x57a1d1c21f04e5 0x38408f43a5808e)) (q (w 0x1401643a781b6 0xeae11082728753 0xaa1d6c17303f5 0x9ca1d7c14d0032) (w 0x53416243b1849a 0x7a40e483ac858b 0xece027815e875b 0x3d2033c06701e9))) (q (q (w 0x1840df43b5820e 0x6f419c81c4876f 0x62c00d81988673 0x36c10d43b9830a) (w 0x9021ddc2090422 0x9060e482210502 0xe821dec23304ed 0x8e40c543a1846e)) (q (w 0x6d614281b4877f 0x2621b7c1f106dd 0x8e40c4409984ea 0xf060a380e88313) (w 0x60a1e1c14d01cd 0x6ac1d441a38346 0xf160d3802a8753 0x9ca1d6c2850759)))) (q (q (q (w 0x6a41d743c78462 0x2660ab8098875f 0x9ca1d4c0430751 0x49409f43c983c6) (w 0xf2e00c83c2827f 0x5821e6c1f504ed 0x7bc1de43cf826e 0xf4e00c802e87a3)) (q (w 0x9da1eac25304e5 0x8ec13b43d783e2 0x85412043d983de 0xf76127827287b7) (w 0x5821efc25104e5 0xba1f0c0bd0256 0x4241d243e3802e 0x82a1f2c12d074b))) (q (q (w 0x1140a843e7842e 0xfae10a825487d3 0xba11fc23f04b1 0x33c07a43ed8026) (w 0x30c0b143ef846e 0x6ce0b981b287e3 0x972069c0d3023d 0x4ac0ae43f383a6)) (q (w 0x19e067806687eb 0xf221fbc1f50379 0x8541b043f9849e 0xfee097811e86c3) (w 0xe0206cc0d901a1 0x8cc1e643818002 0xffe10e827687fb 0x9721e0c0c90781)))))) (q (q (q (q (q (w 0x98c0d844018112 0x7fe0ed81fe8807 0xb212dc24b04b5 0x89c1ef44058012) (w 0x6ee0dd809e87bf 0xb8a05cc0b90141 0xe0c05242e383b6 0x4340b140a58146)) (q (w 0x42c0af4383817e 0x2ec1e744078266 0x10260378068879f 0x2c602a80b106e5) (w 0x3420d3c1a70611 0x102e108820901b6 0x6f40e2806f00c9 0x103605e83f480cb))) (q (q (w 0xa521d8c27b0761 0xba14ac0090006 0x10c148440f8012 0x9ec0fd429185fe) (w 0x27c041807c83f7 0x104e0a682d88823 0x51e16c814705d5 0x972162c14f0589)) (q (w 0x98c12144158432 0x98c1c8441784da 0x7cc058439184da 0x106606f820a8163) (w 0x27a20dc14505f5 0x75c100441d83e6 0x5260a482e883af 0x27a20fc0dd023d)))) (q (q (q (w 0x34a036c07100da 0x7cc0ea40d38262 0xd1e1a3825d00f6 0x107a210c1d30161) (w 0xb1c0a440d781ae 0xb1e0fb82768293 0x9da20fc2750315 0x98c1224423846a)) (q (w 0x4a40af442584da 0x7560ea825c884f 0x744134826304ad 0x15403e806c84d3) (w 0x10ae097815c8853 0x9da06bc07b01ad 0x304215442d83e6 0xe5613d8394885f))) (q (q (w 0xaba218c193054d 0xab2157c18f0326 0x58a219c319032a 0xabc2194435820e) (w 0x10de1b883068867 0x84206ac0d501e9 0x7dc1de4439846a 0x10ee0f38272877b)) (q (w 0xfda1a0c1e70681 0x10414843f78472 0x11e02384068083 0x4fa148c04d0705) (w 0x9ec0ff413f84fe 0x6ee13a81ba83ff 0x96a1b0c27906c1 0x8dc033425b84f6))))) (q (q (q (q (w 0xe0e0d483d280cf 0x6ca1e9c2350815 0x93c1f541b3850a 0xfae0fa8064850b) (w 0xee2203c2790745 0x9f412c43b9847a 0x6a60d483e284b3 0x612054c1430151)) (q (w 0x5341c141438472 0x6960d281b284fb 0xfaa0d9c2810509 0x92420342858472) (w 0xf8e11383f88707 0xf72054c2870151 0x86c10542878452 0x86e0f182f28417))) (q (q (w 0x572138c2710805 0x1f21f5c103026a 0x5721fcc09f010a 0x101e02d84038206) (w 0x41c21ec10300b5 0x20c1a780b0887f 0x27a058c1f30116 0x7340df434f80fa)) (q (w 0x96610a8258837f 0x80a0cac1950849 0x1e417543f987f2 0x52c21f80f1083a) (w 0x2dc05840f1816e 0xbaa212c0f106d2 0x63c13844418296 0x17c08d841c84e3)))) (q (q (q (w 0x1094220812900b6 0xb6405b80f106d2 0x9c02940f1829a 0x110e094805a884b) (w 0x3ac08f44458256 0x107402f844506d2 0x3ca075c413016e 0xda408b844500be)) (q (w 0x3c40758079087e 0xb2a075c4410826 0x1ec1bc40f1829e 0x3041c4443f80b2) (w 0xd4e00d83528713 0x812075c0eb01e1 0x33c20c40f18716 0x110611b820a8717))) (q (q (w 0x1062223c21907e5 0x7fa20cc0cf046e 0x1ac1f7417582ea 0x8dc10641ff80ce) (w 0xc4410a830e841b 0xc32225c4190893 0x3ac1c8c30b0722 0x6fa226c44b01f6)) (q (w 0x3ac226823b00c6 0xe42226c1070596 0x3ec225844d03ee 0x16a1c8c2cb01d6) (w 0x2b41fa40cb8196 0xde4049815c8897 0x7dc1a5444d8252 0x49e093825a889f))))))) (q (q (q (q (q (q (w 0x32a05cc1f30171 0x47a12dc0bb017e 0x8640ea4451819e 0x9a610a82688433) (w 0x114e10c80890829 0x32a0e5c1cb03ad 0x8ec07b80f900c2 0x75e0c9824081ef)) (q (w 0x44a120c14b0681 0x54156411384a2 0x8ac07340158032 0xa0c13940e78192) (w 0xa9c00b82ee8683 0xa9400b82dc88ab 0x4d40af4015802a 0xa960a583b0802f))) (q (q (w 0x9ca1d8c2370769 0x2d40b043b583d6 0x116605d816088af 0x4fa22dc0030059) (w 0x52c0a8413f814e 0x9ca0a8c12504fe 0x5ec0dc427f8296 0x117e07e815088bb)) (q (w 0x44a230c4330489 0x78c1ef41138296 0x42e08583b287bf 0x16a1d9c13900b5) (w 0x52c21d4463817a 0x8160bc820488cb 0xdaa1f4c28907d1 0x4941b04467846e)))) (q (q (q (w 0x11a610f831e86c3 0x1ce11d8073076d 0xf7a1dbc21700b5 0x17c06a43df8296) (w 0x11b60c781b088d7 0xf2a143c1e7050d 0x76c18b43cb8462 0x8b4170446f83ca)) (q (w 0x2bc050422d8462 0x63c0da40a180f2 0x11c603d811e815f 0xa72239c06101a9) (w 0xd4a23ac29f0492 0x11a2082c105019a 0x8bc16e44698446 0xaea116c22d0636))) (q (q (w 0x94417442bb8072 0x11de040805a85bb 0x11e6115822705c1 0xbaa23dc0390571) (w 0x94c17b447d84a6 0x1206139847f849e 0xc9a241c139088d 0x94c176448587ba)) (q (w 0x5940c781a2890f 0xe4021828a8347 0x16409a81d48517 0x94c12582f88913) (w 0x123612982d68917 0x312247c46904e5 0xfc2248c05700b2 0x69418943f1809a))))) (q (q (q (q (w 0xcca249c01b063a 0xbda126c251049a 0x93612682f90492 0x75224ac0350581) (w 0xaa224bc059042e 0xe41504499807e 0x30c02942a1807e 0xc4a24dc15f02ba)) (q (w 0xa54017449d880a 0x116e22d8296893f 0xc4a0a9c10702a5 0x88c18e43138446) (w 0x128e24582728943 0x9ca0d4c0030351 0xfc0d844a5829e 0x16424141918322))) (q (q (w 0x129e23f843a8907 0x8dc1ec838b00cd 0x33c21f820a8717 0x92c12783328953) (w 0xf32256c2730957 0x10fc02d43cd8476 0x842258c483095f 0x8dc1dd44b3846e)) (q (w 0x3b6076818a896b 0x128a06fc0df0411 0x1241e742098592 0xf3e02b84408093) (w 0x110611b81030415 0xfc25bc14f0055 0x87c110832c8973 0x10dc00984b88977)))) (q (q (q (w 0x12ec13941918322 0x8ec2394437829e 0x92c188447380ae 0x12f625d82730973) (w 0x96e065825b07e9 0xcc225ec3350979 0x4c25b4331843e 0x12c4083842e896f)) (q (w 0x100620081d4885f 0x312021c0430525 0x53c22d40c58112 0x12c60f383a288b7) (w 0x12d40a7824d061e 0xcc40da829c896b 0xe8c18741b5843e 0x12fe12682728663))) (q (q (w 0x41407c806100b5 0xaa2030c23b0036 0x94c1d540f98212 0xd940ec81ef0562) (w 0x12c2082c2a7029e 0xa9c08282b504a2 0xaa2082c191029e 0x12d40c8813b074a)) (q (w 0x7d420282aa8277 0xa840a782210562 0xf540c883650276 0xacc0f082a7029e) (w 0xe8a150c191020a 0x53c15082b504a2 0x41415981e1054e 0x6c0c541058322)))))) (q (q (q (q (q (w 0xa54145802c8543 0x4ec0a783f103e2 0xa561b281050212 0xa82155c4050625) (w 0xf3415582a1846e 0xd4c03b83928557 0xaac16482f300ef 0x9940828109029e)) (q (w 0x18415f42ab8442 0xc401c839f0586 0x4ec11082230556 0x1292030c1050212) (w 0x5cc1a142ab84a6 0xaac17a82ed05de 0x76408283cd0542 0x5ce030829506ca))) (q (q (w 0x1841b281d90555 0xbcc23e83aa80c3 0xd940ec814f00c2 0xe415e406182e6) (w 0x18609d806102e7 0x87c234807705ed 0xf641bd848108fe 0x414084814f011a)) (q (w 0x12ec253407780c2 0x186030814f00ee 0x19a03bc4ab0949 0x19e04680cf079e) (w 0x12a2082c1910551 0x6340da413b8476 0x3dc02a818904b6 0x88c234849306a6)))) (q (q (q (w 0xf6404681090276 0xf641bd8273079a 0x41409d84ab029e 0x19c07bc061011a) (w 0x19e03081050212 0x76403b4189886e 0x3dc03384bb04ee 0x23c0018474836b)) (q (w 0xde42018075014e 0x53c139805b0252 0x103407b80670976 0x41408483f100c2) (w 0x7ac236831a811f 0x6d411e80f7011e 0x23c19a8188811f 0x19c255808d01ee))) (q (q (w 0xcbc12c832c811f 0x19c25d814f076a 0x3040ae812101ee 0x12ac0828109011e) (w 0x23403384bd00ce 0xaf2033c0f7029e 0x414033803907ca 0xd9c02d406780c2)) (q (w 0x23e11b80cf07ce 0x105207bc40d095d 0x23c07b8491018a 0x19c097842b011a) (w 0x4bc229408f80c2 0x30403583ef00ae 0x19c030842b011e 0x1ac02682a880d7))))) (q (q (q (q (w 0x184097819102be 0x1860c880f900ce 0x652033c27f05d5 0x452035c2a90892) (w 0xa040fe408f8296 0x3160a783908183 0x119207bc059088d 0xa0c12240f984a6)) (q (w 0x4560d5840e820b 0xb1a073c14b01cd 0x77406041898476 0x646081844c8183) (w 0x4520cac14507d1 0x8e419c4115829e 0x216042805a836b 0x1c0eec223052d))) (q (q (w 0x2ac12040078626 0x1c0ee8223063a 0x2fc21a400786c6 0x5e08180168157) (w 0x18419382870631 0x11a403b40bf829e 0xad203bc08d06f6 0xac20fec29d0352)) (q (w 0xdac11d829b0352 0xada0f5c14f03d6 0x1294124829f0352 0x7f4234814f03d6) (w 0x92421d41a9829e 0x53c0d48321063e 0x14402781a988d2 0xca205fc031017e)))) (q (q (q (w 0xd6c0a782730496 0x122a0f5c06103ce 0x129404682370952 0x2fe05f8467017e) (w 0x14405f822308b5 0x121205fc03103d6 0x53c05f819b00c2 0x42423041eb83ce)) (q (w 0x1ec109836701f6 0x4bc0678451068e 0x7f41ea82f083fb 0xd940ec814f011a) (w 0x66c03080bf03d6 0x66c1ad41eb817e 0x2fe03080bf03d6 0x3020f5c14f0945))) (q (q (w 0x40c21340c183a2 0x3be077811e83fb 0xbe2120c27f05e9 0x10c4177424584fe) (w 0xcc06181a884b3 0x58c09682bd0552 0x54c1f0843d02be 0x11a425f80bf00ee)) (q (w 0x110c25f40c3829e 0x4240af8163010e 0x2fc03b81530186 0x1de0f38469029e) (w 0x1dc030819b0611 0x30e05f839c80ef 0xbb2096c0cf0881 0xd1417983cd02ea)))))))) (q (q (q (q (q (q (q (w 0xa3c177843105ea 0x128c0a582f90296 0x4b4053843d0176 0x5840af80fb0212) (w 0x6a603b80c3017e 0xc4a12dc3fd0591 0x7741aa825b02ea 0x6a402d80bb0942)) (q (w 0x58405381030186 0x119c03b80bf02be 0x40c231417580ee 0x30c0ba815f02c2) (w 0x4ec0ff40c3817e 0x30c0ab81eb02eb 0x1a0d4c08d00ee 0xb2405581dd879a))) (q (q (w 0x334070820c83d7 0x6a40f5805b019b 0x55c0ba8087017e 0x38604680770186) (w 0x3840b1812d05d5 0x122c13f8077017e 0x2fc0708163025a 0xcc24e412d80ee)) (q (w 0x42415682bf079a 0x4dc11182c904da 0x41c1cc812d00b6 0x30c05f80e102c6) (w 0xbaa061c07708ce 0x30c05f81530716 0x128a070c08d00ee 0xf64164412d8296)))) (q (q (q (w 0x2fc0a9838b025a 0x38404680770186 0x3e417540c383ce 0x2fc083815f025e) (w 0x77416440e18186 0x2ac0af812f01c2 0x2ae06180bf020e 0x4bc228847702c1)) (q (w 0x11f403340e1802e 0xd9405580e103b2 0x19e05f80c300ee 0x16c1e680bb000d) (w 0x5c0b080670592 0x1dc06180ab01c2 0x5c05583b3017e 0x16a003c0c3017e))) (q (q (w 0x5c003836d02a6 0xb2a003c0bf0186 0x46407a40178166 0x15c165805f01aa) (w 0x41c003801702ba 0xb4406082ce802f 0x15c05380b306be 0x27c08d807c80cf)) (q (w 0x9d402a82cb00be 0x5c11d806702ba 0x7ea00bc107000e 0xa5c0e881c902ee) (w 0x63c190831d0636 0x57405a833b0362 0x1c01882cb0612 0x42407d806a80cf))))) (q (q (q (q (w 0xcec255846904e6 0xe0c19b841680d7 0xca41938325042a 0x19c07d833b00d6) (w 0x18c0fb81be80cf 0x5c033806b8476 0xc5a033c0070596 0x1de0ef832b03d2)) (q (w 0xb3c151821503ad 0xb4c16882d5059a 0x24c00f80f28157 0x57422580cb023e) (w 0x7e00380ab018a 0x24e18d81930561 0x5c234801f04e5 0x19c027833b0956))) (q (q (w 0xbd406082f2803f 0xf6a05fc27f05f2 0xbdc17a82f30862 0x9cc0a582ef05f2) (w 0xcec25584690187 0x19c027801f01ab 0x7c03582ca803f 0xbc200fc017000e)) (q (w 0x9cc0a582ef04e2 0x12ac018846900cf 0xb2c0c484450676 0x38600f8017000e) (w 0x12ac23484450185 0x62416540c38676 0x38402780c301eb 0x5e0038017003e)))) (q (q (q (w 0x16c050801101e1 0x2dc0f980fb0206 0x1c16580530936 0x10cc00b838908d2) (w 0x4241b482ca8023 0x4441a68010803f 0x460038017003e 0xcb2050c3e3065d)) (q (w 0x78c19740c383c6 0x9cc061837d01c3 0xda407d80eb049a 0x10cc23480110596) (w 0xf640038017003e 0xfb40794011802e 0xdd404f8001022e 0x7cc075844500be))) (q (q (w 0x5c01880070596 0x7e008815b02b2 0x22e1b9808b0395 0x1c16581f302b6) (w 0x440ac801f070a 0x17c1a740f1802e 0x3c4099813700b6 0xb2c1ec815b03e6)) (q (w 0x5c0088007003e 0x1e407782768023 0xe241b4840300b6 0x3a00fc0b703e6) (w 0x7c2228375072e 0x3a00fc1f300a2 0x28e0f980a306de 0x11a4247837d0185)))))) (q (q (q (q (q (w 0x28419940c3849a 0x30c1e480928143 0x16c05180630142 0xe241b4840301f6) (w 0x2dc028804f08d2 0x3ac165801f049a 0x24e00b8011000e 0x5641ec83850115)) (q (w 0x2dc0f9801f0126 0x5c008804b0596 0x10f40af4011800e 0x2cc22280ad0166) (w 0x4ac083805a802f 0x7e1cc816102c6 0xa62025c0b300d5 0x2aa045c28b092a))) (q (q (w 0x3d40088017000e 0x1c1654017800e 0x29c060830a8127 0x24c0c480a1861a) (w 0x4240af812906be 0x7c0088007002e 0xcec05f40178022 0x29c025824d08d2)) (q (w 0x7e00b80070596 0x58c084801701a9 0xb2c0c48011003e 0xe6402d4017800e) (w 0x7e0a982cb016e 0x2f40b080b10595 0x1c0088017003e 0x82c0c883ee8023)))) (q (q (q (w 0x8dc06782cb0832 0xbb40fc8364802f 0x96422a818302ca 0xb240a582ef05e6) (w 0x4400380170596 0x5c2458273003f 0x4423382c9000e 0x24c02780668127)) (q (w 0x5c24582c908ce 0xef40188011000e 0x19e00880070596 0x7a049c09906c9) (w 0x7e00382cb0312 0x4400380170411 0x4dc1ab401f803e 0x7dc20881608133))) (q (q (w 0x57a025c04b00c6 0x7c08481630126 0xb2c033804b08ce 0x5e0088007002e) (w 0xb2c00fc1f306c9 0x460088017000e 0xb2c1bd84ab086d 0x5e008823d0952)) (q (w 0x2cc04b80cb023d 0x4411e815b04ee 0xc3a025c0170896 0xc34188812104d2) (w 0xd7a025c04b02ba 0x57c0b181290142 0x31400b808d0096 0x12ec255833b04e6))))) (q (q (q (q (w 0x2741bc820a8097 0x10641b280cf07de 0x4411e80170096 0xcac1108240802f) (w 0x18e110830a8097 0xcec152801705d5 0x5c245833b048a 0x88413f406780c6)) (q (w 0xcec033804a8127 0x11aa00bc0170916 0xe8c193404b80ae 0x6d202bc0610956) (w 0x4c1b8406783ea 0x53c02b8051093e 0x4400b80670062 0x5c0c482cb06f6))) (q (q (w 0xd940fb813a80af 0x9dc25b841e8143 0x441658031047a 0x29e11e80de8147) (w 0x5c02b83bd0145 0xdec0a7833080af 0x4f2051c2cb0956 0x57c0b18087019a)) (q (w 0x4405180a1014e 0x442278057002e 0xcc202bc023002e 0xb2c0a7824d06f6) (w 0x8f41dd405780ae 0x113c02b80a18022 0x12b200bc0170022 0xdac00b84bb01d6)))) (q (q (q (w 0x5c1ec8011047a 0x5e11080f88023 0xc2a008c0a10021 0x79418a40578126) (w 0x4241c682a28127 0x86422983f501f6 0xb440e4812f087e 0x4400382cd059e)) (q (w 0x3b41fd40078976 0x1541fa80a1810a 0x10fc10c841508a6 0x44003823d025e) (w 0x5840fe8452800f 0x1e1d080068147 0x4400383a1085d 0x114c04b8378800f))) (q (q (w 0x2bc14940a7825e 0xc41838309061a 0x440cd8007016a 0xc241d683048157) (w 0x7e40cd830d0616 0x73c04280ef04ee 0x10ac2018107082a 0x1c008812f0156)) (q (w 0x41c0508414810b 0x9dc053842b0806 0x28a050c12f047a 0x1c09780a1010a) (w 0x108420340858022 0x16a050c389016e 0xf9c04e80790762 0x8dc1b280cf08a2))))))) (q (q (q (q (q (q (w 0x4bc00380a1010a 0x340b740078022 0xbc400b8322801b 0x12c13a834e802f) (w 0x42025c0b300be 0x41c025405f8336 0x21605981628097 0x15a04ec25305e1)) (q (w 0xcec00382eb08fa 0xb2c030801680af 0x16a00bc05f000e 0x10841f583650096) (w 0x15c00b80b703e6 0xc22003c011000e 0x4602f82cb00c2 0x4200bc13908b1))) (q (q (w 0x1e003823b058e 0xc3415481010151 0x1c17d401185f6 0x6c183404b828a) (w 0x15e0cf80248037 0xeaa02fc1f902dd 0x12e025830b0676 0xe84030c24f061d)) (q (w 0x12e02580a188fa 0xbea051c0450575 0x78c18040a7808a 0x2ae0f1830a8153) (w 0x2be0a4843b0595 0xbec055814507b9 0x2c625d8007061e 0x2c2049c1e30125)))) (q (q (q (w 0xb2405780bd8742 0xee405e847d000e 0x12c058801f035a 0xc3412a8310803f) (w 0xeea025c26704c2 0x2be11b81a70336 0x69a058c1ab0609 0x85402540bd8336)) (q (w 0x2f4057830f0622 0x2c41ae823d07ae 0x1ce03984728097 0x62a057c0fb01cd) (w 0x12c0d38197003a 0x9d40b4404b830a 0x612025c0b10096 0xe5205ec1a7036e))) (q (q (w 0xc44186830b0392 0x2c40bc80bd0472 0x5c40d3819b04de 0x9cc025c35d0096) (w 0x2f602581b08163 0x80a01ec03d05f5 0x79417e40bf827e 0x6c411f81948183)) (q (w 0x43404240c38096 0xbfc01b82c0810b 0x12c01540a38146 0x31614183088057) (w 0xb201ac0350525 0x12c1a0402d8096 0x89410f82e48197 0xbe025802e819b))))) (q (q (q (q (w 0x6ba014c04b0051 0x12c1e340cf8096 0x37e02583e281ab 0xf7a075c04b01f1) (w 0x12c14340ed8096 0x3c602583aa81df 0x7a003c04b000d 0x102420e401f8096)) (q (w 0x3ce0f680b08097 0xf2a07cc171019d 0x61418341018192 0x52c12880b08207) (w 0x92c13d80b0820f 0x1a6034809e8213 0x2b605683b70801 0x2c2084c1db0211))) (q (q (w 0x1c423b410d83ce 0xdca038c16102be 0x2f2088c05503a6 0x53c0174117831e) (w 0x46611180b0805f 0x2f2094c21f0161 0x5a418240bd8506 0x14405a81628257)) (q (w 0x106c0038412825b 0x314003413384c6 0x3160cd80c4826f 0x412069c05901a5) (w 0x4d424b4139831e 0x4ee022809c826b 0x122a09ec4b300c1 0x94c15c413f8336)))) (q (q (q (w 0x2742458039033e 0x4bc0514039827e 0x115c00b8470828b 0x8c0a2808b0146) (w 0xc4401c80310336 0x7c410240178496 0x7e141801e8073 0x32a045c14d0055)) (q (w 0x16406b40cb8446 0x5160f983f881af 0x12e2061c2890185 0x2dc24441498336) (w 0x2040388471042e 0x11f409783fb02c2 0x14a040c4b900c2 0xc22013c0270336))) (q (q (w 0x9c02882af020a 0x2cc21580fb0692 0x84c132847100b6 0x204030820f042e) (w 0xc22013c4b9025e 0x3ec02780518272 0x9c02a8367021e 0x9941078213042e)) (q (w 0x20425c813d00c2 0x66c08b809c804f 0x9c25c801704be 0xe1c0cd8050802f) (w 0x5c09e826505b2 0x18410784b90426 0x5c21c8306802f 0x9e4188401780c2)))))) (q (q (q (q (q (w 0x4dc003819b004f 0xb5c11782f2800f 0x14609280c2809f 0x4a2029c0070735) (w 0xd415e408180c2 0x276148805a806b 0xde15e803705f5 0x33a061c18f01f1)) (q (w 0x108c18740f9831e 0x8c4183822b020b 0x38c19f411783de 0x1bc1a74117822e) (w 0x7cc0b6412980aa 0x206040830e826f 0x1c16c8031075d 0x4f6097830702c2))) (q (q (w 0x4f405b80b30159 0x4bc0ea40ad825e 0x4cc058413d816e 0x5c1bb83070446) (w 0x4f405b846f01b6 0x5bc0cd80b300b6 0x4f41d38097012a 0xc2204bc0b300b6)) (q (w 0xc40cd8433017a 0x25c0ae834902c2 0x1e40694097825e 0x25e00380ad012e) (w 0x14e02c812f00a5 0x84c0aa83cb05bd 0xcf41bb825d018e 0x1c407d8089023e)))) (q (q (q (w 0xc1c0af816107c2 0x1c0cd8059025e 0xebc146802c8113 0xc402680ad800e) (w 0x1c18382c50112 0x2ec2124089812e 0x224029819b0856 0x14e003808906fe)) (q (w 0x1c0af80d70735 0xaa044c097025e 0x1c0448031002a 0xc405640158266) (w 0xb14183812f02be 0x4bc0af804d000e 0x14c00a8349012e 0x1361e8830e802b))) (q (q (w 0xc3a029c00705b1 0xe5c18240898422 0x9e0628026812f 0x61a056c0af02c5) (w 0xebc18340b38026 0x2f61de830e8177 0x3ca058c0270161 0x9c06a40c5804e)) (q (w 0x356013810681a7 0xc3a06bc0090609 0x8d418740db846e 0x41e107830e81e7) (w 0x90a08fc027048d 0x9c12b412f804e 0x52e119830e827b 0xc3a0a7c2070605))))) (q (q (q (q (w 0xf4c18741538742 0x37e01380de82ab 0xc3a07bc20701ed 0xff418741578776) (w 0x3ae01380ea82b3 0x3ba076c02701d9 0x81c23440ef804e 0x3c601380f082b7)) (q (w 0x9320afc2070975 0x81c2414165840e 0x1ce103807282db 0xc3a066c2070199) (w 0x9c08c41758816 0x18610380608233 0x202086c0270219 0xc3a013c207004e))) (q (q (w 0xd441874081826a 0x5de0f18322826b 0x2c20a0c14105f5 0x184058407780ee) (w 0x61e06680b08307 0xbca0c7c1e70595 0x73c09e40df81be 0xdb401b808a827b)) (q (w 0x61400981990042 0x66c0cf80f30316 0x41c09880d88043 0x2ac065408b87e6) (w 0xbac0a3814b04a6 0xe1c09c40cb82ea 0x22c10980cb002a 0x66c1848021060e)))) (q (q (q (w 0x60a010c11701c6 0x50408b811103b2 0x8407b808702da 0xb2c0dd842c8117) (w 0x804041811701d6 0x21c0e9808b03de 0x4c4175802101ee 0x39a010c02101ee)) (q (w 0x634067408781fa 0x32e0e3811e8117 0xc2206cc0a70611 0x10c18440e782e6) (w 0x3ae0cf80e68087 0x92077c0ef0595 0xfc15340f7833a 0x5340698306807f))) (q (q (w 0x41e1a5801481a7 0x62a01ec03d0551 0x4cc058411181e6 0x32a060c0c10163) (w 0x4cc08c40cb831a 0x1de0998076822f 0x2c208cc1f70149 0x4cc015411f8676)) (q (w 0x24609980908057 0x392016c1330059 0x4cc07440e58266 0x4c609983a881d3) (w 0x3c209cc1330789 0x4cc08440f18266 0x436099810c8213 0x9a062c1330189))))))))) (q (q (q (q (q (q (q (w 0x4cc0c340278266 0x51e09981828283 0x37a077c13301dd 0x45416540df8266) (w 0x4ce0ec80b0822b 0xb2a0a6c2210345 0x45c183410d821a 0x5ce0af80b082db)) (q (w 0x51a0c1c0190781 0x122c058418783b2 0x11e40aa822c8323 0x65600980288327) (w 0x2c20ccc0e10161 0x4c07441a38592 0x6a602282e8834f 0x3a20bac14b02e9))) (q (q (w 0x324115805d0032 0xbac16c81750232 0xaa41f8800e81d3 0x3e07d80ff070e) (w 0x3fe0fb81290399 0xe5c184804301f1 0x3c09741198016 0x5c418882150232)) (q (w 0x3fc03e81450042 0x26c04a81c1038e 0x8ac07181f701d2 0x1740d3818a801f) (w 0x3c1838239038a 0x8ac064807f03ee 0x62403f400f85d6 0x3e00782d90043)))) (q (q (q (w 0x3e007802102e9 0xba010c0970619 0x4009801b007a 0xb2c003838f077e) (w 0x7bc0e6401b8312 0xbe11d81c50386 0x35c017805d0121 0x3ba00dc3070036)) (q (w 0x1540c7801b0312 0xb2c007815300ea 0x62403d401b8312 0x8c007401b8036) (w 0xf611c80ba805f 0xbc0cd80e7058e 0x6c02c807b05b2 0x1e4037805a805f))) (q (q (w 0x15603281bd038a 0xb2c07380090059 0x7d40fb819f060a 0x16605383ae8013) (w 0x15411c8107060e 0xbc0cd83090012 0x2600d82d9001e 0xbe0ed81e50041)) (q (w 0xcc038810b0551 0x9dc01e8031006e 0x46c01181a1057a 0x3c004801b05b2) (w 0x6140cb801c8067 0x12e40a0403d8316 0x1be08e808880ab 0xcc13a81d900aa))))) (q (q (q (q (w 0x26007801b0012 0x61a007c27500dd 0x24185800f044e 0x11f41108132801f) (w 0x3e00780090616 0x64200dc0f30079 0x3c1ff8025033e 0x2c408e80168067)) (q (w 0x2ac007803307fe 0x17407240098012 0x1d40ae809f01f6 0x324089808f0242) (w 0xce1158146801f 0x7420f806d021d 0x4b422b80dd0012 0xa4a02ac0070062))) (q (q (w 0xc2415480550076 0x1264184403b8932 0x7b40f0802080ab 0xb6402a801b0066) (w 0x6e01d82cb000e 0x612010c19d0069 0x8ac03b4035832e 0x5fc01a823908ba)) (q (w 0x65c09a80610372 0xb64018801b0042 0x12404e4021800e 0x84073801b008e) (w 0xbc200dc0210086 0x6c06c40218352 0x6e00d8037033a 0x2c201ac00b0595)))) (q (q (q (w 0x1cc035403b83c6 0x1560bb80b08093 0x422035c08300b5 0x5f4006406d8462) (w 0x1c60c4806f82d2 0x854092813d017d 0x50c06583f680e7 0x1de17180b080eb)) (q (w 0xbac18480510621 0x960308025033e 0x1140cf83610651 0x8601280210146) (w 0x51a012c1f70091 0xb2a024c01b02b6 0x53c060405183ee 0x1d2010c0610042))) (q (q (w 0x1d610f82d901fa 0xdea038c1f500e1 0x1ca012c071004a 0xb9c0fa80610186) (w 0x1d4183835901fa 0x84013802505d6 0x404173407180ae 0xc1c02b807102a2)) (q (w 0x9c01282eb00ea 0x76c18640258042 0x96013802500e3 0x1240c7800b026d) (w 0x94020802102fa 0xc940ed80268017 0xbec01280450016 0x8624380b08017)))))) (q (q (q (q (q (w 0x52c012c05702ad 0xb62005c00b0083 0xdac0134049844a 0x66c00540578476) (w 0x15c11d802480eb 0xde0ce803680af 0x15c18281e50281 0x3340a3407980c2)) (q (w 0x1e603c804080f7 0x1e40b380970015 0x1d424580768017 0x15e0058057019a) (w 0x2c17a81b305f1 0x15c00c808700ea 0x1e40058067060e 0x37c005c2fb0082))) (q (q (w 0xee01d82e08083 0x18402bc00b02e5 0x1d60f182e080cf 0x78c089819f0245) (w 0x2c033801f00ea 0x57c03080550082 0x38401340418016 0x1d2013c00b0082)) (q (w 0x9c00f80b108be 0x10406f816502be 0x3b4191401f8016 0x7e005801f05e2) (w 0x2c0af81990336 0x92402b402780c2 0x9240394041804e 0x57c10d80b080ab)))) (q (q (q (w 0x5e402a40578492 0x15c02081d90126 0x7e013801f0016 0x2c00f833b0081) (w 0x2c16e8172803f 0x7c00580a9003e 0x9e19f80b0803f 0x9600f80db0049)) (q (w 0x2ea013c00b004e 0x9c012848d02aa 0x2c055401f803e 0x6c0d1401f803e) (w 0x7c09d801f0016 0xdc0bb402581ee 0x7c0058045004a 0x13c058400b85f6))) (q (q (w 0x960c980b0803f 0x62a013c00700f5 0x6418380330296 0x2f408a40378026) (w 0x82019c0370066 0xb64003803305b6 0x860138159000e 0x63c052805d0305)) (q (w 0x14a013c1d904d6 0x14a019c30704fa 0xc1c0008021004e 0x2f40c740278066) (w 0x9e1758021004e 0x9c11c82c70509 0x840f28305000e 0x9e05e837a8043))))) (q (q (q (q (w 0x8416c801b01a5 0x8c406a4033800e 0x58c05a8042806f 0xdc16c40418062) (w 0xde00d8307000e 0x1c4022c2eb0042 0x11c042805a809f 0xda023c0310132)) (q (w 0x10202ac021031e 0xb6400c8055015e 0x8400d8307000e 0x11c0c7804480ab) (w 0x154178847b007e 0x2dc056403f8042 0xdc04b81ed0596 0x1c16c80190062))) (q (q (w 0x13c010801b060e 0xca010c2eb007e 0x134010802704a6 0x2c2010c2eb0042) (w 0x1c0124027827e 0xce12980210676 0xcc05b81f3001d 0xec010800708f2)) (q (w 0x3e010800708f2 0x7cc00c8105060d 0x14c00780330056 0x3c0c78024801f) (w 0x1a2007c021000e 0x5841cc842900d6 0x1c0f980b70082 0xcc08680310042)))) (q (q (q (w 0x1c00d8021045a 0x7a007c253001e 0x84007821b000e 0x5c04080d0803f) (w 0x7c003848b00c2 0xae0a682ec804b 0x7c407c83810051 0xc1c00c802505e2)) (q (w 0xb5c00f806102aa 0xbcc0158007001e 0x554183801905e2 0xb5c010801f00c2) (w 0x122c0758007001e 0x4fc08f400f803e 0x840038193001e 0x4dc04d804a803f))) (q (q (w 0x1c05b81450072 0x43400781790042 0x4fc0108193003e 0x9a00fc00f000e) (w 0x24c00780070326 0xb2a007c021003e 0x234032401f83f2 0x9605c82ca8043)) (q (w 0x32013c05f0595 0x234037400d811a 0x6e00d83068057 0x59c006817b0255) (w 0x2e007800a801b 0x54c005400f8046 0x2e00a800a8047 0xb200ac1ef0041))))))) (q (q (q (q (q (w 0x312018c00f01ce 0xbea019c0e30092 0xcc16c8007024e 0xc40cd83110972) (w 0xaf4186830501ae 0x39c0d24033801e 0x6d2007c00f0612 0x1b4183403780a2)) (q (w 0x3c0cd8311006e 0xc1401980f505b2 0x8e401e400f861a 0xe601182d88067) (w 0x4c00c8111060d 0x67c16c80e70272 0xc2425c80610142 0x88423780b10027))) (q (q (w 0x2c201dc00f0616 0x11bc01d803d8292 0x3e007830b0442 0x7bc11c83b90041) (w 0xb600d802c8043 0x641e1800b070d 0x12e4132802d0302 0x5c06380a105b2)) (q (w 0x660128292802f 0x5c098800101ae 0x12e40cd8309060a 0x31200bc009001e) (w 0xc1c010830b0442 0x8600b800f060a 0x9611882290071 0x9400b80c50609)))) (q (q (q (w 0x5c05840218042 0x62a016c30503ca 0x6c016821d032a 0x1400c4039860e) (w 0x2400783050002 0x1408b8038800b 0xc140f280170042 0x87c0118014800b)) (q (w 0x3c016821d00c6 0x18c07a80328013 0x240028307005a 0xc140f28017022e) (w 0xaa004c167000b 0x42007c00503e2 0x62c0cb801d000e 0xc400682750206))) (q (q (w 0x14007801b060e 0x12e40058058800f 0x2c40c080a105b2 0xc340f083090017) (w 0xf40038025001e 0x94007830d03c2 0x22c0814007800e 0xc24110800b0036)) (q (w 0x7d40b8817b0616 0x5bc0b5829304ea 0x78400380010006 0xe002800f061a) (w 0x1e001801f0009 0x2e00180270009 0x1e00381690009 0xd2000c0010015))))) (q (q (w 0x1600580050006 0x4a003c171000d 0x634059400b8292 0x10c18480cf0052) (w 0x1e00280070002 0xb62006c00b02da 0x3405580f504fa 0x40218007060e)) (q (w 0x25a000c0050006 0x2002c0010012 0x3c41854001805e 0x40058307006e) (w 0xe01280050006 0xc000800b0161 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577932 : (runProg 5 (evenMask 217) (s2577932,get4 s2577932 0) p2577932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h79 h95 h97 h109 h111 h117 h124 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u82 := Z884
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u81 := (R u97 Z3992 97)
  have u114 := (R u97 Z4090 97)
  have u53 := (R (R u97 Z4094 97) u117 117)
  have u60 := (R (R u97 Z4100 97) u124 124)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨Z300,(R Z2907 u128 128),Z300,Z300⟩,⟨(R u82 Z1103 82),(R u63 (R u60 Z3269 60) 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 Z1413 60),Z4073,(R u60 Z1413 60),(R u60 Z1413 60)⟩,Z2170⟩,⟨⟨Z598,(R u63 (R u60 Z3023 60) 63),Z598,Z598⟩,⟨(R Z1179 u95 95),Z3918,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1500,Z4123,Z1500,Z1500⟩,(R u110 (R (R Z2381 u102 102) u106 106) 110)⟩,⟨⟨(R u15 Z785 15),(R (R u60 Z3092 60) u188 188),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1226,Z3952,Z1226,Z1226⟩,(R u63 Z1560 63),(R (R Z2643 u99 99) u113 113)⟩,⟨⟨Z952,(R u63 Z3235 63),Z952,Z952⟩,⟨(R u82 Z1332 82),Z4044,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R (R Z1656 u95 95) u128 128),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z2959 u105 105) u113 113) u125 125),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u82 Z1115 82),(R u63 Z3274 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1426,(R u97 Z4086 97),Z1426,Z1426⟩,(R (R Z2221 u99 99) u111 111)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u143 143),(R u63 Z3030 63),(R (R u15 (R Z746 u13 13) 15) u143 143),(R (R u15 (R Z746 u13 13) 15) u143 143)⟩,⟨Z1191,(R u97 Z3927 97),Z1191,Z1191⟩,⟨Z1527,Z4140,Z1527,Z1527⟩,(R u63 (R u15 Z2401 15) 63)⟩,⟨⟨Z817,(R u63 Z3125 63),Z817,Z817⟩,⟨Z1248,Z4019,Z1248,Z1248⟩,(R u63 Z1568 63),(R u60 Z2652 60)⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R u63 Z3240 63),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R Z1367 u155 155),Z4050,(R Z1367 u155 155),(R Z1367 u155 155)⟩,(R (R (R Z2005 u99 99) u101 101) u111 111),(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z388,(R (R (R Z2964 u105 105) u113 113) u125 125),Z388,Z388⟩,⟨(R Z1155 u151 151),Z3903,(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1447,(R u97 Z4102 97),Z1447,Z1447⟩,Z2230⟩,⟨⟨Z777,(R u63 Z3037 63),Z777,Z777⟩,⟨Z1212,Z3934,Z1212,Z1212⟩,⟨Z1535,Z4162,Z1535,Z1535⟩,(R (R Z2458 u46 46) u176 176)⟩,⟨⟨Z823,(R u63 Z3137 63),Z823,Z823⟩,⟨(R (R Z1282 u73 73) u81 81),Z4030,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,(R Z1629 u160 160),(R u53 Z2755 53)⟩,⟨⟨(R u82 Z1007 82),(R u63 Z3246 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1375,Z4056,Z1375,Z1375⟩,Z2011,(R u127 Z2840 127)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R (R (R Z3015 u106 106) u114 114) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1162,Z3909,Z1162,Z1162⟩,⟨(R u77 Z1479 77),Z4115,(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R (R (R Z2275 u100 100) u106 106) u124 124)⟩,⟨⟨(R u15 Z781 15),(R u127 Z3061 127),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1218,Z3945,Z1218,Z1218⟩,Z1541,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u82 Z910 82),(R (R Z3200 u46 46) u190 190),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1319 82),(R u97 Z4037 97),(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z1644,Z2806⟩,⟨⟨Z1051,(R u63 (R u60 Z3265 60) 63),Z1051,Z1051⟩,⟨(R Z1392 u95 95),Z4064,(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2045,(R u127 Z2852 127)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z308 15),(R Z2909 u128 128),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1107 82),(R u63 (R u60 Z3270 60) 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1421,Z4076,Z1421,Z1421⟩,(R Z2195 u171 171)⟩,⟨⟨(R u109 (R u77 Z654 77) 109),(R u63 (R u60 Z3024 60) 63),(R u109 (R u77 Z654 77) 109),(R u109 (R u77 Z654 77) 109)⟩,⟨(R Z1180 u95 95),Z3922,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1503,Z4135,Z1503,Z1503⟩,(R u63 Z2388 63)⟩,⟨⟨(R u15 Z786 15),(R (R u60 Z3093 60) u188 188),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1228,Z3955,Z1228,Z1228⟩,(R u63 Z1562 63),(R (R Z2644 u99 99) u113 113)⟩,⟨⟨Z961,(R u63 Z3236 63),Z961,Z961⟩,⟨Z1341,Z4046,Z1341,Z1341⟩,(R (R Z1657 u95 95) u128 128),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨⟨Z336,(R (R Z2960 u113 113) u125 125),Z336,Z336⟩,⟨(R u82 Z1120 82),Z3896,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1432,(R u97 Z4092 97),Z1432,Z1432⟩,(R (R (R Z2222 u99 99) u105 105) u111 111)⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u143 143),(R u63 Z3031 63),(R (R u15 (R Z747 u13 13) 15) u143 143),(R (R u15 (R Z747 u13 13) 15) u143 143)⟩,⟨Z1192,Z3928,Z1192,Z1192⟩,⟨Z1528,Z4154,Z1528,Z1528⟩,(R u63 (R u15 Z2402 15) 63)⟩,⟨⟨Z819,(R u63 (R u53 Z3126 53) 63),Z819,Z819⟩,⟨Z1262,(R u97 Z4021 97),Z1262,Z1262⟩,(R u63 (R u15 Z1569 15) 63),(R (R (R Z2697 u100 100) u114 114) u124 124)⟩,⟨⟨(R u82 Z997 82),(R u63 Z3241 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1369,(R u97 Z4052 97),Z1369,Z1369⟩,(R (R (R Z2006 u99 99) u101 101) u111 111),(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z512,Z2965,Z512,Z512⟩,⟨Z1156,(R u97 Z3905 97),Z1156,Z1156⟩,⟨(R (R Z1470 u13 13) u157 157),Z4103,(R (R Z1470 u13 13) u157 157),(R (R Z1470 u13 13) u157 157)⟩,(R u60 Z2233 60)⟩,⟨⟨(R u15 Z778 15),(R u127 Z3055 127),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1213,Z3936,Z1213,Z1213⟩,⟨Z1538,Z4166,Z1538,Z1538⟩,(R (R Z2459 u46 46) u176 176)⟩,⟨⟨(R Z825 u79 79),(R u63 (R u53 Z3139 53) 63),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1285 u73 73) u81 81),Z4031,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,(R Z1630 u160 160),Z2794⟩,⟨⟨(R u82 Z1011 82),(R (R u63 Z3247 63) u191 191),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1388 u95 95),Z4059,(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2019,(R u127 Z2841 127)⟩⟩,⟨⟨⟨Z548,(R (R (R Z3017 u106 106) u114 114) u124 124),Z548,Z548⟩,⟨Z1167,Z3912,Z1167,Z1167⟩,⟨(R u77 Z1481 77),Z4118,(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u110 (R u109 Z2358 109) 110)⟩,⟨⟨(R u15 Z782 15),(R u127 Z3062 127),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1222,Z3946,Z1222,Z1222⟩,Z1542,Z2629⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z3201 u46 46) u190 190),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1323 82),Z4038,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z1646,(R u63 (R u53 Z2808 53) 63)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R u63 Z3266 63),(R (R (R Z1072 u69 69) u81 81) u117 117),(R (R (R Z1072 u69 69) u81 81) u117 117)⟩,⟨Z1394,(R u97 Z4066 97),Z1394,Z1394⟩,Z2046,(R Z2880 u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z309 15),(R Z2910 u128 128),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u82 Z1109 82),(R u63 Z3272 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1423,(R u97 Z4080 97),Z1423,Z1423⟩,(R (R (R Z2217 u99 99) u105 105) u111 111)⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u79 79),(R u63 (R u60 Z3025 60) 63),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u79 79),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u79 79)⟩,⟨(R Z1181 u95 95),Z3923,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1504,Z4137,Z1504,Z1504⟩,(R u63 Z2390 63)⟩,⟨⟨(R u15 Z787 15),(R (R u60 Z3094 60) u188 188),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1231,Z4017,Z1231,Z1231⟩,(R u63 (R u15 Z1563 15) 63),(R (R Z2646 u99 99) u113 113)⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R u63 Z3237 63),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R Z1363 u155 155),Z4047,(R Z1363 u155 155),(R Z1363 u155 155)⟩,Z1763,(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R (R Z2961 u105 105) u125 125),(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨Z1129,Z3901,Z1129,Z1129⟩,⟨Z1437,(R u97 Z4096 97),Z1437,Z1437⟩,Z2223⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u143 143),(R u63 Z3035 63),(R (R u15 (R Z748 u13 13) 15) u143 143),(R (R u15 (R Z748 u13 13) 15) u143 143)⟩,⟨Z1210,Z3929,Z1210,Z1210⟩,⟨Z1529,Z4155,Z1529,Z1529⟩,Z2435⟩,⟨⟨Z820,(R u63 Z3128 63),Z820,Z820⟩,⟨Z1265,Z4023,Z1265,Z1265⟩,(R u63 (R u15 Z1572 15) 63),(R (R (R Z2699 u100 100) u114 114) u124 124)⟩,⟨⟨(R u82 Z998 82),(R u63 Z3243 63),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1370,Z4053,Z1370,Z1370⟩,(R (R Z2009 u99 99) u111 111),(R u63 Z2826 63)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R u60 Z2966 60),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1158,Z3906,Z1158,Z1158⟩,⟨(R (R Z1473 u13 13) u157 157),Z4108,(R (R Z1473 u13 13) u157 157),(R (R Z1473 u13 13) u157 157)⟩,(R u60 Z2242 60)⟩,⟨⟨(R u15 Z779 15),(R u127 Z3056 127),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨Z1216,Z3937,Z1216,Z1216⟩,Z1539,(R Z2460 u176 176)⟩,⟨⟨(R u82 Z906 82),(R (R Z3198 u46 46) u190 190),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z4033,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,(R Z1631 u160 160),(R (R (R Z2802 u102 102) u114 114) u117 117)⟩,⟨⟨Z1023,(R u127 Z3257 127),Z1023,Z1023⟩,⟨(R Z1389 u95 95),Z4061,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2021,(R u127 Z2849 127)⟩⟩,⟨⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z3018,(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨Z1168,Z3915,Z1168,Z1168⟩,⟨(R u77 Z1490 77),Z4120,(R u77 Z1490 77),(R u77 Z1490 77)⟩,(R u110 (R u109 Z2359 109) 110)⟩,⟨⟨(R u15 Z783 15),(R u127 Z3063 127),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1223,(R u97 Z3948 97),Z1223,Z1223⟩,Z1551,(R (R Z2641 u99 99) u113 113)⟩,⟨⟨Z917,(R (R Z3225 u125 125) u128 128),Z917,Z917⟩,⟨(R u82 Z1325 82),Z4039,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R (R Z1654 u95 95) u128 128),(R u63 Z2811 63)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u117 117),(R u63 Z3267 63),(R (R (R Z1074 u69 69) u81 81) u117 117),(R (R (R Z1074 u69 69) u81 81) u117 117)⟩,⟨(R u60 Z1401 60),Z4067,(R u60 Z1401 60),(R u60 Z1401 60)⟩,Z2047,(R Z2881 u184 184)⟩⟩⟩,⟨⟨⟨⟨Z310,Z2912,Z310,Z310⟩,⟨(R u82 Z1113 82),(R u63 Z3273 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1425,(R u97 Z4082 97),Z1425,Z1425⟩,(R (R (R Z2218 u99 99) u105 105) u111 111)⟩,⟨⟨(R u110 (R u77 Z701 77) 110),(R u63 Z3029 63),(R u110 (R u77 Z701 77) 110),(R u110 (R u77 Z701 77) 110)⟩,⟨Z1182,Z3924,Z1182,Z1182⟩,⟨Z1516,Z4138,Z1516,Z1516⟩,(R u63 (R u15 Z2392 15) 63)⟩,⟨⟨Z815,(R (R u60 Z3096 60) u188 188),Z815,Z815⟩,⟨Z1235,Z4018,Z1235,Z1235⟩,(R u63 Z1566 63),Z2647⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R u63 Z3239 63),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1364 u155 155),Z4049,(R Z1364 u155 155),(R Z1364 u155 155)⟩,Z1958,(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R (R (R Z2963 u105 105) u113 113) u125 125),(R (R (R Z348 u67 67) u69 69) u79 79),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,⟨(R Z1153 u151 151),Z3902,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R Z1444 u124 124),(R u97 Z4098 97),(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u60 Z2229 60)⟩,⟨⟨(R (R u15 Z749 15) u143 143),(R u63 Z3036 63),(R (R u15 Z749 15) u143 143),(R (R u15 Z749 15) u143 143)⟩,⟨Z1211,Z3931,Z1211,Z1211⟩,⟨Z1530,Z4157,Z1530,Z1530⟩,(R (R Z2457 u46 46) u176 176)⟩,⟨⟨Z822,(R u63 (R u53 Z3135 53) 63),Z822,Z822⟩,⟨Z1274,Z4028,Z1274,Z1274⟩,(R u63 (R u15 Z1573 15) 63),Z2753⟩,⟨⟨(R u82 Z1000 82),(R u63 Z3244 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1371,Z4054,Z1371,Z1371⟩,(R (R (R Z2010 u99 99) u101 101) u111 111),(R u127 Z2837 127)⟩⟩,⟨⟨⟨(R u15 Z519 15),Z2998,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1159,Z3907,Z1159,Z1159⟩,⟨Z1478,Z4110,Z1478,Z1478⟩,Z2256⟩,⟨⟨(R u15 Z780 15),(R u127 Z3057 127),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1217,Z3939,Z1217,Z1217⟩,Z1540,(R u110 Z2472 110)⟩,⟨⟨(R u82 Z907 82),(R Z3199 u190 190),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1316 82),Z4034,(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z1643,(R (R (R Z2804 u102 102) u114 114) u117 117)⟩,⟨⟨(R u53 Z1038 53),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1390 u95 95),Z4062,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2031,(R u127 Z2850 127)⟩⟩,⟨⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u63 (R u60 Z3019 60) 63),(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R Z1177 u95 95),Z3917,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4121,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u110 (R u109 Z2365 109) 110)⟩,⟨⟨(R u15 Z784 15),(R u60 Z3087 60),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1225,Z3950,Z1225,Z1225⟩,(R u63 Z1557 63),(R Z2642 u113 113)⟩,⟨⟨Z948,(R u63 Z3232 63),Z948,Z948⟩,⟨(R u82 Z1329 82),Z4041,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R (R Z1655 u95 95) u128 128),(R u63 Z2814 63)⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R u63 Z3268 63),(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R (R Z1075 u69 69) u81 81) u117 117)⟩,⟨(R u60 Z1404 60),Z4070,(R u60 Z1404 60),(R u60 Z1404 60)⟩,Z2057,(R Z2883 u184 184)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577932 ok2577932)
