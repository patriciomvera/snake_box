import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568555 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12282380438) (lf 208914994790460) (lf 141838208024582)) (node (lf 12013723795) (lf 1663051) (lf 3309923) (lf 12013723795)) (node (lf 8117414157133615939732) (lf 1777753) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906218155) (lf 16175145161) (lf 15906218155) (lf 15906218155))) (node (node (lf 13356032135) (lf 103366643761306) (lf 3375389) (lf 13356032135)) (node (lf 5838921751) (lf 14832771277) (lf 3309943) (lf 5838921751)) (node (lf 10805813401) (lf 122610245001371) (lf 10805813401) (lf 10805813401)) (node (lf 1450033) (lf 131957301805228) (lf 1450033) (lf 1450033))) (node (node (lf 13624500363) (lf 106115557073053) (lf 3457327) (lf 13624500363)) (node (lf 119307280490633) (lf 120410953375891) (lf 102265050841116) (lf 119307280490633)) (node (lf 12282306727) (lf 121510666338508) (lf 12282306727) (lf 12282306727)) (node (lf 16174686377) (lf 7852679267) (lf 16174686377) (lf 16174686377))) (node (node (lf 10805698697) (lf 1745101) (lf 3227973) (lf 10805698697)) (node (lf 120407060603019) (lf 16443416725) (lf 1572928) (lf 120407060603019)) (node (lf 102816082665643) (lf 16040927399) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852171315) (lf 1675403390463148084) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 9799024774) (lf 35737953558569) (lf 1949918) (lf 9799024774)) (node (lf 14161436819) (lf 120410282221707) (lf 3506539) (lf 14161436819)) (node (lf 157232310468630) (lf 14564384981) (lf 157232310468630) (lf 157232310468630)) (node (lf 12684992653) (lf 1630362445917274154) (lf 12684992653) (lf 12684992653))) (node (node (lf 900812294652502150) (lf 35738222026781) (lf 3359007) (lf 900812294652502150)) (node (lf 100615582834823) (lf 8707854109071898132620) (lf 3391869) (lf 100615582834823)) (node (lf 105563922071704) (lf 990912328639266970) (lf 105563922071704) (lf 105563922071704)) (node (lf 62126769446957) (lf 16040943791) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 112710479093899) (lf 1581121) (lf 3391803) (lf 112710479093899)) (node (lf 972865490711134344) (lf 1089990970819895442) (lf 119857237147676) (lf 972865490711134344)) (node (lf 12282290311) (lf 14967062742) (lf 12282290311) (lf 12282290311)) (node (lf 63225878437907) (lf 7718199347) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 936845489046913160) (lf 117661167575174) (lf 3244363) (lf 936845489046913160)) (node (lf 981870491076804746) (lf 122610110882003) (lf 131954281152576) (lf 981870491076804746)) (node (lf 129205167038635) (lf 130857454813382) (lf 129205167038635) (lf 129205167038635)) (node (lf 12685058227) (lf 134706416484532) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 9597689991) (lf 1414163272303001642) (lf 3293443) (lf 9597689991)) (node (lf 117108525703317) (lf 128656552321162) (lf 3408241) (lf 117108525703317)) (node (lf 2214830105) (lf 14564384921) (lf 2214830105) (lf 2214830105)) (node (lf 26941189349391) (lf 1071986469458493610) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 2885804043) (lf 4362575917) (lf 3522847) (lf 2885804043)) (node (lf 118209782145159) (lf 16174948557) (lf 85772107743256) (lf 118209782145159)) (node (lf 1482925) (lf 761947) (lf 1482925) (lf 1482925)) (node (lf 106114751783081) (lf 1657386792527724592) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13758734477) (lf 106115489988768) (lf 3375425) (lf 13758734477)) (node (lf 6107144219) (lf 7852433429) (lf 105565330604086) (lf 6107144219)) (node (lf 3825606697) (lf 1859683) (lf 3825606697) (lf 3825606697)) (node (lf 133603213615283) (lf 133605898215603) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 1204243) (lf 14027399367) (lf 3490139) (lf 1204243)) (node (lf 1286173) (lf 119311441649815) (lf 1966192) (lf 1286173)) (node (lf 837765199746654346) (lf 130857051930790) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1098981675319574676) (lf 205616325509174) (lf 1098981675319574676) (lf 1098981675319574676)))) (node (node (node (lf 11208351879) (lf 103916399648923) (lf 3514795) (lf 11208351879)) (node (lf 1677910023) (lf 7315496973) (lf 3539313) (lf 1677910023)) (node (lf 270361) (lf 1794139) (lf 270361) (lf 270361)) (node (lf 1071953480082866342) (lf 7584194637) (lf 1071953480082866342) (lf 1071953480082866342))) (node (node (lf 10403045515) (lf 106115557187741) (lf 3326245) (lf 10403045515)) (node (lf 1253401) (lf 12470512451469814947858) (lf 128653061865496) (lf 1253401)) (node (lf 100617059377319) (lf 761933) (lf 100617059377319) (lf 100617059377319)) (node (lf 132504104607917) (lf 1085498367919587504) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 3154239495) (lf 12953452704) (lf 3522881) (lf 3154239495)) (node (lf 6107389979) (lf 14832836821) (lf 1523770) (lf 6107389979)) (node (lf 15637815465) (lf 16040927459) (lf 15637815465) (lf 15637815465)) (node (lf 133603213598867) (lf 133605831098546) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 5570453523) (lf 15638077641) (lf 3408225) (lf 5570453523)) (node (lf 103914386186389) (lf 999917878962176150) (lf 131955757547606) (lf 103914386186389)) (node (lf 7315234829) (lf 16175145161) (lf 7315234829) (lf 7315234829)) (node (lf 3825655831) (lf 1999064) (lf 3825655831) (lf 3825655831))))) (node (node (node (node (lf 1138823) (lf 12282282134) (lf 208914994659388) (lf 1138823)) (node (lf 14161207443) (lf 58829979607051) (lf 3211625) (lf 14161207443)) (node (lf 8117414157133615939724) (lf 5973401625) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685025453) (lf 16175145129) (lf 12685025453) (lf 12685025453))) (node (node (lf 10268778631) (lf 102816283967642) (lf 3391773) (lf 10268778631)) (node (lf 84023517546404981246148614) (lf 15906513101) (lf 3187075) (lf 84023517546404981246148614)) (node (lf 106113677893785) (lf 999920078253867210) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737416622125) (lf 16175194347) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 1207006484530044938) (lf 864795044787683500) (lf 3522863) (lf 1207006484530044938)) (node (lf 720660063086346376) (lf 133605092909203) (lf 105563585773596) (lf 720660063086346376)) (node (lf 100617059360903) (lf 121510666338460) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174817457) (lf 7852679251) (lf 16174817457) (lf 16174817457))) (node (node (lf 14027071631) (lf 14228750536) (lf 3293509) (lf 14027071631)) (node (lf 120409073885339) (lf 1761367) (lf 117660629778496) (lf 120409073885339)) (node (lf 96218878664843) (lf 15637995687) (lf 96218878664843) (lf 96218878664843)) (node (lf 4094107701) (lf 16443662549) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 1543626759) (lf 35737953558553) (lf 3162371) (lf 1543626759)) (node (lf 1220629) (lf 129206375243915) (lf 3539307) (lf 1220629)) (node (lf 157232310468622) (lf 119311441764505) (lf 157232310468622) (lf 157232310468622)) (node (lf 15906349229) (lf 131407411962027) (lf 15906349229) (lf 15906349229))) (node (node (lf 1006739467) (lf 4362575931) (lf 3408159) (lf 1006739467)) (node (lf 118207768879239) (lf 1712209) (lf 3416479) (lf 118207768879239)) (node (lf 160532187676712) (lf 999919527894007962) (lf 160532187676712) (lf 160532187676712)) (node (lf 62126769446953) (lf 1958063) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 112711552835723) (lf 1441187618913452064) (lf 3506491) (lf 112711552835723)) (node (lf 972865490711117960) (lf 5973385299) (lf 131951865233436) (lf 972865490711117960)) (node (lf 819750800968704134) (lf 193520221224992) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11289920813158069854226) (lf 134706483716307) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 936845490254889100) (lf 5973352521) (lf 3162451) (lf 936845490254889100)) (node (lf 981886983818403986) (lf 119311441748119) (lf 1753174) (lf 981886983818403986)) (node (lf 102816082649227) (lf 130857454813350) (lf 102816082649227) (lf 102816082649227)) (node (lf 12148170901) (lf 942167) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 10134560903) (lf 1414163272303001626) (lf 3326211) (lf 10134560903)) (node (lf 954862087519248530) (lf 128657491845258) (lf 3457393) (lf 954862087519248530)) (node (lf 4362346525) (lf 14564368537) (lf 4362346525) (lf 4362346525)) (node (lf 1360113478899417126) (lf 1071985919098699946) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 2885902347) (lf 4362575901) (lf 3178789) (lf 2885902347)) (node (lf 819738705199775878) (lf 16174948553) (lf 102264782405656) (lf 819738705199775878)) (node (lf 12081004712) (lf 6241869853) (lf 12081004712) (lf 12081004712)) (node (lf 11879702697) (lf 1657386792259289136) (lf 11879702697) (lf 11879702697))) (node (node (lf 112711552966797) (lf 12953551024) (lf 3408193) (lf 112711552966797)) (node (lf 50031738724379) (lf 14564368595) (lf 1490998) (lf 50031738724379)) (node (lf 7046897705) (lf 23757471843) (lf 7046897705) (lf 7046897705)) (node (lf 102816619585683) (lf 134156727894226) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 1543675923) (lf 14564270279) (lf 3539291) (lf 1543675923)) (node (lf 85837127663781805736280084) (lf 122609976631495) (lf 1982578) (lf 85837127663781805736280084)) (node (lf 1053937981860438154) (lf 1908841) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1499191) (lf 16443580633) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13355835527) (lf 103916399583387) (lf 3547567) (lf 13355835527)) (node (lf 3691192343) (lf 14027432139) (lf 3277173) (lf 3691192343)) (node (lf 532513) (lf 1558296054712647706) (lf 532513) (lf 532513)) (node (lf 1071953480082866318) (lf 132507057873101) (lf 1071953480082866318) (lf 1071953480082866318))) (node (node (lf 11476787339) (lf 103916399665309) (lf 3162407) (lf 11476787339)) (node (lf 119307280507029) (lf 120410953392339) (lf 131951596797976) (lf 119307280507029)) (node (lf 96218610196615) (lf 761885) (lf 96218610196615) (lf 96218610196615)) (node (lf 16174686381) (lf 1085498367919390896) (lf 16174686381) (lf 16174686381))) (node (node (lf 11745222795) (lf 178126521466952) (lf 3547567) (lf 11745222795)) (node (lf 102814874558611) (lf 16443449557) (lf 117660227125306) (lf 102814874558611)) (node (lf 15637749897) (lf 15638225095) (lf 15637749897) (lf 15637749897)) (node (lf 837769598330101906) (lf 2007157) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 10403094675) (lf 14027399305) (lf 3490145) (lf 10403094675)) (node (lf 121508719763613) (lf 972895731106496662) (lf 128657491050586) (lf 121508719763613)) (node (lf 11879686315) (lf 16175145129) (lf 11879686315) (lf 11879686315)) (node (lf 3691405335) (lf 16376463576) (lf 3691405335) (lf 3691405335))))) (node (node (node (node (lf 1204359) (lf 100617260679318) (lf 208914457788476) (lf 1204359)) (node (lf 12013756563) (lf 1486237360156401674) (lf 3342697) (lf 12013756563)) (node (lf 8117414155484147122316) (lf 5973385241) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11879686285) (lf 1630362445917470794) (lf 11879686285) (lf 11879686285))) (node (node (lf 11342651529) (lf 1548349) (lf 3490077) (lf 11342651529)) (node (lf 100615582834835) (lf 15906611405) (lf 3219847) (lf 100615582834835)) (node (lf 12953329821) (lf 999920078253867162) (lf 12953329821) (lf 12953329821)) (node (lf 35737416622121) (lf 1974511) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 10537246859) (lf 851282596235411612) (lf 3162419) (lf 10537246859)) (node (lf 972865490711134356) (lf 981902380739747986) (lf 1277980) (lf 972865490711134356)) (node (lf 12282355879) (lf 121510666272924) (lf 12282355879) (lf 12282355879)) (node (lf 8855301943827497320616) (lf 7852679219) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 792721504878035080) (lf 14430052551) (lf 3342661) (lf 792721504878035080)) (node (lf 120409073868947) (lf 5973401623) (lf 119859653066816) (lf 120409073868947)) (node (lf 129204361732267) (lf 16040878247) (lf 129204361732267) (lf 129204361732267)) (node (lf 7852204085) (lf 16443662517) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 2617368583) (lf 35737953542169) (lf 3195139) (lf 2617368583)) (node (lf 86321931657363) (lf 129207314768011) (lf 3285391) (lf 86321931657363)) (node (lf 157232310435854) (lf 14564384969) (lf 157232310435854) (lf 157232310435854)) (node (lf 8707709976289488486540) (lf 1071986469458690250) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 2885787659) (lf 4094124061) (lf 3473695) (lf 2885787659)) (node (lf 118209782161559) (lf 7583965261) (lf 3539325) (lf 118209782161559)) (node (lf 1417385) (lf 1810525) (lf 1417385) (lf 1417385)) (node (lf 106114751783085) (lf 1657386792527921232) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 11611119757) (lf 1441187618913386528) (lf 3522875) (lf 11611119757)) (node (lf 1269787) (lf 7852466261) (lf 133051376877596) (lf 1269787)) (node (lf 3825541159) (lf 193520221159456) (lf 3825541159) (lf 3825541159)) (node (lf 102816619602099) (lf 134706483716275) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 936845490254889096) (lf 7047094345) (lf 3359067) (lf 936845490254889096)) (node (lf 981886983818403978) (lf 122610110881991) (lf 1785946) (lf 981886983818403978)) (node (lf 129204361715851) (lf 127558517047462) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443154611) (lf 942135) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 11208302727) (lf 1414163272302936090) (lf 3350935) (lf 11208302727)) (node (lf 1237015) (lf 5436448843) (lf 3482023) (lf 1237015)) (node (lf 270365) (lf 14564270233) (lf 270365) (lf 270365)) (node (lf 1360113478899417102) (lf 1941613) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 10403029131) (lf 106115557187765) (lf 3260709) (lf 10403029131)) (node (lf 963853893275631750) (lf 131955422757064) (lf 105563317338136) (lf 963853893275631750)) (node (lf 1368103) (lf 6241869853) (lf 1368103) (lf 1368103)) (node (lf 12953460911) (lf 132507057856721) (lf 12953460911) (lf 12953460911))) (node (node (lf 1171471) (lf 12953551008) (lf 3473729) (lf 1171471)) (node (lf 6107127827) (lf 14832804051) (lf 119858981978166) (lf 6107127827)) (node (lf 11879653543) (lf 16309379299) (lf 11879653543) (lf 11879653543)) (node (lf 133603213631667) (lf 134156727894194) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1812127763) (lf 15638012103) (lf 3318163) (lf 1812127763)) (node (lf 85837127663781805736280076) (lf 122609976533143) (lf 119861129461846) (lf 85837127663781805736280076)) (node (lf 1053944578930204810) (lf 197919140020264) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 3825655859) (lf 16376463576) (lf 3825655859) (lf 3825655859)))) (node (node (node (lf 11208417415) (lf 103366643826858) (lf 3244301) (lf 11208417415)) (node (lf 5838675991) (lf 14832738507) (lf 3309941) (lf 5838675991)) (node (lf 4362346525) (lf 1558296054712582170) (lf 4362346525) (lf 4362346525)) (node (lf 1071953480082833550) (lf 132507057627309) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 11476885643) (lf 103916399599773) (lf 3359023) (lf 11476885643)) (node (lf 119307817394327) (lf 133605092925651) (lf 133051108442136) (lf 119307817394327)) (node (lf 11745435815) (lf 121510733455517) (lf 11745435815) (lf 11745435815)) (node (lf 12953460905) (lf 1085498367650955440) (lf 12953460905) (lf 12953460905))) (node (node (lf 11745222791) (lf 1679561) (lf 3178821) (lf 11745222791)) (node (lf 120407060603027) (lf 14564368533) (lf 119859250413626) (lf 120407060603027)) (node (lf 1400875) (lf 15638225063) (lf 1400875) (lf 1400875)) (node (lf 1089973376486105234) (lf 7852679253) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 12013707411) (lf 15638143177) (lf 3514795) (lf 12013707411)) (node (lf 6936696433977169445004) (lf 999917878962077846) (lf 131956025983066) (lf 6936696433977169445004)) (node (lf 12684992683) (lf 1908937) (lf 12684992683) (lf 12684992683)) (node (lf 100617327796375) (lf 1900760) (lf 100617327796375) (lf 100617327796375))))) (node (node (node (node (lf 1204363) (lf 35737953558581) (lf 1958111) (lf 1204363)) (node (lf 14161240211) (lf 129207314784459) (lf 3359083) (lf 14161240211)) (node (lf 8117414157133615890572) (lf 5973286937) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 1630362445917470762) (lf 15906250925) (lf 15906250925))) (node (node (lf 13490135177) (lf 35738222026805) (lf 3522845) (lf 13490135177)) (node (lf 118207768879251) (lf 14832738445) (lf 3375485) (lf 118207768879251)) (node (lf 12953329817) (lf 999920078253801626) (lf 12953329817) (lf 12953329817)) (node (lf 62126769446959) (lf 1958123) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11610988683) (lf 864795044384964764) (lf 3359035) (lf 11610988683)) (node (lf 972861642219094152) (lf 1089988771796639890) (lf 117658213859356) (lf 972861642219094152)) (node (lf 11745419399) (lf 14967070935) (lf 11745419399) (lf 11745419399)) (node (lf 1466419) (lf 64329148424243) (lf 1466419) (lf 1466419))) (node (node (lf 936836692953890952) (lf 14430036103) (lf 3162443) (lf 936836692953890952)) (node (lf 120409073868939) (lf 5839151127) (lf 128655746220096) (lf 120409073868939)) (node (lf 102815948431499) (lf 16040648871) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852236853) (lf 16443416757) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 2617434119) (lf 1531963) (lf 3227907) (lf 2617434119)) (node (lf 99516339658901) (lf 119860459298954) (lf 3375473) (lf 99516339658901)) (node (lf 1318945) (lf 119311441666201) (lf 1318945) (lf 1318945)) (node (lf 1433647) (lf 1071986469458690218) (lf 1433647) (lf 1433647))) (node (node (lf 1812062219) (lf 4362575925) (lf 3490079) (lf 1812062219)) (node (lf 118209782145171) (lf 7583965257) (lf 3383707) (lf 118209782145171)) (node (lf 1482921) (lf 6241869901) (lf 1482921) (lf 1482921)) (node (lf 11879702701) (lf 1657386792527921200) (lf 11879702701) (lf 11879702701))) (node (node (lf 13758603405) (lf 1441187618644951072) (lf 3350935) (lf 13758603405)) (node (lf 3959660571) (lf 5973385237) (lf 1425454) (lf 3959660571)) (node (lf 7046766631) (lf 193519952724000) (lf 7046766631) (lf 7046766631)) (node (lf 133602945179827) (lf 134706483585203) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 936845490254872712) (lf 7047159881) (lf 3391835) (lf 936845490254872712)) (node (lf 981886983751221386) (lf 122610110881943) (lf 1917034) (lf 981886983751221386)) (node (lf 129205167022219) (lf 130857454583974) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443220149) (lf 712759) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 10134610055) (lf 103916399648939) (lf 3482023) (lf 10134610055)) (node (lf 1677910035) (lf 5436448781) (lf 3506545) (lf 1677910035)) (node (lf 4362346521) (lf 977398781112287384) (lf 4362346521) (lf 4362346521)) (node (lf 1360113478899384334) (lf 7584194667) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 11476770955) (lf 106115557187757) (lf 3309861) (lf 11476770955)) (node (lf 963870385950048390) (lf 1728595) (lf 1245208) (lf 963870385950048390)) (node (lf 1324087979945549830) (lf 761941) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 12953460909) (lf 1085498367919587536) (lf 12953460909) (lf 12953460909))) (node (node (lf 3154239499) (lf 106115489988768) (lf 3506497) (lf 3154239499)) (node (lf 6107127819) (lf 16443416787) (lf 105565599039546) (lf 6107127819)) (node (lf 15637749927) (lf 16242262243) (lf 15637749927) (lf 15637749927)) (node (lf 133602945163411) (lf 134156727763122) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 3422740499) (lf 14564335817) (lf 3375457) (lf 3422740499)) (node (lf 121506840682651) (lf 999917878962176198) (lf 128657222615126) (lf 121506840682651)) (node (lf 4094009387) (lf 1974505) (lf 4094009387) (lf 4094009387)) (node (lf 3825655847) (lf 1999080) (lf 3825655847) (lf 3825655847)))) (node (node (node (lf 13355901063) (lf 103366643826842) (lf 3211543) (lf 13355901063)) (node (lf 3691175955) (lf 15906480331) (lf 3252619) (lf 3691175955)) (node (lf 4362346521) (lf 122610245066955) (lf 4362346521) (lf 4362346521)) (node (lf 1071952929991475342) (lf 130307833036972) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 13624369291) (lf 106115557138589) (lf 3408175) (lf 13624369291)) (node (lf 119307280507017) (lf 133605361377491) (lf 100066027552796) (lf 119307280507017)) (node (lf 100616656707719) (lf 121510733389981) (lf 100616656707719) (lf 100616656707719)) (node (lf 132504104607913) (lf 1990771) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 95667109314694) (lf 1745097) (lf 3195205) (lf 95667109314694)) (node (lf 102814874558603) (lf 16443482325) (lf 131953878499386) (lf 102814874558603)) (node (lf 58827831894059) (lf 16040927431) (lf 58827831894059) (lf 58827831894059)) (node (lf 3825639475) (lf 7852679221) (lf 3825639475) (lf 3825639475))) (node (node (lf 10403111059) (lf 15638012041) (lf 3539297) (lf 10403111059)) (node (lf 8117288054694580748428) (lf 999917328870719638) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11611234445) (lf 1908905) (lf 11611234445) (lf 11611234445)) (node (lf 12282380454) (lf 208914994790492) (lf 12282380454) (lf 12282380454))))))
set_option maxRecDepth 65536 in
private def p2568555 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a227fc27704c5 0x14062288429895e 0x12bc22845038212 0x141e06c81088a0b) (w 0xda222cc41b08b1 0xc3c131450986aa 0x142e257843c861f 0x11da286c11b069d)) (q (w 0x12bc223450f8852 0x10f6282843c888f 0x80a218c41b0861 0x93a282c0a90286) (w 0x12542164511834e 0x25410044958882 0x145606c810a8a27 0x76400445178236))) (q (q (w 0x10cc25184448a33 0xdaa0e5c12b0396 0xc441fe4445828a 0x934280810c8a37) (w 0x12a425584788a03 0x147e23e847a8a3b 0x143c1a6452188ae 0x12a425584528a47)) (q (w 0x11b6257846c8a4b 0x1122293c4190895 0x149c23844498956 0x36c06f800888e3) (w 0x14a623684a68a4f 0x95412c81830489 0xc2e185830e8a57 0x1102187c2bf05ed)))) (q (q (q (w 0x110622a8197082e 0x3ae076800701d5 0x1342076c1c70425 0x110a296c4e307de) (w 0x6b412b44438836 0x14c60a282048a5f 0x10ba254c4ab0951 0xc441fc442f8832)) (q (w 0x106423d834c8a67 0x4ac20a84388833 0x10e601c819e882b 0x8dc129817b0439) (w 0x87c01e821c8a6b 0x14e6290824c8a6f 0xe3a160c2c105f1 0x1104126453b86aa))) (q (q (w 0x14fe0a2819c8a7b 0x13e22a0c4ab08dd 0x7a40ff454386ee 0x151e0a2819e8a8b) (w 0x101c0b584390441 0x24e0f580928873 0x4320f5c33f01fd 0x87224ac197092a)) (q (w 0x8022a4c235039a 0xef2052c0a503a6 0x124a13bc27704fa 0x62c1c8454b882e) (w 0x12bc243454d82fa 0x8b40af8214890f 0x153e292824a895f 0x10cc205c4a30815))))) (q (q (q (q (w 0x12422a8c12b0002 0x5ec0ba44918952 0x155612282528aa7 0x129a20dc41b0899) (w 0xfc1c9444d888e 0x105c22a4557807a 0x60c0cd44178926 0x128c235449382fa)) (q (w 0x128c233446b88ba 0x119e12d828508ba 0xec22acc3970809 0xf6c1fa455b872e) (w 0x4205845c8abb 0x754102440b84b6 0x11760ea8222840b 0x9522afc2370441))) (q (q (w 0x9a22b0c2590306 0x14e41a5456384e6 0xd0c13083448a73 0xd1623e84968687) (w 0xbe224bc1d50401 0xb7c1e94565857e 0x14ee1d3853a8acf 0x15a6084850f0695)) (q (w 0x15ae19180cd065a 0x15b6195829d0649 0xf6204ec09d0211 0x12ac215456f83aa) (w 0x15ce1aa83d28ae3 0xe7a2bac2330495 0xe5c1c24577854a 0x15ee1bb83bc8af3)))) (q (q (q (w 0xb941a5457d880e 0x15fe091825485cb 0xc74283857108dd 0x61c2bb446f81b2) (w 0x98a2b8c3bd076e 0x15de13b83b9073a 0x16060f681ef0439 0xa3a2c1c0cf0211)) (q (w 0xa215dc2630576 0x46037806b0022 0xf521a2c34508f5 0xf8c1e9447b83aa) (w 0x161e09f82028b0b 0x96a2c4c2390afd 0x1494202446588ca 0x16360b785188b17))) (q (q (w 0xbe22c7c12704b1 0x8022c8c2f7003e 0xe9c20445938106 0x165e1bf83fc8b2b) (w 0x16661f281cf07a9 0xfd2230c46104b5 0x71c100459b86ee 0x167e01180668b3b)) (q (w 0x16861f281cf07ad 0x1022231c46304b5 0x11ac12d43a38746 0x168e073832a88d7) (w 0xe3c1c68041051d 0x169e105824e8b4b 0x16a6100801d03fd 0x161a049c07d0125)))))) (q (q (q (q (q (w 0x104400045878152 0x104e20980008823 0x2206c40d0001 0x10cc0954001881e) (w 0x10ce21a812a881f 0x96a095c4370255 0x12841f8425b88be 0x108e255842287e3)) (q (w 0x109a212c47d0849 0x128c21d442788b6 0x1036252840c886b 0x212dc4a504b5) (w 0x127c2304001893e 0x10ce2468432886f 0x118a208c4750821 0x113c209443b88ea))) (q (q (w 0x113e01e81728827 0x116e10f817d02e5 0x1c043845f8446 0x118e09a820288c3) (w 0xf6223ac2d50acd 0x102223ec3d505ae 0x61c1cf448d874a 0x166a24fc3b7077a)) (q (w 0x105c12644a187c6 0x162c12644a38456 0x12ae04182c4894b 0xf5a248c4910801) (w 0xd740ff4567856e 0xddc2b8458b87ee 0xe540d084a48ae3 0xede1bb83b7077a)))) (q (q (q (w 0x116e0ea845b08b9 0x144a252c0190011 0x12a420045ab838e 0x16be1cb83ac8b5b) (w 0x16c606883350635 0xae22d9c0890b25 0xe5c1ff42b988d6 0xe941bc836888d7)) (q (w 0x9941b4437984ca 0x14261d385088b6b 0xe9c2dbc3550719 0x16ee11f81328b73) (w 0xd2a242c4150909 0x16f6201851d8a3a 0xdaa290c5210695 0x169213ac37104ea))) (q (q (w 0x16961aa85b7053a 0x4222dbc26705f9 0x37c11045238a46 0x118604484608b7f) (w 0x170611b81690441 0x7fa1ccc3990759 0xcf413145c383aa 0xf6c1fb45c5867e)) (q (w 0xd3423c84a90806 0xede1bb83b70556 0xdac1b480210295 0x52e1d285708043) (w 0x98a2b8c30107f1 0xc2413145c78702 0xdf42da45c9861a 0xc5418982628b6b))))) (q (q (q (q (w 0x172e1bb83fc8627 0x13fe16c82a109fd 0xff21c0c38107f9 0x49412a45cd86fa) (w 0x1746115824a8b9f 0xff417e83630405 0xd1c24645d3815a 0x175e115824c8bab)) (q (w 0xb5c2ecc36305f5 0x2b41fe83f90406 0x8ec0e6821e8bb7 0x177e0f783e88bbb) (w 0x158a251c4a30765 0xbb41b445e1803e 0x17961f283f88bc7 0xfda2a7c54f0805))) (q (q (w 0x8ac1db45e787ca 0x17ae1a2834c8bd3 0xc8a2f6c09b0211 0x80a2f7c2a5053e) (w 0x87a2f8c0a90292 0x7441eb45f383aa 0x13403245f587ca 0x17e611b82528bef)) (q (w 0x17ee1aa83a70b69 0x98a2fec0030165 0x1714193439b8736 0x6a40d584148bff) (w 0x10ec24e83e08357 0x79e0f382cd093b 0xb3620283ff055a 0xffa15ec2bd0b09)))) (q (q (q (w 0x88a0f3c40503ce 0xd141a7460183b2 0xa161428384868b 0x87a1c2c2d30591) (w 0x11c410a46038a32 0x177e16f85de88e3 0x18161fb82db07d1 0xc6a303c1b704ad)) (q (w 0xcec29c460981a6 0xd541c9460b8466 0x92c0f284028c1b 0x35c20841e5845e) (w 0x83412540d781aa 0x694095420d844e 0xb4c1e942278346 0x1740ce460f85b6))) (q (q (w 0x183e1aa860e8c23 0x154e0ce8553033d 0xc8e19380870645 0x12aa309c13d06d5) (w 0xa7c14744ab85a6 0x962147c393071e 0x76410f4615837a 0x186612085ba8c2f)) (q (w 0x1ee081807b020d 0x186e0e883e507a9 0x187611b82350265 0x187e11080850439) (w 0x1562310c0d10215 0x113611684af089a 0x12be13182d90649 0x188e0c181e9048d))))))) (q (q (q (q (q (q (w 0x76a312c0810011 0x189e1ec83d303da 0xf62314c2bf07b1 0x18ae15f83d303da) (w 0xf620bbc1770aa1 0x76e15f862b03b6 0x80a257c56d095d 0x9941314551828a)) (q (w 0x18b619d844c8c57 0xdcc1ed8491075d 0x169a248c3fd07f2 0x10f40c945a7834e) (w 0x420e8042887b 0x10e0c583a08003 0x107600c801b06e1 0xbfc17c8265095d))) (q (q (w 0xb1c16a832684cb 0x9dc1cd42c78b46 0xe3c14f83928737 0x136406784c4853f) (w 0x12be19d834a8727 0x135626a83ef09e9 0xebc27ac1a709c1 0xe3c02182208c5f)) (q (w 0xe42524043853e 0x187c252c19b0332 0xe7a318c1610442 0xe7e1dc83bd0546) (w 0x18ce111817d043d 0xa42134c27504d1 0xdba13ac32b0ada 0xcec264432b874e)))) (q (q (q (w 0x8d412a46358662 0x159e1ed85668c6f 0x18e617c85910165 0xad209dc13b0c21) (w 0xed61518279076a 0x18ee00b801d0339 0xa3614680e1064d 0x7bc2c0803d043d)) (q (w 0x61c0cc463d83da 0x5d231fc4070302 0xee20bac19d0076 0x98a320c377074a) (w 0xbc10a46438566 0x57c2858447032a 0x19160af8386805f 0x9ce13e82730a11))) (q (q (w 0x962284c37f06d5 0x2240ee41b18362 0x13aa044c1ed079e 0x662323c4b70606) (w 0x2040ee46498076 0x962325c20303fe 0x19240ce464d836a 0xfdc16d839a833b)) (q (w 0xe7a1cdc3fd073e 0x4442f643838706 0x17b61d58408873f 0x53c1ba825b0905) (w 0x96e0dc8132829f 0x4ca1f3c3e704c5 0x19260db8483837a 0x7c2327c08f0195))))) (q (q (q (q (w 0x100c04581c707b6 0x112425480f30426 0x193a045c22d0846 0xbac25541f18626) (w 0xc3e1a3830e8957 0xe0a08ec11d0c15 0xc242ed460b825a 0xede1d283b68613)) (q (w 0x151a2d2c3a70b49 0x7a410045478756 0x129601e84a48bb7 0xe3c1c6804102e1) (w 0x1040bd8170871b 0xdd20b8c53b0b72 0xd941ea4375890a 0xfdc0f68200871f))) (q (q (w 0x193e0a281fe890b 0x3a2134c26906e1 0x9fc014465180fe 0x194e03f821e84ff) (w 0x1524227c44f043d 0x80211ac2350262 0xd1c2044549815a 0x195e0e681328cab)) (q (w 0x3a232cc2d707d1 0x187e30f8221007e 0x104a32dc2bf07a5 0x49c12a465d8132) (w 0x88411e86568cbf 0xe9c1c846618446 0x6dc0de86568cc7 0x199e0ea821c8ccb)))) (q (q (q (w 0x7542e1801d0401 0x19ae32b82008cd3 0x94a09fc01d027e 0x6ac232466d837a) (w 0x19be112821c8357 0xdba0cdc1af0335 0x80a338c3ab04ce 0x67a339c019002e)) (q (w 0x7341f4467580b6 0xe424943e983aa 0x50c0cf46778446 0x19de33b821c8287) (w 0x80233cc1830339 0x50432b467b815e 0x100a33ec2010406 0xff22b3c31b0ace))) (q (q (w 0x18142cb467f8c0a 0x4e4101460586fe 0x1a0e1a384ec8d03 0x1454342c0cf0991) (w 0xddc01046878216 0x1a1606c86848043 0x992344c3a506d5 0x932132c347057e)) (q (w 0x45c125468b834e 0x4fc101468d8416 0x18f43298008827f 0x7fc100801d03de) (w 0xf6c2b8468f83da 0x95a348c4030696 0x11c418e4257836a 0x10ee19b843a88e3)))))) (q (q (q (q (q (w 0x11921ccc2ad0731 0x10ea349c339066e 0x3409b443b8672 0xd3a006c193032a) (w 0x4de15783ad04de 0xcc419c833708cd 0xeb60b5867684df 0x147c2ac813704dd)) (q (w 0x115422b84a90a96 0x9be1cb824d08a6 0x87a233c04501f9 0x10d4006467781b6) (w 0x254084400d881e 0x10d61bb83f6881f 0xb12284c13d0a11 0xae2162c3d908fa))) (q (q (w 0x15042b342b984d6 0x904099447d8952 0x1a5611f857e8acf 0x98a34bc12304b1) (w 0xac415983130942 0x9ac20542b38afa 0xb44039800b0817 0xd3420182970056)) (q (w 0x3cc08581090696 0x10bc28f84a701ea 0x84c2258447084a 0xae11680cf0676) (w 0x148a2bec12504b1 0x6aa34cc0d90662 0x7ec10941ab855a 0xccc304469b888e)))) (q (q (q (w 0x92c0fa82128c13 0x15de16d85768d3b 0x100a34fc397075d 0x15c20846a18662) (w 0xd5c1b646a380b2 0x36423e46a58656 0xd5413446a78662 0x36407686a68d53)) (q (w 0x1144229844701db 0x5ec0c383908d4f 0xbc1378388830f 0x1144243815f072e) (w 0xbe11581a7049a 0xeec1de839d0b8d 0x9bc158864284df 0x142c231819684df))) (q (q (w 0x9342808451012a 0x67431d86248563 0xe260a2855103fe 0x111c28385ab0425) (w 0x36412684510852 0xe7609081028723 0xc561be831507f9 0xee21dec08f0485)) (q (w 0x5e4000439b8736 0x25c04c8299005a 0x160c07a8215080a 0x10c4213841b0952) (w 0x33c116847f08f2 0x9640de86188003 0x5ac2df402d84aa 0xa6606f86608133))))) (q (q (q (q (w 0x87c111817d048d 0x10ac2548690848f 0x221dcc42908ee 0xd5414f44278be2) (w 0x81e103822688c7 0x134a113c2330989 0x294213450187de 0x16ae171834901ce)) (q (w 0x91c10080bd0bc9 0xfac26640bd83aa 0x16fe1f584f2899b 0x48428085ab017a) (w 0x16ae31e8132817b 0x15a22e3c1570405 0x49c05e456981a2 0x18961bf836e817b))) (q (q (w 0x3ee07d80f7043d 0xfdc16c827d062d 0x5840cd463b87f2 0x18f61bf81328337) (w 0xfa2321c05d0011 0xddc21a83fd05b6 0x1aae0ea85be8d23 0x8722b4c3330ad1)) (q (w 0x2a409f444f889e 0x134c1f684f2827f 0xee40fc81088d5b 0x138426282330a9e) (w 0xd1c275454f89a6 0x1314068854e8d5f 0xb84049454f8d06 0xf6c087854e85c3)))) (q (q (q (w 0x18d4090831107f2 0x2f435781210692 0x1abe01c80e88a9f 0xbea05ec0bd09d5) (w 0x80c18483630592 0xc44056851b03aa 0x29405e83470a92 0x140427540bd8a9e)) (q (w 0x153e05e84d88613 0xee40e385130b05 0xcec17285828a27 0x115c26284290a3e) (w 0xb96115824d08a2 0x1314278833b0bd1 0xb9617281a7080e 0x1ac6267810f0242))) (q (q (w 0x13aa159c2b309e5 0x192a2a7c54f0d62 0x153c270464b8282 0x9340c882148a9f) (w 0x102a0c8c4570896 0xd2c1678073052e 0x3cc07a8507069a 0x644212842f0a3e)) (q (w 0x1a1426282290666 0xd1c02c80570d06 0xa5c1e482b880e7 0xd341a582cb00f2) (w 0xccc30480f50426 0x1a0c34284c50452 0x10a423b834705c6 0x10ac21184490a82)))))))) (q (q (q (q (q (q (q (w 0x1ce1a380730d0e 0x146c1fc80890bb1 0x133a03cc5490406 0x2f408784d900e6) (w 0x1ce27081210a9e 0x19205ec1410b85 0x59c0bd80090046 0x8f402682210c2e)) (q (w 0x940aa80648453 0xae60b38220852f 0x3a6001800501d1 0x32406182dd0125) (w 0x24e01180a90b52 0x1984026817b00c9 0x8c2c38673027e 0x4cc01d8296827f))) (q (q (w 0x170c10f8223047a 0xa5e02285dd03aa 0x177433081670265 0x2414b85be8597) (w 0x29407184eb027e 0x39c0728008827f 0x13ac3558246852f 0x2fc0e28064859f)) (q (w 0x4bc1fc866b086a 0x1a3c11180370076 0xa5c1678131039a 0x4fc04980a50012) (w 0xde03983090692 0xfe201dc23d0571 0x7c4189802707ce 0x24e2cb8132804f)))) (q (q (q (w 0x4fe189838104c5 0x71608183bd01fd 0x98c04882df0201 0xc4c12183f9062a) (w 0x37421341f1804e 0x5c4035424381c2 0xe54155805509e6 0x128c15883eb09de)) (q (w 0x13c40d3802f0922 0x1364115811b099e 0x3fa0b8c3fd06e6 0x5c215cc33d0122) (w 0x19209fc313027e 0x69c06082b100aa 0x60c13784f102e2 0x4fc19f81eb0206))) (q (q (w 0x101c02682430572 0x1364115811b099e 0x3742c380088183 0x9c0f8813301c2) (w 0x4cc04780c2804f 0x2405485870046 0x13c0e280e101ba 0xd240608027067e)) (q (w 0xc2401b84eb00e6 0x46c17284d8804f 0xdc2758027099e 0xaac2cf8008804f) (w 0x13c114852301be 0x98c09980d700e2 0xf9402a80590d46 0x4ac24a837d07c6))))) (q (q (q (q (w 0x7dc0fc851b07f2 0x1a0c198811b0412 0x134c2cb83ed09e6 0x5a409940378622) (w 0x13bc1aa853b0c36 0xab40f38395072e 0x13c2027c26b09e6 0xd2c1a6804f0b96)) (q (w 0x114c22b84a90a3e 0xfb42cb8037049e 0x8cc118822f098a 0xc4408d84cf0662) (w 0x9c03984d30d06 0xd3402784f0806f 0x12a419883b70a72 0x93422b851f08a6))) (q (q (w 0x46c01b83ed0b2e 0x9c26986830622 0x13c41f682b2806f 0x134c01b81a1034e) (w 0x37c1654037899e 0x54170804f8012 0x29428d83f902ae 0x80c10080c9018a)) (q (w 0xc440398037015a 0xcc41a54037804e 0x1ce133832a80e3 0x92a051c41f0145) (w 0x1144351824d040e 0x10bc283869b013e 0x27e06c811b0322 0x10a422484510d39)))) (q (q (q (w 0x27c28b80a98856 0x136426980d90456 0xdc341811b099e 0xc4403c409f804e) (w 0xdc013809f015a 0x14dc2d48008804f 0x1e61f483f8806f 0x19a04fc407051d)) (q (w 0xe5c27840c1854e 0xdfc1fb40d789de 0x4ae26684c681bb 0xa7a013c02709c1) (w 0xf341fb413f8b1a 0x71608a84c282e3 0x134a0f5c17b0265 0x60c24141f187da))) (q (q (w 0x7de34a857f04b2 0x192412c42078246 0x7de0fb80268413 0x9141f285330611) (w 0x9640c186ad03ee 0x9c093802704aa 0x96431b848283ef 0x7dc114c255046e)) (q (w 0x7de0138127004e 0x852121c2370c0d 0x64c21f84490726 0x4d427784d902be) (w 0x68410382450a8a 0x95412c82250306 0x9c0fb84cf024e 0x81c0938228840f)))))) (q (q (q (q (q (w 0x7bc2994207804e 0xa3e08a85828453 0x131214fc1270c29 0xcec1dc42b1822a) (w 0xac426c84c50b06 0x1a540f48201012a 0x89401381f70266 0x197c013858f0306)) (q (w 0x187c0c342b3804e 0x15240e6813302d2 0x87a15cc4070692 0x61a165c5a9052e) (w 0xb2c32b85c10642 0x162430e82530572 0x7dc10384070566 0x9e013829f004e))) (q (q (w 0x7de015822d0a25 0x1322103c4cb09be 0x12d20fbc4dd03ee 0x165a14fc11b0232) (w 0x802159c4070bc6 0x87c29b82b98ca2 0x12c2167c2530cca 0xb2a16ec119022a)) (q (w 0x16e2165c2530cca 0x13aa170c60d0302 0xe4c04e42e58d06 0xcec262409d896e) (w 0x12f2190c34b062b 0xc0418185e507d6 0x4cc0c780270642 0x10c404e430385ca)))) (q (q (q (w 0x7da195c18f004e 0xcac17241f78c6a 0x141a181c30308fe 0x1364262822d0772) (w 0x7b410080950662 0xd2c18083f90266 0x4262432b8662 0x619884b709b2)) (q (w 0x173c0db83030656 0x9c12a8253021e 0xb3a181c66d031e 0x95418181250596) (w 0xb3e08782548597 0xe84194838d0521 0x984169800700fe 0xc5c1a480b50c76))) (q (q (w 0xd7421a837d05de 0x8042d483f907ee 0x4c40f481ef0a8a 0x191c1904291880e) (w 0x63c013834705a7 0x27417241f783ee 0x9c0fb847f0862 0x7de1658241031e)) (q (w 0x15c02c80770825 0x1454015828f08ca 0x136426283b9060a 0xeec10382ad096e) (w 0xd2c1a682ab04d6 0xcc40c78027080e 0xa042a684ee840f 0x36410a831d02be))))) (q (q (q (q (w 0x11dc20d846d09b2 0x7dc198820708fe 0x4cc12081830316 0x63c01384070522) (w 0xb2c30e82cb044a 0x62c30c82dc8317 0x62e165818f004e 0x171a0fbc1bd0af9)) (q (w 0x81e1fc83f705de 0x372135c1f70315 0x12a418a840307b6 0x63c01382d308f2) (w 0xb2c0c5826b044a 0x165a06ec4ed068e 0x374198834b0602 0x12a4201426b8316))) (q (q (w 0xf6c1358479051f 0xc641988349040e 0xb2c0c5822501ba 0x3740fb82dc81bb) (w 0x3760c780270316 0x13820c5c0d70809 0x10ac20740dd81ba 0x22e067808b0402)) (q (w 0x49412a85610b75 0x2e417182d3040f 0x2e4103809c84d7 0x276135847f0862) (w 0x272135c1250c0d 0x7dc2aa409d8232 0x4b409781bd03ef 0x4ca04ec09d0523)))) (q (q (q (w 0x170c29a83650b32 0x102427982cb83aa 0x2741f5824901ba 0xb2e165840885a7) (w 0x18042b7838b08b5 0x2d400385b300fe 0x75433484090402 0x274169812f0c0a)) (q (w 0x2e412480dd031e 0x494263407f85c6 0x3742ca409d8056 0xd941ec42d38492) (w 0xd640b8430383fe 0xff41af830e82e3 0x80c1b382fe8643 0xca6178836c85ff))) (q (q (w 0x196c19083f303fa 0xbfc15f830302e2 0x37420484eb057e 0x412190c07f0492) (w 0x6161208253030a 0x7fc255836107f9 0xd84101432b8402 0x2241fc83f705d6)) (q (w 0xbda195c4090656 0xca21acc3fd06be 0x5c41e9835907e6 0xcac17f830303fa) (w 0x1fc19084eb0812 0x9aa0b8c24901ba 0x2c4004426b8482 0x5040ff42ff815e))))))) (q (q (q (q (q (q (w 0x3740b881d50596 0x22c26241718492 0x7bc10384d9062a 0x10241b0867f07ee) (w 0xb2e0ff824901ba 0xc541c9844d0989 0xc0e27784d909e2 0xc8619d80cf0899)) (q (w 0xb2e0b881190595 0x15aa04ec09d09b5 0x13b2194c56d0512 0xca431a834b0002) (w 0x37409280090b92 0xfe418082550492 0xfe404e80b105d6 0x7740f481ed04aa))) (q (q (w 0x2e416581c70102 0x2540b8807f0232 0x1fe242867e8003 0x1fc04ec3610811) (w 0x1fe12480dd0406 0x2e612480dd0919 0x60b8800100fd 0x203fc12f0c95)) (q (w 0x73411a40018522 0x8d633285f883bb 0xd8433f42918cae 0x7fc2ca840903ba) (w 0x92406e818f0522 0x1812000c1710002 0x60b88001025e 0x4be26c80d909d9)))) (q (q (q (w 0x6fc1c141718212 0xcec04541bf825a 0x49409984b1039e 0x22e1298255036e) (w 0x22c19086190961 0x425984b90976 0xa4634a85668117 0xf942a2809d07ed)) (q (w 0x9140c1858e813b 0x22c32f8291013a 0x92406e848d0b2a 0x7c17885628117) (w 0x7fc1fb83cd06da 0x5042cb837f0406 0x4cc11f82dc803f 0xa4404e82448597))) (q (q (w 0x95412c81830596 0x7c045801f021e 0x12c2045c24901ba 0x12ec25c8321040e) (w 0xa442bf409d8966 0xb4c05c809d0606 0x1fe045807f0002 0x4ca045c3110ba5)) (q (w 0x75400f81dd0a6a 0x8e42e7401f8b2a 0x600084b6813b 0x22c05cc5bf09d5) (w 0x400f824901ba 0x63c12480dd00fe 0x7e2ac84fc8003 0x194035827b0051))))) (q (q (q (q (w 0x1fe0ad827e80d7 0xb8201dc0df0075 0xeac222408b874e 0x7761bf82b282b7) (w 0xe22103c0810ca5 0x45401542458756 0x861d280208057 0x15a2124c1bb04dd)) (q (w 0xe942f4426f822a 0x9fe0e9800884f7 0x94a148c2410a5d 0x33c10942b3835a) (w 0x5d40cc40cf845a 0xb2e0e9867a82eb 0xb020dac1b50489 0x1141ce40af815e))) (q (q (w 0x45429384c28583 0xb8621e824c85a7 0x30a181c3450765 0x712061c08d0242) (w 0x46c27041c58236 0xb4e08d82d28643 0x21e042808707b1 0x3b2194c4750681)) (q (w 0x84a195c4490456 0x88a19dc44b0b3a 0x39c163422382d6 0x39c19342c7800e) (w 0x69c22042898512 0x33c26c43458a22 0x19bc20040cf898a 0x18ac187435982ba)))) (q (q (q (w 0x1a240aa860a86c3 0x84a010c02106ee 0x7c27d4365819a 0x6c00b82fc803f) (w 0xbf606c831a8037 0x77c0fc80770395 0x141c10981510352 0x10c420d85d70496)) (q (w 0x8ac0c584ad08b2 0x13c427684e101b2 0x130c08884b480ef 0x6a608b84b08223) (w 0x34e069822d08e1 0x7e272822b003d 0x95203bc32100ed 0x11e4254818b044a))) (q (q (w 0xc0419681250696 0x6f403741cb8686 0x9ac34a8133004a 0x72c0878119096e) (w 0xd0415382a10686 0x26c28141cb85b2 0x12841a041df8d1a 0xca21b3c14b0542)) (q (w 0xca62d28355054a 0x8ac0c5436d86ce 0x8ac270438189c2 0xcb419480768707) (w 0x3b203bc36d077e 0xe26215836d8892 0xe2e1fa835b07a5 0xf941c6c26b0265)))))) (q (q (q (q (q (w 0x1dc2cb834307f2 0x6a608981a880ef 0x12dc1c0811f0a39 0xca4188814b09c2) (w 0xd041508301065a 0x72a1c0c07705b2 0x3b411282530386 0xd2c23f84790836)) (q (w 0xc0419684b70232 0xe0403b84ed0622 0xe2c17d40778652 0x466087825681db) (w 0x1312088c1a90221 0x149434541a98c42 0x72e06b83fe8387 0x182a12bc1610265))) (q (q (w 0x2643014381874a 0xe8605585b6873b 0x117a1d9c1470c21 0x2c410243b78a32) (w 0x36c00443b98292 0x199c2f9803d01b7 0xd04150814a8777 0xe720a5c36705b2)) (q (w 0x32a04cc09901b6 0x95c0cf40db804a 0xbec1b7801706fe 0x95e1d58267028e) (w 0x95c04c823d0125 0x35c1c342578bea 0xf2c1fc436789de 0x63212bc257073b)))) (q (q (q (w 0xdfc0998161035e 0x63604c81470ce2 0xef61d5813d0c49 0xef4099823d0319) (w 0xbb415282a70bea 0x17b412b85c905d2 0x51c1b8418d89b2 0x14220a3c3ab04ce)) (q (w 0x26411e81330756 0x13640c6861b028e 0x146204cc34300ee 0x63610e822101be) (w 0x5cc29b83cd07f5 0x146433b800882e7 0x16440c6817302ce 0x26426c82f706b6))) (q (q (w 0x169a0b9c0770686 0x134c25b811f0a42 0xc0408fc4e109e2 0x95e1dd84cf031b) (w 0x19a152c311065a 0x47c26740f781ee 0xc4415283c98772 0x26426c81730602)) (q (w 0xcb403b814b0686 0xa9629b800882e7 0x6c00980f7043d 0xc4408f43e78b6e) (w 0x133c1f3811f8602 0xa8415382a50772 0xb0c16a83d10682 0xd0c04c84d902e6))))) (q (q (q (q (w 0x5ce19680770296 0xf441e6818d01d9 0x149c30b821f0166 0xa8406040ed8776) (w 0xb7c1e6834101f6 0xbec009801707f2 0xe7403b84d904ce 0x133c07683b9031a)) (q (w 0x26426c8173004e 0xcb403b814b0686 0x1164190868a8183 0x13c4267818b095a) (w 0x47c2cb40ed89c2 0x8ec09980bd099e 0xd0c26c80c1047a 0x26419680770296))) (q (q (w 0x3ee0e185588183 0x24a08fc3cf07f1 0x87c110851902ce 0x5ce26c861b0a4e) (w 0x4c07b811f043d 0x5cc2c885b70036 0x4e26c82a70542 0x4c11e861b0125)) (q (w 0xec099401389b2 0x24e29383b68037 0xbec1e780f708bd 0xdc41fc801d002a) (w 0x24c26c8267083a 0x4c20381dd0036 0x136430d82a70542 0xf2418882568027)))) (q (q (q (w 0x24e1888301065a 0x4c049822501d9 0x30423a834109b2 0xd0c03b832d0132) (w 0x27426c40138296 0x4e1a180770026 0x4a03bc2e907f1 0x67428c40138652)) (q (w 0x266218848a8127 0x2762f9803d0ccd 0x50a060c6810cd5 0x19e421c4017802e) (w 0xcd406940ed880e 0x3de119840281a7 0x50e182830708c9 0x1a2c0d08245099d))) (q (q (w 0x134094414b849a 0x7b432c406980d2 0xad20b9c20105f2 0xcb42ac418d8536) (w 0x87e17883fc8387 0x64a12bc0970825 0x5340bb42a5829a 0x65403a8033001e)) (q (w 0x110c086810b032e 0x15ea007c1e30862 0x1a40364075874a 0x1b60a9837480d3) (w 0x932006c2a50019 0x3e22c824f001e 0x32a086c17307f5 0x12920a6c0ff09fe))))))))) (q (q (q (q (q (q (q (q (w 0x8cc3454153800e 0x5de02d819a82e7 0x20e072808304e9 0x77a0cac2250385) (w 0xcd423e4117822e 0xe5429d80d68387 0xa96203846283bf 0x122c256835906cd)) (q (w 0xb9c08442a781ae 0x7bc0f483d685ab 0xb7e068839e83d3 0xb9e10185e107f9) (w 0x27a178c027062d 0x5142e1409f86aa 0x3942308274860b 0x21435740e5800e))) (q (q (w 0x31c03080c4810b 0x1be093806e80c3 0x962063c2ef05e1 0xbc6087829f0cca) (w 0xca612685250d41 0x2e21a0c3eb09d5 0x2c613f80b103aa 0x2e62e483130169)) (q (w 0x138c263823301f5 0x151a189c54309ee 0x2c402d80b102d6 0xb2616b82c882d7) (w 0x1e20b5c16b099d 0x11407e80910176 0x95417881c501be 0x168a03cc0b1021e)))) (q (q (q (w 0x734302409185d6 0xbd41b842d783aa 0x18ba134c40704d2 0x35c000842d0a96) (w 0x88406684f10212 0x19fc0b38373012a 0x7340ea82d70266 0x1e40b586910162)) (q (w 0x1fc129806880f3 0xe9c0998027030e 0xed40c7837f0b2a 0x88401c803f0cc6) (w 0x75433f807902de 0x5ac0588003039a 0x13140b984e0807f 0x13d4278407989e2))) (q (q (w 0xd0c04882c680ff 0xa74063837f0532 0xfdc05c82d904fa 0x24600185df07f2) (w 0x31e01383470169 0xc9405c865907f1 0x2e600180c70512 0x31e1c282c907f1)) (q (w 0x8dc0e285bf0625 0x165c1af813305ee 0x18d420483fd018e 0x86410b80910172) (w 0x2c40b5818f007e 0x16540ea81d3039a 0x6240948010830f 0x165c09982370306))))) (q (q (q (q (w 0xfa412f8261056a 0xfc1fc8187004e 0x734348816b031e 0x132c13784fc8023) (w 0x13840d385388307 0x89404a81c50306 0x2e431a80110602 0xfc10c82170122)) (q (w 0x2c4348816b031e 0x460e681d503a6 0x19fc008855f0c79 0x73401f8219042e) (w 0x1814330401183aa 0x85c10c81cd0022 0xca2008c1d5007e 0x13c427084ed034e))) (q (q (w 0x24613c818c807f 0x1a7a058c10f00c9 0x2e627c84f7034e 0x101c0b785570085) (w 0xc023806a8087 0x3040a280ec808f 0x4410140c18022 0x5be008867c82d7)) (q (w 0x13c40d3811d0989 0xd1c06382fb0602 0x2e420b8172818f 0x16fc1b9812b0a86) (w 0x71426780dd018e 0x75433f801103a6 0xd8c0218235039a 0x7340ea867f06ba)))) (q (q (q (w 0x1a44060816f0076 0x133a008c0110406 0x81c00440018002 0x101c32a80128087) (w 0x30628784ae8173 0x7da063c2ef07f1 0x6d4000411d82aa 0x34416a85b08003)) (q (w 0xae2095c46d0852 0x17cc33381d5007a 0x8940b7c4c1007b 0x132c0d3868b0bae) (w 0x894115816e82e7 0x172c2bb839a82df 0x5bc12681a1086a 0x5be0b983a506ee))) (q (q (w 0x126a0b9c12b08a1 0x5e416883e10866 0x3cc07b81e5080a 0x4ac21084a701ea) (w 0x54419a83eb01a2 0x3ce2ba8233049a 0xa0423d80d309ad 0x14ec2dc835502ba)) (q (w 0xe5c21a84e881a7 0xe541ed80d309ce 0x34e19a84050806 0x894116803d09ad) (w 0x134409584a701a6 0xfbc078817301e6 0xeea01ec3190b7e 0x34e2df823d0cd2)))))) (q (q (q (q (q (w 0xeac29883ad0ca1 0x804214840e81e3 0x3c4267816f08a2 0xc640698247019a) (w 0x75409884e1007a 0xf8c21a40d38b7e 0x134a078c3a50492 0x1b2069c3ef01a6)) (q (w 0xb12036c3af04da 0x3ce0ea856f0b26 0x16fa07ac3050b7d 0x10d426540f786aa) (w 0x4cc0d3823b03de 0x89409a814105c2 0x133c22e85c302ba 0x4ae2df81d5089e))) (q (q (w 0x176c2d084ab07f5 0x5041ae81330b02 0x113c095821b0b86 0x16fc0ea80f501ee) (w 0x140417185bf01e6 0x138401e831901a6 0x9dc18b403d89b2 0xe9421a85cb05b6)) (q (w 0xc542f5855a81a7 0x4cc09c817481e7 0xbf41e386a081eb 0x4ae0b581fe81ef) (w 0x70c2768669052d 0x131408981090856 0x91c066822509c2 0x409881d5047a)))) (q (q (q (w 0xe3c2a24113812a 0x2f4099413183de 0x125c08981d50262 0x19a402140bd8812) (w 0x2f624b80bd013a 0x2ba089c1bd04a1 0x49c08940af868e 0x4c61d281be8227)) (q (w 0x10a09cc3ab0765 0xeac3094043813a 0x20e0038082813b 0x82023c12d008d) (w 0x39c1114021874a 0x5461e582f681cf 0x11a0b5c1ef07f1 0xf8c1c5416f8072))) (q (q (w 0xdb411684c482e7 0x1364343842b09da 0x10441f8417985ba 0xc7400580970506) (w 0x6a416f80d104de 0x13bc27684b7098a 0x10c41a383bf05c6 0xd2c23b846d08fe)) (q (w 0x1a9c2eb418385ba 0xe2428b41878456 0xa403441898456 0x43c0808110831b) (w 0x3ac01a81068223 0xd1c0bc403581de 0x2740ac809281d7 0x101c09f4093827a))))) (q (q (q (q (w 0xf4c1f982fa813b 0x3bc174811e81df 0x2cc083c40706d2 0x3ca08fc1d903aa) (w 0x68403384ef0556 0x59c110808502de 0x21609482dd09e2 0x133c0428225007d)) (q (w 0x19242fc408585ba 0xddc1b180ed010a 0xbcc1e983fd07b6 0x274025811f05da) (w 0xa428c82630036 0x101c0ee85b50266 0x146200dc2bd068e 0x4cc203802702ee))) (q (q (w 0x6c01380930036 0x74083401b880e 0x6c203826706e2 0xc6c29481ca8037) (w 0x761bb84ed0662 0x18cc06683d507b6 0xadc20382f306d2 0x27a014c34707b2)) (q (w 0xa4203855702d2 0xdc40ab81330c66 0x6c1ec82f306d2 0x7200dc347080e) (w 0xf541ed82b7025e 0x6c1ec82f306d2 0x1a200ec407068e 0x9c129841d002a)))) (q (q (q (w 0x5940bd817d0012 0x22c152829b0516 0xaf42da8263003a 0xdc41b481570266) (w 0x101c1ec82c305e6 0x540448076802b 0xbd4101401d8036 0xff2014c40706e2)) (q (w 0xda2025c2ed06c6 0x7f4025806981de 0x7400a84070052 0x1a620380688053) (w 0x124c120805501d5 0x10642254085880e 0x27a044c4d90422 0xe0c26c409382ca))) (q (q (w 0x3fc08886350112 0x18c0ae817d04aa 0x18415481990556 0x18fc2a98051035e) (w 0xd1c14980b9080e 0x13bc31684c480a3 0xd1c26c84f10d0a 0x894087803e80c3)) (q (w 0x14c07f8185020a 0xd1c02884cf00c2 0x94c0c640518172 0x5ec0be802700be) (w 0x22c04f80930122 0x12c1b5837700a2 0x4cc131806905da 0x1f404081dd0b6a))))))) (q (q (q (q (q (q (w 0x189c0028007010e 0x741e983db0052 0x101c00d8015038e 0xa7a002c2bd068e) (w 0x80a00ac10f04b2 0xbc278401b82aa 0x7626c84ef0642 0x101c2a98163033d)) (q (w 0x12e147842a8053 0x6b40cc817d04a5 0x52028c407004e 0x4cc0ab81550a36) (w 0x101c0d78630802b 0xd5400240538266 0x11dc0f3807080c3 0xab421584290952))) (q (q (w 0x26c2918109055e 0x77c27884b70662 0xd1c1df84ed09a6 0x43c121829e80c7) (w 0x9c21a806300d3 0x4cc11080cd00a6 0x14e00283cd03aa 0xd3403881370599)) (q (w 0x121c28f848f094e 0x35c1b383310912 0xd1c1df84ed09e2 0x7ac013864100d2) (w 0x5740b481610302 0x14099835100a6 0x18e2b8818280a7 0x22034c3470c6a)))) (q (q (q (w 0x124c0cc801902ee 0x7642038069004e 0x8f41e68623042e 0x140998053046e) (w 0x1aa00cc00506aa 0x87402f817f03d6 0xf6c01f82250a6e 0x9c267812900c6)) (q (w 0xd1c074863500c2 0xfe09980190c66 0xf5c1ed804b0215 0x89424982c300aa) (w 0x5841d6821d0012 0x18d40668407007e 0x64319834701d2 0x10c4153403f8266))) (q (q (w 0xf2c17d80950212 0x12e1a883f907b6 0xd3c23b848706cd 0xc042e482a90556) (w 0x5740c0817f0096 0x149c149821d04ce 0x3c401f803b047a 0xd1c31980cd06a2)) (q (w 0x18405c81330032 0x4cc00c8535000a 0x9c02e819a8077 0x43c12182d3053e) (w 0x6401d8633080e 0x21415940198266 0xff201dc1330032 0xec188805106ba))))) (q (q (q (q (w 0x190201dc0050266 0x19141ca83670372 0x26c0b8403f82be 0x122c21884d3096e) (w 0x13642778001007e 0x9c267835506a2 0x1409983470076 0x64295403b8032)) (q (w 0x4cc01d810f04d6 0x136419584e08077 0x40c0a98008807f 0x12e090804d00f6) (w 0x10ac2c181f90ba1 0x138401f84c508a6 0x12c27684d309b2 0x12a01fc1af0272))) (q (q (w 0x101c01f81c50272 0xec01381af0172 0xfe1a381330032 0x5f40cc835d0a35) (w 0x4cc20381af007e 0x45a01fc027000a 0x136427084b70456 0xec025c4d3025e)) (q (w 0xfe1a38019007e 0x15400e853f099d 0x1360c381890342 0x13f425684590295) (w 0x8ac13d804d003e 0x13b200fc4e1080e 0xd1c00f804d8662 0x7e14f835509b2)))) (q (q (q (w 0x75c0d7819d0c85 0xd540a285310052 0x7c0568027080e 0x4cc00c803b007e) (w 0x101c09d4019800a 0x29c061401f8366 0x3741c0801c8053 0x6c10280f5099e)) (q (w 0x1840a0812d080e 0x7406e401b8032 0x5640ce85c3099e 0xbd417f836f06f6) (w 0x6420381410036 0x18400e401b80c2 0xbb41fe401d89c2 0x133c01dc37f077a))) (q (q (w 0x6200ec019003a 0x5741b3403f8076 0xcc40c540518442 0x4240668051044a) (w 0x114c21484870952 0x12dc2d3809b08a2 0xa7c1a384ed09a6 0x9c26784f109c2)) (q (w 0x141a8801d007e 0xe0200dc01b00c2 0x64030801b0382 0xbb408e836e8037) (w 0x4b4203837f0b2e 0x16f200ec01b0032 0x5411282390c6a 0xf6c1e6836f089e)))))) (q (q (q (q (q (w 0xfdc18082ed0076 0x4b4203837f0b2e 0x1400c801b003a 0x160028355068e) (w 0x1200ac07707ad 0x494031401987ca 0x7a412a83310ae6 0x1400c85e505d2)) (q (w 0x64299834709da 0xd1c299804a8033 0x140e881ed0032 0x6e01a81008033) (w 0x5200ec2e90bc9 0x5600283e50032 0x542d0801d0009 0x35c1d74005800a))) (q (q (w 0x660b68674802b 0x7602e80230bed 0x1d2011c1a70761 0x96a01ac6410546) (w 0x9cc131403b8262 0x69c181403f8c1e 0x9c40a883788097 0xe94002849f04c6)) (q (w 0x12842cd82630bf6 0x1461bb80350b92 0x14e27980050919 0x1761f784eb07da) (w 0xbda02fc22b0151 0x142e4826302e6 0x18e12b814280c3 0x1aa2034c00109c1)))) (q (q (q (w 0x654110406b874e 0xe1c140815d064e 0xd8203bc3970af2 0x1ee19f833d0b92) (w 0x13ca03ec62909e5 0x179c1ab408586da 0x8600083770042 0x22600280690a59)) (q (w 0xb6087802d05b9 0x6cc0994091853e 0x8ac1094093835e 0xafc279409d81b2) (w 0x2a60e784f2813f 0x13ca05cc3e509e5 0xefc1ab40c386aa 0x3ae16184f281d3))) (q (q (w 0x13ca076c1d509e5 0x16e427940ef87c6 0x3ce18784f281e3 0x13ca07ac5e509e5) (w 0xefc2ef410183b6 0x41633484f28207 0x13ca083c5f509e5 0x1664279411184ca)) (q (w 0x22e04584f2823b 0x13ca043c08709e5 0xd8427940138026 0x4861df86a4823f) (w 0x13ca086c3bf0219 0xefc33f40bd817a 0x10e02184f28263 0x13ca09cc58509e5))))) (q (q (q (q (w 0xfc2794005800a 0x18603084f2807f 0x13ca09dc56509e5 0x1ac279405180a2) (w 0x1ee03d84f280d7 0x9d2044c08909e5 0x1b41d8413f813e 0x54615781aa80db)) (q (w 0x4ca08ac115097d 0x43c34a82910362 0x16b42294115822a 0x21c040811082ab) (w 0x34a03ec10100fa 0xc4408640878376 0x6a056c027015a 0x19415081bd0b76))) (q (q (w 0xe4024826b00ce 0xc2c09180df01c2 0x4cc0de806e8037 0x3f40a6823f0482) (w 0x2fc18580490036 0x2cc09180b70176 0x2ca00dc0010006 0xe60008003004a)) (q (w 0x48c01c861908cd 0x32c00080030166 0x400180b30246 0x44c09940398036) (w 0x2cc01c808f04d6 0x1a5a01cc0010006 0x2cc01c8619037a 0x36a01cc0010006)))) (q (q (q (w 0x15fc091861901f2 0xc059801b0072 0xfbc27540038002 0x1904010803a8037) (w 0xe614385c88043 0xee14382bb0649 0x1342024c3ed0111 0x1972024c04900d2)) (q (w 0x141a44065812e 0x504173836e80cf 0x1652034c37f080e 0x17341314005800a) (w 0x226008827e80df 0x4ea04bc347027d 0x1c00140b3868e 0x1e1d480188007))) (q (q (w 0x14341a6832f0285 0x2de10f84848033 0x294004801101cd 0xc92052c0270a0a) (w 0xcc10940bb813e 0x17242e540338422 0x9a42a84035806a 0x1e00382fe817f)) (q (w 0x5140748147017d 0xd1c03383ed09a6 0x2fc0038550817f 0x19c1f684d3028a) (w 0x8ac06e4007868e 0x19c26c83ed09a6 0x2fe00384cf068e 0x32e1f6839109a5)))))))) (q (q (q (q (q (q (q (w 0x6840d3807509e1 0x6415580cb00eb 0x19405f833b0a3e 0xfb426980dd012a) (w 0x9c25b84d9025e 0xd1c03382e305ca 0x19600384cf00ae 0x424217822b0321)) (q (w 0xfb426980dd00ca 0xd1c03384d9025e 0x62032c007099e 0x68c03a84150556) (w 0x11dc10685d7034a 0x19428a842908a2 0x13641f684d301ba 0xb8c172834700ce))) (q (q (w 0x1c01384b7099e 0x2400880368033 0x89409582cb0292 0x133c06e8019049a) (w 0xd42784011800e 0x37401ac1a1034e 0x65c09a812a806f 0xdc00884510a16)) (q (w 0x4600c8007099e 0xc74084829500c5 0xccc068834b069a 0x147c228846d0852) (w 0x574330403788ae 0x5240a081930a4e 0x142c267812b026a 0x114401b84c5006a)))) (q (q (q (w 0x9c25b82e305ca 0x15c02c80dd0032 0xd600384cf0022 0xb2c0a48141009d) (w 0x1e201bc0190256 0x4a426780470376 0x31a003c007004e 0x24003867d0b56)) (q (w 0x4ac16581490282 0x4402a80010032 0x19c0f88037006a 0x10340514007868e) (w 0x7c00e81328023 0x43c0e280090126 0x46c0244019804e 0x7600380270232))) (q (q (w 0x19c00e810307f1 0x4ca01ac311068e 0x2c407f8025011e 0x11402d810f02a6) (w 0x5ac0494037838a 0x16c2498311006e 0x740138007080e 0x1c087864d006a)) (q (w 0xfb408a4035804e 0x7201bc0270002 0xc44062401d8452 0x7400c80a7011a) (w 0xdc0e28035021e 0x66003834700ce 0x1e00c8091000d 0xe05580030011))))) (q (q (q (q (w 0xa400183110191 0xe087802d004a 0xc087861904a1 0x6dc2dd82ce8033) (w 0xc8415880030032 0x6600383488007 0x18ca00ec00709d5 0x960828089052e)) (q (w 0x162a014c0070681 0x4cc05c811d0152 0xd60038068805b 0xc7c01f813900dd) (w 0xde061808b050e 0x5a01fc007010d 0x193c04080b502f6 0x1c2038551048a))) (q (q (w 0x13c401784ee802f 0xfc00b84cf09b2 0xd40168029006e 0x5e00c80290092) (w 0x9400380690059 0x134c0148019002e 0x5e14f801d07de 0x5c00080070611)) (q (w 0x51405481fe802f 0x13ac01385010052 0x140200ec017000e 0x7409981af048a) (w 0x5c00384eb004e 0x7c0358174803b 0x101c096813d0366 0x5c0138029000e)))) (q (q (q (w 0x29400b401d803a 0x7400383090032 0x28400284ea800f 0xa3401d85fe800b) (w 0x1c2f64017800e 0x12a407b809c8033 0x1144229844708da 0x554125401d8456)) (q (w 0x96003848c803f 0x134115801d0295 0x7c427684f109b2 0x214229401d804a) (w 0x1364278822b0296 0x9e012801d09da 0x7e40c585250ba1 0x36402f8507000a))) (q (q (w 0x13b426c804d0456 0x9c012801d09a6 0x7600383a2800b 0x1ca013c0070811) (w 0x1c2ca40298292 0xda405b8130805b 0x741d2837701d2 0x64267401d8682)) (q (w 0x2bc01c83228033 0xf140674035800e 0xcb42e280378806 0x33400b83928073) (w 0x1a4c157804a802f 0x440318403099e 0xf140e485510826 0x84c01880950016)))))) (q (q (q (q (q (w 0x5c08582150212 0xdcc1be83990072 0x111c21482e303e6 0x152c22984a908a2) (w 0x2e115814b08aa 0xe4201830d0ab9 0xc5401b4011865a 0x4401a8009051a)) (q (w 0x111c254800b0052 0x8ac0a5845108a6 0x542005c00709e2 0x16bc00a833707be) (w 0x152c1b9818b0802 0x114c22a815b0952 0xbc1cb814b099e 0x2c07484ef0456))) (q (q (w 0x1400e834109e2 0xc3408f400b89b2 0xa12008c25d04be 0x11a40f083530066) (w 0x10ec21b849d0902 0x100409b8339066e 0x12a42a5851f0316 0x115422b8447090e)) (q (w 0x35c0a5845108a6 0x13bc01284f10456 0xc6426c800b005a 0x5e0f8800b800a) (w 0x762b680cd022d 0x7d42b6841b06c9 0x100400f811f095a 0xd6c1fd83db01de)))) (q (q (q (w 0x1c115809f01e6 0x172400e84b6803f 0x8ac06b801f0622 0x1f4061802509b2) (w 0x2c002809f09a6 0x2c1848007002e 0x2e03884ec800b 0x79c1ca80f101ad)) (q (w 0xa0425484770696 0xab4157842b0852 0x141c34c833108de 0x5e02e84ed09e2) (w 0x3d42cb838d0989 0x7ec25b802b0622 0x6c26c80170136 0x7600084d2802f))) (q (q (w 0x5e00e83ed002e 0x13ac25b83110165 0x7604a80a10136 0x57c084809906cd) (w 0x17bc27780cd0042 0x1841a880c30ada 0x404f807d0022 0x1c26c85ed099e)) (q (w 0x5c1f6801d0036 0x1402008c00109a6 0x5e00184eb0002 0xc00d40118022) (w 0x1c1d0401d89a6 0x860038326803f 0x18e2014c00705f1 0x1c041402b800e))))) (q (q (q (q (w 0xc600380e4805f 0x1da019c0070179 0x1c05d4035800e 0xc60c78030800f) (w 0x13aa01bc18f0159 0x1382001c3eb0006 0x1b2002c0050022 0xe60f183970462)) (q (w 0x1600280110641 0x8ec0024011841e 0xfe07180048077 0x12022c0ed0009) (w 0x41c0024047847a 0x12e14b80048093 0x12027c2cb0009 0xbc00240558a4e))) (q (q (w 0xc60188004805f 0x12008c0110079 0xcc002403d8532 0x16e09580048067) (w 0x12021c0430009 0x18dc0024035806a 0x11c01d8132800b 0x13ac00884d48077)) (q (w 0x1600282088023 0xd12023c14100b5 0xe60d3853d0072 0x53c1ee833707fd) (w 0x8c09b8039055a 0x11fc24c84ad002a 0x99c090400f801e 0x10401e40398292)))) (q (q (q (w 0xffc19683150042 0x2402580350782 0xc6a010c4ef0062 0x11ac20983c301aa) (w 0x13b4005804d0286 0xdc25b80390042 0x540118373055a 0x11fc2458499095a)) (q (w 0x16402b804708e6 0x1fc27780d7001e 0x22007c00109c2 0x13c0ae8149007a) (w 0x89c118800d00b6 0x110c0a58511045e 0x11c0f9800f08b2 0x64000807f09c2))) (q (q (w 0x13c401681f10682 0x134a001c003004a 0x17f2006c4b70416 0x3e0888097005e) (w 0x3c02681e70015 0x156c09b80cd055a 0x12a42a5851f0212 0x114c22a84570852)) (q (w 0x1fc06b85a708a2 0xa7c001801909e2 0x26c01684ef09c2 0x2a00ac4d3096e) (w 0x124180851f013e 0x93c09983fd08ae 0xddc0d081c10376 0xa7c006801500a2))))))) (q (q (q (q (w 0x2e184800309c2 0x2c006c0030065 0x131418080c08017 0x33401f802b0212) (w 0x640078031013e 0xb400580010006 0x148c25482cc801f 0x9bc068842b060e)) (q (w 0x1409284c505be 0x26c00184ed009a 0x54007801a802b 0x35c278809b0016) (w 0x12dc01383a5005a 0x5c005800109a6 0x29c01440018016 0x2e001800101d6))) (q (q (w 0xfc001807b000d 0x89c18a80fa800f 0x3e00c84f109de 0x5600785d50035) (w 0x138400a80070035 0x3a003c4d3005a 0xb02007c4e1005a 0x13bc00480fb044a)) (q (w 0x7c009804d00aa 0x4188800b09e2 0xb400880190006 0x2600384e1001e) (w 0x24008800300a5 0x74003c00d000e 0x10a005c0470013 0x410085f10076)))) (w 0x240228007038a 0x12001c00b0006 0x8003024e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568555 : (runProg 5 (evenMask 217) (s2568555,get4 s2568555 0) p2568555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  intro h15 h39 h59 h72 h79 h92 h95 h97 h103 h112 h115 h124 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u62 := (R (R (R Z4113 u39 39) u103 103) u126 126)
  have good : Claims4 f s2568555 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z446 65),Z1852,Z3773,(R u65 Z446 65)⟩,⟨Z720,Z2223,Z720,Z720⟩,⟨(R u82 Z1109 82),(R u124 Z2690 124),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1497 u95 95) u125 125),Z3451,(R u65 Z130 65)⟩,⟨(R u15 Z531 15),(R u98 Z1942 98),Z3856,(R u15 Z531 15)⟩,⟨(R u72 Z814 72),Z2317,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1182,(R (R Z2805 u114 114) u126 126),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1540,Z3540,(R u65 Z239 65)⟩,⟨Z606,Z2103,Z3945,Z606⟩,⟨(R u115 Z952 115),(R (R Z2376 u112 112) u126 126),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u72 Z1227 72),(R u59 Z2914 59),(R u72 Z1227 72),(R u72 Z1227 72)⟩⟩,⟨⟨(R u72 Z384 72),(R u98 Z1739 98),Z3635,(R u72 Z384 72)⟩,⟨Z653,(R u98 Z2163 98),(R (R Z4067 u39 39) u103 103),Z653⟩,⟨Z1051,(R u115 Z2627 115),Z1051,Z1051⟩,⟨(R u18 Z1297 18),(R (R Z2989 u50 50) u60 60),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1399,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z452 65),Z1887,Z3808,(R u65 Z452 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u124 Z2252 124),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1119 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1503,Z3460,(R Z191 u66 66)⟩,⟨Z546,Z1955,Z3874,Z546⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2327 u125 125),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨Z1197,(R u127 Z2847 127),Z1197,Z1197⟩⟩,⟨⟨Z282,Z1606,Z3591,Z282⟩,⟨(R Z616 u92 92),(R Z2115 u97 97),Z3951,(R Z616 u92 92)⟩,⟨(R u115 Z963 115),(R (R (R Z2430 u79 79) u103 103) u112 112),(R u115 Z963 115),(R u115 Z963 115)⟩,⟨Z1254,(R u59 Z2928 59),Z1254,Z1254⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z1794 u97 97) u103 103),Z3665,(R u72 Z402 72)⟩,⟨(R Z666 u79 79),Z2197,Z4075,(R Z666 u79 79)⟩,⟨Z1058,(R (R u115 Z2641 115) u123 123),Z1058,Z1058⟩,⟨(R u82 Z1319 82),(R (R Z3016 u114 114) u126 126),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1469 u31 31) u61 61),Z3325,(R u65 Z115 65)⟩,⟨Z498,(R (R Z1901 u97 97) u103 103),Z3827,Z498⟩,⟨(R u15 Z778 15),(R u124 Z2259 124),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1132,(R Z2750 u125 125),Z1132,Z1132⟩⟩,⟨⟨(R u1 Z206 1),(R u62 Z1515 62),Z3467,(R u1 Z206 1)⟩,⟨Z558,(R u72 Z2053 72),Z3918,Z558⟩,⟨(R u82 Z910 82),(R u62 (R u48 Z2332 48) 62),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1213,(R (R Z2883 u55 55) u64 64),Z1213,Z1213⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z1653 u92 92) u95 95),Z3614,(R u72 Z289 72)⟩,⟨(R u15 Z622 15),(R u34 Z2137 34),Z4035,(R u15 Z622 15)⟩,⟨(R u18 Z981 18),Z2488,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1268,Z2958,Z1268,Z1268⟩⟩,⟨⟨Z406,(R u98 Z1826 98),Z3739,Z406⟩,⟨Z671,Z2205,(R (R Z4110 u39 39) u103 103),Z671⟩,⟨(R Z1070 u81 81),(R (R u115 Z2646 115) u123 123),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1337 u92 92),(R (R u59 (R Z3042 u51 51) 59) u60 60),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1479,Z3337,(R u65 Z126 65)⟩,⟨(R u15 Z517 15),(R u34 Z1924 34),Z3832,(R u15 Z517 15)⟩,⟨(R u48 (R u15 Z784 15) 48),Z2276,(R u48 (R u15 Z784 15) 48),(R u48 (R u15 Z784 15) 48)⟩,⟨(R Z1177 u95 95),(R u62 Z2767 62),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1529,Z3496,(R u65 Z231 65)⟩,⟨Z565,(R Z2088 u33 33),Z3935,Z565⟩,⟨Z948,(R u62 (R u48 Z2343 48) 62),Z948,Z948⟩,⟨Z1223,(R Z2907 u128 128),Z1223,Z1223⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z3619,(R u15 Z317 15)⟩,⟨(R u15 Z634 15),(R u98 Z2154 98),(R (R Z4053 u39 39) u103 103),(R u15 Z634 15)⟩,⟨(R u82 Z1009 82),(R u115 Z2621 115),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1280,(R (R Z2964 u123 123) u125 125),Z1280,Z1280⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1837 98),Z3759,(R u1 Z426 1)⟩,⟨Z703,(R Z2219 u123 123),Z4120,Z703⟩,⟨(R u18 Z1095 18),(R u115 Z2679 115),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u59 Z1351 59),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z447 65),Z1872,Z3794,(R u65 Z447 65)⟩,⟨Z721,(R u48 Z2230 48),Z721,Z721⟩,⟨(R u82 Z1113 82),(R u124 Z2691 124),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z1499 u95 95) u125 125),Z3452,(R u72 Z172 72)⟩,⟨Z536,(R u98 Z1943 98),Z3866,Z536⟩,⟨Z815,(R Z2323 u125 125),Z815,Z815⟩,⟨Z1184,(R u127 Z2834 127),Z1184,Z1184⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),(R Z1548 u126 126),Z3543,(R (R Z270 u2 2) u8 8)⟩,⟨(R Z612 u92 92),Z2106,Z3946,(R Z612 u92 92)⟩,⟨Z960,(R (R Z2378 u112 112) u126 126),Z960,Z960⟩,⟨(R u72 Z1228 72),(R u59 Z2915 59),(R u72 Z1228 72),(R u72 Z1228 72)⟩⟩,⟨⟨(R u72 Z388 72),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3639,(R u72 Z388 72)⟩,⟨Z654,Z2170,Z4068,Z654⟩,⟨Z1052,(R u115 Z2630 115),Z1052,Z1052⟩,⟨(R u18 Z1299 18),(R u124 Z2994 124),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1400,Z3317,(R u1 Z99 1)⟩,⟨Z459,Z1888,Z3809,Z459⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2253,(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),Z2739,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u62 Z1504 62),Z3462,(R u1 Z195 1)⟩,⟨Z547,Z2011,Z3875,Z547⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2328 u125 125),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1200,(R u127 (R u115 Z2850 115) 127),Z1200,Z1200⟩⟩,⟨⟨Z283,(R (R Z1629 u31 31) u64 64),Z3595,Z283⟩,⟨(R Z617 u92 92),(R u34 Z2119 34),Z3957,(R Z617 u92 92)⟩,⟨(R Z964 u81 81),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1259 u17 17),Z2946,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u72 Z403 72),(R u34 Z1810 34),Z3697,(R u72 Z403 72)⟩,⟨(R Z667 u79 79),Z2200,(R (R Z4103 u39 39) u103 103),(R Z667 u79 79)⟩,⟨Z1063,(R (R u115 Z2642 115) u123 123),Z1063,Z1063⟩,⟨(R u82 Z1322 82),(R u63 (R u59 Z3030 59) 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1470 u31 31) u61 61),Z3327,(R u65 Z116 65)⟩,⟨(R Z510 u66 66),(R (R Z1904 u97 97) u103 103),Z3829,(R Z510 u66 66)⟩,⟨(R u15 Z780 15),(R u124 Z2265 124),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2752 u125 125),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),(R u62 Z1516 62),Z3488,(R u1 Z211 1)⟩,⟨(R Z559 u79 79),(R u72 Z2056 72),Z3924,(R Z559 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2333 48),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u72 Z1214 72),(R (R Z2884 u55 55) u64 64),(R u72 Z1214 72),(R u72 Z1214 72)⟩⟩,⟨⟨Z293,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3615,Z293⟩,⟨Z628,(R u98 Z2145 98),(R (R Z4038 u39 39) u103 103),Z628⟩,⟨(R u18 Z985 18),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1273,(R (R Z2959 u123 123) u125 125),Z1273,Z1273⟩⟩,⟨⟨(R u1 Z408 1),(R u98 Z1827 98),Z3741,(R u1 Z408 1)⟩,⟨Z694,Z2207,(R (R Z4111 u39 39) u103 103),Z694⟩,⟨(R Z1072 u81 81),Z2647,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1341,(R u124 Z3111 124),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1481,Z3339,(R u65 Z127 65)⟩,⟨(R u15 Z518 15),(R u98 Z1932 98),Z3847,(R u15 Z518 15)⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R Z2299 u47 47) u61 61),(R u48 (R u15 Z787 15) 48),(R u48 (R u15 Z787 15) 48)⟩,⟨(R Z1179 u95 95),Z2782,(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),Z1532,Z3498,(R u65 Z232 65)⟩,⟨Z595,Z2091,Z3936,Z595⟩,⟨Z949,(R u62 (R u48 Z2345 48) 62),Z949,Z949⟩,⟨(R u72 Z1224 72),(R Z2909 u128 128),(R u72 Z1224 72),(R u72 Z1224 72)⟩⟩,⟨⟨(R u72 Z329 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3620,(R u72 Z329 72)⟩,⟨Z650,(R u98 Z2157 98),Z4054,Z650⟩,⟨(R u82 Z1012 82),(R u115 Z2623 115),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1282 u81 81),Z2965,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1838 98),Z3762,(R u65 Z437 65)⟩,⟨Z713,(R Z2220 u123 123),Z4128,Z713⟩,⟨(R u82 Z1103 82),(R u115 Z2680 115),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u59 Z1357 59),(R u124 (R (R Z3121 u92 92) u123 123) 124),(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1393 u95 95) u123 123),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u65 Z25 65)⟩,⟨(R u65 Z449 65),(R (R Z1874 u33 33) u39 39),Z3800,(R u65 Z449 65)⟩,⟨Z722,(R u48 Z2236 48),Z722,Z722⟩,⟨(R u82 Z1114 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u72 Z184 72),Z1500,Z3456,(R u72 Z184 72)⟩,⟨Z541,(R u98 Z1948 98),Z3868,Z541⟩,⟨(R u72 Z817 72),(R Z2325 u125 125),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1187,(R u127 (R u115 Z2837 115) 127),Z1187,Z1187⟩⟩,⟨⟨(R u72 Z275 72),(R Z1551 u126 126),Z3553,(R u72 Z275 72)⟩,⟨(R Z614 u92 92),(R Z2112 u97 97),(R (R Z3949 u39 39) u103 103),(R Z614 u92 92)⟩,⟨(R u115 Z961 115),(R (R Z2379 u112 112) u126 126),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1230,(R u59 Z2916 59),Z1230,Z1230⟩⟩,⟨⟨(R u72 Z400 72),(R u115 Z1780 115),Z3641,(R u72 Z400 72)⟩,⟨Z663,(R u59 Z2180 59),Z4069,Z663⟩,⟨Z1053,(R u115 Z2633 115),Z1053,Z1053⟩,⟨(R u18 Z1303 18),(R u124 Z2995 124),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1406,Z3319,(R u1 Z100 1)⟩,⟨Z486,Z1898,Z3823,Z486⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u124 Z2257 124),(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1126,(R Z2747 u125 125),Z1126,Z1126⟩⟩,⟨⟨(R u1 Z200 1),(R u62 Z1510 62),Z3464,(R u1 Z200 1)⟩,⟨Z548,(R u48 Z2025 48),Z3879,Z548⟩,⟨(R u82 Z906 82),Z2329,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1210,(R (R Z2880 u55 55) u64 64),Z1210,Z1210⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z1630 u31 31) u64 64),Z3596,(R u72 Z287 72)⟩,⟨Z618,(R u34 Z2131 34),Z3958,Z618⟩,⟨(R u18 Z972 18),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1262,Z2947,Z1262,Z1262⟩⟩,⟨⟨(R u72 Z404 72),(R u34 Z1811 34),Z3733,(R u72 Z404 72)⟩,⟨(R Z668 u79 79),Z2201,(R (R Z4104 u39 39) u103 103),(R Z668 u79 79)⟩,⟨Z1065,(R (R u115 Z2644 115) u123 123),Z1065,Z1065⟩,⟨(R u82 Z1323 82),(R u63 (R u59 Z3031 59) 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1471 u31 31) u61 61),Z3328,(R u65 Z117 65)⟩,⟨Z512,(R u34 Z1906 34),Z3830,Z512⟩,⟨(R u48 (R u15 Z781 15) 48),(R u124 Z2269 124),(R u48 (R u15 Z781 15) 48),(R u48 (R u15 Z781 15) 48)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2753,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),Z1527,Z3493,(R u65 Z225 65)⟩,⟨(R Z560 u79 79),(R (R Z2058 u103 103) u112 112),Z3925,(R Z560 u79 79)⟩,⟨Z917,(R u62 Z2339 62),Z917,Z917⟩,⟨(R u72 Z1216 72),Z2897,(R u72 Z1216 72),(R u72 Z1216 72)⟩⟩,⟨⟨Z300,(R (R (R Z1655 u92 92) u95 95) u128 128),Z3617,Z300⟩,⟨(R u15 Z631 15),(R u98 Z2148 98),Z4040,(R u15 Z631 15)⟩,⟨(R u82 Z997 82),(R u115 Z2525 115),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1274,(R (R Z2960 u123 123) u125 125),Z1274,Z1274⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1828 98),Z3756,(R u1 Z417 1)⟩,⟨Z695,Z2214,Z4114,Z695⟩,⟨(R Z1074 u81 81),(R (R (R Z2671 u50 50) u51 51) u60 60),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u59 Z1345 59),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1495 u95 95) u125 125),Z3375,(R u65 Z128 65)⟩,⟨(R u15 Z519 15),(R u98 Z1936 98),Z3848,(R u15 Z519 15)⟩,⟨(R u48 Z793 48),(R (R Z2300 u47 47) u61 61),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R Z1180 u95 95),Z2795,(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z1534,Z3536,(R u65 Z237 65)⟩,⟨Z598,Z2093,Z3937,Z598⟩,⟨(R u115 Z950 115),Z2362,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u72 Z1225 72),(R Z2910 u128 128),(R u72 Z1225 72),(R u72 Z1225 72)⟩⟩,⟨⟨(R u72 Z332 72),(R u98 Z1735 98),Z3632,(R u72 Z332 72)⟩,⟨Z651,(R u98 Z2158 98),Z4055,Z651⟩,⟨Z1023,(R u115 Z2624 115),Z1023,Z1023⟩,⟨(R Z1286 u81 81),(R u62 Z2971 62),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1839 98),Z3763,(R u65 Z440 65)⟩,⟨Z718,(R Z2221 u123 123),Z4129,Z718⟩,⟨(R u82 Z1107 82),(R u124 (R u115 Z2681 115) 124),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1381,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z1381,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1395,(R u127 Z3260 127),(R u65 Z28 65)⟩,⟨(R u65 Z450 65),Z1886,Z3801,(R u65 Z450 65)⟩,⟨Z723,(R u48 Z2241 48),Z723,Z723⟩,⟨(R u82 Z1115 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u72 Z185 72),Z1501,Z3458,(R u72 Z185 72)⟩,⟨Z542,(R u98 Z1949 98),Z3873,Z542⟩,⟨(R u72 Z820 72),(R Z2326 u125 125),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1191,(R u127 (R u115 Z2843 115) 127),Z1191,Z1191⟩⟩,⟨⟨(R u72 Z276 72),(R Z1552 u126 126),Z3589,(R u72 Z276 72)⟩,⟨(R Z615 u92 92),(R Z2114 u97 97),Z3950,(R Z615 u92 92)⟩,⟨(R u115 Z962 115),(R u127 Z2420 127),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨Z1235,Z2922,Z1235,Z1235⟩⟩,⟨⟨(R u72 Z401 72),(R u115 Z1792 115),Z3661,(R u72 Z401 72)⟩,⟨Z664,(R u59 Z2186 59),Z4074,Z664⟩,⟨Z1057,(R u115 Z2639 115),Z1057,Z1057⟩,⟨(R u18 Z1306 18),(R u124 Z3007 124),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1447,Z3321,(R u1 Z102 1)⟩,⟨Z497,(R (R Z1900 u97 97) u103 103),Z3826,Z497⟩,⟨Z777,Z2258,Z777,Z777⟩,⟨Z1129,(R Z2748 u125 125),Z1129,Z1129⟩⟩,⟨⟨(R u1 Z205 1),(R u62 Z1513 62),Z3465,(R u1 Z205 1)⟩,⟨Z554,(R u48 Z2028 48),Z3881,Z554⟩,⟨(R u82 Z907 82),(R u48 Z2331 48),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u72 Z1211 72),(R (R Z2881 u55 55) u64 64),(R u72 Z1211 72),(R u72 Z1211 72)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z1631 u31 31) u64 64),Z3613,(R u72 Z288 72)⟩,⟨(R u15 Z621 15),(R u34 Z2132 34),(R (R Z4022 u39 39) u103 103),(R u15 Z621 15)⟩,⟨(R u18 Z974 18),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1265,Z2948,Z1265,Z1265⟩⟩,⟨⟨(R u72 Z405 72),(R u34 Z1813 34),Z3735,(R u72 Z405 72)⟩,⟨(R Z670 u79 79),Z2203,(R (R Z4109 u39 39) u103 103),(R Z670 u79 79)⟩,⟨Z1069,(R (R u115 Z2645 115) u123 123),Z1069,Z1069⟩,⟨(R u82 Z1332 82),(R u63 (R u59 Z3037 59) 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1478,Z3335,(R u65 Z125 65)⟩,⟨(R u15 Z513 15),(R u34 Z1918 34),Z3831,(R u15 Z513 15)⟩,⟨(R u15 Z783 15),(R Z2271 u112 112),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u62 Z2755 62),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1528,Z3495,(R u65 Z226 65)⟩,⟨(R Z564 u79 79),Z2064,(R (R Z3928 u39 39) u103 103),(R Z564 u79 79)⟩,⟨(R (R Z941 u17 17) u51 51),(R u62 (R u48 Z2341 48) 62),(R (R Z941 u17 17) u51 51),(R (R Z941 u17 17) u51 51)⟩,⟨(R u72 Z1222 72),(R Z2906 u128 128),(R u72 Z1222 72),(R u72 Z1222 72)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1656 u95 95) u128 128),Z3618,(R u15 Z314 15)⟩,⟨(R u15 Z633 15),(R u98 Z2151 98),Z4050,(R u15 Z633 15)⟩,⟨(R u82 Z1000 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1277,(R (R Z2961 u123 123) u125 125),Z1277,Z1277⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1836 98),Z3758,(R u1 Z420 1)⟩,⟨Z701,(R Z2217 u123 123),Z4119,Z701⟩,⟨(R u18 Z1081 18),(R u124 (R u115 Z2678 115) 124),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u59 Z1350 59),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1496 u95 95) u125 125),Z3424,(R u65 Z129 65)⟩,⟨(R u15 Z524 15),(R u98 Z1937 98),Z3854,(R u15 Z524 15)⟩,⟨(R u48 Z796 48),Z2313,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R Z1181 u95 95),(R (R Z2804 u114 114) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1538,Z3538,(R u65 Z238 65)⟩,⟨Z600,Z2102,Z3944,Z600⟩,⟨Z951,Z2364,Z951,Z951⟩,⟨Z1226,Z2912,Z1226,Z1226⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1736 98),Z3633,(R (R Z352 u79 79) u103 103)⟩,⟨Z652,(R u98 Z2160 98),Z4061,Z652⟩,⟨Z1038,(R u115 Z2626 115),Z1038,Z1038⟩,⟨(R u18 Z1290 18),(R u62 Z2972 62),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1841 98),Z3764,(R u65 Z443 65)⟩,⟨Z719,(R Z2222 u123 123),Z719,Z719⟩,⟨(R u82 Z1108 82),(R u124 (R u115 Z2682 115) 124),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568555 ok2568555)
