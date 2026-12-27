import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1982531) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884532266470469812234) (lf 50033618214931) (lf 3424537)) (node (lf 25840603750411) (lf 8855234388183685070992) (lf 14832853203) (lf 3211609)) (node (lf 47830836387863) (lf 1441187618913452080) (lf 136905372803303) (lf 9664503824)) (node (lf 87971601793166) (lf 58829979639883) (lf 139104933028021) (lf 14630469667))) (node (node (node (lf 1171591) (lf 119861129461846) (lf 1171591) (lf 1171591)) (lf 15906218155) (lf 14832804051) (lf 3260709)) (node (lf 113810124955787) (lf 1548469) (lf 121510733389981) (lf 3342691)) (node (lf 17044376608787) (lf 1728707) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 2214797329) (lf 5436448781) (lf 136905641238745) (lf 126455514972206))) (node (node (node (lf 2885902347) (lf 138553095848026) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 12617969311018801217558) (lf 3506491)) (node (lf 114908697043081) (lf 1548475) (lf 1585317652275527712) (lf 3482023)) (node (lf 120407194837147) (lf 56630151028807) (lf 132507057873069) (lf 113260167282716)) (node (lf 352291) (lf 1504246261309063182) (lf 1135040162709586106) (lf 131953878499386))) (node (node (node (lf 95117487743115) (lf 136354877866086) (lf 95117487743115) (lf 95117487743115)) (lf 97318524526737) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 5570256915) (lf 106115557187757) (lf 7047274595) (lf 3416479)) (node (lf 103914386186389) (lf 4899528713) (lf 132506990543024) (lf 113260301500446)) (node (lf 1892487) (lf 62127843434513) (lf 3293443) (lf 138551351017536)))) (node (node (node (node (lf 1204363) (lf 16912449603) (lf 1204363) (lf 1204363)) (lf 102816082649227) (lf 118211795902611) (lf 3391773)) (node (lf 43433863536647) (lf 1482899) (lf 1810525) (lf 3473755)) (node (lf 1253401) (lf 106115489988768) (lf 136904835915945) (lf 131951059927056)) (node (lf 10738720910) (lf 120410416455883) (lf 991335) (lf 1982499))) (node (node (node (lf 84122371432583) (lf 128657222615126) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 16443449557) (lf 3195179)) (node (lf 113811198697607) (lf 35737953542169) (lf 995415378645057692) (lf 3359083)) (node (lf 32437673615379) (lf 11953940565911115726914) (lf 1941613) (lf 15369175064)) (node (lf 88521357631633) (lf 14832738507) (lf 136905574121688) (lf 136351119769646))) (node (node (node (lf 11476770955) (lf 15705350250) (lf 11476770955) (lf 11476770955)) (lf 26941189333009) (lf 14497276102) (lf 3375425)) (node (lf 6493974569610265067656) (lf 35738222026805) (lf 1089997568963535042) (lf 3342709)) (node (lf 120407194820747) (lf 118211393167559) (lf 9298240007368016167084) (lf 126454307012636)) (node (lf 1417385) (lf 114912858267791) (lf 1711436585663037500) (lf 12885450816))) (node (node (node (lf 112711552835723) (lf 136355146301546) (lf 112711552835723) (lf 112711552835723)) (lf 132503030849705) (lf 119311441666201) (lf 3195211)) (node (lf 14161240211) (lf 139101174472885) (lf 15638257891) (lf 83572547584016)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 2007283) (lf 15369224222)) (node (lf 3825541129) (lf 132505178595533) (lf 3482023) (lf 14362894422)))) (node (node (node (node (lf 1105927) (lf 13825253454) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 8929206032956583854226) (lf 3408159)) (node (lf 113809185431691) (lf 1990803) (lf 6241869853) (lf 3375457)) (node (lf 84628054252200188107194376) (lf 12953452704) (lf 9150634525732254580904) (lf 85772107743256)) (node (lf 2214846493) (lf 120410416439435) (lf 2039929) (lf 105564793733166))) (node (node (node (lf 900812294652502150) (lf 138552827412566) (lf 900812294652502150) (lf 900812294652502150)) (lf 1433647) (lf 16443416725) (lf 3457327)) (node (lf 7600842271574514024582) (lf 66524816023577) (lf 6241853521) (lf 3539307)) (node (lf 50031738740763) (lf 1679561) (lf 68726792478765) (lf 16241590296)) (node (lf 106113677910161) (lf 15906513101) (lf 2072795) (lf 13087752250))) (node (node (node (lf 13624270987) (lf 1982693) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 5973401673) (lf 3506497)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 860261) (lf 3277175)) (node (lf 8043618172539944263818) (lf 118211393151111) (lf 1657386792527921232) (lf 136349911810076)) (node (lf 1876141) (lf 114363102478478) (lf 16980484285) (lf 119859653066816))) (node (node (node (lf 112711552966797) (lf 138554572243056) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766673) (lf 1117012018962530504) (lf 3490127)) (node (lf 86321931657363) (lf 139100905971869) (lf 66528037642343) (lf 95667175669776)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 2007157) (lf 16241639454)) (node (lf 1384585) (lf 132505178595473) (lf 3178761) (lf 1597541)))) (node (node (node (node (lf 4764917767) (lf 131955220676686) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 7852466261) (lf 3522847)) (node (lf 96217938927759) (lf 3825639445) (lf 8389369933) (lf 3514795)) (node (lf 118757994471572) (lf 680003) (lf 59930564976683) (lf 102264782405656)) (node (lf 2214830105) (lf 1679437) (lf 8121032793) (lf 117659421818926))) (node (node (node (lf 2885787659) (lf 128657491050586) (lf 2885787659) (lf 2885787659)) (lf 166029410254862) (lf 5973401623) (lf 3211577)) (node (lf 82209907429036952849055752) (lf 172627352576042) (lf 1585317652275527712) (lf 3285391)) (node (lf 85232590957988797898440714) (lf 1876173) (lf 110016824868412175078228012) (lf 95667980976156)) (node (lf 106113677861009) (lf 15906480269) (lf 1990843) (lf 12483076154))) (node (node (node (lf 7453250302387237781643) (lf 16913309820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 5973385241) (lf 3195205)) (node (lf 1812111379) (lf 68723839311917) (lf 1908965) (lf 3187075)) (node (lf 51131384569883) (lf 8486430125394151096454) (lf 132507057856689) (lf 102265185058846)) (node (lf 1384583) (lf 5436465229) (lf 3187075) (lf 128655746220096))) (node (node (lf 43431850270727) (lf 132504104607913) (lf 1558296054712647754) (lf 3293523)) (node (lf 954862087250813074) (lf 9298023808194401632412) (lf 66528037642281) (lf 13087408144)) (node (lf 1288047087694594062) (lf 15638012041) (lf 139104933028083) (lf 12482723875)) (node (lf 1400875) (lf 941365585509941392) (lf 3457297) (lf 15704342595))))) (node (node (node (node (node (lf 1138823) (lf 1982659) (lf 1138823) (lf 1138823)) (lf 102816082665643) (lf 12470386349580669698066) (lf 3522841)) (node (lf 43432789794827) (lf 8855301943827497320592) (lf 14698569931) (lf 3277145)) (node (lf 47830836371475) (lf 1441187618913452064) (lf 132506789404873) (lf 15369109520)) (node (lf 87971601793166) (lf 99739700883462732043010058) (lf 136905641074869) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 14362124374) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 16443416787) (lf 3309861)) (node (lf 113811198697611) (lf 1482901) (lf 139103053717661) (lf 3359079)) (node (lf 32437673631771) (lf 1859779) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 4362346521) (lf 7315628109) (lf 136905574121688) (lf 128654538260526))) (node (node (node (lf 5033385995) (lf 15435874405) (lf 5033385995) (lf 5033385995)) (lf 35737416622125) (lf 119311441748167) (lf 3522875)) (node (lf 114910844559501) (lf 12685107355) (lf 1859683) (lf 3506545)) (node (lf 102815008776339) (lf 56630151012359) (lf 139104396091597) (lf 117658213859356)) (node (lf 811043) (lf 1504246261309030414) (lf 2072701) (lf 16241868858))) (node (node (node (lf 112709673787531) (lf 138553901154406) (lf 112709673787531) (lf 112709673787531)) (lf 132503030849709) (lf 136903762043093) (lf 3260743)) (node (lf 10403094675) (lf 106115557187741) (lf 7047274567) (lf 3506557)) (node (lf 103914654638221) (lf 5973352521) (lf 132506722107568) (lf 117658348077086)) (node (lf 126455515512966) (lf 7583965261) (lf 3326211) (lf 13825065027)))) (node (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (lf 129204361715851) (lf 133605361377491) (lf 3490077)) (node (lf 43433863667727) (lf 1990837) (lf 6241869909) (lf 3490139)) (node (lf 31337759301641) (lf 12953551024) (lf 136905372803273) (lf 16241524752)) (node (lf 10671571086) (lf 129206509478091) (lf 991319) (lf 16643981347))) (node (node (node (lf 92919001391241) (lf 131955757547606) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 14564368533) (lf 3359023)) (node (lf 113811198828687) (lf 66524816023605) (lf 1135028616763703452) (lf 3391851)) (node (lf 50029859659795) (lf 1646787) (lf 68727060930667) (lf 126454038577176)) (node (lf 106113677910173) (lf 15906480331) (lf 16712007896) (lf 138550143057966))) (node (node (node (lf 13624254603) (lf 16107044965) (lf 13624254603) (lf 13624254603)) (lf 62125695688745) (lf 14430126278) (lf 3408193)) (node (lf 7674566190327676371080) (lf 35738222026797) (lf 1089999767986790594) (lf 3162487)) (node (lf 120409073901723) (lf 127007486189767) (lf 8855504637150434525356) (lf 128653330300956)) (node (lf 1482921) (lf 113813078204559) (lf 1711436585662906428) (lf 13087801408))) (node (node (node (lf 95118293082253) (lf 138554169589866) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 136903762043033) (lf 3359055)) (node (lf 1728659) (lf 106115557073053) (lf 15638257863) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 16443662547) (lf 126454441230366)) (node (lf 7046897705) (lf 114912858316945) (lf 3514795) (lf 14630469699)))) (node (node (node (node (lf 1543577607) (lf 15369617486) (lf 1543577607) (lf 1543577607)) (lf 7315234859) (lf 1744981) (lf 3440927)) (node (lf 87420906365063) (lf 133053390684306) (lf 68725718605853) (lf 3408225)) (node (lf 119307280490633) (lf 1597507) (lf 9150666052578913616040) (lf 86871619387416)) (node (lf 2214846489) (lf 129206509461643) (lf 8121131113) (lf 11677491246))) (node (node (node (lf 1138699) (lf 14630559834) (lf 1138699) (lf 1138699)) (lf 166029477404714) (lf 1761367) (lf 3506479)) (node (lf 1187857) (lf 11511308765289616048152) (lf 6241787937) (lf 3244397)) (node (lf 50031738707987) (lf 1745097) (lf 68727060930637) (lf 136349643374616)) (node (lf 88521223381137) (lf 14027432077) (lf 2072763) (lf 113262180548666))) (node (node (node (lf 11476885643) (lf 16643981413) (lf 11476885643) (lf 11476885643)) (lf 35737416605713) (lf 8120901719) (lf 3522881)) (node (lf 7674638256168252833928) (lf 68723570860077) (lf 893029) (lf 3309943)) (node (lf 8043618171440365453450) (lf 127007486173319) (lf 1657386792527921200) (lf 138548935098396)) (node (lf 1876149) (lf 114363102445710) (lf 139104664527037) (lf 12885729344))) (node (node (node (lf 918828891648401546) (lf 16644980856) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607917) (lf 977398781112287384) (lf 3539279)) (node (lf 99516339658901) (lf 139100905906333) (lf 62129454243913) (lf 102264245534736)) (node (lf 1302559) (lf 15638077641) (lf 68727597867093) (lf 136350046027806)) (node (lf 1908905) (lf 132505178579089) (lf 3211529) (lf 1876163)))) (node (node (node (node (lf 9597689991) (lf 16242032718) (lf 9597689991) (lf 9597689991)) (lf 7315234829) (lf 5973385237) (lf 3178789)) (node (lf 113810124972175) (lf 7852204085) (lf 6241755165) (lf 3539297)) (node (lf 118757524668552) (lf 811075) (lf 58830516477995) (lf 105563317338136)) (node (lf 35736342732817) (lf 6241755211) (lf 8121032761) (lf 119858445107246))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 11879702671) (lf 5839151175) (lf 3359035)) (node (lf 114908697059465) (lf 172627352576026) (lf 193520221224992) (lf 3375473)) (node (lf 87421711769747) (lf 1876181) (lf 110016824881924623227781164) (lf 102265050841116)) (node (lf 725166411895472272) (lf 8707854109071898132620) (lf 1925339) (lf 15369453626))) (node (node (node (lf 1155085) (lf 128658296356966) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 8120901705) (lf 3260741)) (node (lf 5570207763) (lf 68723839311901) (lf 1941733) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 8486466154191170060422) (lf 132506789224625) (lf 105563719991326)) (node (lf 1892521) (lf 5436465225) (lf 3195139) (lf 131954281152576))) (node (node (lf 25840603766799) (lf 132503030800529) (lf 1558296054712647706) (lf 3342675)) (node (lf 954862087519248530) (lf 9298010295745849426076) (lf 62129453998121) (lf 113259361976336)) (node (lf 1288047087694561294) (lf 1663051) (lf 136905641320661) (lf 12885426211)) (node (lf 58827026571307) (lf 1080978823225868432) (lf 3522833) (lf 15705071722))))) (node (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (lf 96218878664843) (lf 120410953392339) (lf 3244315)) (node (lf 25840603750407) (lf 8855301943827497287824) (lf 14698569883) (lf 3359067)) (node (lf 47830836371463) (lf 1441187618913386528) (lf 132506789404841) (lf 126453501706256)) (node (lf 10738720922) (lf 99740291179273090748661770) (lf 9150688575524852891828) (lf 15704342563))) (node (node (node (lf 1630343) (lf 15369683030) (lf 1630343) (lf 1630343)) (lf 11879686285) (lf 14295916693) (lf 3326245)) (node (lf 96217938911367) (lf 2007221) (lf 139103053652125) (lf 3309929)) (node (lf 50029859676187) (lf 630857) (lf 15772442827) (lf 119856968712216)) (node (lf 4362346513) (lf 7315496973) (lf 16712106216) (lf 131953073193006))) (node (node (node (lf 9597722763) (lf 15436914790) (lf 9597722763) (lf 9597722763)) (lf 26941189365777) (lf 118761685926086) (lf 3277117)) (node (lf 114910844559497) (lf 1532059) (lf 13060754226330580041762) (lf 3539313)) (node (lf 120407194820755) (lf 98530627489893313900199942) (lf 139104396091565) (lf 119857237147676)) (node (lf 434221) (lf 1504245711217672206) (lf 68726792364093) (lf 136351925076026))) (node (node (node (lf 95118293049483) (lf 131957099724906) (lf 95118293049483) (lf 95118293049483)) (lf 106114751783081) (lf 119311441764505) (lf 3342663)) (node (lf 1220755) (lf 139100906021037) (lf 6913024071) (lf 3539325)) (node (lf 121508719763613) (lf 7047159881) (lf 16443662563) (lf 119857371365406)) (node (lf 1384489) (lf 7583965257) (lf 3350935) (lf 13826023502)))) (node (node (node (node (lf 1597587) (lf 117661569302606) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 120410953375891) (lf 3522845)) (node (lf 87420906365067) (lf 1532051) (lf 6241869901) (lf 3539291)) (node (lf 84628054144109948558278664) (lf 12953551008) (lf 136905372803241) (lf 136349106503696)) (node (lf 1318945) (lf 113813212455051) (lf 843863) (lf 16912449571))) (node (node (node (lf 110511187435657) (lf 16242098262) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 16443482325) (lf 3408175)) (node (lf 6420178585566483398790) (lf 35737953443865) (lf 1135028616763637916) (lf 3457387)) (node (lf 32437673615371) (lf 1679555) (lf 62129722712109) (lf 128653061865496)) (node (lf 88521357598865) (lf 13758980237) (lf 2072819) (lf 105565599039546))) (node (node (node (lf 10403045515) (lf 16108003440) (lf 10403045515) (lf 10403045515)) (lf 35737416622097) (lf 1777753) (lf 3440961)) (node (lf 7674638247921714299016) (lf 35738222026781) (lf 1876069) (lf 3211639)) (node (lf 6862900449933387776138) (lf 127008023060679) (lf 9298226494919463764140) (lf 131951865233436)) (node (lf 1876137) (lf 114363102478534) (lf 1711436585126035516) (lf 113262583201856))) (node (node (node (lf 112710479126669) (lf 16242311280) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 136903762026649) (lf 3408207)) (node (lf 46730922074131) (lf 139101174472877) (lf 127558852821190) (lf 86871082516496)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 16309313747) (lf 128653464518686)) (node (lf 7046766601) (lf 132505178595529) (lf 3547567) (lf 14631329882)))) (node (node (node (node (lf 1543626759) (lf 126457662455886) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 5973385299) (lf 3473695)) (node (lf 96216999387271) (lf 1482805) (lf 8389369941) (lf 3473761)) (node (lf 87971199090824) (lf 581699) (lf 1925227) (lf 10200834072)) (node (lf 2214846481) (lf 8043708269824413548682) (lf 8121131097) (lf 13087653934))) (node (node (node (lf 1006739467) (lf 15369715802) (lf 1006739467) (lf 1006739467)) (lf 1360113478899417102) (lf 5973401683) (lf 3522863)) (node (lf 82209907429036952849072140) (lf 1531963) (lf 5973352481) (lf 3309933)) (node (lf 50031738707979) (lf 1876169) (lf 68726792233005) (lf 138548666662936)) (node (lf 106113677893785) (lf 15906611405) (lf 1990891) (lf 117660227125306))) (node (node (node (lf 13624369291) (lf 16644874360) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 5973401625) (lf 3547567)) (node (lf 1204243) (lf 68723570860061) (lf 958565) (lf 3424633)) (node (lf 8043618172539877081226) (lf 127008023044231) (lf 1657386792527724592) (lf 10603487262)) (node (lf 125356406571176) (lf 113813011087502) (lf 1139544861982818492) (lf 15369502784))) (node (node (node (lf 1171471) (lf 16913416316) (lf 1171471) (lf 1171471)) (lf 132503030833297) (lf 1117012018828214424) (lf 3162451)) (node (lf 117108525703317) (lf 9298023808194401697964) (lf 62129454243881) (lf 105562780467216)) (node (lf 17044242358287) (lf 14027399305) (lf 68727597867061) (lf 138549069316126)) (node (lf 15637815465) (lf 132505178546321) (lf 3293449) (lf 15435874371)))) (node (node (node (node (lf 1122439) (lf 136353267253326) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 7852433429) (lf 3195173)) (node (lf 113811198713999) (lf 4094074901) (lf 8389369885) (lf 3195235)) (node (lf 118757994471560) (lf 1630403) (lf 1630362445917470794) (lf 10201096216)) (node (lf 2214830097) (lf 7315497035) (lf 8120901689) (lf 11677769774))) (node (node (node (lf 2885804043) (lf 16242131034) (lf 2885804043) (lf 2885804043)) (lf 11745452175) (lf 5839151127) (lf 3391803)) (node (lf 114909770817679) (lf 1414163272302936090) (lf 193520221159456) (lf 3408241)) (node (lf 87421711769739) (lf 1026937276964864194) (lf 139104396091627) (lf 105563585773596)) (node (lf 864779649745617040) (lf 1695823) (lf 1925307) (lf 126456320278586))) (node (node (node (lf 9887797121270329483274) (lf 131956831289446) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 91882494582086001678942224) (lf 5973286937) (lf 3293509)) (node (lf 1812127763) (lf 95509714816837451367415836) (lf 2007269) (lf 3375485)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 132506990739664) (lf 10603749406)) (node (lf 1433735) (lf 7583965263) (lf 3227907) (lf 16241918016))) (node (node (lf 43432789811215) (lf 132504104607889) (lf 1558296054712582170) (lf 3359063)) (node (lf 17044108140563) (lf 1581121) (lf 108807456308923179341512744) (lf 117657408552976)) (node (lf 1288046537603203086) (lf 58829174317131) (lf 136905641320629) (lf 13825064995)) (node (lf 58827831894059) (lf 1728595) (lf 3277079) (lf 16107044931))))) (node (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 133605092925651) (lf 3277083)) (node (lf 43432789794823) (lf 1532085) (lf 990912328639266970) (lf 3391835)) (node (lf 10256777027746147745798) (lf 1441187618644951072) (lf 136904835915977) (lf 128652524994576)) (node (lf 87971601793166) (lf 99740291233316286277107722) (lf 9298262528114529304756) (lf 16107044899))) (node (node (node (lf 9740205152083120300038) (lf 126458199326806) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15906250925) (lf 14832836821) (lf 3162411)) (node (lf 113810124955783) (lf 16443220149) (lf 1135028616763703500) (lf 3342697)) (node (lf 50031738724379) (lf 696393) (lf 1062978719843958954) (lf 10201374744)) (node (lf 88521357631641) (lf 14027432139) (lf 16712106200) (lf 16241770542))) (node (node (node (lf 10403029131) (lf 15704342629) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 14497276114) (lf 3350935)) (node (lf 114910844690577) (lf 1548349) (lf 133606435250403) (lf 3309941)) (node (lf 102815008776331) (lf 98531217821732469624815622) (lf 132507057627309) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 114912858300559) (lf 1711436585663037532) (lf 138550948364346))) (node (node (node (lf 112710479093899) (lf 16242262122) (lf 112710479093899) (lf 112710479093899)) (lf 97318524493969) (lf 136903762043081) (lf 3162443)) (node (lf 1269907) (lf 106115557138589) (lf 1612345848116297798) (lf 3383707)) (node (lf 6936696433977169445004) (lf 7047028745) (lf 16443662547) (lf 10604027934)) (node (lf 3825606697) (lf 7583965201) (lf 3416479) (lf 14362001475)))) (node (node (node (node (lf 106662426919046) (lf 119860592590926) (lf 106662426919046) (lf 106662426919046)) (lf 3288703019) (lf 133605092909203) (lf 3359007)) (node (lf 96216999387275) (lf 1990843) (lf 8389369947) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 106115489988768) (lf 8855486620552901755048) (lf 138548129792016)) (node (lf 18144022470673) (lf 129207314800843) (lf 205616728293462) (lf 102266258800686))) (node (node (node (lf 900812294115631238) (lf 136353804124246) (lf 900812294115631238) (lf 900812294115631238)) (lf 8707709976289488486540) (lf 14832803989) (lf 3440943)) (node (lf 7600842263877932630150) (lf 66524816023593) (lf 1135028616360984732) (lf 3506539)) (node (lf 50029859659787) (lf 1745091) (lf 68726792478797) (lf 131951596797976)) (node (lf 106113677910169) (lf 14832771277) (lf 2072811) (lf 12482797626))) (node (node (node (lf 11476787339) (lf 1982565) (lf 11476787339) (lf 11476787339)) (lf 62126769446959) (lf 5973401685) (lf 3473729)) (node (lf 7674638256168252850316) (lf 68723839311931) (lf 827491) (lf 3252619)) (node (lf 8043618172539944263826) (lf 127008023109831) (lf 1974385) (lf 16241623068)) (node (lf 1482925) (lf 936862535504150670) (lf 16980549821) (lf 117660629778496))) (node (node (node (lf 112711552868493) (lf 136355548954736) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849681) (lf 136903761928345) (lf 3457359)) (node (lf 46732801155093) (lf 139101174472861) (lf 1908841) (lf 9663963152)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 1990867) (lf 131951999451166)) (node (lf 1450153) (lf 114912858284177) (lf 3383707) (lf 1876035)))) (node (node (node (node (lf 4764852231) (lf 128656685744206) (lf 4764852231) (lf 4764852231)) (lf 4094009357) (lf 7852433491) (lf 3490079)) (node (lf 113809185431687) (lf 4094107701) (lf 6241820701) (lf 3490145)) (node (lf 972865490711117960) (lf 614467) (lf 59930565173291) (lf 95667712540696)) (node (lf 4362346527) (lf 8634058123378647646346) (lf 8121131065) (lf 113261375242286))) (node (node (node (lf 1812045835) (lf 126458467762266) (lf 1812045835) (lf 1812045835)) (lf 166029477404686) (lf 5973401671) (lf 3211569)) (node (lf 82209907429036952849072136) (lf 33539064422427) (lf 193520221225040) (lf 3342701)) (node (lf 85231410240267290920763402) (lf 1745101) (lf 110016382146554406048989228) (lf 86871887822876)) (node (lf 106113677893777) (lf 14832738445) (lf 1990875) (lf 119859250413626))) (node (node (node (lf 13624500363) (lf 16912449637) (lf 13624500363) (lf 13624500363)) (lf 35737416572945) (lf 8120901717) (lf 3178821)) (node (lf 1543675923) (lf 68723839311925) (lf 1876195) (lf 3449251)) (node (lf 1286173) (lf 7896134315035445444742) (lf 1657386792259289136) (lf 95668115193886)) (node (lf 1433769) (lf 1712209) (lf 3162371) (lf 126456722931776))) (node (node (node (lf 43431850270731) (lf 138555109113976) (lf 43431850270731) (lf 43431850270731)) (lf 106114751733905) (lf 1794139) (lf 3277139)) (node (lf 117110136316053) (lf 9298023808194401697948) (lf 66528037642313) (lf 9664225296)) (node (lf 1288047087694594070) (lf 15638143177) (lf 13724918087123332661300) (lf 11677319203)) (node (lf 15637749897) (lf 1080978823360118984) (lf 3244301) (lf 15436636262)))) (node (node (node (node (lf 13355786375) (lf 138552290541646) (lf 13355786375) (lf 13355786375)) (lf 11611234445) (lf 14564368595) (lf 3227941)) (node (lf 96217938911371) (lf 7852236853) (lf 121510733455517) (lf 3309923)) (node (lf 1269787) (lf 1663171) (lf 1630362445917470762) (lf 13087473688)) (node (lf 4362346525) (lf 7315529805) (lf 13872496542763149099064) (lf 15369355310))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 96768768688270) (lf 5839052823) (lf 3473723)) (node (lf 97316510998665) (lf 172627285327898) (lf 193519952724000) (lf 3457393)) (node (lf 102815008792731) (lf 1630279) (lf 132507057873101) (lf 13087506460)) (node (lf 864779649611399312) (lf 1504246261309063238) (lf 1794235) (lf 128655343566906))) (node (node (node (lf 86321394720907) (lf 16242229350) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783085) (lf 8120901657) (lf 3342661)) (node (lf 5570224147) (lf 106115557187765) (lf 1892455) (lf 3391869)) (node (lf 121506840682651) (lf 5973286983) (lf 132506990739632) (lf 13087522846)) (node (lf 1892527) (lf 5436465169) (lf 3260675) (lf 136352327729216))) (node (node (lf 43433863553039) (lf 7084346957107568115856) (lf 1558295504352788506) (lf 3178841)) (node (lf 17044108140551) (lf 35738222010417) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 88521357615247) (lf 58829979623499) (lf 139104933028053) (lf 14362001443)) (node (lf 58827026554891) (lf 50033618231379) (lf 3375385) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e4229cc4d30a71 0x1bd243cc25104b6 0x21e643c86f1049e 0xcf243dc3dd077d) (w 0xda41e8487d86e2 0x1b9c351487f87aa 0x183e373860e8d47 0x117c39548818c92)) (q (w 0x221637386489107 0x1cba443c8810609 0x5da444c86f08be 0x1f140cb888b8262) (w 0xf42446c83f0ee6 0x17b4329488f87d6 0x220e44188608ca7 0x11d236ac6d70da9))) (q (q (w 0x11a419e489186e2 0x2256373862a9127 0x1a4244bc197097d 0x226e0bd88998c1e) (w 0x1a4431dc6e70c75 0x21741f38704913b 0x1dbc1f386ec913f 0x18ae442862a9143)) (q (w 0x21f2289c1f30a25 0x22961e988a3874e 0xcf2453c6e70d75 0x18621f7c3eb07de) (w 0x225435d46198bda 0x22ae12783069153 0x22b641d84910e99 0x22be31886c10c29)))) (q (q (q (w 0x22c61f381a1097d 0x22ce2c4858b104d 0x22cc430858d105d 0x22d609881789167) (w 0x162c3cc48b7832e 0xf5245dc7a91173 0x7f411a48a5914a 0xdb42758510917b)) (q (w 0xfa41c683cc917f 0x15d416885c89183 0x158c1d8855e9187 0x92c27c8552918b) (w 0x232600e8030918f 0x232e1b483710891 0x2336012834d03c5 0x1922467c8af02f1))) (q (q (w 0xc0c15c88d18c76 0x157a469c197059e 0x77c3eb48d58a02 0x11ac2d548d78f22) (w 0x1b7c370869291b3 0x23760c2875691b7 0x1a5a46fc7e9001d 0x238e32888e18d32)) (q (w 0x1b0433748e5897a 0x19c634c86708cdf 0x226425e48e78c66 0x1b7c370864a91d3) (w 0x23b6373868491d7 0x17ac32048ef8d22 0x23ce370863c91e3 0x23c434548f58c22))))) (q (q (q (q (w 0x23de3f6800e91e3 0x3a47cc8e50609 0x1f2c00748fb9016 0x23fe3d8800e91fb) (w 0x197a480c22305f5 0x240e31283290bca 0x224a482c34f0799 0x17a4318489388ca)) (q (w 0x193c483c2370c63 0x544004814e9213 0x2c006814c829f 0x546373867c829b) (w 0x19f6418858b10ed 0x242e2ab85ed0d89 0x8dc486c5ed0c69 0x1b7e37086de921f))) (q (q (w 0x169a2f5c5eb0c2d 0x7cc0ea461788d6 0x244e05081869223 0x75248ac0ab047d) (w 0x195c1944917904a 0x216642c81d49233 0x246e3da858b0f89 0x24763b1858b0ee5)) (q (w 0x17960e385e50c49 0xa6619482990cbe 0x612312c09f030d 0x15f4488491f8286) (w 0x24462d385ab09ba 0x1a42490c1af0229 0x249611b8923912a 0x111a493c8e30609)))) (q (q (q (w 0x27c0c54929881a 0xc74190844a9257 0x24be055818a925b 0x1302498c26d0615) (w 0x2424182493391b6 0x24de373866a926b 0x24ee1e189398d22 0xf4a49ec6e10d0d)) (q (w 0x19bc30a493f869e 0x209a4a1c3c31283 0xc3a413c82b0a02 0x250c0bd494584e6) (w 0xf3402880ac928f 0xc741ad494987a6 0xb3c16687529297 0x1ef41668748929b))) (q (q (w 0x1d3c16687c2929f 0x254e2dc877092a3 0x3a4aac5b50fb9 0x24b400749578f2a) (w 0x256e3f2800e92b3 0x8fa07dc2a301f5 0x257e051895d8412 0x258611b88af02f5)) (q (w 0x258e25282f302dd 0x111a4b2c5470ab9 0x259e23284098812 0x15842af83730a21) (w 0xa942b4829292d3 0x25b62c6882c92d7 0x1ef43b581230e91 0x136426e85a492df)))))) (q (q (q (q (q (w 0xdc41bb856292e3 0x25d61d383fa92e7 0x25de1e983d506e2 0x1ea24bcc5e90d7d) (w 0xfea4bdc79908a6 0x1aa24bec333066e 0xd4c1e946e78dce 0xb540fe82bc86a7)) (q (w 0x2606484830692ff 0xc0a4c1c1a70309 0x4ec0c2498591d6 0x262626d854c930f) (w 0x186c4c5c6d90bad 0x15824c6c1c70002 0x7f411c498f8482 0x8d431583049323))) (q (q (w 0x17642eb80009327 0x17661b4894a8baf 0x1af2354c6a90a41 0x17bc35449958dbe) (w 0x265e31882328d53 0x17661ea85d907a1 0x18f44ccc6e10c59 0x234646882bc9337)) (q (w 0x9e44cec2fb0615 0x26860e481cb133f 0x268e3e281fd0f51 0x190a4d2c3ed0679) (w 0x135c26445ed8bda 0x190e31d86dc8993 0xf524d3c0a70311 0x229c335438f871e)))) (q (q (q (w 0x1afc2f4864e8cd7 0x1afe21485848bd3 0x18fc453c6c10d59 0x874111823e9353) (w 0x26b60fe85209357 0x26a629089a90579 0xaf24d7c6e10d55 0x179e2f382c70c7a)) (q (w 0x157231ec5ed0571 0x22a411a49b18a06 0x1aae4cc86aa9153 0x19d632b86d90ce9) (w 0x195c333c6d90ccd 0x1c221c1c3290706 0x93c4ccc7a5049a 0x21e44cc49b38462))) (q (q (w 0x26d629585cc9333 0x26de3e885b70fb9 0x62a4dcc3490891 0x14ac2aa4485890a) (w 0x26f61a783d49377 0x1cf24dfc04d07a1 0x9422549c185aa 0x2716213833c9387)) (q (w 0xf3a4e3c0ab07a1 0x8fa4e4c021004a 0x16b43ee49cb80a6 0x273e1a8844a939b) (w 0x1f824e8c1fd0f59 0x72414149cd939a 0x15c42d14283850a 0x13bc2d5428589de))))) (q (q (q (q (w 0x275605583d493a7 0x3a31ac90b0c69 0x1b742e6490b8e3e 0x262c32b45ef8bde) (w 0x61a32bc3290002 0x13bc2d2498b811a 0x240e48181c693af 0x276641081270e85)) (q (w 0x12b2493c9270975 0x12fa255c4ab066e 0x1a6436144ad87ce 0x2776449844893b7) (w 0x5dc4efc8990975 0x278e080817693c3 0xaf24f2c6e10c21 0xb6c18148f591ea))) (q (q (w 0x15361da854c93cf 0x17be23c85ef0d09 0xf741e08939096d 0x27ae295851c93d3) (w 0x27b600f836f0061 0xc324f7c5010ac5 0x279434349f1836a 0x10041ff86568d0f)) (q (w 0xe04092847c87ff 0x1574113854c8803 0x1b04344454d8ac6 0x1ab629184790d5a) (w 0x27962dd85b50821 0x5e44f9c899097d 0x27de03e83df13eb 0x112a4fcc12302ed)))) (q (q (q (w 0x123c23e49fb869e 0xf4c010894893fb 0x26fe02a89be93ff 0x280623d88ef0975) (w 0x1a5a501c1ad0311 0xf942a8469793b6 0x5040c349db89e6 0x2340d68180940b)) (q (w 0x12fc49c83be940f 0x282e4f981769413 0x12fa506c3dd0aa1 0x117c25d4a0f87b6) (w 0x284e13b83109423 0x27c250ac2ef0619 0x3dc08d4a1785c6 0x197e32f832881ef))) (q (q (w 0xc0c50cc8eb0b99 0x12f250dc2cf0346 0xf443488a1d87ae 0x288644c8176943f) (w 0x288e34d865313cd 0xaea512c3d70799 0x1a5c25b4a2785aa 0x27241ad4a298aa2)) (q (w 0x22640bc435b879a 0x28b61ee85549457 0x171a517c8ef0979 0x1654518c551132a) (w 0x941ab4a338b32 0x144c276435789da 0x28d628085a28a27 0xd6a51bc02107a5))))))) (q (q (q (q (q (q (w 0xafa51cc3d706f6 0x16b43d54a3b8262 0x28fe0f9850e947b 0x11f2520c5710b95) (w 0x19741944a438262 0x4ec049800e8cbb 0x1ce4378813d0312 0x67c0d288dd0eae)) (q (w 0x29163ca818d032e 0xf04523c9390979 0x19d41944a4980fa 0x292e23685a68ceb) (w 0x1a12345c6990d15 0x288c25d4685910a 0x288e280855c910b 0x5e2526c04d0311))) (q (q (w 0xcfc1e14a4f80fa 0x1f44a1817894a3 0x132619184c89287 0x3ea464c1f11191) (w 0x13742c240fb81ca 0x161e26e85868b0b 0xe52208c3210821 0x136445f4395863e)) (q (w 0xd6618e8358917f 0x152a1cbc31f072d 0xc7c451454b89b6 0x143e26c850e9147) (w 0x14422a4c4db0a91 0xbf44cc451189b2 0x1afe26e86be9333 0x13f24f2c32113c9)))) (q (q (q (w 0xc541a344fd89a2 0xe1e18b8386868f 0x8021c2c3170709 0x134427f42018382) (w 0x15de26a857689ff 0x14da29dc4d30a75 0xc64201453789a6 0xc5618a83448807)) (q (w 0x258a0e1c1c30989 0xc641ff407180e2 0xffe2f08000868b 0x2262c5e30001) (w 0x177400045db8bb6 0x62ef80008bbb 0x71a2efc61b038d 0x187c0e345e18c3a))) (q (q (w 0x186e31081c68bc7 0xca20e3c623038d 0x196c194461d8cb2 0x187e368858e8653) (w 0x163a310c6cd0b1d 0x1b2c2c746238da6 0x182637086088b1f 0x17e2300c6d70c01)) (q (w 0x1a6430545f98d82 0x17ee32a85fa8c17 0x1832301c6550c05 0x1b64313460d8caa) (w 0x163e36c858e8c4f 0x18a232ac6db0d39 0x1b6c33446298db6 0x176e36d85da8cb3))))) (q (q (q (q (w 0x18722f0c6db0bc1 0x1b3c2ee461d8db6 0x178e36785e28bbb 0x232dc6b90cc5) (w 0x1ae430d40018d72 0xca635c83288c37 0x19e22fac68f0be9 0x1a3c1ff46638d1e)) (q (w 0x1976347865c87ff 0x70a262c6470989 0x3a0e1c4cf0636 0x135c26544cf8fe6) (w 0x191e0f988be8997 0x3a334c323001d 0x1fc400743138626 0x1a3e3f981d48cf3))) (q (q (w 0x3a34cc75f001d 0x200c007469d8fee 0x1b063ff800e8d73 0x3a365c73f001d) (w 0x1fec00746cd900e 0x1b4637c800e8d9f 0x19b2369c19513ed 0x49c51346d7927a)) (q (w 0x1b6e00e81e28db3 0x1482370c3b50ac1 0x1a1c0bc473f856e 0x22fe4a081788fe3) (w 0x47c0c34941878a 0x1441cb496380ea 0x289e1e983cd13ef 0x15742b182271311)))) (q (q (q (w 0x295616c85e494a7 0xc1252bc57b1469 0x130c4f54a599432 0x70c26286a08987) (w 0x130e45384c294b7 0xdec1c089050f2d 0x297e08f816c94bb 0x54a45fc8bf0781)) (q (w 0x14042a64a61800a 0x14a41208a5894c7 0x2966280855d0ac6 0x112a532c5b70f35) (w 0xb1c1874a6786aa 0xd0c1e14a698482 0xe042f74a6b80f2 0x1a1c23d45ef8a56))) (q (q (w 0x29be33783c494db 0x144001894b07a5 0x154433583be94e3 0x29ce010800e8cd7) (w 0x1ad253ac65d0d49 0x62229bc5370cba 0xb9c0ea46b58126 0xc34111828094ef)) (q (w 0xb841874a798622 0x14ac2a84a7b84e6 0x29fe1fe844694fb 0xc3a540c5710b4d) (w 0x38c07c430f8482 0x112a541c17102da 0x5f43ab4a85867e 0xd1c193840282fb)))))) (q (q (q (q (q (w 0x38426286650cf6 0x11e423e80170076 0x1e7c0ea466590f6 0x2a260cf8926950f) (w 0xd1a33ac6750805 0x238425b4347802e 0x128c252833c9517 0x12962f286b68947)) (q (w 0x1eac546c5ad0f4d 0xd3428184ec951f 0x2a4e1fe847a9523 0x28cc29585b50f45) (w 0xf743d387a9151e 0x3842014a338f4a 0x15841b9855e952b 0x100c331869e952f))) (q (q (w 0x11e428e80e10386 0x1b7447686e713fa 0xe0451e86638b8e 0x1e9c29485b50f46) (w 0x9f418387909533 0x2a5423c4a9b8482 0xd1c1df4a9593fa 0x2a6c37843478782)) (q (w 0xf5c25a83df0ac2 0x1a24329866f068e 0x198433b8a950d1a 0x198c297861d0652) (w 0x2a3c1c087930f3a 0x165454c85b50f46 0x114c22d85890b3a 0x28cc3d487a708ae)))) (q (q (q (w 0xe0433289e888af 0x24dc47685b50f46 0x12dc2c4858b0d22 0x1ea43bb879307ba) (w 0x158a297c4570f4e 0x16d43d3466384fa 0x171c2a187aa8ccb 0x1e542098417067a)) (q (w 0x296a519c5290f3e 0x147401d801701c2 0xefc1e0847d08f2 0x1a4449b88ed0dce) (w 0x237252dc381096e 0x6342dc878f0262 0x28cc37188e10976 0x11e408f80e10cea))) (q (q (w 0x1e9c3c9879d08fa 0x19742b985c691bb 0x14740e1869f151e 0x1a2447688a70dba) (w 0x1ea43c9879d11ba 0x14a43d385b50f46 0x140c2d68a528a3b 0xf6c1ec851d0662)) (q (w 0x1e4c2948a5b07ae 0xe042c584570eee 0x16243d085b50f46 0x1e9c29787a50f52) (w 0x100c19383468a3b 0x42ed86770cc2 0x11e401d801701c2 0x23b41df83c108fa))))) (q (q (q (q (w 0x5e25b8691126e 0x141413a828b150d 0x1bc43d3855d0ac2 0x147400b83d707be) (w 0x1e842da87a30702 0x14bc3d285890b16 0x1ea43bb879308ae 0x123c51e43278f4e)) (q (w 0x1e9a193c7a7064e 0xc9c22bc79b0b6e 0xefc01f8386864f 0x1794353403f8786) (w 0x147646d84ba870f 0x238c25d452f8b96 0x3ec08d45738606 0x23761668a888d4f))) (q (q (w 0x13b21aac3550891 0x11f2519c4ef067e 0xd342244a3d8e7e 0xcc42818a5294b7) (w 0x29b653681769513 0x12f2364c5e50d91 0x127c19e4a8f893a 0x9f4188449f8942)) (q (w 0x2a562b885a48943 0x12f434986df0b96 0x29662808a5907ae 0x2a6601f86671231) (w 0x173253aca7509fd 0x127416a84bd11b6 0x112403a8a509537 0x107c4514a518316)))) (q (q (q (w 0x2a76285833c9147 0x2a7e23384630679 0x12da550c50709d9 0xd5a551c495089e) (w 0xcf2552c4ed06d6 0x282a553c46f08da 0xebc43e4aa98202 0x161c2d3487d884e)) (q (w 0x2ab616783029557 0xc12557c4eb0891 0x16042d24ab1859e 0x111419f887a9567) (w 0x171c1428550956b 0x1a4c36f869512f2 0x142628485aa850b 0x27aa55bc02b0239))) (q (q (w 0xb3c4934ab98dce 0x2af6477847c9577 0x1bc255fc57d0b4d 0xf5c1ef856104ea) (w 0x26164c285ca9583 0x2b0e3cc858d0f41 0x2b161ee852b1451 0x1a4449b8a85077d)) (q (w 0x2a1c2a38ac1096e 0x2b06226856f0516 0x1e9c3cf8795153e 0x2b143d2850d0702) (w 0x1e8c226848f09de 0x14045614ac7864e 0x13bc56287a5158e 0x123c22687a3064e)))))))) (q (q (q (q (q (q (q (w 0x2a1c2be85a49587 0x1bc42b1827504f6 0xf5c1ee83df0f4a 0x1e9c3bb8793002e) (w 0x2ae43484017864e 0xf7456284b709c2 0x2ae60d18aba8eef 0x2ae43c882791581)) (q (w 0x16e4462878f0482 0x1e543cf8a9f0f4e 0x123c193846b0e2e 0x5c3bb87a5089a) (w 0xe04226848f0866 0x296200bcac30f46 0x15942d24777859e 0x2b0619387a71573))) (q (q (w 0x2a92562c3711511 0x16343d08ac31582 0x19943d580170f32 0x11e200bc795077a) (w 0x24dc476887b0876 0x10ee1ee84b70d22 0x5e3d385ad002d 0x159e22385670b4d)) (q (w 0xc9a43dc3270f4e 0x10dc3354ac18b56 0x1e941ee852b0876 0x123c1c084ef0a02) (w 0x1e64560858d0f42 0x1e8c19387ab10f6 0x19943d380170b5a 0xc9e47086ae802f)))) (q (q (q (w 0x5e3d3801714c9 0xc2a21dc06b0191 0x5d423d46af85c2 0x26c0d4818690f7) (w 0x49c3ab873914cb 0xf32560c11f0262 0x14fc19e4ac386f6 0x2b1e1a784ec8a7f)) (q (w 0x1bc4564c09b0311 0x6340c981a10eae 0x9742f086369597 0x18de1a8844884bb) (w 0x1122566c4230679 0x199c1c24acf869e 0x14040f143859232 0x1a5c2aa46678a1a))) (q (q (w 0x2b4e02783d095a3 0x11e456ac3fd0895 0x179256bc3cd06f6 0x154a12ac25504b2) (w 0x169418584ef0482 0x16e43c782cf0f22 0x25e43d482c70a56 0x171c2b885cd0d2a)) (q (w 0x1e8c29586930dbe 0x2b660db830c84b3 0xb3c16a87910e72 0x1ce616385b90f1e) (w 0x9643d54adb8de2 0x1d404d817c84b3 0x11f421e837b07a2 0x1b7430c88ed08f6))))) (q (q (q (q (w 0x2b0439c85cd0dca 0x16dc3cd85b90f1e 0x15da0bec0170f2e 0x5f2363c65d0d8e) (w 0x2b763d287a30a56 0x88c0fa857d150d 0xc442d585a7061a 0x291438b879108d6)) (q (w 0x1e5c56e87991596 0x1bc40c687a9002e 0x12ec25b83d707ce 0x1e9c3d5866504b2) (w 0xea44e242598f4a 0x1e9c2d682588753 0x28a41eb8a5c84b3 0x171c2e68593147a))) (q (q (w 0x1a4c47686e70dbe 0x144a332c52b0d22 0x2b5c23486890986 0xf5c38b8acf14ba) (w 0x199425d84b71596 0x5c3cb879f069e 0x1e82261c5910f4a 0x22e426186658b12)) (q (w 0x16d43c7879b0f46 0x1e9c3d585b90b6e 0x9663d385ad04b2 0xf5c1f3817d0de1) (w 0x16ac2b884ef1462 0x16d43d1852b0b4e 0x11343d28acf0f32 0xf420bec0170f2e)))) (q (q (q (w 0x5f43d444c380ea 0x2b6c2e6417d8f56 0x1a4c14286df07ce 0xa162da87a30a56) (w 0xc4418682231221 0x24460c68a450f22 0x1b744768a7f08f5 0x1bc439c8ac10b9a)) (q (w 0x1e6448884bd07ce 0x1e3c00b87970b1a 0x14ac2db879b0b72 0x1e9414285b50f46) (w 0x1e843d587a9089a 0x1b242bb417d82fa 0xa7c20c86c6850b 0x15de1c983d0853f))) (q (q (w 0x171a364c40f088d 0x1e9a14fc5cd053e 0x1e9c2d6825902fa 0x162456787a082fb) (w 0x113439cc0170f2e 0x5f412c859112f6 0x9661c5888e82fb 0x24143d2c3ab0ab9)) (q (w 0x1d5a488c3e90a02 0xf4403a80a1116a 0xa444ab497b871a 0x11e24e2c44b06a2) (w 0x27141fe84431586 0x2a7c2db879b12f6 0x16e43c787950f3e 0x1a6c348861911da)))))) (q (q (q (q (q (w 0x1c5c1f48acb0976 0x1e7c3ca846b153e 0x169238bc0170f2e 0x16343d085010ad2) (w 0x5f43d387170f32 0xe2e1c583cc8e2f 0x111a4bdc3e91349 0x142c52949a5880e)) (q (w 0x22d24e2c33d07da 0x1bc43ab819513be 0x1e6c03a80910142 0x255c1c685b707a2) (w 0x26944e283e90c6e 0x1b242dc878f0b6a 0x5f438b879f0f2a 0x28a600b87970f4e))) (q (q (w 0x271454383e912c9 0x295c2848abf0b6a 0x1e542c687a10a02 0x28a43d0c7990f3e) (w 0x1e9c00b87970e2e 0x146415f471782fa 0x11f425e8363053e 0x23cc49e86df0d22)) (q (w 0x4c445a86110c1e 0x2843788757032a 0xf443cd80750122 0x27141c683990b6e) (w 0x16e44d289570f1e 0x1e4c3ce879f0d92 0x1ea42da87a30f2a 0x1e5c22686370f56)))) (q (q (q (w 0x26944e246c9802e 0x1e542da86c907d2 0x1ea400b87970f3e 0x1c5c22687a1089a) (w 0x1ea400b87970f4e 0x1b263d385ad02fa 0x27ec207802112ad 0x1e541a788a51182)) (q (w 0x5f433283370f3e 0x1e9c36480170f2e 0x24144fb83d28de3 0x1bc43328717869e) (w 0x1e5c3d385b70b6a 0x1992378c6c9002e 0x101c00b879713f6 0x1bc41f483ed067a))) (q (q (w 0x5f43d3879f0f2a 0x22ec36480170f2e 0x289a00bc6c90b22 0x1e94529417d8692) (w 0x289c1b68a528ccb 0xfb419885b70b6a 0x5c39c88b887db 0xfa44e240178d92)) (q (w 0x1bc634b84be8d93 0xf2e22583cb090d 0x5c3d5848f08ad 0x115e20f8410802f) (w 0x144a39cc4630821 0x2a823abc4ed06ee 0x1a5c2ab478f8696 0x1e6e1f384ad0f2f))))) (q (q (q (q (w 0x60a00bca8d002d 0x23c415e41838276 0x1e7e28084ec8f3b 0x16943d0c4290b0d) (w 0xf9c56884ac8f47 0x12740ce852e8f4b 0x1ce1d680728a5f 0x172a1d6c12708f5)) (q (w 0x131c28947ab9502 0x22ee2478aba9173 0x8541d0841b0531 0x8560ae815b03ce) (w 0x2ac214cc49d1109 0x173220dc48f11ca 0x7e411f488585aa 0x112420f88a49183))) (q (q (w 0x2ac24abc9cf06a2 0x17a44dd49659432 0x13f627e859e93ef 0x167e22f82b10ae5) (w 0x2866094812d0989 0x28a615582d70605 0xb5c181829b0b95 0x90c12385de947b)) (q (w 0xb3c4688ab0948b 0x4ac09783fe94bb 0x237624888dc8257 0x29fe16482a90605) (w 0x2a061218247038d 0x8fa543c4911401 0x93420d4a8d84de 0x2af425b4aa1834a)))) (q (q (q (w 0x98c11f4abb8262 0x2b061d38396957b 0x2b0e25d88ef08f1 0xc32565c9390781) (w 0x38c0b84ad185ce 0x8c22440e382da 0x2b6e111856095af 0x25fa56ec2510469)) (q (w 0x4940bc4adf824e 0x2b8e0ce873695c3 0x26d2572c5b70ee1 0x2b9e16a897f0c86) (w 0xf3e1a88097079d 0x2ba61a8809707a5 0x24ce1f389331369 0x22a231ac635046d))) (q (q (w 0x168a454c9bb03fa 0xe9c1fc4aeb953e 0x2346468830495db 0x273c22bc4570891) (w 0x2b041e94aef86a2 0x1122578c9d51583 0xd62451c3d31146 0x112c2238af386d6)) (q (w 0x2636108898c95eb 0x27de12d89f71561 0x275618e831f13a9 0x4624cdc99b0579) (w 0x107c2244af781e2 0x148257cc351139e 0x72c14946ab8d56 0x1a5c2604afb83c6))))))) (q (q (q (q (q (q (w 0x127457344c19376 0x2bfe4b8885495fb 0x2c062da84c90a4d 0x2112581c3af07f5) (w 0x135e26b84d9158e 0xd3c4de88a313f5 0x107c22188a49147 0x18ae3158232914b)) (q (w 0x1ae24dec2730d5d 0xdb42244b058722 0x17dc02e4b0786ee 0x8c579405d8bba) (w 0x2bea2fbc44b088e 0x11d42234af38042 0xcc4465817c9613 0x232e1268ab082fb))) (q (q (w 0x2672585c90d0465 0x14fa586c1c903de 0x8bc0ea453f92e6 0x2c4609e8186961f) (w 0x2c4e03f808b0dd9 0x2c4c3b0807b0df5 0x2c5656584be9627 0x2c5e3ad81950de9)) (q (w 0x1f043b781230e99 0x2c6e24e84ba9633 0x1d6a58ec3dd0781 0x75258fc7cd0116) (w 0x97c0ea4b2190a2 0x1eec0ea4b2384ca 0x2c9e0528188964b 0x2ca611f804d14e5)))) (q (q (q (w 0x752595c76903a9 0x29447e4b2d8faa 0x158c1d88988965f 0x2940074b318abe) (w 0x27c5974b33813e 0x25564aa87d8965f 0x104259ac1ad0d69 0xf9c40c4b378b7e)) (q (w 0x12443a94b3987be 0x299c2fb4b3b891e 0x2cfe20f8474967b 0x2d063a8845f0e21) (w 0x2d0e41f845f0e49 0x17025a2cb070a21 0x124439d4b47890e 0x2d2e49b83c09693))) (q (q (w 0x2d362f286a10385 0x2bd21dfc381077d 0x27c3684b4f881e 0x115a5a8c0a50132) (w 0x1a225a9c9c3004a 0x29be23c833f14de 0x2d56046809312b1 0x29c01184571679)) (q (w 0x8e0a3814b12b2 0x104224fc49f02dd 0x2bc0c54b3d8b72 0x112420f8b3c96af) (w 0x10445844b3d8896 0x2102584c331066e 0x2d6659d8745093a 0x1cc2254c4270951))))) (q (q (q (q (w 0x6843d24b5b8b72 0x98c5954b5d88be 0xddc51f4b5f84d2 0x16aa5b0c5a50b4e) (w 0x161c2148333147e 0xcdc1fc4b6396c2 0x2d9e1ee84bc96cb 0x2da613a827b1655)) (q (w 0x1dc25b5c02d022d 0xe043b24b6d8b5a 0x2dc61c0847c96df 0xc025b9c3f50679) (w 0xaf2180c1fd0c56 0x225431d82350076 0x7f428f4b7583fa 0x2de6247876496ef))) (q (q (w 0xbe25bdc05502a9 0x175217bc2f7039e 0x112217cc4a305e6 0x8ac4b44b7d804a) (w 0x11543994b7f83a2 0x117c3914b8188a6 0x2e1607582929707 0x3a2b5c2a50ad6)) (q (w 0x20ba5c3c1450292 0x21aa5c0cb811706 0x11544064b838702 0x256446f4b898e42) (w 0x2e3607484469717 0x1cc25c7c4550e59 0xbb41854b9188aa 0x152c2ea4b9384be)))) (q (q (q (w 0x1cdc1f38a8e972b 0x6340dc81b50dda 0xbac1738b2a951f 0x9e41398b2a972f) (w 0x1694214853e9657 0x2e2a29fc5ab1662 0x50e0c581470286 0x2e66198839710fd)) (q (w 0x2cc25cdc19f0835 0xdb42d54b9d8a1a 0x16ac5c04b9f888a 0x11cc2d14ba1889a) (w 0xcd426e833b09b2 0x168e171830c866b 0x474012836f005d 0x6943764ba38892))) (q (q (w 0x160c19e4ba5832e 0x2ea647982ba974f 0x67c47c4bab85aa 0xc8c26548f9859a) (w 0x1ce02580728997 0x2c5a51fc4d9147d 0xc7c1d44b17974a 0x2e7e2338b9e8753)) (q (w 0x19d24eec00713b9 0x135436346758632 0xe1618b83848d8f 0x2d82452c3211149) (w 0x74417c4b6192e2 0x2e760e48b9c85f3 0x26e24abc00712ad 0x16fc59e4bad88ce)))))) (q (q (q (q (q (w 0x167e0d1859e967b 0x2a3a578c0ab15e1 0x16343de4a8f835e 0x2ec616d8984975f) (w 0x12ea530c00314c1 0x2ed624e8bb391c2 0x2ede0ea82e90615 0x2ee640f83df0e1d)) (q (w 0x2eee37583df0e81 0xa4a4c4c3311311 0xff457a4bbd81ce 0xa4c00281e2977f) (w 0x157a5e1c2a11783 0x157a5e2c4d909b6 0xd6422445d18ba2 0x26264c48510978f))) (q (q (w 0x2f2634986df1369 0x2ef25e5c1df16c1 0x252a5dec18b054a 0x1cf2578caf11732) (w 0x14c5944bcd8332 0x2f4614481d4979f 0x2f4e43184f110ed 0x1bfa5eac0e70309)) (q (w 0x16dc41f4bd78922 0x2f6e5c3818a97b3 0x13fa50ac1ab1429 0x6ac5684387870e) (w 0x2f764e781e289ff 0x1a625efc1dd001d 0x16925f0c0a90146 0x21540ea4be3854a)))) (q (q (q (w 0xc1c985d897cb 0x2f7c073892e97cf 0x14ac3d24be993aa 0x1c49688de97d7) (w 0x2fbe1c0847e97db 0x294a5f8c3810a45 0x1f825f9c55d0772 0x108c2234bf5891e)) (q (w 0x2fe61bc803097ef 0x6ea5fdc4630b4d 0x2740664bfd87e2 0xb8416f81d497ff) (w 0x300e14381d49803 0x161a602c25f0d5d 0xf8440d4c078846 0x124c41f43e18e16))) (q (q (w 0x186c3224c098ea2 0x303601283d29817 0x26ea5e4cbc916cd 0x300a4cac9b5132a) (w 0x300a607c27104ee 0x95432f4c1183b2 0xdcc1b885aa84ab 0xa3c143858686e3)) (q (w 0xdce12886ec851f 0x300a4c4c9891661 0x1e8c2d54c1383b6 0x71a60ac50d0f47) (w 0x16d43b64c178aea 0x2fdc2c34c198ee2 0x30762da87309837 0x5ea394c72903a9))))) (q (q (q (q (w 0x21240ea443f887e 0x308640981d4983f 0x1692611c2790615 0x2b2c25c4c258ab2) (w 0x256c1ef807f0702 0x23dc2ad844d079a 0x12242d285a70ff6 0x30942ea85af0b62)) (q (w 0x3418f87950da2 0x634003831d0016 0x1e5600286668973 0x22d4565c1230e89) (w 0x241c30a4c2782f2 0x2c4c3e18c27120f 0x2724010818b16da 0x1ae40c6827d0482))) (q (q (w 0x16c42d6879502a6 0x142c25183a90ab6 0x12e42c88aff0b4a 0x17542d3801704fa) (w 0x24c42d9830b061a 0xc0048afa8973 0x16b42d285010972 0x22f225cc9310b66)) (q (w 0x12e2355c1fd0d56 0x2c8225cc30b184a 0x308c25c85790b02 0x2a5225cc30b04e6) (w 0x16b4590479589de 0x2a5625c82e905da 0x12e428685cf0b49 0x7f44d444b9952a)))) (q (q (q (w 0x2a560988aca9353 0x217a565c07f1035 0x664374496d92da 0x117c4394c23833a) (w 0x49c0988736984b 0x30ae092873a9853 0x1c643ac81010f69 0x8d445788b4985b)) (q (w 0x248e4918234915f 0xf022e8c5d10615 0xc32617c23511ce 0x1ec4574c319786) (w 0x30d64cb863e9867 0x30de0fe82bf03fa 0x219c61b81270e9d 0x5c12085ad0b5e))) (q (q (w 0x1f0c50a85d104da 0x16c441e85b30b5a 0x6546194c378b5a 0x219c385877103fa) (w 0x20f43e1827d0482 0x17441368017186e 0x16bc2d985b10b5a 0x30de1f885628ba3)) (q (w 0x30e65b3808b1135 0x8dc119803d1319 0x30ee1278304931b 0xba61ec78f0679) (w 0x2c3a05dc3750176 0x1f6a027c04f008a 0x2dda587c9b310f2 0x1e7423e4b778a56))))))))) (q (q (q (q (q (q (q (q (w 0x3106244816c987f 0x310e098807b02f1 0x21fa619c1fd1865 0x17ac40688b500ea) (w 0x30fc320837b0702 0x125432e4c45857a 0x295616b8a54988f 0x61c624c13d11bd)) (q (w 0xf601e82009897 0x197a259c4b31369 0x8da626c499092a 0x283a01ec233007a) (w 0x12646234a0f88b6 0x2d362ba8b4c988f 0xf942a88365097d 0x12541ee83828aa3))) (q (q (w 0x26ec2a8848f0932 0x1b7c4bc88e1136a 0xc14325864f0ca2 0x113444b43838a56) (w 0x61e04c8186989f 0x123c628c5b71041 0x315624784bc98a7 0x262a62bc0a3047d)) (q (w 0x16745d9498b827a 0x31662e589850dc6 0x31642cb85950ae5 0x165e09685d68ae7) (w 0x1d0a62cc5010b49 0x16ec4104c5b8246 0x66c4c3874298bb 0x29404f86fd11be)))) (q (q (q (w 0x11f2052c18d0132 0x19d20cdc5cd0a32 0x245a62fc41506c6 0x1d44604c6185d6) (w 0x27c2460c179057a 0x311c0e34c6385ce 0x319e15382fa98cb 0x23024cac3e71329)) (q (w 0x3182460c6190bda 0x16d44144c6185ce 0x31ae1f38c5498d3 0x195a636c9b518d1) (w 0x107406b801506c6 0x12f42e583a1006a 0x56c0bc81770976 0x17ac47086dd02ba))) (q (q (w 0xaec320863b0c16 0xd616a8123093a 0x158a06bc2a11261 0x10021d0c37906ea) (w 0x12441d644018d0e 0x10762d6882c875b 0xf4232bc42b02e1 0x1582581c87f1606)) (q (w 0x12445d94a1d943a 0xbb448b4c6f8c82 0x2cd409d8c4898e3 0x1d0c39186fd14ca) (w 0x31260cf81a3034a 0x15844b983b50679 0x4a60948596876b 0x172a2cbc52b0aa5))))) (q (q (q (q (w 0x9444dd4973891e 0x31d62a1833c98e7 0x8da638c2e918e1 0x2041ff4c778482) (w 0x14f42b04c79810a 0xed621383b498f7 0x65c629cc530ae5 0x31f641787b5059e)) (q (w 0x15cc0c680a50311 0xb3c2db8821091e 0x31f43b1882f0f6a 0x65c629882e814b) (w 0x314e3da8831059e 0x47c63ec381187d 0x6346248185101a 0x16dc410848f0ae6))) (q (q (w 0xb3c2da882903fa 0x2943cc882f0f6a 0x281c04988de814b 0x2943b141818302) (w 0x296416883118a6 0x260a417cc471501 0x127441087430282 0x66c15e4c49891e)) (q (w 0x192c31d88ed0dbe 0x311451c4c538c92 0x77c0cd8a43097a 0x2304346869b0dca) (w 0x4c46298ab10482 0x16dc4148821091e 0x20c416787e90b6a 0x31a20cdc1970f6a)))) (q (q (q (w 0x28e6098848f18a6 0x1a34622c3811485 0x4c42da88c11052 0x28e455882410f6a) (w 0x1ed441882cf091e 0x31440cd880d032e 0x2306194861e8337 0x1182629c0ff1431)) (q (w 0x1d8a63fc61d0d02 0x23b4521419b8336 0xd6c2e6837b0dba 0x30dc2b0850b0a52) (w 0x232c12086fd07e2 0x123c51c87771562 0x31440cb82cf0fd2 0x1d8c05288310f6a))) (q (q (w 0x1482640c19b0f32 0x7f42958b750706 0x93c18286490dce 0x28e46284383859e) (w 0x3204415824f060a 0x65c3da8831059e 0x28e60cd87990ec6 0x22d45bacba90c21)) (q (w 0x151c54e4ba98262 0x2dca54ec5610ac6 0x320654e8b7387e6 0x20340458ba918a1) (w 0x65c0cd87991472 0x1ed441882cf0ec6 0x28762948a1c8337 0x22ec48b844d157d)))))) (q (q (q (q (q (w 0x1ed4120826304d2 0x2ea614589169473 0x28e45ce823f040a 0x16d41488bdf013e) (w 0x66c2db88210fd2 0xae251cc0a51062 0x71429b8c5183fa 0x172c1cf84190d8e)) (q (w 0xd8c31d86df0b9a 0x106c45d86490c96 0xe7e24782cf060a 0x1b7c4708a1d0b99) (w 0x2ea220cc64b0ca2 0x15842b185410a1a 0x172c51e8284943b 0xcf434984130dbe))) (q (q (w 0xf5c1f983f5097a 0x7f431e86e49753 0x287429488290b9a 0x1bf420c8ba90ac2) (w 0x90412682470486 0x123c51c8799073e 0x208c3f385b71042 0xb3c3f4877f104a)) (q (w 0x2942c887b51062 0x2cd446f44198a9e 0x1bf41488181027a 0x68c0d287430e46) (w 0x66c20c818d033e 0x192c36f8c6c8833 0x8fc1028916943b 0xa445ef8b5103ae)))) (q (q (q (w 0x2ac4120825b0516 0x1ed416787e9143a 0x208424784191056 0x2876418819b0b6e) (w 0x28743cc838318d1 0x20c43da88230fce 0x2d823ccc4191056 0x18ec0f086dd1482)) (q (w 0x47c09e82bb11be 0x1bf462482910302 0x68c0d287430e46 0x10643cc818d033e) (w 0x1ed441882cf0336 0x1ac06740a5814a 0x2d841528b628303 0x1f3c052882c8337))) (q (q (w 0x192431d82ba814b 0x29220cc131060a 0x129429d40a5883a 0x140c1fa8562883b) (w 0x141c23785aa87eb 0x129604588b488df 0x154a29dc3811359 0x266c45e479989c2)) (q (w 0x277c621499b83fa 0x14fc2af49ad891e 0xe410d805c8a7f 0x173407e80ff074a) (w 0x1b7c4fc815d057a 0x1a4c30c860d0bda 0xe609182d50d36 0xc34188827718c1))))) (q (q (q (q (w 0x9dc638405d814a 0x576052830d0622 0x20fa10dc58b10e5 0x30da1d2c877091e) (w 0xf8c363460d8a0a 0x1774302813893bf 0x12ec21e8a20943b 0x10e4536443d9402)) (q (w 0xf0a21ec43d086a 0x1a4430c8937087e 0x10dc4a34a218d36 0x251e51084bf0872) (w 0x21c251ccc0b05b9 0x11342974a4187ce 0x88c46a4a6d8ae2 0xf743844ba98456))) (q (q (w 0x278259ccb390df6 0x21409549e1824a 0x3126216828e9817 0x12fc24783df101d) (w 0xddc2394c6d8976 0x320e2d385a5084e 0x321641d8c59106d 0xfc4286827b0ac5)) (q (w 0x3226130823e990f 0x31642d58429051d 0x22c0bd4c8b8a02 0x169a647c101191b) (w 0xac08d4c918b02 0x32562a285609927 0x325e13a827b03a9 0x278264cc12b1501)))) (q (q (q (w 0x1fc4c949e18922 0x93c5164c9b849a 0x1f3403f86f4945b 0x28b434b8b66993b) (w 0x2d9c34b8a0c993f 0x32861278b1e941b 0x328e1ee879716cd 0x1bfa652c38113f9)) (q (w 0x1dd2653c70f091e 0xb6c4384b7996f2 0x10045704ca98e9a 0x197a655c4910803) (w 0x10f224bc49b092e 0xf7c5504cad8262 0x1bfc6538cac995f 0x32ce28085aa9963))) (q (q (w 0x7a62eb81e90bbd 0x32d6191831d09d9 0x10f20c0c2750301 0x32de41e874f024a) (w 0x32a265cc06b02d9 0x1d3a654c3031156 0xfc40c04cbb893a 0x2e9e5d385a68303)) (q (w 0x32e265ec06d02d1 0x38c5bd4cb985e6 0x3cc08a4cbf8776 0x33061268c32822b) (w 0x21dc661c48f1959 0x268c4344cc5907e 0x183613d860c998f 0x1722664c2951501))))))) (q (q (q (q (q (q (w 0x17c0654ccb8536 0x32fe65f816c999b 0x4de2ee8605026d 0x69437545dd81c2) (w 0x86c4164605833e 0x205c2958818999f 0x334e2c4876a99a3 0x4f45034cd58ee6)) (q (w 0x335e0cf8740940f 0x20cc3c087eb1205 0x1b6e0f886da99b3 0x336e435848f1071) (w 0x337617a822902d1 0x1cf266fc1f10239 0x7f451d4ce18322 0x338e248873c9477))) (q (q (w 0x21a2672c22b0abd 0x339e43588650972 0x1efc3b68c430e0d 0x1d8462186fa99d3) (w 0x22c0c88c2699d7 0x1edc40787650e8a 0x1f140fe886899db 0x12444748ae099df)) (q (w 0x6440ca86ea99e3 0xbb41748be499e7 0xdce1b9876e99eb 0x21dc3a88adf107d) (w 0x33b267bc7c510d2 0x2fc1dd4cf995c2 0x7f443240bf818a 0x22d43ba40c58f82)))) (q (q (q (w 0x73c1404cfb8f8e 0x6e42504cfd8396 0x33cc57186ec99ff 0x1ecc045875895c7) (w 0x206412886fa9a03 0x34161ee8cf09a07 0x1cea683c19113f1 0x342e6138d0999f2)) (q (w 0x94437981230dd5 0x1b643ac4d0d9632 0x33ec25e8bbb19f2 0x23cc2f588e119da) (w 0x2eee589862d0c66 0x33e640f80350e81 0x2eee5898bbb046d 0x33e262dcc5b0f69))) (q (q (w 0x20e23f1c7e31022 0x30ac21e4ce999d2 0x12443a8443d995a 0x26b2615c43d0b16) (w 0x9cc18549ad832a 0x184447986d899f3 0x63e03d818f15c2 0x2b8639781a30fb5)) (q (w 0x343e0cb81930e35 0x34460cb81a30e25 0x1c9438c84a50e25 0x1ec44d4d138e42) (w 0x1154436870b1162 0x64c0c887109137 0x1c4c0cc87369a2b 0x9f40dd41999a2a))))) (q (q (q (q (w 0x75268bc30d0616 0xf744f94d19909a 0x117c40e49f3991e 0x22c6824d1b8e42) (w 0x1bcc25286fe9a0b 0x347e12882369a3b 0x34863e084a51075 0x1f12691c83503a9)) (q (w 0x117c3744d2588be 0x12f468d83df0e1a 0x276415d4d278976 0x68437e49d98f6a) (w 0x1c0c0ea4d298e46 0x1c440d086ea9a57 0x331448d4c239846 0x1bca696c4330b16))) (q (q (w 0x21da697c17b00f6 0x3422698c73508be 0x1c62684c7591a02 0x323c3994d259a4a) (w 0x1864219858b123a 0x12743a84d338d36 0x1d0424e881e9a6b 0x310c4f186e89a6f)) (q (w 0x30b46974d398262 0x2ee2616c4331a72 0x34be25f84bb091e 0x34e6438849d0e99) (w 0x1d0440f877d0071 0xe634d8619094a 0xe43ba8bab0e6d 0x3424614847b0632)))) (q (q (q (w 0x1a4c23b8b3b1a26 0x1a44476869b0c32 0x349c2478d3088ef 0x1cd422a88308efb) (w 0x9c413e8d189677 0x344e69a88769757 0x15823bec77d1a5d 0x6dc1884bfd97fa)) (q (w 0x33ea69ac2771a5f 0x1a4c30c86df12e6 0x4ac60b4d3b8d36 0x3fc3bc87af0f8a) (w 0x13540bd8179116a 0x34f6013810c982f 0x12f468d83dd1111 0x6843894d3f8976))) (q (q (w 0x64c3744d41832a 0x21a26a1cd410dda 0x3516386886f1266 0x351e43784c110d1) (w 0x3526410858d106d 0x352e418858d10c5 0x20826a6c4550e55 0x20a26a7c83f0b16)) (q (w 0x1bfa6a8c74315be 0x207a6a9c80f00fe 0x162c6a84d5599a2 0x353c33e891b19ee) (w 0x20ac2c5886e9aa3 0x35664da87be9aaf 0x356e40e85891029 0x357640f8cd10b99)))))) (q (q (q (q (q (w 0x11cc29483711361 0x16ac2b884290b8e 0x3e24d8c50118b2 0x10be0b3816d085e) (w 0x198a6afc5b71035 0x1c2c4b6886d0a02 0xf7c1ee85b7199e 0x12fc1eb84331abe)) (q (w 0x357c6478ae48cc7 0x198c6b0c69b0c32 0x16ac2c184728cc7 0x2a2462c85010f46) (w 0x16dc2dd8ccf12da 0x358e57f81d48b07 0x35960db82710611 0xc3417582e71641))) (q (q (w 0x1dc4080889b036e 0x16dc3a74d678b6e 0x42421985831ace 0x6dc2504d6787ae) (w 0x359e24e8d668943 0x160c2db83f10e15 0x219c0e18b768b07 0x21b450c85bb0d42)) (q (w 0x16dc3e188010f12 0x5ec03d80850b06 0x424219810113c6 0x1b9c57285838b1a) (w 0x12fc34d86910c32 0x2b92331c6631ace 0x12ea331c6630326 0x160a350c6631ac2)))) (q (q (q (w 0x1a44373869b0c32 0x2b9435086630976 0x64c5cb830c8b07 0x4242c1818d0332) (w 0x160c2db88748b07 0x159455285aa8b07 0x352441e8c850a02 0x323a331c54f0fda)) (q (w 0x12ec3d9869b0c32 0x1a860c9848f195a 0x203c33189f31075 0x16340c984330d42) (w 0x15ec23985aa8cc7 0x20f4642850107da 0x30b2350c54f1a92 0x12ec250869b0c32))) (q (q (w 0x10cc350848f087a 0x348a350cd2d0b1a 0x329a4f1c2eb05ce 0xc2c0db82410f4a) (w 0x336c29589e3061a 0x2d6441e883b0b6a 0x32b43e049f3891e 0x278c1864a199076)) (q (w 0x341c6588745036e 0x16d46ac4ae5995a 0x6dc18682c70f86 0x2b943db86f3087a) (w 0x1b7c0bd807b1432 0x12ec34d86930c32 0x42433186a113e6 0x64c2c18d2d0202))))) (q (q (q (q (w 0x2b964798a3a93e7 0x222c2da861119b6 0x1f1c4208875195a 0x4040c9858313e6) (w 0x9dc69a899c93e7 0x16dc5ce8cce933b 0x2faa642c2790b76 0x16dc44d4beb84a2)) (q (w 0x72c4ce81010326 0x10cc2e18c850392 0x321622a85c313e6 0x329c66d8beb1075) (w 0x1bfa647c5c3091e 0x18640bd8c2d00f6 0x16d464784bb0d36 0x11540c981091136))) (q (q (w 0x198c350899d0202 0x72c0e48c851a5a 0x64c08485c313e6 0xbbc56c466388aa) (w 0x26762d68cce8d43 0x226c4f086a10e9d 0x64c25c85ad107a 0x16c44ce810108aa)) (q (w 0x1a8622a843313e6 0x26762c681db10c5 0x26742d681db12d9 0x198e21986630d42) (w 0x226a350c5b9199d 0x1b7c18689b1036e 0x12ec65b869305c6 0x21d42df883d091e)))) (q (q (q (w 0x64c08485b912da 0x198c08084550866 0x16cc33184330d42 0xa943d141018cc6) (w 0x1d0a331cc590a02 0x9cc01a830b05d6 0x1dfc3f388230f6a 0x2bd244dc9171062)) (q (w 0x22a24cec44b004a 0x26c603d83e704a2 0x6ea02ec1b700b9 0xbec186830b04ee) (w 0x31a24f0c1c90396 0x1294308893d16e2 0x1ed44068131091e 0x33b24f9c8211062))) (q (q (w 0x1a6c30c8d091116 0xc2c112816e95b3 0x8a41854c2d85d6 0x6ea634c271019a) (w 0x2b6469f4c85985a 0x9446904ad996b2 0x21ec6764cb19a3a 0x1a4430c88ed1a16)) (q (w 0x2d6456c8d3f0d36 0x12fc3be8b4290f7 0x2ce40bc860f0d22 0x5c408f81b71626) (w 0xe46764ad982de 0xc6434d86191a12 0x341e5ac887b1a7e 0x2f94690c5891089)))))))) (q (q (q (q (q (q (q (w 0x2d0c6364d2d83aa 0x349c3be8ca71082 0x1a445088cf68efb 0x2d64308860f11e6) (w 0x33ee67d88409423 0x13b26acc2eb1ac9 0x112a6b0c4450b42 0x15a42d28d6589d6)) (q (w 0x33941854d678ade 0x19456c4ce584e6 0x1ec01c406585d6 0xc646858d0919da) (w 0x2d6443d8a111a7e 0x109c0ea8ce500ca 0x13ac23a833b0856 0x112c2238959069a))) (q (q (w 0xa2c148856f14ce 0x16dc4f981091ace 0xe62da81930202 0x27cc032c56f1339) (w 0xe40c981010b6e 0x21ee13c8b9c8073 0x278613b8d2f13c1 0x186411b8cb11a05)) (q (w 0x2c4c3be869b121a 0xe40ed80649423 0x16dc080819313e6 0x238463586fc8073) (w 0x1d0c320882b1ab2 0x75401a8a3b1136 0x1ed42da88290516 0x1dfc3f38823104a)))) (q (q (q (w 0x1960c988211062 0x12ec6538c8f1481 0x28ec3834825897e 0x5ec03d86ff0de6) (w 0x209434d86190bda 0x1f1c098884093e7 0x21a44d8870c9483 0x3494698845f1112)) (q (w 0x64c08489f314cf 0x2b661d5856093e7 0x9f438bc717120a 0x29dc1864b9d87e2) (w 0x130253bcd59036e 0x31ac3864c8f84a2 0x34c422f8b431112 0x15bc4fd4cb18212))) (q (q (w 0x78c2b789ce9ad3 0x1d5c2244d6b9ad2 0x8c46b580649adb 0xe601c85b70202) (w 0x135c0be856d0a25 0x16d426f89fb069e 0x20ec12886fe80cb 0xafc0ba8131046a)) (q (w 0x20922b6c90d0bda 0x7f42b64d6f9962 0x1ef42c487c48adb 0x1864674856d1ae3) (w 0x64c4f98d6f0d36 0x15a45b0456d8b6e 0x15b24f9c5b510f6 0x7cc0f789f31662))))) (q (q (q (q (w 0x4242da89e103b6 0x11d201cc0390392 0x16e401c456d866e 0x6ec173830a8073) (w 0x27ce0e78a790502 0x1743a18c5b15f9 0x198c41589b10dfa 0x17641887b51052)) (q (w 0x2b9e24e812315cd 0x6dc37e89ad18b9 0x208c3da80350e86 0x316e418877f0fce) (w 0x1a6c23b861919d9 0x31762c4885e88ef 0x299a65dccbb10e9 0xf7469c4a678212))) (q (q (w 0x1e8a674cd37097e 0x33b61508bc30a02 0x316c4ff87391339 0x2bec2ad844d004a) (w 0xa245f185a718b2 0x9cc13e81d5054a 0x16ec676830b061a 0x161a39cc9710462)) (q (w 0x30b42258c83085a 0x13ac07380e501d6 0x6ec3d18d630526 0x66c2c88a7913e6) (w 0x2794225442d92e2 0x13ac2268c5b08c6 0xa245f1830d0b4e 0x1d0a616c2a1054a)))) (q (q (q (w 0x1f9c41187b5006a 0x3ac22588310efe 0x358c14984eb1ab2 0x66c2168c2d0f46) (w 0x25c42c882310e72 0x1dfe5f187a28e73 0x208e40d83df0e15 0x8dc31988e1097e)) (q (w 0x156c22689ff1626 0xc2c2d3824104fa 0x9414982a1054a 0x30b61188667000a) (w 0xc2c18680c70775 0x18c0e782a10a92 0x120454f82931716 0x112c22480eb0906))) (q (q (w 0x13ac02e85c1125a 0x30b40cd842d03c2 0x8c44b887390efe 0x1ecc675880e80bb) (w 0x278c60b8972885b 0x924122830b058e 0x10b468e82370482 0x186436f8d0b19f6)) (q (w 0x1df434d8693121a 0x9160c981091626 0x115a124cb8118b5 0xc3412489fb069e) (w 0x27ea216c2a10512 0xa4c44d845781d6 0x25ea216c5bb085a 0x27fc12481d315f2)))))) (q (q (q (q (q (w 0x1c012830d0526 0x10b40f18bc3000a 0xe402e8231048a 0x16ec08481930202) (w 0x10b6323844a8493 0xa4c44d8ce501d6 0xc2c5e282a103aa 0xe402e824904fa)) (q (w 0x92608481930202 0x2a4400780670679 0x2fca240c1d303c2 0x78c5a28b7d1122) (w 0x1cc24384050902 0x47c244892d02de 0x23840bc8d27199e 0x90411b86330bd6))) (q (q (w 0xa24151830b1a2e 0x132c11881cf0542 0xcec0ea40739626 0x2a44275847519ca) (w 0x10340f1844b088e 0x1cc149889b000a 0x40402e8231048a 0x92426581090326)) (q (w 0x156c56340738072 0x7845c58391120a 0x78c5798956848b 0xa241858ccf048a) (w 0x132c11881d30542 0x10344fd81e2848b 0x914149889b000a 0x157a240c2310b82)))) (q (q (q (w 0x8ac0f1844b09d6 0x226c17d800501d6 0x128418582a10526 0x924240807304fa) (w 0x40401c805d0462 0x25ea039c1090326 0x135c4ff8449083e 0x24b426f89fb069e)) (q (w 0x12066ac8d068493 0x214c43b80350ea1 0x120e3e288050f16 0x26b4386473998ba) (w 0x31743e28877107e 0x2d6423b8d3e93ff 0x2cc150830d036e 0x7541fb8c6888ef))) (q (q (w 0x233423a833b066e 0x2c4225844713da 0x2c6149800901d6 0x2cc23b84811641) (w 0xe402e80731422 0xfde08481930202 0x107c29288911209 0xd3c26b84490eae)) (q (w 0x16ec66783f713f6 0x40401c805d09be 0xfde03981090326 0x22c68081c10fc5) (w 0x12ea23bc2370466 0x11dc31988e119d2 0xc3418581b70482 0x11de11889f30542))))) (q (q (q (q (w 0x270c224841f13c9 0x78c0028025105a 0x40401c823107ee 0x31468f870a87ef) (w 0x12fc34d890d0472 0xfdc5338b131672 0x40401c805d00e6 0x120a240c1090326)) (q (w 0x74c23b845f14ee 0x8c466781e10162 0x40401c805d00e6 0x11de24081090326) (w 0x12061a784d71ad9 0x333c26584df08ee 0xe402e807307ee 0x11de08481930202))) (q (q (w 0x1c3443489b110dd 0x1c2a292c7c510ee 0x317429247e387ce 0x4240c9810100ba) (w 0x11dc03983f70072 0x1f1c0fe886a80e7 0xc340db873887ef 0x78c00282930542)) (q (w 0x11dc03982310326 0x4040c9810900ba 0x7845c5405d8072 0x11de26f848080e7) (w 0x12065798c0d15f5 0x1ce6075802515f5 0x1e8c59885bb13fd 0x76c0e481cb03e6)))) (q (q (q (w 0x9e408489e10072 0x317443948cd80ba 0x23340e68b6313e7 0x17401c81cb03b6) (w 0x27fe0758446919b 0x16ac4394a1195f6 0x2334226845f03e6 0x2c8202ec03900ba)) (q (w 0x1abc18588cd85be 0x9044874a6784fa 0x2c4c3be830b0d36 0x322c2df8a670582) (w 0x29de0458caa94cf 0x17401c819314cd 0x2e744164a678212 0x9244164ac78b7e))) (q (q (w 0x4041188a67158e 0x92602e80390b7a 0x299e4b889bd1805 0x17401c824913e6) (w 0x300c60786ae8493 0x1bf43cd882a958f 0x2b1c3578b3d0482 0x304c27784eb051a)) (q (w 0xc2a5e1c9710efe 0xb8c4868c0d98ee 0x29e425f81bb0d36 0xb8e1188b131672) (w 0x1741718851158d 0x92408481930072 0x303e26c84ec85c7 0x132c60bc477199d))))))) (q (q (q (q (q (q (w 0x64c5e182e30b7a 0x92402e80390202 0x66e4b8819a85c7 0x143c19983771555) (w 0x27cc1bbc2870f46 0x17401c824905c6 0x2aae0e58c1485c7 0x304a60ac1db13e6)) (q (w 0x2d8a62dc1cd0392 0x31de0e68c698396 0x316c4f98c1518b6 0xb8e01c805d05c6) (w 0x2d2e34883df1695 0xa3c53c84311909 0x304c56382c51892 0x113411889710b4e))) (q (q (w 0x123c2df8b42851f 0x2e2a60acd311872 0x28745a18033081a 0x5e469f849d091e) (w 0x19cc49b86190d22 0x111c224833f0786 0xf7460a80fd01fe 0x21bc68d83550116)) (q (w 0x34c45c088050f16 0xad40c98109051e 0xb8c22f844d00ba 0x2522147c2490202) (w 0xf5c0f084eb158e 0x20ac295848f1462 0x2b3c41888291042 0x16f427785710b7e)))) (q (q (q (w 0x8c44b885ab0b4e 0x28745678b80943b 0x113402e8109051e 0xa3e124810105c6) (w 0x924147837710e5 0xb8c22f805d0072 0xe45558c248493 0x21ca147c24905c6)) (q (w 0x9241478c5b18ee 0xe402e82e308be 0x1761768cf88073 0x15642ea800b0945) (w 0xc2c1528b8b1a2e 0x7540f082e90512 0x174428184d900ba 0x15642e8424983b6))) (q (q (w 0xba418582a50baa 0x12e412489f2851f 0x42408080390b5a 0x3404098880e8493) (w 0xb8e0bd81770116 0x12fc34d890d0471 0x20340fe808b07ba 0x64c41587b51052)) (q (w 0x20fc68287508a07 0x11d22acc81d10de 0xdae223844b06d6 0xe22bcc57916c1) (w 0x2fec2084ac78b5a 0x6ea5fdc0eb0ad6 0xc2c186807104e2 0x7542e780e701ca))))) (q (q (q (q (w 0x13ac55985a50526 0x2fec223844b153e 0x24b44b881db0b62 0x4242d78503182b) (w 0x92456380390202 0x152c21085d4984b 0x2c2420881cf05d2 0x1086075856b0526)) (q (w 0x152e0e782e91729 0x2c40738c8514f1 0x109c2a5829303aa 0xcec19b84290856) (w 0x76c2d7844706d6 0x16c421040b183c2 0x4241188c250162 0xe42d78503158e))) (q (q (w 0x265a058c1010492 0xc2c0fe863f0482 0x31c441488211476 0x16c42d78c150f6a) (w 0x132c60b850383b6 0x424058854b8b5e 0x92401c8ac70202 0x5ec62981788163)) (q (w 0x18cc1be85eb0cbe 0xc2c12088bd185e 0x331c434808b07ba 0x33d4402878b10a6) (w 0x140c4448d251a36 0x16bc0c9810903b6 0x117c22e84590462 0x40408480b10a96)))) (q (q (q (w 0x2c656382490072 0xdf62d88bfb1339 0x16bc2d884211339 0x2f021bec82d06fa) (w 0x16ac2d3858103e6 0x404084837c8843 0x2c456382490072 0x7bc2e7830a86fb)) (q (w 0x19022a5cb610a07 0x31bc62845cf9766 0x219c3e1883d0e9e 0x7bc18582c705de) (w 0x15ac4e781e30b62 0x64c2d7882d16c2 0x2d243db48898462 0x222644489f2932f))) (q (q (w 0x113422f842110e5 0x1612444c2311112 0xdf22c2c6bf17ee 0x40456380b11112) (w 0xe42d982490072 0x2c65da86408073 0xb1c5cb8c510e6e 0x1db41458b2b0616)) (q (w 0x34ec63641018b6a 0x2c4c3b282c70ae2 0x16dc18585a50dda 0x40413c850d13c2) (w 0xe43ba87590212 0x1bb2124c0390ee2 0x2de41ef858313c2 0x42469984bb097e)))))) (q (q (q (q (q (w 0x2a141e2437d8072 0x70c34f83ff0112 0x148c09a813307fa 0x23b43738b7108f2) (w 0xe0425d8691126e 0x137c2db876516f2 0x7f43b187550eba 0x1d642da876d19a6)) (q (w 0x1d84124837d0ee6 0x22601c87710072 0x9041b98d2f0e6d 0x1dbc29589bb1536) (w 0x1dd43ac8c190267 0xe43b0876f07ba 0xf7425f869512f2 0xe43b080890ede))) (q (q (w 0xc3469a8b968113 0xc344f08b96826b 0x1bb401c81090493 0x2240c681991a82) (w 0x111a044c0390212 0x148e2d3837d8ad6 0x11543b1845f0ee6 0x22601c8089089a)) (q (w 0x4d637681b70269 0x4022c1c1991a82 0x1dc43ba85b510f6 0x4d2080c0390eb2) (w 0x2b7c099873707ce 0x1a6c34a85ed12f2 0x1db43b28b790976 0x1dbc3ba85b50b6e)))) (q (q (q (w 0xe408087590ee2 0x115429187628203 0x4242c18101089a 0x141459841018072) (w 0x35ac099c1c904f2 0x40411885b5123a 0xe43b880890072 0xe4080877319a6)) (q (w 0x171c1698b4c826b 0x1b7c5bb88c7136a 0x1a5434986e712f2 0x160e29584bb0d22) (w 0x2de448e840b13f5 0x1d542da876d0b06 0x1dbc3b987750ece 0x117c3b88cd309be))) (q (q (w 0x92437645838ee6 0x160c0c681991a82 0x4240448101026a 0x1dc2044c0390eb2) (w 0x22604485ad0072 0x222080caab14cd 0x245a01cc03912a6 0x348c42c8b251986)) (q (w 0x16dc0998ce50afa 0x16d46b3850118b2 0x9c414587288113 0xb9c39441358616) (w 0x4d457387111ab2 0x1cb439789b10dd2 0x4d601c87190e6a 0x1c2416a807b1335))))) (q (q (q (q (w 0x1f044328b190e9a 0x28ac256424990e2 0x1d2c383812300f6 0x2b9c37545838f7e) (w 0x1a7e29587a50de6 0x7f403d89230959 0x160c34f87c70e1e 0xc3412081b90492)) (q (w 0x34622c1c9f10616 0x25fa35fcc6305d6 0x1afc58c874d0162 0x2c643887c110ca) (w 0x1d7663182eb183d 0x211c3ae80350e95 0x1efc43587f90f0a 0x318c17581d490f7))) (q (q (w 0x1bcc57e86ea9113 0x1a7e34f82511a1a 0x48c03d82511335 0x1a7c3e387530e1e) (w 0x88c18881b90d3f 0x21ec444828b05f6 0x4d42c182c70162 0x22604485b512e2)) (q (w 0x4d639482e70331 0x22240ccc28b05f5 0xc341888223026a 0x160e0ed8971031a) (w 0x22601c81db0112 0x16dc37489ad0e49 0x6dc38848c784fa 0x1cbc4d88ae70dd2)))) (q (q (q (w 0x1cb4186830b118e 0x227415e48c78b6a 0x245e24781310976 0x245c491c5b70e49) (w 0x1cb40fe88c7058e 0x16d401c87190e6a 0x35446b48bba918f 0x2d6425d869b0bda)) (q (w 0x27c42da80890b6e 0xc2c120830d0372 0x21640fe891692ff 0x318c17589e3164a) (w 0x31446844917858e 0x18642f68d511ad2 0x245c5ac84bb0d36 0x25fc43d82c70112))) (q (q (w 0x76c2db85b5118e 0x1ba44f081348113 0x63418683110446 0x1c0c63181d4826b) (w 0x26ea463c19519e6 0x2c2c36286e50966 0x1afc592885903fa 0x9041638c630eba)) (q (w 0x63418683110446 0xc4411188c704fa 0x6640ed818d061a 0xc341888223026a) (w 0xe4044818d032a 0x94449240898b6a 0x1d320ccc07b095a 0x1ff43c3884b006a)))))))))) (w 0x259c8710f82 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(11,1425454),(17,73147945028897312072679567),(26,309515235402071383255669792797),(28,106113475665945),(30,91284894117785883143168044),(31,827043686533867342118183862342),(39,584376614251204040031361687691),(46,139104395731117),(50,74962367014717750467289295),(56,9334975834338937225364),(57,127003392032854),(68,5111768928801901005361993040125983),(82,117660630597718),(88,23021327195921911533717712864120767906758032482336),(93,941344690694856838),(95,71334740848004539675189385),(98,8855491099955487432747),(107,132504104640687),(113,8117414157133615882380),(123,972894629648343176),(125,14228357269),(128,9298280542513911046331),(138,815239504021627016),(148,117570471193471488694116358),(149,122407096840658888262115334),(153,9298244509318174482601),(154,623980117333528512133014421520),(155,1338782645162543749576811622776838),(161,842260551023247446),(166,878304192523108507),(167,981886983952629915),(168,3383639),(174,9335016373882610393174),(190,1053962174002225353),(192,72845418363038630533013646),(193,720663362090983566),(195,788217906391629969),(199,37782289436116795466686481),(204,4169360503266238259217),(205,1135044011537334502),(225,23757373539),(227,14905419600110310195234),(244,16616688727486171559200521059907477510),(256,10994736881380184383498),(266,212523165492200682788326650029407069528578917757329434),(269,16644980823),(290,2765621837996716737131213013977381091379167279),(292,343044507442723927354699666677722037739551),(298,18777373889419200718953653516160606242),(300,1058459725644046478),(302,2271877479334687806636249575604240),(321,1080969475564880016),(322,297140974198442139580014854178),(327,1139543211641413813),(332,4612082370932482768925),(335,63140865398122214537117884574230708290),(369,5801308950768048777592174132060182),(379,1135012671898730652),(380,76473561164692741804105885),(384,32341164021669329658839087),(391,106115489857585),(393,80273610948675),(394,12027664488512367419398),(403,2974049),(404,14794739153262386675778),(410,136904567341208),(418,2028466291749516060052333485178886),(419,827042477460455760500823244872),(425,1040445877024571527),(426,127008090284167),(427,70126220951341723301773506),(428,1035941177416278150),(429,69521130771167260737863874),(437,1117010919316668568),(440,16711819465),(441,8855148803289835233310),(443,76171514204273412018757800),(446,134704671678650),(449,2535581007247792619714919440703520),(450,262473514573395310948597170186),(451,2434149150677748454006948261855266),(453,1058460275534569670),(455,1058466322848465038),(458,981897982156300426),(459,1053962173263995018),(463,170161124152283496592122683575818258866208),(464,132504641470601),(466,1135043460169924701),(468,1026942225639629000),(470,1558295504352665629),(474,72846193342493847952310448),(479,12322906976431257542726),(485,66499000721098271890817167),(487,7933036814230610911367),(496,1089984369185923153),(502,1135040712935071945),(503,8412670175645416308881),(506,1085494517279621265),(507,9298212957725321977899),(511,14942159955973048975366),(512,264946977058585738679398146062),(513,1522263958689046546),(516,118761685950611),(520,1089990970819895442),(524,27505460743210812423012383),(525,37782289530702285125320736),(526,2515296122368525333366585419956258),(528,76473745659171570814763182),(534,136355079971026),(535,465519862336850895076083253388),(541,53199119357155448965939336),(542,56220806410612453339824159),(543,10551929462364255281166),(555,127008023109779),(567,136904701452441),(571,9150666051479267893455),(576,73148498525821505893679250),(577,76171477058537498595295263),(578,120410684514446),(587,15052993575241854238749),(591,4624931667823237017415489095368844),(592,132504104444049),(593,9335079443521531822237),(594,86441553765684210439553055),(596,995415378980602012),(597,138553297944732),(598,1585329197147226129),(601,76171181910632318705598495),(604,139104932995265),(608,309519165923766793322409361440),(609,114363102478351),(610,15089733908562725388294),(612,16242229475),(613,16242262243),(615,125903880405126),(619,125908511481958),(638,62481017768964913116192491671568973864),(639,106115020087453),(641,139104664166569),(644,136904701575337),(647,1080992019110232232),(648,1117020816129196200),(649,74962256293719262832951494),(654,209463139827744),(657,136903694934202),(658,5111781310923889586304007423778847),(663,4612208484366701273105),(667,2271899778577775247328590166507564),(668,13429788191944845393964),(669,109411771653779054783848495),(671,623997044324478273214184030380),(676,1135039063399415980),(677,9335174029561080324265),(678,76171219020335037466517712),(680,13578388967448719728672),(684,5030631858818529177854043977154591),(691,136905506881751),(693,16443400378),(694,1117012018358452376),(697,4612231004564197179424),(699,1058460275534053515),(700,1139547611231813862),(705,5111783787710551872859376531546136),(706,1117027414004392116),(707,1135041812513849524),(711,213863065501782),(715,13577366650333239771184),(719,544986136809275417),(721,106115422748829),(743,173179256111136),(744,139104396050625),(747,14351864145614343323654),(748,8486466158039661658246),(749,14499438098204019736582),(750,1683603422718953213516427619811334),(751,14315123789751604543522),(752,14499591230488700059682),(753,14647165183078376472610),(754,15089887040847405711394),(755,1878104952422088730),(756,3023169),(757,3514655),(758,3547451),(759,309519165923766794971811274812),(762,3318025),(763,1035946125889749135),(764,3481873),(765,3547409),(768,3449113),(769,3547417),(770,85771571175457),(772,3416349),(773,3514653),(774,1085494517682217105),(775,3383583),(779,136905573982361),(780,3547423),(781,14794739135668052885538),(782,14499591248083033849922),(783,219910379454550),(784,215512332943446),(785,222109402710102),(786,788217906391629963),(787,3186987),(788,3219755),(789,176474837868586),(792,3481903),(794,4169432579003291918350),(795,118761685901447),(797,3383611),(798,238048294428714),(801,3121467),(803,16644907207),(809,3547457),(810,3219811),(811,66498926925102680015872140),(812,3219787),(813,3285319),(814,14942313105852063088706),(815,15052993570294320398402),(817,1135044011537342695),(818,9298244509318241714379),(819,1121528814004191366),(820,124804368777350),(821,34156139369251542462447686),(823,3481935),(824,3514703),(826,30226318708694410943070226),(828,80273610948709),(830,138555109851260),(834,2842945),(835,2842911),(837,3514715),(839,107214464712872),(843,3023201),(844,711649014735487006),(846,1035908187906162790),(847,23021327130581881042992448363791912831383631036447),(848,16644751547),(849,3383655),(851,972894078214807688),(852,1860046026913169450),(853,32644945066125572801159182),(854,32342381650910976496189482),(855,106115422879917),(858,87971601719431),(860,133050705985670),(864,1080944184179867760),(867,36272091504896278249619508),(868,5111783787106199801156788234608834),(869,702641815480746012),(870,1116972981198831736),(871,1053922586415644778),(872,657604719695413264),(873,396360199998488593),(874,3449209),(875,2842959),(876,1414199008578461725),(877,15436464265),(879,3416445),(880,1085489020191482032),(883,3383659),(888,202865801560096),(907,596757829619378413292138127536),(916,810742502202212376),(924,8929260075601551114414),(927,109411771653769707727052827),(939,74962256293719262833090758),(942,70729281741940957694337130),(955,616566985867709920896671506464),(958,871585959134110393705593700384),(959,138555177189608),(967,1121523315976560841),(970,16711065705),(971,1589832797848731696),(972,13577312604388663779376),(973,4169432583401338306577),(974,1562782060006162458),(975,1121528813870399686),(976,1135041812513890484),(977,1135044011537268916),(978,4169450597799847788561),(981,14020647011082119643196),(1009,133050571563089),(1016,1562766664964194318),(1041,133054732566609),(1042,7140032174809371055856117673746464),(1043,9187528005075795230806),(1047,20771215905378286088261154794421739554),(1068,1135006073687965820),(1084,864786795631353905),(1085,41875428428974088259428187672303370271),(1086,1026942225639678146),(1087,113813011112078),(1088,2629919),(1089,1117019161626460249),(1090,14020088505352482938909),(1091,1292568831210160160),(1092,8412584596254762442905),(1093,10551947470165694996502),(1094,708176663915671796788658446358),(1095,932357836364718222),(1096,1117012018828288152),(1097,8412692696941886718105),(1098,3383599),(1099,1585315452715278367),(1100,2892063),(1101,41875570457836004396980792918523772959),(1102,2892091),(1103,1080990364070625361),(1104,1080950781651853342),(1105,1040456872678252686),(1106,8412692696942356586638),(1107,3481963),(1108,309519165923712734181814820878),(1109,11806425149669892284448),(1110,1080983767806247005),(1111,225322920576877649162462814222),(1112,1585329197147168785),(1113,16644882646),(1114,10551947470165694996494),(1115,10551947473466041819150),(1116,614091710584585833374241325254),(1117,37782289566731082144284704),(1118,11142315338119512449038),(1119,24181431311140196295327758),(1120,297136440726627609514198237250),(1121,14020088512500382261301),(1122,132506722082992),(1123,58337017233056073467043871),(1124,13423018121),(1125,96718677547955175890878481),(1126,8929093430319905079464),(1127,1364608281359892494),(1128,19647258443765338347929626),(1129,4611978784842518446111),(1130,1121528814205984944),(1131,105559961894958),(1132,136904768675993),(1133,3121505),(1134,3357703773920434716701),(1135,963850593868234838),(1136,3514721),(1137,2892097),(1138,176477790928928),(1139,2744623),(1140,157786093256736),(1141,3121473),(1142,3383643),(1143,2892123),(1144,2842939),(1145,3416379),(1146,1292566082363932698),(1147,981864992377716826),(1148,3394561233270834855965),(1149,1134987379708313724),(1150,864771402066083904),(1151,837749804301860922),(1152,9298010295745849467036),(1153,2028448957264014187371642338213922),(1154,1040449725382910154),(1155,157783140196366),(1156,176474837868558),(1157,684627416971264024),(1158,3547439),(1159,238047489024014),(1160,9187564043225576104141),(1161,932333094467485835),(1162,932341891634380959),(1164,14315123807345938333762),(1165,136353804664890),(1166,136353804435486),(1167,102815075917971),(1168,869282149525782664),(1169,133600864059416),(1170,194067023912974),(1171,3394597262067920928800),(1172,120411020517523),(1173,96217939001483),(1174,1761475),(1175,113811198828698),(1176,132504104698031),(1177,309519165923766793321067053073),(1178,2398346971951317385230),(1179,3383631),(1180,2892111),(1181,1589814654229069838),(1182,3416411),(1183,1040449725382910094),(1184,23879015370781403396653070),(1185,24181431293125797785845777),(1186,1085473625686253728),(1187,3210093800228508655630),(1188,62871780463815627174445190),(1189,1035945575462789254),(1190,1134992872366907451),(1191,8486340029205837258813),(1192,1089973374874558525),(1193,12550651934),(1194,12885770304),(1195,1026938926433157255),(1196,118207299010694),(1197,927821796849270862),(1198,842269899086741643),(1199,932347939015483531),(1200,1771099117852869967886),(1201,87971600752655),(1202,309517654212968340240143351840),(1203,118211795427475),(1204,74962293209726508034556072),(1205,16443195538),(1206,16242229462),(1207,8486340030308973068315),(1208,2040037),(1209,1711436585662898236),(1210,1080978823158759568),(1211,8855414550312466382990),(1212,3481969),(1213,8892357580805304344770),(1214,131955691233424),(1216,2398328957552807903246),(1217,87421711761561),(1218,37783211921949166198521888),(1219,87971601817747),(1220,5111781311226231937892171847663784),(1221,720663362090967179),(1222,411077715929231053555777641852316170731526),(1223,132506990542897),(1224,1360145915297783822),(1225,19647258394225192691040270),(1226,37783101309053561758679057),(1227,981886983817895994),(1228,1080959577744744497),(1229,32340979549718945017839630),(1230,126458267320526),(1231,623994624701744420907103101084),(1232,9298244486775166017692),(1233,9150422825756194070571),(1234,133605160050901),(1235,113810192195719),(1236,32644945066126123295170586),(1237,103915594293390),(1238,37782289566727782803955729),(1239,3416427),(1240,37783101309035418944266257),(1241,1080943079768596527),(1242,14020088508102268911676),(1243,12885639232),(1244,118761685901513),(1245,13577366650333239574576),(1246,132504104689837),(1247,114363102093451),(1248,7084252354570109820987),(1249,14430126215),(1250,5111783787106199801156788100366530),(1251,936862535503962271),(1252,114363102478471),(1253,792729752087675019),(1254,12885917760),(1255,118211594543239),(1256,7084387452663326171179),(1257,16711876713),(1258,113812541137055),(1259,16712106089),(1260,94908720584037112887296060),(1261,1657386792527913033),(1262,8412683683694915035271),(1263,297140974678057501441261060148),(1264,76169447916696539921318033),(1265,8043649714780571410522),(1266,129206845071506),(1267,11806479192865420607517),(1268,4169378540207890579470),(1269,13356005721448725102666),(1270,109412682498185),(1271,1121528813870252208),(1272,106115489833113),(1273,16644980966),(1274,3246987262537337356302),(1275,309519165923712737481087778833),(1276,10551803340134145040406),(1277,127008023134415),(1278,1558314196654440474),(1279,14497276051),(1280,3394610785512663023642),(1281,87421443252366),(1282,986376289995956366),(1283,716158662683533451),(1284,3246987288378746650656),(1285,3246987262537337356310),(1286,4169450606598893985824),(1287,1585333594590093344),(1288,73148498561854700959154310),(1289,106114214789265),(1290,139101174227101),(1291,106115422724249),(1292,594277112176844778403193421855),(1293,37782916774043986778587161),(1294,2810232856133837415561695750179652982348103727),(1295,15201049472919740842016),(1296,106690913674791253176475662),(1297,1121528814205984976),(1298,113813011087441),(1299,8634058125577939419334),(1300,11806479223652350337056),(1302,13577312604387052888111),(1303,190771442090016),(1304,37783212016548400826384464),(1305,127008760471623),(1306,1121530463808970968),(1307,114363102445703),(1308,2515266397298923014271456770277404),(1309,11585037213481465929759),(1310,114859759342597481028821024),(1311,131957033582792),(1312,9298140900131283918875),(1313,12765561280205473407007),(1314,117269494144196338226946082),(1315,184174372323360),(1316,27808245686013319186735121),(1317,136905573965977),(1318,87971601801355),(1319,10551893412126692425745),(1320,100953275899622720008749135),(1321,9298244509318241714380),(1322,123617277192009961460531234),(1323,9187573055923462799573),(1324,616566985867709920896671514656),(1325,127008090284233),(1326,37781330205425513064038426),(1327,8117414157133615824923),(1328,981886983818403975),(1329,623997044324487282064988283088),(1330,932332544577454225),(1332,106113609998385),(1333,12322888955985366491143),(1334,9039881945960323194897),(1335,60147454136610015368790030),(1336,69521130771167260804972683),(1337,106662426960010),(1338,2434149150677748508063339809095720),(1339,32342123337922956795043869),(1340,8855306445777454497936),(1341,1085473625619144864),(1342,13577366650333239771216),(1343,11806208973589042167833),(1344,122105197422654854925770786),(1345,544757697290793403921059741836),(1347,3357703783264471457818),(1348,9298244509318174605513),(1349,235851418894416),(1350,1085463728873414798),(1351,106392593294463480296775710),(1352,1085494518957662409),(1353,1558361475721682970),(1354,981870484633411611),(1355,132506990485680),(1356,454634856505781752285016908601761049657410),(1357,4612172451171568713757),(1358,616566985757421333402327842989),(1359,9187505488733838868674),(1360,37782289530702285125312529),(1361,1585335794150318160),(1362,70126220951343373106135234),(1363,9187505488733100589209),(1364,26599578125296231761788953),(1365,1135044011537342633),(1366,11806479192865622130720),(1367,128108608553175),(1368,11806479192865622065184),(1369,139104932921525),(1370,100953275899650754803785802),(1371,972870438983245969),(1372,136905507012835),(1373,27808651554918638796890143),(1374,1085463729074946190),(1375,136905506881717),(1376,70730204160228680669446282),(1377,3394610785512663367712),(1378,9298244509318174679241),(1380,113810192195729),(1381,1089984362675576847),(1382,9039931532844889342146),(1383,127008090284239),(1384,106115020095645),(1385,936862535503929483),(1386,14430027859),(1387,118761685377159),(1388,1085481873164558512),(1389,1085497266528559277),(1390,11142342353119804006414),(1391,94905289007702009469853725),(1392,1080969473886650401),(1393,86871888756769),(1394,15385066492665633562655),(1395,37783101309035418944266269),(1396,968388282986668167),(1397,75264635327079108692246722),(1398,941365585442832528),(1399,8929206034605582467207),(1400,38884584370724171464149310769110007942),(1401,8929260061855977717903),(1402,1035946125889749126),(1403,972865490979594387),(1404,118211795869831),(1405,8929260061855977717894),(1406,37783101309035418944249882),(1407,1876088),(1408,1062978720112394410),(1409,8855432564711244300430),(1410,8929210533806894891142),(1411,15638126793),(1412,74962330022141614280081554),(1413,238047489024042),(1414,9298028310144358883484),(1415,8855301942176215605295),(1416,720663362090942603),(1417,927828394320977935),(1418,3246987288378746339342),(1419,105563720646689),(1421,1585335794216992797),(1422,1504264403250921486),(1423,7600923336362504347663),(1424,133052987965608),(1425,1026926829993599151),(1426,837768498281513018),(1427,96218006151303),(1428,7158129430352400441490),(1429,8892199937224012447774),(1430,864790096045736000),(1431,7084337941660231131200),(1432,9298244509318241452204),(1433,873794545648812175),(1434,87421443252359),(1435,1089987672217706642),(1436,131955220938833),(1437,1135024764043100249),(1438,118210789073042),(1439,1117012018761105560),(1440,1116978479696125980),(1441,1117012564556595289),(1442,1117020816129319080),(1443,623994928445985477490598428826),(1445,1589814104137277454),(1447,8966153565948462915718),(1448,788217355763310608),(1449,1089990971020689543),(1450,968361340858146959),(1451,62266099893248066233385094),(1452,138553096110173),(1453,12550602776),(1454,4464621031972453687313),(1455,8892141388779454971934),(1456,136905574187238),(1457,76171514204273412019093684),(1458,959381633421082768),(1459,1585329197416046624),(1460,8892141388778314014750),(1461,7969898751338826858641),(1462,16979836958),(1463,8043492043707663343646),(1464,12765628834750780792858),(1465,8892357580805304238225),(1466,157783945601050),(1467,109412398870107956040917039),(1468,1135026963468754974),(1469,8043694749126906568850),(1470,14497276039),(1471,74962293182682366792278184),(1472,136353804386393),(1473,9298212923638247186507),(1474,133055068455092),(1475,986394981693612166),(1476,963883580156223566),(1477,80273610948694),(1478,118761685475475),(1479,1053925882802675799),(1480,133051108237399),(1481,139101174358189),(1483,7121294485151041167390),(1484,8634058125027780444298),(1485,37782289530702285125320733),(1486,596757829619378413292070903953),(1487,136903627784393),(1488,127557711364185),(1489,7969961806132126359696),(1490,86871082803233),(1491,75264044959197960802418869),(1492,1121528813870096557),(1493,7121253957702868148336),(1494,136903627759817),(1495,126456320155706),(1496,37783211921949165929889821),(1499,9335079428126758240424),(1500,1135020365459718225),(1502,1103514962096283790),(1503,1035946125620723795),(1504,8929260061856380600488),(1505,343046002986612181802774328635941901221920),(1506,16175112368),(1507,8486475169637231820934),(1508,37783101309053563033845792),(1509,136905574187183),(1510,864776894657339417),(1511,7158129430351393734795),(1512,125355869667475),(1513,9298276032309361516649),(1514,10738720915),(1515,981863889845329936),(1516,136355750281306),(1517,986394981693505670),(1518,8486470663288892276904),(1519,106664373141642),(1520,7637740263321761865758),(1521,16712007861),(1522,1116991675178483832),(1523,8671005660219421343883),(1524,113811198828682),(1525,37783101309051361862877201),(1526,107212182732886),(1527,12765628834200420999194),(1528,13355924648408021327914),(1529,9298244509318241714317),(1530,1135012665455501376),(1532,1049431082355728518),(1533,9187568539678377926842),(1534,596758433196655324194147631256),(1535,62871780364736984255660168),(1536,1026926830597660840),(1537,125356876333224),(1538,106115422871725),(1539,1135041812513841332),(1540,9150566931049000927325),(1541,1002758937318736161087940681743),(1542,1360193202954821646),(1543,127008962789574),(1544,125356876333191),(1545,127008895361196),(1548,10604068894),(1549,9298262528113724022964),(1550,15771828248),(1551,1053941280395296874),(1552,927840490828922958),(1553,85772108693537),(1555,86446239585456102966550542),(1556,711654509138894875),(1557,74960263707514004272578591),(1558,5050919227134657743432666440917024),(1559,24181431311148993462222862),(1560,73148498458255965805674656),(1561,264946673646399610962649014289),(1562,173176302985258),(1563,1085495067438088337),(1565,11806425149670160719904),(1566,616563963442935349424070164674),(1567,27808651491857247890653210),(1568,6936696433977169379421),(1569,86441553675605619815735313),(1570,104576031414278396255363103),(1571,14942425704639981224002),(1573,529886699713699103678827380822),(1574,15053106169082238533698),(1575,1585386371215269919),(1576,1414189110893436975),(1578,1585335794418712608),(1579,932341891634380939),(1580,136905574195431),(1582,16242229369),(1583,30226429398166052790698002),(1584,7896075762190894997590),(1585,106115020071065),(1586,2535548816574497813501294384840738),(1587,9298262498974652268700),(1588,76171514204273412019093673),(1589,12987070839973459787793),(1593,111225787599529898594918417),(1594,76473450488747293545136322),(1596,122406174417886809864421391),(1597,1139543212648169648),(1598,264946977058585754074440089626),(1599,2434136767347830231678982132613144),(1600,616566985757421325704538464401),(1603,1121528812259319953),(1604,788225053955334286),(1606,10551893420373096783894),(1607,2535581007247497570897177421807633),(1608,139104932790453),(1609,972870438513442961),(1610,1139543210835968173),(1611,1085492866602901649),(1612,136128068075627420567365118791552516448262),(1613,23878683284360327426474001),(1614,7600923328665922953231),(1615,34156139315207796238442528),(1616,62266763971508573785415695),(1617,4169432585602442068000),(1618,12765709907790410670106),(1619,1135026962529230864),(1620,792357796324418850233786949664),(1622,3394610784961363705887),(1623,37782289526198685497942033),(1624,7140032177227444056014260604764185),(1625,136905372786904),(1626,15571148995),(1627,73148055569713327677636639),(1628,76472675437228434505547921),(1629,138554706722909),(1630,66498483964537087903039633),(1631,321263112565330333312722423503567937839244),(1632,264946673867810079443064709137),(1633,4612095893826194112543),(1634,623996741243968661483354849311),(1635,9150639005139001606187),(1636,122108185952827929656680482),(1637,14020088505350335438901),(1638,62870046285209169762017416),(1639,16644980950),(1640,8855491110951476633678),(1642,136354878177310),(1643,927827290380312609),(1644,539769061058762446553242501160),(1645,1135035763588415581),(1646,41875144472763757057525538908229812372),(1647,118758598508697),(1648,864776894657339423),(1649,864776896603971648),(1650,132506721984685),(1651,8633945489401927565418),(1654,623997044361412272317235839144),(1655,9150639005135377129515),(1656,3357667726979594690574),(1657,85771570913311),(1659,6369300612288459218998474782474287),(1662,1080963428250927248),(1663,132504104411281),(1664,7600896314764337471503),(1665,8855364976073895190575),(1671,105563317084191),(1672,86871619674145),(1673,1135043456009175133),(1674,85772107784223),(1676,1080962878159519856),(1677,1117005967486820430),(1680,15436914809),(1681,981883686357368922),(1682,1116994972370542650),(1683,106394622638973023098208288),(1684,963853892805378081),(1685,810742502202146832),(1686,1117019163506081960),(1688,1135043455740772441),(1690,106114214764689),(1694,381160117260342301880228378392609048100870),(1695,106394622792125097779626016),(1697,86871620321313),(1698,41210936227036732788210362478192197664),(1699,41210936227030990205973649263390228512),(1700,126458468679770),(1701,138553901891708),(1702,1035911484024758359),(1703,136354073329754),(1704,6369300612288459219013869958823983),(1705,8043708236831480209423),(1706,9298240005716868702286),(1707,136355549724784),(1708,106114483200145),(1709,136354878570574),(1710,940910601039015841510602686524),(1711,14698528846),(1712,75264672216062556972400838),(1713,98967590600824),(1714,128108608544978),(1715,136905507004631),(1716,133606166683855),(1720,136354878406714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc4348ae70ea1 0xc2617d83088d7f 0x1c0437780350dd5 0x66438786f30dee) (w 0x8c453c81b50966 0x1bbe15082fa8967 0xbac59046f78446 0x1ff663189f10e03)) (q (w 0x309c39d81250f6d 0x1c2c03d891782f2 0x2d6425d869b0c32 0x16ec39881db0ffa) (w 0xc324bfc0390112 0x63467988c705d6 0xe43988cff12fe 0x1bba4bfc08903b6))) (q (q (w 0xc3418882230ffa 0xe439884b30372 0x28ae6318b208967 0xc3418882230e9e) (w 0x1cc4259818d0322 0x2240ed803912fe 0x1f0c01a874e8967 0x25fe4008789109e)) (q (w 0x1ff457187fd10ea 0x76c01c873119fe 0x1ca2542c08914cf 0x35640db8ac795a2) (w 0x26c457386e90e22 0x1c6439a872f0e5a 0x25c444489f095a3 0xc4413886ee9633)))) (q (q (q (w 0x2d260c8874e8ddf 0x9244bf81990e1d 0x1a7c05841998482 0x66418582c710f6) (w 0x2c601c8ad10ffa 0x6e40ccc6ef0619 0x2a1456887fd0162 0x2240ed84b30072)) (q (w 0x2a1456887fd1692 0x2240ed80390966 0xf0c51985568113 0x18cc44a86710d76) (w 0x206c04583dd046e 0x2c6667886d08ee 0x90430885e70615 0x7f40ca8c331886))) (q (q (w 0x29dc68d42498262 0x1ba42508b9d1682 0x1c945c08249026a 0x34aa09ac7190e5a) (w 0xbac4f18b250492 0x12ce63189f10eba 0x20fa2f3c56f088d 0x1ed2338c4531856)) (q (w 0x20a437e88210492 0x2b8c2f386710d3f 0x4cc09a8cff0966 0x32cc01c85b50b6e) (w 0x318209ac089089a 0xbac5f284531746 0x11340da8c6313e2 0x1d440c7883e8967))))) (q (q (q (q (w 0x63e43b87c50e1a 0x307209ac13514cd 0x2c6425946718072 0x12cc6ac8a2a8967) (w 0xc2a259c5b503b6 0x46a153ccfd054e 0x161c0f08431005e 0x76c377c231054e)) (q (w 0x11bc22685a70b6a 0x1d7604481350ce2 0xc44186822318cd 0x169c3ae88218372) (w 0x22433884b3089a 0xbc07b82928ebb 0x111c52d80eb13ca 0x63c229882d06aa))) (q (q (w 0x76c259844d0b76 0xbc151811a81ef 0x3dc338418f8526 0x3de3ae85b50112) (w 0x12cc18686f70621 0x109407d44b38372 0x3da07dc4470232 0x3de04486710966)) (q (w 0x20e437f89b10f6d 0x2d6421e8a191082 0x14245688b190b6e 0x3dc09a8089089a) (w 0x1ed221ec0390b06 0x1bf4259c8311362 0x137c21e88271052 0x113407b8d670b56)))) (q (q (q (w 0x9c417d443d8112 0x6e4188830d04e3 0x2b4458c8abf087a 0x4d4044844d0a12) (w 0x169a21ec03901ee 0x2b442d585070dde 0x4d4044844d0a12 0x208421e803901ee)) (q (w 0x14242d38ad11632 0x4d4044844d0072 0x26c4374443d81ee 0x1c6439a872f0e5a) (w 0x1bf4259882a8a0f 0xbc35344b39052 0x76c5d1834d036a 0xd542238449080e))) (q (q (w 0x149422985070966 0x27845684583889a 0x3dc21e85830ddf 0x1bde01c8089026a) (w 0x14ac37285950b91 0x34645f281fd1616 0x9dc60f8b2510b2 0x27c418882c70482)) (q (w 0x1d766ac81b918c6 0x1afe43b86bf0f89 0x1d0c4188ae70f69 0x1afc22988291056) (w 0x6e43ae80fb81f6 0x113401c85830dee 0x10f407b81350112 0xd34075818e8b07)))))) (q (q (q (q (q (w 0x12cc1aa8449088e 0x1134292850708a6 0x76c3fe418f83b6 0x63c37781b901f6) (w 0x4d407b843d0b06 0x22601c8089089a 0xa942d3846b12d9 0x33b418582731ac6)) (q (w 0x3de2c885b51556 0x66a07dc97116c5 0x8c433880f70b6a 0x16d44f940f78112) (w 0x3de04480f7026b 0x78a0c7cbdd1339 0x7c4353443d804a 0xc420f8c447080e))) (q (q (w 0x149653c850783de 0x1c9c68a80350e21 0x2b1a2c1c71d0e2a 0x19c60db8d5913c2) (w 0x72c0e482770611 0x248a35fcc310613 0x1cb438c86e90492 0xe4338803901ee)) (q (w 0x1c6439a85830e62 0x34840ea45838072 0x27c41758d2c8ce3 0x141a377cb190516) (w 0x358a377c6ef036a 0x1bde14586718ce2 0x1bbe2c180890ddd 0x1fd442180350e91)))) (q (q (q (w 0x1c563de88630f06 0x11ac0c7856b0b4d 0x163444d84b2831f 0xa2c2c180f7031e) (w 0x1bbc57182310e2a 0x162424140f78112 0x1bbc571871501ee 0x72c58640f78112)) (q (w 0x3de37780f70397 0xc3418882230ded 0x3dc0dc83090372 0x3de2c180890dde) (w 0x1ff2184c52b10cd 0x3dc2c181b50a0e 0xc2c61682808967 0xa940e782a10b4a))) (q (q (w 0x22411881cb1782 0x27cc2598ae301ee 0x1afa0e5c0f70112 0x3dc25981cb0372) (w 0x22604482310b06 0x1b1407bc3e71375 0x9dc585876f0dda 0xc445cb82411656)) (q (w 0x6d40fe8c6313e2 0x1db43ba80390e26 0x72e04487590b6a 0xa066598a6d18b1) (w 0xa043b783731329 0x9c2140c49d0dda 0x9c618683110516 0x16d43b682810372))))) (q (q (q (q (w 0x1dd43ac873705aa 0x24746b487608503 0x1d946148c3f0702 0xa042da876d0b6e) (w 0x72c39b849d05aa 0x1c4c2da876d03fa 0x2243ac87750072 0x11ac55788d88503)) (q (w 0x224140877086e7 0x11ac0f8818e8503 0x7c62c68762831f 0x16243b9418f831e) (w 0x12cc0c7876a8967 0xe438982310396 0x1dc404482810ed6 0x16b439840898112))) (q (q (w 0x2220c7c0890072 0x27c439881cb8b5a 0xa0601c808905de 0x752177c2510f35) (w 0x20fa259c2e904ee 0x1f1438682490b62 0x12e467f85af19ce 0x20f2124c5c30a9e)) (q (w 0x5722c1ccb70922 0x1d3c2c1869f0372 0xdcc23b855882bb 0x16bc26585b102ba) (w 0xf744a3415d8492 0x926436881b0116 0xa040c781cb02b9 0x11ac210415d8112)))) (q (q (q (w 0x72c0ae89f312da 0x5761188089031e 0x1d404588a31035 0xafc31f86310472) (w 0x219c3a781fd0246 0x164466788510f86 0x72c14080890b5e 0x72c0ae8c5d02ba)) (q (w 0x1d1c17684b282bb 0x644679830d0622 0xa04044815d031a 0x5745b6808882bb) (w 0xe601c8b5b0113 0x57657f89bd1825 0x1abc27782411945 0x203424e8c130efe))) (q (q (w 0x1d3c12488311056 0x63e1b98089142e 0x160c5e1844d1439 0x1d3c0c785bf03b6) (w 0x2c20c7c089142e 0x304c058c6af0482 0x2242de84cb15fe 0x16e457f815d031e)) (q (w 0x2220aec0890072 0x31a41bb418f8b72 0x21cc04489710202 0x34520aec15d031e) (w 0x7520e5c18d0b46 0xb7c170824983de 0xa064b8830d0622 0x72c1408a170ea1))))))) (q (q (q (q (q (q (w 0x2240ae818d0322 0x304c4de80b082bb 0x16442dc84cb10a2 0x2c604485bd02ba) (w 0x1644058818f13e5 0x233c11a40b182ba 0x2242d980b082bb 0x34aa044c08912a6)) (q (w 0x2f9422f84bb0342 0x1b942e5857118b2 0x123c0fe8b0b0d36 0x2c943948859183e) (w 0xb1c17589e30482 0x6ac27f830d0622 0x16d409985b70112 0x2b142bd84728163))) (q (q (w 0x16d46598c591ace 0x35445c085ce831f 0xcec1b541cb96b2 0xa06145856f03aa) (w 0xa04672856f1ac9 0x2c461181ca85bf 0x16d409982df0b6e 0x9e433840b1831e)) (q (w 0x13fc186831105d6 0x163441441338356 0x31445d7418f90b6 0x1b2216fc18f13b2) (w 0xb7c4ce8463125a 0xf5c25e869b0bda 0x15bc2b08b590b4e 0xb1c11585b70ad2)))) (q (q (q (w 0x25c46b182730616 0x4cc1458c230b22 0xb7e04480b10b6a 0xc01081530315) (w 0x267420581e306e7 0xa02210c8b30522 0x16dc28881cb19ca 0x8c416f842107da)) (q (w 0x16d405881331846 0x7244cf42818112 0x2c4099828b0502 0x1c0418640b18112) (w 0x3a099c1ab09fe 0x333a140c31f0726 0x1b6437542df8cc6 0x1fc6a986f30e1e))) (q (q (w 0x240738b568843 0x90418582a10526 0x24342f68421046e 0x8c4693881b0d36) (w 0x2d64611808903c2 0x107c07589e48843 0x10841a789fb0892 0x76c09982df0843)) (q (w 0x22405886630b76 0xb7e05882de8967 0xa4c48682a11819 0x2bc69380090d36) (w 0xa4a288c0750462 0x76c4fd8245081a 0x32ec28842458866 0x24b45c3818b048a))))) (q (q (q (q (w 0x4cc61181e105be 0x198c04481db0b82 0x2f02099c0b10966 0x6ac27f831104f2) (w 0x78c1448372848b 0x16ec12289a11782 0x4cc05880890462 0x2674579848485bf)) (q (w 0x156c2e0848112da 0xc2c15282890b4a 0x9144d08bc10542 0x2c44f980890462) (w 0x29e2058c13305be 0x6ac11880b103b6 0x14ac5ae41338112 0x155c3ca852e848b))) (q (q (w 0x1c1c3a582d504a2 0xb7e3df886b10ca 0x31421b9c1fd1615 0xdcc120830b058e) (w 0x127464744858bda 0x1214379873b0f82 0x1fc56e44859672 0x1c3c1fb881f10e2)) (q (w 0x25e416f84850967 0x12fc34d8695121a 0x1154415452f9672 0xf9c16f45598e5e) (w 0x1d3216fc8650e0e 0x20ea2c1c6eb07ce 0x2b7c16a85a3936a 0x1bcc1f387c08b9f)))) (q (q (q (w 0x1d32331c5830b9e 0xdcc2e786eb04a2 0x31cc3e045cf8bda 0x17b433185cf0de6) (w 0x1d4c09382be8b9f 0x173c3e383f71082 0x17b44bc86df05be 0x209434d86950d26)) (q (w 0x2e3c41445cf96b2 0x11342b485a68cc7 0x16d42db85cf0ce3 0x173e0998c230162) (w 0x127416a85930b95 0x1c1c3a5886905de 0x1a6c24287bf10ca 0x2ce425f86930dbe))) (q (q (w 0x12fc34d890d0966 0x1940e544859672 0x2e02032c5b50b6e 0x194242844d0bce) (w 0x308c2da80b10b9e 0x4f448940658266 0x2240d585248267 0x20aa0e5c2310162)) (q (w 0x1d0a242c85d0b1a 0x1ed2259c7490b1a 0x14ba292c71908aa 0x24cc37e452f8ce2) (w 0xb540c784850b1a 0x173e44f8583093a 0x1214259852b1535 0x173e2e78671831e)))))) (q (q (q (q (q (w 0x1bcc3df8beb0f81 0x63a2e7cd4b0b9e 0x172c37285ed18a2 0x12c6258858305aa) (w 0x1a7e38884550e85 0x169c2b884b10ce1 0x173c2268b3b0a4a 0x2c340f144b19846)) (q (w 0x12c45b0856b139e 0xa2c61180b10a5e 0x16d403282310396 0x308c5c085ce8963) (w 0xb542c48d448a5f 0x160e44f8583093a 0x1d2c3a6825106e5 0x162442d45cf8dd6))) (q (q (w 0x127416a8d4518a2 0x12fc34d85ed0b9e 0x162443145838b06 0x91235fc8770ce3) (w 0x1efc3e087c504a2 0x1b62122c7190de6 0x102c5a183ad11e2 0x11345a0844707fa)) (q (w 0x14bc35f82450b06 0x72c61180b10962 0xbba032c5b500ca 0x21b4385857113ae) (w 0x1b7c3a782d50b96 0x12c65ac84bb0d26 0x14be3bf8bfb1ac9 0x12c63e184b110e9)))) (q (q (q (w 0x1b644ec84550e49 0xb542e586e50bda 0x169c2b8869f0a4a 0x14bc258844d1676) (w 0x2d6405880651846 0x19421044b18396 0x333c2dd84b10396 0x108603285bb0962)) (q (w 0x3ec67e82a10615 0x8c421084b193e6 0x1692210c0650162 0x1d32297c7a3054e) (w 0x21b22c1c6eb05de 0x25e436f82df136a 0xb5425d86950d26 0xbbc43842df893a))) (q (q (w 0xbbc3e046bf8e1e 0x160c35f82df0de6 0x1ba422a86fc85bf 0x1b8c47084bd07ce) (w 0x1a7c24e82d50b96 0x35842928b3b0ab2 0xa9c2c384eb0846 0xb7c22685a70ae2)) (q (w 0x308c118852f09de 0x2c40e584210996 0xc242e642a780ca 0x1a4c36f85cf05aa) (w 0x21b465d84bb0d36 0x91643a8c23048a 0xd3c2e0851117b5 0x2e0424e892d0892))))) (q (q (q (q (w 0x9142268d311682 0x308c04481e1054e 0x2c403281cb0842 0x8c405880650962) (w 0x62409e8a7280cb 0x2f4c35f40b1830a 0xa4405841cb90e2 0x13fc13b868e8163)) (q (w 0x6c46ac80b10622 0x9140d88270848b 0x3a138c08900ca 0x262c35c42a783c2) (w 0x1940d886b5130e 0x662138c2710112 0x22403282710362 0x6665aa818880cb))) (q (q (w 0xba138c5071631 0x240216fc11d19be 0x11c4186831104e2 0x2564195832f05be) (w 0xa44010800f0516 0x6bc0c28189009a 0x76c017892084e3 0x2bcc14982a30656)) (q (w 0x1345ea8021001e 0x9c40d781850312 0x9142db815284e3 0x2f5435c42458522) (w 0x9140c28189009a 0x6240268271166a 0x8c403281af030a 0x4f40c240658112)))) (q (q (q (w 0x9c64ac88b2848b 0xc216fc0a11145 0xc606480cf06ea 0x1cc56780e916ad) (w 0x1ce223843303c2 0x1c2a1bac2eb1289 0x2840c544219596 0x12c635c814708e3)) (q (w 0x1942dc8101199d 0xcec208836a8a0f 0x16fc4de8c13051a 0x16e40d781010a0e) (w 0x2fe2283c0650112 0x6c05d41f783ee 0xfb62d683ec8177 0x2c3a288c0ab17c1))) (q (q (w 0x9dc5d545838462 0x1a3e0058bec8b9f 0x50a34fc8451645 0x69c0c141438866) (w 0x1afe0d4898a8307 0x25a2364c4b91555 0x13441c346d9978a 0x13462698536870f)) (q (w 0xd220ec4d30839 0x74454e40358322 0x1bae0e88c808a6f 0x1a3a29fcbc50a7d) (w 0x2f141da468f801a 0x1bae13a86ea876b 0x33c214cc19f0531 0x233418646ef8322)))))))) (q (q (q (q (q (q (q (w 0x141c53d85b903b6 0xf7c1e0450780ca 0x1c061998b648def 0x27ca38ac0a10d71) (w 0x1942dc81010a0e 0x61401181888203 0xc244364023923e 0xf9c6a343098b9a)) (q (w 0x13c442d45078e1a 0x141c3f189bb0aae 0xb1c185824110da 0x1a4c4bc86df0612) (w 0x2e0425d81cb0d2a 0x7cc1bb41cb96b2 0x6ac0c681cb0a5e 0x4042dc81af0362))) (q (q (w 0x16fc2de82310112 0xf0c6aa41cb80ca 0x155427784ed067e 0x249425d43098aae) (w 0x289a278c07506ef 0x161c5c4833712fa 0x11342ac85a71946 0x13ac357824109e2)) (q (w 0x13bc0c58c13050e 0x63435083350a5e 0x16e42de81af0362 0x16fc5ac82310202) (w 0x72c04481ab00ca 0x6120e5c065058a 0x194044830d0586 0xc2440c41cb8396)))) (q (q (q (w 0x9040f783c303c6 0xb0459e830b067e 0x1a4434a893712f2 0x28459c80750996) (w 0x1a3c1468021001e 0x7be0d8818b0866 0x2840f785bf0ef9 0x1a3c0c58021001e)) (q (w 0x6bc0d8818d0866 0x2d4c0a141ef851a 0xb160bf82c38296 0xa3416285bd03dd) (w 0x3ec2758b3c83df 0xa1c14681ef0a5e 0x19404482310362 0x19401181cb0202))) (q (q (w 0x1942dc80890396 0x40611081d48047 0x8a0e5c3e717ad 0x49c54341ef8b66) (w 0x12e40ed854a8443 0x13c621082368613 0x2ce425f869b121a 0xf4c4ba83d48a0f)) (q (w 0x16ac2bf84728a5f 0x72c45644738b4a 0x18cc47084bb097e 0x13ac2978075046e) (w 0x141c3c785b108e6 0x6bc0d88a150e9e 0xc2c12084b90996 0xc245e081d505da))))) (q (q (q (q (w 0x2244b8823103de 0x155a0e5c023199e 0x8cc44a86bb0fc6 0x2e84277866303fa) (w 0x9040e585250ab2 0x25c40ea82ed0616 0xc2425c81af0362 0x22401181ef199e)) (q (w 0xba467e830a8397 0x7bc2d781ca83df 0x12e404482310362 0x9220e5c023199e) (w 0xc3418882e905da 0x6340e5424992e2 0x16b40118ccf0492 0x27ec5ab41cb8046))) (q (q (w 0xa4c00480e701d6 0x7bc4f981e10493 0x8c0e585b30362 0x8c2d682310112) (w 0x1c342c4870485d3 0xc260f98b4485db 0x1742239cb851339 0x17b415d43098612)) (q (w 0x72c18482e88a0f 0x2cfc03943098046 0x1122292c2df13f6 0xa3c3238b090952) (w 0x6ac02e8bd103aa 0x16b40ed85b1035e 0xba418485d109b2 0x17604481cb0046)))) (q (q (q (w 0x9245b085031781 0x7bc2d98293000a 0x1742d681b10972 0x2240e580230462) (w 0x2f54010895880bb 0x7be0c28189009a 0x17604481cb00ba 0x2332044cbd5054d)) (q (w 0xb9c5f241cb85c2 0xa3e0ed8b208493 0xba153c9890db1 0x28c5f3402f8742) (w 0xba624784ba85c3 0x17400b81df1165 0x22142db8c088613 0x99412f82488743))) (q (q (w 0xa9a124c311061a 0x9b449889a116fe 0x2cc40f982a684cb 0xa9e0ef801683e7) (w 0x24c413282eb03e5 0x16d42dc801704da 0x99602e87a683e7 0x27ca254c33f0891)) (q (w 0x13cc48145038b72 0x123c41b452f89ea 0x15664da854b8b6e 0x17242e382d318c9) (w 0x1e0c2c984f909ee 0x230c2c488430fea 0x124c2db883689ef 0x2d7438244f9910a)))))) (q (q (q (q (q (w 0x17460da81b70e56 0xb9c34f8373002d 0x13e43a485d1061a 0x1ef427b85530d8a) (w 0x13de120852b0b12 0xdcc00b828b0d3d 0x1ef427b86e50482 0x220a27bc58910b6)) (q (w 0x2a6c58d889f0372 0x6e60c687bd0e92 0x6dc44184ad0e09 0x1b8c47081b9036a) (w 0xc2c0c682c70ab2 0x216c29584f70622 0x27cc281858910c6 0x13de02e80168373))) (q (q (w 0x6e427cc58910b9 0xe861d087508373 0x30a411f81f90579 0x9ac0d8809d107e) (w 0x34fc1f3870d0b6e 0x1946898a9b0f52 0x21dc3a882d510de 0x2a3a032c18d0f8a)) (q (w 0x21dc0c680650906 0x48c15d406590de 0x1940f787730907 0x1b942f6875105aa) (w 0x14ac1d086e311c2 0x21dc3e2886f10d2 0x238465840658612 0x26ec3d286c30b6e)))) (q (q (q (w 0xf9c43b852b0482 0x2f92184c86f0e1a 0xc2c17582e703ae 0xe439987a90612) (w 0x6340db81ab036a 0x1b143cc8b768073 0x90400b83730d62 0x1f1401c83110492)) (q (w 0x19443b886f0a56 0x27cc0dc886110d2 0xc2a01cc1350a06 0x20f2032c2eb04be) (w 0x4f45c541358b7e 0x10cc0f08987030a 0x6e60ef84f6836b 0x2b9430840398072))) (q (q (w 0x8c40f989f28493 0x13dc0ef803909ee 0xc7c05683d48073 0x2b6003831d0016) (w 0x992034c0690775 0x27ca0f9c0390b5a 0xe601c82658b5a 0x12445b388ef16e1)) (q (w 0x92425242eb824e 0xdce1c08c2e8613 0xe601c81df03e5 0x7ce63588991169) (w 0xe866878d110eb5 0x3322acc1a10de9 0x8e20b1c0d102c6 0x2d422e8c2331942))))) (q (q (q (q (w 0x1c62323cb2f034a 0x612331c7ad0346 0x152c2cf469f8352 0x218c3eb872b059e) (w 0x27cc01c8d710b12 0x6b448f459f8a06 0x1abe02686b88d43 0x25ca36cc0991405)) (q (w 0x1f0a28ec48f0a3a 0x16243eb471d859e 0x216c2dd88368e53 0x210c43183831176) (w 0x93c6b885890fea 0x1a72395c0390e52 0x1c143b58bd50d7e 0x6940cb85890e92))) (q (q (w 0x1ca4395818d033e 0x1cae28180170072 0xb3c2c4854b0ae5 0x1b643b5454b9ae2) (w 0x6940cb85890e0a 0x1d742a586708ebb 0x140c4f9872b0e52 0x1b022a5c0390b3e)) (q (w 0x152c27c459f8d7e 0x15cc25a8a308a97 0x20dc42d848f0a56 0x16242ca8599059e) (w 0x16d439486711ae2 0x114c05284470816 0x140c4f9854b089a 0x1f72229c4f90072)))) (q (q (q (w 0x275400744b58072 0x152e315830489f3 0x155a315c6531155 0x2442bb46f18de2) (w 0x1a6c2cd862a8aef 0x166e12784bf0de2 0x16742ab85e91155 0x1c6a2ccc24f0b32)) (q (w 0x16b462e45598ab2 0xbc40ea445388a6 0xb42518cb902d6 0x622315c0f10056) (w 0x1d6a395c04d031a 0x5144ac475d99c2 0x11ec20b83848efb 0x4241b5477f88fa))) (q (q (w 0x17f420181070826 0x37c26280010cf6 0x186444588b5002a 0x12ec500869b07fa) (w 0x338c3e8436b8262 0x67c0cb87368cf7 0x65c3b047378eba 0x65c3b5475d8f9a)) (q (w 0x1e562c4878f8fae 0x1f643e88bef0f99 0x23f40cb86988f37 0x1f8e2dc88728d33) (w 0x27cc3fec5b510d1 0x214c40288770706 0x15dc66382bc901b 0x1924386881d0c76))))))) (q (q (q (q (q (q (w 0xc141eb83e707ba 0xb34248812711f2 0x20863e287a9049e 0x1f7c3e282651019) (w 0x1f8c43787a90072 0xa444f9426588a6 0x1f8e22987e2901b 0xdaa412cccb0605)) (q (w 0x20fc3e288050f16 0xe3450f436b8ee6 0xd2423d833d11da 0x111c22483fd080e) (w 0x201c42a836b089a 0x1f143b981310066 0xb24297436b907e 0x14be18285570596))) (q (q (w 0x123c413c5ad10ed 0x28c0c5882986d6 0x27cc45987e304ca 0x114c41f88610b1a) (w 0x23b45498af49057 0x21a2422cb670d22 0xdec1c080590416 0x2bd402f83fd08fe)) (q (w 0x1b4c348870d11da 0x14ba105c81d097e 0x183c324861512f2 0x117453f82548a5f) (w 0x33c1b4835884ab 0x95439981b30892 0x90412d870d00be 0x1e2c30786490a5e)))) (q (q (q (w 0xf744308853100a 0x118212ac44d103a 0x197c34084c501fa 0x11241ac835d0c3a) (w 0x95444688b5010e 0x20143c5820b089a 0xcc01c87df10a6 0x12341ee88610b1a)) (q (w 0x211424887510916 0x1dcc415881d0262 0x1f1445982651256 0x114c41f886f0fc6) (w 0x1c3412d852e8417 0x82c03a808f116a 0x4c4422848d0916 0x20fc415881d07ba))) (q (q (w 0x21bc42988050f16 0x1f1401c87df10c2 0x22cc49587730fc6 0x27cc2db845304ca) (w 0x1b3414888728417 0x2072105c4530416 0x90447c4255908a 0x20744e383d7047e)) (q (w 0x4f43a8882105d6 0x13402a80390fbe 0xdaa132c7c500a6 0x21a413282550866) (w 0x22cc41f89f3009a 0x21bc105811f0a06 0x9564f985b508a6 0xefa132c45310e5))))) (q (q (q (q (w 0x16b413242eb8dae 0x20fc12a848f10ee 0x16dc4f9425588a6 0x1b3212ac25504cb) (w 0x114c105825501ce 0x261c35f86cc8417 0x65c3a8870d0ee6 0x82c0c6819f034a)) (q (w 0x82e01c84530fbe 0x1044199841f178d 0xcce2d9887484ab 0x2a32229c05715a5) (w 0x95457a452f811e 0x1a062d6886284ab 0x123c36bc2cf0ae5 0x16243eb86810e67))) (q (q (w 0x27cc28180391ae2 0x1f8e1bd8a248a07 0x140e2818589106d 0x2bea410ca29105d) (w 0x994281482b81d6 0x15402685d884cb 0x1df60a4877c8a07 0x1ba60d281a30dd1)) (q (w 0x2cb2417c18d0309 0x211658b8b69032e 0x1e5242dc3f1137d 0x21ee1328039105e) (w 0x6343958bd504e1 0x1cae29e8b0084e3 0x9c401c879504c9 0x1bd2132c26510f6)))) (q (q (q (w 0x9c6302873d033a 0x18163b481970fa9 0x209a3b4c26510e5 0x1da42dc87c5073e) (w 0x82c2a7870d049a 0x20fc4178853100a 0xe413287df0f52 0x1e54046818a8f2b)) (q (w 0x1b3449582650d9a 0x1da23cac80d04ca 0x1caa3cac7950b6e 0x21a40fc88770726) (w 0x934619815d073e 0x214c402854f00f6 0xe4e3b98131032e 0xe4c38680911051))) (q (q (w 0x1f1441f8773032e 0x1f1451d88688727 0x184447985b50f52 0x1f141c9881d094a) (w 0x20fc459858d0b72 0x1dcc0cb88610416 0x1b3401c87df0f2a 0x16dc3b482650f52)) (q (w 0x28c1b543938ed2 0x1c321b5c773032e 0x18640fc8a4f0a5e 0x2dc41c0868d187e) (w 0xdac40e87fd0262 0x20fc2478cc51166 0x21dc1678773032e 0xe43ef87c50b5a)))))) (q (q (q (q (q (w 0x16e42db820b04ca 0x99436683930ed2 0xaea1b5c80d0f2a 0x13c43d343938c82) (w 0x13c62dc882c873f 0x11c2395c00515dd 0x16c443a47698292 0xc7418f83cc8f2b)) (q (w 0xc8418e8444879b 0x1d5e60787568ffb 0x3c195831d0a25 0x1aa2195c669099e) (w 0x145c11944cf83f2 0x145e2808aa48a27 0x26ea334c25b0de5 0x29c0c546a994d2))) (q (q (w 0xfdc03f8372901b 0x21ac387881f1082 0xbae1758b709053 0x21ac40f8b711081) (w 0x168e2d18838905f 0x135433b81e70c35 0x100c5588a3d041e 0x83e18185cb082e)) (q (w 0x22ba201c13108f5 0x2cac60f8d2303fa 0x2caa33bc2790482 0x9e46a18c63118e) (w 0x21860cb87d884f3 0xbaa43dc1970fa1 0x69437d42eb8262 0x141c37248858f9a)))) (q (q (q (w 0x1f3409882cf1aba 0xe4a283c761101e 0x21ec3b248998d16 0x2186430876c90f7) (w 0x5c03a8d031151 0x1afc3128b111672 0x205c40c895b027a 0x63412286c09137)) (q (w 0x22b653489b49153 0x14ac35d86dd0aaa 0x318c2e78310915f 0x64c0ca872f0e12) (w 0x2dc22e7c18d0ede 0x24dc47683c112c6 0xb5461f472f8702 0x230e1c082d5824e))) (q (q (w 0xdd41d782790769 0x16b425584a70942 0x308213cc18d084e 0x22ec44282750516) (w 0x113440f880f0f9a 0x11d2463c2410b5a 0x298c4ce48cd9306 0x47c1fe88cd119f)) (q (w 0x1f641c08b7108f2 0x194c4768ab10fa2 0x122425d869b0d22 0xce419884ab089a) (w 0x23be21384a7075e 0xb3c49e8b710fa1 0x240645e899b0c5a 0x1b3c0d28b350e0d))))) (q (q (q (q (w 0x191c00b89010fb2 0x1d408f813d0276 0x24060c68189030a 0x23be477818d03dd) (w 0xab443b846b0e69 0xadc290841d055e 0x23b43738307105e 0x1a4416582c90ca6)) (q (w 0x113425d89270d36 0x23ea20ec78d10d6 0x1cd435f8b35130e 0x6340d281a30e1e) (w 0x21043f08381083a 0x7d446388ef10d6 0x153c2a683b50482 0xce425585b50912))) (q (q (w 0x109c25383af0732 0x226a290c5ad0bce 0x1c8459a81850276 0x12ec0c688850346) (w 0xb3c6ae86e311c2 0x1302417c81f0f9a 0x221645d87db07ba 0x212c20b85310509)) (q (w 0x25cc2e681e70f0e 0xb3c51e8aad136a 0x26d4295873e83cf 0x11e444281e70fb6) (w 0x1a6c3298b710702 0x1b7c34886e711da 0x168a0f3c4bb0d26 0x2332142c7d1059e)))) (q (q (q (w 0x2dc40f3811f0b22 0x113425d869111da 0x2640d480ce882f 0x96c12080170e0e) (w 0x1f6443288bb049e 0x1a4c36f8285082e 0x266220bc44d0976 0x22a432387db166a)) (q (w 0x61403a813b13d2 0x14c60c689010312 0xf7425b872f0d21 0x6341c0853115c2) (w 0x1cfe54586e28a63 0x221641d828507ba 0x1afc59a89870d9d 0x6940d187070e5a))) (q (q (w 0x63444285310fb2 0x62a20bc44d082e 0x1d4348872f02be 0xe041ee89e9096e) (w 0x105c435884110e2 0x16d42448521105e 0xebc19884ab089a 0x179c21384a7076e)) (q (w 0x1d7445d415f8b5a 0x105e40f880f0f9a 0x1f443ec8c450eb5 0x1a4432988ed1562) (w 0x2112290c4bb0d36 0x148458b82750516 0x90420b81f50b6a 0x1072290c5ad089a))))))))) (q (q (q (q (q (q (q (q (w 0x1f843ba8381032e 0x105c290886b1082 0x153c2a683b50482 0xce422685b50912) (w 0x109c25383af0732 0x105e0af85ad0bce 0x1d6a20ec507103d 0xe040f38a430e66)) (q (w 0x79e25d869111da 0xb3c15e80df041d 0x1f64098888b0806 0x1b7c0f3876d0f0a) (w 0x194c30c85ed11da 0x12ec34d86910d26 0xf7439f89b483cf 0x83e16781970ede))) (q (q (w 0x1d6c283c3dd1575 0x21841c0820f0fb6 0x141a0f3c88503ce 0x210443887750702) (w 0x10740f3820f90d6 0x1224219815f082e 0x179c22685b50b5a 0x7d427f81d482bf)) (q (w 0x16d42a683b506ea 0x109c25383af0672 0x79e2d684ab0356 0x1b7c6ae82c70619) (w 0x30821bac4bb0d26 0x1bec6ac84ff1a6a 0xe423587210342 0x6ac226848906ea)))) (q (q (q (w 0x2dc408f8184882f 0xc3c260441d91da 0x20ec2d183dd058e 0x1472187c1ab083a) (w 0xc342d282c70ae2 0x6ac65184ef0072 0x904188430d90ca 0x1b7c1878839061a)) (q (w 0x113425d86910d26 0x34d468c430d8356 0xf7459c8d5909fe 0x20ec35485a2861f) (w 0x307a283c1ab083a 0x6843838d591a6a 0xe423584ff0e5a 0x25e4348830d0a0e))) (q (q (w 0x12dc34986df0d2a 0x21020d0c44d061e 0x1a440d0886b083a 0x79c20b830f096e) (w 0x11342da84890356 0x57c2f385ad0956 0x2c4c14586768343 0xed4139826d002e)) (q (w 0x12ac2da82790942 0x109c2d684a7075e 0x79e0d0815f0bce 0x1554186c2410615) (w 0x6dc34a8b3912f2 0x12241ba84bb02ca 0x207c66884ab089a 0x9dc069430f9032))))) (q (q (q (q (w 0x35646318c210056 0x6540c986fb0e42 0x12ac3b0830f031a 0x109c25383b7075e) (w 0x20ec622876e84ef 0x2ce418689ba861f 0x1a544bc8165036e 0x5941ee86a882cb)) (q (w 0x1a44476830f136a 0x1a4c36f869512f2 0x596244844d0976 0x6de13581b7019d) (w 0x293c00b80750e0e 0x20e409884a5116a 0x1a6c30c81650eda 0x59622684890976))) (q (q (w 0x25e436f88ad1375 0xf7425b86950d26 0xe2186c18d0b9e 0x1db40c9872d08d6) (w 0x11342448165061a 0x6840f38277041e 0x129c1d783b702be 0x16d42d684890956)) (q (w 0x57e2f38427089a 0x1bdc5358077026d 0x1a7c379407787be 0x233453187bd00ee) (w 0x23b423e811f01c2 0x12ec5618691126e 0x1de4213844d0912 0x1efc0b983810f5e)))) (q (q (q (w 0x21f42da85ad02ae 0x23fa03bc5b90f76 0x6145038b350276 0x63433181a50de6) (w 0x6a433440e18f5a 0x1f0420e83dd0982 0x38425d80770d22 0x122425584a70662)) (q (w 0x1edc2f38427089a 0x1eb43d985b50f7e 0x16e42d6815f0f8e 0x386131801680ef) (w 0x2b0c1fe88cf0859 0x1134244854d032e 0xe042f387bb10fa 0x1ecc2da87bf0f6e))) (q (q (w 0x57c3ac85ad0f5a 0x8fa09bc5b900ee 0x1d43488241099e 0x27a45b384c1002e) (w 0x14ac0cb83dd193e 0x1dc3ac81370f82 0x179c22684890f5a 0x1edc1c085ad0f8e)) (q (w 0x57c3d985b50f7e 0x13fc25540778b72 0xed40fa8273164a 0x21f42da85ad0a9a) (w 0x22ba09bc5b90f76 0x12ac0d583dd0e5e 0x1edc24481370f82 0x16e43df85ad0f8e)))))) (q (q (q (q (q (w 0x24e425d41378b6a 0x9f4379807d0dee 0x11342448279076a 0x1edc1c087bb10fa) (w 0x4dc3ac85b50f7e 0x16e42f387b300ee 0x6dc379415782be 0x1d4680807d002e)) (q (w 0x12ac25383b713d2 0x4dc3ac81570f82 0x1efc43e838100ee 0x57c3dd87b70f66) (w 0x12242f3844d084e 0x1de2dc85b50b5a 0x1dc197832d094d 0x2d2c25e40778b5a))) (q (q (w 0x55e1ef807f026f 0x20a20afc57d1469 0xad45dc870f049a 0x64e3438b7082cb) (w 0x6861ef88e9149d 0x100a0dbc3af0dc1 0x16aa0f3c1310f3a 0x1ca43ef41f58a1a)) (q (w 0x65c5178a42841f 0x9de295853a84e7 0x9e640783dd1075 0x27aa13ec30f10c9) (w 0x16243a8430d8702 0x1d02187c94f059a 0x45a197c80f075a 0xad4187437581e2)))) (q (q (q (w 0xede6908854861f 0x105e3e8819f0e89 0x1f3220ec6e90ab1 0x23ac61d44a199ae) (w 0x133e1ef8a48896f 0x2dc401d80790bb9 0x24dc47683c108f2 0xe041ef84bd0d22)) (q (w 0x1e60c981788077 0x64e13a827b1649 0x111c22483fd14dd 0x10be0de842e89ff) (w 0x242a283c13f1305 0xf74432451d8d7e 0x14861e283c30702 0x133a25bc4b71369))) (q (q (w 0xcec25344cf832a 0x340411a43398672 0x10043ec433b849e 0x65c3b944a78e7a) (w 0x14ee1c084fe8a63 0x5a2a6cb6f0ed9 0x1d403f8559847e 0x2544093899a8b47)) (q (w 0x145a2e7c74f0f86 0xb522eec79f063a 0xe0435542d58926 0xe040fe82d48bcf) (w 0x198e0938c3e85ab 0x1ecc3df84010e75 0x1f40bd44018f6e 0x155410c83868cd3))))) (q (q (q (q (w 0x4d43e146778aae 0x12743ca883c8d53 0x12a41e146ab8922 0x1b8636c80168953) (w 0x1aba37dc05f02d1 0x1abe0c4818501d2 0x1c8622c845d0cbd 0x21d4394c5b30f85)) (q (w 0x1cfe2d8883c8e5f 0x28123cac6ab0e9d 0x123c3a7883d0352 0x7f4617479d893a) (w 0x2204556479f8702 0x9441534829916a 0x1f0c4a88418905f 0x10662d885b3107a))) (q (q (w 0xa9a422c5bf0f85 0x108431a48819876 0x1c2c12d81df0f4e 0x77c1cf43e187c2) (w 0x96c3248895073f 0x16ec41e46358e16 0x226e2dd8866910b 0xf4a454c8e70785)) (q (w 0x24dc25448ad8122 0x22c49f881a915f 0x2a7c5d348c780ea 0x111c21185a6919b) (w 0x214454f833d119f 0x239e2b1850b1006 0x2322477c2a50b4d 0x33459088ef08d6)))) (q (q (q (w 0x158447383b90a8e 0xee62b1850d0a16 0x199c0478289001d 0x118c37580211642) (w 0x239e2b1850d1006 0x2c842a28c1b0b4d 0x14341dc88e711de 0x1f72473c5610ac6)) (q (w 0x16aa480c05d049e 0x77c2248359160e 0x1ae2481cad7013a 0xde42d5490b93fe) (w 0x8144778b2086f3 0x75c11f8b7d1216 0x2f8c59049039206 0x232428780cd00de))) (q (q (w 0x112a464c1d703be 0x24dc1e1833f01d6 0x1ae41ee84bf0d22 0x27404780951036) (w 0x2a7c23388c900ea 0x5c481844d08d6 0x2144473886d1202 0x19d204ac18d1006)) (q (w 0x20b220ac415086a 0x11341fe8435088e 0x23264df84708ceb 0xcca473ccb3199d) (w 0xd4c5824903891e 0x7b453a435387a2 0x155c05b84bd0746 0x25e42fc86910aaa))))))) (q (q (q (q (q (q (w 0x6540bd86150c1e 0x1ec15341ed87ce 0x213c385882f03da 0x25b4659886d1002) (w 0x20be04582a68bf3 0x16aa485c96d1036 0x25b41c883d509d6 0xcf402a888e8723)) (q (w 0x11bc590857f1972 0x6cc64885a70a12 0x1244247874f10ea 0x142640188510912) (w 0x25e4480859710e9 0xcf434487a70afe 0xe3423c886703be 0x200c428837b0502))) (q (q (w 0x24042ab42818d72 0x77c34487a712f2 0x14ac299838508f2 0xcf42bf88751462) (w 0xa041e883d707d6 0x169c23784ef0ae2 0x213c40188510b56 0xcc1de8cb310da)) (q (w 0x20f40f086b90a12 0x10d40f086b90722 0x113c21c85f912da 0x162c228821b1722) (w 0x11343b884330b1a 0x27c450988888503 0x65c0c887dd0e9e 0x25820c8c851031a)))) (q (q (q (w 0x21b40ef87a71202 0x242a0c8c1911966 0x17e40c880750502 0x162c2c68771089a) (w 0x25b421c844f08a2 0xa0610d8b910866 0x1aec25e83a30aa9 0x2bda1c8c3e30d22)) (q (w 0x183c4fc874f0366 0x2042eb89190722 0x20044278191010a 0xa343e180d50f12) (w 0x65c659886d1202 0x77c3d3805d0fba 0x1c2c03d81ec8323 0x77c3d389010322))) (q (q (w 0x25b4659886d0502 0x86c5c8844f0872 0x10cc2c6858b08a2 0x1dc42268801109e) (w 0x16a4649850e8323 0xd2419e8423084a 0x1ec045870b1036 0xe641c88895046e)) (q (w 0x1a0c2c7832909be 0x118422384490cfe 0x213c40188510212 0x644416844d1002) (w 0x1dc402e87dd032e 0x16aa084c5910a9e 0x301c2d341ed947e 0x20ac22382870b66))))) (q (q (q (q (w 0x8c442884471146 0x22c40d863700ea 0x16bc433421b8ee2 0x20b2143c8750503) (w 0x274c2a9421b8436 0xaa415681c70432 0xe444558c3b0cba 0x200442786490d76)) (q (w 0xca602e87dd0f12 0xca444a821b046d 0x64422681090e62 0x1dc402e87dd032e) (w 0xf74567881a8213 0x27cc43985990437 0x644416844d0212 0x1dc402e87dd032e))) (q (q (w 0x206c04582368213 0x19242248895069e 0x27cc439859d060e 0x65c0c8882d089a) (w 0xe8e3b8805d0fba 0x16ac2d3850b1599 0x200c428839907d7 0x22c1e14423888e)) (q (w 0x1a62a38068884b 0x197431184df0879 0x7d42c884490846 0x42443683a3089a) (w 0x20040c8882d0462 0x123425e4109909e 0x2e4c590442387b2 0x5c0ef819b054a)))) (q (q (q (w 0x6e43ee446180ba 0x143c23085a48373 0x153c0dc896d08ce 0x75c23041b98fba) (w 0x169c2a7805d002e 0x75c0dc44618fba 0x1f7402e801708c2 0x25ec23941b9896a)) (q (w 0x172c2b885a708c6 0xf5c25e86930dbe 0x8ac3a785610d56 0x63406b8b2100ca) (w 0x21d416381cb12da 0x1b2418581df0622 0x21b413684b50972 0x1f7402e80170372))) (q (q (w 0x14da0dcc80310a2 0x111c22584630792 0x9520e5c0eb133a 0xa4c4af83c98b7e) (w 0x2c840ee81cb001e 0x77c4b6823f03ae 0x59c3a741cb9006 0x11ac36981bd0246)) (q (w 0xa8c3e185a7089a 0x206c1508c03054a 0x28c02287710e16 0x3c5948b330a5e) (w 0x25b40dc82fd10a2 0x7740eb880303be 0xa240e581cf047e 0x23841c941cb8396)))))) (q (q (q (q (q (w 0x1aac09184bb08c3 0x6dc0b7874f12a2 0xa8c2d3844d153e 0x200c42882a1054a) (w 0x1dc40dc81970f86 0x82402480530316 0x77c4b68289001e 0x72c11e81dd1006)) (q (w 0x1d3c01a88748093 0x21f42d0816f0baa 0x3940c58771088e 0x1f0c00780eb01ce) (w 0x87410285610abe 0x2c840808203043e 0x7740e5823d0092 0x2004427885103ae))) (q (q (w 0x200c0ef896d0f12 0x1261528b60806b 0x77c01a81018526 0x25b20e5c95d0012) (w 0x28c08080090792 0x77c01a80090396 0xd407d410183ba 0x774080800f0512)) (q (w 0x106207dc80303be 0x1c2c54f825b00e2 0x21b4428809d088e 0x39c0dc8197006a) (w 0xa2459080eb01ca 0x25b40ee8101001e 0x3ec0eb880303be 0x3c146828908e6)))) (q (q (q (w 0x77c4b681dd0202 0x11cc4b640719006 0xf5c5ff870a81f7 0x20f20e5c4bf095a) (w 0xae40988951093e 0x72c34d85ed057e 0x1134235846713da 0x87c07d84470896)) (q (w 0x1c411f89ab03f2 0xa2407287c31642 0x3c14680eb01ce 0x6e442881970202) (w 0x7740eb803510da 0xd640181df12da 0x2fa405589cb125d 0x9543be892a80e3))) (q (q (w 0x1c457a80eb0d72 0x25b40ee80350ee2 0x124447c403583be 0x4f44df874f07ae) (w 0x1df435c883d04aa 0x50c0c587c301ce 0x77c0ee823b12da 0x1c601a82410372)) (q (w 0x21441c68bad1199 0x36469e40fb9006 0x19c25181708203 0xc14558895110ea) (w 0x1f0c0dc880310a2 0x208c07d83d08397 0x72c32888e1097e 0x11342358a9f037a))))) (q (q (q (q (w 0x1ae4285855b0b4e 0x2f8c15282a10546 0x98c5908c030512 0xbf4401885104de) (w 0x1c43b881970482 0x8ec0ee81d70372 0x3ee0ef896d006a 0x12607d81df0091)) (q (w 0x12fc277844d0b55 0x19444bc88e10aae 0x16cc0cd41cb8c9e 0x3ec02480090526) (w 0xde4251420383be 0x6f443a846b0236 0x25440b38ab102de 0xa3407380e50f86))) (q (q (w 0x72c1828203001e 0x88c112870b07ce 0x21b40248b2104c2 0x75c0ee896d01f6) (w 0x1c43b8819703be 0x200c42880350482 0x131201ac1b905fa 0x238425f404981fa)) (q (w 0xd40ef89f280e3 0x14fc2a18a9e806b 0x72428681f50abe 0x117422c810881cb) (w 0x28e207dc0350f4e 0x263410882b70242 0xc1411989bb052e 0x194c4868979060e)))) (q (q (q (w 0x1bc434d869509ea 0x31e2084c4bf1416 0x40604285f50202 0x7ec29687990a3d) (w 0x117c22c88c08243 0x72e245873e82cf 0xdc10b801303d1 0x2d405b817901ba)) (q (w 0x4e14b807b02f6 0x20b415988a318b9 0x175c31c810301fa 0x213c42885df0bc2) (w 0x8ca01bc7891002 0x2d601a87a70422 0x6e455881fd050d 0x19920f4c0350f4e))) (q (q (w 0x16f421e84eb0b66 0xf441e981e90f86 0xd43d381e50466 0x1aa20f4c653121a) (w 0x282c0fdc1290256 0x7a401b85df038e 0x20440d83f1016a 0x243c03a80850116)) (q (w 0xc1414b80130e16 0x1e24400884f060e 0x194c01a87a70372 0x1a6c2fd8619121a) (w 0x2441dc4013897e 0x27cc574828d0d72 0x1c2c1f8824112da 0x6e401a87a7049a)))))))) (q (q (q (q (q (q (w 0x24414686b88407 0x140461b4209812e 0x85e4518211999e 0x90442882030412) (w 0xd43d3824d0e16 0x2a9c46742038372 0x3441d5833d03ee 0x25461b85610692)) (q (w 0x27cc57483d107a6 0x200c428821712da 0x93438583f10482 0x7de0dc80350f4e) (w 0x103449483b50795 0x10344fd420992da 0x20f41048211042f 0x5e445b86b9023e))) (q (q (w 0x7dc03a80970122 0x200c1f882030f86 0x1e9c126870b0482 0x9a101c1b9006a) (w 0xc0c14e811106c2 0x29142fe81070552 0x10c2eb80010be2 0x5e406e843f0032)) (q (w 0x22c64684250782 0x93412382031036 0x186430189370026 0x12fc34d86910ca6) (w 0x6e43c48801109e 0x1cba009c0350f4e 0x660dc82c905ae 0x1061ff80410471)))) (q (q (q (w 0x323406e890d0116 0x140421640438c32 0x16fc2b1841104aa 0x8e415b87c3051a) (w 0x10c0088105105a 0x64540865d0826 0x1e24400884f0606 0xf641ed808b07ae)) (q (w 0x24340dc82410026 0xd43d38619191a 0x31342b940199036 0x15841fa8c748087) (w 0x214462e804310ea 0x6e4400884f1006 0xacc07f8040820b 0x197431c8413020a))) (q (q (w 0x213c54085e50bc2 0x91c12087891002 0x37401a87a70486 0x1122020c1b905fe) (w 0x11ac28680dd887a 0x27bc4b6810591b2 0xaac15488730e62 0x186464680190082)) (q (w 0x208c1eb81b9121a 0xf6c01a87a70116 0x904009881b07b2 0x1cc403789dc8033) (w 0x214414a82a91642 0x1ac60840418372 0x4a424b87c30e9e 0x3340208a450bca))))) (q (q (q (q (w 0x78c00e80110042 0x20044278851087a 0x1e9c12182470f12 0x27bc4b681b9006a) (w 0x1122008c50d0482 0x84066806d153e 0x214421e81e3003a 0x1d3c4b680351006)) (q (w 0x1434008830302b2 0x158c12089ef0372 0x197466440118482 0xcf428284131642) (w 0xfd42b185450a86 0x208443a80418ac2 0x12ec00889f310e6 0x200c42880190d36))) (q (q (w 0x6e43c48801109e 0x208c1eb80350f4e 0x4c40d83d907b6 0x214402040118482) (w 0x1e24400884f1006 0x90401a87a70372 0xaac2ba84fc8033 0x313462385e50d4a)) (q (w 0x21cc26f801910ea 0x1e24400884f13e6 0x1e9c12182470a9e 0x5b2020c1b9006a) (w 0x2c8404a822d0456 0x9044f7896d0a1a 0x1d3c14a898f0ac6 0x213c6268b1b0bca)))) (q (q (q (w 0x90c12387891002 0x12240dc80350f4e 0x2c82037c2410976 0x2562a28543119a) (w 0x158c285850d0ac2 0x27bc4b6806f10ea 0x1b5447084bb0082 0x47c008864d0ca2)) (q (w 0x208c1eb880310a2 0x4c40d83d907b6 0x214404a40118482 0x1be286850b1006) (w 0x31342f28a551049 0x213c294806f10ea 0x15840dc87891002 0xd43d38243048e))) (q (q (w 0x27bc4b684bb0372 0x12ec02085630482 0x1b7c36a86490d22 0x5e430886130c1e) (w 0x208c1eb82410022 0xf6c01a87a70116 0x46009881b07b2 0xa5c2f281cb0cbd)) (q (w 0x1e240dc8307060a 0x3242020c84f1002 0x2c843988873154e 0x21440f282ad055e) (w 0x1ca204ac1b91006 0xc1404a80410596 0x4e2020c1b9060e 0x181c32f84970916)))))) (q (w 0x8da000c001098a 0x24240204095912a 0x1e9c04585450a86 0x22c04a4041806a) (w 0x12b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136128400585467798224972395800523251466246),(8,73148904345118498112143391),(9,8929309547569499865119),(11,1425454),(12,5132048865549190705683609527320625),(17,16913014831),(23,8892123369431062618246),(24,435805674616520401644369838214),(26,1982639),(27,329427727834102671931432888183179345739782),(28,2031809),(29,145656141010008077302787823518537167896593),(30,91284894117785883143168044),(31,827043686533867342118183862342),(32,344405969359509744899204519223044396548127),(33,8275532639873398594491939167895584),(36,1012654900665982928595003195398),(39,584376614251204040031361687691),(46,1581103),(50,106114617548957),(52,72845898136035275971076235),(55,76473745659177619538387159),(56,235851150393376),(57,69823436044554265433342090),(59,1094496220117393614),(60,264946977058585738679398121486),(68,1040438177289199754),(74,1860030080034922527),(82,117660630597718),(86,932352336927637648),(88,1094481372817645725),(90,1360220132466884653),(93,114910240563337),(95,71334740848004539675189385),(98,8855491099955487432747),(107,132504104640687),(110,1035946675980845224),(112,132503030833198),(113,8117414157133615882380),(114,75264524628593119690358953),(123,13577366650333239312401),(125,1089957977215336473),(128,2482852305116529630772343909778045425966232907136488308751),(130,9187564042675820019865),(132,692768060786613247533744568963282029167553032246863773702),(138,815239504021627016),(144,911233280870161108712624087085),(148,117570471193471488694116358),(149,122407096840658888262115334),(153,932333094467510411),(154,16241877082),(155,27808245686013319186620430),(161,968376734893326470),(166,878304192523108507),(167,981886983952629915),(168,3383639),(171,3394556734618204373009),(174,14508844018487257410519054),(175,9187573055923462799541),(177,62871116281940435107168392),(178,5111746641952664380945538895798319),(179,252569994443615738283317280793),(190,1053962174002225353),(192,72845418363038630533013646),(193,716158662683549838),(195,788217906391629969),(199,128658297241706),(200,133051510890583),(201,8892168412026620747834),(204,968361891486384273),(205,1135044011537334502),(208,3394556711527386398737),(218,1040449722161291421),(219,132505983885488),(220,1982528),(225,23757373539),(227,14905419600110310195234),(243,27808651527886044909617183),(244,8782882594205642827261473345314848),(246,1121528264047395016),(247,14429716639),(248,117658348216350),(249,309519165333322333386386317326),(250,136905372663977),(251,1090003614867505201),(253,1002849008785636933300138500102),(256,10994736881380184383498),(257,86447125412058974352834591),(261,136355549855878),(263,136354878455872),(266,212523165492200682788326650029407069528578917757329434),(267,1040451924875927699),(269,8929264581951030698065),(272,3357703783266283421725),(290,87971601817739),(292,10588913033501150142495),(300,1058459725644046478),(302,2271877479334687806636249575604240),(306,136354877980793),(312,105563586428961),(313,27808651518886542639063071),(315,896306371543924372040243961903),(316,1080983771161509969),(318,7018308004812538888719964559761467),(320,16980525162),(321,1080969475564880016),(322,7707909931336695836263705259753531),(327,133056410583212),(332,562998336295469085),(335,63140865398122214537117884574230708290),(339,1892398),(353,73147945028897312072679566),(354,73147945028898411852816530),(362,37782879876059936313434141),(367,8523422700980246143115),(368,8671005660219421614219),(369,5801308950768048777592174132060182),(372,1585335794418778144),(373,264946977058590268120166260767),(374,136354878062608),(375,4169432583401271197713),(379,1135012671898730652),(380,76473561164692741804105885),(384,32341164021669329658839087),(388,32342123337929554871451679),(390,109412398870107956041179215),(391,9150620974240502358075),(393,80273610948675),(394,12027664488512367419398),(403,2974049),(404,560826717815953341630114792319518465327129),(405,9150666051473898553478),(407,104580127104908851625443387),(409,16241877116),(410,136904567341208),(412,138553834840282),(413,6125797787819870336855373083172906),(418,2028466291749516060052333485178886),(419,827042477460455760500823244872),(425,73148535468849800378728590),(426,127008090284167),(427,70126220951341723301773506),(428,1035941177416278150),(429,69521130771167260737863874),(437,136354878144646),(440,16711819465),(441,264946674421302474197661204494),(442,7969714102104837218440),(443,3394597252721199546382),(446,134704671678650),(449,2535581007247792619714919440703520),(450,262473514573395310948597170186),(451,297137347494716228791800496162),(453,1058460275534569670),(455,1058466322848465038),(456,1855545174051389472),(457,235299515359258),(458,981897982156300426),(459,1053962173263995018),(463,11142923418637811449904),(464,105563720712225),(465,9150675018537152938031),(466,1135043460169924701),(468,1026942225639629000),(470,1558295504352665629),(475,16644882661),(479,12322906976431257542726),(485,66499000721098271890817167),(486,13960339651),(487,7933036814230610911367),(496,73148535410267814542245953),(501,75264524628593670587252930),(502,133606837706953),(503,8412670175645416308881),(507,9298212957725321977899),(512,38884340952089902338576044580126580750),(513,12765561280206010277919),(516,118761685950611),(520,1089990970819895442),(522,3689749680743579713554),(523,981890282352754721),(525,37782289530702285125320736),(526,105563317993505),(528,1089984369185382415),(529,1585317101915709472),(530,12322785372643577421855),(535,31905285437549639969314025406152704140),(541,53199119357155448965939336),(542,126457193283752),(553,114363102224523),(555,127008023109779),(560,194067829317658),(568,113810125045899),(571,9150666051479267893455),(576,73148498525821505893679250),(577,1414163272302845981),(578,131956832125040),(592,927847086824210465),(594,86441553765684210439553055),(595,38883813485617791311710777597212483598),(596,12323397936960361848846),(597,138553297944732),(598,1585329197147226129),(600,8929156479613297377414),(601,126458199769116),(603,309519165923766780676683456544),(604,139104932995265),(608,309519165923766793322409361440),(609,114363102478351),(610,15089733908562725388294),(612,16242229475),(613,16242262243),(615,414374601393692689),(616,277331515939597768003812868140),(619,125908511481958),(632,14362828886),(635,1581230),(636,7637740263871517638790),(639,65289926773522869340684302),(641,8486466158036507517062),(643,102815008792729),(647,1080992019110232232),(648,932341339932188702),(649,11142324371710468816943),(651,616566985868164853188513087682),(654,48060594291948071934803992),(656,100954161428869262558674958),(657,136903694934202),(658,41210753670516480910676504465290494096),(663,1085463728873414795),(664,1116979577060073505),(667,75264524556531677361733805),(668,13429788191944845393964),(669,65289926841077414312402958),(671,76171514199765411928866988),(676,1135039063399415980),(677,2398346971951317467168),(678,8634058098081557733406),(680,13578388967448719728672),(684,96768432914478),(691,136905506881751),(693,16443400378),(694,1117012018358452376),(697,4612231004564197179424),(699,1058460275534078091),(700,1139547611231813862),(705,1080969473349263407),(706,1117027414004392116),(707,1135041812513849524),(716,36574175408367542557073440),(717,36574175403863942929702944),(719,72541415948638605697663088),(721,792726998207307791),(743,4908803684930373382123112383242254),(744,91281500304240868482998314),(747,14351864145614343323654),(748,8486466158039661658246),(749,14499438098204019736582),(750,75264524642109967430238414),(751,14315123789751604543522),(753,14647165183078376472610),(754,15089887040847405711394),(755,267427390608980068933149515790),(756,3023169),(757,3514655),(758,3547451),(759,309519165923766794971811274812),(762,3318025),(763,1035946125889749135),(765,3547409),(768,3449113),(769,3547417),(770,125906967576609),(772,3416349),(773,3514653),(774,1085494517682217105),(775,3383583),(779,136905573982361),(780,3547423),(781,14794739135668052885538),(782,14499591248083033849922),(783,219910379454550),(784,215512332943446),(785,222109402710102),(786,788217906391629963),(787,3186987),(788,3219755),(789,42041460236456695129922967692427534473),(792,3481903),(794,97025226288650439978000449),(795,118761685901447),(797,3383611),(798,238048294428714),(801,3121467),(803,7084337941660231131169),(809,3547457),(810,3219811),(811,66498926925102680015872140),(812,3219787),(813,3285319),(814,14942313105852063088706),(815,15052993570294320398402),(817,27808651491857247890653213),(818,9298244509318241714379),(819,1121528814004191366),(820,10551893412126692392977),(821,34156139369251542462447686),(823,3481935),(824,138553901154425),(826,16241074259),(827,500915584819723041118006952914951292125218),(828,80273610948709),(829,981890282352779328),(830,138555109851260),(832,133606098829414),(834,2842945),(835,2842911),(837,3514715),(839,1597526),(843,3023201),(844,7084261373319203307553),(846,1035908187906162790),(847,87421711761553),(848,842260551761551505),(849,3383655),(851,972894078214807688),(852,16241082426),(854,32342381650910976496189482),(855,1089987119039111302),(858,87971601719431),(860,133050705985670),(863,87421711687819),(864,1080944184179867760),(867,36272091504896278249619508),(868,1121529364297031849),(869,702641815480746012),(870,1116972981198831736),(871,1053922586415644778),(872,657604719695413264),(873,396360199998488593),(875,4612231004564197171232),(876,96217938993297),(877,15436464265),(879,3416445),(880,87421443252270),(883,3383659),(884,83572547919905),(885,9187564032778806075537),(887,409871548636438542),(888,4169432583403485921312),(891,1504245711217238030),(893,66496823744058005491163275),(896,117112015798416),(906,8929156464219262148742),(907,596757829619378413292138127536),(910,1089973372794183741),(912,15052993573043099418649),(917,1089990971021189255),(921,4612231004014441357344),(923,105563720744993),(924,8929260075601551114414),(939,9150666051479267909830),(942,927847086958428193),(948,120410416078987),(955,616566985867709920896671506464),(958,986406526565703814),(959,470970237928200221631537325737655631298570),(967,1035933478015516705),(970,16241623133),(971,1589832797848731696),(973,856725237389638869256136818714),(974,8928940283740298387549),(975,264946674421302480245042307086),(976,1135041812513890484),(977,1135044011537268916),(978,4169450597799847788561),(981,14020647011082119643196),(1009,113812741693515),(1016,1562766664964194318),(1022,14497276099),(1030,113810125045895),(1041,133054732566609),(1043,136355750314104),(1044,309512515282083774287235506190),(1047,126998894862351),(1058,16242139194),(1068,1135006073687965820),(1069,1085481320052826251),(1072,1053947876525031457),(1084,864786795631353905),(1085,981890282486972449),(1086,1026942225639678146),(1087,113813011112078),(1088,11806956600814805155872),(1089,1117019161626460249),(1090,16242270298),(1091,1292568831210160160),(1093,10551947470165694996502),(1094,708176663915671796788658446358),(1096,1117012018828288152),(1097,8412692696941886718105),(1098,3383599),(1099,1585315452715278367),(1100,190769294434330),(1101,16242139242),(1102,2892091),(1103,1080990364070625361),(1104,1080950781651853342),(1105,1040456872678252686),(1106,8412692696942356586638),(1107,3481963),(1108,1364634672860545038),(1109,11806425149669892284448),(1110,936862535235281035),(1111,15237983500606471004174),(1112,1585329197147168785),(1113,16644882646),(1114,10551947470165694996494),(1115,10551947473466041819150),(1116,614091710584585833374241325254),(1117,37782289566731082144284704),(1118,11142315338119512449038),(1119,24181431311140196295327758),(1121,309517351981630540618521722909),(1122,132506722082992),(1123,73148535450835391130886159),(1124,114363102126219),(1125,96718677547955175890878481),(1128,19647258443765338347929626),(1129,4611978784842518446111),(1130,1121528814205984944),(1131,105559961894958),(1132,136904768675993),(1133,3121505),(1134,3357703773920434716701),(1135,963850593868234838),(1136,3514721),(1137,2892097),(1138,176477790928928),(1139,1090003616478724310),(1140,157786093256736),(1141,3121473),(1142,3383643),(1143,16711876789),(1144,2842939),(1145,3416379),(1146,1292566082363932698),(1147,981864992377716826),(1148,3394561233270834855965),(1149,1134987379708313724),(1150,864771402066083904),(1151,837749804301860922),(1152,133048490663983),(1153,133053457080411),(1154,1040449725382910154),(1155,157783140196366),(1158,3547439),(1159,238047489024014),(1160,9187564043225576104141),(1162,932341891634380959),(1163,86446239720617418101612558),(1164,14315123807345938333762),(1165,136353804664890),(1166,136353804435486),(1168,869282149525782664),(1170,194067023912974),(1171,3394597262067920928800),(1173,96217939001483),(1174,1761475),(1175,113811198828698),(1176,132504104698031),(1178,2398346971951317385230),(1179,3383631),(1181,1589814654229069838),(1182,3416411),(1184,23879015370781403396653070),(1185,24181431293125797785845777),(1188,62871780463815627174445190),(1189,1035945575462789254),(1190,1134992872366907451),(1192,1089973374874558525),(1194,12885770304),(1195,1026938926433157255),(1196,118207299010694),(1200,1771099117852869967886),(1202,309517654212968340240143351840),(1203,118211795427475),(1205,16443195538),(1206,16242229462),(1207,8486340030308973068315),(1208,2040037),(1209,1711436585662898236),(1211,8855414550312466382990),(1212,3481969),(1213,8892357580805304344770),(1214,131955691233424),(1216,2398328957552807903246),(1217,87421711761561),(1218,37783211921949166198521888),(1219,87971601817747),(1222,411077715929231053555777641852316170731526),(1224,1360145915297783822),(1225,19647258394225192691040270),(1227,981886983817895994),(1228,1080959577744744497),(1232,9298244486775166017692),(1233,9150422825756194070571),(1234,133605160050901),(1235,113810192195719),(1236,32644945066126123295170586),(1237,103915594293390),(1238,37782289566727782803955729),(1239,3416427),(1241,1080943079768596527),(1242,14020088508102268911676),(1243,12885639232),(1244,118761685901513),(1245,13577366650333239574576),(1247,114363102093451),(1248,7084252354570109820987),(1249,14430126215),(1250,5111783787106199801156788100366530),(1252,114363102478471),(1254,12885917760),(1255,118211594543239),(1256,7084387452663326171179),(1261,1657386792527913033),(1263,297140974678057501441261060148),(1267,11806479192865420607517),(1271,1121528813870252208),(1272,106115489833113),(1273,16644980966),(1274,3246987262537337356302),(1275,309519165923712737481087778833),(1277,127008023134415),(1278,1558314196654440474),(1279,14497276051),(1280,3394610785512663023642),(1281,87421443252366),(1283,716158662683533451),(1284,3246987288378746650656),(1286,4169450606598893985824),(1287,1585333594590093344),(1288,73148498561854700959154310),(1293,37782916774043986778587161),(1296,106690913674791253176475662),(1297,1121528814205984976),(1300,11806479223652350337056),(1302,13577312604387052888111),(1303,190771442090016),(1306,1121530463808970968),(1307,114363102445703),(1308,2515266397298923014271456770277404),(1309,11585037213481465929759),(1310,114859759342597481028821024),(1311,131957033582792),(1312,9298140900131283918875),(1315,184174372323360),(1317,136905573965977),(1318,87971601801355),(1320,100953275899622720008749135),(1321,9298244509318241714380),(1323,9187573055923462799573),(1324,616566985867709920896671514656),(1326,37781330205425513064038426),(1327,8117414157133615824923),(1328,981886983818403975),(1329,623997044324487282064988283088),(1330,932332544577454225),(1336,69521130771167260804972683),(1342,13577366650333239771216),(1343,11806208973589042167833),(1344,122105197422654854925770786),(1345,544757697290793403921059741836),(1348,9298244509318174605513),(1349,235851418894416),(1352,1085494518957662409),(1354,981870484633411611),(1355,132506990485680),(1356,454634856505781752285016908601761049657410),(1357,4612172451171568713757),(1359,9187505488733838868674),(1360,37782289530702285125312529),(1361,1585335794150318160),(1363,9187505488733100589209),(1364,26599578125296231761788953),(1366,11806479192865622130720),(1368,11806479192865622065184),(1369,139104932921525),(1370,100953275899650754803785802),(1371,972870438983245969),(1372,136905507012835),(1374,1085463729074946190),(1375,136905506881717),(1376,70730204160228680669446282),(1377,3394610785512663367712),(1378,9298244509318174679241),(1380,113810192195729),(1383,127008090284239),(1386,14430027859),(1388,1085481873164558512),(1389,1085497266528559277),(1391,94905289007702009469853725),(1396,968388282986668167),(1397,75264635327079108692246722),(1398,941365585442832528),(1400,38884584370724171464149310769110007942),(1401,8929260061855977717903),(1402,1035946125889749126),(1404,118211795869831),(1405,8929260061855977717894),(1406,37783101309035418944249882),(1407,1876088),(1408,1062978720112394410),(1409,8855432564711244300430),(1418,3246987288378746339342),(1419,105563720646689),(1421,1585335794216992797),(1422,1504264403250921486),(1423,7600923336362504347663),(1424,133052987965608),(1426,837768498281513018),(1427,96218006151303),(1430,864790096045736000),(1431,7084337941660231131200),(1434,87421443252359),(1435,1089987672217706642),(1436,131955220938833),(1437,1135024764043100249),(1438,118210789073042),(1443,623994928445985477490598428826),(1447,8966153565948462915718),(1450,968361340858146959),(1451,62266099893248066233385094),(1452,138553096110173),(1455,8892141388779454971934),(1459,1585329197416046624),(1461,7969898751338826858641),(1464,12765628834750780792858),(1465,8892357580805304238225),(1466,157783945601050),(1468,1135026963468754974),(1469,8043694749126906568850),(1472,136353804386393),(1473,9298212923638247186507),(1477,80273610948694),(1478,118761685475475),(1479,1053925882802675799),(1480,133051108237399),(1481,139101174358189),(1484,8634058125027780444298),(1485,37782289530702285125320733),(1487,136903627784393),(1490,86871082803233),(1492,1121528813870096557),(1495,126456320155706),(1496,37783211921949165929889821),(1499,9335079428126758240424),(1500,1135020365459718225),(1502,1103514962096283790),(1503,1035946125620723795),(1504,8929260061856380600488),(1506,16175112368),(1508,37783101309053563033845792),(1509,136905574187183),(1510,864776894657339417),(1511,7158129430351393734795),(1512,125355869667475),(1514,10738720915),(1516,136355750281306),(1519,106664373141642),(1521,16712007861),(1527,12765628834200420999194),(1528,13355924648408021327914),(1529,9298244509318241714317),(1530,1135012665455501376),(1534,596758433196655324194147631256),(1536,1026926830597660840),(1537,125356876333224),(1538,106115422871725),(1541,1002758937318736161087940681743),(1545,127008895361196),(1548,10604068894),(1552,927840490828922958),(1556,711654509138894875),(1562,173176302985258),(1563,1085495067438088337),(1565,11806425149670160719904),(1566,616563963442935349424070164674),(1567,27808651491857247890653210),(1568,6936696433977169379421),(1571,14942425704639981224002),(1573,529886699713699103678827380822),(1574,15053106169082238533698),(1575,1585386371215269919),(1576,1414189110893436975),(1578,1585335794418712608),(1579,932341891634380939),(1580,136905574195431),(1583,30226429398166052790698002),(1589,12987070839973459787793),(1596,122406174417886809864421391),(1597,1139543212648169648),(1598,264946977058585754074440089626),(1599,2434136767347830231678982132613144),(1603,1121528812259319953),(1604,788225053955334286),(1608,139104932790453),(1610,1139543210835968173),(1611,1085492866602901649),(1612,136128068075627420567365118791552516448262),(1613,23878683284360327426474001),(1614,7600923328665922953231),(1615,34156139315207796238442528),(1618,12765709907790410670106),(1619,1135026962529230864),(1620,792357796324418850233786949664),(1622,3394610784961363705887),(1623,37782289526198685497942033),(1625,136905372786904),(1626,15571148995),(1630,66498483964537087903039633),(1631,321263112565330333312722423503567937839244),(1632,264946673867810079443064709137),(1633,4612095893826194112543),(1635,9150639005139001606187),(1638,62870046285209169762017416),(1639,16644980950),(1642,136354878177310),(1644,539769061058762446553242501160),(1645,1135035763588415581),(1646,41875144472763757057525538908229812372),(1655,9150639005135377129515),(1659,6369300612288459218998474782474287),(1664,7600896314764337471503),(1672,86871619674145),(1681,981883686357368922),(1682,1116994972370542650),(1684,963853892805378081),(1685,810742502202146832),(1700,126458468679770),(1701,138553901891708),(1702,1035911484024758359),(1703,136354073329754),(1707,136355549724784),(1709,136354878570574),(1711,14698528846),(1713,98967590600824),(1720,136354878406714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2543248ab11089 0x10443a848f107a 0xf6c01a87a70372 0x44009881b07b2) (w 0x123c55886a88083 0x25aa09cc1b9020f 0x16cc2b08c970512 0x4e443a41cb8baa)) (q (w 0x214418282c70396 0x192209cc4890372 0xf5c0208139012a 0x206c01a87a71046) (w 0x441bb80110026 0xd43d3881b0116 0x71c0fd81768023 0x2040f480370bbe))) (q (q (w 0x243c05a8075010a 0x80c4938307052e 0x1a6c329890d0c32 0x1e24400884f0976) (w 0xf5c01a87a70372 0x30f2020c0110026 0x21d429e85430996 0x89c60987c31562)) (q (w 0x316465989ef0852 0x6e440188511446 0x25240e58874812b 0xe2441e872b091e) (w 0x112439888930756 0x21cc482834f0562 0x200c4288095199e 0x4400983d7006a)))) (q (q (q (w 0xc1c3b880410912 0x2560dc8305058e 0x16842d986371421 0x16aa09cc55d0baa) (w 0x4e40378543153e 0x25b401a880310a2 0x41c43a413993e6 0xc1416380950272)) (q (w 0x4400983d70372 0x2563b880410912 0xb3c2dd8c5110cd 0x123c41e85bf0f86) (w 0x18ec01a87a70372 0x72e2a28ada820f 0x157428682a11641 0x174c57541cb8396))) (q (q (w 0x4e40e5806f0a86 0x25b44f9810710ea 0x1be244880310a2 0x14042a28ab3051d) (w 0x231c11b41079446 0x316209cc0350f4e 0x1f0c16785c90ae2 0x21d4247883d0b7e)) (q (w 0x333c51181070a52 0x225436f806f0272 0x6e404a86490c96 0x104008801307ae) (w 0x31ec38b406f8ee2 0x85c41e848f10ea 0x25635c89ef199e 0x25b44f980e503c5))))) (q (q (q (q (w 0x1c2c0488097012a 0x1bc120824d03ee 0x4c1eb80110082 0x1e9c0dc880310a2) (w 0x78a008c771006a 0x11241a789f303ea 0x20b422680350c6e 0x372009c0110322)) (q (w 0xd4020c9f303ea 0x442268191105a 0x1e9c65983a280df 0x14ea04ac44d006a) (w 0x219c202883d091e 0x21442a38541067a 0x10a072c4471006 0xa542f28c130e3a))) (q (q (w 0x200442788511642 0x1582021c1b90f12 0x4c40d808b01ca 0x11241a687a70ee2) (w 0x113401a80950482 0x440c8882d00de 0x1014184883c81cb 0x304c433833d0f86)) (q (w 0x21d463d85610a86 0x1dc440188510086 0x90c12380131036 0x11241a6844708b6) (w 0x76c0c8882d089a 0xd43d389ef10e6 0x4404a82410372 0x325443a404380de)))) (q (q (q (w 0x254120804301ca 0x12f2021c01100de 0x161434882f90f2a 0x200c46a8a97115e) (w 0x440c8882d089a 0x1e9c009881b0116 0x10c1eb8771006a 0x19ca037c545039e)) (q (w 0x112419f8425121e 0x22c0c8882d089a 0x2563b880350f4e 0x10143488c551079) (w 0x1e9c0458447115e 0x11343b880e5806a 0x1c2c5b98191105a 0x206c1eb8095049a))) (q (q (w 0xd43d380110026 0x214440180430372 0x72e2bf8a348273 0x20f454084230cb9) (w 0x2c842028691052a 0x116c0ed8447115e 0x21d403781cb10e6 0x1e24400884f0272)) (q (w 0x22c0c8882d089a 0x2dcc20982410ee2 0xf5c04a824d0e16 0x1e9c00880131036) (w 0x200c02181b9006a 0x15fc2d3406f90a2 0x4e407288748273 0x1c2c5b9806f13e6)))))) (q (q (q (q (q (w 0x10c1eb8095049a 0x64441680131036 0x21443b88011089a 0xd43d381b91006) (w 0x11ec34289e68023 0x62c0d4811f0e9e 0x123c0dc8b550332 0x27cc1f584468027)) (q (w 0x1134401885112da 0x291c1e14043866e 0xd3c03a881b1046 0xd542248143067e) (w 0x39622688e680df 0x208c550806f0f85 0xd43d381b90e16 0x4c2478449069e))) (q (q (w 0x1014439883d0b3a 0x39422384091966 0x4433a844d0086 0x1d3c24e8bb08027) (w 0x16742ca8731034e 0x1abc659887308be 0x6e40728355088e 0x2cda021c44d0022)) (q (w 0x1124223873901d6 0xd4009804312da 0x16cc39c4013889a 0xd44b68449088e) (w 0x104400480728087 0x214408381cb16e6 0x16c422380351006 0x9342e7406f8086)))) (q (q (q (w 0x6b40d3870b0842 0x1bc439845f0e62 0xd3c43385b3107a 0x111c2d785b10d5e) (w 0x10c07283550892 0x6e4226801310ea 0x4e00880350f4e 0x28243a781a91045)) (q (w 0x206c3e183810442 0xff443385b3107a 0x16c4357833f069e 0xd5422484470b5e) (w 0x239c00880430026 0x89c4f740438086 0x11ec41e406f9446 0x108408f877d0f3a))) (q (q (w 0x23b41e18a5100ea 0x1e9c25f8691126e 0x10c43a8013006a 0x111c1fe833f06aa) (w 0x44224834f1036 0xa62039ccb3199e 0x6a4398874f0562 0xd3c0398823035a)) (q (w 0xd5422484470d5e 0x6e46598ccf10e6 0x10c43a80130022 0x10c020896c8087) (w 0x2cf42404041806a 0x50a021c44301d6 0x1ce4b6828d0e2a 0xa243d086670b49))))) (q (q (q (q (w 0x10c4e780730902 0xd4401885112f6 0x1044b684630022 0x2bd2021c5c313e6) (w 0x1d3a039c00501d6 0xe4c0a088e11636 0x62c4e1811f0822 0x1f0c1678afb15e6)) (q (w 0x10423180130372 0x25b4021807313e6 0x62a072c0350022 0x4e600880210586) (w 0x39409c83591679 0x27cc233804300e6 0x2bea021c96d0082 0x1042072c0350b66))) (q (q (w 0x118c07289c30b62 0x21d44b6804113e6 0x14345e040e58086 0x1cc4bd82890aba) (w 0x21d42a180e5051a 0x27cc2318a9f0086 0xd4401885112da 0x10843cf40438082)) (q (w 0xf5c5b98867107a 0x214408385af0b62 0x206c01a87a71006 0x19441ed807081cb) (w 0x21d43bb8ab1188e 0x2444120881b01ca 0x2a7c2318623118a 0x200c42885910a02)))) (q (q (q (w 0x4c0dc8801109e 0x10cc02184df0082 0x934180889a81cb 0x6a4398870b0562) (w 0x1df43a781851306 0x1ccc2b9883d093a 0xd43d381b9059e 0x21cc008804303c2)) (q (w 0xdca09cc7c301ca 0x149440d88230842 0x1d3c0da81a9034e 0x7f40dc885111ba) (w 0x50e3e180350f4e 0xf5c1ed83d90031 0x206c19f83811412 0x93438589fb0896))) (q (q (w 0x20f42658a910286 0x21d42d788670b62 0x10c3e180e50272 0xd43d380110026) (w 0x6b423a40198372 0x1c2c00c841f0d5e 0x20f45488143049a 0x16bc2d884cb10ce)) (q (w 0x784072813910ea 0xd43d381b90f86 0x4402180410026 0x39609f869e8033) (w 0x12742b98a5910e5 0x4e602181b905b6 0x21cc0a1c2b11301 0x62c03a85070e62))))))) (q (q (q (q (q (q (w 0x394385824d027e 0x16cc43a81390e9e 0xd43d380110032 0x123c01d413f8372) (w 0x2444433883d1036 0x4fc54f85bd0b7e 0x4e43a780e50e16 0x6415a85b310ea)) (q (w 0x1e24400880310a2 0x10c020801102e6 0x1a6c486839e8023 0x10c0098823097e) (w 0xd43d3870b049a 0x150446a40138372 0x132c0ed8b2104ea 0x6666788030a2e))) (q (q (w 0x183461b82751641 0x6666785010032 0xee4bd842918b1 0xec08387a118b1) (w 0x14045f180190026 0x1040218011199e 0x14e2008c80310a2 0xc94009c1fd1562)) (q (w 0xe1c11987c30d66 0x7ac10c8c130bc6 0x24341838305052e 0xbbc3d2869b0ca6) (w 0x1e244278851095a 0x4443689010372 0x6626f80350f4e 0x21d43b48aa11079)))) (q (q (q (w 0x2c845e88c91001e 0x304c0ed81e10f86 0x6e440188510322 0x10622680350f4e) (w 0x104021cacf1059 0x21b41f38019089a 0x24d2020c5910022 0x69c0c5895100ea)) (q (w 0x6e41498bd501ce 0x1e9c008886d1202 0xa3425840e5806a 0x6445c881e101ca) (w 0x8bc02d80b881cb 0x8cc33b81f906ce 0xc1414b81eb058e 0x24342fd8979060e))) (q (q (w 0x1a6c34a85290ca6 0xf9c25682ef0f4a 0x1134072804280b7 0x164402081cf00b6) (w 0x1e9c43689010f12 0xbf4141870b09be 0x10601a80110372 0x19da021c5990b35)) (q (w 0xd940f588950d76 0x137c3c483e1073e 0x18d41828307052e 0xf9c02188730082) (w 0x4443689010e16 0x1060dc80350f4e 0x10c020805b0031 0x1e24385828307ce))))) (q (q (q (q (w 0x21b448081b905fa 0x137c01a87a70022 0xf429583328033 0xd43d38901056a) (w 0x189c35b80130f86 0x19dc2ef85e5064a 0xa5c0f582190466 0x25e418383050aaa)) (q (w 0x1a6c34a8653121a 0x1e2442786f1097e 0x4443689010372 0x21d2009c0350f4e) (w 0x15dc2d988670a56 0xe1a01ec01110da 0xf42a9804183d6 0x2d40f0828d0d72))) (q (q (w 0x1e9c4808789052e 0xf941eb8019006a 0x137c00983dd1036 0x20f201ec01110da) (w 0x1d414683531206 0xf5c480805b846e 0x137c00983dd1036 0x22ac32888e10976)) (q (w 0xd43d3801110da 0x171419940b98372 0xf601e80b881cb 0x1b0c470805b0975) (w 0xd43d38901007a 0x4c1ee881b07ae 0xf6008886d09be 0x304c0f5820d070d)))) (q (q (q (w 0xc1c07282970aa6 0x238432486bb0976 0x214401e8633112a 0x1e9c48081b90f12) (w 0x137c00983e5006a 0x1dc201ec01110da 0xa4c51d80e714ca 0x1f0c0e785af10ce)) (q (w 0x16c2c0828e80b7 0x14a42ea85b1107a 0x192418380410aa6 0x1e24316889511e6) (w 0x4443689010372 0x6426f80350f4e 0x7f4119405b90e6 0x240405cc5af10ce))) (q (q (w 0x3963e180350f4e 0xf7440d83e500b6 0x4443684df0026 0xb241658951058e) (w 0xf43e182cf10ea 0x2e2009c4890372 0x240400986c5121a 0x4443680350f4e)) (q (w 0xf43e182cf10ea 0x243407240138372 0x21d400984bb0d36 0x6e401e87c3059e) (w 0x2212009c01110da 0x6e414088751176 0x219c008886d1202 0xae401a87a703fa)))))) (q (q (q (q (q (w 0x6e461d86490c76 0xd43d3801110da 0x21d42478134807b 0x249c01e87c30b66) (w 0x21b448081b90026 0x4e01a87a70022 0xe2c44981430e61 0xd3c56784cb00ea)) (q (w 0xf7440d84771146 0x16442cd8ccf07ae 0x6e440188510026 0x1e9c008886d1202) (w 0x86c6674013806a 0x1e9c0dc85910b32 0x1134008886d006a 0xe741a3403d8026))) (q (q (w 0xca424d8937193e 0x1cc422e845902ce 0x1abc0d481ad0e9e 0xd5430f84470cb6) (w 0x6e4400884f0866 0x21cc226801909be 0x1e9c4808095007a 0x21b41ee8013006a)) (q (w 0x29340c2403d8022 0x20b45c881ad0112 0x200c1ee8095007a 0x1e9c008886d1202) (w 0xf60098019006a 0x6445c8809b1405 0xf440d8acf105a 0x4e00c8013089a)))) (q (q (q (w 0x66224834903d9 0x25b44f98011089a 0x644f9403d8026 0x16e008801312da) (w 0x226458807b1249 0x18cc09485eb02ed 0xb2c11985df006e 0x1e24400884f03fa)) (q (w 0x4443689010372 0x5da04ac0350f4e 0xdc1f280b98202 0x1aec09084bf038e) (w 0x26bc30085eb11c2 0x18b43178633112a 0x1d43c48801109e 0x4c42f803d0112))) (q (q (w 0x214008886d1202 0xaa401a87a70102 0x28e2072c1b9055a 0x5dc25d8159189a) (w 0x17fc301860f0d36 0x197c01380ed021a 0xdc2fa810907ca 0x2d44c685e5038e)) (q (w 0xaa4156809501ca 0x20044278307060a 0x2141cc81b90f12 0x1c2c12c88670102) (w 0x217c01e87310112 0x1e9c008886d1202 0x214402d8a9f006a 0x25b403a89f31006))))) (q (q (q (q (w 0xdc05c40958026 0x213c15482ad038e 0x1d40dc87891002 0x21b4480803d0112) (w 0x1e9c04080850022 0x3bc08840b5806a 0x71c2f9865f004e 0x21463c85db098a)) (q (w 0x3640bb40278102 0x154a05cc0fd021e 0x13d418a84e70a26 0x2e42ed80270cc2) (w 0x48425f83e5016a 0x1b9c300897911c2 0x194430788950d46 0x254324864d0c9e))) (q (q (w 0x204385825910ce 0x20044278089010a 0x4443689010f12 0x217c2c680350f4e) (w 0xe64398803d077a 0x25b4428805b153e 0x1d400989f31006 0x1df41c483ce804f)) (q (w 0x6a43a78491107a 0x12ec25683d70e16 0x25b4008886d097e 0xa4a044c03d0026) (w 0x39c51f82c517c6 0x9c3b8818b0312 0x16c233801100ea 0x9e00989f312da)))) (q (q (q (w 0x26c0c580890311 0x25b4428805b153e 0x1c2c00989f31006 0x9c487869b095a) (w 0xf401a87a71202 0x5e2044c01110da 0x444368901120e 0xda04ac0350f4e)) (q (w 0x258416e80ff025a 0x186c2f28645189a 0xc1415482ad02b2 0x1e24400884f060e) (w 0x48425f83e50e62 0x219c04a885f0d62 0x214402d8a9f04b2 0x12b438589f31006))) (q (q (w 0x2243b8801312da 0x1b1401e869b0976 0x444368901121e 0x9c0dc80350f4e) (w 0x3f40ff8000806f 0x5ec11a88bd01fe 0xdc324860f112a 0x213c12c8867012a)) (q (w 0xe6439887891002 0x25b4428805b153e 0x12ec00989f31006 0x12b438584bf07ca) (w 0x2404013890f0d36 0x21b401e80350f4e 0x604487710022 0x1f0c41e81310129)))))))) (q (q (q (q (q (q (q (w 0x3ac14680e70796 0x404880970d72 0x122438580890ee2 0x243c34d84bb095a) (w 0x444368901004e 0x4c4b680350f4e 0x11ac00c4001807a 0x27cc4b680110002)) (q (w 0xdb451f40018026 0x11ac00cc4490b56 0x25b400c89f2804f 0x12fa00cc0110026) (w 0x3ec045890f0d36 0xf743d389010ee2 0x1cc443680011036 0x4c4b689f3004e))) (q (q (w 0x2542013c0350022 0x62c0c481a9058a 0x243c18280750842 0x113425f869b0ca6) (w 0xf7401380730032 0x4c4b680011036 0x6e4008886d1202 0x1ae2000c0350f4e)) (q (w 0x281c4c1813b166a 0x1dc4398874f0e16 0x65c0d1819f034a 0x5c2000c1b90002) (w 0x27c55e40118186 0x660488ccc8027 0x34a013c009179d 0xd603681690226)))) (q (q (q (w 0xde1ee893b097d 0x1b1201ec1af0309 0x123c23c405b921e 0x25656083d48113) (w 0xc3204dc3df026d 0x1a1c23f40b5864e 0x36608f847a8173 0xaf2072c5011969)) (q (w 0x1fa2076c2190426 0x32d41ab40ef8ffa 0x2e445a40fb8a02 0xda427640fd8262) (w 0x81c644410186ae 0x4261f88560820f 0x237a086c3110149 0x43e59a86bf0d42))) (q (q (w 0x1d8a088c19f0f9d 0x68c0cb8723021e 0x5c135810c821f 0x436278818d00ba) (w 0x43c3a141118222 0x43405287cf0222 0x6340c18c4a821b 0x6743a181950ec6)) (q (w 0x43e0868d290dfa 0x43c46f804d1305 0x1d0c0ca8763130e 0x43469486fd033a) (w 0x5844f8410f831a 0xf40c4801b1242 0x1f3c3a18763021e 0x6940ce8d29032a))))) (q (q (q (q (w 0x6e08686fd031a 0x158a01ec381099d 0x265c200410d8a0a 0x4461ee84be821f) (w 0x3da090c49108f9 0x114432f40f784b6 0x49c090412d889e 0x20ec09887c08243)) (q (w 0x4de1278232826b 0x28b209cc1d71801 0x2daa09fcc3b0bd2 0x31c00841438366) (w 0x56604583c48023 0x5a0b0cb1d103d 0x23ac4b940238046 0x93c4dd4167860a))) (q (q (w 0x6340648b168307 0xc03080308323 0x18621b83c28063 0xf20cec381117d) (w 0xf343f2403d891e 0x16e465687ac835f 0x6d63ad8001091e 0x5e20dcc5b50001)) (q (w 0x20e5c1310492 0x2ae43e241e58b72 0x1ef427480010b16 0x2c920f4c1e50b1a) (w 0x145c0808abf00de 0x4060ed85010f62 0x295a0f5c57d18b1 0x2c94037897b0076)))) (q (q (q (w 0x1ec40ed810103d6 0x16d43df403b8f76 0x28020f6c4c10203 0xf941a2844102ea) (w 0x21404081ed07c6 0x1a6c348890f02a2 0x1ee43bc848f0976 0x5c12784ed067e)) (q (w 0x1f1401d87c103be 0x42c687bd0b16 0x16ac3ac844d0866 0x1ef20a8c58b0f8a) (w 0x277a0bac58d03be 0x12f42e3844f08a2 0x220416b848f05d2 0x1af432988e10dbe))) (q (q (w 0x1ef42a986c50d86 0x93c3d7858b0b1a 0x14ac08041ed8f82 0x7b40ba80168203) (w 0x10cc01d87c10202 0x16343de815109de 0x7a4000858b0f8a 0x1daa01dc1b503ca)) (q (w 0x622080c58d1986 0xc28141518156 0x9c06389be82eb 0x30140eb8c02804f) (w 0x2e4c2b4819a836b 0x77c0eb82a51ac6 0x66e01c85911796 0x218a0f4c1d703a9)))))) (q (q (q (q (q (w 0x4062c68d490202 0x7b618e831f07a9 0x7de1ea83a707a5 0x13da0fdc5b70001) (w 0x10f451b419b8336 0x16d440d41e383c6 0x1d41eb86ee83ff 0x8ac4d587410ac2)) (q (w 0x170414581d500ca 0xc2c25c8bc5101e 0x13dc136803903fe 0x4a0ffcd5f0336) (w 0xa440ea8bdf043a 0x7fc3b0881b0516 0x9b418587e5178a 0x14fa0ffc19b09ee))) (q (q (w 0x12e40ff81c90a1a 0x66c27b826d0072 0x2e4c5db41ff8fca 0x23dc37786ca8407) (w 0x340a6875f090e 0x11b455384af0642 0x8262b485c0829b 0x16dc2c384310235)) (q (w 0x2c040a685a70412 0xbc1eb83e9078e 0x28c054856117fa 0x8ac48a8075013a) (w 0x754032821d1356 0x2f14101803901ae 0x9b418881df1262 0x66c27b81ff03ae)))) (q (q (q (w 0x6d401185b3005f 0x8e017803912e2 0xbe0c689a7162d 0x25220a6c50d0ac5) (w 0x93c06241b5915a 0x80e0ec81e283ff 0x4a104c13b0d3d 0x124c4614013840a)) (q (w 0xc60e480308423 0x84e53883cd06b5 0x1a9a10bc17305c5 0x6540d0421988d6) (w 0x9e0058026832b 0x2bc20d0c0030369 0x6cc01a41b58156 0x86e26a877e806b))) (q (q (w 0x2c042af84e90a4d 0x81c2a08abd00a2 0x1644132421f84c6 0x9344438178844b) (w 0x47c620422d80f6 0x358a117c47f08f2 0x1c2211ac0390b22 0x16343da423b80fe)) (q (w 0x4e4498423d8f7a 0xe40cd859115fe 0xfcc576413989ee 0x87c2b08527072a) (w 0x8d42858541040e 0x12e401183bd0f46 0x16d426486c90b76 0x5c0cd826d03be))))) (q (q (q (q (w 0x2d1a103c03900ba 0x3ae00780eb0522 0x48c10fc49d0329 0x20c43b186fd0e86) (w 0x1c1410f87488247 0x87e431896f0ed6 0x87c2c681230f69 0x2ec38081bb0432)) (q (w 0x26ac1158561017a 0x8c1de81c900ca 0x77c18889310972 0x4e402e801704da) (w 0xbea032c19b0072 0x5c49884b901ae 0x66c01c813900ba 0x75c11a40bb80ca))) (q (q (w 0x5c49880bb05ce 0x196032819b00ba 0x2bfc4d580d703a9 0x6ac4d089310b22) (w 0x5c136831100ca 0xe425c813900ba 0x6dc07540bb8336 0x2a5c57683f9065a)) (q (w 0x8d4103822b0ac2 0x840bf809f01ae 0x6c40d589a10176 0x9b4498831100ca) (w 0xef409c805d002e 0xe40cd84b90046 0xe60f8876a8047 0x73c5e0829112d5)))) (q (q (q (w 0xc202ecba90392 0x2c40aa4031809a 0xfe421581690062 0x8a4111833d154e) (w 0x2e92018c1d110fa 0xc2032c18d0162 0x8ac111810907e6 0x1f5c2c687ce8063)) (q (w 0xc458b806503de 0x1965d48023031a 0x1eb4174889d18a1 0x2ee3f087d10fb2) (w 0x20e2038c0710c81 0x314443587071542 0x9342478926817b 0x2f43e386f30f6e))) (q (q (w 0x4045d7407180e2 0x118c0d480a5017b 0x2ec03886eb0062 0xb1c2da85b700ca) (w 0x8ac111856107ae 0x2f0400b829105ee 0x8c5d481c9039e 0x142c02e85a7089a)) (q (w 0x123c54586408063 0x16dc3fd87ed18a2 0xc7c40587b10a4e 0x169c22680310646) (w 0x73c5e0801700ba 0x2ea40e4821d058e 0x8ac111856107ae 0x8ac111855f0582))))))) (q (q (q (q (q (q (w 0xb942d68bc08063 0x2ea40e481cf0062 0x205451088968063 0x8c2c6803911ae) (w 0x1962c6869c80bb 0x8c0528b1700b9 0x294032852f0026 0x8c45d4802315ea)) (q (w 0x87455e807503ba 0x8ac111856107ae 0x16345c5405d889a 0x15bc02e80a30d3a) (w 0x2af40ee8ba90522 0x3ba02ec031043a 0x774148800f00ca 0x2942db80bc80e3))) (q (q (w 0x4c58b85670046 0x8c02e80710a5e 0xc42d6821d1752 0x129a018c0010b72) (w 0x1763e887cd0cf6 0x5c2038c7f108f5 0x2ee0aa814f008e 0x1f1a06bccdd02d5)) (q (w 0x1dd443588410612 0x106c37f40eb903e 0x42637986f50e1e 0x1d643ba841b0eb5) (w 0x4c45f741238eca 0x53e02681548273 0x1f1c435838101f9 0x5fe40f87751082)))) (q (q (q (w 0x5840cdcb831081 0x1cda0b0c81f10e2 0x1f7a0d5c18d02da 0x26bc5f841b18a62) (w 0x2ce408441b78c22 0x5e464c890e8213 0x186410b808b01fe 0xba42b9869b05ae)) (q (w 0x1ee438c8d25091e 0x1edc3d987790f5e 0x96c37641bb8b22 0x48e091875b0ede) (w 0x1f1a0e7c48f103d 0x7be4a6873b05b6 0x203a05dc0bb02d5 0x2fd43e8416b839e))) (q (q (w 0x7c612686fe839f 0x81e0d9806d02d9 0x259210bc1a90d69 0x51447e4219859e) (w 0x8c052421d8292 0x1f6c1ee87cc814b 0x8a61ee87c0843f 0x31320a6c2690299)) (q (w 0x8d625d84bf07b6 0xaf210ac3630429 0x1cea124c5cd0c86 0x2a543db81251852) (w 0x95602883ba824b 0xba212cc583121d 0x85425d425b889a 0x1a441828303097a))))) (q (q (q (q (w 0x184430786090c92 0x16dc03b4265859a 0x9ae0d2870c84d3 0x27ba136c005169d) (w 0x111a13ac8d50762 0x1c6a140c40708ca 0x27d2141c711033e 0xa1e09880fd0fc6)) (q (w 0x73e2db85ad039d 0x8c2c681e10fad 0xa3601188fd0f9e 0x8c0c689a70741) (w 0x93403d890e851f 0x52e0a5880c8527 0xa562dc81e112d9 0x1c12017c023005d))) (q (q (w 0xa763b582998526 0xcf2150c1970edd 0x46c1b885a70862 0x78c0fb8971154e) (w 0x78401081dd000e 0x7600e802503b2 0x210c3de838310c5 0x12140c7858d0fea)) (q (w 0x16b4080411b814a 0x7842db81730002 0x78e14a80a50002 0x80a151c5ad0001) (w 0x292152c1dd03c2 0x25c454f40bd817a 0xfa400386370557 0x15ec4b642af854a)))) (q (q (q (w 0x1a02158c44d0b4e 0x42c687051196 0x12fc34d8653175e 0x5c147897b0562) (w 0x2940ee801d066a 0xfc41578295051a 0x1400182a507ae 0x1692152c1e1000e)) (q (w 0x1dac0538579177a 0x12fc277869b0532 0x217411889990de2 0xa660f082a5113e) (w 0x18dc052801d1a99 0x232a157c1e1089a 0xa6434d88630ca6 0x1c143de82af097e))) (q (q (w 0xa660f082a5113e 0x12fc0a5829d0d35 0x2be42dc844d0822 0xa6414a8637139e) (w 0x7841528005113e 0x12fc12c869a8297 0x96403a897684b3 0xd44152844d0046)) (q (w 0x16342dc80a50c6e 0x80a0a5c14b0002 0x8c40f0814b07ae 0x80e04b89568297) (w 0x85c012838f14c1 0x1ef40f1876b101a 0x78410180a50b1a 0x255c14a41e3812e)))))) (q (q (q (q (q (w 0x78e4b8809703c6 0x1414a80251679 0x25b42d6811a84b3 0x78c4b882590406) (w 0x5c15281e10296 0xa1c3ad411b83ba 0x1f544ab8075014e 0x1f444e783fd06a2)) (q (w 0x42dc840b0f5a 0x273c31b844d0046 0xc002811b051a 0x46c00e828e8237) (w 0x45c2138010803b 0x88c06583ef01ea 0x752008c43b00d6 0x181408a801103b2))) (q (q (w 0x25c01489a70e6e 0x8c003818d005e 0x335403d82ec8023 0x45612786f0805f) (w 0x162008c011051d 0x26fc1c6806308a6 0x331c63e40598122 0x1b32031c7c510d2)) (q (w 0x2ab208bc13d0276 0x7dc19e411b91c6 0x76623189a48297 0xc4c367838311f9) (w 0x78e47d86c10cf2 0x52e1a784d70295 0x1b320fbc7970979 0x1e2101c2910146)))) (q (q (q (w 0x20fc3b981b1074a 0x16dc3e2883f0262 0x8c3b985b90b5a 0x80c40e807510d2) (w 0x9b4366425990e6 0x21cc1018259013e 0x268c120823f0042 0x192415e830503f2)) (q (w 0x21a4308860f11e6 0x27e15a80230fbe 0xff42058139107d 0x7741c98af50d16) (w 0x1dcc40e808b002e 0x216c437420390d2 0x315c3d48c3b005e 0x1f7c182824100a6))) (q (q (w 0x18ec324836b0046 0xa444ab86cd0576 0x27c0bc80750406 0xbe439877310aa) (w 0x209a029c13117b1 0x1dcc029802f059e 0x1892017c0230fbe 0x15c5cc4053827a)) (q (w 0x1c8202bc94b0bb2 0x1a144fe40498092 0x77c3c8409f9562 0x2ea417a42038046) (w 0x966093873c847f 0x2136c2cf0f55 0x1f4254407780ee 0xa362038000850f))))) (q (q (q (q (w 0xa3e245848d1231 0x63435a89870a39 0x1ba468882fd0506 0xa562bd80008507) (w 0x75214cc4c70001 0x1c6a0afc06f02be 0xb3c15d429d8506 0x8ec40c42a58262)) (q (w 0xabe151881e8477 0x2158c40b0001 0x103c00042b38aca 0xa461488000856f) (w 0x215cca570001 0xfb400042c19172 0xa2e14580008587 0x2058c0b10001))) (q (q (w 0x9a400041eb83d6 0x73e0e7800084d3 0x2017c02f0001 0x76400042818502) (w 0x60af800083b3 0x1d6c3d68a3b0fb1 0x11ac1be415f8fa2 0x11342d442c58c2e)) (q (w 0x99c13081d485b7 0xb7609e892a84cf 0x1f643e682110e79 0x38c0aa816c8423) (w 0xb8e1d6875081c7 0x2cb4141c1a30505 0xb9e198856c85cb 0xbd2176c1130195)))) (q (q (q (w 0x1fc3cf42ef8446 0xa1e49b828685ef 0x315a135c26b0fbd 0x9643e842f9840a) (w 0x1d44093883e84b3 0x23fc45b8510824f 0xbee03a88fd11ee 0xbf6003800b0d31)) (q (w 0xa7614e81a31799 0x93c43c8b3511f9 0x69447e42ff8462 0x27043f043018da2) (w 0x1afc007430383de 0x8960ee82248617 0x69420d81fb1069 0xf5c120826f0e06))) (q (q (w 0x136c26c855d178a 0x7440e68859165a 0xc460f287bb03a6 0x7f461f8a5f0e8d) (w 0x21242478b9b0702 0x7ec0dc88350672 0x73442c8b2d059e 0x30c40981d303a2)) (q (w 0x90413f83f1018e 0x13642ae8bc507ae 0x7943dd82f509b6 0x5c0e981d1039a) (w 0x34aa061c2a30622 0x69430282e50db2 0x7440e981cd165a 0x238416d84ba818f))))))))) (q (q (q (q (q (q (q (q (w 0x123c06389b50dc6 0x13741db81fb106a 0xb3c061884d09b2 0x73459682a310b2) (w 0x21243dd81d103a6 0xc2a063c1df0372 0x1d1c69589870d6a 0x6340cf81a50c0a)) (q (w 0x212406380170706 0x1eec15188590372 0x2cb43f987ef099a 0x21340e881d3039a) (w 0x30e01181e50186 0x31e58b80910d31 0x2e644581310171 0x156025805502d1))) (q (q (w 0x1eb20cfc1b30df5 0x1f7a0d2c30303de 0xa8c3ba41b3911a 0x210405c87c6839b) (w 0x63402a87368173 0x26ec34b8c6a80ab 0x143446c41d187ce 0x7be061833c83a7)) (q (w 0x298a13fc0c31125 0x30c0ea42db8186 0xb9606189c483ab 0xb02181c0c310f9) (w 0x30c4ab42c18186 0xc4e06188a28623 0x25ea18ac0c31149 0x30c1d4431f8186)))) (q (q (q (w 0x13e061804e8643 0x325a16fc0c305bd 0x30c5b943238186 0xc9e06183ee864b) (w 0x20f4c0c303d1 0x30c13340018186 0x30e061862a84cf 0x2444194c2ab159d)) (q (w 0xc6418b8088865b 0xc5c24786ac8113 0x1fac40483190636 0x7f40dc87f903f6) (w 0x1ebc0dc87f90f26 0xc5e15181df03ca 0xc5c3fa858d0fcd 0xc6e2c487f48633))) (q (q (w 0xa0c136c25b04d9 0x20140f282c50f5e 0x23b434886dd0636 0xa8c4048089091e) (w 0x7ec3f580230f92 0x120a044c319062e 0xc0c4824283859a 0x4bc0bc4317959e)) (q (w 0x6a40c4412f8106 0x2fc218cc075193a 0x19bc453815909ca 0x1f820acc3810d12) (w 0x4c40ac82a313fa 0xe040fe87d70eb6 0x85c35f88fc82b3 0x13fc235841c8637))))) (q (q (q (q (w 0xc6c37a848f02ae 0x163405280730632 0xc663eb83bd041e 0x84218dc2090635) (w 0xad415187e10632 0xe040fe8515077a 0xc942b0415982b2 0x7f410889cc8633)) (q (w 0x62a108c3bd0a2a 0xd2403940938126 0x2ba215bc2b70896 0x261c0cc433387e2) (w 0x3417e41998352 0x48e450812285fb 0x24002820916ad 0x1afc47d40098276))) (q (q (w 0x5da19ac209042e 0xce6044817b1816 0x12fa19ec2630a6d 0x12fa030c67300c2) (w 0xa843ed434588aa 0x61e0d481868543 0x6a624788e51559 0x96e470825b088d)) (q (w 0x330a1a3c18d130d 0x2242624349832e 0xd4e044891886a3 0x18721aac0890cbd) (w 0x2242eb43578112 0xa7e044829e86b7 0x2a621b0c0890d8d 0x22409543678112)))) (q (q (q (w 0xda604484d08257 0x31e21b5c0890705 0x224094436d8112 0xdc604487208253) (w 0x4b21b9c08918fd 0x22410a412d8112 0x8d60448234842b 0xa3a132c08904c9)) (q (w 0x224024428f8112 0x22605186c08093 0x49215ac2b50149 0x8c18d412582e6) (w 0x40608082b48637 0x1f043e384b70f7d 0x8b43ec42b58f5a 0x3f2116c76d0e0e))) (q (q (w 0xac40bf40fd87fa 0x29044a0417f87fa 0x1fc58a43778336 0x6e43878bb90336) (w 0x5fa19ac81f066a 0xcd43ba808b0372 0x21040d182210ea6 0xff415880170e6a)) (q (w 0x1f1c0ee844d08d6 0x1f840f284490896 0x88600e881f0046 0x20c42c681e110c5) (w 0xfe2110c0250442 0x151c0bf8537173e 0xbe4027807503b2 0xc41d08abd0a5e)))))) (q (q (q (q (q (w 0x754009820504c6 0xa2c148800f03ae 0x202c0f28221058a 0x21dc011858d1062) (w 0x8da018c8630b12 0x155c271804f9152 0x4f40d2405b80b6 0x3b42e64147828e)) (q (w 0x27443ec40ed85a6 0x1eb40cb875882ff 0x1dd40cb87e0840b 0x98e2958a0c8443) (w 0xac624788e91169 0xcd616782a31015 0x44414b83650081 0x19243488305060e))) (q (q (w 0x43613d810c8083 0x2de183810b016d 0xf0a085c2930d35 0x1eb213dc52104f2) (w 0x5a14bc7d10262 0x97c58b4307849e 0xa408e425f84c2 0x9860fd8b78823b)) (q (w 0x32606883b30191 0x3460c680210311 0xde606880230741 0x6341bc811d162d) (w 0x32a08ec0d10046 0x1cdc036818d0042 0x1c13f8029162e 0x34408e8023162e)))) (q (q (q (w 0xde606880230742 0x3441bec023162d 0xe0c01483a08707 0x6c2014c0d10046) (w 0x8406443838b12 0x5540b480f305de 0xecc39b8029031a 0xc0c1518003162e)) (q (w 0x47413f800506f2 0x8c06883a1000e 0x38a010c1e503f6 0xecc01081e503f6) (w 0x1cdc08e830304fe 0x1c06883790742 0x86011818d0006 0x67c0b680f305dd))) (q (q (w 0x39c0a9402980be 0x8443ec40c983f6 0x634064818481a3 0x32404681888193) (w 0x236011818d04e2 0xd1c18040c98332 0x63412280230042 0x11e2046c08d0192)) (q (w 0x19b449e813916f2 0x2182064c3bf0702 0x170c06480e38372 0x7ec43d820507ae) (w 0x8c046833f0eba 0x3a406140c987fa 0xbc40ea40c386ea 0x24f411780e785e6))))) (q (q (q (q (w 0x21841df83810cda 0x30c34c805f0372 0x110c55b80c90442 0x1cdc1eb818d07fa) (w 0x1d740fd887b162e 0xe84010831d067e 0x1722061c023011a 0xa842958a7d0b26)) (q (w 0xa8c0d88221059e 0x19b449b86df0d76 0x21ec10283d7077e 0xc9419f875d03f6) (w 0x11ac18e8b1708ca 0x8c1d080c3088e 0x23401180e3011a 0x4c44d482a68187))) (q (q (w 0xe0429585ef16f2 0xff443d81b910c2 0x16243c780230442 0x6c411082cf0542) (w 0xa8c01183a108d6 0x119458b83250896 0x8140fd80230742 0x8c04680c30eba)) (q (w 0xc9414684448193 0x4760118b1705fa 0x1dbc5bc85ef1831 0xa8c11082cf032e) (w 0x4743ae81fb10f6 0x32422283fd040a 0x30c011808d05fa 0xebc5c681688187)))) (q (q (q (w 0xdd40a180c103de 0xbaa060c0f1031a 0xcfc0dc8861039e 0x1d7443d820507ae) (w 0x8c061875b03f6 0x3a422580c9811a 0x9fc18183b302d2 0xe840c680f10182)) (q (w 0x8c17e8b170e6e 0x1e7c07140c1811a 0x9041338017163e 0x3cc089814f0322) (w 0xe840c680bb0356 0x17c3ae887b040a 0x80a05dcb170e6e 0x38e2f682bd03fa))) (q (q (w 0xb04430879b0d1a 0x2ec163820b15aa 0x7ec14b820507ae 0x1a6406183250eb6) (w 0x11a458b80210182 0xbf41d0846b0606 0x19ca08ec023011a 0xb1c43083bf01c6)) (q (w 0x21ec10280bb0372 0xd643ad82970eba 0x11a4181811d067e 0xbf40fd83a107ae) (w 0x23406086990186 0x32422480230042 0x23401183a10502 0xe8414083268177))))))) (q (q (q (q (q (q (w 0x2ec0468b1705fa 0x27400b40bb8046 0x2341c1878e813b 0x143c2d540c18046) (w 0xac01681d50302 0xe840c680910032 0x1a62061cb170e6e 0x1dc47780c313fe)) (q (w 0x8c1d0846b0042 0x7bc0748cbc8187 0x3260788967088e 0x89c07a80bf03dd) (w 0xa40ea817116f6 0x33c015802d05de 0x1a64063805f0032 0x2c5c39b83a1031a))) (q (q (w 0xadc064401985fa 0x32c0a78028817f 0x11241ac836f01a6 0x2fc34c801900be) (w 0x8406182a311de 0xbf458b873703f6 0x63405d83a108d6 0x660608023011a)) (q (w 0x9a2014c31700ed 0x5a05fc019159e 0x462060c9a904de 0x95406740c3831a) (w 0x39c0ea82ef0456 0x11241a681ef156e 0x10cc07780bb031a 0xa4434c805f0032)))) (q (q (q (w 0x3cc05f8b170042 0x8c39b80c301ea 0x89c65f40c9811a 0xac01681d503de) (w 0x6ac0a780cb019e 0x30c07980f50192 0x2c5c34c805f017e 0x63421980ef0e6e)) (q (w 0x2340fd80210046 0xbb2016c2910176 0x6340d58171029e 0xa205fcb170e6e) (w 0x6405d80bf0642 0x17c17e81fb08d2 0x1cdc01082910d32 0x8c046802d162e))) (q (q (w 0x14a412085e68053 0x6e41dd803510c2 0x53c3ae801700ee 0x1d40638051011e) (w 0x7ec43d82050176 0xbf4232846903de 0x84148869900be 0x2340168b170e6e)) (q (w 0x3042a440358046 0x47c1dd83810a52 0x6e40cf805510c2 0x1cdc02f887b00ee) (w 0x39c011875d162e 0x33c01581130446 0xb1c01a814b0196 0x1a640f7805f0052))))) (q (q (q (q (w 0x1cdc58b820505fa 0xa44016846508d2 0x7ec0108023031a 0x6426f80bb011a) (w 0x794011808d0742 0x112418a844a8033 0xa60958a808043 0xba2015c2cb0609)) (q (w 0x330c01d402d8236 0x109c32b403582e6 0x1ac3758ba90572 0x20e466d8cac80a3) (w 0x17e0e0823880ab 0x1ae3e884a50f99 0x23611c81ff046d 0x211c3a5849104c9))) (q (q (w 0x494087805d1476 0x18c402f861111e6 0x5cc39b89170c2a 0x1d1202ec0170372) (w 0x1743db87d10506 0x22c48b861111e6 0x1cdc1de81df002e 0x81c13f405d82e6)) (q (w 0xe0401e84ff0de6 0x1dc16381b90f7e 0x246c24785730376 0x4c452087b10f8a) (w 0x22c1de811f052e 0x23e65287be80bf 0x1f644348cdb0dad 0x6e4075808f0612)))) (q (q (q (w 0x17c0bc8611127a 0x77c00b808b0546 0x17602e83bd02e6 0x6400d858b0361) (w 0x264202ec17300ba 0x33645148649112a 0x90c31e869b141e 0x20e40fe8993048e)) (q (w 0x77c00b808b0372 0xb3c2b984950932 0x20fc3db82a31082 0x5cc02e887b0fa2) (w 0xf341f880ac80bb 0x207c0b5857280bf 0x23e40f82cf103a 0xa8c02e87b30f9a))) (q (q (w 0xccc45688fe815b 0x1a6c17440bb87e2 0x5c05d86f30526 0xd3c22b844d03be) (w 0x2b43e387ad159e 0x112a05dc91b0546 0xf4c1bd807501fa 0x27ea05fc34f120a)) (q (w 0x2b405f831f051a 0xd2433e40c18176 0x30c66187e08187 0xa8c05d80c1014a) (w 0x2ec0ef805e8177 0x7c205dc0ad02e6 0x1d447b89930666 0x30600b83d30342)))))) (q (q (q (q (q (w 0xfc425f810b0dfd 0x115c22680c107ae 0x1f440b98acf069e 0x5c0fe8d4f002e) (w 0xb3c0dc883903be 0x17440782a31082 0x17605d87d10f6e 0x162c3ef40bb832e)) (q (w 0x6400d80bb0183 0x1d44fa405d80ba 0x30e18482a68177 0x31e40c81b910ca) (w 0x32602e883b0f82 0xf74065c043054d 0x34e3d987c5019f 0x1061ee80410aad))) (q (q (w 0x207406181b910d1 0xaba067c0d3019e 0x38e3248881059e 0x205c0ef8a3b002d) (w 0x33c071863b0372 0x9e406540cf81a6 0x32402e80cf107e 0x72c03a80208193)) (q (w 0xa6443281df002e 0x355c567834f0eae 0x25c47f40218f82 0xf9c1e981a10de6) (w 0x77c00b804307ae 0x1f1448d834f08ae 0x33e15188768197 0x77c00b8cc7026d)))) (q (q (q (w 0x452069c6150c62 0x177c071c3e509f6 0xd6c16582c9051e 0x40c127808111a2) (w 0x5c6638439195a 0x5418981df014a 0x34c0d988b700ea 0x32c09888530f16)) (q (w 0x5cc02e80c90042 0xf5c02140158372 0x2940ef80bf002e 0x8406580150b16) (w 0x56064805d02e6 0xf4c37f809711ed 0x10c1eb83e70342 0xd3c22b81df002e))) (q (q (w 0x5441f883b1a9e 0x56064805d02e6 0xc4a010c0a90111 0xa643ec81cb00ea) (w 0x292021c20308ee 0x1eb43e880430b16 0x2b402e80150fbe 0x6c0608197002b)) (q (w 0x12f200ac0150032 0x8d2021c3d90932 0x10c15485e506e2 0xac35d804080bb) (w 0xf5c05d402b8c92 0x560fd80148083 0x198a044c1370f0d 0x5a04bc491059a))))) (q (q (q (q (w 0xa8c33840a9844a 0x5a056c015019e 0x23cc15240bb83ba 0x546b840bf8c22) (w 0xbe0b9802e8183 0x1624064c733106d 0x2b400a80c1005e 0x7ec00a88b30372)) (q (w 0x135426985c8805f 0x9fc4dc81ee815b 0x54017820e8183 0x6400a88b2805f) (w 0x29043694015805e 0x19a2017c81f0e1e 0x1bcc38c807d016e 0x194c30c85fb1562))) (q (q (w 0x32e2ee8cb2816f 0x33e5ac81a5124d 0x34e40f808b06ed 0x33a000c1f50001) (w 0x6f45f1823f1506 0x27bc1208bf305b6 0xa8c0dc8a53066e 0x33e000844d0a02)) (q (w 0x11ac62c82b301f5 0x5cc5448001019e 0x600a82a30372 0x1efa067ccb30029) (w 0x1bcc3db87b3007a 0x9d432982411562 0xbc44b81ef0d36 0x1c04067844d158a)))) (q (q (q (w 0x394151800107ae 0x752000c0150372 0x54037810d03d6 0x69452c402f8002) (w 0xa542d2406f96b2 0x394000802f064a 0xac2000c0150a02 0x8a43d9402f905e)) (q (w 0xdac0dc8816819f 0x204440f81df002e 0x9e406780c707ba 0x80419d82a681cf) (w 0x2204097830d05b2 0x194c48686190dce 0x18a434d86910386 0xec31084bd0caa))) (q (q (w 0x1f1c3d987c1091e 0x137c00a859102e6 0x30c017886a81d3 0xc1c20d402f8372) (w 0xbc40f40c383be 0xbe07480c70186 0xd7c1b28a7d007d 0x5da01fc65906ae)) (q (w 0x10e404383530252 0xfc310806108a2 0x225c25e8043092a 0x183c49b897911c2) (w 0x192432786510ca6 0x210441d82cf1102 0x1edc3c08833101e 0x137c2c880e7005e)))))))) (q (q (q (q (q (w 0x600a80010546 0xbe25e88db0509 0xfe0fa88ef1649 0x534021c6eb03a9) (w 0x112c00f81628187 0xff40b78af50bee 0xaac56180f900da 0x1cc27f844d08d6)) (q (w 0x34040878079023e 0x64c1c080c3002e 0x1bcc0dc828b0f7e 0x1ecc3d883d707be) (w 0x76403b87c7091e 0x7e0b982a3017a 0x243c0bc83430051 0x1ee40b98d01084a))) (q (q (w 0xa630c87b30ef2 0xf437983250185 0x5c0dc828b0f7e 0x24dc36f8a3d0052) (w 0x1a6c34886930ca6 0x2f40ec801f097a 0x1ecc3de87b102e6 0x7e15187c7091e)) (q (w 0x34c25284e5036d 0x21ac018801707ee 0xa8c0dc8863103e 0x34ac37c833c8053) (w 0x24b4061403d829a 0xf614580a5007a 0x1a4415680ed00b9 0x211c39688f30dbe)))) (q (q (q (w 0x184430782c50f0a 0x22c252882900f2 0x4c40ca803d002e 0x1b605281b9091e) (w 0x1f940a6833d1841 0x19041fe825a80f3 0x5c0fe82bd03ce 0x4c4036881700f2)) (q (w 0x6e4145848f059e 0x118425e406d814a 0x2940ec806d07ae 0xa41678cc3091e) (w 0x54000801f0262 0xf5c1ef803c803f 0x1bfc192803c8053 0x313c143406d8fda))) (q (q (w 0x2ac405b86490d36 0x35c09240798166 0x29fc66c40b7823e 0xd0422c839b0c92) (w 0x27d445f81950c1e 0x3e405b81791286 0x6f403c825304ae 0xa403680b300fa)) (q (w 0x1edc0b982c50e4a 0x10cc00a828b1082 0x174082872480db 0x1a6c46988330f02) (w 0x264c12382430c7a 0x1b400b808b03fa 0x20dc03b81d900e6 0xa8c42082cf101e))))) (q (q (q (q (w 0x40dc88390f6e 0xa8c05e801f002a 0xd6200fc00102e6 0x124224837306ba) (w 0x1de2308b6680db 0x1e64768bbf0271 0x352a059c8af0d21 0x138405a40c39986)) (q (w 0x1f1c2478263097a 0x1f0406787bf0546 0x2ad205ac7bd0f66 0x2e430a83fd0cde) (w 0x444226806d1116 0x215c21980790d22 0x20c04381dd0f1a 0x9cc45f848b091a))) (q (q (w 0x21ac0cd887107ba 0x226413e406d8262 0x123c03b813102e6 0x1644151806d059e) (w 0x232036c0b50262 0x129404586150c62 0x1b605a806d002e 0x26d437285ed0549)) (q (w 0x206440f816b059e 0x2d403682a3102e 0x29415180c280db 0x40dc80b500da) (w 0x7a2036c01f002a 0xa6c1b04077820e 0x19242e48551155a 0x185430786df12f2)))) (q (q (q (w 0xb3c0bd80b30c22 0x1a8c28d84e680f3 0x19ac36286bb0c7a 0xd4c279834113b6) (w 0x15441b9408b8252 0x1e405986bb01fe 0x9ec01b844d126e 0xde21980870686)) (q (w 0x1e61678b7502ed 0xdcc1ae802506b1 0x44422680490892 0xe4c0bc88e10106) (w 0xdc045807916ea 0xbc2958499092a 0x10cc1518841059e 0x203c41d87b70b22))) (q (w 0x20dc3c0883304f2 0x352400a81b91072 0x7ec000801f00da 0x7e34d80608003) (w 0x52a012c8f502f1 0x7b426f8acf08c6 0x5f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7600923351755734122527),(4,927837191421534355),(8,13892640801),(9,1085463729074856075),(10,136352328269855),(11,1425454),(12,1761313),(13,14362001441),(14,16711803015),(15,15938378736838400802830),(16,8855369496720516964464),(17,193),(18,18136064199188913963876366),(19,7637740264971633303691),(20,616566985167008411304120164431),(21,68457675951880885056771382506451910688),(22,37782289566731082144350240),(23,9187518998432672448654),(24,9298244509318107226236),(26,7084112724291506929695),(28,126458199785502),(29,58034269075629479643529248),(30,616566985167107496549208997904),(31,9187564034977292451898),(32,7711383085937965916186),(33,75264524556523979840749713),(39,2951834874650219110414),(40,616566985868020713807557140625),(41,788217906391654539),(42,623992510003536959886460190751),(43,4746653365566915461945483857084550),(44,936862535705043083),(45,34155954793723862473629710),(46,479138343840552070405467397469908809023513),(47,1085481322737418398),(49,41210814413745933865844880046157168666),(50,1035908187906162775),(52,72845898136035275971076235),(53,5801308950768269715189291750260767),(55,343046002966307485349369709621160014520352),(56,27808651527870649867649038),(57,126458267287699),(59,1058444880223805582),(68,11142914320168420458531),(70,91282754872004455023632398),(71,623996741244355966103909261344),(73,87421510361223),(74,8634058125027579117706),(75,3357640723525651480605),(77,3394556734617197617166),(78,113809185431598),(79,309512515614152190862112849946),(82,14362820694),(84,15436029998),(86,208915598712892),(88,106663366615197),(91,41875144537137545794730024174260314139),(93,1105966),(94,76170813119897923394715680),(95,10588994098294845562911),(96,7933054828629255012505),(98,8855491099955487432747),(100,569518309140674933805373939744),(101,9187564043226314358990),(104,579413972580693492851651600431),(108,1558330689396105298),(110,1035946675980845224),(112,132503030833198),(113,34155401359868757146935328),(114,136905372786883),(118,114859537981668596111482906),(123,13577366650333239451665),(128,76170813119897921514856480),(132,41875550185333850289895096000872448016),(136,1585329197147611168),(139,9150301219222755262584),(144,1558295503815794717),(145,5111761497232619485844655166455838),(146,981886983817388059),(147,9150566931048664883227),(149,14942272545964605792262),(150,1837523629521952844),(153,932333094467510411),(154,8855419042361449373723),(155,1360149214235320362),(159,34156139256653304165687328),(163,9298023791699646570557),(168,113811198836895),(171,3394556734618204373009),(172,569510450458629531428922548271),(174,14508844018487257410519054),(175,777497074875311477974375071791),(176,827020117424760862824603811854),(178,5111746641952664380945538895798319),(179,37783211917445566571085856),(181,1135026966689980494),(186,1035945575932190859),(190,1053962174002225353),(191,8633941019883402027051),(193,111225787599529898595065903),(195,788217356501598353),(199,128658297241706),(202,414374598507970577),(204,118208171581585),(205,9298212975317508284491),(206,264946674421302465400494309390),(208,7674777888649368551563),(210,1135012671697158205),(212,37782289530702285125386272),(215,13960241230),(218,4746653365566915461932288912212102),(220,235),(227,14905419600110310195234),(229,32342123247850964247633934),(230,10604216350),(231,12885663808),(232,37783101309053011197427729),(233,1121528812796190873),(234,12081004712),(236,16711868629),(241,41875550224943698609341980535320600608),(242,187),(244,12081029292),(245,136905372786869),(246,13893132430),(247,116561924391106),(249,309519165333322333386386317326),(251,4169432585602509176864),(253,219),(257,15502671918),(258,864793393640194081),(260,87421711704209),(261,136355549855878),(263,136354878455872),(264,475416127140564098874016751663),(265,8486466158589753491595),(266,3166841946426044148029137236295895989476368410),(267,87421711687815),(268,37782916774043986778521632),(269,57491484122092335728539755907505143818),(270,8080538682834816122944),(271,1080977173152145472),(272,1135012669817847841),(278,4746559263987459479714847820873754),(285,8855364976076176875535),(286,126458200014906),(292,37782916774041237999403034),(300,8043645193032022056987),(302,2271877479334687806636249575604240),(303,797233352923136033),(304,138549069062174),(305,37783101309060160976183328),(307,98967926202513),(309,1116998270368808993),(310,7708187234435536040223775845212192),(312,105563586428961),(313,27808651518886542639063071),(314,1121528813870227632),(315,896306371543924372040243961903),(320,14430150809),(325,181),(326,14430150867),(328,147),(329,1950094375933698065),(330,16712114389),(331,8043645209524696244251),(334,105563586494497),(335,7707625170669215641738023019315272),(336,1080969474289303585),(337,253),(339,1892398),(341,1121515618656944322),(343,13825441870),(344,37782289530698984778358798),(345,2007267),(346,41875550224943700084874300167228350496),(348,1121528813870317781),(353,16174932169),(354,136903627587737),(362,37782879876059936313434141),(366,96217939026059),(367,1040449725315408011),(368,8671005660219421614219),(369,104581233684353502224728123),(370,623997044324487271618218393794),(371,136354006147224),(372,1585335794418778144),(373,264946977058590268120166260767),(375,9298023808194401697969),(379,264946674421302480245042307089),(380,932341891634405515),(381,47524322927169550086929464543115559046),(383,475417035532276995045563179055),(384,7084207329024163233825),(389,7158052859261519798406),(391,9150620974240502358075),(392,118211392684167),(393,127008023109774),(396,8892393609601316421777),(397,87421711687744),(399,1085484072456282306),(401,132503232192657),(402,1085484072456175761),(403,954878033860771985),(404,9187518998432672481474),(405,9150666051473898553478),(406,9187564043225576104130),(407,104580127104908851625443387),(410,107206746284091),(412,1002817873374779577945752330262),(418,1585314902959194137),(420,4612095893826596986911),(424,1841990940500246534),(426,1837523629186318408),(432,4427745545031283966004),(435,55497419007053436558229603100800909382),(436,33853944816845430664527916),(437,309519165923802809473635311648),(438,14942074387581001416719),(446,10604380193),(450,262473514573395310948597170186),(456,1855545174051389472),(457,235299515359258),(459,1053962173263995018),(464,105563720712225),(470,1558295504352665629),(507,9298212957725321977899),(513,12765561280206010277919),(522,3689749680743579713554),(523,981890282352754721),(525,37782289530702285125320736),(529,1585317101915709472),(535,31905285437549639969314025406152704140),(555,127008023109779),(568,113810125045899),(578,131956832125040),(592,927847086824210465),(597,138553297944732),(601,126458199769116),(609,114363102478351),(636,7637740263871517638790),(648,932341339932188702),(657,136903694934202),(667,75264524556531677361733805),(677,2398346971951317467168),(678,8634058098081557733406),(684,96768432914478),(693,16443400378),(697,4612231004564197179424),(705,1080969473349263407),(719,72541415948638605697663088),(721,792726998207307791),(744,91281500304240868482998314),(773,3514653),(775,3383583),(792,3481903),(795,118761685901447),(797,3383611),(798,238048294428714),(803,7084337941660231131169),(809,3547457),(818,9298244509318241714379),(829,981890282352779328),(830,138555109851260),(837,3514715),(839,1597526),(844,7084261373319203307553),(846,1035908187906162790),(858,87971601719431),(863,87421711687819),(864,1080944184179867760),(871,1053922586415644778),(872,657604719695413264),(875,4612231004564197171232),(877,15436464265),(879,3416445),(880,87421443252270),(891,1504245711217238030),(923,105563720744993),(942,927847086958428193),(955,616566985867709920896671506464),(967,1035933478015516705),(975,264946674421302480245042307086),(1030,113810125045895),(1072,1053947876525031457),(1085,981890282486972449),(1087,113813011112078),(1089,1117019161626460249),(1096,1117012018828288152),(1098,3383599),(1100,190769294434330),(1113,16644882646),(1117,37782289566731082144284704),(1124,114363102126219),(1125,96718677547955175890878481),(1128,19647258443765338347929626),(1136,3514721),(1142,3383643),(1144,2842939),(1145,3416379),(1147,981864992377716826),(1148,3394561233270834855965),(1149,1134987379708313724),(1150,864771402066083904),(1151,837749804301860922),(1158,3547439),(1159,238047489024014),(1165,136353804664890),(1166,136353804435486),(1171,3394597262067920928800),(1173,96217939001483),(1174,1761475),(1175,113811198828698),(1179,3383631),(1182,3416411),(1194,12885770304),(1196,118207299010694),(1212,3481969),(1214,131955691233424),(1217,87421711761561),(1218,37783211921949166198521888),(1219,87971601817747),(1224,1360145915297783822),(1225,19647258394225192691040270),(1235,113810192195719),(1238,37782289566727782803955729),(1239,3416427),(1241,1080943079768596527),(1242,14020088508102268911676),(1243,12885639232),(1247,114363102093451),(1252,114363102478471),(1254,12885917760),(1261,1657386792527913033),(1275,309519165923712737481087778833),(1278,1558314196654440474),(1280,3394610785512663023642),(1293,37782916774043986778587161),(1303,190771442090016),(1311,131957033582792),(1312,9298140900131283918875),(1317,136905573965977),(1321,9298244509318241714380),(1326,37781330205425513064038426),(1328,981886983818403975),(1345,544757697290793403921059741836),(1357,4612172451171568713757),(1360,37782289530702285125312529),(1361,1585335794150318160),(1364,26599578125296231761788953),(1368,11806479192865622065184),(1380,113810192195729),(1383,127008090284239),(1388,1085481873164558512),(1391,94905289007702009469853725),(1402,1035946125889749126),(1404,118211795869831),(1406,37783101309035418944249882),(1409,8855432564711244300430),(1419,105563720646689),(1421,1585335794216992797),(1423,7600923336362504347663),(1427,96218006151303),(1431,7084337941660231131200),(1436,131955220938833),(1437,1135024764043100249),(1450,968361340858146959),(1452,138553096110173),(1455,8892141388779454971934),(1459,1585329197416046624),(1464,12765628834750780792858),(1468,1135026963468754974),(1469,8043694749126906568850),(1472,136353804386393),(1477,80273610948694),(1479,1053925882802675799),(1500,1135020365459718225),(1508,37783101309053563033845792),(1514,10738720915),(1519,106664373141642),(1562,173176302985258),(1565,11806425149670160719904),(1576,1414189110893436975),(1580,136905574195431),(1583,30226429398166052790698002),(1589,12987070839973459787793),(1603,1121528812259319953),(1613,23878683284360327426474001),(1614,7600923328665922953231),(1615,34156139315207796238442528),(1619,1135026962529230864),(1620,792357796324418850233786949664),(1622,3394610784961363705887),(1623,37782289526198685497942033),(1632,264946673867810079443064709137),(1633,4612095893826194112543),(1642,136354878177310),(1645,1135035763588415581),(1655,9150639005135377129515),(1659,6369300612288459218998474782474287),(1681,981883686357368922),(1700,126458468679770),(1701,138553901891708),(1703,136354073329754),(1709,136354878570574),(1720,136354878406714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xcb201bc2951495 0x31ac431404981ca 0xd840e2836880c3 0x1f1c63587c080db) (w 0x74203cc7b70de6 0x1edc379808384a2 0x11345678882810f 0x8c4057408b9702)) (q (w 0x26604c8016815f 0x5a051c0a3002d 0x2c9c00b40ab8156 0x2d65af80168167) (w 0x5a05ccb2f002d 0x24bc00b40c38a22 0x33e5ef8016818f 0x5a069c1b5002d))) (q (q (w 0x24ac00b40d783ae 0x3a6170801681cf 0x5a075c2310db5 0x9c00b40138026) (w 0x3be0f48016804f 0x18a078c2310341 0x8c406e40638462 0x14e029801681bb)) (q (w 0x5a079c267002d 0xbec00b40f985f2 0x3f627c801681f7 0x5a07fc2dd002d) (w 0x8c400441038c8e 0x4160c380168013 0x5a018c031002d 0xa400b410784be)))) (q (q (q (w 0x17e118805e8053 0x5a010c021002d 0xf400b407780ee 0x5e0a88016807b) (w 0x2dc200dc0190035 0xa04060410b945e 0x43e4c38270821b 0x9b2089c2150979)) (q (w 0x190431d88e10dba 0x4661b4829e822b 0x46e13886e10539 0x1dda08ec0230245) (w 0x43c0814123891e 0x222081c099031a 0x50408240898382 0x43e0118000820b))) (q (q (w 0x7ba094c2611791 0x7ec43d412f8696 0x4ec05d80fc8273 0x2a43b9413b818e) (w 0x4ea054c023002a 0x2ec105413b81fe 0x7443794143854e 0x3ba0a5c24101e6)) (q (w 0x52c3db414d81f2 0x52e3df87c10f8e 0x53e5ac88f90ea5 0x5bc0de80f50181) (w 0xe34139848902da 0x8c1bd8b7b0096 0x28fc2b585a88097 0x2a0a060c46b088e))))) (q (q (q (q (w 0xfec1d980c1037a 0x21fc1e88b0312fa 0x1c3c1f3814f0096 0x7b401187e11082) (w 0x1bd40e887d08097 0x3dc37f40f58fb2 0xd8c10d40f79072 0x59c10c89b5073a)) (q (w 0x4c404f88bb0836 0x1b7c4bc80f7091e 0x1924325864f11da 0x12c07a8ab1059e) (w 0x47401983bd0046 0x297428c82188097 0x21c409a848f013e 0x12c3ed88651076))) (q (q (w 0x3cc0a5811d0046 0x3c0a6824105de 0x7b415180230522 0x6e400e81fb0516) (w 0xa8c0fd80bd0286 0x27e14888fe8097 0x23dc47d81f30da1 0x28c04e80750042)) (q (w 0x7ec08e809f0522 0xa8c025809d0146 0x6fa010c143003a 0x4ec0be80270182) (w 0xa440c580fd0312 0x740fd80ab0046 0x5d406340278372 0x7ec0dc802701a6)))) (q (q (q (w 0x860a18021003a 0x9e1948331005d 0x8c3e3803b0f6d 0x861538020805f) (w 0x1a6404e828900ed 0x62201dc011162e 0x8c074803b0206 0xee0108019031a)) (q (w 0x25200bc18d002d 0x41c07c855900ae 0x35c0fd828b03aa 0xec00b8b17013a) (w 0x8400880190046 0x3840a64011854e 0x4600880d703aa 0x5e0f68291001d))) (q (q (w 0x23f447d80bf11ed 0x8c06180fb11fe 0x4400b82910546 0x2a400e81fb0516) (w 0x5c14580108043 0xa9c01080ab0176 0x5e14886988023 0x86049821714c1)) (q (w 0xee011801519a9 0x2722025c02302fd 0x69c1738891072e 0x18dc57c81fb02a6) (w 0x1440689a71166 0x6e401d820b0006 0xfa408681be800b 0x232409e818907e2)))))) (q (q (q (q (q (w 0x24b44ac84710142 0x1401188b30522 0xc4445940058076 0x1601d8005014e) (w 0xa8c3ba8b790dad 0x1d643ad877303f6 0x247201dc023002a 0x8c00a803b0032)) (q (w 0x6608b8982802b 0xb7c18980a712b1 0x69c4d3403b8522 0x23c417140198032) (w 0x10d4045801919ee 0x5400284df0022 0x18f434d40198b16 0x353c167801905d2))) (q (q (w 0x33bc15181fb0cfa 0x29448d858b0fbe 0x4401181b90076 0x9c200cc015000a) (w 0x6ba01dc18d1592 0xc04195800f07e2 0xef401d89870266 0x5400c818d134e)) (q (w 0xaf2002c023000a 0x71a00cc48f022a 0x2644119836d0496 0x100c478815e80af) (w 0x8c3e887ad01be 0x1844479815e80ef 0x8c14b807702ee 0x276c1bf841480ef)))) (q (q (q (w 0x1aec23d89fd0976 0x18cc44a893d11c2 0xb4403b80570c5a 0x14ac247824905a6) (w 0xa5c3e882a30fc2 0x1f6c3eb87d90096 0x8c3d6877b0fa6 0x12e0dc81fb0022)) (q (w 0x1b7c02bc29f0975 0x1af41f283e311c2 0x22e2a981f70d86 0x23b419c80df08f5) (w 0x214095836d0c1e 0x1b741c880568127 0x24c04640578d22 0x13cc0e38057112a))) (q (q (w 0xb6416b808b09ea 0x1f1c295848f056a 0x1ef43db824f0546 0x1de43dc87bf0f82) (w 0x4400285910046 0xf8c476821a80af 0x4c4324816707ca 0x2ac4167841b0066)) (q (w 0x21ac3678cdb1072 0x2360fe81368117 0x23431688f3057d 0x23600881fd1482) (w 0xb3c26a81671065 0x44127808d06d6 0x93c15182910116 0x1400e8011077a))))) (q (q (q (q (w 0x6e40fd804b00ae 0x21c41678018811b 0x31441d81350546 0x7ec0258057011a) (w 0x660dc80050022 0x1dbc3b6836b0399 0x12e3ac87670eb6 0x440dc80230032)) (q (w 0x29401a89cc8033 0x1f440e58075004e 0x1eb43e587d903f6 0x440dc80050046) (w 0x24447f40578032 0x2940438457004e 0x7ec151802f0f8e 0x1400e87b10f7e))) (q (q (w 0xbe00880190372 0x9c078844d0081 0xdaa020c34f159e 0x2360988a411066) (w 0xc9c1e98059025d 0x30d415f40938016 0xef404581fd011a 0x441278005003a)) (q (w 0x15c01782a303f6 0x38c1aa408b8372 0x71c246848b025a 0xb241658cad06a2) (w 0x2104042808106da 0x574468878d10ae 0x1540fe808d14ba 0x22c06a8457014a)))) (q (q (q (w 0x93c01782a303f6 0x15c00c80110372 0x1041a480a4805f 0x440fd81351076) (w 0x1063e087ff000a 0x21c402082910d81 0x7402b802f0546 0x8c0258019000a)) (q (w 0x1e3a00cc0110372 0x10600d802f8b1a 0x1400e80170031 0xdc04940178046) (w 0xe8458b80170122 0x5e01180050032 0x7f4295848f0491 0x8c00b804080af))) (q (q (w 0xa3422340178032 0x10ba00cc2e50556 0x1a417784ab058a 0xba4226803f0a6e) (w 0xf4414980450d36 0x1641c689bf0de6 0x23fc00c833707d2 0x1f1c3db80bd0522)) (q (w 0xa2c00e80230f5a 0x4402f82a303f6 0xfe00b80050372 0x21ac66080590e1d) (w 0x1063f0884111f6 0x26b41588c5f00e1 0x16403b86f500f6 0xa5c3e888fd091e))))))) (q (q (q (q (q (q (w 0x1041cc84330fa6 0x404148801907d2 0x6e402f81fb007e 0x1400e80170546) (w 0x264a022c0230022 0x14dc37f824100f6 0x23dc69181fd00b2 0x1a61f483371072)) (q (w 0x1c636780590459 0x1d41208ad907a1 0x1c40fe802514ba 0x10ba012c2cf07d2) (w 0x1640e481d305ea 0x49447b806900ce 0xb3c012811f0262 0x641f48041008a))) (q (q (w 0xa2c01f81010522 0x8c15181b903f6 0x4402f8005003a 0xd43db4025802e) (w 0xf4201ac0230f8e 0x329c1f8803f8cca 0x72c6568cc100ea 0x4401187e11082)) (q (w 0x1f42020c03500aa 0x2dc55440459986 0xfc42268725037a 0xae4236842b07ae) (w 0x12240f582e514a6 0xd402080450eee 0x6e40fd80230546 0x124052801100be)))) (q (q (q (w 0x9400b80050a02 0x1994261899280b3 0x140413a83e90482 0x19c091805880cf) (w 0x7f40208045059e 0x7ec151803500aa 0x140402480a50372 0x5c0088023004a)) (q (w 0x4546284025800a 0x2de41678765006b 0x1db4151877503f6 0x1d6400280110372) (w 0x9601280230eb6 0xa8c3b281230ee9 0xa2c021404183f6 0x321c1d0805f006e))) (q (q (w 0x5c0088023162e 0x1cf200bc025000a 0x11c418d811f15fa 0x20c14889590dea) (w 0x7ec2c687d1014a 0x1f6c3ec87d70fc2 0x5c00880230f5a 0x6e41518005003a)) (q (w 0x51c24782b4804b 0x2840fd818b0f6e 0x4401187c711fe 0xa8c002801d002e) (w 0x44c25d40378372 0x30ec182884b0e9a 0x18c432480891952 0x182c470863f0c76))))) (q (q (q (q (w 0x51c1c98b590576 0x940c5811f027a 0x78c0fd80170142 0x740dc82a3006e) (w 0xa440118011000a 0x8c0f188fe804b 0x69412c8056806f 0x1f4404186f50636)) (q (w 0x1eb43ed87d90fc2 0xa8c00b81fb0046 0xad2021c0110372 0x21c24786bf034a) (w 0x8c3e387bf0f6e 0x1160fd80170022 0x11c408f814711a1 0x44127802307ee))) (q (q (w 0x11e2024c017008a 0xf8c21a844f070a 0x336c20d88bb07ca 0x1b7c056836b1072) (w 0x2ac4324864b11da 0x93c0228049059e 0x7ec0198011077a 0x10d458d4033814a)) (q (w 0x1d34346869b075a 0xb3c4d986bf0c7a 0x21c406282cf0a96 0x4401987c11076) (w 0x10c05281fb002e 0xdc00580a1004e 0x6e401280170546 0xa44002801d0022)))) (q (q (q (w 0x641f488c8804b 0x10cc148868f12b2 0x16343eb4019803a 0xfc45508704804f) (w 0x1ef434e821307ae 0x9c2c68d491a96 0xb0c0fd801d0046 0xa8c00c80a50022)) (q (w 0x1400b80250372 0x39400740118522 0xc7c14a8c588033 0x64050803f01ca) (w 0x5c15181b9003a 0x1401280110a02 0x2b2418040058522 0x269c01d89870266))) (q (q (w 0x8c00b8005031a 0xa5c0ce87d0800b 0x4601180050f9a 0x123c13184e305d5) (w 0xa8c3f081fb0fa2 0x1f6410f82030fae 0x43d687db0f9a 0x5e00281b90046)) (q (w 0xa8c3ba82cf0251 0x1d6c3b0876f0eda 0x6e401180170eb2 0x7ec0084017800a) (w 0x43ec821f163e 0x5c00281b90046 0x8c0dc80170096 0xff419787b28003)))))) (q (q (q (q (q (w 0x23b4470844716ce 0x249c3248651089a 0x8c5ac81a51876 0x256200bc24f000a) (w 0x80c03980ff0176 0x2ec10e401d800a 0x80c03980b90316 0x960008023000a)) (q (w 0xff434888ed0759 0x298433d8af516ce 0x7439e80250fa2 0x403980b90316) (w 0x80c00287cd0f5a 0x1634052401d8046 0x80c3eb801d004b 0x364073401d8046))) (q (q (w 0x10cc57a8b8b07fa 0x1a4447680bb004f 0x1f1c3db848f16ce 0xce14880050f66) (w 0x23840138b67101d 0x47c5ac83930d16 0x2e2c07380ff028e 0x2ec21980050046)) (q (w 0xa440fd82a30066 0x1c12019c2a70002 0x2a6c4fb84b3020a 0x1ef440a852b07ba) (w 0x142c6818f1a96 0xcc15180a5003a 0x2f2201dc1b90002 0x1ef440a82cf091e)))) (q (q (q (w 0x16340c78d4b1a92 0x7400281b90076 0xa9c01982a3014a 0x1f440ac8954803b) (w 0x8c3d687cd03f6 0x207a019c01d000a 0x143d9880f0836 0x1a6c03088368077)) (q (w 0xec03f890f00b6 0x5c0cc8b390212 0xcc12781fb0546 0x1400e80010046) (w 0x205201fc8b30077 0xd9a021c0050b1a 0x4445518451086e 0x4fc328853311c2))) (q (q (w 0xac1678ab1126e 0x1e0c421836b0836 0xa8c2c68d4b0f7a 0xcc127804307ba) (w 0xec052803f0b22 0x32743cf402b803a 0xce108831b0b06 0x6e43ec81fb0fa2)) (q (w 0x8c3d687cd043e 0xdac157403b800a 0x143d98811102e 0x1e420d80f6807f) (w 0x19cc34d86c502c2 0x664084807f121e 0xfc1ee82a3002e 0xec12781fb0372))))) (q (q (q (q (w 0x1400e80010046 0x1f3401987ac802f 0x744aa8023000a 0x40118005043e) (w 0xfa019c023136e 0xee00e80330372 0x1edc0a089830e31 0x238424781a5068a)) (q (w 0x14ac3618c9f027e 0x1f1c0dc87bf0306 0xfe15183dd0046 0x5140a481e1006d) (w 0x10dc02780750316 0x6e415183dd049e 0x294019803b0002 0xae00e802b002e))) (q (q (w 0x243455883f7026d 0xde088869b0ca6 0x6e4151824f0056 0xcc01d8001007e) (w 0xae00e8017014a 0x2cec5c7872706d5 0x6b4084404388aa 0x13c03a807f0312)) (q (w 0x93c01184370086 0xfc0dc82a307ba 0x294019803b0002 0xac00e8005002e) (w 0xa8c01f81b9006e 0x294019824f0076 0x5e000801d002e 0x33c4768003004d)))) (q (q (q (w 0xe24784bd0d22 0x1d3408f88990241 0x2ce404c81990316 0xe0443882cf0006) (w 0x1ffc0fd883b0546 0x1f6c24288190522 0x1400087c10046 0xa9c00b81b910ca)) (q (w 0x160c11d879e8007 0x25c3a681991672 0x20ec43280c50702 0x8c3ed81fb0372) (w 0x7600288190f82 0x160c11d890f003d 0x1440c80231672 0x5c001801d014a))) (q (q (w 0x85c2cf401d8002 0x3141c080970e9a 0x7ec41d81b910ca 0x1f0401187db003a) (w 0x5c00288190522 0x42000c0030002 0x1f3437a87d900fa 0xe00280230eb6)) (q (w 0x8c3d6806b0eb5 0x6e40684011800a 0x72c3ec40178fa2 0x1eb43ad8b1f0fa2) (w 0xc2a00ec0050046 0x162c135401f8412 0x6c011802e804f 0x4e2015c2a70002)))))))) (q (q (q (q (q (q (w 0x174431689af04ee 0x8140dc886103fa 0x88401580050eba 0x401182a10546) (w 0x2f54026800e8057 0x63435a81850312 0xcc05882708067 0xac019c18d0046)) (q (w 0xa9c3fb40378002 0x6340c480af0b1a 0xee00580070036 0x18b447983350575) (w 0xbfc08f8075046e 0x2c37081850312 0x1c7a01fc7cb001a 0xac01d803f0346))) (q (q (w 0x6343d887ff000a 0xdc00080230f96 0x1f5c16280248003 0x1408740258046) (w 0x9600a80250057 0xde23581d301b9 0x65400183250079 0x7ec0e78029052e)) (q (w 0x163405281b903b2 0x1401187cd0fae 0xe0158001002a 0xf641ed84590231) (w 0x1b7c34884bb01da 0x56424782b111e6 0xa5c3e886110c1e 0xa8c3f081fb0022)))) (q (q (q (w 0x1eb42c880010a9e 0x1c6c58f87cd0fa6 0x14001802b004a 0x168a001c023002a) (w 0x18f449b86f703f2 0x1a4415682a904ba 0x6a420d820d0d36 0x2d407782cf097a)) (q (w 0xc45bc80290eca 0x7640fd854d0516 0x1d642a781b90546 0x8c3ad87670eaa) (w 0x1c4c21980050ec2 0xc00a8001058a 0x9601b87128023 0x117422c83d900d9))) (q (q (w 0xb40d48a1b130a 0x14d41b0402d859e 0x8640b3845d08b2 0xc61678243124e) (w 0x1bb412085290631 0x1b7c4658ab10b9a 0x17434d86930ca6 0xb415682a90062)) (q (w 0x1d9c3aa854f0a2a 0x31443b6402d859e 0x1d945bc8115005a 0x7643ba82cf03f6) (w 0x1d6c3ac85910546 0x9400287610046 0x400a80030022 0x80a001c0030072))))) (q (q (q (q (w 0x6e400e40118056 0xc008802b03f6 0x1d64020875a8023 0x401180030022) (w 0x76c0ea4003802a 0x1cdc01781eb00a2 0xc0c6801b06fa 0xe0008023002a)) (q (w 0x3a008c1fd1935 0xc059898700a6 0x8c08d400f831a 0x7a007c00f0006) (w 0x33a00ac0030042 0x218a00ec00301fe 0x20fa00fc5890192 0x7c3868877195e))) (q (q (w 0x83c0028d5b0546 0x740cc8d710046 0xc0fd88b30522 0x36c1ed8414804b) (w 0xeb421184bd05d2 0x182c34588e102b6 0x1d4441f81270726 0x2d6400f885310ee)) (q (w 0x35c4012830f0546 0x8c0fd8d5b041e 0x93417b401f800a 0x76148801c804b) (w 0x123c04d838112a9 0x1f443f086f5193a 0xa8c00280230f9a 0xae00e81fb002a)))) (q (q (q (w 0xb6002808f0f65 0x1bcc1c0848f02ad 0xbe3db87bf0f8e 0x21ac3878bb90049) (w 0x4465340259082 0x32bc386401199b6 0xb3c0088573107e 0x14016802f004a)) (q (w 0x5400e802b0372 0x1f3200ec1fb0546 0x1401187ad002e 0x1f142b987c6802f) (w 0x66c1fb8096804b 0x18a015c7531082 0xac2b9883f024e 0x5c0dc802d004a))) (q (q (w 0x740d28b59054e 0x7c01182a303f6 0x8c00a8026802f 0x5600b81fb0036) (w 0x2d6420b858b00c5 0x47c15181b9034a 0x3c00a84a1030a 0x6c0c680050046)) (q (w 0x3e00b800303f6 0x1eb43e680d10fa1 0x42a00ac0050046 0x2e40c58029023e) (w 0x1634052829103b2 0x7ec0e787d70fa2 0x1f6400287cd0406 0x400780030372)))))) (q (q (q (q (q (w 0x73c0ab40178046 0x541c0831b0dea 0x1f6400b81fb0fa2 0x6e400280230f9a) (w 0x19200ac0030066 0x33a00bc2170d7e 0x4e07782910026 0x6e41518199005d)) (q (w 0x1ecc00181fb0066 0x6200dc23d000a 0x3c00080210d7e 0xa2c00940198006) (w 0xba009c0010006 0x1ecc00d82a30032 0x240fd80330372 0x6600180050026))) (q (q (w 0x203c40b816b0069 0xa8c0b282cf0066 0xc0dc81fb0026 0x5400c8005001e) (w 0x1c1c01a86fe8037 0x1c1a00ec2cf1936 0x740fe8839195e 0xb3c00d8011003b)) (q (w 0x5401981b902ca 0x7ec00282a30032 0x3c00980030332 0x326c00b87048023) (w 0x16340fe82cf102a 0x44052818f1a96 0x6400a80330372 0x1400980090546)))) (q (q (q (w 0xacc62c40098006 0x1400480110196 0x148a004c001001e 0xff408f8a01089a) (w 0x845aa8af50316 0xcc3d987b7005e 0x240fd82a316b2 0xc14880050372)) (q (w 0x2b7a008c00f0026 0x207c4078817022a 0x3ac06640178e82 0x2e2c0c580470646) (w 0x740108b55064a 0xa4400880170056 0x54019843303b2 0x140098b590516))) (q (q (w 0x6e400481fb0546 0x46000800f0006 0x163440a82d50f79 0x35240c78d4b0966) (w 0x6e40028011014a 0x4c0fd80090546 0x1f1c015881e8023 0xa8c009801100de)) (q (w 0xcc00a81fb0012 0xc0dc80050046 0x1fda001c001001e 0x1c4ac80a50b1a) (w 0x16001800b001a 0x14072858b100d 0x1c0008959014a 0x794001800d0016))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h31 h48 h55 h57 h59 h75 h91 h92 h112 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u81 := (R u83 (R u82 (R u65 Z859 65) 82) 83)
  have u19 := (R u83 Z917 83)
  have u25 := (R u89 Z1235 89)
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4097 u57 57),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1048,Z2077,Z3434⟩,⟨Z314,Z1231,(R u125 Z2308 125),Z3726⟩,⟨Z519,(R (R Z1628 u31 31) u64 64),Z2678,Z3910⟩,⟨(R (R Z771 u75 75) u95 95),Z1866,Z3004,Z3997⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4114,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,(R u82 Z1109 82),(R u98 Z2148 98),Z3493⟩,⟨Z341,(R u89 (R u82 Z1319 82) 89),Z2364,Z3774⟩,⟨Z619,(R u98 (R u65 Z1694 65) 98),(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨(R u48 Z795 48),(R u34 Z1918 34),Z3111,Z4028⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4132,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,(R Z2192 u47 47),Z3595⟩,⟨Z392,(R u125 (R u89 Z1480 89) 125),(R (R u48 Z2461 48) u64 64),Z3830⟩,⟨Z648,Z1752,Z2783,Z3949⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1982 u47 47) u55 55),(R u125 Z3175 125),Z4061⟩⟩,⟨⟨⟨Z276,Z4156,Z276,Z276⟩,Z1211,Z2247,Z3644⟩,⟨(R u1 Z424 1),Z1528,(R u59 Z2596 59),Z3875⟩,⟨Z703,(R u34 Z1803 34),(R (R Z2909 u119 119) u128 128),Z3969⟩,⟨(R u91 (R u83 Z963 83) 91),Z2021,Z3325,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4101,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1063,Z2094,Z3452⟩,⟨Z319,(R u91 (R u89 Z1264 89) 91),Z2329,Z3738⟩,⟨Z565,(R (R Z1653 u92 92) u95 95),Z2682,Z3914⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1880,(R u63 (R u59 Z3023 59) 63),(R Z4011 u57 57)⟩⟩,⟨⟨⟨Z172,Z4119,Z172,Z172⟩,(R u82 Z1119 82),(R u98 Z2157 98),Z3519⟩,⟨Z345,Z1406,(R Z2377 u112 112),Z3801⟩,⟨Z630,(R u34 (R Z1729 u2 2) 34),Z2753,Z3933⟩,⟨Z805,(R u98 Z1936 98),(R (R Z3121 u92 92) u123 123),Z4032⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4144,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1188,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3614⟩,⟨Z400,Z1501,(R Z2538 u81 81),Z3849⟩,⟨Z659,Z1777,Z2801,Z3955⟩,⟨(R u82 Z906 82),Z1991,(R (R Z3199 u61 61) u64 64),Z4065⟩⟩,⟨⟨⟨Z283,Z4160,Z283,Z283⟩,Z1215,Z2258,Z3663⟩,⟨(R u65 Z450 65),Z1539,(R u83 Z2624 83),Z3895⟩,⟨Z719,(R u98 Z1826 98),(R u125 (R u89 Z2945 89) 125),Z3974⟩,⟨(R u18 Z984 18),Z2040,Z3335,Z4082⟩⟩⟩,⟨⟨⟨⟨Z88,Z4106,Z88,Z88⟩,(R u18 Z1081 18),Z2115,Z3462⟩,⟨Z330,(R u91 (R u89 Z1277 89) 91),(R u48 Z2333 48),Z3758⟩,⟨Z591,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2697,Z3918⟩,⟨(R u48 Z781 48),Z1893,Z3071,Z4019⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4123,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1129,(R u98 Z2163 98),Z3540⟩,⟨Z352,Z1413,(R u48 Z2446 48),Z3809⟩,⟨Z634,(R u98 Z1735 98),Z2762,(R Z3937 u57 57)⟩,⟨Z811,(R u98 Z1943 98),(R u127 (R u125 Z3153 125) 127),Z4052⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4148 u57 57),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,(R u48 Z2228 48),Z3618⟩,⟨Z404,Z1507,(R u34 (R u18 Z2557 18) 34),Z3855⟩,⟨Z668,Z1790,(R (R Z2880 u55 55) u64 64),Z3959⟩,⟨(R u82 Z912 82),(R (R Z2008 u111 111) u119 119),(R u125 Z3212 125),Z4069⟩⟩,⟨⟨⟨Z293,Z4164,Z293,Z293⟩,Z1222,(R Z2270 u112 112),Z3686⟩,⟨Z486,Z1545,Z2652,Z3900⟩,⟨Z723,(R u98 Z1836 98),Z2965,(R Z3978 u57 57)⟩,⟨(R u83 (R u82 Z999 82) 83),Z2047,Z3351,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),(R u34 Z2131 34),Z3467⟩,⟨Z334,(R u18 Z1302 18),(R u48 Z2343 48),Z3763⟩,⟨(R (R Z614 u75 75) u92 92),(R u34 (R u1 Z1668 1) 34),Z2710,Z3924⟩,⟨(R u48 Z790 48),Z1905,(R u59 Z3079 59),Z4023⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4128,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1155 u19 19) u31 31) u55 55),(R u59 Z2180 59),Z3582⟩,⟨Z379,(R (R (R Z1469 u25 25) u31 31) u61 61),(R u48 (R Z2457 u47 47) 48),Z3823⟩,⟨Z643,(R u98 Z1740 98),Z2778,Z3943⟩,⟨Z820,(R u98 Z1950 98),(R u127 (R u125 Z3163 125) 127),Z4057⟩⟩,⟨⟨⟨Z244,Z4152,Z244,Z244⟩,Z1200,(R u48 Z2236 48),Z3633⟩,⟨(R u1 Z411 1),Z1515,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨Z681,Z1795,Z2898,Z3965⟩,⟨(R u91 (R u83 Z951 83) 91),(R u48 Z2013 48),Z3318,Z4074⟩⟩,⟨⟨Z307,Z1226,(R (R Z2297 u47 47) u61 61),Z3704⟩,⟨(R Z509 u66 66),Z1550,Z2665,Z3905⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1841 98),Z2992,Z3985⟩,⟨Z1023,(R Z2059 u112 112),Z3395,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4098 u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1051,(R Z2088 u57 57),Z3439⟩,⟨Z315,Z1232,(R u125 Z2319 125),Z3729⟩,⟨Z525,(R (R Z1629 u31 31) u64 64),Z2679,Z3911⟩,⟨(R (R Z772 u75 75) u111 111),Z1874,Z3007,Z4005⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1113 82),(R u98 Z2151 98),Z3495⟩,⟨Z342,(R u89 (R u82 Z1322 82) 89),Z2374,Z3784⟩,⟨Z621,(R u98 (R u65 Z1695 65) 98),(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨(R u48 Z796 48),(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4141,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1184,Z2198,Z3596⟩,⟨Z395,(R u125 Z1483 125),Z2488,Z3831⟩,⟨Z656,Z1765,Z2793,Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1983 u47 47) u55 55),Z3177,(R Z4062 u57 57)⟩⟩,⟨⟨⟨Z277,Z4157,Z277,Z277⟩,Z1212,Z2252,Z3647⟩,⟨(R u65 Z437 65),Z1529,(R u59 Z2602 59),Z3878⟩,⟨Z711,(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),Z3970⟩,⟨(R u83 (R Z966 u81 81) 83),(R u48 Z2025 48),Z3327,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4102,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1065,Z2102,Z3456⟩,⟨Z320,(R u91 (R u89 Z1265 89) 91),(R u48 Z2330 48),Z3739⟩,⟨Z573,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2690,(R Z3915 u57 57)⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1881,(R u63 (R u59 Z3024 59) 63),Z4013⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,(R u82 Z1120 82),(R u98 Z2158 98),Z3536⟩,⟨Z346,Z1407,(R Z2378 u112 112),Z3803⟩,⟨Z631,(R u98 Z1730 98),Z2755,Z3934⟩,⟨Z806,(R u98 Z1937 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4033⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4145,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1189,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3615⟩,⟨Z401,Z1502,(R Z2539 u81 81),Z3850⟩,⟨Z660,Z1778,Z2802,Z3956⟩,⟨(R u82 Z907 82),Z1997,(R (R Z3200 u61 61) u64 64),Z4066⟩⟩,⟨⟨⟨Z287,Z4161,Z287,Z287⟩,Z1216,Z2259,Z3680⟩,⟨(R u89 (R u65 Z452 65) 89),Z1540,(R u83 Z2630 83),Z3896⟩,⟨Z720,(R u98 Z1827 98),(R u89 Z2948 89),Z3975⟩,⟨(R u18 Z985 18),Z2041,Z3337,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4107,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1083 18),Z2117,Z3463⟩,⟨Z331,(R u89 (R Z1286 u81 81) 89),Z2339,Z3759⟩,⟨Z606,Z1659,Z2699,Z3919⟩,⟨(R u48 Z784 48),Z1894,(R u59 Z3073 59),Z4020⟩⟩,⟨⟨⟨Z194,Z4125,Z194,Z194⟩,(R (R (R Z1151 u19 19) u31 31) u55 55),Z2170,Z3542⟩,⟨Z353,(R Z1418 u27 27),(R u48 Z2450 48),Z3813⟩,⟨Z637,(R u98 Z1736 98),Z2767,Z3938⟩,⟨Z814,(R u98 Z1944 98),(R u127 (R u125 Z3154 125) 127),Z4053⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4149,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1196,(R u48 Z2229 48),Z3619⟩,⟨Z405,Z1509,(R u34 (R u18 Z2560 18) 34),Z3856⟩,⟨Z669,Z1791,(R (R Z2881 u55 55) u64 64),Z3960⟩,⟨(R u82 Z914 82),(R (R Z2009 u111 111) u119 119),Z3221,Z4071⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4165 u57 57),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1223,(R Z2271 u112 112),Z3688⟩,⟨Z497,Z1546,Z2653,Z3902⟩,⟨Z724,(R u98 Z1837 98),Z2977,Z3979⟩,⟨(R u83 (R u82 Z1000 82) 83),Z2053,Z3352,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4111 u57 57),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1095 18),(R u34 Z2132 34),Z3488⟩,⟨Z335,(R u18 Z1303 18),(R u48 Z2344 48),Z3764⟩,⟨(R (R Z615 u75 75) u92 92),(R u34 (R u1 Z1669 1) 34),Z2719,Z3925⟩,⟨Z791,(R u34 Z1910 34),(R u59 Z3080 59),Z4024⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u83 Z1161 83),(R u59 Z2184 59),Z3589⟩,⟨Z386,(R (R (R Z1470 u25 25) u31 31) u61 61),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3826⟩,⟨Z645,(R u98 Z1742 98),Z2779,Z3945⟩,⟨(R Z825 u112 112),Z1955,(R u127 (R u125 Z3164 125) 127),Z4058⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,Z1202,(R u48 Z2240 48),Z3637⟩,⟨(R u1 Z415 1),Z1516,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨Z694,Z1796,Z2904,Z3966⟩,⟨(R u91 (R u83 Z952 83) 91),(R u48 Z2016 48),Z3319,Z4075⟩⟩,⟨⟨Z308,Z1227,(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨(R Z510 u66 66),Z1551,Z2666,Z3906⟩,⟨(R (R Z749 u31 31) u47 47),Z1852,Z2994,Z3987⟩,⟨Z1027,(R Z2063 u112 112),Z3399,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1052,Z2091,Z3445⟩,⟨Z317,Z1233,(R u125 Z2321 125),Z3733⟩,⟨Z530,(R (R Z1630 u31 31) u64 64),Z2680,Z3912⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1875,Z3015,Z4007⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4117,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,(R u82 Z1114 82),(R u98 Z2152 98),Z3496⟩,⟨Z343,(R u89 (R u82 Z1323 82) 89),Z2375,Z3799⟩,⟨Z622,(R u34 Z1719 34),(R u125 Z2743 125),Z3930⟩,⟨(R u48 Z797 48),(R u34 Z1924 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4030⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1185,(R (R Z2217 u111 111) u123 123),Z3602⟩,⟨Z398,(R u125 (R u89 Z1492 89) 125),(R Z2512 u57 57),Z3832⟩,⟨Z657,Z1768,Z2794,Z3951⟩,⟨(R u18 Z894 18),(R (R Z1984 u47 47) u55 55),Z3197,Z4063⟩⟩,⟨⟨⟨Z281,Z4158,Z281,Z281⟩,Z1213,Z2253,Z3651⟩,⟨(R u89 (R u65 Z440 65) 89),Z1535,(R u59 Z2608 59),Z3879⟩,⟨Z713,(R u34 Z1813 34),(R u125 Z2943 125),Z3971⟩,⟨Z970,(R u48 Z2028 48),Z3328,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z2103,Z3458⟩,⟨Z328,(R u91 (R u89 Z1273 89) 91),(R u48 Z2331 48),Z3741⟩,⟨Z587,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2691,Z3916⟩,⟨Z777,Z1882,(R u63 (R u59 Z3035 59) 63),Z4015⟩⟩,⟨⟨⟨Z185,(R Z4121 u57 57),Z185,Z185⟩,(R u82 Z1121 82),(R u98 Z2160 98),Z3538⟩,⟨Z347,Z1411,(R Z2379 u112 112),Z3806⟩,⟨Z632,(R u98 Z1731 98),Z2757,Z3935⟩,⟨Z808,(R u98 Z1938 98),(R u127 (R u125 Z3151 125) 127),Z4050⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4146,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1190,Z2223,Z3616⟩,⟨Z402,Z1503,Z2541,Z3852⟩,⟨Z665,Z1780,Z2804,Z3957⟩,⟨(R u82 Z909 82),(R (R Z2005 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4067⟩⟩,⟨⟨⟨Z288,(R Z4162 u57 57),Z288,Z288⟩,Z1217,Z2265,Z3682⟩,⟨Z463,Z1541,(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨Z721,(R u98 Z1828 98),(R u125 Z2955 125),Z3976⟩,⟨(R u18 Z986 18),Z2043,Z3339,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4108,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),(R u34 Z2119 34),Z3464⟩,⟨Z332,Z1288,(R u48 Z2341 48),Z3761⟩,⟨(R (R Z612 u75 75) u92 92),(R u34 (R u1 Z1663 1) 34),Z2700,Z3920⟩,⟨(R u48 Z786 48),Z1900,(R u59 Z3074 59),Z4021⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4126,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1153 u31 31) u55 55),(R u59 Z2173 59),Z3543⟩,⟨Z377,Z1447,(R u48 Z2453 48),Z3816⟩,⟨Z638,(R u98 Z1737 98),Z2773,Z3939⟩,⟨Z815,(R u98 Z1948 98),(R u127 (R u125 Z3161 125) 127),Z4054⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4150,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,(R u48 Z2230 48),Z3620⟩,⟨Z406,Z1510,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z670,Z1792,(R (R Z2883 u55 55) u64 64),Z3961⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2010 u111 111) u119 119),(R Z3229 u128 128),Z4072⟩⟩,⟨⟨⟨Z300,(R Z4166 u57 57),Z300,Z300⟩,Z1224,(R Z2275 u112 112),Z3697⟩,⟨Z498,Z1548,Z2654,Z3903⟩,⟨Z735,(R u98 Z1838 98),Z2978,Z3980⟩,⟨(R u82 Z1009 82),Z2056,Z3357,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4112,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,(R u82 Z1107 82),(R u34 Z2137 34),Z3489⟩,⟨Z336,(R u18 Z1305 18),(R u48 Z2345 48),Z3767⟩,⟨(R (R Z616 u75 75) u92 92),(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u55 55) u61 61),Z3926⟩,⟨(R u48 Z792 48),(R u34 Z1911 34),(R u59 Z3081 59),Z4026⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4130 u57 57),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u83 Z1167 83),(R u59 Z2186 59),Z3591⟩,⟨Z388,(R (R Z1471 u31 31) u61 61),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3827⟩,⟨Z646,(R u98 (R Z1745 u66 66) 98),Z2781,Z3946⟩,⟨(R Z828 u112 112),Z1958,(R u127 (R u125 Z3165 125) 127),Z4059⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4154,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1205,(R u48 Z2241 48),Z3639⟩,⟨(R u1 Z417 1),Z1525,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨Z695,Z1799,(R (R Z2906 u119 119) u128 128),Z3967⟩,⟨(R u91 (R u83 Z960 83) 91),(R u48 Z2019 48),Z3321,(R Z4076 u57 57)⟩⟩,⟨⟨Z309,Z1228,(R (R Z2300 u47 47) u61 61),Z3716⟩,⟨Z513,Z1606,Z2670,Z3907⟩,⟨(R (R Z750 u31 31) u47 47),Z1855,Z2995,Z3993⟩,⟨Z1038,Z2064,Z3427,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1053,Z2093,Z3446⟩,⟨Z318,(R u91 (R u89 Z1262 89) 91),(R Z2324 u111 111),Z3735⟩,⟨(R Z536 u27 27),(R (R Z1631 u31 31) u64 64),Z2681,Z3913⟩,⟨(R (R Z774 u95 95) u111 111),Z1877,Z3016,Z4009⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4118,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1115 82),(R u98 Z2154 98),Z3517⟩,⟨Z344,(R u82 Z1332 82),(R Z2376 u112 112),Z3800⟩,⟨Z628,(R u34 Z1720 34),(R Z2749 u119 119),Z3932⟩,⟨Z804,(R u98 Z1932 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4031 u57 57)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4143,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3613⟩,⟨Z399,Z1500,Z2525,Z3848⟩,⟨Z658,Z1770,Z2795,Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),Z1988,(R (R Z3198 u61 61) u64 64),Z4064⟩⟩,⟨⟨⟨Z282,(R Z4159 u57 57),Z282,Z282⟩,Z1214,Z2257,Z3661⟩,⟨(R u89 (R u65 Z449 65) 89),Z1538,(R (R Z2617 u19 19) u55 55),Z3881⟩,⟨Z718,(R u34 Z1815 34),(R u125 Z2944 125),Z3973⟩,⟨(R u18 Z981 18),(R u48 Z2031 48),Z3331,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4104,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u18 Z1077 18),Z2106,Z3460⟩,⟨Z329,(R u91 (R u89 Z1274 89) 91),(R u48 Z2332 48),Z3756⟩,⟨Z588,(R (R Z1656 u95 95) u128 128),Z2696,Z3917⟩,⟨Z779,Z1892,(R u59 (R (R Z3042 u27 27) u57 57) 59),Z4018⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4122,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1126,(R u98 Z2161 98),Z3539⟩,⟨Z349,Z1412,(R Z2381 u112 112),Z3808⟩,⟨Z633,(R u98 Z1732 98),Z2761,Z3936⟩,⟨Z809,(R u98 Z1942 98),(R u127 (R u125 Z3152 125) 127),Z4051⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4147 u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1191,(R u48 Z2224 48),Z3617⟩,⟨Z403,Z1504,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z667,Z1789,Z2859,(R Z3958 u57 57)⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),(R u125 Z3210 125),Z4068⟩⟩,⟨⟨⟨Z289,Z4163,Z289,Z289⟩,Z1218,Z2269,Z3684⟩,⟨Z475,Z1542,Z2647,Z3898⟩,⟨Z722,(R u98 Z1829 98),(R u125 (R u89 Z2957 89) 125),Z3977⟩,⟨(R u83 (R u82 Z997 82) 83),Z2044,Z3341,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4109,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1093 18),(R u34 Z2125 34),Z3465⟩,⟨Z333,(R u18 Z1299 18),(R u48 Z2342 48),Z3762⟩,⟨(R Z613 u75 75),(R u34 (R u1 Z1666 1) 34),Z2707,Z3922⟩,⟨(R u48 Z787 48),Z1903,(R u59 Z3075 59),Z4022⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4127,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R (R Z1154 u19 19) u31 31) u55 55),(R u59 Z2178 59),Z3546⟩,⟨Z378,Z1455,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3817⟩,⟨Z639,(R u98 Z1739 98),Z2776,Z3940⟩,⟨Z817,(R u98 Z1949 98),(R u127 (R u125 Z3162 125) 127),Z4055⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4151,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1199,(R u48 Z2235 48),Z3632⟩,⟨(R u1 Z408 1),Z1513,(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z671,Z1794,(R (R Z2884 u55 55) u64 64),Z3963⟩,⟨(R u91 (R u83 Z948 83) 91),Z2011,Z3317,Z4073⟩⟩,⟨⟨⟨Z304,Z4167,Z304,Z304⟩,Z1225,Z2276,Z3703⟩,⟨Z501,Z1549,Z2664,Z3904⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1839 98),(R Z2989 u57 57),Z3981⟩,⟨(R u82 Z1012 82),(R Z2058 u112 112),Z3375,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4113,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1108 82),(R u98 Z2145 98),Z3491⟩,⟨Z340,(R u18 Z1306 18),Z2362,Z3773⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u55 55) u61 61),Z3927⟩,⟨(R u48 Z793 48),(R u34 Z1917 34),(R Z3097 u64 64),Z4027⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1179 u95 95) u119 119),(R u59 Z2190 59),Z3594⟩,⟨Z391,(R (R (R Z1473 u25 25) u31 31) u61 61),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3829⟩,⟨Z647,Z1746,Z2782,Z3948⟩,⟨(R Z829 u112 112),(R (R Z1979 u47 47) u55 55),(R u127 (R u125 Z3166 125) 127),Z4060⟩⟩,⟨⟨⟨Z275,(R Z4155 u57 57),Z275,Z275⟩,Z1210,(R u48 Z2242 48),Z3641⟩,⟨(R u1 Z421 1),Z1527,Z2594,Z3874⟩,⟨Z701,(R u34 Z1801 34),(R (R Z2907 u119 119) u128 128),Z3968⟩,⟨(R u91 (R u83 Z961 83) 91),(R u48 Z2020 48),Z3323,Z4077⟩⟩,⟨⟨Z310,Z1229,(R (R Z2302 u47 47) u61 61),Z3725⟩,⟨Z517,Z1617,Z2671,Z3908⟩,⟨Z752,Z1860,Z3003,Z3995⟩,⟨Z1039,Z2065,Z3432,Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
