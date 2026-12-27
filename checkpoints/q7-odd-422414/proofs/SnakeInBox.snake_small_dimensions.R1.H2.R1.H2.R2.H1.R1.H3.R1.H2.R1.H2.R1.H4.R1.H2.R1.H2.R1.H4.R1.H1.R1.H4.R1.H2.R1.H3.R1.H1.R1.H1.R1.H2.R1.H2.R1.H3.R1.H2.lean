import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 15369764960) (lf 286727) (lf 286727)) (lf 12148170901) (lf 14832853203) (lf 3162411)) (node (lf 29139004497941) (lf 9298010295745849426076) (lf 2007269) (lf 3457387)) (node (lf 123705863938193) (lf 113813212455051) (lf 9298226494919463764140) (lf 16912449560)) (node (lf 12684992683) (lf 132506252353737) (lf 136905574121656) (lf 13825851470))) (node (node (node (lf 13624254603) (lf 16644874360) (lf 13624254603) (lf 13624254603)) (lf 35737953443865) (lf 139103322218715) (lf 3506497)) (node (lf 50029859659795) (lf 680003) (lf 62129454243913) (lf 3252619)) (node (lf 368681) (lf 14832738507) (lf 7852679267) (lf 138548935098396)) (node (lf 96768768655502) (lf 16309248211) (lf 68726792364093) (lf 12483076154))) (node (node (node (lf 43432789794827) (lf 138554706460786) (lf 43432789794827) (lf 43432789794827)) (lf 103916399648939) (lf 9298154428528259072156) (lf 3408207)) (node (lf 8117288054694580748428) (lf 13893181639) (lf 59930564976683) (lf 9663922192)) (node (lf 1035923583082487970) (lf 114912858267791) (lf 68727329415221) (lf 16643981342)) (node (lf 132503030849705) (lf 14832803989) (lf 3227907) (lf 133053792796736))) (node (node (lf 114910844690577) (lf 106115557187765) (lf 123709823778976) (lf 3375457)) (node (lf 35736342749209) (lf 15638077641) (lf 68726792478797) (lf 138548129792016)) (node (lf 10994736873683535806474) (lf 62128917192781) (lf 205616728391782) (lf 1876131)) (node (lf 1466419) (lf 16711885013) (lf 3522841) (lf 126457662455886)))) (node (node (node (node (lf 4764852231) (lf 133055940280416) (lf 4764852231) (lf 4764852231)) (lf 16443187381) (lf 53332555817045) (lf 3162419)) (node (lf 12080873621) (lf 1441187618913452064) (lf 6913024071) (lf 3342701)) (node (lf 123156108116112) (lf 129206509461643) (lf 1657386792527921200) (lf 102265050841116)) (node (lf 11879686285) (lf 8855446076609906966728) (lf 2072819) (lf 1876142))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 16711622837) (lf 139103053766861) (lf 3195205)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 3449251)) (node (lf 1482915) (lf 14027432077) (lf 7718330451) (lf 12482723870)) (node (lf 62126769446957) (lf 6241820755) (lf 1711436585126035516) (lf 131953878499386))) (node (node (lf 113811198713999) (lf 846779546229620890) (lf 1585320401323098192) (lf 3162451)) (node (lf 8117414157133615890572) (lf 126457663258823) (lf 1630362445917274154) (lf 105562780467216)) (node (lf 11879653543) (lf 114363102445710) (lf 139104933028083) (lf 12482723875)) (node (lf 106114751766673) (lf 1777875) (lf 3350935) (lf 14630469699))) (node (node (lf 7674638256168252850316) (lf 103916399665309) (lf 106994141352965631956762658) (lf 3490145)) (node (lf 53330676293663) (lf 15638012041) (lf 110016824868412175078228012) (lf 1425432)) (node (lf 102816082649227) (lf 123709085573325) (lf 8121131065) (lf 15704809578)) (node (lf 16308936883) (lf 136904298930389) (lf 3408159) (lf 136353267253326)))) (node (node (node (node (lf 9740205152083120300038) (lf 15436914790) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 9002857885867424759956) (lf 68725718605909) (lf 3391803)) (node (lf 10330573015638421438472) (lf 106115557105825) (lf 128108608413863) (lf 3457393)) (node (lf 352291) (lf 5436448843) (lf 132507057856689) (lf 119857237147676)) (node (lf 8707709976289488486540) (lf 8855446076609906933904) (lf 1990891) (lf 16241770610))) (node (node (node (lf 9887797121270329483274) (lf 131957099724906) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 136902151184565) (lf 139103322218701) (lf 3342661)) (node (lf 119859250946186) (lf 1745101) (lf 136904835915977) (lf 3391869)) (node (lf 1482925) (lf 8707854109071898132620) (lf 16443662547) (lf 14630469662)) (node (lf 62125695639569) (lf 5973385237) (lf 16980484285) (lf 12885450816))) (node (node (lf 113261375774858) (lf 35738222026781) (lf 12986944727638820388896) (lf 3211609)) (node (lf 157232310509582) (lf 4899528713) (lf 130307900137643) (lf 123154966773776)) (node (lf 12416589993) (lf 62127843434573) (lf 139104933028021) (lf 548899)) (node (lf 132504104607913) (lf 1777753) (lf 3383707) (lf 16107044931))) (node (node (lf 5570207763) (lf 106115557073053) (lf 1089999767986790562) (lf 3309923)) (node (lf 35736342732817) (lf 58829979623499) (lf 132507057873069) (lf 14630469656)) (node (lf 8633913990596238000266) (lf 132505178595529) (lf 66528306077785) (lf 16241680498)) (node (lf 3825639475) (lf 51133398212635) (lf 3522847) (lf 15369715802)))) (node (node (node (node (lf 5033287691) (lf 16108003440) (lf 5033287691) (lf 5033287691)) (lf 1466535) (lf 68725987057741) (lf 3350935)) (node (lf 32437673631771) (lf 106115489988768) (lf 127558852591782) (lf 3309941)) (node (lf 1400995) (lf 7315529805) (lf 132506990543024) (lf 128653330300956)) (node (lf 96218744414351) (lf 63228026183699) (lf 1925307) (lf 12482797626))) (node (node (node (lf 112711552966797) (lf 133057014022256) (lf 112711552966797) (lf 112711552966797)) (lf 1414163272303001642) (lf 139103053652125) (lf 3424585)) (node (lf 85837127663781805736280076) (lf 1630279) (lf 8855486620552901755048) (lf 3539325)) (node (lf 1324080283297005574) (lf 1504246261309030414) (lf 16309313715) (lf 15435874334)) (node (lf 97318524526737) (lf 14295916693) (lf 1139544861982818492) (lf 15369502784))) (node (node (lf 82209907429036952849072136) (lf 68723839311925) (lf 123709622460577) (lf 3473755)) (node (lf 18144022470673) (lf 14027399367) (lf 1941613) (lf 128652524994576)) (node (lf 1400875) (lf 44535523123217) (lf 9298276040562678857908) (lf 14630469667)) (node (lf 8855234388183685070992) (lf 53332287234073) (lf 3457297) (lf 119860592590926))) (node (node (lf 10109185075051814354963) (lf 7084401006900703232156) (lf 958565) (lf 3309929)) (node (lf 53328528744465) (lf 58829979607051) (lf 139104127393965) (lf 15704342552)) (node (lf 4094042157) (lf 132505178595473) (lf 136905641238713) (lf 16912769148)) (node (lf 7852204085) (lf 1558296054712582170) (lf 3260709) (lf 133055537627226))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126458870415456) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16443154611) (lf 14698569931) (lf 3244331)) (node (lf 46731190542357) (lf 1581121) (lf 1892455) (lf 3506539)) (node (lf 123708011454621) (lf 120410282221707) (lf 9298240007367613317292) (lf 10469228572)) (node (lf 11611234445) (lf 123709085524113) (lf 136905573990584) (lf 14631157850))) (node (node (node (lf 10403045515) (lf 16912449637) (lf 10403045515) (lf 10403045515)) (lf 66524816023593) (lf 123709890977949) (lf 3522881)) (node (lf 32437673615371) (lf 811075) (lf 62129454243881) (lf 3309943)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 7852679251) (lf 286750)) (node (lf 96218677297294) (lf 133055538430163) (lf 1711436585663037532) (lf 15369453626))) (node (node (node (lf 43432789794823) (lf 138555109113976) (lf 43432789794823) (lf 43432789794823)) (lf 12685107379) (lf 1843297) (lf 3457359)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 58830516477995) (lf 10939924496)) (node (lf 3825606697) (lf 114363102478534) (lf 68727597867093) (lf 16912449566)) (node (lf 106114751783057) (lf 16443416725) (lf 3260675) (lf 136352327729216))) (node (node (lf 6493974569610265067656) (lf 106115557187757) (lf 123709555343520) (lf 3408225)) (node (lf 53328528793625) (lf 14027399305) (lf 68726792478765) (lf 10469212184)) (node (lf 102816082665643) (lf 62127843418129) (lf 2039929) (lf 15435874339)) (node (lf 63225878437907) (lf 15101272265) (lf 3391773) (lf 128656685744206)))) (node (node (node (node (lf 13745036271623) (lf 136354475212896) (lf 13745036271623) (lf 13745036271623)) (lf 12685058197) (lf 53332555817037) (lf 3277107)) (node (lf 14228553877) (lf 1441187618913386528) (lf 13208337187768711561254) (lf 3285391)) (node (lf 123158188531868) (lf 981897982156300426) (lf 1657386792527724592) (lf 105563585773596)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 2072811) (lf 15436464230))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 12953526441) (lf 121510733389981) (lf 3227973)) (node (lf 120407060603019) (lf 1679561) (lf 136905372803303) (lf 3187075)) (node (lf 1417385) (lf 15906611405) (lf 7718330419) (lf 12885426206)) (node (lf 62125695672337) (lf 7852433491) (lf 16980549853) (lf 133053390143546))) (node (node (lf 113811198697611) (lf 1548349) (lf 1585320401323098144) (lf 3277139)) (node (lf 18144022454287) (lf 1646665) (lf 1630361895557480490) (lf 9664225296)) (node (lf 12416524455) (lf 113813011087502) (lf 136905641320661) (lf 12483584058)) (node (lf 132504104607917) (lf 1777863) (lf 3482023) (lf 15033172035))) (node (node (lf 7674638256168252850312) (lf 103916399599773) (lf 133606435250403) (lf 3514795)) (node (lf 18143888220177) (lf 1663051) (lf 110016824881924623227781164) (lf 12482723864)) (node (lf 129205167055019) (lf 132505178595533) (lf 8121032793) (lf 16107044899)) (node (lf 16308986035) (lf 136904298930377) (lf 3440927) (lf 138552290541646)))) (node (node (node (node (lf 13423149193) (lf 15704342629) (lf 13423149193) (lf 13423149193)) (lf 12416606375) (lf 68725718605901) (lf 3506491)) (node (lf 10330573028833030774804) (lf 106115288670369) (lf 127558852821190) (lf 3482023)) (node (lf 417827) (lf 6241755211) (lf 132506789224625) (lf 123155772080156)) (node (lf 97318524510375) (lf 8855446076609772716176) (lf 1990875) (lf 16644423800))) (node (node (node (lf 86321394720907) (lf 133056611369066) (lf 86321394720907) (lf 86321394720907)) (lf 136902151184553) (lf 123709890863261) (lf 3162439)) (node (lf 51131384569883) (lf 1876173) (lf 136904835915945) (lf 3416479)) (node (lf 1876141) (lf 1695823) (lf 16443662515) (lf 15033171998)) (node (lf 62126769446929) (lf 14564368595) (lf 139104664527069) (lf 113262583201856))) (node (node (lf 1187857) (lf 68723839311931) (lf 123709890961617) (lf 3277145)) (node (lf 157232243359758) (lf 5973352521) (lf 15772442827) (lf 9664503824)) (node (lf 15637815465) (lf 44535523155985) (lf 136905641074869) (lf 1335363)) (node (lf 132503030800529) (lf 66526963769429) (lf 3293449) (lf 16241279043))) (node (node (lf 3422773267) (lf 139101174472877) (lf 827491) (lf 3342691)) (node (lf 53328528777233) (lf 58829979639883) (lf 139104396091597) (lf 15033171992)) (node (lf 1417261) (lf 114912858284177) (lf 66527500640313) (lf 16643981347)) (node (lf 3557187605) (lf 50033349713947) (lf 3178789) (lf 126458467762266)))) (node (node (node (node (lf 9597722763) (lf 16241279077) (lf 9597722763) (lf 9597722763)) (lf 12349489318) (lf 68725987057693) (lf 3375425)) (node (lf 50029859676187) (lf 106115221553312) (lf 127008761233574) (lf 3342709)) (node (lf 1466531) (lf 5436448781) (lf 132506722107568) (lf 131951865233436)) (node (lf 792729753094504590) (lf 12470512450370236071954) (lf 1794235) (lf 113262180548666))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 1414163272303001626) (lf 9298167940976811344076) (lf 3162443)) (node (lf 85837127663781805736230924) (lf 56630151028807) (lf 9150634525732254580904) (lf 3383707)) (node (lf 11745435815) (lf 1504245711217672206) (lf 1099011914909499570) (lf 15704342558)) (node (lf 132503030849709) (lf 14832836821) (lf 3162371) (lf 126456722931776))) (node (node (lf 114909770817679) (lf 68723839311917) (lf 123709823844560) (lf 3490139)) (node (lf 35736342749213) (lf 15638012103) (lf 68727060930667) (lf 131951059927056)) (node (lf 58827831877675) (lf 62128917192783) (lf 991347) (lf 14631067738)) (node (lf 8855301943827497320592) (lf 66526963769369) (lf 3424531) (lf 123159127523406))) (node (node (lf 1220629) (lf 9298023808194401697964) (lf 1876195) (lf 3342697)) (node (lf 53330676293657) (lf 99740291179273090748661770) (lf 9298240007368016167116) (lf 16107044888)) (node (lf 3288702989) (lf 132506252353741) (lf 136905641107641) (lf 12483674170)) (node (lf 7852236853) (lf 12765561280206010400794) (lf 3309861) (lf 136354072559706))))) (node (node (node (node (node (lf 1335435) (lf 128657893703776) (lf 1335435) (lf 1335435)) (lf 12685090997) (lf 990912328639266970) (lf 3309867)) (node (lf 10182981059645284720658) (lf 35738221944865) (lf 7047274595) (lf 3539307)) (node (lf 123708011454609) (lf 129207314800843) (lf 1974385) (lf 10940022812)) (node (lf 15906218155) (lf 132505178546321) (lf 1121530463204868280) (lf 15033811040))) (node (node (node (lf 11476787339) (lf 16913309820) (lf 11476787339) (lf 11476787339)) (lf 66524816023577) (lf 139103053766869) (lf 3547567)) (node (lf 50029859659787) (lf 598083) (lf 66528037642313) (lf 3342711)) (node (lf 1384611) (lf 14832771277) (lf 7852679219) (lf 1335326)) (node (lf 1450033) (lf 1744981) (lf 1711436585663037500) (lf 126456320278586))) (node (node (lf 96216999387275) (lf 12685107371) (lf 53332555800657) (lf 3490127)) (node (lf 8117414157133615939724) (lf 15503794375) (lf 1630362445917470794) (lf 11678122000)) (node (lf 7046832169) (lf 936862535504150670) (lf 68727597867061) (lf 1425443)) (node (lf 132504104607919) (lf 9003002018649834406036) (lf 3293443) (lf 138551351017536))) (node (node (lf 7674566190327676371080) (lf 106115557187741) (lf 1013430876934635680) (lf 3440993)) (node (lf 35736342749201) (lf 15638143177) (lf 68727060930637) (lf 245784)) (node (lf 96218878664843) (lf 62128917192777) (lf 8121131113) (lf 15436374118)) (node (lf 11289920812058490978322) (lf 16711950553) (lf 3522845) (lf 131955220676686)))) (node (node (node (node (lf 40133852209159) (lf 138553498501216) (lf 40133852209159) (lf 40133852209159)) (lf 16443220149) (lf 68725987057755) (lf 3309875)) (node (lf 48932092846101) (lf 1441187618644951072) (lf 128108608643271) (lf 3375473)) (node (lf 123158188531856) (lf 1053962173263995018) (lf 1657386792259289136) (lf 10469531676)) (node (lf 12684992653) (lf 8855378520966094717072) (lf 2072795) (lf 15704899690))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 16711688377) (lf 139103322218709) (lf 3260741)) (node (lf 119857237680266) (lf 1745097) (lf 132506789404873) (lf 3219847)) (node (lf 1482921) (lf 14832738445) (lf 7718199347) (lf 548894)) (node (lf 35737416572945) (lf 5704933397) (lf 16980549821) (lf 136351925076026))) (node (node (lf 95667176464522) (lf 35738222026805) (lf 1585320401323032608) (lf 3293523)) (node (lf 157232310509594) (lf 5973286983) (lf 15906726115) (lf 113259361976336)) (node (lf 11342766217) (lf 1712209) (lf 136905641320629) (lf 12885426211)) (node (lf 132503030833297) (lf 1728711) (lf 3514795) (lf 15435874371))) (node (node (lf 1812111379) (lf 106115557138589) (lf 1053968771944571042) (lf 3539297)) (node (lf 35736342732825) (lf 50033081294923) (lf 139104396091627) (lf 12885426200)) (node (lf 129204361715851) (lf 114912858316945) (lf 8121032761) (lf 16107462768)) (node (lf 1089973376486105250) (lf 1117015867454554312) (lf 3473695) (lf 123159932829786)))) (node (node (node (node (lf 1138699) (lf 15705350250) (lf 1138699) (lf 1138699)) (lf 1515699) (lf 68725718605853) (lf 3522875)) (node (lf 10330573028833030774792) (lf 106115490054320) (lf 127558852821158) (lf 3506545)) (node (lf 811043) (lf 7315497035) (lf 132506990739664) (lf 15369207836)) (node (lf 97318524510351) (lf 1728595) (lf 1990843) (lf 16912859260))) (node (node (node (lf 95118293049483) (lf 136355146301546) (lf 95118293049483) (lf 95118293049483)) (lf 1116998273120764072) (lf 139103322218653) (lf 3211591)) (node (lf 85835946946058649289785356) (lf 1876181) (lf 136905372803273) (lf 3473789)) (node (lf 1876149) (lf 1504246261309063238) (lf 134706483716307) (lf 827422)) (node (lf 11216124826914660876304) (lf 14832804051) (lf 139104664527037) (lf 119859653066816))) (node (node (lf 44531361898509) (lf 68723570860085) (lf 123709890961569) (lf 3359067)) (node (lf 1318945) (lf 7047159881) (lf 15772442795) (lf 15369109520)) (node (lf 15637881001) (lf 53331750412361) (lf 9150688575524852891828) (lf 13825064995)) (node (lf 132504104607889) (lf 53332287332377) (lf 3293453) (lf 16643981379))) (node (node (lf 5570256915) (lf 139100905971869) (lf 860261) (lf 3359079)) (node (lf 53330676293661) (lf 50033081278475) (lf 139104396091565) (lf 1875992)) (node (lf 3288703019) (lf 132506252353743) (lf 13872496542763149099064) (lf 16644333688)) (node (lf 4094107701) (lf 1558296054712647754) (lf 3195173) (lf 128657491050586)))) (node (node (node (node (lf 10403029131) (lf 16242221170) (lf 10403029131) (lf 10403029131)) (lf 1515577) (lf 123709890978005) (lf 3408193)) (node (lf 50031738724379) (lf 581699) (lf 1908841) (lf 3162487)) (node (lf 1859747) (lf 7315628109) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 96768768688294) (lf 14698586323) (lf 1135040162709586106) (lf 119859250413626))) (node (node (node (lf 17043571204103) (lf 138554572243056) (lf 17043571204103) (lf 17043571204103)) (lf 1414163272302936090) (lf 9298167940976811344028) (lf 3195211)) (node (lf 121508719763613) (lf 43435608825863) (lf 9150666052578913616040) (lf 9663873040)) (node (lf 15503532199) (lf 114912858300615) (lf 2007157) (lf 16107044894)) (node (lf 106114751783081) (lf 16443449557) (lf 3187075) (lf 128655746220096))) (node (node (lf 114910844559503) (lf 68723839311901) (lf 1013430876934635680) (lf 3539291)) (node (lf 53328528793629) (lf 13490512009) (lf 62129722712141) (lf 133050571571216)) (node (lf 58827831861259) (lf 53331750412305) (lf 991335) (lf 15033172003)) (node (lf 8855301943827497287824) (lf 12691900403601361141784) (lf 3277077) (lf 13825253454))) (node (node (lf 15944596496403) (lf 9298023808194401697948) (lf 1908965) (lf 3359083)) (node (lf 53330676293649) (lf 99740291233316286277107722) (lf 9298240007368016167084) (lf 16241279000)) (node (lf 7315365933) (lf 123709085556881) (lf 136904835801273) (lf 12886327360)) (node (lf 12416622771) (lf 1558295504352788506) (lf 3326245) (lf 138553095848026))))) (node (node (node (node (node (lf 1327242) (lf 131956428636256) (lf 1327242) (lf 1327242)) (lf 12416622741) (lf 1810525) (lf 3211569)) (node (lf 10182981059645553156114) (lf 1441187618913452080) (lf 7047274567) (lf 3244397)) (node (lf 105563922071696) (lf 120410416439435) (lf 1657386792527921232) (lf 11678220316)) (node (lf 12685025453) (lf 132506252353681) (lf 136904768684216) (lf 1425509))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 12953526453) (lf 121510733455517) (lf 3178821)) (node (lf 50031738740763) (lf 696393) (lf 62129453998121) (lf 3424633)) (node (lf 1417379) (lf 15906513101) (lf 64329148424243) (lf 1425438)) (node (lf 35737416605713) (lf 5973385299) (lf 1711436585662906428) (lf 128655343566906))) (node (node (lf 113809185431691) (lf 12550824107) (lf 53332287299617) (lf 3539279)) (node (lf 8117414155484147122316) (lf 15503843527) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 7046897705) (lf 114363102478478) (lf 112434528969722038816768052) (lf 1425571)) (node (lf 132503030849681) (lf 14564352199) (lf 3326211) (lf 13825065027))) (node (node (lf 7674638247921714299016) (lf 139101174472891) (lf 1859683) (lf 3473761)) (node (lf 53328528793617) (lf 14564270217) (lf 68727060930605) (lf 1335320)) (node (lf 129204361732267) (lf 62128917192721) (lf 8121131097) (lf 15704342563)) (node (lf 12550840499) (lf 16711885001) (lf 3359007) (lf 133054732320846)))) (node (node (node (node (lf 40133852274697) (lf 15435874405) (lf 40133852274697) (lf 40133852274697)) (lf 16443154581) (lf 53332555816989) (lf 3359035)) (node (lf 48932092846089) (lf 106115557171377) (lf 128108608643239) (lf 3408241)) (node (lf 319523) (lf 1679437) (lf 132507057856721) (lf 113260167282716)) (node (lf 15906349229) (lf 8855446076609906966672) (lf 2072763) (lf 16107552880))) (node (node (node (lf 7453250302387237781643) (lf 138553901154406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16711622825) (lf 123709890928797) (lf 3293509)) (node (lf 119859250954395) (lf 1876169) (lf 132506789404841) (lf 3375485)) (node (lf 1876137) (lf 15906480269) (lf 16443662563) (lf 13825064990)) (node (lf 62126769446953) (lf 7852466261) (lf 16980484317) (lf 138550948364346))) (node (node (lf 113259362508938) (lf 35738222026797) (lf 1585320401054597152) (lf 3342675)) (node (lf 1288047087694594062) (lf 7047028807) (lf 15906726059) (lf 119856431841296)) (node (lf 15637749927) (lf 53331750412365) (lf 139104933028053) (lf 12886237248)) (node (lf 106114751733905) (lf 14497235142) (lf 3547567) (lf 15704342595))) (node (node (lf 3422724115) (lf 139101174472885) (lf 1089997568963535010) (lf 3195235)) (node (lf 53328528777241) (lf 58829174317131) (lf 132507057873101) (lf 13825064984)) (node (lf 8633913991695816810658) (lf 123709085573321) (lf 8120901689) (lf 16241279011)) (node (lf 1482805) (lf 1794139) (lf 3490079) (lf 14630559834)))) (node (node (node (node (lf 1812062219) (lf 16107044965) (lf 1812062219) (lf 1812062219)) (lf 1515687) (lf 68725987057749) (lf 3326269)) (node (lf 1269787) (lf 106115490054304) (lf 1044962122311188646) (lf 3539313)) (node (lf 1368227) (lf 6241787981) (lf 132506990739632) (lf 126454307012636)) (node (lf 97318524477583) (lf 63228026200147) (lf 1925339) (lf 105565599039546))) (node (node (node (lf 112710479093899) (lf 138554169589866) (lf 112710479093899) (lf 112710479093899)) (lf 33539064422427) (lf 139103053717661) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 125358554317000) (lf 136905372803241) (lf 3506557)) (node (lf 1026919682631073954) (lf 1504246261309063182) (lf 16309313747) (lf 1875998)) (node (lf 106114751783085) (lf 16443416787) (lf 139104664395965) (lf 123158187999296))) (node (node (lf 44533509398541) (lf 68723570860061) (lf 123709890896033) (lf 3391835)) (node (lf 18144022470681) (lf 99135754527527676485877768) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 15637749897) (lf 62127843434569) (lf 9298262528114529304756) (lf 13825761358)) (node (lf 7084346957107568115856) (lf 66526963769417) (lf 3326221) (lf 16912449603))) (node (node (lf 5570453523) (lf 139100905906333) (lf 893029) (lf 3211625)) (node (lf 35736342700049) (lf 58829174300683) (lf 132507057627309) (lf 15435874328)) (node (lf 7315234859) (lf 123709085573265) (lf 136905641238745) (lf 16912449571)) (node (lf 3825639445) (lf 1558296054712647706) (lf 3227941) (lf 131956025983066)))) (node (node (node (node (lf 11476770955) (lf 16643981413) (lf 11476770955) (lf 11476770955)) (lf 35737953542169) (lf 123709890977997) (lf 3473729)) (node (lf 32437673615379) (lf 614467) (lf 66528037642343) (lf 3211639)) (node (lf 368675) (lf 14027432139) (lf 1990771) (lf 136349911810076)) (node (lf 96768768688270) (lf 16309199059) (lf 2072701) (lf 123157785346106))) (node (node (node (lf 43432789811215) (lf 136355683172466) (lf 43432789811215) (lf 43432789811215)) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3359055)) (node (lf 6936696433977169445004) (lf 12027736542807803314182) (lf 1925227) (lf 85771570872336)) (node (lf 15503581351) (lf 114912858300559) (lf 68727329415253) (lf 16241279006)) (node (lf 97318524493969) (lf 16443482325) (lf 3195139) (lf 131954281152576))) (node (node (lf 114910844559501) (lf 95509714816837451367415836) (lf 123709823844512) (lf 3318163)) (node (lf 18144022437905) (lf 14564335817) (lf 62129722712109) (lf 136349106503696)) (node (lf 10994520700901422022666) (lf 62127843434513) (lf 942183) (lf 15033720928)) (node (lf 8855301943827363070096) (lf 15101272277) (lf 3375385) (lf 15369617486))) (node (node (lf 29138736029715) (lf 9298023808194401632412) (lf 1941733) (lf 3391851)) (node (lf 106113677893777) (lf 129206509478091) (lf 8855504637150434525356) (lf 16643981336)) (node (lf 11879686315) (lf 132505178579089) (lf 136905574121688) (lf 1425475)) (node (lf 12685058227) (lf 121510733439179) (lf 3309863) (lf 15033213024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df2422c3a1079d 0xcd2423c6c50366 0xb7c15b484986b6 0xd2c16c83469097) (w 0x213e423850c909b 0x179a33ac6bb0ce9 0x214e30d88518d76 0x186a42ac3db0ded)) (q (w 0x214c14548578d76 0x201c1ed86fa90b3 0x29c066485b9076 0x1d043d680e910bb) (w 0xdb41a3485f8ff6 0x173c31148618092 0x200a431c28d0c47 0x188242ac82d10aa))) (q (q (w 0x17be2f7828d0b9a 0x1e7a353c6a90d4d 0x11ac2494865814e 0x21a6074844e90cf) (w 0x21ae3f980a70f49 0x344436c8510cc1 0x183e35d860e90df 0x21c641483670dad)) (q (w 0x21ce39e83670d81 0x48c317865f0bf5 0x12f243bc2a910eb 0xc7c4254879829e) (w 0x1aec346487b8692 0xdb41b982b690fb 0x220618082b690ff 0x1a1a441c5cf0be1)))) (q (q (q (w 0xaa4274862b0d42 0x5ae0b581a289d3 0x22161b380f9089d 0xd2a443c0a7019d) (w 0x127c427487b90f6 0x3a407286d0909f 0x113c2b9850c9113 0x186c330868d051a)) (q (w 0x222e16387f28ae7 0x15743fc846b0fe5 0x1aac304488d8ab6 0x182609181e50be6) (w 0xa1a447c3010685 0x8242ac489184a6 0x151412a85a48ab3 0x146c19385169127))) (q (q (w 0x225e307861a912b 0x12ac44cc13f0929 0x1f0c3df877d0f76 0xa2c42980d09137) (w 0x1ac43598662913b 0x22861ba8462913f 0x19a2451c5d10d5d 0x229e31088a58cd6)) (q (w 0x22ae14588a9889a 0xa6a321c6930c85 0xe0423148ad83a2 0x19163358644915f) (w 0x1872458c86d0899 0x1952459c6b10d66 0x22de33088b58d76 0x1842309c5cd0c25))))) (q (q (q (q (w 0x22e62f486118d66 0x1a309c6130cb5 0x22d4357475b8eb6 0x22f63bc80069177) (w 0x1a3a7c74f000d 0x1d2c003475f8ebe 0x177434585f88e97 0xd0a042c0850246)) (q (w 0x10b415b48bf858e 0x4fc0ce44318862 0xda415b48c1838a 0xadc3b080069187) (w 0x179e43e85e68ec3 0xada462c165033d 0x1acc35848c78852 0x1734334844c9193))) (q (q (w 0x232e0db81368b9b 0x4da466c6270551 0x17f23bcc8250ef2 0x21d22e4c1230b92) (w 0x160a2fec2a903ee 0x6f446548758a92 0x233e453828a9197 0x1f02468c4f30a29)) (q (w 0xa52469c7c30ab6 0x228c31f48d5838a 0x235e35d863e9147 0x236e19c88d98cc2) (w 0x116a46ec6b30cad 0x12d421882b706f6 0x237e2c185870a9e 0x238641784ab1079)))) (q (q (q (w 0x17b2471c5490afd 0x239e19c88e58c86 0x86a474c1cb0531 0x132475c1170236) (w 0x23b61a48343004e 0xba477c1ff0435 0x23c6190841f015e 0x23ac09f88ef1195)) (q (w 0x23ae09f84989197 0x1c82477c13f0345 0x1c5a479c25304a2 0x1eaa47ac7a504a2) (w 0x1e5247bc71d04a2 0x34247cc70704ba 0x1d1c00348fb8bde 0x1d5e3ab80068e8f))) (q (q (w 0x12c47ec169033d 0x50608b814091ff 0x146428b82e10975 0x80c29981ec9203) (w 0x4ec0de81a09207 0x1ce404c8716920b 0x12042c049078f4a 0xb9428d490988fa)) (q (w 0xc7c1c9490b85be 0x24361a4834b05be 0x1fb2487c5cb0d21 0x2446389880d082a) (w 0x140e23f83270a05 0x244e15682b10725 0xc3248ac6bb0cf9 0x5440eb4917863e)))))) (q (q (q (q (q (w 0x2466459828883af 0x140248dc2050501 0x186c144491d88fe 0x248635585ba923f) (w 0xa491c1a50a31 0x13222ddc5bd0b76 0x232434745bd8cfa 0x16f62e885bc8cfb)) (q (w 0x5c2492c8970515 0x225c11e492782fe 0x7441408294912f 0x24ae095812d1253) (w 0x1852496c371056d 0x11ec23745cf8b9e 0x183c357446f823a 0x18fe43e863e8c2b))) (q (q (w 0x172e34885cb0c3d 0x231a348c50b051a 0x1a4c3404425884a 0x6040c3819e8d03) (w 0x231e0a4819e90fb 0x192233fc6b30cfd 0x24be31386498d56 0x116a31dc6ab0c75)) (q (w 0x136c2d4493186ea 0x24d624e857e9267 0xd2a49bc4db0a15 0xb0415b4939858e) (w 0x24f620f82b69277 0xd0a49fc2570e15 0x4c40ef49418582 0x14640a984ba9287)))) (q (q (q (w 0xf8c15b49458a2a 0xfac15b494787be 0x248e26c89229293 0xada4a5c12b0469) (w 0x8242ab494d876a 0x24f24a7c57f0b0e 0x4ac0ed493d883a 0x14f42bf41db83ba)) (q (w 0x55425c41dd893a 0x68a4a8c57f0b06 0xdbc461495382da 0x1b9e37380069187) (w 0x255614d82050531 0x17462e886af0b51 0xaa400189210c4d 0x1f4007800b0c4f))) (q (q (w 0x3ac04980950106 0x3e09280068017 0x253a03ec381056d 0x117a092c57f0902) (w 0x11b2490c463064a 0x233c225446d88f6 0x10f4158843e919f 0x10fe1b3844e887b)) (q (w 0xd0a4abc66b0d29 0x5542c14959860a 0xcb4033495b8afe 0x70c0cf495d864a) (w 0x2586436844a92bf 0x11824b1c6b30bd1 0x189a4b2c10506fa 0x8f2176c2ed05ea))))) (q (q (q (q (w 0x97414446279172 0x117c080838c92cf 0x25a615882ad08b6 0x1952280c32b0a01) (w 0x74428b45d18ba2 0xcdc46c844892d7 0x136c262496d86b6 0xb7616e801292df)) (q (w 0x195a4b8c4ab0a35 0xfe442e896392c6 0xfa44a44973814e 0x1f61bd807c9293) (w 0x25d6179809b07f1 0x146c28a818b0a01 0x25e6436844e92ef 0xfc1ae897b819e))) (q (q (w 0x25fe04c80cc92fb 0x36635e80d90dc5 0x68a4c0c40d07f1 0x8c1a348c7918e) (w 0x22dc22549838056 0xa324c3c3f7130b 0x255c3344989908e 0x12841b285068cd3)) (q (w 0x113c46c833492af 0x263647280d09317 0x25e4066498f866e 0x26461ad850692f3) (w 0x1e4c4c9c55d0f15 0x265e1aa844e932b 0x5024ccc35b0f1d 0x15743c9499b8292)))) (q (q (q (w 0x18c4154499d8a96 0x267e45985a88c63 0x15fa4d0c03b01a1 0x188c4b349a38a1e) (w 0x1c1a4d3c66d134b 0x95c11d49a984ae 0x141c33484489357 0x1acc35885a8935b)) (q (w 0x212431f85068d63 0xb241e749af86b6 0x26ce05389789363 0x25424dac22f0b0d) (w 0xf9422d49b787ca 0x5060a0821a9373 0x12cc4ddc13d0929 0x26fe45b844c937b))) (q (q (w 0x2706195832708b5 0x161a4e1c39f056d 0x271625984950296 0x168a315c62b0551) (w 0x159c4e3c5070cfa 0x21e424d49c98ad6 0x12ac2bf48798926 0x27361db857e9397)) (q (w 0x12e24e7c6610899 0x274e2c389d1829e 0x1b124eac53d0b4d 0xfc39349d78202) (w 0x276e05383f893b3 0xd341af89d708c9 0x18be31782a888cb 0x277611280ed0511))))))) (q (q (q (q (q (q (w 0x3424efc3e51361 0x11322f8c6250be2 0x39c01f833711b2 0x24bc15448d986ba) (w 0x236e46d844e925f 0x39c3be81d50d89 0x19ac32d49e181d2 0x19ae42b86548cb7)) (q (w 0x112a42bc3df1361 0x89437449a7934e 0xb1c1e749e38efa 0x279e30a85a693cb) (w 0x1b124f4c4ab0a29 0xfc4f5c77d020a 0x17a42d380cf11f2 0x195c35d86b30d5e))) (q (q (w 0x1c1c04d83f70caa 0x33a32ac0d50f2a 0xae419c4657807e 0xfc47380ce8d77) (w 0x27b6116858291cf 0x11b20a6c14d0025 0x46c0f6446d823a 0x1556240855483db)) (q (w 0x11c22abc4810aad 0x4640b74471823a 0x5c608c817082df 0x13fa2acc4810ab1) (w 0x11f425c44ff88fe 0x12f623e84bc8973 0x13f227dc47f09f5 0x11f425d44fd88fe)))) (q (q (q (w 0x240e08d89028977 0x582493c119124d 0xa7415f41618222 0xbf614f82fc857f) (w 0x12a217dc29f05f5 0x11e42a344a988ea 0x79608981e48a8f 0x13aa087c10f0271)) (q (w 0xa841cd413988ee 0x57e088815e8737 0x182208ac11508d1 0xa3c46541138226) (w 0x13ae217896888d3 0xbb2304c43311e1 0x242446f42ed853e 0x237e06f885c9197))) (q (q (w 0xa2e2c5c50005 0x16fc00145c78b8e 0x17062e080028b7f 0x1e2001c5c30005) (w 0x17cc09140798bb6 0x176e2fa81228b87 0x48a2f9c5f70245 0x17ec09145f58bf2)) (q (w 0x17de31482a88247 0xb5a154c62d0551 0x1a7c2b042d78c72 0x17ee35185608bf3) (w 0x1582314c6a50ac1 0x1acc2f145618d3a 0x1e635480788bc7 0x176216bc6a905ad))))) (q (q (q (q (w 0x18942f045d98d26 0x179631285e48bc3 0x1802312c6ab0c65 0x1aac2b046018d56) (w 0x18b6356866e8ac3 0x16fa319c6ad0c79 0x1ab42ed45bf8d5a 0x17de35685f68bb7)) (q (w 0x17ca2e0c6a10b81 0x1a8431545f38d42 0xe34580028c57 0xaa22fac68b0be9) (w 0x197c2e942a98d16 0x175632f85d48ba7 0x171231cc65f0c99 0x197c31745c58cbe))) (q (q (w 0x175e30c85d68c5f 0x171a30bc6190c2d 0x45c00345c78c32 0x4a60948006822f) (w 0x1a08ec11d000d 0x46c00341198232 0x49e09380068237 0x1a30cc753000d)) (q (w 0x1d94003463d8e4a 0x197e3b880068c9b 0x1a337c76d000d 0x1dd4003468b8e0a) (w 0x1a763b480068d27 0x4da003c6c3000d 0xa8c08a4005800a 0x11ec238411588e6)))) (q (q (q (w 0x11c61968608826f 0x270a239c0e712f9 0x237432046098f12 0x4ac25d851a8d3f) (w 0x26aa350c91d0316 0x220c46f46a3813a 0x8542c146a58d2e 0xadc1ef89950d53)) (q (w 0x1644236853b0f12 0x1e2415b878b133a 0x1408d46098c12 0x1ab612882888d57) (w 0x10cc1fb809d0e0d 0x24943be46b3880e 0x69414986a304ae 0xcac21985190e0e))) (q (q (w 0x160c06a837b08b6 0xf943c4892112a2 0x16540f087950ef6 0x1824236853b0b12) (w 0x1b0e4ca85910f06 0x8f41fd84c10b51 0x187430788b51192 0x2743be828b0c36)) (q (w 0x1dec0d2829304ae 0x1c1c3ca85950a32 0x101c19584330862 0x160c06a837b08b6) (w 0x18243c4892112a2 0xf941ca85910f1a 0xfee3c189950d86 0xa4c361c32b0a31)))))) (q (q (q (q (q (w 0x1c96112828c8e0b 0x1d4e22d83691361 0x7941cd86390c19 0x1bc45a86b3075a) (w 0x173c05b86a303e6 0x169c35c86af0bca 0x10cc383809d04ae 0x1d4c06a8783080e)) (q (w 0x14f4304851f1242 0xfec4ca85490f2a 0x169a037c5950ef6 0x7ce20384331352) (w 0x1be4ca83e500dd 0x142a1d6c2370991 0x1ba304c28b0b96 0x1be2c983fb0a62))) (q (q (w 0xcec1fdc8e5019d 0x1c1c01f809b0c1b 0x35408281030d8a 0x1d4e013830c8d67) (w 0x24723b2c3490686 0x1da628a851b0316 0xd341bb88470a15 0x1dc612d85c88edb)) (q (w 0x118c06a89730e4d 0xf3c15c8335069a 0x2741fc86590c86 0xeec21783b50e0e) (w 0x1dd6179877b080e 0x2742d488bb07f1 0x272a478c257082a 0x217439349258a96)))) (q (q (q (w 0xcd4323888312d3 0x3541cf83cf0572 0x25f622d845f069a 0x25f24cac2710531) (w 0x1e04179877507be 0x1e2415b85910f1a 0x164c3c185950ef6 0x94c2e5828a8eeb)) (q (w 0x1df4423876d12fb 0xe7c4f2499d86ee 0x1bc3ba83df1353 0x25d23bac789056e) (w 0x243c28549ab882a 0xfc12e89ea9387 0x220c35780cf0b52 0x26c4ba865d116a))) (q (q (w 0x248406a84db0e4e 0x27ae2198707080e 0x23e420a85d112e9 0x1a422e8c59f0e0e) (w 0x1b14423822506be 0x3543be81010dd2 0x27be4cf828a8d23 0x19ca232c4650e0d)) (q (w 0x1182339c1150b8e 0x27c6219837d0202 0x1df24f9c67d0b49 0x1e022e8c7270ba2) (w 0x27d617582f3117e 0x1d1a4fbc1a50515 0xfec19b49f9800a 0xfea4fdc03f07f7))))) (q (q (q (q (w 0x1ba4fec03f06be 0x27fe2c8878d13ea 0x1ba2500c775064a 0x57436285690016) (w 0x146411e81f303aa 0x1e3c2f085cf0d5e 0xfe426d865d116a 0x1dfc3c38a0111e2)) (q (w 0x16443c6830f0e8a 0xc9419584070f26 0x10cc3838257013a 0x16243ca85950ef6) (w 0x28063ba892107a2 0x2242501c32513e9 0x14640f981a50ad2 0x22d43c786230d5e))) (q (q (w 0x23c41fc84db0cba 0xcac20387931406 0x10cc383809d064a 0x220c32b878083e7) (w 0x27d41fc865d117e 0x35408287270d8a 0x2740f9877d1402 0xc8421983250e0e)) (q (w 0x1e343ba806f080e 0x1dec2c487950b22 0x37c4fe41f38b2a 0x1c9c501c0a71403) (w 0x1e3c3c082f30dd2 0xdf41bd83690d8a 0x1dec2c8878d0eea 0x27fe4ff8a058b2a)))) (q (q (q (w 0x1c9c383841512e5 0x33a503c0d50206 0x1b143938003007a 0x1c1c1cd89f10c96) (w 0x574208841500ee 0x8f411d83f907fa 0xf606a87450efe 0xf40aec0a70e4d)) (q (w 0x186c428860f116a 0x1df412982250512 0x3544ff86e9140e 0x1e4c0f98a0508c2) (w 0x1dd42c8878d0a3e 0x16543bd85890f2a 0x7ce2558976807b 0x146c26c81a513dd))) (q (q (w 0x1e324f7c4ab0a2a 0x136c47849ff93ea 0x10cc0f987070f1e 0x26e43ca878d0f12) (w 0x1dec01e8a0513fe 0x1bc2c885890b2a 0x164c3c1403d8eea 0x52410d403d807a)) (q (w 0x1dd61f4892480df 0x6944ffc24b0531 0xbb61cc82ec940b 0xcd2503c8bb07ed) (w 0x136c17985a31146 0x28262ad87929147 0x283601e8a0b8f22 0x1e24118823313f1)))))))) (q (q (q (q (q (q (q (w 0x28464b183f6941f 0x272c509c55f0f15 0x27450385a6942b 0x149c1fb4a0784ae) (w 0xa2250bc5a70d46 0x3b450cc0cd10a6 0x8b439386e90efa 0x8743bd8257013a)) (q (w 0x141c31f83349437 0x174608285d0943b 0xd341af84630d8a 0x1e3426d82f3143a) (w 0x27943c08a1b0b32 0x1c1c3c4878f12a2 0xae42bf849d0b06 0x1e541da8a15079e))) (q (q (w 0x10743c1842f085a 0xefc506803d0f22 0x286e3c482b70776 0x19e250fc0cd0e4d) (w 0x9c3a346798c5e 0x1c9c04c86569443 0x41408186c50e0e 0x10545034a2381aa)) (q (w 0x139c2728876940f 0x289e46485a4944b 0x1a8a514c4db0a0d 0x1054296852313ce) (w 0x19742e786a293cf 0x279c32a83f70a4a 0x13ac26d85d08cab 0x116c3c0878f071a)))) (q (q (q (w 0x1e2415b83e91436 0x19543bd45d1941a 0x105404d825d0b32 0x1c1c3c687270efa) (w 0xe3427585d1020a 0x116c3c0803d0f22 0x1e2415b83e908be 0x17462cf8a0d1436)) (q (w 0x283c14984f10a2d 0x1c9c05386568cab 0x94c144861b10a2 0x161c10e86550efa) (w 0x1dec50980d50956 0x1e0401e87910b32 0x17441c386c508be 0xadc1f48a1b08b6))) (q (q (w 0x160a32aca0d0f12 0x85c24a4a0f8a7a 0x12ac516c5871457 0x28c62af878b145f) (w 0x1e442e88655026e 0x1e2415b83e9007a 0x14b41fe45d1941a 0x186c30788b50476)) (q (w 0x1df404d82510512 0x13ac08287070e4e 0x35401e8791071a 0x1dec50d845f08b6) (w 0x162c3c682f30b1e 0x153c2c1821d0f02 0xadc1f485d10f2a 0x153c50a8a0d0f12))))) (q (q (q (q (w 0xf43c885d10f2a 0x28343c482b707d2 0x127429e89c68ba3 0x1c1c2c38583082a) (w 0x283a32ac103045a 0x95c4f38a07045a 0x2792507c1030e0e 0x14343c5849d139a)) (q (w 0xa2c30f890f0abe 0x283c3be884704a6 0x285a4e6c0d507d2 0x1e3a50ac415013a) (w 0xedc4f249cd939a 0x8743c58583142f 0x1a5c311828d0abe 0x19543be88470eda))) (q (q (w 0x1dec2cc878d09b6 0xddc1a680d5139a 0x143232ac3e90f1e 0x211c3b6c28d0b96) (w 0x87424e822d0efa 0x1e542a785830afe 0x24c41bb878f0caa 0x35401e87910ba2)) (q (w 0x286c22d834d08be 0x28343c482b707d2 0x195629285a48ba3 0x17a430888c90476) (w 0x1df404c825d019a 0x136c08287070e4e 0x1e443c7838d09d6 0x1dec06a845b007a)))) (q (q (q (w 0xadc1f4845f0b36 0x1e545068a1b0f12 0x1e0c2cb878d0b1a 0xfa43c88a310ba2) (w 0x4dc3c482b7141a 0xf42e887830b2e 0x14f44f98506939b 0x161c2c18257093a)) (q (w 0x2674081822d0e0e 0x2734498878f09b6 0x16343c6877b0f2a 0x17443c185970b36) (w 0x117c22d80d5069a 0xadc50683e91436 0x10541fb45d18f12 0x1c94374499d8136))) (q (q (w 0x354081877d108e 0x22c06447258202 0x27ce0718726939b 0x193c15f82a70735) (w 0x5c03a85c70c6e 0x21241fa83f90012 0x13140bb81388c9f 0x27e63c489f882ef)) (q (w 0xe6a506c0f5119d 0x2415f492f925e 0xd6c19b88491437 0x28ce45284489463) (w 0xd3428c89e10e4d 0x18da4f0c4490896 0xe6400b80090b8e 0xfe442483371462)))))) (q (q (q (q (q (w 0xada31bc35b07ea 0x1a2221bc4370872 0x7344fc44398b92 0x28c607d82888d13) (w 0x1e542c4855b0f21 0xe541e74a358f26 0xf3a51bc3f50572 0x12b42494a398746)) (q (w 0x3ec3744a3b858a 0x28fe1628492947b 0x1e32520c5890f29 0x2724521c4db0b22) (w 0x28243c88793146a 0x28ea4e4c78f06b6 0x1d41cd4a4588d6 0x14641708516948f))) (q (q (w 0xe6c31c86709493 0xfd42628075022a 0x1abc45a89151302 0xbcc52086398b46) (w 0x1e4426c85910f1a 0x754146877c9497 0x291c1fa4a4d834a 0x286c19a4a479302)) (q (w 0x29343624a1b866e 0xd34223835d0a32 0x196431186431436 0x18d43258a470cba) (w 0x18e427085f70552 0x28d4179877f0f0e 0x159c52585910f1a 0xf4c1eb855d0ade)))) (q (q (q (w 0x27243c98a090f22 0xbcc327896c87a7 0x235c45a85910f1a 0xd6c224855d0cc2) (w 0x1e443c987450efe 0x146a223c3d31412 0x1d433944e183aa 0xfd426280170012)) (q (w 0x245419a833707f2 0x112433088d7116a 0x5743bd463985e6 0x1e441fc85950c9f) (w 0x18bc2a185a28ce7 0x131408a8671146a 0x196445a86810d5e 0x1e4c3bf87870ce6))) (q (q (w 0x13643c885910f1a 0x136431c8355069e 0xbcc1e987450efe 0x1e4c2ae85910f1a) (w 0x286a31cca090f22 0x192c31a839b054e 0x2403a80030b7e 0xcdc1fc83f5002e)) (q (w 0x198446b88b5066a 0x278c2ba42a78892 0x145428c849d03aa 0x278433286a70f26) (w 0xfd403a892f0756 0xbcc3bf878707f2 0x1d63c885910f1a 0x14640ea8a3d0ef9))))) (q (q (q (q (w 0x198445a80748b7f 0xd7436285bf0896 0xa9c1a68355069e 0x16443c682f30c72) (w 0xf4c223878f0aba 0x1e443c987450efe 0x103452040759412 0x1d6504879100ea)) (q (w 0xc5e18b83130669 0xa6a1e9c0ab0e8d 0xbf2223c0ff03aa 0x6619c83350032) (w 0xbf618e83130989 0x112a2dfc5c90cf5 0x112a31cc5a7113e 0x1e42338c289114e))) (q (q (w 0x19ce3c9855b0b26 0x125203ac0750f06 0x2832453c49b05b6 0x22c406649c984a2) (w 0x283603e846093c3 0x277251ac3ad07f1 0x1df4374870711f2 0x219c26d878c93bb)) (q (w 0x213c423878b0a16 0xd341c182e105b2 0x6bc143484f807a 0x15142a18a250446) (w 0x2772111c5a90b4e 0x139428345438e4a 0xf7c22f44e586a2 0xdec2e84545941a)))) (q (q (q (w 0x28e2392c45b0702 0x28e24eec2ad05b2 0x1ba251ec2ad058a 0x278c311828d01ee) (w 0xe0c34b86c5108e 0x213e01e877d109e 0x344383803f13ad 0xf3c1ca8727133a)) (q (w 0x22d42ae878b058a 0x3542a1861b10a2 0x1e0c3c7884f08ba 0x1e543c985930e4a) (w 0x1e14505803d07c6 0x213c231445d80ea 0x1e543c988af0f1e 0x1e14505803d07c6))) (q (q (w 0xb144c9454380ea 0x213e3c983a1079e 0x1da24ebca451325 0x264c4f1c2ab095a) (w 0x282c01e879313ae 0x1e1422e854308ae 0x290c34849d780ea 0x275c3c7884f0882)) (q (w 0xab41f1845d0a86 0x1e4c505803d0556 0x117603a87850f2a 0x196432189d9066d) (w 0x219c3c682f307ea 0xe843c1855d0f16 0xb6436283cf072a 0x101c1a682e10706))))))) (q (q (q (q (q (q (w 0xf8c3c9845f08c6 0x1d43c28a0b007a 0x17a446e899c8a87 0x26c1e78657072a) (w 0x164c22d878305b2 0x1102348c03d07c6 0x1c9c3628691109e 0x35408181050e0e)) (q (w 0xaac15683e30a86 0x1e5422e8a0b007a 0x86a22ec0750f0a 0xbcc4c7469183d6) (w 0x1b14393878d007e 0xd34170838310ce 0x15743c582c508b6 0x1e14505803d0f26))) (q (q (w 0x1e0c2a180d500ea 0x1e1401e83e30ce6 0x332339ca0b00ea 0xe54393809b1422) (w 0x15743c582c5079e 0x354505803d0f26 0x1c1c2a18455080e 0x19cc2108783086a)) (q (w 0x1d622e80750f0a 0xa2222ac5c90d35 0x109c15b445d843a 0x14f42c0442b8856) (w 0x232414485a7043a 0x113433686630c46 0x253a2a1c9ef069a 0x12ac2a1467385b6)))) (q (q (q (w 0x1a6e2cb87828a87 0x142a33cc6790951 0xa52427c3370c7e 0x227c2d44867845a) (w 0x106c12b844d131f 0x275e2c68782933b 0xd6c4ecc1f30f1d 0x1c1a4f7c789069a)) (q (w 0x57c165899d0856 0x19ec30182f70952 0x17242f9896f098e 0x5140bc85410a42) (w 0x141c28585a30b52 0x1d143c3878909b6 0x199c4878661122a 0x101c22686631192))) (q (q (w 0xbde10e828c82f3 0x14540a886890715 0x12d415b467b8a2e 0xf9c1f082b68d13) (w 0x284625884929417 0xbda51fc4b1147d 0xefc4a742f78c46 0x290e25589cb1483)) (q (w 0x212e1dd83251095 0x291615684b5129d 0x253a523c4ef0a29 0x109c2158a4b8962) (w 0x109e3c480dd0e0e 0x27e2526c5570b05 0xfc0684a4f82a2 0xa5c07f86c514a3))))) (q (q (q (q (w 0x169412582530efa 0x220c03a85830a7a 0x1a3e34788c90d2e 0x1df4529c2530511) (w 0x188c347821d045a 0x19e2347c0750d2e 0x141c28582d5028a 0x1c1c2cd877b0d1e)) (q (w 0x113c20d84170832 0x158c3bf8787089a 0x1d43ca835b0906 0x1a3e07186e88cf3) (w 0x243c283849d1459 0xd6c34786790cce 0x136c03a8a2f0f1e 0x1d43ca8a2f0f1e))) (q (q (w 0x28b6129828a8cf3 0x12ac52ac3cb0925 0x4dc33c807514af 0xf4c2024a598f1a) (w 0xae41e3898b05d6 0x267424e87070926 0x166c487877b0a0e 0x136c347844f0cce)) (q (w 0xf4452c878f06b6 0x1e543c681370cf2 0x1e143c187911426 0x125a1e3c69b0e4e) (w 0x16341e343d3842e 0x8a42c043c78f06 0x5e43c744978aa2 0x120c4f78a2f084e)))) (q (q (q (w 0x4dc3c880750ac6 0x1e4450987950f1a 0x38c0bc89d8884f 0x158c24189ef0dd2) (w 0x212c3ca878d00ea 0x1e442138a130f12 0xb141e9858682f3 0x157c3c58a0b0962)) (q (w 0xf1c0bc84250852 0x1d43c4869b026e 0x1c9c3c287830f22 0xab4170894e82f3) (w 0x1df44238a2c878f 0x1a5c31188831446 0xdf44a7849d0a0e 0xf1c3bd85d10562))) (q (q (w 0x1a6c3c684db0b36 0x116c06a878f069a 0x1d43c4845f0e4a 0x10963ca878302f2) (w 0x292c3c5855f0f21 0x109420e841f0ba2 0x1e2403a81790f06 0x170c300815e884b)) (q (w 0x1e0c2c68424884f 0x5e603a817907ca 0x10961e782b91091 0x141a214c39507e6) (w 0x199c48785a303ba 0x160a0eec6631192 0x8342ab45c38452 0x13c44e289f88c03)))))) (q (q (q (q (q (w 0x154c158867b099a 0x12ac4e5894f0b0e 0x1a3c4f046798f12 0x1e3c1ad8727014e) (w 0x1d41998a3d0cf2 0x5e43ca840d07de 0x284c2cc877b0f0a 0x12cc4da46798f22)) (q (w 0x27be2a7857e93b3 0x161a33cc58b0cf1 0x13b425b851702a2 0xab415885d09447) (w 0xb6c25582c894b3 0x1dec05388e694b7 0xdf436285990e4e 0x354203845b069a))) (q (q (w 0xc844dc4a5d9242 0x184c1fb4a5f863e 0x1c9c04d89e7047a 0xd344dc84330e0e) (w 0x29863c8817900ea 0x1424bec97d0a19 0x26e416e895d004a 0x25f40d2884706fa)) (q (w 0x283c3be825314c2 0x166426b877b02b2 0x1e44259848d14ba 0x35415c849d0f2a) (w 0xccc52d878f1242 0xb6c2e889c114be 0x253c0bc83ef1472 0x19e403a8a590f12)))) (q (q (q (w 0x12e4096855680a3 0x296c02889b705bb 0x1e244a78a3905b6 0x1d40bc83ef0666) (w 0x1df2028c67914b2 0x162c02846799312 0x257648a896e80a3 0x141c4e3868d0a42)) (q (w 0x12ac3c7835b09b6 0x1d424e855f0f16 0x10343c682f30f22 0xd342e6498982f2) (w 0x62c2d1851b0d6e 0x113227dc4d909f6 0x1e3c1ad84db03ba 0x1df407d84fb0cf6))) (q (q (w 0x276411689f90dd2 0xab4158853d0aa6 0x253c2bf85870f16 0x1d419987890abe) (w 0x5e4206878d0f22 0x1443c287951312 0x9d413b89f889f7 0x1c9c053815e8b9b)) (q (w 0x31c01a84fe82bf 0x28e41dc82b10e8e 0x14a41fe8097079e 0x1a3445a8915098a) (w 0x13644d785070572 0x1e443c682f307de 0x86a33dc78f06b6 0x15e451c84911206))))) (q (q (q (q (w 0x19ec2c785b90a9e 0x101c20787070b9a 0x12cc255849d07de 0x19ee3c8855f0f16) (w 0xb3446b88b50c6d 0x26bc28389ad0d1a 0x1c9a507c35b05e6 0x199c226868f8d1e)) (q (w 0x10a41fa4a5b8c86 0xe9451c442987f2 0xb3450d86350bee 0x10a446e86630892) (w 0x137452d88490572 0x1e3c1ad867b141e 0x12742af878b0956 0xfbc3a2877f0f0e))) (q (q (w 0x1443c682f30f22 0x1d427d878502f2 0x161c515878a89f7 0x14409b87910abe) (w 0x10a227dc4fb00ea 0x10542324429916a 0xd3450e4465880e 0x27ac51c89b90572)) (q (w 0x1274255878f09b6 0x1e24525894f0ba2 0x1443c682f307de 0x13ec52c807502f2) (w 0x18d63c88a130f2a 0x143442386b30e4d 0xae419a88d70d1a 0x117c51c834d06fa)))) (q (q (q (w 0x1e3c2e884311372 0x1e2424e84ab0962 0x1443c682f307de 0x18d427d8a5902f2) (w 0x218c323467b80ea 0xdf43c78335108e 0x26e439280d5069a 0x10c43be82b91242)) (q (w 0x28fc11683d30ba2 0x1e2433d8587043a 0x1443c682f3026e 0x18d403a84fb02f2) (w 0xbb2028c7911426 0x7d404342ed872e 0x26c06580950122 0xc2ee80878e4e))) (q (q (w 0xe5c1cc82d10b4e 0x18dc00480170a46 0x25b44c083f5066a 0x19b42f087450efe) (w 0x232433088b511ae 0x10341ad84490cc6 0xfcc4f98a1e812b 0xfdc2cc864e8197)) (q (w 0x22d404a80cb8196 0x112433686611106 0x2624255878f06b6 0x5e4206848307a2) (w 0x14403a87910dd2 0x23341688086812b 0xc2dd85a70bba 0x5c29183970732))))))))) (q (q (q (q (q (q (q (q (w 0xcdc4c083f50012 0x235c45a88c9066a 0x19b433086630bc2 0x1d143bf87870892) (w 0x4dc52a4087881a 0x1e24505851509de 0xb461a6835b0f1e 0x21e1e880870f21)) (q (w 0x3415e84a705ad 0x180c2e0862b0be6 0x8fc273825502c2 0x14b41f985a30b4e) (w 0x1e1c29183970732 0xbd417987450efe 0x58612988ce801b 0xc3c006815d07ed))) (q (q (w 0x1e4437487891416 0x19b42e7866500ea 0x198c4648661116a 0xf440bc840d0892) (w 0x3e44b4400d80a2 0x13bc28a837f0d8a 0x16643bd800d0f1e 0xf44224866d1106)) (q (w 0xb4404382f30f1a 0xc3c3748095081a 0x14403a87891416 0x18140af400d82f2) (w 0xe6429485c50996 0xfe41fa8009002e 0x235c45a8915066a 0x26b422484df0cc2)))) (q (q (q (w 0xd6c3a2877f12da 0x1b1406a80648013 0xcdc442844f0076 0x126c46b88a5029a) (w 0x141c15c868d0d2a 0x13641978327135e 0x103c38385cd0b72 0x1e3409b8009080e)) (q (w 0x12cc3c7835b0b16 0x5e424e85770956 0x1e14006879507a2 0x1ba41f387891416) (w 0x2602880750f22 0x5e006858b0f29 0x124c15c89f31315 0x1e3a032c3d10dd2))) (q (q (w 0x1941a6835b11a2 0x1e540048017026e 0x1445058785001a 0xfe2004c78900ea) (w 0x162c3c64017916e 0x1e540bc800905e6 0x1e445098785001a 0x3603e8a468013)) (q (w 0x1d402883e50011 0x1462028c5910013 0x15342e14065869a 0x14640e686c4810f) (w 0x169a04ac34d06ba 0x12ac4cc415f9232 0x1d143bf878b054e 0xaf626d89ac82f3))))) (q (q (q (q (w 0x5741fc42d186b6 0x2542248661116a 0x14ec0f489f909ee 0xf441e485950ef6) (w 0x5e4241846d05af 0x2428f87891416 0x1e3c25b857705e6 0xf44206849d05a2)) (q (w 0x16020bcc0750f1a 0x112c2a6866d05ee 0x7340e980fb13f2 0x138428d877d034a) (w 0xd6c1ae878f0d8a 0x1d143bf82a7069a 0xa9e03a80090a3e 0x1124242895d0cc1))) (q (q (w 0x582168c35b05a2 0x153416b42f581f6 0x1df40e581d113f2 0x22543bd81a505ea) (w 0x1e2450580090b2a 0xf4420680750dd2 0x1ba415382d10f1e 0xb4617983d1081a)) (q (w 0xb4216bc1cd0a39 0x1ba4153848308da 0x10341e8878d05e6 0x94c2a1417982f2) (w 0xb4616f89e2854f 0x1e1402881790f29 0x5e42c4800882f3 0x1a3446b842882f3)))) (q (q (q (w 0xbcc1ad84db0a0e 0x3ec22642f5881a 0x198c374877d012a 0xadc46e822d09ee) (w 0x14c41cf83f50b06 0xccc3c489b1072a 0x12dc25a808713f2 0x2417a878f0956)) (q (w 0x10343c682f300ea 0x16543bd4095893a 0x1df407d815f04a6 0x14f410e822d0dd2) (w 0x1d4004857f0b0e 0x16243ca8095081a 0x1443c2800902f2 0x5e62c98008812b))) (q (q (w 0x1a0a04ac0950f06 0xd6c51442f5914a 0x146c2788a4e85ef 0x280c36243978a2a) (w 0xbcc08087270dd2 0x116c3bd878d0882 0xaac2ca859108c6 0x1e0a1e9c3ef007a)) (q (w 0xb841e943f3908a 0x1d452c803d07d6 0xfac1f98009012a 0x2404a803d05b6) (w 0x98c14a43f380ea 0x129e0f581408853 0x124c4e384870f15 0x1e3416c84db1146)))))) (q (q (q (q (q (w 0x29642c8852f07a6 0xfcc2bf853d0f2a 0x254004803d07d6 0x11ac51f43d380ea) (w 0xf4e1e9878289bf 0x13863be88f902bd 0x13820bcc17907a5 0x118c06a8101020a)) (q (w 0x5e41a6835f0d8a 0x8742bf853d0f2a 0xf41f583f30b0e 0x5e603a8009012a) (w 0xf4e06a81030cf1 0x161c2a683970ed1 0xe5e03e84b50afe 0x29643c481790f1e))) (q (q (w 0x2401e83eb0556 0x26e20bcc075012a 0x254004803d05c2 0xe0c1e943f380ea) (w 0x270a1e9c45b08be 0xe0c081861f108e 0x136c22d845f07a6 0x161c10e80510f1a)) (q (w 0x1d41f5846507e6 0xf420a8707080e 0x1e543c18009012a 0x1e241cb405182f2) (w 0xf41f582ab14b2 0x1e3c2c9805082f3 0x1d404a800902f2 0x2602004c0090b12)))) (q (q (q (w 0x220c45a80cb02ba 0xd34224866d0cc2 0xbfc37483430ef6 0x1e2c50582c70b32) (w 0xf443c887890abe 0x2852028c0090f02 0x14434d407584ae 0x223c3a340518f2a)) (q (w 0x157c3c582c7012b 0x12e20bcc7910197 0x5e43c0439782a6 0xaf43c741798012) (w 0x282c0bc834d06d6 0xf4400487810f12 0x1443c6849d0f2a 0x22fc50940518f0a))) (q (q (w 0x1e2450582ff02f3 0xec4438726857b 0xb1c2cc834b0ef6 0x3e4441855f0f16) (w 0xdb422486c50cda 0xbfc37482bd069a 0x1e041e887891416 0x13bc15b42bd8012)) (q (w 0x1a6c15e879087a7 0xfae1638492857b 0x1e4400487811426 0x1e1402882bd026e) (w 0x8ec296898680a3 0x173c383877b013a 0x92c2e680f90b1e 0x11242dc86c50cda))))) (q (q (q (q (w 0xd34425836d064e 0x157c3c584b30196 0xf443c280090f02 0x1e24505879100a2) (w 0x4da15ec5770dd2 0x1e2c1f5836d8b16 0xaf41f9c7910abe 0x275c02880090f02)) (q (w 0x11c489405180a2 0x4dc18483430696 0x160c4e582170936 0xb1c51c83b70e8e) (w 0x1e442af878b13ca 0x11962a98582857b 0x6d60da85db0c0d 0x1386156854f12a1))) (q (q (w 0x1d1a273c3b7056d 0x18ec17d44fb808e 0x153c15b42fb919a 0x14b60d685c88a3b) (w 0x243c083ef0579 0x21bc226405180a2 0x27cc1a6803b07df 0x1ba439383430696)) (q (w 0x1e2c1638747060e 0x1e0c00487810abe 0x1463c8878500a2 0xb1c45f8a210691) (w 0x1706334850a8a87 0x176e15682c11471 0x17222eec025068d 0x28222f9c1a9035e)))) (q (q (q (w 0x44a028c79100a2 0x1644028460383e2 0x181e17583468c0b 0xa5424e81a50a11) (w 0x94c3be822d0b02 0x92c26d85950ef6 0x16a4333890f0f26 0x198c46485a30a7a)) (q (w 0xa5a31ac78d09b6 0x1df4383822d01fe 0x16543bd825304ae 0x18d43ca46378496) (w 0x18ee11682968c6b 0x193e31786990a8d 0x18d433cc68f0895 0x1e3c02887850c0a))) (q (q (w 0x27d2302c0510b12 0x159451a89ad069a 0x245446485a30b52 0x136c3308663116a) (w 0x1e344c9878f0cf2 0x164c2c8877b0f06 0x14430287950b2a 0x181602885890f0a)) (q (w 0x1b1231ac88310b9 0x23241b385a90c6e 0x1e3426d866303ba 0x220c50f46798b22) (w 0x18dc0ae85a90d72 0x1a3c22683670d8a 0x164c3c185950ef6 0x19e42c8878d09b6))))))) (q (q (q (q (q (q (w 0x1e543c983d10f1e 0x115622a854682bb 0x7ee0fd83af0c9d 0x1e14028815d0c09) (w 0xebe16d834282bb 0x7ee2d481fb0b45 0x576028858902b9 0x1e1430283db0dd1)) (q (w 0xc8c28a415d82ba 0x282c1e580948a8f 0x1e24505836b0f12 0x2560ae80090f02) (w 0x24b2302c2ff0685 0x14d41f5463786d6 0x19e625589cb13ca 0x152c2c182150a75))) (q (q (w 0x12d43b4467b873e 0x221a34cc2b706e2 0x1b1439380e712c2 0xd1c3c1803b008e) (w 0xdac3a383010b26 0x1644236867b0d32 0x1e143c485950ef6 0x1440ae80950cf2)) (q (w 0x250204ac0090f02 0x130411f469b86e2 0xb4c49781fb00ee 0xfdc1fc844d074e) (w 0x184446e88c90cc2 0x29c44385e910a2 0x11c362872701ce 0x164c1a387830076)))) (q (q (q (w 0x1dec34c8301061e 0x1e242ca867b0e8e 0x11b428f877f0f0e 0x1e4c2c8878d0cf2) (w 0x243c083d10f2a 0xdac33d869883f7 0x19e42c8846d03f6 0x1e4c00487810f12)) (q (w 0x1443c2809507a2 0x146a04ac15d0f26 0x162404a41fb82a2 0xac41f6409580a2) (w 0x8fe04a85630556 0xb1c45f87530691 0x164c2c8823f1326 0x254004878100a2))) (q (q (w 0x1dec4b48782847f 0x220c4f985950b26 0xd34224866d0dd2 0xf440288785047e) (w 0x150c1cf8636847f 0x1e044c9878913ca 0xc8c35043a78012 0x151e2a387688cf3)) (q (w 0xe9a33cc6791289 0x2540ae8051047e 0x256190894c80a3 0xd342838669089d) (w 0x5761f5849d0a86 0x1a5c1a588831341 0x11141e785070806 0xfac0ae849d07a2))))) (q (q (q (q (w 0x1e040288785058e 0x136c2af878b0012 0x1e0c2cb878d0f1e 0x5763c28051081a) (w 0x1e4c3c584ab07d5 0x243c0855b0abe 0x1e0c2cb813702ba 0x1e443c28051081a)) (q (w 0x1e0c2c987270f2a 0x1443c28795081a 0x16e419380ca82bb 0x282c2bb84b30b9a) (w 0x1e4c3c582bd07e6 0x1e443c4855b0abe 0x8fe1d983a28197 0x101c00480cb0f01))) (q (q (w 0x1e0c207870702ba 0x21e2028c78500a2 0x27e2065c49305ca 0x163402842bd8412) (w 0xb0c508405182ba 0x5742c480508587 0x576334850c80a3 0x1421d3c367087e)) (q (w 0x251a028c7850d1e 0x2964461846313e2 0x4043c480090f02 0xf9450443f380a2) (w 0xf8c01e440380a2 0x116c02884030f22 0x14452c88c3088b 0x150e3c480090f02)))) (q (q (q (w 0x176a2e6c94708c5 0xb04476468f8a3e 0x230c2a184330ba2 0x243c0805114b2) (w 0x5e21f9c3f30f12 0x116c1f984410642 0x1e2452c88c30806 0x5e602880090f02)) (q (w 0xf3a2a1c6130479 0x230c160834307fe 0x1e24004878114b2 0x116c028841f0ba2) (w 0x1e2452c88c30806 0x1440bc80090f02 0x11041f1845a82f3 0x243c08a591186))) (q (q (w 0xf415583f30f12 0x164c02881790f22 0x1e4201ec1790f22 0x1a3c21841798806) (w 0x230c3c8817908b6 0x1e24004878114b2 0xf42c48051007a 0x5e4210844482f3)) (q (w 0x14452c88c3007a 0x263c480090f02 0x145201ec5510b05 0x2522028c2b70656) (w 0xef42ab417986d2 0x10fa201c58107e7 0x12f2222c3670b82 0xfda2e0c2e502a6)))))) (q (q (q (q (q (w 0x10340b045d1813a 0xa242b485a682c3 0x7dc03880848d1f 0x50c0bd808d0762) (w 0xa2c05c80b707ee 0x188c2f288b50512 0x216128866d0cc2 0x5ec18d83b10bf9)) (q (w 0x23605c80b70286 0xce205cc41b134d 0x944145417b91ae 0x10344548a2c83ef) (w 0xec612b85a88637 0x28b22f2c159033d 0x172c49b45fd933e 0xf6c11286708d33))) (q (q (w 0x27c05185c68d43 0xa240fc85a68d67 0x225c51646c584b2 0x10bc15b470784a6) (w 0x1d1622d87258866 0xa223a3c40f1391 0x14b23a9c24d043e 0x672296c631034e)) (q (w 0x71c0cf477b838a 0x29c00b84488f07 0x1e160dd819e802f 0x44a3c3c04b0695) (w 0x249c0d1411380ee 0x344a447898342 0x71c0d0400d87d2 0x1e5626785188f1b)))) (q (q (q (w 0x112c423c8b707e9 0x21e60e4899490c7 0x168a447c26d052d 0x26c06745718ae2) (w 0x228e520857e912f 0xb764a782dd12a1 0x234609581bb1201 0xd22476c31f0715)) (q (w 0x1a6451648f9922e 0x45c0d146998366 0xb1c24d49178232 0x249e16282b69233) (w 0x114649b866908a1 0xe4a496c9091041 0xfac4084941864a 0xd1a1f5c47b08fa))) (q (q (w 0x72c214494d8602 0x25a6163849892bb 0x181a2dbc5b70c01 0x12ac24a4607869a) (w 0xf4e48583d2930f 0x160a0c8c1910009 0x12d428a4989877e 0x264e1af850c9317)) (q (w 0x1edc39580e70d91 0x266620d844a932b 0x1f024d0c35b066d 0x197a4d3c6dd0386) (w 0x6dc4d6c81d000a 0x6dc35549c3837a 0x6040b849c7837a 0x143a549c9833a))))) (q (q (q (q (w 0x1a7c19b49d78f46 0x46408b819c93d7 0x8c08b49f3800a 0x18f24fac19f033a) (w 0xcda501c737000a 0x143a74a098c7e 0xc9c48e4a0f8f72 0x1252508c5170a36)) (q (w 0x52c0ce4a1388d6 0xd9c3f24a1582a2 0x103c3904a1b86ba 0xf6c3784a1f881a) (w 0x1f428d4a218ff6 0x1e7c2078708946b 0x291e27685169483 0xcda525c2f30669))) (q (q (w 0xd742274a4f85e6 0x1c4420d87fc94ab 0x24842204a1f943e 0x91450a4a5988be) (w 0xaac156844094b7 0x244650f89108883 0x1cea50fc2330535 0x3e42224a5d89b6)) (q (w 0x11431e4a6187b6 0x165409b849494c7 0xe0c15b4a658b32 0x6ec501437d86fa) (w 0x16442374a678382 0xb944e8446f89ae 0x274a534c5810b06 0x29a42ab83bd055a)))) (q (q (q (w 0xe3c155839093a7 0xe46158838a871f 0x1132535c1930435 0x940b84a6d86b6) (w 0x52c0958a150342 0x127c284414b82a2 0x29be1338294893f 0x278e156807d13c5)) (q (w 0xf3a538c4ab0a2d 0x157c39f448d891a 0x29d625b89b494e7 0x212c53bc4b703f5) (w 0x16cc28a4a798e6e 0x29d44258a790b02 0x1c9a2d9c4b70e6e 0x1f422d4a7994ce))) (q (q (w 0x1c9e0a5872694f7 0x280c2e1c5510b85 0x16245394a7d94ea 0x29fe2798a0a94e7) (w 0x29ce2558a730e71 0x280a540c2050b01 0x16ce53984970b66 0x1602541ca790a35)) (q (w 0x13cc15b854f0e4e 0x1cdc53c8517148e 0x163c5018a8305be 0x16e2393ca7314fa) (w 0x29fc523c5511502 0x29f453985b30e4e 0xbcc39845b38e6e 0x29ce17983f88e4f)))))))) (q (q (q (q (q (q (q (w 0x296253ec385056d 0x12f253fc45f077e 0x2a062be815505ca 0x2c2541c40d0e61) (w 0x1241a34a858056 0x4c413f4a8786ee 0x8b4214427d84fa 0x10dc13b85b884ff)) (q (w 0x2a2e116821a9513 0x2402546c2e10979 0x161a547c133031e 0xf6c3724a91845a) (w 0x2a56115829a9527 0x144c0cf4a97837a 0xe3254cc2e10972 0x116c54dc2ad0562))) (q (q (w 0x253e451894f153b 0x86a54fc2f3106d 0xb6c4d84aa18406 0x9cc14a4aa3879e) (w 0x940ce4aa5836e 0x2aa60f6821a954f 0x1cfa553caa70341 0x2ab62ad8aab8b22)) (q (w 0x28442c083bd07a5 0x90c10d43d38b0e 0x53c0d04aaf9552 0x12dc5084ab182a6) (w 0xf3c16d85869567 0x1b0407e8732956b 0x154c15b48899112 0x1f41be81d8956f)))) (q (q (q (w 0x78429e82109573 0x2dc11d85a700f6 0x95c2f186111192 0x94407a88aa80f7) (w 0x8461df85b6816f 0x2742280c47f0a01 0x12427d45b788fa 0x2226444899489f7)) (q (w 0x2772455c1670f09 0xabc522499585be 0x27761f38ab493a3 0x1382497c2a1125d) (w 0x11e432744e1856a 0xbee14f82fa8c9f 0x2a22522c90914d1 0x4ac5594a698266))) (q (q (w 0x289623b8a249513 0x23422edc3e70bb5 0x95c4f348d18266 0x1a8607d86a093cf) (w 0x13fa042c09d0109 0x9740af4ab3830a 0x2aee0be8876956b 0x112a55ec9f313f1)) (q (w 0x9bc14a4abf914a 0x2b0e4f98ac1844e 0x2b163f5835d0dc1 0xb4563c18502e1) (w 0x2a9c56344d189a2 0x89c14a4ac7833a 0x8ac11389f29593 0x2b364a489ec9597))))) (q (q (q (q (w 0x25664ac844114f5 0x23c2567c2ab1239 0x11fc28b4ad185e6 0x2b3c25d4ad388fa) (w 0x2b564648932959f 0x4fc5224ad78cc6 0x2b6e01489f495b3 0x12f256ec4d5026d)) (q (w 0x23aa56fc495114e 0x116a570c49d0572 0xab415883b5071a 0x2e00a800a95c7) (w 0x22a2dfc5bf0951 0x8342c04ae58786 0x1b441af87da95cf 0x2bae025863c95d3))) (q (q (w 0x6f4576c005122d 0x143264aef836e 0x2bce0de81b715e3 0x2bd641080050d25) (w 0x5440db8227045a 0x2be62c8846c95ef 0x1da257dc2f30995 0x1f1257ec515065e)) (q (w 0x2a9c0274aff881a 0x672581c1a11603 0xba40094b0582ce 0xde41ba8108960f) (w 0x2c2e02480669613 0x2c36131826113e5 0x251a587c1cb04fd 0x5243484b118866)))) (q (q (q (w 0x13c57744a7894e 0x1408e4b138386 0x79c3554b1588f6 0x2c660028116962f) (w 0x1fea214c1b70851 0x2c3258dc71f082a 0x6f414a4b0d8276 0xefc16e42338466)) (q (w 0x12e417083ae963b 0x2b5e56b8a6c875f 0x24da4eac9d50b05 0x92233ec9330cfa) (w 0x18c258fc26903ce 0x8c31e4b218be6 0x2c9601188ee9647 0x2c9e17082df0b0d))) (q (q (w 0x2ca60f581e70aad 0x284258fc0a9163d 0x4fc10d4acf959e 0x2cb61ba851a9657) (w 0x12dc201c4031521 0x16041f98586965f 0x1bd400286e69663 0x2054002869c9667)) (q (w 0x1f7c0028756966b 0x2ce604c8710966f 0x2259dc0cf110e 0x1dec4fc4b3d91aa) (w 0x24b400281170232 0x2cf413782730ac6 0x16042da896a84df 0x9be1378b3d096e)))))) (q (q (q (q (q (w 0x1fb22a4c5490b01 0x2ce22dac7db05e6 0xbcc4b9477b814e 0x2ce60ac819c93f3) (w 0xaf2137c22d04dd 0x145c2dc81c50396 0x143af42bd92d6 0x2cf60e2800892d7)) (q (w 0x2259fc55b1015 0x1c0a565c47f1596 0x1fea5a0c09d014e 0x26c3844b438ab6) (w 0x13d459e8aca968b 0x16c428b42bd857a 0x1b42565c28f0b63 0x1a5a3c0df01c6))) (q (q (w 0x20044b54b49800a 0x2bc64088af092d7 0xaf42d78b3d0a2d 0x16c414a42bd9596) (w 0x211215ecb3d057a 0x21122d8c2db05ca 0x15fa565c2d905be 0x6425a5c48108fa)) (q (w 0x1ef20c8c0250036 0x29fa5a6c8371122 0x224253fc45f0b56 0x38439c499f933e) (w 0x4c44a54b4f8dee 0x150e2a183f89297 0x3122efc8510bbd 0x105c3174b51880e)))) (q (q (q (w 0x1dc612c877096a7 0x2d5620c84170c61 0x2d4a1ebc3d7132d 0x147c55449978832) (w 0x141c16a844e96a7 0x2ac456f4b5786ca 0x15c42244ab1892a 0x265e4cb85a28ae3)) (q (w 0x16925acc2eb13b5 0xc742744b5b8ad2 0x2d760b6819e89d3 0x113247ec04511f9) (w 0x12c0cf4b5f881a 0x2b86570833896c3 0x57c35b856f157d 0x159c338456f8b4e))) (q (q (w 0xd1a2b3c56f0ad2 0x16ea2b4c047060e 0x12ac2c0456f8146 0x16a4491828a8ce3) (w 0x29c40c28a109247 0x2d8e1c38518957f 0x276a5b2c6370a31 0x264a5b3c2890cd6)) (q (w 0x6940cf4b698366 0x16a426083f896d7 0x2dbe0ac895e96db 0x17925b8c77500f9) (w 0x1796067823d0076 0x17925b9c03b0341 0x34a2f2c8830b9e 0x8c42c148b99172))))) (q (q (q (q (w 0xd9c5af4b758a9a 0x29c20689e096bf 0x7fc0fe88d496ef 0x2dee1b08b2096f3) (w 0x116a5bec96312e9 0x26411d4b7f9186 0x28d625a8a349703 0x283650683e908bd)) (q (w 0xd1a5c1c3670a15 0x195a4a0c84d1282 0xcac15b4b859106 0x15ba5c3c5191216) (w 0x2524457456f813e 0x118c21989489713 0x153c31b4b8b88c2 0x2e1e1dd8b86971b))) (q (q (w 0x276a5c7c43108bd 0x19441ee4b9185e6 0x13dc34446518bee 0x29f2344c5190a36) (w 0x2e4e3448a7d86fe 0x8f411c80730c05 0x180e24e889880e7 0x2e5610d8aa70235)) (q (w 0x214442e4b97827e 0xa2c5cdc61b1733 0x2e7e09d8b94973b 0x2e8655381710339) (w 0x21d42a482e5072d 0x12e41728582872f 0x26ea5d1c4970aa2 0x10e409c49bb82aa)))) (q (q (q (w 0x10e62b685088273 0x2e960ff82050435 0x44a5d3c21d172d 0x4ec554411383e2) (w 0x2ea64a4845e83e3 0x5021e9c3d30a2d 0x2eae11684ab038a 0x2eb6421840d0ff5)) (q (w 0x225d7c1630011 0x6740044bb18342 0x2ed60d180089767 0x31a5dbc04b118d) (w 0x10342d34bb9803e 0x63c0c38a709777 0x2efe4778008977b 0x286c366835b0db5))) (q (q (w 0x2f064e380089437 0x160a5e1c3bf1651 0xd743ec42118422 0x2f16225844f081a) (w 0x58c5e3c1b9033d 0x6fc09d81a09793 0x2f3600281189797 0x145e7c1170435)) (q (w 0x2f4e179860c97a3 0x2f5653686691321 0x5761ad815d14d9 0x2f5e370840d0d9d) (w 0x225a541ca830e85 0x220c44b4b7d96fa 0x1f6404e870e97b3 0x2f7609e8aa897b7))))))) (q (q (q (q (q (q (w 0x5025efc4ab0b0d 0x2adc2c14be1962e 0x2f8e2a78582956f 0x2f3a5e8c6ab17a1) (w 0x156c3f34bcf8236 0x2f9e594858297cb 0x2fa607a80fd0d7d 0xbb61fc82ed07ed)) (q (w 0x2fae13582691405 0x2fb63f184db0fc9 0x1ce25f7c0050d15 0x19ba5f8c7410aba) (w 0x1f2443b4bf3800a 0x1fd25fac7ef0eb2 0x3025fbc837081a 0x169a5fcc27b031a))) (q (q (w 0x15342c04bfb8d72 0x2ffe34f89da97fb 0x27a2600c40f0e15 0x103c4ba4c0389e6) (w 0x29417c83fc980b 0xbe60bf8bcc814b 0x3745eccbd90cb9 0x22c444b4c05980a)) (q (w 0x2f644d54c07881e 0x4b409881d897b3 0x30262af882683b3 0x24ca605c0dd12fd) (w 0x38c3764c0d8d5e 0x3ec3724c0f81d2 0x143ad4c1181d2 0x2fce40c8bf29827)))) (q (q (q (w 0x305637783db0fd1 0x1eb2609c7f11825 0xf6c35e4c1787b6 0x113460a835d0dbe) (w 0x1b545a44c198896 0x1c041ed88429693 0x305e60b86ea9837 0x113c225840d1589)) (q (w 0x30642068c1a958b 0x2c2428c4ac5958a 0x54c3488402983b 0x307e115812d0292) (w 0x1b92008c0110121 0x1af2048c0e701f2 0x24604886c101c6 0x1faa456c22b1159))) (q (q (w 0x2e945544c2197da 0x1fac5f685a89847 0xbcc2c887bc984b 0x3141e0808a984f) (w 0x258442e43c1817e 0x157c3e04961881a 0x72c50d4c298f76 0x24b435541c98392)) (q (w 0x1e6c4b087d89857 0x275c206897292c3 0x2f12616cc130ef2 0x2b145eb87fd1442) (w 0x30544b04ac59832 0xf244f649618fd6 0x123c29d4bc58a62 0x15dc2494c158b02))))) (q (q (q (q (w 0x12445484c19879e 0x30542978c190796 0x126a248cbc51516 0x27b410c852f8796) (w 0x124624885390a66 0x2f163d780a70ff9 0x10fc438855d1075 0x2d7c36f4c15889e)) (q (w 0x306c1ed8a2110b6 0xc9421d4c198886 0x21e607f88789837 0x30be3d2855d0f59) (w 0x30c62ad855d1055 0x1012619c55f107d 0x156c36f4c358156 0xd7436e4c378dba))) (q (q (w 0x4b45ee4c398fce 0x24245878be097bb 0x30cc4164be1845a 0x11f42494c339862) (w 0xab41728a4c9877 0x5040f384030972 0x4f45574a4d845a 0x8ac0e88295025a)) (q (w 0x8ac0968b2e83a3 0x2f965f287e8965f 0x20e461ec55f1051 0x31062af87e6987f) (w 0x243c4c94c438fc2 0x27941db8a38988b 0x30244194c47858e 0x5040a482949893)))) (q (q (q (w 0xb1c43d4c4b8436 0x2906520879c90f7 0x1e72626c1171515 0x2a42627c7090136) (w 0x8344334c518956 0x274c55441d983b2 0x7b40a04c539212 0x315e1b3893698ab)) (q (w 0x31664bf885d0e21 0x4f609e81530929 0x20ea38ac71517dd 0x20425c1c6df1706) (w 0x4ac4944bef8aba 0x316e1838bce9253 0x1fea62ec9330fed 0x20d262fc7f30aba))) (q (q (w 0xb8c0094c618aba 0x1fea031c06300d2 0x210c38f883f00ea 0x9c447442e38f5a) (w 0x55e0ab8b0691d3 0x2bca4f1c2af13c5 0x12dc5d54af39022 0x2cbe1378b2e960f)) (q (w 0xf1a480cad31201 0x11d42df43c7855e 0xece1d98ae288eb 0x28d2213c111084d) (w 0x11dc27445bf855a 0x4e623b813889d3 0x1a2223bc22d0921 0x4cc5c944918266)))))) (q (q (q (q (q (w 0x100e11684028d13 0x17c24e9c90913a5 0x2b4c1e94a3581be 0xb7e16f83c687a7) (w 0x2e1a1e3c253133d 0x734344499f95a6 0x2e607a80b8839b 0xcda06ec0dd180d)) (q (w 0xab41c840f586ba 0x1a260c28bcc8723 0x2b8e36380f90dd5 0x1b5a0e7c1cf1529) (w 0x201254ac6df0aba 0x2743904b8789b6 0x1b3c06f86f09727 0x37c35f4bab8e62))) (q (q (w 0x301e2ad88088d7f 0x1c8206cc0d90dc9 0x1c6a631c74301ae 0x26b2632c73d01ae) (w 0x25fa131c26304c2 0x9b457a4c6781ae 0x36406b86be98d3 0x30ac0028c4c8d7f)) (q (w 0x24242b18261183e 0x100a60fc187045a 0x1602201c12d02a6 0x8b40ff820d160e) (w 0x127e26d849e83ff 0x2bca583c13f15bd 0x2e5c004449f893e 0x24065678900989b)))) (q (q (q (w 0x2c542348227052d 0x6dc0de8b0708f6 0x31ae206844a959f 0x20ba4ffc1c313fd) (w 0x127c59a4c6d8aba 0x6940de81b704da 0x31a224fc29b052e 0xa6c14b81bd036e)) (q (w 0xa6455389c8966b 0x24024e4cacf027e 0x71446a892b151e 0x24040a78ba09257) (w 0x24ac138814f9422 0x165400481c511aa 0x319437d492b8b22 0x318e6318700951f))) (q (q (w 0x30ca632c0450335 0x128443b4c698b2a 0x164c3f948778946 0x31c61d8841518df) (w 0x1bdc36b8a611005 0x22530c0ff0206 0xa5c1368af395e6 0x1e94638871714c2)) (q (w 0x31ce0d284db0aba 0x1bdc1b1800b0c99 0x1d8c00481c30dae 0x2e2f0880f0f9a) (w 0x1c5c530849f0011 0x24dc2b5856d0016 0x1ae435a890f0a12 0x209c26d81a518e6))))) (q (q (q (q (w 0x10343f9400b8aba 0x1c5c08185931006 0xd8e26d8c711266 0x1e9437b8c670e71) (w 0x10fc401449f8e2e 0x3fc08188550dae 0x1adc44188a5093e 0x35412583630d72)) (q (w 0x209c005829b052a 0x31a42ae882f0f4a 0x1574414400b9866 0x2bca005c00b06c7) (w 0x10fe00582270aba 0x127e638889f1331 0x159425289970245 0x243c46485071126))) (q (q (w 0x6ac0d886670cc6 0x3fc36b8871182a 0x215424f871714c2 0x203c3e687631006) (w 0x1e2a0d5c0d50aba 0x95c63886b90bca 0x40c38b8739120e 0x15743d280d50356)) (q (w 0x3bc24f41ab89b6 0x127e37b880310aa 0x14ec2ac83bd14fd 0x1a8c2e881e1072a) (w 0x127c2c987f3082a 0x1ae435785cf116a 0x2bc4138871718e2 0x209c26d81ab0532)))) (q (q (w 0x10fc2ae882f0f4a 0x89c6198c6908da 0x2e1b1800b0456 0x1c7c1d885931635) (w 0xef659a80088357 0x2d7c21fc5930ff5 0x210c06a81031016 0x8ac57a88790dbe)) (w 0x49f844e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073931),(3,9664806928),(4,174),(5,76171477301774766810079353),(6,75264524660127665212891353),(7,1384586),(8,46528334626506628647488815721619783686),(11,240188176272918691969226989599),(12,827043686533867342118183862342),(30,1139547609419415733),(40,72846340947973834312122568),(49,6494010606653822582924),(50,132506990280785),(55,101167016583337),(57,6368958896100940945220405467365416),(58,940939013525403965817992208413),(60,15532527832722422530067),(61,69289822828910869351608530264234631194),(62,1085492869623087313),(66,58654213782778251633642296189116481565),(67,136905506881717),(70,212523165492200682788326650029407069528578917757329434),(72,9664471073),(74,1026942225236975816),(82,12765628834200420605963),(91,29319845686888028321480733),(92,4612122915974116999197),(101,74962256293719262833090758),(108,85771570913304),(110,3579078221848289452046),(122,12322861933837510909966),(135,161630893957126),(137,34458075581661781965504552),(138,194621209362531),(139,1368202),(140,1400970),(141,1466506),(142,1859722),(145,14905419600110310195234),(146,9298280542513307254996),(147,1417354),(148,1482890),(155,16242262243),(156,307042983687456028022492430370),(158,127008761061545),(160,1035929081311772840),(165,1053944579802652841),(166,13423141001),(167,5111781311226121239389141825085612),(171,1908873),(174,34155991763780352463994912),(175,37783211921949166198521888),(176,309514329630174497402702397472),(181,1058448728514674830),(183,1053944579064430763),(184,1053944578930204810),(187,7383693401798483610300883088785451),(188,9187505493132019638479),(189,1860030631871299598),(200,584376614251204040031361687691),(213,940909392223525366024408760379),(218,277328793864097631546246447120),(228,7600927850414807457873),(230,1121528812594897041),(231,106114214789265),(232,1090003616478535849),(235,7084382987553988771984),(236,75264672256576809394880656),(237,1080969475564880016),(238,874060931337305936670510252112),(242,1378164161628233746),(246,133053390684339),(248,8929061902373264679081),(249,623997044324487282064988283088),(251,11806208973588706623517),(253,1085495067505270953),(255,9187564022333110132913),(264,9187568541327712297144),(273,4237577169922119083631047376055497164277121058),(281,1121502422705234089),(287,133055538471123),(305,8929093430319905046642),(311,139104932995265),(318,1135012671898730652),(319,1121502422638133421),(339,5050916748228279694518374927654944),(340,14794739153262386675778),(350,139104396050625),(351,1468229558448218118),(353,1121523315976560841),(360,9298244509318174679241),(363,8892393620597372199057),(366,5111783787408652626005325860470984),(367,1135044011537080521),(369,63145348291008883589427106915930046584),(374,57491443542417847953778846112267059206),(378,2974049),(379,111225787599529900205940815),(380,1026919682966642856),(381,262473514573395310948597170186),(382,1630361895557636173),(395,1504253408134668358),(397,309514329630138468605683433504),(433,131956831363184),(438,16980525283),(446,1026944424327389329),(455,1080987069898670224),(456,1008923428546789520),(459,76473745663680668939780273),(461,1522279351851835410),(467,34155991763778151360233489),(470,109411771653769707727052827),(471,8855486620551492485288),(472,14020088505352482938909),(473,8855450582408893153424),(478,9150454356453828567160),(480,6936786507619185672332),(483,37782916774043986778587184),(489,76171514199765411257778348),(491,12987052816778052313120),(501,15369625702),(503,3579082725447983947790),(505,1135041812513890484),(509,24181431311140196295327758),(513,9298280542510689689769),(530,100953275877079429279244362),(531,30225285546889652440727562),(532,869297544769167533),(533,1026942225773822109),(536,1139536065151606984),(539,1139536064882999453),(540,13577348635934797013040),(542,1135030266232520860),(543,136355750281306),(544,1135028616763613340),(546,34156139337730741036646417),(547,1085473625417687185),(552,2535581007247682056356713288040480),(554,2434178864865468816020628893401122),(558,1441253589946695712),(562,1121515068766748853),(564,8523422688884410425519),(566,15705358563),(567,1062978720112394410),(568,68010231737543660301041803),(569,3579064710499651502097),(570,297137347494716228791800496162),(571,136905507004609),(582,1049465722005815506),(584,9187564032779745624237),(587,139104932921525),(591,58491143595848127479081017336161828977),(595,8966153550553823977646),(596,13282196222757367775272),(604,1080992019110232232),(605,1117020816129196200),(606,1117024664621220008),(616,130305752514731),(623,1121529913650503881),(624,9335174029561080512725),(626,13577366650333038239821),(627,1103507267192979656),(628,307042076882487431396084695084),(629,8855450584058294812829),(637,13892722831),(638,1135039063399415980),(639,1080994218401956012),(640,1135037413930541228),(641,1135039063399211180),(654,9335174032309725266120),(662,16617053857906804223007045228454756369),(663,127008761389222),(673,27808651491857247890653210),(674,1085492869623152800),(675,9298244509318241714379),(676,1139547611231748280),(682,1117027414004367540),(683,1135041812513849524),(688,213863065600102),(691,37783396411922745173442592),(692,986402681496150155),(695,117570471193471488694116358),(696,7708187196958688130282974519984208),(697,1020099166546597742856454406176),(728,133606300934345),(729,1139547611097038878),(730,8265123242997524987979),(731,1080992019110232231),(733,14351864145614343323654),(734,1860046026913169450),(735,9187564041576979701936),(736,1117024664621359281),(737,139104932790453),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,3023169),(742,1026944424058912928),(743,3547451),(744,12765561280206010277917),(745,3318025),(746,3318029),(747,3350797),(748,3481873),(749,1121529362753642697),(750,936862535503929483),(751,2351385),(752,3547417),(753,3416349),(755,3023135),(759,1292568830941724704),(760,238046415151118),(761,123616834470152191827386402),(762,14794739135668052885538),(763,14499591248083033849922),(764,215512333041766),(765,222109402808422),(766,309517654212968340240143351840),(768,1135041812513849533),(769,127008761045097),(770,1058460275534569670),(771,113808983597131),(772,34156139261156903793066016),(774,23879015370781403396653070),(775,3383611),(776,3416379),(777,2842939),(778,3121467),(779,3350845),(780,1130563),(785,3547457),(786,3187015),(787,1292566082363932698),(788,224308426063974),(789,14647165200672710262850),(790,3219811),(791,14942313105852063088706),(792,15052993570294320398402),(793,3219787),(794,1950108670390173727),(795,1085492868750647503),(796,37783211944482009621430304),(797,136902151209120),(798,1130526),(799,3023183),(801,3481935),(802,3514703),(804,3187027),(806,15436169318),(807,297140974714950986839901093940),(808,297135835857880420980431011864),(810,14020088509201847386163),(811,10551893412126692425745),(813,3514715),(815,16241475698),(820,3023201),(821,2842945),(823,16107257968),(824,1121530463808970936),(825,623997044361353740367232049351),(826,3383655),(828,5111781311226121239412233716981960),(829,1121529913046401237),(830,37783101309053563100954672),(831,3416427),(832,3481963),(836,1067478468093370536),(837,10470113308),(839,940931148534689183821508083744),(840,133603213639846),(841,16644128888),(844,309519165923712737481087778833),(845,132505044336841),(846,15704604778),(847,2842959),(848,4464548965583463874585),(849,11585118278274758623261),(850,13614106986401413406737),(851,3449209),(852,136905573990579),(853,1026919683100868776),(854,11806208973589243494429),(856,1878069771338743868),(857,123615100291544634567647238),(861,1504311682318065678),(863,85771570913311),(865,1085489020191482032),(866,114859759342597481028821024),(883,1130520),(898,72845935029523422786298017),(899,37781330205425513064038426),(906,810742502202245148),(914,1026944424931295389),(915,981843547941068830),(930,8412728726288929980573),(931,29319808829428677921341469),(933,12483379258),(935,12886032448),(937,11806208973589042167833),(939,13825556558),(941,14630862938),(943,15033516128),(944,116561924391050),(946,8634058125577939419334),(948,9298244509318241714380),(950,34155991687204313848217632),(952,123617277192009961460531234),(954,9187573055923462873301),(956,1135006073687965820),(957,981870484633411611),(961,1085463728873414798),(962,1085463729074946190),(963,932356186829086859),(964,8633913992245169733770),(966,1085463728604979342),(970,1085496716772638891),(1058,133605361385670),(1059,1589821252104241226),(1060,12322934001327489499206),(1061,125359158403281),(1062,113813011112078),(1063,34156139261164601313984526),(1064,3383583),(1065,2629919),(1067,8486515700934635012296),(1068,1292568831210160160),(1069,1117024664016519257),(1070,1288079525166710815),(1071,86447346669393527331102785),(1072,932357836364963985),(1073,29319845736440270149992480),(1074,8264979067335235330075),(1075,136902151209136),(1076,12986944725439260139551),(1077,8486484160886587252763),(1078,2892063),(1079,194065950040078),(1080,8855473062466563088465),(1081,1080943081916342302),(1082,1139547611231617208),(1083,18777475348516194467834805788690710562),(1084,106114483200145),(1085,8523422702080093708430),(1086,103915594293390),(1087,1026937277300465809),(1088,8412670174545636294795),(1089,3547423),(1090,12987016787981636935697),(1091,10551947470165694996494),(1092,123158188392481),(1093,981898531575742554),(1094,1058470721632542810),(1095,869295895300276381),(1096,11806479192865622130736),(1098,132506722082992),(1099,10551947455322220896270),(1100,127558852821167),(1101,8338793078423387160640),(1102,2398346971950310744078),(1103,3121505),(1104,1085491219751624864),(1105,76171514204269013838307544),(1106,3514721),(1107,127008761258150),(1108,1445708812874547232),(1109,1085496714558021774),(1110,132504104542368),(1111,1085491219751575712),(1112,1292586425543950368),(1113,3121473),(1114,3383643),(1115,2892123),(1116,173175161962510),(1117,3121499),(1118,16912564348),(1119,127007553347786),(1120,1085494516742742186),(1121,1026944424327389391),(1122,792729753295634571),(1123,96218677321870),(1124,3416445),(1125,9335174030110500782264),(1126,14315123807345938333762),(1127,29319845722916825407553568),(1128,9150670557827942441133),(1129,136355683762240),(1130,1085473625686343855),(1131,3383631),(1132,3579082724901046706193),(1133,29319698112943135964528654),(1134,3416411),(1135,10551947470165627838481),(1136,9298280537558256320614),(1137,1139547611231748312),(1138,2744607),(1139,24181431293125797785845777),(1140,1085473624679514269),(1141,127558852591791),(1142,8265082710607321956496),(1143,127005338452110),(1144,4612172457219889520669),(1145,1134992872366907451),(1146,8486340029205837258813),(1147,8929061886975671803965),(1148,70730204160228680669446282),(1149,2398328957551801262094),(1150,842269899086766219),(1151,932347939015483531),(1152,623996742093032377854448730280),(1153,16443195571),(1154,106114617516174),(1155,1035930179346415643),(1156,16711983288),(1157,132505715417264),(1158,72543814295617704243101838),(1159,3481969),(1160,1135030266030686301),(1161,1080987070167130256),(1162,3383659),(1163,11745214602),(1164,127008761307302),(1165,9298010295746184970396),(1166,1135037413930401964),(1167,1855518784631537696),(1168,123709555318944),(1169,7708108003858232444792497196466208),(1170,9187573055923462799573),(1171,1040456872476901575),(1172,623994624701744423106663227548),(1173,76171477315289413982888120),(1174,15369437304),(1175,34458075586179676921987090),(1176,1085491220020134095),(1177,14020088508102268911676),(1178,136905573990505),(1179,13577366650333239574576),(1180,127007486197902),(1181,1026937277166223559),(1182,1026944424931451080),(1183,7084252354570109820987),(1184,72543814313632103021019278),(1185,8855301946026721869968),(1186,74962293209726508034818248),(1187,125359426838732),(1188,1121521666642092236),(1189,136352328261805),(1190,936862535705018507),(1191,41875732786451682386022610691887317136),(1192,75264635363109006095352008),(1193,1058442130840731787),(1194,106115020226720),(1195,13577312604388663763017),(1196,2810221966267267623222123037917913611664670876),(1197,136905573990569),(1198,1085473625619234989),(1199,869290946759630990),(1200,5111781304273764560729577886056479),(1201,2842911),(1202,1013430876196315281),(1203,11806479192865420607517),(1204,127558852665510),(1205,1008905284121591904),(1206,34155733486843123370377230),(1207,13356005721448725102666),(1208,1121528813870252208),(1209,3394610777814538125343),(1210,104576031414278396255133725),(1211,76171219020335037466517712),(1212,3579064711049474465818),(1213,29319698112917294823981070),(1214,309519165813032273038830600224),(1215,1288061931168718877),(1216,12765709902292852490266),(1217,114363102093451),(1218,1562802403186245664),(1219,1121528813870399654),(1220,1121517817747382456),(1221,1121528814205796553),(1222,184170345390094),(1223,1589839395187032124),(1224,13577312604388730871887),(1225,13577312602188029493265),(1226,133055538405577),(1228,12987070831177165439005),(1229,126455716888743),(1230,37782916796570231252451357),(1231,1085489020795486384),(1232,12322934001327489499150),(1233,9187577559523492823249),(1234,15975443353523779272733),(1235,8929021365024385925136),(1236,1094501717541298383),(1237,104576695564619044209549341),(1238,1089970077414260850),(1239,34156139369260888311283782),(1240,1035946675645563080),(1241,29319808829436924258418719),(1242,136904768684201),(1243,75264635363109006095425736),(1244,136904298954960),(1245,127008761127081),(1246,136904701657257),(1247,1562802403186180128),(1248,130307229155533),(1249,8929093425371431690354),(1250,1121523315976634537),(1251,8412584591307698479279),(1252,614090803668842158225796489376),(1253,1121530463808970968),(1254,66498742345067554189582476),(1255,1855536378965262368),(1256,9298280542513911234761),(1257,623997044361407791257462669479),(1258,114857140314817161924935740),(1259,837768498281513018),(1260,136904701575337),(1261,12765561280205473407007),(1262,136903292166328),(1263,9187514500330804592840),(1264,3579082725447983947802),(1265,9298244509318174744777),(1266,127008090243279),(1267,4612203982417885093917),(1268,1121528814205984976),(1269,1562793056464879630),(1270,136905573990593),(1271,1139547610493419733),(1272,123708816728209),(1273,8412526042313250930856),(1274,96768768688283),(1275,1441249191900184608),(1276,32342160285471893740584991),(1277,24181431311140196295327761),(1278,34155069322960886986653713),(1279,869290946088542269),(1280,34155069322960336895287313),(1281,98967590600734),(1282,106113609998385),(1283,4612208486017445355549),(1284,1661872248267030542),(1285,136904500256972),(1286,9187564041576979857568),(1287,864790096045736000),(1288,9298244509318241452204),(1289,1094503917638443174),(1290,101716571013289),(1291,1103508916796039375),(1292,2398346976348357255194),(1293,1080977169931051089),(1294,34156139369251542462447686),(1295,1121502421899878560),(1296,1117012560865607769),(1297,9335174030111171870889),(1298,2535581007851665260734022372622370),(1299,1878069771875745852),(1300,13577366650333239771216),(1301,127558852821177),(1302,11806479192865622065184),(1303,1121528813870399704),(1304,11806353092076122865689),(1305,1932097572630626384),(1306,1950075682759516174),(1307,12766119727110164136007),(1308,1089990971088339142),(1309,132506655146185),(1310,1089998118048170185),(1311,136904701657289),(1312,8265123232005697019962),(1313,623997044361412295409798979800),(1314,9187577558973266985127),(1315,9335174027362191507637),(1316,132506990485680),(1317,12322906976431257542726),(1318,5111783787408652625986082460516520),(1319,12322906976431257542670),(1320,1288072926284996625),(1321,11806479192865622130720),(1322,12986944725439192760337),(1323,1121528813870399705),(1324,76170628652458287555674268),(1325,851283146326794409),(1326,1053911039865626654),(1327,136904298832075),(1329,96216999387166),(1330,127558852501670),(1331,1085466478122491934),(1332,9335151509361906786461),(1333,828760199850746027),(1334,12987016787981905813536),(1335,1139516821147680944),(1336,1121528814205984944),(1337,12765628834750780792858),(1338,136905372663977),(1339,1121528812326559913),(1340,132503232192542),(1341,8892357587952868196564),(1342,1085492868750647441),(1344,131957033476281),(1345,1135026959375114270),(1346,119860392050843),(1347,1013423729169260689),(1348,9298280541963685331113),(1349,136902151127206),(1350,1117024664621293736),(1351,131951865233441),(1352,136904768684225),(1353,66526963769374),(1354,136354878062608),(1355,106114617516192),(1356,70428415436174596618125454),(1357,1080981022584717456),(1358,72543851202621599353782416),(1359,9298212923638247186507),(1360,134702523916454),(1361,1049465171511754958),(1362,1139516820946280621),(1363,96768768655499),(1364,1089973376754548902),(1365,15771516958),(1366,15771574302),(1367,1089975026021990566),(1368,74962256293718159898493070),(1369,1080994218401956011),(1370,37783211921949165929889821),(1371,75264044959197960802336949),(1372,564568667813847565138505597096),(1373,18112759891526742782501747786997104674),(1374,1026919682899542184),(1375,623997044324487282614945054891),(1376,139101174407344),(1377,76472970675214403706912936),(1378,871585959134110393705056444448),(1379,8744810635517526139046),(1380,106115490029744),(1381,133605361328329),(1382,9187577552375861838017),(1383,74962256293700018090926240),(1384,37782916841612276182507549),(1385,16175112368),(1386,15385147569556775731260),(1387,309519165923789313519502458912),(1388,9187577558970179903655),(1389,96768768565387),(1390,16242204843),(1391,9150666051479267508390),(1392,100953829121771254420463630),(1393,837748702038147105),(1394,16443146389),(1395,1121523863249158325),(1396,8265069165717538734161),(1397,113811198697502),(1398,8412526041763293757582),(1399,8412584591307564245134),(1400,1035926881885814886),(1402,1116991675178483832),(1403,869296444787777656),(1404,16309338339),(1405,13355924648408021327914),(1406,9298244509318241714317),(1407,9298023757610624966720),(1408,7600851288121161154703),(1409,927838292006977680),(1410,1058442681200779430),(1411,9150666051479267565736),(1412,1085482423054246044),(1413,62871780364736984255660168),(1414,68915893012529460567990439),(1415,1121528811319943341),(1416,1026944424931434653),(1417,68916372645885927302226058),(1418,124806650757288),(1419,1026923531391565992),(1420,1026919682631073959),(1421,9150566931049000927325),(1422,41875732793879927379801613684080050376),(1423,842272647530389643),(1424,18777373889419200718953653516160606242),(1425,10403045406),(1426,1040427732599791755),(1427,136903225057464),(1428,1135041810500378803),(1429,127005942497455),(1430,1085495068646301872),(1431,1121529364297031849),(1432,9298280542513306992820),(1433,98967590600728),(1435,927840490828922958),(1436,96768768655403),(1437,86446239585456102966550542),(1438,16174817457),(1439,136354475171936),(1440,85768014356507),(1441,136354072518746),(1442,6862891406993494630427),(1443,1008885483583037465),(1444,810742502202146832),(1445,16711983320),(1446,792357796103220073476047437872),(1447,126450682830881),(1448,6936696433977169379421),(1449,837770697841623155),(1450,123315045737123898500644930),(1451,111234162421339913628229664),(1452,12766061180315008196639),(1453,14020088512500382269497),(1454,1058442681200525451),(1455,106390084321065885076029457),(1456,932341891634380939),(1457,1085497267669303441),(1458,8892393618398617657520),(1459,1866207010990629628061817726304287),(1460,13577312602188029632529),(1461,96218677100593),(1462,7708172341677700124820318760296474),(1463,869290945081884715),(1464,75264598474125008059506897),(1465,96768768655375),(1466,1121529912375124149),(1467,37782510941179011878092831),(1468,1085473625216540847),(1469,153824247165813226898073070772647151149090),(1470,264946977058585738679398146062),(1471,8412728728488490205391),(1472,11584825526706189361181),(1473,911198831169941729039459557424),(1474,15975236169797300600849),(1475,8634085101539662078048),(1476,75264524628598617919791264),(1477,9187505493131415257245),(1478,76473745672688417816322255),(1479,9335079445721628868768),(1480,104576031414278396255363103),(1481,9297861642867312123931),(1482,101166882349222),(1483,127005942481071),(1484,1860036677842763807),(1485,1445705512124678175),(1486,27505460743210812423012383),(1487,101166882349225),(1488,8633913992795529773222),(1489,76473745650164369412497576),(1490,12685058214),(1491,127005405601849),(1492,9187505493132220924064),(1493,119856431841313),(1494,9298276025712023183453),(1495,12550774955),(1496,11812520078),(1497,11812552870),(1498,11409866894),(1499,932341341543014539),(1500,66497856824778177679360139),(1501,14020088509750865256508),(1502,1121528813870096557),(1503,15503540366),(1504,1026926829993615537),(1505,1135041811104358579),(1506,9298140900131283918875),(1507,788225053955334286),(1508,842269349196734606),(1509,96218610016398),(1510,1026919682631098536),(1511,1507466),(1512,1026921882191233192),(1513,264946674384368444856428871694),(1514,34156139369260889183739936),(1515,9298140877039728304144),(1516,309517351944682983435171766286),(1517,8043708243427744768027),(1518,1089998115900424361),(1519,1121528813870317752),(1520,75264524637588223847415976),(1521,1139547609419653304),(1522,136355683876942),(1523,76171514087164425658630323),(1524,702640713217089569),(1525,851283145185796126),(1526,8855491110951476633678),(1527,15436914809),(1528,16644882462),(1529,1080962878159519856),(1530,539769061058762446553242501160),(1531,9298212975316300472413),(1532,41875144472763757057525538908229812372),(1533,1945623766286172220),(1534,1121529913448792245),(1535,12359732910583863271455),(1536,7084252339178893434944),(1537,9335174030110903369933),(1538,32342344752912628957028366),(1539,133055940337760),(1540,128658296430698),(1541,1288082823701585949),(1542,15200680128819680215100),(1543,105559626096671),(1544,6510092321),(1545,981883686357368922),(1547,1116994968679555130),(1548,58491143595847221706868827276099977241),(1549,9298167940976811344081),(1550,8892393606851329269916),(1551,9298280515572386455729),(1552,9298240005716868702286),(1553,1089975026156241062),(1554,940910601039015841510602686524),(1555,8965982360984378499136),(1556,133056343572544),(1557,6789212565475876470904),(1558,41875103893086548683103082899711459359),(1559,136354878406714),(1560,16242229369),(1561,16644980966),(1562,8117553796212875042955),(1563,136355683368976),(1564,8929151952371149709393),(1565,127008962789574),(1566,131956831314032),(1567,133057014972528),(1568,133054732230734),(1569,133056343687246),(1570,15680241426590918377489),(1571,9039994594235728462031),(1572,133056612319338),(1573,8486371572000918749358),(1574,15503655088),(1575,8043618171433854951451),(1576,1121528813870317761),(1577,623997044361407791257596919988),(1578,73148498426729669305155752),(1579,111225787599529899735777297),(1580,10552519480646496944159),(1581,120410416439480),(1582,940906973449409311594649436220),(1583,136354878668890),(1584,136355146186855),(1585,138548935098401),(1586,6494042137350181625995),(1587,1288061931101593625),(1588,16644882619),(1589,12987070831177367224352),(1590,138553901154425),(1591,133606098649178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12960cf81590479 0x1c7c37f8c670e81 0x6ac35c88830f5a 0x1eb441d883509b6) (w 0x229460c41ab9086 0x24dc22286950b26 0xd9c42184db034a 0x10fa222c83b0dbe)) (q (w 0x2bd22acc933081a 0xa54138826d173e 0x202c37f8793088a 0xef406a810301fe) (w 0xfdc1d5862e877b 0x103405382f10b46 0x9543fd896f0246 0x15642c981b1090a))) (q (q (w 0x23245c189570a0e 0xd9c45a8915121e 0x1d0433086670cc6 0x1dcc081849f1016) (w 0x20d426d881f0faa 0x1b7c0b988431076 0x89c1158af510f2 0xa6457b80088363)) (q (w 0x8ac57a82710362 0x20d40d583bd044e 0x30cc005882d0f5a 0x6541a3400b98d2) (w 0x1644619419588de 0x4b40f8400b8016 0x9c40db82948357 0x2d7c2cb87fa8363)))) (q (q (q (w 0x40c07f880b0dbe 0x4f45cb41f181aa 0x4dc0048b070456 0x2f72138c00b0b32) (w 0x1ec2f442f18456 0x25fc20a809d00f7 0x2ab444687ab0e3a 0x21021dec1370ab6)) (q (w 0xa4c55483bd0ab6 0x13542cb819d08d2 0x4fc583847b026e 0x9c417880d50012) (w 0x95c5c042718016 0x14e40de8ade877b 0x111609f821b172e 0x2c1c24fcaa70239))) (q (q (w 0x4fc222822b0526 0x9c600582710012 0x67412281811235 0x4fc567829b0532) (w 0x91600582710012 0x9c611581bd172d 0x19840ae88d715c1 0x301c5628a1b12c2)) (q (w 0x156650d89b28a73 0x1ea4403885b0fee 0x31c2038aad0a72 0x80402580230036) (w 0x40c10d8aa9023a 0xa4c14881c301aa 0x67401d81a5159e 0x13542cc859711de))))) (q (q (q (q (w 0x9c45838245026e 0x806004800b027e 0x11144e48293093d 0x804122c46b0b2a) (w 0x2409f8271160e 0xa463c982018016 0x232433081f105c5 0x17a4428861111ba)) (q (w 0x2b3c06a8741110e 0x6743d687fb0076 0x2b742cc859711de 0x2b7c41d8843026e) (w 0xa441008271027e 0x9c456f82450016 0x2e0058291027e 0xada0f8c227111d))) (q (q (w 0x165c20e841f13c6 0x4b411589288403 0x8ae11581aa848b 0x53c4688217158d) (w 0x30cc2c885951256 0x53e0058009038a 0x674148caa70231 0x53c171c13f0527)) (q (w 0x2e0058009038a 0x1b02037c06f0281 0x1afc06c870301d6 0x2c2c48c3281b3) (w 0x200c2ae880a81d7 0xd8e1b1883a829f 0x103c53688b714e5 0x25fc38b4445813a)))) (q (q (q (w 0x8ac583449f8e72 0x242c4858f026e 0x135600580eb0b16 0x2b044f98aa7024d) (w 0x11f400481c5027e 0x13542c482bd03a2 0x2f32005c00b01d6 0x79c4e340eb82c6)) (q (w 0x74609f821b172e 0x13565af886d110d 0x2d7229cc13b154d 0x60c031456d808a) (w 0x30443954063833e 0xcc0854183981e 0x1baa035c06b00ce 0x140a2f2c79701f6))) (q (q (w 0x67c23783470316 0x140e0b683090096 0x94c350840d18dd 0x157441787bb0dee) (w 0x31a4619800b185e 0x1afe2ae87ba8d2b 0xfe41fb83ab05f5 0x1c7e60087b485f7)) (q (w 0x1a5634a85891861 0x1e2e3d980e90e5d 0x1e4a252c5cf0949 0x220c42f48558d2a) (w 0x278242dc44b0cda 0x1d0405389730c0e 0x21da303c7fb0f5a 0xa2c286824f049a)))))) (q (q (q (q (q (w 0x1624421486d921e 0x12c303840d10ef 0x1fec6198c6910aa 0xd6c4f0488d8d2a) (w 0x186c43685ec911f 0x1d4c590486d90a2 0x186c43686ff07b2 0x207c3ea877310a2)) (q (w 0x217c3f4835b105a 0xd6c00587c312f2 0x29c44784090816 0x1eb43a0888d0fd2) (w 0x1a543fd883b18d2 0x1a543498c330b26 0x1a7e34f8a4a90bf 0x217c446c0e90e81))) (q (q (w 0x217e00586950f86 0x1e0a2eec02d0bb9 0x5a40044893808a 0x246e2ae87f291a3) (w 0x1034494c2530acd 0x14e60e085389257 0xaac15983231289 0x672191c7650686)) (q (w 0xd0a3b2c1c10276 0x9d42dc43438c6e 0xc2e19f830a928b 0x2fa438580f30d91) (w 0x1cdc07487b881e7 0x15a61bc8568867f 0x1d04074804b0c0d 0x195c44986de8c0f)))) (q (q (q (w 0x19742a1888302b2 0x150e0538a7305e6 0x1fa42a185911069 0x3a43fd840d0c0e) (w 0x162442182530e82 0x1a5400587c30f5a 0x30cc2ca859310be 0x150e34a869310aa)) (q (w 0x3aa303c0e10ddd 0x3ae0d081a302a2 0x2a4454584410b6d 0x9c1a448558206) (w 0x265e0d28aa692c3 0x231657788c50009 0x2d2a4d9c54b136d 0x11f42a349c987ca))) (q (q (w 0x31c08346798cf2 0x11f423f851494c3 0x2b16280851894ff 0x1c3c3cd84150761) (w 0x30ec0654acf8fb2 0x2b7608e89188197 0x2fb45674ae1822e 0x2bce34c879c959f)) (q (w 0x2bd63c480290809 0x2ce257bc9bb17b9 0x5642de4b21834a 0xd161ff83448b7b) (w 0x1a621ffcb1d12a1 0x3dc37d4b1d86be 0x3c56f4b358db6 0x6cc33e400f822e))))) (q (q (q (q (w 0x2b5656a861c8cfb 0x211259cc25d1265 0x14f40af4927924e 0x2d762c3857f043a) (w 0x1eba1a2c345079d 0x1c243d387a91672 0x24941cf89de9673 0xefc29d4b8187ca)) (q (w 0x27944db4b83876a 0xf945a583b5077e 0x2f7616c83ce973f 0x19f25f4ca05126d) (w 0x206415b467d84ba 0x172e2e582869803 0x1c22603c19f0011 0x29ca60ac6eb01da))) (q (q (w 0x1e6c3d3869f8d3e 0x29cc3fe4c198f3a 0xf3a618c8370fd6 0xb8416c857f0a62) (w 0x319e48b80089877 0x77a5c9cb930ff9 0x183c48f4c6f8312 0x31743fa491f847a)) (q (w 0x237461883f718bb 0x2b1c28c4c719192 0x192c0a185f498e7 0x28b4362817508f2) (w 0xa242d383ab0736 0x17d626d8ad08b4f 0x1ed43de87b30f8a 0x1c62325c7bf0e16)))) (q (q (q (w 0x95c387871114e6 0x17a430888dd047a 0x1cf2568c77b18b2 0x1cbc39d87030bea) (w 0x1dc2d34c758e62 0x8f4638823b0222 0x186c464861111e6 0x22088c5e910a2)) (q (w 0x27e43ad45a7954e 0x164431e869d0eae 0x1abc347872a8d3b 0x197445a800b0c46) (w 0x1d045a08a7304ae 0x1cc4397873b0e06 0x23cc491468f8b22 0x214430d85e91192))) (q (q (w 0x12ec46081068eaf 0x56400485391126 0x1a742c8868f15a2 0x27b408348c181aa) (w 0x1429881cd1247 0x7cc04384b71362 0x162453f89771702 0x1ff2638c4570b22)) (q (w 0x1d0c41b87eb13f2 0x25dc63888c118ef 0x1624220859114fe 0x101c06a869d08ae) (w 0x31c60888c589183 0x1dec2c4851f080e 0x215263cc59118ea 0x2c23b89ed0a66))))))) (q (q (q (q (q (q (w 0x16442c48c790c96 0x101c4608c7701aa 0x11de06a85890b22 0x3542ca80cd0e51) (w 0x26c4ba865d1106 0x1e743cd87a70e12 0x164420384770e52 0x257c00444778b2a)) (q (w 0x192c56783390076 0x4440ac88c90c86 0x316456885e90bda 0x44663b8c750ef6) (w 0x1be437785f50de1 0x14ce63a80d7151e 0x1e74384809b1831 0x292c3d945f58e52))) (q (q (w 0x71451687b50f7a 0x674321861b034a 0x17b44288159027e 0x1a3c62c8ad10012) (w 0x16442ca834d0bea 0x2e4c47386e08d1f 0x36434787430fd6 0x17d42c483871702)) (q (w 0x1a3e2c88595069a 0x1c3c388869f0e31 0x318c63a877b0a66 0x17d4347838d0222) (w 0xed44d883cf0572 0x118c4908a59069a 0x147c203844108ee 0x4462ca85910b12)))) (q (q (q (w 0x1cf43608b1d0e55 0x205223bc72f0e76 0x17d63f887df13f2 0x1b821fbc0a707ed) (w 0x1a3e06a810113fa 0xcdc38cc03f0dc1 0x1a3c231834d06fa 0x29c1fc86590c86)) (q (w 0x1fac3fe883d05e6 0x1a3e4128743106e 0x21563f4855d0fc1 0x230642e896307ed) (w 0xf3c1ca8bf118be 0x1c9416d84b5095a 0x35422b8a7f12ee 0x27ac53944ad880e))) (q (q (w 0x1b5405382f3007e 0x1fc43ef8737102a 0x24861a6807d070e 0x101c49084ad08c5) (w 0x2c743dc44ad885e 0x30043ef88150daa 0x8941e349218e8a 0x1fa43d986ef0366)) (q (w 0x257e5f687e50d9a 0x20d441882530445 0x186c3b388130f7a 0x214415082f31192) (w 0x217446089730bd2 0x1fdc58e87b48447 0x88c3b3c7f50d9e 0x6cc5ce422392be))))) (q (q (q (q (w 0x1f6436687b304a6 0x6cc5a648138fca 0x186c3de88310db2 0x21744b9885105e6) (w 0x23024bac9dd043a 0x16442c48975072a 0xb2c11188130ece 0x40c08084771242)) (q (w 0x10bc20380d508ae 0x164408884ad0866 0x3dc37247678b12 0x1b0400584770e56) (w 0x1cdc392837d1876 0x2a5223bc42f0b22 0x197444180d3007e 0x124c5d580a707ee))) (q (q (w 0x257c1ca85370446 0xb6461d83cf0016 0x16441c682cb05c2 0x22d41298c0c8447) (w 0x29c0058a730f72 0x1f7c5a588151032 0x11dc111837d0fe2 0x10bc203876708c6)) (q (w 0x164408884ad0866 0x101c256868f0b12 0x44421785910b12 0x25dc25a8c2e8447) (w 0x1c94217807d13c6 0x282449b438d8f46 0x1b1c0d9803f06be 0x10ce08181010f2e)))) (q (q (q (w 0xf3c29b8493185d 0x118c17082d91876 0xbcc1c687a90866 0x1e6c3d387af0e4a) (w 0x88c3d187290f3a 0x16542c885890222 0x193c0f78b368223 0x241ec83d50376)) (q (w 0x14640af81a502c2 0xc3c192832b043a 0xed4298843b0b06 0x2d7415384b71546) (w 0x1bbc12986a10fd2 0x1f6c3e387d90f66 0x4442c4851f080e 0xa9e12986a08447))) (q (q (w 0x20143de88350df2 0xe361c88c1a8657 0x23a42808b3d0a31 0x23a40ea8ac48867) (w 0x22d451b8a4a88ef 0x432249c2f311ae 0x1c142c144ad8222 0x2a8c1da85310876)) (q (w 0x29fc4bb811103e6 0x12b400585910b12 0x12b62c48111071a 0x1cac3a082a70dc9) (w 0x24a43da45378e66 0x1a3e4fc87ed0ff6 0x22242c8832b0a6e 0x1c160dd80088d43)))))) (q (q (q (q (q (w 0x2a8c00283b50922 0x1a840f984b7010e 0x101c444869d0446 0x4441c68a7f12ee) (w 0x1cca350c5910b12 0x24604886f3168e 0x10f425684330d41 0x16442c48111071a)) (q (w 0xfc5ff80f4871b 0x1fac3fe86e105e6 0xe344068743106e 0x4442c88589080e) (w 0x10ce3c587da871b 0x12b640280e90f79 0x22350c0e90f69 0x29c34f4767838e))) (q (q (w 0x1e2e1da81cc8d3f 0x12dc0438aa31406 0x25dc203853703e6 0x204e2c8858914fe) (w 0x1fec3da82a70de1 0x1a3c19542a78fda 0x1e2c002468f8b22 0x7cc25b80871546)) (q (w 0x101c34e82230d1e 0x16442c48a7f12ee 0x1a3e088838d1026 0x60c3db80e10de5) (w 0xe3408888130d1e 0x1a7c21982228d1f 0x272c1958537054e 0xefc1e789b10572)))) (q (q (q (w 0xc941c2843b076a 0x1624203868f069a 0x88e1c681110b22 0x1aac1928b830ec1) (w 0x11dc58a80051492 0x25542808a1102aa 0x21e422380ff15a6 0xa9e2c8858903aa)) (q (w 0x1f1417980e912e5 0x1d0c41b87eb0ffa 0xe341538223101a 0x44421e8591080e) (w 0x124c4e742238b12 0xe362498c0c8657 0x309423bc6350d71 0x1cbc3ec87b304a6))) (q (q (w 0x276c45d89328a6f 0x20142da873304a6 0x1a3e3db88070fda 0xcac1ad89f90e79) (w 0x136c129898e8d3b 0x1a743fb87b514da 0x20c4053888e8f17 0x14dc3c5873b0fea)) (q (w 0x1e2e2c8868f0b12 0x3a439e835b0719 0x121c23a438d84a6 0x5d40a282cf04aa) (w 0xbdc26485711266 0x1a0433086af126e 0x196445a869f121e 0x1d344ed835b09b6))))) (q (q (q (q (w 0xbcc1c6872b0f7e 0x5d63508730828b 0x51412ac4ad0e75 0x1a3c3c5843302ea) (w 0x4441118591080e 0xcac0748742828b 0x1ff441e87c506b6 0x51440688370fd6)) (q (w 0x16240888591080e 0x77400541458446 0x113419587f709b6 0x7c40e78b3683bb) (w 0x2ddc50d887901fe 0x73e3ed872f0fb2 0x132401d8b6f0011 0x220c34086d1110e))) (q (q (w 0x29c32e865913fa 0x16d439984db13b6 0x7c640387ed100a 0x772167c4070d39) (w 0x101c16787f706b6 0xb3e1ad8b7683bb 0x77439d87f51062 0x164420381cf03e2)) (q (w 0x1bba0e7c589087a 0x1f6c39781dd81c6 0x12b65028932871b 0x136c34686af0a16) (w 0x2ba44ff80088ae3 0x22d435785711266 0x20142da873313b6 0x1bea34ec8070fda)))) (q (q (q (w 0x15c2350c73d01c6 0x354350835b0926 0x1cc407186f08e9b 0x38c37c474d8e9a) (w 0x1a743a6878b8e76 0x101c0e780d5071a 0x38c38041cf8b22 0x20f41ad832b0e86)) (q (w 0x203441b87eb0ffa 0x101c1118145039e 0x5162c481110b22 0x73e1ae80fd0655) (w 0x199411286a70ae9 0xeac0f9844b10b6 0xe544978aa307aa 0x147c53983f50142))) (q (q (w 0xd541a782f30f42 0xcac1a68977093a 0x1e6c3d3872901d2 0x101c088879f0f3a) (w 0x1bac2c885890f46 0x275a111c595028a 0x2a8c1da8087039a 0x112c60b81f3096e)) (q (w 0x25dc11188b50cc2 0x1ca4074832b069a 0x1e9c0e786c70f46 0x1e7c3ce879b0b22) (w 0x4440a28595080e 0x5142ca87970b12 0xd74571832a839f 0x101c0e782a70d8e)))))))) (q (q (q (q (q (q (q (w 0x1e9c3cd879d087a 0x514088879f0b22 0x1e5a0e7c5950b12 0x15c449b8933050a) (w 0x124c06a868d0d5e 0x73c3d4835b0656 0x1e743cd87a70f5e 0x101c08881450f3e)) (q (w 0x4462ca85910b12 0x187445a88c916d9 0x2f6c48f8a530c36 0x1fa43778725044a) (w 0x1ecc1f283e304a6 0x1f8c3f587df0fb2 0x1b220a2c4070fb6 0x1cac32b8009038e))) (q (q (w 0x73e5a081a5145a 0x73c39081f70f89 0x29cc32e86231106 0x1b3a0e7c1a51682) (w 0x1d5c32b8009038e 0x1cc43fe87b50ef6 0x240e386d883ef 0x20dc3de87570cae)) (q (w 0x7dc5a081cf0e76 0xf8c53f899f0e4a 0x28b20e7c40708a6 0x267c32e81a50c46) (w 0x16d4399832513b6 0x20343f688050f6e 0xeec20381cf0876 0x16242c88111028a)))) (q (q (q (w 0xec44598a52839f 0x1c9426d82250e22 0x1fdc3da87fb0de2 0x31d20fbc7f10ffa) (w 0x17d439b422393f2 0x88e20382230e4a 0x1c94479822516cd 0x1f1442187010e86)) (q (w 0x101c1798223104a 0x31c20fbc40703ee 0x20dc3de87250ef6 0xf8c0fb88150e76) (w 0x162428f840707ca 0x20320fbc1110b22 0x73c0fb82238d1e 0x16442c48407028a))) (q (q (w 0x1ee439241458222 0x35c39541cf8c96 0x36206bc70b0dda 0x29fc4cf87250ece) (w 0x267a0fbc45307c6 0x10ec44483250ece 0x1b8a0fbc3bb03ee 0x14cc63a832b81c2)) (q (w 0x38437a438d98c6 0x73c1c687250e6e 0x5140fb822307c6 0x4442c88589080e) (w 0x73e59e899e828b 0x2a0fbc11108a6 0x7dc0a2422387ca 0x1b445c2865c83ef))))) (q (q (q (q (w 0x1ccc15389db014e 0x1fb43ed88050b6a 0x162420381f7087a 0x1f6a0fbc1450b22) (w 0x7dc111880d03e2 0x4442c88589080e 0x75406c41f1828a 0xf8c53f899f0e4a)) (q (w 0xa9c04840d988a6 0x2462c480d9087a 0x244111869d1019 0x101c0a281f101aa) (w 0x24608885910b12 0x132409c82210e01 0x24541468c31046e 0x93c1268623116a))) (q (q (w 0x112c467866d0cc2 0x3663bb883707a2 0x5843df835b08a1 0xeac27184548273) (w 0x16a40a1876b102e 0x1b1452989331776 0x136c1d6414584a6 0x4e40a287bf1266)) (q (w 0x188c53982f307ea 0x198448a88b50cda 0x4e622586631192 0x5163da825318b9) (w 0xd6c0eaca330d6d 0x5820f8c7f7028a 0x1fac3ec87b30866 0x2e4439541f78886)))) (q (q (q (w 0x22d451687b50f7a 0x112c33686610c46 0x6940fb85910306 0x36211bc58907a2) (w 0x1f143a182f301d2 0x7dc11b88370ffa 0x101c282899f034a 0xc9418783d10b22)) (q (w 0x4441dd84430876 0x14da06cc5890122 0x1caa0fbc7eb0866 0xbcc09c89db1256) (w 0x4e62258661116a 0x220c09c885d0e75 0x24ca09cc44b0cda 0x3a439e835b03aa))) (q (q (w 0xd6c00b41d584a6 0x7543df872b002f 0x7c409c825505e6 0xbcc00b41398886) (w 0x20dc3fe883d0e86 0x3640fb8139002f 0x16442c4851f080e 0x244221811107a2)) (q (w 0x10ec19281ce81b3 0x2cdc11887e88273 0x114428481c90aca 0xa5c14c8151034a) (w 0x232461285a30496 0x112c3338663121e 0x1f8c3f287eb17da 0x24422181388393)))))) (q (q (q (q (q (w 0x36408883bb0b12 0x7560d288668273 0x286c1f6890f0a16 0x112c05e80ff0cce) (w 0x10f41e884070392 0xeec221843b0556 0x7743f287eb17da 0x2e4439e41c98e5e)) (q (w 0x75449b41dd8fee 0x243c05e80ff1436 0xd6c5f440bd8cce 0x2c0ee8933017a) (w 0x199c4878661116a 0xf4422586631192 0x3fc03440bd880e 0xec36c80698386))) (q (q (w 0x29c44386570012 0x220c05e873b0fea 0xf44203844b0cda 0x23242568936817b) (w 0x11243338663121e 0x1e2c06a86a106b6 0x5c1e88407017a 0xcb406c81390392)) (q (w 0x110c21e843b064a 0x16442c484070122 0x5e08883bb07a2 0x8944d5866b0519) (w 0x1eb43758c150e12 0x2463d183e50e4a 0x30b205ec2e507d9 0x11b429d81e90e0a)))) (q (q (q (w 0xe5405e81f30aee 0x2443cf80e910c6 0x267c1728153034a 0xeec1e8840712ee) (w 0xbcc08887a31096 0x1e6c2c887a70f3a 0x1ca42c487af0f2e 0x26aa048c595002e)) (q (w 0x1e9c3848b391176 0x16f40cf40bd8f5e 0x2401d8661034a 0xd6c4b68a6d08a2) (w 0x2f4588879f01d2 0x1ca404887a909b6 0x4441e884070f2e 0xbcc2c487af0f46))) (q (q (w 0x1e6c2c887a70f3a 0x73a048c595002e 0x44404887a31096 0x1b1a05ec0170b2a) (w 0xec01f800900d2 0x10ec3cf832d12da 0x2f43d48223087a 0x212c17980910e52)) (q (w 0x1e8c3ce879b0f4e 0x4441e883bb002e 0x16542c88589080e 0x1a62a689ca802f) (w 0x31ca048c96314e5 0x2f600481c7027e 0x195a06cc1750fd9 0x2752088c35d1162))))) (q (q (q (q (w 0xc943614139843a 0x73e2ae88028393 0x220eac6bf0f85 0x2d2c4a841dd827e) (w 0x24cc45d8a7283e3 0x8de52e873c83ef 0x5ee30d848702f5 0x95607489bf13b5)) (q (w 0x208206dc0db0655 0x2e1c403429997de 0x1f641ad87f6854f 0xcb6179896e8657) (w 0xe36074898513b5 0x10c21d5cc61104d 0x3b438143ad87c6 0x35e06b80db0dca))) (q (q (w 0x2f8206dc3b510ad 0x19f21d8ca91096e 0x29fc0f943ed86be 0x24604880ce83e7) (w 0x1a345368285126d 0xd6c3418915114a 0x1cec196873c850b 0xa9c40644338e86)) (q (w 0x10f60a9819c854f 0x11261da83bb1361 0x4720f8c3bf03e1 0x2df43de445182da) (w 0x6cc47d44538e16 0x22344054455807e 0x12b6393873a8927 0x1cba271c151072d)))) (q (q (q (w 0xfd2299c7b311f6 0x21d229bc2f313d6 0x11241d1445d88ba 0x28f22b8c0171362) (w 0x15c22bac7251622 0x27445218571927a 0x16f640e83e51372 0x29a42dc82751359)) (q (w 0x301a13ac95b1346 0x8c423245f58076 0x19960f48c2a8c97 0x41a29dc3c90a75) (w 0x80c62a467d808e 0x8b462889ed0282 0xf9449e89308283 0x184c2e8468f8b7e))) (q (q (w 0x846108845a8ba3 0x184e066885d1689 0x4dc34ec1171231 0x2312182c307060a) (w 0x163442046a18c96 0x103c20d87f90d4f 0x1b0e4418a508d7f 0x160a393c58f1081)) (q (w 0x10844ca474d841e 0x207422f84630862 0x15d621185748eaf 0x31c38e478b903a) (w 0xf541ec86308fbf 0x29c40dd87909027 0x26b4515813709e2 0x161c4e58a750412))))))) (q (q (q (q (q (q (w 0x22643c848258956 0x2074412800d026e 0x262c218400d8956 0x26b427a881d1372) (w 0xf9453a88cb0452 0x153c13a8106904b 0xe1c1c0807d08ae 0x20741378757104a)) (q (w 0x214c529427587ca 0x109c2644381910e 0x2942d08259035a 0x237433f8289051a) (w 0xcdc32386410c46 0xfc1c082f30a6e 0x2942cc8832814b 0x206c01f83810f56))) (q (q (w 0x8a44d681730e7e 0x160c06a87c1043a 0xedc2a287f913da 0x1b7406d8395073a) (w 0xe1c03e89df0fce 0x29d440e834d06ea 0xf9413a89d11082 0xec40a040a5801a)) (q (w 0x12c33e80db94ea 0x23741fc82eb068e 0x26c066865f0bd2 0x35438e87f90e7e) (w 0x118c3a28407127a 0x274405285bd1372 0x207400683e504ea 0x296023865e801b)))) (q (q (q (w 0x5060a98aaf10cd 0x2a4411684b90b6e 0x155c21089b884b3 0x964156836f0bb6) (w 0xf9408389ed03b2 0x764025865e83b3 0x27b2052c00d014a 0x22fc08388c3076e)) (q (w 0x27945708027008e 0x2961f2881d014a 0xc141bb8c471245 0xf9416389390692) (w 0x5041d741d9814a 0x41c1168a9113a6 0x154c1db83cf067a 0xdbc46189b709c2))) (q (q (w 0x7641f2800d103a 0x207421883fe8283 0xb041a285da84b3 0x9d61f289b904b2) (w 0x76413a83770281 0x28b2052c00d014a 0x3343d588510c36 0x28920a0c0970152)) (q (w 0xa3425184a1043e 0x243c30d850d0a16 0x26b20ecc5ed10a2 0x5a40178bb70312) (w 0x237c3d5800911fe 0x30d43fc814103b2 0xf3c1a0833d0cbe 0x13842a983b71082))))) (q (q (q (q (w 0x230c22b89b7074a 0x1f4c40e834d06de 0x1bf406a83e50ede 0x1b7408187c10366) (w 0x20ac00688390202 0x1d1421185da8283 0x7661f2881d1372 0x15fc10e849d0ed9)) (q (w 0x5044f283b70b06 0x6cc0ec834d1186 0x40c08087c10dba 0x20e440e80d5014a) (w 0x2961f2873f001a 0x118c1b78b9f1185 0x20741f280a508be 0x69462640a5801a))) (q (q (w 0xa2c144821d0283 0x22641b6894e83b3 0x1b0c34b427587ca 0x1b7413a849d16d2) (w 0x1cfc0068839103a 0x9d600480a50fce 0x86c0dc8b171205 0x276409f8b970b06)) (q (w 0xcf6553865e860b 0xc140dc82291359 0xf944ec833d04ea 0x9d6004813f103a) (w 0xc161148aa10b05 0x1cfc13a80e10df9 0x127462285ec84eb 0xfc06f858101a2)))) (q (q (q (w 0x2a2c0d289a70406 0x74409f8b971552 0x1e443e0822d103a 0x3441c82750dfa) (w 0x9d605287e70e7e 0x2c9c133822b0971 0x2a4411682110c02 0x10044dc421193da)) (q (w 0x84411984b905c2 0xedc1d18a91001a 0x2a8c3c883e513da 0x9d41f280a51522) (w 0x15442c78aa88423 0x207459382dd0b6e 0x28e2115c5870b06 0x9641a2c2db0802))) (q (q (w 0x2a8c1db822b1372 0x29400685830b0e 0x2a8a1d2c27507ca 0x96415680a5068a) (w 0x966006827507ca 0x9642bf85ab1145 0x1b7212cc3e5103a 0x1db21a2c38308aa)) (q (w 0xfc0d9828d02f6 0x26dc1db837d0dba 0x26e41a6834513be 0x87437e80e104b2) (w 0x20ac10887c1074a 0x1cfc05287e704ea 0x360068839103a 0x126a052c13f0f21)))))) (q (q (q (q (q (w 0x294619417b826e 0xec47d40a5801a 0x2a9c0b481a511de 0x894004813f0cbe) (w 0x394619883f0dfa 0x1cfc006800b0f82 0x2e82108c00d186e 0x4fc2c582599296)) (q (w 0x6940048841172e 0x214430d828d14a6 0x1eac39f80e51866 0x2c3e086fd044a) (w 0x24e213ac00d107e 0x1f9c01d87f9060e 0x2944068885d0cbe 0x30cc10887ab04ea))) (q (q (w 0x2c3e08c3701ca 0xd22108c73f001a 0x1c9c47b4275808e 0xd1638e828912ce) (w 0x2643fc859b0f55 0x186c42880cf112e 0x1cfc070871d068a 0x20fc00587c1044a)) (q (w 0x1e2c2304345801a 0x341088c330202 0x221a2c6fd068a 0xec1a2805d067a) (w 0x4da02ec0a50422 0x6840e38adf08a2 0x1740048bcb11de 0x8440068c33014a)))) (q (q (q (w 0x1764cf8462801b 0x36a052ca0b156d 0x55c32f806b0d42 0x3440e8a0b056e) (w 0x146c25b84b50956 0x36e0a6830480d7 0x1ac197815700cd 0x197a035c51b0a32)) (q (w 0xba42c3414d808a 0x26b4033822901b6 0x67c32f8165003e 0x142a06dc14d1796) (w 0x1984346844d063a 0x12d4273414d86c2 0x26b20abc5870b06 0x1724420855102e6))) (q (q (w 0x87c11087710b06 0x206c146828b043a 0x102c22642118ede 0x8441ee42e9869e) (w 0x206c15486310ca6 0x8462b183d10fa6 0x2a8c4d681bb11fd 0x28b43d585530cbe)) (q (w 0x55c15b854f1082 0x160c25a8211061e 0xa3410e8bdf0b0e 0x342108c3d1103a) (w 0x1cfc006880901d2 0x3a4108861b10a2 0x2439f800d1012 0x146402d81088423))))) (q (q (q (q (w 0x21f4154c1b1031e 0x83414d89ad061f 0x8b44f688d5038a 0xf4400682110f82) (w 0xf6c37e42118012 0x2024108831d907e 0xc744044211801a 0x87447d431d801a)) (q (w 0x3440480e9065f 0xb0425c8586868b 0x1242fd83490906 0xd6c1b087e70c5e) (w 0x20e43e9881b069a 0xd8600688090ac6 0x243c0a68abb0a15 0x17b4428821f0442))) (q (q (w 0x3a406888fb113a 0x1dbc3e9881b029b 0x84441c800d1012 0xd8436e43a58e7e) (w 0x3440483a506ce 0x20e418e834507a2 0x1bf439f80090422 0xd1655289ac863b)) (q (w 0xd9c36e89a701b5 0x17b4487850d069a 0x2437e80e301a2 0x2a4424e800d1012) (w 0x12741d340db8f82 0x18ec10180d50b02 0x6944d384691552 0x4fc5cb81d10436)))) (q (q (q (w 0x344048009103a 0x19b21b0c7c1045a 0x243444287e70d86 0x2a2c0e189a7032e) (w 0x24106820310ce 0x202407185050f82 0x38e1e886fd001a 0x1cfc071834507e5)) (q (w 0xf9c25c85810796 0x141400483d106c2 0x26b2071c7c1045a 0x245528a6f0356) (w 0xd144e98b94868b 0xd1611680091386 0x241a289c3172d 0xd243f34345845a))) (q (q (w 0x269c0cb80db007e 0x219c11582db034a 0x834325813f0b6e 0x2439f8345060a) (w 0x2a444f6822d0a0a 0x319408440db8f82 0x86c132811b0482 0x6f450f81ab0466)) (q (w 0x8b406d80e30276 0x36e00687c10012 0x36c071c00b0f81 0x4241bf806a81b7) (w 0x83413689ed1416 0x20740cc8181135a 0x2cbc1318c230536 0x36c41c81c510ce))))))))) (q (q (q (q (q (q (q (q (w 0x38c116800d0012 0x224c08b406b8f82 0x71414d826d0212 0x8ac15489ac8457) (w 0x98c611806b033e 0x8b459788670536 0x36c41c81c501c6 0x1ae00687c10012)) (q (w 0x160c38e8ae50181 0x11341e884070d7e 0x198461c810d089e 0x2144449804b0036) (w 0x3a4068811713ea 0xa0c00688090e7e 0x36e0cf803b00d6 0xf54189852d0421))) (q (q (w 0xce4227844d0576 0x2144321866101ea 0x206c06886fd0bda 0x34404876f0fa6) (w 0x38e39f882b00d6 0x1b744448c390fce 0x202408b88930096 0x2e5c0358283001a)) (q (w 0x7bc0cf803b0276 0x1944bc40db81b6 0x1fe42ce80a709e6 0x282c1e481c9080a) (w 0x1ac07487ab103a 0x1f7a032c00d1012 0x94c31c81c90d7e 0x83c2a98841056e)))) (q (q (q (w 0x12d429e820d0aa2 0x207403285870b06 0x202403580e90f56 0x1ec6054065801a) (w 0x31c38e86bf0132 0x154c42082b70392 0x12d41068551041e 0x1941e885870b06)) (q (w 0xb43d5873f01d2 0x5a40b6801f0052 0x34404881d022e 0x45a032c0db00d6) (w 0x36c03289ad02ca 0x113a032c33d0276 0x17643308059011e 0x17b442881b308aa))) (q (q (w 0x34436e8c390fce 0x202401d80450096 0xbf202cc06b001a 0x21b203dc3170912) (w 0x113403d88130be6 0x214433f86430cc2 0xd6c1ea85e90bda 0xcd4243899080f7)) (q (w 0x1a0c48a86450d1a 0x18c426e82ef0992 0x34406680430d66 0xf541ec835b00f6) (w 0x1f9c1d7858680f7 0x1f4c40d83d100f6 0x1ac00688090ede 0xb40ac88391056))))) (q (q (q (q (w 0xf2c2c3407b83de 0x36e1a583af011f 0x2a9c09d819f005a 0x60c32f883900b2) (w 0x34404806b0506 0x2e5c032873f0dfa 0x8e412986a6841f 0x10c001860b03ca)) (q (w 0x220c2e787f901a2 0x25e433680a7013e 0x83c3f3835b10d2 0x20cc4d681ef00f6) (w 0x5a40b681650f56 0x2a9c09d819f02b2 0x16400a876f0fa6 0x1ac14181830cbe))) (q (q (w 0x1cfc37e800d1012 0xe0328839172e 0x23bc032c02d1271 0xf2c2c1407b8096) (w 0xb40f6834b0406 0x12c10d81a302d2 0x62402f81de83cb 0x161a0c4c02f068e)) (q (w 0xc042ed8a0b0b6e 0xa0c40e818918b6 0x64c09d804b00d6 0x176c05241898006) (w 0x29640e8c5b0602 0xd1c1a58a99011d 0x12c0dd89ad014a 0x1ec0f281930276)))) (q (q (q (w 0xac06d40a58006 0x79409d80a50312 0x1ee32f804b00f6 0x12ac5ef83cb11d5) (w 0x36e1e58304814b 0x5b40f681370936 0x20e402c88ef02d2 0x3a409f821b014a)) (q (w 0x34404806b0e7e 0x4202cc65f0dfa 0x48c2e285d300da 0x884021817d0942) (w 0x2944285850d03ea 0x243c145828d01a2 0x199c31188830bc2 0x3a44bc88690cda))) (q (q (w 0x1d34063401186b6 0x2cc04b871d0066 0x26b414580cd0496 0x101c0dc86231106) (w 0x14340ae86dd0d2e 0x53424e8153007e 0xf441ea83d90b0e 0x1f4c40d835b0022)) (q (w 0x3a400181a50ede 0x34404806b0e7e 0x197c37e80150fce 0x4602c882b00f6) (w 0x26b401f81ef01c5 0x6ec0e086dd1872 0x1640088839038e 0x3a4001807b0fce)))))) (q (q (q (q (q (w 0x34404806b0e7e 0x3741e0871c8007 0x11400d8c39021a 0xa0c00688090076) (w 0x1cfc001822900d6 0xc10b81a28023 0x12c01180108067 0x5942c687f90066)) (q (w 0x8bc11489ad0cbe 0x26406740118006 0x214443e803b0e7e 0x9dc518871d0c36) (w 0x163c3d580110496 0x8bc11489ad043a 0x202400186fd01f6 0xc72008c06b001a))) (q (q (w 0x2ec018805700aa 0x204c32785d70102 0x22942d4844d0632 0x187431085e31192) (w 0x259c1ec83d502be 0x206c12e80b90836 0x3440480fb0fa6 0x1e1441c403380d6)) (q (w 0x2f1c36e405586ce 0x594006880900aa 0xc1178229135a 0x22c0c380c680ab) (w 0xf3c10b839d0336 0x15e055803502ca 0x15c16482ad0ce5 0x1fe4055802f060e)))) (q (q (q (w 0x11341e88407081a 0x202407d881d089e 0x1c7401a806b001a 0x540b288ef0066) (w 0x1bf40b980111082 0x8a44d68563043a 0xce02a8003045e 0x19b43118b6b0519)) (q (w 0x1bf407d821d0066 0x594035800d1012 0xc1178229135a 0x1c7412583c08067) (w 0x1bf407d89670512 0xd6035800d1012 0x15630d885114a1 0x4343f3873f006a))) (q (q (w 0x12c011801b0dba 0x8741418033008a 0xc37e80fb0452 0x2104035800d1012) (w 0x6aa001c65f0022 0x89447d401182a2 0x202439f81830dfa 0x20fc0358283001a)) (q (w 0x6740d288ef0076 0xce0018c33027e 0x1f9c01f81c70db9 0x24e411288fb160e) (w 0x60c0088137034a 0x2a9c016873f0dfa 0x197c012816902da 0x30cc41f813f0066))))) (q (q (q (q (w 0xa0c00688090006 0x2a84338400380d6 0xc3c8400d8452 0xce2a789ca8007) (w 0xd64f4818b12e1 0x11d202bc4f114e1 0x17c0644059828e 0x1ae548800a80bf)) (q (w 0x236a036c2e70025 0xc7c185407b86b6 0x29620683f48103 0x46a059c0451791) (w 0x37c37640b98096 0x38e47c834a8177 0x126a0a3c63f0671 0xbd4196414d827e))) (q (q (w 0x6263c2800882bf 0x1b6a0c9c96307f9 0x22ac57641e5807e 0x1774025802e841f) (w 0x22108c3071306 0x2264004422b8096 0x9962bc8aa884c7 0x17d2154c8af171d)) (q (w 0x288c09b42e782b2 0xbbe25b88e3138a 0x73217ac8e50675 0xbf627a8a690a9e) (w 0xc2e0538193110d 0x190c22d834d066d 0x33c04885ed080e 0x268c2dc431785e6)))) (q (q (q (w 0x29c40dd8780863b 0x15441778b3709ea 0xb0c3b0433d9396 0x27a458a800509e6) (w 0x154419e8637006a 0x272c01982ef0902 0xbbe2af8af08587 0x29dc2a8833d935a)) (q (w 0x14542c3857f09ea 0x144455e434591c6 0xd1425b8a7f09ea 0xe962af89ac86c3) (w 0xd1425b8af10b12 0x170c1b085190e0a 0x157c40443458586 0x229422683619006))) (q (q (w 0xa2461443a78c42 0xd342c483a70763 0xd141bc83751112 0xcf21eec24b0586) (w 0x163c13c442784ee 0x4cc5f186368913 0x87443a84270912 0xf76161834507ba)) (q (w 0x1edc3cf86ad0e25 0x23dc2af88f4884f 0x157c3d244899852 0x87424483b08947) (w 0x153c2c78583074e 0xd3409986370b12 0xe9e1bc83751112 0x275c1d2825108b9))))))) (q (q (q (q (q (q (w 0x113433686230b1e 0x283c578896b0e2a 0xdd4444834d074e 0x153c18e43a586f2) (w 0x2d2c1b88637086e 0xb0c1a283dd074a 0x184c3ce437194ea 0x170c1b843a598b2)) (q (w 0xe9e2408b8c86e3 0x1c7a1d8c85118b1 0x1cc21eec4270512 0xec43818733081e) (w 0x9dc52083dd0c36 0x16342c4858f067a 0xde41ba888914ea 0x160c102821d0496))) (q (q (w 0xdc420383a7063a 0x310218ec3450586 0xb0c18e87e10b12 0xcf60db80088587) (w 0x2c021a2c62303b1 0x221b8c9050276 0xbcc46c43a795b2 0xf76257851a8763)) (q (w 0x1cf439884450e75 0x1c0c39787290e66 0x11761028ae6884f 0x1262118c23117f9) (w 0xd9c22644898d76 0x12be1ad844e8933 0x315a273c49d16d1 0xfcc5ef452d8366)))) (q (q (q (w 0x9a44f943f38ce2 0x177c049426984d6 0x1c61cd8071019a 0x24e1ab83510c61) (w 0xd464dc83e50ae1 0x1f9450d82f313f5 0x30fa1abc6db1062 0x19ba1cdc13f0b2a)) (q (w 0x61c5f940a98152 0x14de102819d142a 0x2a9a2a7c22d0015 0x46450a455782a2) (w 0x155e5f982170aae 0x2a9c0d1804503bd 0x9222d4c1690b43 0x85409481690046))) (q (q (w 0x4b42d445bd840a 0x174c08c81a28ba7 0x85c2ab82270b7a 0x2a401180ac8aaf) (w 0x166c07585370492 0x4c410a82171032 0x2942054c55702c6 0x1b6c59a82f305ea)) (q (w 0x11415c87f70fca 0x166c3df803b0096 0x30fc0e888ef0936 0x20642cc8831026e) (w 0x1a4439e866f02d2 0x1ea2054c39b0152 0x1eda056c7f7014e 0x307c14d40eb981e))))) (q (q (q (q (w 0x22e20e8c22d0c76 0xc3217ac3bd0132 0xa186c58d0b16 0xb9425c439b8abe) (w 0xef66298581025a 0x12ba1c4c4eb0711 0x9c04044eb982e 0x17e030805e8103)) (q (w 0x14de0d988590cad 0x4ec13d89c70339 0x2cc22abc9090d56 0x4ec2ab81eb087a) (w 0x193221ec9090d56 0x16f602285578736 0xa54120843d0011 0x79c095815314de))) (q (q (w 0x222e9ca91042a 0x79c2e986ab0852 0x29322e9c2151212 0x163c2cc83cb02f6) (w 0x7ac355842912ba 0x854484821903ce 0x90421e45d38ba6 0x240de823314de)) (q (w 0x8540f385d30256 0x9062de810c8467 0x7ac5988153154d 0x10f610c821503ce) (w 0x1cec39783ed0d81 0xfb639587430e06 0x243c2868a1b15d1 0x24441f680d10bda)))) (q (q (q (w 0x29942cd83c1093a 0x61c0548599021a 0x2e5c1f985a9034a 0x12c00d80230076) (w 0x2f9a1e0c0451112 0x2cc425c82ad05ca 0x8541f6c1e703d6 0x6ec48486aa87e7)) (q (w 0x10f41e083f3033a 0x86410a81e703d6 0x1aaa0f5c23302d2 0x1d940ce82338376) (w 0x2a7459443c183ce 0xf041f285831786 0x8640b482151212 0x7ae022804b03d6))) (q (q (w 0x1bcc39980e101d5 0x22cc5dd40eb8306 0xbdc3a141838516 0xfce39d872f0e7a) (w 0x1c944f881011751 0x1d0c11b8508887b 0x2a43c745a98e7a 0x230c0bc84e08153)) (q (w 0x174e0b483c082f3 0x175e1a484591219 0x68a2ecc39b0e71 0x177e08d81690432) (w 0x46c2ef858f03d5 0x177e1db83a283d7 0x1c5a0f5c1eb0011 0x31243f98739180a)))))) (q (q (q (q (q (w 0x177c2c145e18736 0xfa45f1423f847e 0x17ee1f285828beb 0x2002305ca830e65) (w 0x2ba4403433f867e 0xc2409b46139436 0x200a317c9191272 0x310c2f0c39b0bc2)) (q (w 0xec50d83ee8c73 0xfea1f7c9530096 0x10341d8464585e6 0x8b44968bd08763) (w 0x138c554464b8ac6 0x59c00444e38292 0x195e0dc80088ca7 0x197e0998b710069))) (q (q (w 0x19c2339c35f0671 0x21a338c2290a9a 0x19f60f4854d0a76 0xa6a2bbc5770a75) (w 0x742348c1050386 0x161a0e8c63b04ce 0xf2c2eb42679292 0x1a842ed82dc8d43)) (q (w 0x2c09f81970386 0xec17a872e8d4f 0xbd60f082190336 0x220c2c98c590e5d) (w 0x2b6429e85a50d72 0x16445f682f51516 0x1c3c06a824b0302 0x2e5c14a8c530fd6)))) (q (q (q (w 0x6dc55281b10536 0x1e6c005822d0262 0x2cdc2a6839a85eb 0x4fc09d8ad90fc2) (w 0x1aee17a800b045a 0xf9439785590fb5 0x126c09b85970fb2 0x160406a82e50972)) (q (w 0x80c31d83d10796 0x271c3328ba5060a 0x24242b181c3037a 0x15660058a8b045a) (w 0x286c5bb85930fb1 0x3fc081872f0fb6 0x3543cd87eb0502 0xa545d28c230b12))) (q (q (w 0xbd435d85590536 0xbd6005822d0f36 0x15664f9813b1741 0x21f40ce804b022d) (w 0x11b433e85590302 0xa545cb89090b22 0x314a35dc00b045a 0x308c56c85ad041a)) (q (w 0x8b45cb82950d76 0x316c1d745ad8016 0x18ec350806b0d4e 0x65c629820d0aa6) (w 0x8b4484813f15b2 0x1ae0de81c30016 0xef405c82c70bad 0x2aa431d83050406))))) (q (q (q (q (w 0x8b40358a8b1846 0x12e2035c1c30016 0xc1424b82e51232 0x4dc005822d1552) (w 0x154457740b98b16 0x1ac05c8ad9032e 0x6f4005822d1212 0x65c2a68aee80d7)) (q (w 0x1ac3328a8b15b2 0xbd42d681bd036e 0x2c11689090ac6 0xd2c18f834880d7) (w 0x1ae03580088173 0x16da101c13b0011 0x2dd41188a8b05ca 0x2e9414b423183d2))) (q (q (w 0x72c59b4227844e 0x22b431d829b03fe 0x149c5dd41cb845a 0x232411d81ff87ee) (w 0x29c2f4861111ba 0x278214bc40d110e 0xec0cf8795069a 0x103439780a7052e)) (q (w 0x16442cb87e70fb2 0x35413787eb0fb6 0x2c433824b0396 0xd3406e42e5838a) (w 0x21f438785190076 0x19f44f981b1031e 0x1f6c56987d90b3a 0xb94236886704de)))) (q (q (q (w 0x2c1168b970f36 0x3760358009038a 0x2e5c06e85931885 0x240e2800b045a) (w 0xf4a06ec72f00d6 0x9bc06e812b096e 0x240e2800b045a 0xf944f640dd80d6)) (q (w 0x240e28867041a 0xb9606e806b0016 0x11bc202854b0b39 0x2b6c01389ed02ae) (w 0x1f422c837b08ae 0x60443e8519009e 0x91417289f3031e 0x219c5cb86910206))) (q (q (w 0x2c116826f0396 0x1ac00481c515a6 0x2a9456140dd81ba 0x42402483488397) (w 0x9b44f683cb1612 0x153c14d88d5041a 0x3072172c00b038a 0xb944f981b1031e)) (q (w 0x153c14d88d515a6 0x2cbc00541b1838a 0x4b409585590b22 0x6c60e28ad30362) (w 0x4b412284ed0ab1 0x2562122c1c515a6 0x12ec156890b05b6 0x2cb456984ef159a)))))))) (q (q (q (q (q (q (w 0x1672172c3750a32 0x240434789ed0aee 0x2de410682e508da 0x63c12281cb13e6) (w 0xdd459681030a32 0x235414d8b970362 0x71456980dd0a9e 0x163c035c06b0012)) (q (w 0x129c20183ec81bb 0x6c611688671896 0x154c2cd86a71885 0x2c641308ac90462) (w 0x86c09d8ad9027e 0x744004842903d6 0x374005822d1212 0x277416e40dd80d6))) (q (q (w 0x154c2cd83e5047e 0x4fc58c82310aa2 0x7ac10d813b15b2 0x72e11689090852) (w 0x1aa122c1eb1515 0x295c62842e58b2a 0x166446a806f026e 0x2cbc58c82611592)) (q (w 0x91458781eb05ca 0x374035822d1212 0x181c397406b8016 0x376468811880df) (w 0xb9615b890b14f5 0x146a17ac1eb0435 0x282c18e431f896e 0x11fc34443af8666)))) (q (q (q (w 0xf4e15785be877b 0x27ba1f6c2ad173d 0x29fc4bb43e987d2 0x100e5a588a287ef) (w 0x80224bc2ad1365 0x39c08842018842 0x112615684488223 0x14ea1c4c2ad0711)) (q (w 0x2d2c16e44a783d2 0x18e095806285bb 0xbea1ffcb4b07fd 0x123c26b42fb88f2) (w 0x1e14013846f0a2e 0x6ec0b3819d09e2 0x123e2b1869488f3 0x115215ac2b5092d))) (q (q (w 0x8a45d1445581ca 0xe261588388892f 0x18a253c54d094d 0x6f41b840638372) (w 0xdc60d28b72837b 0x117a26bc535079d 0x156c3a044ed8206 0x146e54b800889e3)) (q (w 0xff41fa809716a1 0x2c11684e28a4f 0x152417844e3825a 0xbc6005822d0966) (w 0x138a29ac64b0015 0x162455444e385e2 0x14ee0058ac1045a 0x5ea2a4c7190e85))))) (q (q (q (q (w 0xf424b81e90796 0x2c1168a8b025a 0x89c10683a68a9f 0x8b414d81870a6a) (w 0xe9e28d800b0c76 0x4ac0a9828110cd 0xb8416e84b90462 0x161c03583331536)) (q (w 0x1102118c00b045a 0x26e41a88aa30802 0x161c1998563125a 0x40c1118231045a) (w 0x1ac00583a7020a 0x271c1f28304820b 0x2409f8b2b172e 0x2c1168563125a))) (q (q (w 0x77417a4105820a 0x88e005822d020a 0x9fc43382610a69 0x72c0d842318016) (w 0x6c611181050016 0x6c4130859513a5 0x8b408282f50446 0x80c29a41058016)) (q (w 0x2b0453782730a76 0x4140d8c22d10ce 0x2a9462a41cb8016 0xe5c27184970a6a) (w 0x163c111c00b045a 0x4120e5c1050396 0x162c2a742618b1e 0x9fe552813f0a6a)))) (q (q (q (w 0x8b413084e30012 0x9860e581050016 0x29bc13982f10a69 0x72c13088671582) (w 0x416005822d020a 0x9fa0d8c1b10015 0x88c271800b045a 0x6c62c780090362)) (q (w 0x72e005822d179d 0x27ea111c4db1339 0xccc3f685b5014e 0x1644402859304c3) (w 0x200c57487330736 0x41440386d10f3e 0x1a5a139c06b0666 0xa540d28937146a))) (q (q (w 0x88c38b826d0dee 0x164c629839b105e 0xccc50d800b045a 0x1ac01f81b104e6) (w 0xa562c9839a84ff 0x9fe2cb827f104e 0xe6c4178b770fe5 0xccc1398a1b0362)) (q (w 0x1b0c32342f180d6 0xbdc3fe439780d6 0x2fdc2c382f3093a 0x1984257849907a2) (w 0x3442f68851121e 0xbc42c883971342 0x9cc005822d04fe 0x9fe035803f0362)))))) (q (q (w 0x1fdc056859106ad 0x1ac139833305e2 0x9fc414829504fe 0xbc614a86d684ff) (w 0x1b841788b770d9d 0x1ac1998a1b04fe 0x292a13fc1b104e6 0x16441f9873b090e)) (w 0x199c1cd88d7121e 0x2a0c398844d0cc2 0xbc60d8806b0666 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1982578),(2,1026919682631073931),(3,9664806928),(4,174),(5,2031809),(6,1121528813870031014),(7,1117024664487215242),(8,1089973376284745897),(11,133605495619790),(12,827043686533867342118183862342),(25,9335174030110903435477),(26,1121528813870252205),(30,1139547609419415733),(40,72846340947973834312122568),(42,1445698913242963985),(43,9187564045425672847533),(44,297137347494716231541116469282),(46,8892344074954157195424),(47,66498631664601462463430801),(49,788225053284245646),(50,1040445324852838539),(52,9187573055923462799541),(53,1581134),(54,14563999881),(55,113254932684833),(56,56162195234510349339464749287590805529),(57,6368958896100940945220405467365416),(58,940939013525403965817992208413),(60,15532527832722422530067),(61,34155733468823776454246414),(62,1085492869623087313),(64,119860794843279),(66,58654213782778251633642296189116481565),(67,136905506881717),(70,212523165492200682788326650029407069528578917757329434),(71,136904768544952),(72,264946977058585738679398121486),(73,123314603015258981840576578),(74,1026942225236975816),(82,12765709902292852555850),(84,16107659376),(86,8855419042361449373723),(89,842269349196734603),(91,29319845686888028321480733),(92,113813212414094),(93,864726315042070545),(94,8892384612848361750673),(101,9150666051479267909830),(107,12886179873),(108,1008926176184057889),(109,136902553804966),(110,1532075),(113,8634058125027579117706),(117,15033958433),(121,864776900026572833),(122,12322861933837510909966),(130,16107970753),(135,161630893957126),(136,3579082724898160984081),(137,34458075581661781965504552),(138,194621209362531),(139,1368202),(140,1400970),(141,1466506),(142,1859722),(145,14905419600110310195234),(146,9298280542513307254996),(147,1417354),(148,1482890),(155,16242262243),(156,114857140314784724117061689),(158,127008761061545),(160,15503654961),(162,7707909931336695836263705259753531),(163,1661872248266997774),(165,1053944579802652841),(166,127008761233583),(167,136354878718048),(171,75264524628593670587252920),(174,34155991763780352463994912),(175,106692315775975040398090319),(176,309514329630174497402702397472),(181,1058448728514674830),(183,1053944579064430763),(184,1053944578930204810),(186,981890278393331745),(187,7383693401798483610300883088785451),(188,626472924366146538419389079759),(189,1089999768187879590),(193,309520072249192106574746091552),(196,132502762373262),(200,584376614251204040031361687691),(201,1292583126337929242),(202,584378731421040985658298343599),(213,1089973376754507945),(216,16980508865),(218,277328793864097631546246447120),(222,927847637855838352),(228,132505983885488),(229,1581194),(230,1121528812594897041),(231,126458870571104),(232,136902151200928),(234,136354878455872),(235,7084382987553988771984),(236,1441278878714134560),(237,1080969475564880016),(238,1892519),(242,8855085735304879136783),(245,16711639219),(246,133053390684339),(248,75264487744115471537578184),(249,76171514199766513923891408),(251,309519165923766794971609792538),(253,1085495067505270953),(255,517286689366230118061172669833153459150879),(256,8892371100401353335003),(257,1384615),(263,72846451628415734097707150),(264,8080610766818475344011),(273,309519165923789306921090285597),(275,106115020144800),(277,13892706443),(280,106115422879912),(281,72846193157825370428661928),(283,1080992561818869790),(287,1121529362753675448),(288,73148498597870852856094863),(290,136902151200934),(298,240188176272882659873069162527),(300,614088988730383567708482822310),(304,37222805712219426084036016719066816529),(305,15571149026),(306,75264672265605999217770662),(307,9187523509180333392056),(308,68915745429563624255717533),(311,139104932995265),(312,127006546452649),(313,72544035548448649204465696),(314,936862535235281035),(318,1135012671898730652),(319,594280739212891334280499953695),(322,7362824205291480153206371719323709),(328,96768768696486),(329,11812593830),(330,1794151),(331,2535585955985303143781221217329166),(332,16644882661),(339,9298240005718076661856),(340,9335137994166656237728),(346,9187573055373639950549),(350,139104396050625),(351,1468229558448218118),(353,9335174030109896605774),(359,309519165554827403299379216415),(360,9298244509318174679241),(363,8892393620597372199057),(366,623997044361407791259610415304),(367,1135044011537080521),(369,15503589551),(370,72846193360509895997751472),(371,11811512335),(372,12986944727088460570656),(374,57491443542417847953778846112267059206),(375,1035926881885814899),(376,594277112435058665786790117406),(378,136901748523174),(380,1026919682966642856),(381,57491484122092335728539755907505143818),(382,76473745654651475627057297),(386,136903694655654),(389,27506087995559712257204238),(390,139101912785034),(391,4888615369955296916959262462550177),(395,4564076983260720467581598351704078),(397,309514329630138468605683433504),(398,76473745654660274002067534),(399,1121528812326486185),(401,614091105900292572028834799814),(405,8855419053355559501905),(406,109412398870107956041179215),(407,6825588067638739984398),(414,12953460909),(415,125909115338785),(417,8892357580805170086086),(418,1950185636607000608),(424,75264118800228996578132168),(432,133056343834720),(433,136355549855856),(438,16980525283),(440,96218407903247),(446,1026944424327389329),(448,309512515282083774287235506190),(452,8855410050012112601245),(454,240188176272918688670088126495),(455,1080987069898670224),(456,1008923428546789520),(459,1508811980188934161),(461,1982567),(466,10552519497145680920607),(469,136355147202666),(470,1139536065151607001),(471,76473745654666871071932608),(472,37782879903088132489469969),(473,8855450582408893153424),(478,130304208887976),(480,72846193189350567685996710),(483,37782916774043986778587184),(489,1121528813467541680),(491,12987052816778052313120),(494,1085494517749383337),(500,1139547610493493461),(501,15369625702),(502,9187559536327816552655),(503,39881606673133523814349289646949924895),(507,9298244509318241820880),(509,24181431311140196295327758),(511,623997044361407791259945992392),(513,9298280542513307295960),(530,100953275877079429279244362),(531,4868357728522676066395152535781406),(532,869297544769167533),(533,1026942225773822109),(536,1139536065151606984),(537,896344759624742092240539213854),(539,1139536064882999453),(540,13577348635934797013040),(542,9187505493130878361745),(543,136355750281306),(546,279806791223248854758038175773),(547,1085473625417687185),(548,126458669998286),(552,129207851409579),(553,38883813485617791311710777597212483598),(554,4169319980766807187473),(558,136904768463029),(562,1121515068766748853),(564,8523422688884410425519),(566,15705358563),(567,1062978720112394410),(568,68010231737543660301041803),(569,3579064710499651502097),(570,297137347494716228791800496162),(571,1715921489766907935),(572,1085496714558021771),(580,100953866267494516076961806),(582,1049465722005815506),(583,15436030049),(584,9187564032779745624237),(585,1117015860943790113),(587,9335174029561080225960),(588,12987016787981905428497),(591,10552573523844911292448),(593,126456320385082),(594,130872714015405558066536474),(595,1121529913046409397),(596,13282196222757367775272),(598,1053962164874338334),(599,12987016787981637378080),(604,1080992019110232232),(605,1117020816129196200),(606,1117024664621220008),(616,130305752514731),(618,2535581004225145997741678519263246),(619,1103515514604028102),(623,1121529913650503881),(624,9335174029561080512725),(626,13577366650333038239821),(627,13577853039091116417041),(628,307042076882487431396084695084),(629,871584747920421576047277326368),(630,1013430876934512797),(632,16643940382),(637,13892722831),(638,1135039063399415980),(639,1080994218401956012),(640,1135037413930541228),(641,76171182131349388753494155),(654,9335174032309725266120),(659,856711332602670283501880361034),(662,111225787599529899735916561),(663,127008761389222),(665,62266763611189267447152654),(666,106114953085096),(667,279798327561780294207553093649),(668,132502896582795),(673,16644882529),(674,1085492869623152800),(675,9298244509318241714379),(676,1134986279256711183),(682,1117027414004367540),(683,16242229386),(684,70730573000521916825854124),(688,213863065600102),(691,37783396411922745173442592),(692,1085487920612253835),(694,1058442681200550027),(695,117570471193471488694116358),(696,69521647356570215791575240),(697,1020099166546597742856454406176),(698,8929264588548772438173),(699,9187573051525080752306),(720,594269253753459172555980325003),(723,11812520075),(724,111230473644551594096066590),(728,133606300934345),(729,1139547611097038878),(730,8265123242997524987979),(731,1080992019110232231),(733,14351864145614343323654),(734,1089997565406093455),(736,1117024664621359281),(737,139104932790453),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,1661864000654606384),(742,1026944424058912928),(743,3547451),(744,11621863147636018077725),(745,72846193189350567685963915),(746,3318029),(748,16242229278),(749,1121529362753642697),(750,114363102224523),(751,134706416533715),(752,599233709661082708938058227726),(753,3416349),(754,864793389546553377),(755,3023135),(759,1292568830941724704),(760,238046415151118),(761,123616834470152191827386402),(762,1139547610023633080),(763,14499591248083033849922),(764,215512333041766),(765,136905574064312),(766,309517654212968340240143351840),(768,1135041812513849533),(769,127008761045097),(770,1058460275534569670),(772,34156139261156903793066016),(773,1135030266030170142),(774,23879015370781403396653070),(775,3383611),(776,3416379),(777,1080987069696835665),(778,3121467),(779,3350845),(780,1130563),(785,3547457),(786,3187015),(787,1292566082363932698),(788,224308426063974),(789,14647165200672710262850),(790,3219811),(791,8929264576999940276363),(792,15052993570294320398402),(793,3219787),(794,1950108670390173727),(795,1085492868750647503),(796,599233709661082708941414301710),(797,136902151209120),(798,1130526),(799,3023183),(801,3481935),(802,264946674421302465400494309390),(804,3187027),(806,15436169318),(807,297140974714950986839901093940),(808,297135835857880420980431011864),(809,15772000427),(810,14020088509201847386163),(811,11879686289),(813,3514715),(815,9187573055923462873261),(818,8965946380572113043576),(820,3023201),(821,2842945),(823,16107257968),(824,1121529914053157045),(825,12322933991431280402446),(826,3383655),(828,623996742093032377856596467912),(829,1121529913046401237),(830,136905506963637),(831,3416427),(832,3481963),(837,10470113308),(841,16644128888),(844,309519165923712737481087778833),(845,132505044336841),(846,127008761307274),(847,264946977058590268120166260767),(849,11585118278274758623261),(850,13614106986401413406737),(852,136905573990579),(853,1026919683100868776),(854,11806208973589243494429),(856,1878069771338743868),(857,123615100291544634567647238),(866,114859759342597481028821024),(883,1130520),(898,16174686381),(899,37781330205425513064038426),(911,8043645193034236928064),(914,1026944424931295389),(931,29319808829428677921341469),(933,12483379258),(935,12886032448),(937,11806208973589042167833),(941,14630862938),(943,15033516128),(946,132502896591017),(947,16174686353),(948,9298244509318241714380),(950,34155991687204313848217632),(954,9187573055923462873301),(956,1135006073687965820),(957,981870484633411611),(961,1085463728873414798),(962,1085463729074946190),(963,932356186829086859),(964,8633913992245169733770),(966,1085463728604979342),(1033,123314123386405014953541657),(1058,133605361385670),(1059,1589821252104241226),(1060,12322934001327489499206),(1061,125359158403281),(1062,113813011112078),(1063,34156139261164601313984526),(1064,3383583),(1066,136354878570574),(1070,1288079525166710815),(1071,136355549855841),(1072,932357836364963985),(1074,8264979067335235330075),(1075,136902151209136),(1076,12986944725439260139551),(1077,8486484160886587252763),(1079,194065950040078),(1080,8855473062466563088465),(1081,1080943081916342302),(1083,136355750314104),(1085,8523422702080093708430),(1086,103915594293390),(1087,1026937277300465809),(1088,8412670174545636294795),(1089,3547423),(1091,10551947470165694996494),(1092,123158188392481),(1093,981898531575742554),(1096,11806479192865622130736),(1097,1085463728873414795),(1098,132506722082992),(1100,127558852821167),(1101,8338793078423387160640),(1102,2398346971950310744078),(1103,3121505),(1104,1085491219751624864),(1106,3514721),(1107,127008761258150),(1108,1445708812874547232),(1112,1292586425543950368),(1114,3383643),(1115,2892123),(1118,16912564348),(1119,127007553347786),(1121,1026944424327389391),(1122,68915892971990466314748043),(1123,96218677321870),(1124,3416445),(1126,14315123807345938333762),(1127,29319845722916825407553568),(1128,12550758539),(1129,136355683762240),(1130,1085473625686343855),(1131,3383631),(1134,3416411),(1136,9298280537558256320614),(1137,1139547611231748312),(1139,24181431293125797785845777),(1141,127558852591791),(1142,8265082710607321956496),(1143,127005338452110),(1144,4612172457219889520669),(1145,1134992872366907451),(1146,8486340029205837258813),(1149,2398328957551801262094),(1150,842269899086766219),(1151,932347939015483531),(1152,623996742093032377854448730280),(1153,16443195571),(1154,106114617516174),(1155,1035930179346415643),(1159,3481969),(1160,1135030266030686301),(1161,1080987070167130256),(1162,3383659),(1163,11745214602),(1164,127008761307302),(1165,126458467917914),(1166,1135037413930401964),(1170,9187573055923462799573),(1171,73450766964291902237212876),(1174,15369437304),(1175,34458075586179676921987090),(1176,1085491220020134095),(1177,14020088508102268911676),(1178,136905573990505),(1179,13577366650333239574576),(1180,127007486197902),(1181,1026937277166223559),(1182,1026944424931451080),(1183,7084252354570109820987),(1184,72543814313632103021019278),(1185,8855301946026721869968),(1186,9335151509363249029277),(1187,125359426838732),(1188,1121521666642092236),(1189,136352328261805),(1190,936862535705018507),(1191,41875732786451682386022610691887317136),(1193,1058442130840731787),(1195,13577312604388663763017),(1200,936862535571259531),(1202,1013430876196315281),(1203,11806479192865420607517),(1204,127558852665510),(1205,1008905284121591904),(1207,13356005721448725102666),(1208,1121528813870252208),(1209,3394610777814538125343),(1212,3579064711049474465818),(1213,29319698112917294823981070),(1214,309519165813032273038830600224),(1215,1288061931168718877),(1216,12765709902292852490266),(1219,1121528813870399654),(1220,1121517817747382456),(1222,184170345390094),(1224,13577312604388730871887),(1225,13577312602188029493265),(1226,133055538405577),(1227,96218408640561),(1228,12987070831177165439005),(1229,126455716888743),(1232,12322934001327489499150),(1234,15975443353523779272733),(1236,1094501717541298383),(1237,104576695564619044209549341),(1239,34156139369260888311283782),(1240,1035946675645563080),(1242,136904768684201),(1243,75264635363109006095425736),(1244,136904298954960),(1245,127008761127081),(1246,136904701657257),(1247,1562802403186180128),(1248,130307229155533),(1251,8412584591307698479279),(1252,16711983329),(1253,1121530463808970968),(1254,66498742345067554189582476),(1256,9298280542513911234761),(1260,136904701575337),(1262,136903292166328),(1263,9187514500330804592840),(1264,3579082725447983947802),(1265,9298244509318174744777),(1266,127008090243279),(1267,4612203982417885093917),(1268,1121528814205984976),(1270,136905573990593),(1272,123708816728209),(1273,8412526042313250930856),(1275,1441249191900184608),(1276,32342160285471893740584991),(1277,24181431311140196295327761),(1278,34155069322960886986653713),(1280,34155069322960336895287313),(1281,98967590600734),(1283,4612208486017445355549),(1285,136904500256972),(1286,9187564041576979857568),(1287,864790096045736000),(1289,1094503917638443174),(1290,101716571013289),(1291,1103508916796039375),(1292,2398346976348357255194),(1293,1080977169931051089),(1294,34156139369251542462447686),(1296,1117012560865607769),(1299,1878069771875745852),(1300,13577366650333239771216),(1302,11806479192865622065184),(1303,1121528813870399704),(1308,1089990971088339142),(1309,132506655146185),(1310,1089998118048170185),(1311,136904701657289),(1313,623997044361412295409798979800),(1314,9187577558973266985127),(1315,9335174027362191507637),(1316,132506990485680),(1317,12322906976431257542726),(1319,12322906976431257542670),(1320,1288072926284996625),(1321,11806479192865622130720),(1322,12986944725439192760337),(1325,851283146326794409),(1327,136904298832075),(1328,544751652661609759083127242892),(1329,96216999387166),(1330,127558852501670),(1331,1085466478122491934),(1332,9335151509361906786461),(1333,828760199850746027),(1334,12987016787981905813536),(1336,1121528814205984944),(1338,136905372663977),(1340,132503232192542),(1341,8892357587952868196564),(1342,1085492868750647441),(1344,131957033476281),(1345,1135026959375114270),(1346,119860392050843),(1347,1013423729169260689),(1348,9298280541963685331113),(1349,136902151127206),(1350,1117024664621293736),(1353,66526963769374),(1356,70428415436174596618125454),(1359,9298212923638247186507),(1361,1049465171511754958),(1363,96768768655499),(1365,15771516958),(1366,15771574302),(1368,74962256293718159898493070),(1369,1080994218401956011),(1370,37783211921949165929889821),(1372,564568667813847565138505597096),(1375,623997044324487282614945054891),(1379,8744810635517526139046),(1381,133605361328329),(1385,16175112368),(1386,11843372707404541820988),(1387,309519165923789313519502458912),(1389,96768768565387),(1390,127007485902986),(1391,9150666051479267508390),(1392,15503843466),(1397,113811198697502),(1398,8412526041763293757582),(1400,1035926881885814886),(1401,36225235722844402671085378305479933969),(1402,38884381549102805915778324874065657998),(1403,1089998118584795305),(1404,16309338339),(1405,13355924648408021327914),(1406,9298244509318241714317),(1407,9298023757610624966720),(1409,927838292006977680),(1410,1058442681200779430),(1411,9150666051479267565736),(1413,62871780364736984255660168),(1414,68915893012529460567990439),(1417,68916372645885927302226058),(1418,124806650757288),(1419,1026923531391565992),(1420,1026919682631073959),(1421,9150566931049000927325),(1423,842272647530389643),(1424,96218407903275),(1425,10403045406),(1426,1040427732599791755),(1429,127005942497455),(1433,98967590600728),(1435,927840490828922958),(1437,86446239585456102966550542),(1439,136354475171936),(1440,85768014356507),(1441,136354072518746),(1444,810742502202146832),(1447,126450682830881),(1449,837770697841623155),(1450,123315045737123898500644930),(1451,111234162421339913628229664),(1452,12766061180315008196639),(1453,14020088512500382269497),(1454,616564265231213465769741877280),(1455,106390084321065885076029457),(1456,932341891634380939),(1457,1085497267669303441),(1458,8892393618398617657520),(1467,37782510941179011878092831),(1469,153824247165813226898073070772647151149090),(1471,8412728728488490205391),(1473,1094498969097773234),(1476,75264524628598617919791264),(1477,9187505493131415257245),(1483,127005942481071),(1484,1860036677842763807),(1485,1445705512124678175),(1486,27505460743210812423012383),(1488,8633913992795529773222),(1490,12685058214),(1491,127005405601849),(1493,119856431841313),(1494,9298276025712023183453),(1495,12550774955),(1496,11812520078),(1497,11812552870),(1498,11409866894),(1499,932341341543014539),(1500,66497856824778177679360139),(1502,1121528813870096557),(1503,15503540366),(1504,1026926829993615537),(1506,9298140900131283918875),(1508,842269349196734606),(1509,96218610016398),(1510,1026919682631098536),(1511,1507466),(1513,264946674384368444856428871694),(1514,34156139369260889183739936),(1515,9298140877039728304144),(1516,309517351944682983435171766286),(1518,118761350373577),(1519,1121528813870317752),(1522,136355683876942),(1525,851283145185796126),(1528,16644882462),(1530,539769061058762446553242501160),(1532,41875144472763757057525538908229812372),(1533,1945623766286172220),(1537,9335174030110903369933),(1539,11812552846),(1540,128658296430698),(1544,6510092321),(1545,981883686357368922),(1552,9298240005716868702286),(1554,940910601039015841510602686524),(1555,8965982360984378499136),(1556,133056343572544),(1559,136354878406714),(1561,16644980966),(1562,8117553796212875042955),(1566,131956831314032),(1569,133056343687246),(1575,8043618171433854951451),(1583,136354878668890),(1587,1163402),(1588,16644882619),(1589,12987070831177367224352),(1590,138553901154425),(1591,8855301943827094438029),(1593,72846414644858892733243558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce417882950e71 0xccc1398a1b04fe 0xbcc3ce427f80d6 0x16442c989a10f4e) (w 0x1ea4139839b072e 0x1ac363803f0f4a 0x422139c27f0e52 0x10a409d8535163e)) (q (w 0x7440e5800902d2 0x8b413982f5020a 0x70c11841d18016 0x8b417a80090276) (w 0x2312118c1d10016 0x291409d8273841a 0x72c0228563125a 0x2c11681c310ce))) (q (q (w 0x594140413b83a2 0x3fc09d8ba50336 0x70c02288670536 0x72c0d8800b045a) (w 0x3fe004823103a2 0x266c0cb814904e5 0x4ee2b1892d148a 0x4ec54582271781)) (q (w 0x3fc06a863b0536 0x2c1168563125a 0x1a944c940ff8396 0x1b4437987330fda) (w 0x1cf209dc8070f3e 0x101c09d815d07de 0x254c505801b0662 0x4dc26684d30b2e)))) (q (q (q (w 0x3541e5849d0936 0x18ec1c783050b02 0x70c4e389030cca 0x9c40d281b708d2) (w 0x2a2c1228009172e 0x158c496806b0666 0x72c082800b045a 0x3fe07f81dd01fe)) (q (w 0x24b40e28b0d11a9 0x8b417a80ff0ac6 0xd82082c0090016 0x3fc2c881c5172e) (w 0x4ee004800b045a 0x8344f684a70735 0x4ec236880311aa 0x2407f81c5172e))) (q (q (w 0x14d20cdc00b045a 0x4ec544819b061e 0x71414d88d504de 0x2c11680ff0012) (w 0xa6c18788d48277 0x2c1168009038a 0x2664345419b81fe 0x3444288661117a)) (q (w 0xa6c06a826f0c7a 0x4ec07f8009038a 0x114005822d0076 0x8344f683d10212) (w 0xa6c46a826f0502 0x8b40828009038a 0x6c60cd80ff0016 0x111c13681bd0a69))))) (q (q (q (q (w 0x235403583330362 0x2c11680ff0012 0xdfc03341b18336 0x1762033c01f1416) (w 0x112c3368883074a 0x5c42c885971222 0xf44036810900ce 0x2f34136820d13da)) (q (w 0x66c0d8819f120a 0x23541378563125a 0x71414d80d5172e 0x8b407f81050012) (w 0x55a033c13b0016 0xd44036c9df06f6 0x7141e98b9707ca 0x158c496806b0666))) (q (q (w 0x2c116806701fe 0x984368400b8012 0x11b410c857680cf 0x67428b8bbd0b22) (w 0x61c0c780090302 0x160c29889b080d7 0x1ac2c1854b16ca 0x63c5248bbd0266)) (q (w 0x277c31c406b830e 0x2f3c47f859b047e 0x6043c2803b1492 0x61c099812b04d2) (w 0x2ef40c780090b32 0x165c04040ff80d6 0x3042f0408188de 0x9041c88c430116)))) (q (q (q (w 0x224c56d804b1096 0x4cc098800b179e 0x1464040803b031a 0x63c004878500d6) (w 0xf940c38bbd0302 0x1b61ba806c820b 0x180413b85e10585 0x41403685830722)) (q (w 0x1e1401d806b0102 0x292400581330a32 0x240c38181031e 0x1145e7406d977a) (w 0x240c0878500da 0xccc18e859c80db 0x3fc005810500da 0x1e1428c806b0102))) (q (q (w 0x6040048bbd031e 0x12c2ab406d830e 0x4161e484048103 0x2b6c30081c90b06) (w 0x13c1c8838b11da 0x146452485bd0b1a 0x6040c78785030e 0x55c2024109977a)) (q (w 0x13c56d80271416 0x4241bd83870846 0x1464099858d04fa 0x6040c78785030e) (w 0x1e1403580ff0102 0x1b45de81810012 0x17943cf406b8016 0x1ecc38f845280db)))))) (q (q (q (q (q (w 0x35a040c7b50f6e 0x32207fc0d50186 0x2be05880af003a 0x1eb2061cbf90185) (w 0x22084c6eb044a 0xc6c395413b9792 0x60639887290e86 0x33a0c6c1dd0935)) (q (w 0x3fa0c7cb3b189e 0x2c2057c0d5015e 0xbcc18540b18046 0x1d0c3fe87af106e) (w 0x19c3cf40ff8fd6 0x19e39987db100a 0xec00481630345 0x66e54f87fc82c7))) (q (q (w 0x29c42a8bd30755 0x6de24987c28363 0x6f6045810d0191 0x1b020e1c6350d09) (w 0x716395873d0366 0x10343f541818302 0x259c33589aa8393 0x1c2412e87ae8397)) (q (w 0x2c406341d191e6 0x7243ec40b18036 0x83657f87b48393 0x3082113c1c10465) (w 0x8b6286850906b6 0x142118c2530bf9 0x1b42028c3bb1096 0x3cc38987b701e2)))) (q (q (q (w 0x1efc1ad87b281e3 0x7c61dd81f081e7 0xc7a119c35b0f51 0x5b42d042418382) (w 0x113c1aa8b54848b 0x8943a0426d8896 0xb4c04642718dca 0x18dc4b0869a811b)) (q (w 0x6fc50142738582 0xe0c21e427d8372 0x10e4143427f9716 0x1ae435a8623121e) (w 0xa6e55687408503 0xddc1be83870711 0xb0e4f885cd128e 0x1462178c55f0e71))) (q (q (w 0x1cfc236867d14f2 0xfdc4dc42f785e2 0xefc354430f8a22 0x26e41f284911706) (w 0xbdc1878a891406 0xbc439f85890cfa 0x65c00642f188da 0x151c1a3800914ce)) (q (w 0x25c425580350b66 0x14044dc42f185e2 0xbde4f480350b66 0xc3e28a85af07ed) (w 0x26e418784b506a1 0xbc639b82f105ee 0x2217bc0170b39 0x2fc443d831f95d6))))) (q (q (q (q (w 0xcc639b83e507be 0xed44618961117d 0x24ea1abc2c713ca 0x230c1a383490642) (w 0x2792190c3ed0e6e 0xd241b7884b012a 0xc845f882c71272 0x1caa190c31f0e6e)) (q (w 0x14f400580d5156a 0x161c2bf85cd043a 0x16c4493870317e2 0x108c3a183e31596) (w 0x108449e841f083a 0x101c39b8321002e 0x1444da8a028643 0xc8433884ab0cbe))) (q (q (w 0x144521436f8e6e 0x166439d40518956 0x232403a89330e52 0x186c30e860f116a) (w 0x14439e80d703b2 0x1cc4203836f0e7e 0x2c395825d127a 0x10c43a187250e06)) (q (w 0xd5c570436f8e6e 0x13c439f80170662 0xcc639b893d06de 0xed404a88c3117d) (w 0xf944508570812b 0xdbe19885d886af 0xd5c22b82f10b22 0xcc45f887370662)))) (q (q (q (w 0x13fa178c36f0642 0x9e2198c58b1382 0x8142c781df087a 0x11f42bc85b9051e) (w 0x2c4c0ef427982a6 0x141be88c31572 0x17d44dc815308fa 0x11f42188279007a)) (q (w 0x277a01ec4b10956 0x99444c42798746 0xaac09b8279027e 0x4c4158855506d2) (w 0x16342c7806103b6 0x116c2c485b908be 0xcf40c3818b0b16 0xb8428e8a8c84cb))) (q (q (w 0xada095c1330256 0x30ca13cc133132a 0x76c44c827907d2 0x16e4132812b0016) (w 0x16242c581370b1a 0x62c22d845f00c2 0x28e2030c705030e 0x10b4099843105b6)) (q (w 0x4ae03084210b12 0x18409585ab0afd 0x108451e8c328257 0x18409581330862) (w 0x11400440618b12 0x76e3bd8c4e8317 0x14da132c55f0c99 0x172c285427981ca))))))) (q (q (q (q (q (q (w 0xb86179884e851f 0x2b8219ec3d118d5 0xd5e45f8349004e 0x112a037c06f0f65) (w 0xa2c144844d011a 0x21442f1861b0cc2 0x5a046c2510bd2 0x147c4e8436f8b26)) (q (w 0xc4418c84c486ff 0x29c419389708623 0xe0e4dd8ade8633 0x1b6146889100d9) (w 0x1b220ccc1990011 0x39435e40bb8176 0x1e1a05dc0bb01c2 0xe2657082c70612))) (q (q (w 0x8362c985890419 0x1c5a1c7c0a707f9 0x294a1cbc82f04ba 0x18dc19143a79736) (w 0xf8e3c380088777 0x250a1f4c00b01ad 0x1a6439543ed825a 0x26e430943ef8e7a)) (q (w 0x135c51d43f3869a 0x137c3b482b705b2 0x24944e588e3056e 0x12ac56983191416) (w 0x2c6458a898685b3 0xd5e163835687ef 0x212c4d44401802e 0x107600b84010c6e)))) (q (q (q (w 0x22210c22b068d 0x7ec2c344298482 0xe7c4d841fb896e 0x26c2216c2ad07c2) (w 0x1a6435e443997ba 0xe7c246867a887b 0x111e0b488ee8883 0x65e01d81970911)) (q (w 0x8ea229c63f1325 0x1044308892f00ee 0xc2c2f482bb0826 0x35444381b10122) (w 0xccc17980170a8a 0x12c3494077814e 0x6dc5d680908363 0x115e3fd87411016))) (q (q (w 0x2c6c161c1010585 0x20ec13c81f70dbe 0x29c129845700ee 0x164c3d688430ff6) (w 0x207c3a085950b12 0x20b400587c31042 0x6c43f4803b106a 0x1e4c0d2819f107e)) (q (w 0x186c11e828b02b2 0x1f0c2f488510c22 0x1d0428f80cd0016 0x94c43b40779866) (w 0x10fa0d8c00b0f86 0x6c403b423d814e 0x24f203bc741047a 0x6c6506841f1712))))) (q (q (q (q (w 0x38a02ec05d08c1 0x2afa071c34b005a 0x19ac4c0423d8956 0xfc1c0441f945a) (w 0xda61b48604887f 0x28f4198803d0979 0x170201ec58d00c2 0x1d3a01ec03d07ca)) (q (w 0x15d408643318046 0x2e9410380bf0162 0x2c595813f0f72 0x65a00dc01b008a) (w 0xd7c05fc993093a 0x6c50781bb0f7e 0x243c32180750e16 0x17b430888dd1192))) (q (q (w 0x1ed405380d30bd2 0xc2c585970f8a 0x1143d986c90b22 0x1e5c3a7872b0096) (w 0xec5958a150b32 0xcc409f819d034a 0x46200dc00b11de 0x7b200dc01b02da)) (q (w 0x3446940758262 0x1ee4355811b048a 0x2c2c8801b027e 0x1644008801b00ea) (w 0x8bc46940758b32 0x6740fe81670d56 0x6c2c88075172e 0x2c3be813f0f72)))) (q (q (q (w 0x1d609381708037 0x36a069c01b004a 0x6c09b814d027e 0x2942098c00b0efa) (w 0x4c4469419781be 0x2bdc06981a105f2 0x6c09b813f0f72 0x34e123800b0efa)) (q (w 0xa42098c00b11a5 0x4fc3dc822905f2 0x4dc0698b2b1376 0x4c4005877d0036) (w 0x7b6229867281a7 0x12c02287b30d92 0x4c42b1889b0e9e 0xae444c849d0906))) (q (q (w 0xec00d8137029a 0x34c0ce81a511de 0x34e005877d027e 0x2c3be804b0e9d) (w 0x2c45ec870a8263 0x164c1b787c50f6a 0x81c37680df0b12 0x6ec2ca8005174a)) (q (w 0x1ee4395804f154e 0x55400587b30d92 0x34c098801b0f7a 0x556005877d027e) (w 0xf140588a7b0101 0x37c1e6836f0b26 0x82410386ed0796 0x6ec2ca8005174a)))))) (q (q (q (q (q (w 0x23ac0278539154e 0x1cac00d87b902aa 0x4c43be813f01a6 0x89a027c00b0d92) (w 0x2065958b9703d2 0x34c3be87b9009e 0x2a9c3a7404f8016 0x2c3be813f02ab)) (q (w 0x293c42287b483fb 0x7b434682b911ae 0xd7c24e8a811326 0x1f12122c6c90f7e) (w 0x235c34689370b12 0x91447582b90ce6 0x34c00d87bd034a 0x13c3df835f0efa))) (q (q (w 0x2c36481310f66 0x164c3da41fd83fa 0x136c4278c27048b 0x1efc3de85890f8a) (w 0x1efc1af81fd0282 0x6c09887b3009e 0x13e00586c901a6 0x190433f8afb0489)) (q (w 0x1eca098c2b90ce6 0x119c4758131058e 0x1efc0ef813d02a6 0x1b24069801b0f7a) (w 0x684477817f02b2 0x2c3be813f009e 0x220c068872a8263 0xf6c07c844f0cda)))) (q (q (q (w 0x151207cc00b06ba 0x2c3dc836f14c2 0x1943d980f90f6e 0x2e943648029003e) (w 0x1bb433887c3040e 0x70450787b90102 0x684477817f0262 0x1df4069813f009e)) (q (w 0x13c47781190016 0x1caa00fc00b0efa 0x46403287b3007e 0x1b2400f803b11de) (w 0x2bea00fc00b0efa 0x1ed43d980af0386 0xb42c9893906de 0x1143cb88ef02b2))) (q (q (w 0x1ef408e85950e56 0x119c1038ba50036 0x2cac114813f0706 0x6fc50780d303d2) (w 0x2c3be81c70372 0x1df409f8155003e 0x2ef413d401f8016 0x1962ae86f6809f)) (q (w 0x34e1f280af8dfe 0x34c45f83010dcd 0x1bd437788c3128e 0x156c00140d387be) (w 0xf9437f859101f3 0x4f607c86fe8263 0xf9437f859501f1 0x5562c980028283))))) (q (q (q (q (w 0x5fe1f286ff0ab6 0xf9437f858901f1 0x91616186bc83fb 0x1b8c372803f17b1) (w 0x3544b281030d7a 0x146431189f68207 0x2741fc84d90cba 0x276129841511e2)) (q (w 0x91421f821d0101 0x2404e86e30dca 0x3542ce81030dda 0x50437589470a8a) (w 0x34c0bf86f105e6 0x7f438081310df2 0x40e37a83df00fa 0x1f4081840101f1))) (q (q (w 0xf9437f83df0dea 0x2d6c14740f982fe 0x7c12981b30502 0x1b8c16186bd06be) (w 0x3e437d84db11e2 0x1bc417981fd0e02 0x1bd40a086eb02fe 0x4c437c83e50dfe)) (q (w 0xf9437f806501a6 0x29ec1cf843880cb 0x1b9a069c93108b6 0xab413940f984e6) (w 0x1bd4069839a8207 0x1b92098c6f700ca 0x50606a888314a2 0x4c42b8836f13a1)))) (q (q (q (w 0x4c605780650dea 0x3e637a82ad01f1 0xd1c373804b0dd1 0xdd407c82b714be) (w 0x3e605786f50262 0x160c10a8af91705 0x4c449880f9077e 0x1bdc1cd80af00ca)) (q (w 0x4c61ba835681f3 0x28e20bfc8450839 0xf3c1da817f0402 0x156c37f417f88b6) (w 0x10040018a4303fb 0x116c0bf82c5127a 0x5fe03280f90dea 0x1baa0f0c1e11655))) (q (q (w 0x2fec12b82018b32 0x80210ac4150282 0x13b437686e5087e 0x4c437782150dc6) (w 0x5fc1c386bd01f2 0x19422f80d50e02 0x4dc10b89868403 0x290c10e853d0402)) (q (w 0x1bd409e8bdf1396 0x7f209ec06501f2 0x19407c8137145e 0x4f437885970006) (w 0x117c0a08646827b 0x164c37880171496 0x164437780650df2 0x4f41cf83cf0572)))))))) (q (q (q (q (q (q (q (w 0xd341c3807d0d7a 0x1bd407c813102fe 0x4c62c480f980ca 0x4c409ec39b0ded) (w 0x5fe2c680f88283 0x10c453d803303f9 0x19407c86f5147a 0x4c40bf80030282)) (q (w 0x35c2ba845e81f3 0x4c603286f501aa 0x4942bf8a17129d 0x6cc1a6897d093a) (w 0xb0c2ba86bd08b6 0x186c428897f0dc6 0x1bd4380825303b2 0x1bb407c86fb00ca))) (q (q (w 0x4c42ad86ff0dca 0x506001855f0dee 0x143424e88990dd1 0x1bb407c86fb0366) (w 0xa345d3800882ff 0x4dc0bf86970c46 0x116c2c581b3069a 0x1bd416184350d7a)) (q (w 0x4c437680f90df6 0x27642e18b3300c2 0x21444bf406180ca 0x1b8c12881d90c36) (w 0x1bfc098814100c2 0x1bb42af855b0dee 0x18637580030dca 0x1bd406b80e50489)))) (q (q (q (w 0x1002098c6e50dda 0x12c415b893d064a 0x94c2038b5d0882 0x5fe2c986f08283) (w 0xdf437786bd087e 0x161c2a5821d16fe 0x4c437286f50afe 0x116c37686eb00c2)) (q (w 0x6cc35e41fd80ca 0x1274220897d06fa 0x50422d834d03fa 0x1bb437a85890e02) (w 0x1bec03081310dd6 0x1be20a0c06501f2 0x142458384db08d6 0x2a9c48781a502a6))) (q (q (w 0x76409f86e70c3e 0x127437d86ed04a6 0x7f62c4870082a7 0x18409880f902a6) (w 0x1820a0c1410dd6 0xcb40bf41538b12 0x119c48a86f90dde 0x226430d8a1312d2)) (q (w 0x1c0412981d9027e 0x1bac376814102a6 0x3e437d80610262 0x2be05781418dd2) (w 0x4e6129813914a5 0xad45bf840703fa 0x1bd430d86af015e 0x1bac37680f900ca))))) (q (q (q (q (w 0x2be0a0813100c2 0x12c3788b59068d 0x230c20386e70b26 0x1b9437a82b516fe) (w 0x19407c80610dd6 0x2bc45a80090282 0xd341be843c815f 0xdbc2c4845b0e02)) (q (w 0xad405785910df2 0x1bb437a855d0dfe 0x3e437d81310dd6 0x1840a086f700ca) (w 0x2792057c59500c3 0x166437c4095812a 0x25437781f70263 0x1bec03286f5147a))) (q (q (w 0x1bc4203806101f2 0x2560578701027a 0x334428861b03b1 0x108c06b839b0dee) (w 0x1b9437680af012a 0x23244998130812b 0x101c37d81d90c3a 0x108c06b813d0e02)) (q (w 0x4c603086ed01f2 0xb6c2ad81250dfd 0x1b8c392842f1472 0xc09886f10136) (w 0x25437280650dea 0x15d409e4095815e 0x25412e86e3015e 0x163c37686f50e02)))) (q (q (q (w 0x163c030409580c2 0x87409f82f48137 0x1a5c311828d0012 0x22098c1b3126e) (w 0x1af402d86e7088e 0x1bfc2cc86f90262 0xc1cd855b0dee 0x117c1a680d5015e)) (q (w 0x1bec03086ed08b6 0x25404d870101f2 0x1594284406180ca 0xa0430f85a5121e) (w 0x2c03040658516 0x102420588cc812b 0x2be60886f28137 0x3e6057800b0dd9))) (q (q (w 0x1fa2098c59702f5 0x151209ec6df007e 0xa0a0c2a9075a 0xdd41a341538b2a) (w 0xab416d83ba82f7 0x1624001417f8976 0x16544778c3283ef 0x806349804b03fb)) (q (w 0x8563498b2518d1 0x17b44878643017d 0x174c41d835f01a2 0x69401d813f1042) (w 0x1d0402286df01ca 0x296c11a40bf803e 0x2fc1248b2b174a 0x2c0fe813f033a)))))) (q (q (q (q (q (w 0x1a4c10a82010fd2 0x5a408c40bf98d2 0x1a41fb40bf817e 0x7c3dd4069806a) (w 0x18e031800882d3 0x1b0439480f707dd 0x7f6372872b0e86 0x2eac3678af30fed)) (q (w 0x1af2100c7b50ffa 0x1b9210ac6c101c2 0x85610a80f701ca 0x8d605382530475) (w 0xa5a122c1bb1609 0x22c4528424784a6 0x1634281425186ba 0xc1c2158c3484af))) (q (q (w 0x88c07780f884e7 0x95c41382730e2e 0x166c2c687a5105e 0x21341a6887f073a) (w 0x20445438803068e 0x15a44148307008e 0x2a4c3a040ef8012 0x95e1d0800281f3)) (q (w 0xa0f4c1e90005 0x164400142818a9a 0xa462358002851f 0xe8a09bc51f026d) (w 0xe7c00142a98a3e 0xc0628f859c858b 0x234a198c54b0005 0x147c092435f8a3e)))) (q (q (q (w 0xe0e28f8a38824b 0xa1cdc9250005 0x147c16f439f8eea 0xe8628f899485bf) (w 0x176a043c0870005 0x147c16e43a38a3e 0xeb628f840285bb 0x310a1ddc51f1865)) (q (w 0x147c5f243bf8a3e 0x6ae28f81aa87b7 0xa1f7c51f1851 0x147c57b42b5856a) (w 0x5e00b800287f3 0xdb21ffc51f07fd 0x147c008436d8a3e 0x100647180028023))) (q (q (w 0xa1b0c51f06c1 0x147c11f44038ce2 0x107632f8002847f 0x177a217c51f0c5d) (w 0x19f4001443d8a3e 0xc8619080028883 0x1421b7c36f0005 0x83400140518a3e)) (q (w 0x1de03b8002841b 0xa16cc2d90005 0x147c01e442d885a 0x111e28f8574807b) (w 0xa040c0810005 0x147c09840d381a6 0xe03480028263 0x1612034c3b30551))))) (q (q (q (q (w 0x6e400243b387a2 0x174435141bf837e 0x694252866c889f 0x2ee2229c8cf0896) (w 0x70c26444578052 0x1e9439c82f3169e 0x70e2af87f30f76 0x148411c86150b49)) (q (w 0x195411c44678a56 0x1a1448a85cf0d5e 0x20bc1298467098e 0x1eec2cd858d0f4a) (w 0xefa11cc55f0016 0x70e00581590386 0x10341fa85230b45 0xaac19383511006))) (q (q (w 0x70c2c7891d105e 0x1a0c48a865b0d5e 0x8e43f982f30992 0x61423f855f0776) (w 0x13640ac84cf077e 0x8e615489b08387 0x70e26781c31811 0xef42888305160d)) (q (w 0x5341fc81a10796 0x9409b813f1132 0x70c267818502de 0x26920e1c11911a2) (w 0x132400f868507d2 0x1e6c38482f3185e 0xf2c22d42ab8f4e 0x14441e388eb1222)))) (q (q (q (w 0x4fc00f8ac7034a 0x1c1c0ea43c789b2 0x24040d283e91682 0x247419384fd078e) (w 0x140410384570556 0x7dc0a583bd040a 0x5540c2817102de 0x56426781c302a6)) (q (w 0x1f12155c00b09b2 0x2c31183e90d5a 0x66c39084c90d0a 0xaac3d788370fd6) (w 0x115c0aa815909b2 0x5c40fb8501040e 0x5bc0a583bd040a 0x70c0a984cf030a))) (q (q (w 0x13f41e3891a82b3 0x1e743fe891d064e 0x1404103845702b2 0xef4102817103ee) (w 0x133c0c2816f0296 0x52e0e1815502a6 0xef448081e914d5 0x5c423f85390102)) (q (w 0x7dc27e815302de 0x52c0f4c185099e 0x8740f4414b8386 0x5620a5c1c30296) (w 0x52c3fd81e9043a 0x11020a5c1c302aa 0xef40acc40308da 0x13f4193814b0482))))))) (q (q (q (q (q (q (w 0x54c0fb816f123a 0x52e0c284cf0386 0x24741b585dd0231 0x5be0c284cf0296) (w 0x52c26880251271 0x6140b7858f02e2 0xebc1dd4025899e 0x177428782bd004a)) (q (w 0x163c0fb84f302e2 0x614267847f02de 0x17740b840258296 0x2acc27e83270b1e) (w 0x133c0c2814b004a 0x16345a181f6804b 0x1c4413f86ce8297 0x5d407680f70fda))) (q (q (w 0x1bc43da87f101aa 0x3de096849681db 0x1db2096c55f03ed 0x6940dc803d0c26) (w 0x1254445849d0526 0x52c1148c1301da 0x2c3da821d07f2 0x4dc24d858f0fee)) (q (w 0x4b43f9858b03ee 0x1fcc0ee80090b1a 0x1fca01ec58d025a 0x3b62c6812d03ba) (w 0x3b424d80db16a5 0x52c09687f3007a 0x7dc09b858d0b1e 0xd945bd403d8b16)))) (q (q (q (w 0x3b627c8a6881b7 0x2182057c0fb015d 0xe3400486d705d6 0x111420781b30fc2) (w 0x2bc407687170e8e 0x200c15b80f7045e 0x209c3d288290e72 0xa0c075812d1022)) (q (w 0xf941f383d1007a 0x163c2bd858b07c2 0x157c00587ba81db 0x3b60fb80ed01f7) (w 0x4b650780af12d5 0x7dc2c780f716a5 0x7dc09b852f01da 0x61c13d40ed8b16))) (q (q (w 0x5be26d82e08297 0x5a0b8ca270c39 0xe1416b41758846 0x61627a82fd096a) (w 0x25c20c3c16516c1 0x8241fb41b9838e 0x7040dd8bdf1396 0x74449f87c48383)) (q (w 0x188c35781388387 0x11f423d826283d3 0x8144e48298840b 0x11ec44c82ee840b) (w 0x4d4099812f08fa 0xa0e0a9800904f7 0xc6c3f8829507d5 0x71c36a838b01fa))))) (q (q (q (q (w 0x1454569834d034a 0x11fc23e82b3055e 0x1de41028801141e 0x1e8c09a8133025e) (w 0xfaa149c0090506 0x2b4c0e3838b0abe 0xacc15780090a2a 0x7dc102847f08fa)) (q (w 0x81419f42938526 0x2413d81f6852b 0x2413d828e8557 0x112c10e83b2855f) (w 0x1adc31188a514a6 0x103414a89330d72 0x120414c81550fe2 0x2064102880108fa))) (q (q (w 0xaac3bc82530526 0x4cc09a812f141e 0x9ec15788150f46 0x2423e847b1132) (w 0xc82097c00b0506 0x2fc44dc82f10206 0x18f44618357025e 0xc1c1f14133825e)) (q (w 0x18f41e681330706 0x17ec13841338792 0x24d43a04135843a 0x71409a855b0eda) (w 0x116c1a68377042a 0xedc1da89310e7a 0x2c3958133058a 0x77421741338792)))) (q (q (q (w 0xd5c4e58393008e 0x157c2ad87390e82 0xab415882c5076e 0x4d61e4863d0266) (w 0xd0a102c8470899 0x40e09781031102 0x9d6097887f04e9 0x9d443981f703f9)) (q (w 0xc24154873b02a6 0x2c0998733060e 0xf3431e81350206 0x40e1e6863d07c6) (w 0x23ea099c4fb0695 0x67410e8135834a 0x13410a81fd979e 0xf8c08b81190e9e))) (q (q (w 0x40c099800b0076 0x29c0c941338696 0x10ec0de419390ba 0x7dc16282670882) (w 0x220c1d2855f185e 0x4bc00580bb0cba 0x4341dc88c284eb 0x76c2038527018e)) (q (w 0x4bc1ca83fd07ea 0x31c13a87a4818f 0x2c05d83950326 0x18dc0fb8200818f) (w 0x1fcc2af8153058a 0x4bc1a6800b0fea 0x21f42208b188403 0x31c3d2855f185e)))))) (q (q (q (q (q (w 0xe5400580bb0326 0x24c459f40c7825e 0xed42c281df0a86 0x9241c1843d10fa) (w 0x2e410080c702a6 0xd245db8a990042 0x68c10c821708da 0xb401588ef033e)) (q (w 0xf2448b83070612 0x4cc175800b0012 0x7f4026402b8206 0x9c08b81190e9e) (w 0x2c05d802b0076 0x319a013c1330206 0x2ed2015c02709f6 0xac0138047042e))) (q (q (w 0xae099802b005a 0x16dc2c2854306c1 0xedc1e48bb5177e 0x21fc1bc8373058a) (w 0x11c015834906ee 0x4bc099802d004e 0x9e1e6802b179e 0xae0e181d10f2d)) (q (w 0x11e3fe81930f5d 0x2d7a026c21d0435 0x31e1b389370cd2 0xada081c12f0585) (w 0x4bc2184119825e 0x70e09788c28267 0x1f20e8c12f128d 0x4bc4db407d825e)))) (q (q (q (w 0x806097894883fb 0x282a002c12f0009 0x4bc2a24219825e 0x9d6097842a8437) (w 0xdf213dc12f086d 0x4bc4f94283825e 0xa560978b168527 0x2f320c8c12f0321)) (q (w 0x4bc3924299825e 0x83e097820e8557 0x2bb2157c12f14f9 0x4bc2b842b3825e) (w 0x55e0978156856f 0xbe2134c12f04d1 0x4bc1a842bd825e 0xb5e097887e8587))) (q (q (w 0x2c62170c12f0ab1 0x4bc1e042ef825e 0x5e6097817885e3 0x99a17cc12f075d) (w 0x4bc13f4267825e 0x89e097822684ff 0xfda028c12f00a1 0x4bc5bf42fd825e)) (q (w 0x6c609781b08613 0x502190c12f1419 0x4bc0694141825e 0xb9609782e481a7) (w 0x111a0bfc12f02fd 0x4bc0404327825e 0xe09780028103 0x6fa139c12f04e5))))) (q (q (q (q (w 0x4bc0e041bf825e 0x70601389e4825f 0xcfe150829f071d 0x296150829f0149) (w 0x7421a1c3e50381 0xcfc39641d186d2 0xd2e2ae87d48693 0x2224052840d137d)) (q (w 0x10740e6834d0f96 0x29d43eb82fd0006 0x12ac201839b0802 0xd460aa87c90016) (w 0x816150829f0409 0x10341abc1f70fad 0x1b2c07e820506cb 0x1ec403e82af0f96))) (q (q (w 0xd340aa87c90016 0x5541b287c881fb 0xd94057820486cb 0x1f2400587b10886) (w 0xa3c3e7420582aa 0x5543e4829d1496 0x190446e834886cb 0x1f1c0a9879906ca)) (q (w 0x1f2410287cb06ea 0x159a1b2c34d02aa 0x3a43964369881a 0x5543e4840d0ace) (w 0xdce00587b104a6 0xaac06a809d0e19 0x1f2c22d846313c6 0xa3c0fb87d706e6)))) (q (q (q (w 0x1ec414f81530f32 0x1f540aa87c90016 0xd221a8c36506a2 0xa1c1a4c61b116a) (w 0x204639821d034a 0x1e64129877f027e 0x1f5c00587b102a6 0xa1e14781550f92)) (q (w 0xd4410283df0f95 0x7dc14380fd069a 0x8162ae87cc81fb 0x1e64057833d0271) (w 0x1abc10287d502a6 0x197445a86230cc2 0x7dc3eb80a5081a 0x5543e4800b0f62))) (q (q (w 0x7a2052c7cb01fa 0x228432e88b501aa 0x34c203801707ea 0x1ec4150829f07ca) (w 0x3f40aa87c90016 0xd2c0fb87d7014a 0x54c3cc80fd0f9a 0x1f3c4b78356814b)) (q (w 0x2943e882a3053e 0xcfc32c8681051e 0x1f240a987990e5a 0x157c3e640a582aa) (w 0x143207ec0a5015f 0x19fc34684cb1642 0x21241ad864111ae 0x261c16387d10f8e))))))))) (q (q (q (q (q (q (q (q (w 0xa7c14e855b0faa 0x53409f87cb0546 0x12fc09b8899093a 0x4e607e877f014a) (w 0x220c146837101a1 0xcec3e341e98c46 0x5b4477803b0096 0x2b720b6c29f053a)) (q (w 0x1e343654205827e 0xfc143c03b0fa2 0x8143e3833b1092 0xa7c14e864702da) (w 0x1dfc09f872d0f96 0x5b609c87cf01fa 0xcec424835d050d 0x81614f829d066a))) (q (q (w 0x1f4402c835b0a19 0xa2c127828d03de 0x440d282bd0f1a 0x5ac0d086cb0f32) (w 0x1d4401d803f11de 0x1ec439680e9054a 0x188c09c87cf0906 0x156c46b868d02da)) (q (w 0x1dfc07e813f040a 0x344052800b0f96 0x2c3d8872d01d2 0x4e60b688830f96) (w 0xec48c842f0239 0x220c09c87c701a2 0x2943bf813f02da 0x2c3d8872d01d2)))) (q (q (q (w 0xfa2074c0fd0f96 0x2941f2845f064e 0x1f5207ec0e901aa 0x1b2a09cc0a50ab6) (w 0x6940d981a100b6 0x3545a9821d0eda 0x116c22f8305069a 0x127409987d101da)) (q (w 0x4dc44c88a7130e 0x29400587b10b16 0x16e3bf813f01d2 0x1a1431180fd03b1) (w 0x4dc4c387d112de 0x1ec4151829f0f9e 0x1dfc09f80a50016 0x3f41a481d88267))) (q (q (w 0x165c3e4800b0f62 0x16c3eb82530266 0x1e6409c800b0f62 0x5ba02dc0a5015e) (w 0x2cc0d2832707e6 0x2a9c3e8870d02c6 0x1f24255825d000a 0x4cc30c89d9060a)) (q (w 0x166c3eb8a650f9e 0x4fc2c7859907ca 0x2c3d8855f0f9a 0x4e43bf80e9014a) (w 0x2462057c7c700b6 0x157c3e680b3827e 0x166409b877f014a 0x16e05780a500b6))))) (q (q (q (q (w 0x26e2052c55f02d1 0xabc28c40af8506 0x3f62f780ce81d3 0x3ac06b81030429) (w 0x4e631380cc8267 0x1bb436480df0e55 0x21cc0c040df842a 0x5a608186e082c7)) (q (w 0x4920b5c1bb0921 0x220b6c9710722 0x50c03941818372 0x188c2e7828b0512) (w 0x10344548a5280e7 0x6e60fb883c8287 0x5de179817715f5 0x171a0f7c05b0b89))) (q (q (w 0x16c315420580b6 0xa1e02d88cc84bb 0x17da14ec05b0c61 0x16c2dd429f80b6) (w 0xa8e02d864e8543 0x2d52152c05b0d65 0x16c2b7432780b6 0xcee02d84e8866b)) (q (w 0x194219ec05b1025 0x16c049433f80b6 0x36e02d80da8127 0x232136c05b04d9) (w 0x16c04d408d80b6 0x26e025866e80b7 0xbe2073c0e704a1 0xdd40bc425184de)))) (q (q (q (w 0x2a9c289834682f3 0x2409f804b1132 0x9be1838155026e 0x1a6c139c02704e5) (w 0xc1c21042f9860e 0x19b4441849e8693 0x200c20d80f1089a 0x1c5c1a4834d06ea)) (q (w 0x157c3d2882f05f2 0x9bc2b481550016 0x20ba078c5970b36 0x157c60486d70d32) (w 0xd341f784a3187a 0x2447782110a06 0xa400580f102aa 0x3ba00ec01d0046))) (q (q (w 0xa40aa88ef0abe 0x35c00e80090046 0x77c553401d8016 0x4fc55889bd02ca) (w 0x77a077c00b11de 0x23a108c00b0022 0xb842db83bb0452 0x23e0b28211154e)) (q (w 0xbc4638c6f16c1 0x1e1c42680ef011e 0x165c09b800b060e 0x8ac078800902aa) (w 0x217c1b0402f803a 0xc1c1ce840503e2 0x213449c811902aa 0xbc0048861150e)))))) (q (q (q (q (q (w 0x3c4183801d0456 0x12c4268272803b 0x166c004801d060e 0xbe47f8008803b) (w 0x20ba00ec58d0039 0x95c07f408f8abe 0x4fc00640ef872a 0x6ec10b819c801b)) (q (w 0x210c114822f0ef2 0x22f2078c82f0aba 0x8bc3bc80f102ca 0x3c6417855d1086) (w 0xb9424889dd0715 0xdbc21684f701de 0x224c0c381910076 0x6ec03581330f0a))) (q (q (w 0x2f3c29c800502ca 0x1f140a9815901e2 0x20bc2ae88430016 0x12ac097816c80d7) (w 0x4fc024878c81df 0xe1c05e40498012 0x1c0205ec28f02a6 0xf4410e864900e2)) (q (w 0xea418b8081050e 0xc2c1ac83530012 0x152407289fb0122 0x20dc0cd80bd0dc2) (w 0x2c3e28823051e 0x54c5e287fd0f5e 0x1aa038c7eb0e86 0x2f5205ec009051e)))) (q (q (q (w 0xb5402c40e589b6 0xa2c14684af03ea 0x3f2078c61b0cc2 0xaf410e88ef0076) (w 0x4fc00881a516a6 0x3fe0e983dc8023 0x6a4254833b1321 0x5f40784133835e)) (q (w 0x4cc145850d0a16 0xafc42880010c36 0xfc43128677019e 0x1134143829f081a) (w 0xce419b8a4f05d2 0x17c4323866d0d2e 0x61ad83d907aa 0x1a5c525833b0a15))) (q (q (w 0x217412f41338c8e 0x220c145828d043e 0x332099c1330c46 0x12a4050850d0bce) (w 0x4cc08f8121040a 0x189430b8677057e 0x102c02d833d053e 0xf641ea840d081e)) (q (w 0x4021804106b6 0x113445b82ec8143 0x1fc03c85ea823f 0x1fe097800880f3) (w 0x4863da80a70f2d 0x2204ac0950de5 0x2f5c368412f88f2 0x35c08180de8267))))) (q (q (q (q (w 0x54415e416581d6 0x240a8c1a10346 0x5f60df800882db 0x9e1608027079d) (w 0x272a0b2c00b02c9 0x19b20d0cbdf0412 0x6945d041a3868a 0x6fe43287ec8377)) (q (w 0x4f20e9c3f9160d 0x183209ec03b0f1a 0x20d40a682f30572 0x91c42141f1826e) (w 0x4fc09e81f10b16 0x1eb400480a70666 0xd7c3fd880b036e 0x1d40ce41b78ab6))) (q (q (w 0x1b1c0e381f5954e 0x4fc14787a70762 0x8160df80a7178a 0x1b1c048803b0f19) (w 0x103414781110f4e 0x2463cf87af027e 0x87407e81a503e9 0x1b6409989f883eb)) (q (w 0x7d401d803f0f1a 0x4fc00f8081051e 0x6dc0fb82050122 0x342048c1650012) (w 0xa9450c41338086 0x22941eb83270266 0xa2430d862110a2 0x1fbc3ac8081043a)))) (q (q (q (w 0x1ff43ce82530ff6 0x1ff412985670012 0x1ed43fd879d03ee 0x6dc04887ed01b2) (w 0x3662ad87ac8123 0x162c09f813d03e1 0x29c004855b0666 0x265c34941b781b2)) (q (w 0x2409f813d113a 0xd7c09ec84304a6 0x3640db83330ab6 0xfc09a41b782ca) (w 0x40c4a586c71742 0x4d610e813f0f2e 0x87409a81cb0e11 0x243d387970102))) (q (q (w 0x6dc14781f70f5e 0x8741d341358122 0x7dc00f808100e2 0x6dc09a80090666) (w 0x96404040718122 0xb441554135827e 0xe1c2308463086a 0x1c406a80bb07d2)) (q (w 0x1c604881b7051e 0x3863da80e10de1 0x40c37881970d9d 0x294c30d8851074a) (w 0x1ff40708081043a 0x2443fd855b03ee 0x2403887b50f3a 0x8d410e81e080e3))))))) (q (q (q (q (q (q (w 0x21742f48611074e 0x3860e382e28123 0x220dbc07107b5 0x162c09b81b70166) (w 0x6de04880088167 0x156c1af87ad1086 0x6dc40640b38166 0x78605981f68397)) (q (w 0x1ecc0f8c1b70fd5 0x7860f080710f36 0x47402580e311dd 0xb1c004804b829a) (w 0x2cc0f0828f01c7 0x76c0158a188167 0xa3c163804a83c3 0x1c400487d91686))) (q (q (w 0x12405d404b8166 0x126038804b00de 0x74a025c45111dd 0x210a037c00906da) (w 0x1bc00480910ab6 0x1be02480d91686 0x1c60e082c703a1 0x1be1af816500dd)) (q (w 0x1fdc00480910371 0x2ce03780490f52 0x13ac05dc1e90cd9 0x1e7c004813f0212) (w 0x3c428641b98f36 0x17cc31440f186b6 0x764127824d01e2 0x17b4428890f0c36)))) (q (q (q (w 0x1fa4405848310ba 0x1d2078c81f0ee6 0xcec0ce8aa7097e 0x6940d48991027e) (w 0x15cc204856b0012 0x29b425783d716ee 0x19842f6890f06b6 0x203203ac85d10a2)) (q (w 0x1d40ec825303ee 0x3c442e88510c36 0x7dc3f540758372 0x2e6430d81d904a6) (w 0x1d60dc807501e3 0x288411280bb095d 0x2409f87fb0de2 0x1bc03a87d90fda))) (q (q (w 0x40c0f040758166 0x7dc08484550d8e 0x2ee03780750166 0x7644fe81690055) (w 0x2cc04881f70336 0x29c0378075051e 0x214430d80090176 0x1e6a03ac0bb10ba)) (q (w 0x1d6037807501e2 0x136c55381a500c9 0x7dc3fe875b04a6 0x1fd43fd879d027e) (w 0x2cc03a8009051e 0xa44071407580de 0x1d40e082c70196 0x59400f804900de))))) (q (q (q (q (w 0xd3c20c844c8093 0x172419e826c80df 0x12203ac06f043e 0x74c00440b38b2e) (w 0x16342ad813c8177 0xb43c440cb81b2 0x32c02440d991de 0x3c609b80ba8197)) (q (w 0x25fa059c0cb0166 0x32e04c841b011a 0x2ce1af81650165 0x426024801d0d25) (w 0x42209ec01d0d39 0x22059c0b30ab6 0x55402440e181c2 0x47409e40498166))) (q (q (w 0x26450c40b3803a 0x20604080088133 0x22d446481ff0469 0x94c30d861d0c1e) (w 0xc4426e85068213 0x5a60b88288827b 0x30ba0b8c0490775 0x29c62f41b98092)) (q (w 0x12414780768383 0x7da0e8c1b902e2 0x1240e88c6d02e2 0x74e0b8828e83a3) (w 0x73e1298369039d 0x1b5a0bdc67902f5 0x1c5c1128103087e 0x86c22c809d012a)))) (q (q (q (w 0x40c38b409581a6 0x136c13c88f10dae 0xbcc00b809506c6 0x15743f982530666) (w 0x5ec115864c812b 0x2761ba83230582 0x2a1c0cf802d122d 0x6cc36b800909f6)) (q (w 0xd8c26d8065034a 0xda404a8855013a 0x1dc2ae87f3039e 0x704129859f0756) (w 0x74c0e880490372 0x5c40aa402d82e2 0x234067402d805a 0x12401681d480ef))) (q (q (w 0x75c5ef402d82ca 0x27a4277821901de 0x11ca024c03512e2 0x20343f586e1178a) (w 0x28b452886c6811b 0x1fb204ac6231106 0x276434879f036e 0x188c04a8a2d0f35)) (q (w 0xf44046809d0cda 0xe4418c8125034a 0x1241a682df0716 0x12601684ab0b16) (w 0x13bc17e82190341 0x25601a89e901fe 0x29d402f805705f9 0x8241e181e1009e)))))) (q (q (q (q (q (w 0xf845ef89cb043a 0x25416f82af00a2 0x126024802d0b16 0xce10c80330231) (w 0x524523870505dd 0xc6460184f3064a 0x261c2558a3f0066 0x12409b8301005a)) (q (w 0xe0fd80028067 0x1874488802b0d61 0x874103806d0192 0x126140845d0b02) (w 0x434024842905f9 0x69457e81f3006a 0xa3c4f484d912e2 0xf4404684ab03ee))) (q (q (w 0xe01681f70006 0xb4019807f05b1 0x1e6c1d887a6806b 0x69451686c70f3a) (w 0x46433683190c46 0xf44168808d10d2 0xd341c88067006a 0xcc14781f70006)) (q (w 0x6040164003805a 0xf841cd40358006 0xcc0018035055e 0x235c3394003805a) (w 0xd609b82628067 0x1db405640498b16 0xfb45a98011043a 0x2409f8b03034a)))) (q (q (q (w 0x4624e80030c26 0xfb401d832f16a5 0x2264581804b034a 0x4dc44c404f827e) (w 0xc0088009009e 0x2409f80ec8023 0x49c0dd88fa809f 0x54410e803b008a)) (q (w 0x242c5813f16a6 0x14602785c3008b 0x17cc1cc81e300f1 0x16c14e82a1019a) (w 0x10c08f80a10816 0xf6400083d50082 0x1060b382988003 0xb400180510021))) (q (q (w 0x20f40db87a88023 0x4240ec405186b6 0x1e6c3f581c904a6 0x146195805100bf) (w 0x19e3cf81cb0fd9 0x13942f9833d0dd5 0x1b63a487a10a1a 0x16423a81af0519)) (q (w 0x120c2b1806d05aa 0x1660ec825b0e92 0x2e5c0ce82290081 0x143451481a50f4e) (w 0x10609f849d0966 0xae4025803b00f5 0x10444c88eb026e 0x2324362800900b2))))) (q (q (q (q (w 0x199c3318623121e 0x1ea4206844d0cda 0x20f2025c79d0f5e 0x1b63fb8059836e) (w 0x1ddc4bc80010e01 0x120c2b180911046 0xa9203cc009014e 0x1bc419e80cd0266)) (q (w 0x21a403787ef0eb2 0x186c3108851114a 0x1e43fe825303b2 0x1f62025c04b00da) (w 0x19c028804b00be 0x46001802d0022 0x7c2025c2330f35 0xcac025805906b6))) (q (q (w 0x574301800880a3 0x1b143d385f30522 0x188c48a88c9065a 0x19b43308663022a) (w 0x17e4314844d0c5a 0x1ebc3cd87a9081a 0xb42b187a10e92 0xf6402d40598906)) (q (w 0x25e44f087011046 0x120c2b080a716ee 0x166016856300b2 0xb3416a8a290031) (w 0x105c2fc8633053e 0x2294434844d00de 0x187c31088d7121e 0x1fdc12981d90c36)))) (q (q (q (w 0x1e743f787d90ffa 0x158c033805100b2 0xc00881f70906 0x227c0a24003805a) (w 0x1a1c0bb4011889a 0x1024294867f04ba 0x21744b981930bd2 0x157c604880f05e6)) (q (w 0x661a783550a0a 0xa4c01285511289 0x240e38bcb0f06 0x1b5c01d8717030a) (w 0x27ec1fd8407081e 0x157c60482f304aa 0x128c1df8019014e 0x66016859f0b16))) (q (q (w 0xc04107856d0251 0x87436b80090356 0x28b45298111034a 0x42401d855f077e) (w 0x23c129840d052e 0x6600c84a3014e 0x71c12081cd0525 0xec436382af00a3)) (q (w 0x2414781590f4e 0x7dc3d7879b085a 0x16e035800880b3 0x2d2202fc1f70179) (w 0x564028824102d6 0x444033c00900a3 0x1ae147840d014e 0x24120816b166d)))))))) (q (q (q (q (q (q (w 0x1ae147815900d6 0x10b4035834d16ed 0xc00c805900be 0x157c3f94019805a) (w 0x17e00c800300b3 0x1ae1a6835d00a1 0x14636782af00a1 0x76a036c0551459)) (q (w 0x2fd2037c0970186 0xf54189861b0ea6 0xfec08888510576 0x1bc06788e712f6) (w 0x1b40d381ad0116 0x144029803f021a 0x1ff43ce86f100d6 0x10b4004802d02b2))) (q (q (w 0x7dc3ec87f3002e 0xb4001805f051e 0x162c04740198032 0x1441678c3c80a3) (w 0xe0a028c3bf0946 0xcfc16582c909c2 0x198425783d10002 0x954204840b1732)) (q (w 0x203c3b1835b05e6 0x158c2af8c3d1812 0x103412a4001814e 0x4417835b05e6) (w 0x128c2af8c3d1812 0xc02883bf005a 0x600180590032 0x12140af4051851e)))) (q (q (q (w 0x1ebc20680e5089a 0x1ea402587a703ee 0x109202cc7a50f36 0x11c2f683950c86) (w 0x198425783d110ba 0x11e0cd883d1732 0x103416789f91061 0x11e02c81f7008e)) (q (w 0x72412984771265 0x7dc3f187e50fd6 0xc0288059008e 0xa8a023c0010032) (w 0x16945ab8a5303f2 0x2144464890f0c36 0x34443785e90bda 0x130c245405184a6))) (q (q (w 0x1a5c34680730cea 0xaec4ab810f143a 0x7bc14385ff0942 0x18240d481af066a) (w 0x14202cc09f0146 0x1d437840438086 0x33450c88510cc2 0x16412987ef0eb2)) (q (w 0x18240d781a90086 0x4426d8419082e 0x158c0fb87fd04a6 0xcac3ec87f70f3a) (w 0x1fd43f987590fde 0x4023802d051e 0xa3a000c0030032 0x46000800306c2))))) (q (q (q (q (w 0x6d414e835904c1 0x10440ad8b9d0b92 0x4e410f82210826 0x1ffc3ae83a713f2) (w 0x1e7c37982530fda 0x20342828805037e 0x44a00cc7db03ee 0x18445ce8235035e)) (q (w 0x4e40c985e902b6 0x10e129885d074e 0x1fb43ff81f7101a 0xd8400c88070b6a) (w 0x1e7c0df8011100a 0xd2000c0030002 0x5542cb802d0956 0x462cb80008007))) (q (q (w 0x53402082b9028d 0x101200cc0091132 0xf3401480e5080e 0x23bc06c8789093a) (w 0x2409f8899029a 0x16343d780190076 0xb400887a7026e 0xc02587a90f36)) (q (w 0xe00081550002 0x425585970069 0x16340004019805a 0x29b401581a28053) (w 0x362020c40704ea 0x9d444e84050076 0x2a9c38d81a50156 0x238433782530196)))) (q (q (q (w 0x12c4241876b102e 0x263419c4047827e 0x36457a404b86b6 0x104025803b11de) (w 0x53415c83cd008e 0xb42588137027e 0x6400180010012 0x4401a80110052)) (q (w 0x105c2a080da8023 0x30942d28a29045a 0x2264464890f093a 0x764004861d0c3e) (w 0x16343f5825309b6 0x1f742cb81370fc6 0x6400887550fca 0x40aa80030002))) (q (q (w 0x1c5c48380768007 0x3a2008c80f0ec6 0x193444981c7004a 0x39c2af80258dae) (w 0x26c2014c4070892 0x22a01ac39d07c2 0xdc06280c10416 0x106c38b40378156)) (q (w 0x43401b40418022 0xd4012811900a6 0xf9c1bf40378c9a 0x9401f8040808f) (w 0xb401a882f006e 0x11c25180290abe 0xb400080030b1a 0x41416e40258012)))))) (q (q (q (w 0x2ac01a81190606 0x150410f81688053 0xb2c19385f30dee 0x8bc0d540298052) (w 0x1c5c2038028806f 0x136c1118ad70c12 0x30242c6882f04a6 0x128c016864d0b2e)) (q (w 0x157c3b1880f0002 0x940018c3d06b6 0x2001c003077e 0x24a001c00302aa) (w 0x150451485090be6 0x22642d2849d0a7e 0x165c4028137054e 0x23243ed87ff0eba))) (q (q (w 0x76430f890f0c3a 0x42c6880d04a6 0xc00c88070f3e 0x55400183610012) (w 0x55c55140018002 0x149422740038b0e 0x2200cca07082a 0x4740074025841e)) (q (w 0xa65858008801f 0x22020c1950011 0x140c004404b8eca 0x16629c800880a3) (w 0x2fc2b30011 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67707446821770989517668383),(1,75264524637600869506449592),(2,98967590600843),(3,9664806928),(4,174),(5,193),(6,1121528813870031023),(7,136355549864074),(8,313090685282473852937870075393962458472462),(11,121510666289266),(12,4612203982417817985053),(13,15772475456),(14,14698537099),(15,1892416),(18,1085496714893525134),(19,14497210569),(20,7674777876552794341512),(21,1135012671697158205),(22,136352328269855),(23,113812004274315),(25,15237519555077389557774),(26,9187514497032471036104),(27,1121498573542072435),(30,16980508762),(32,71335294362920042194616497),(33,1393951762444995800190362774246325678858559514),(34,5132021614243714555977622282829855),(35,1135044011469906035),(36,139103792062579),(37,16174629033),(38,11946737721),(39,1139547611030413529),(40,9298240006268235931787),(42,1445698913242963985),(43,9187564045425672847533),(44,16174620811),(45,9298244509318106808434),(46,1085491219214500000),(47,98967590600846),(48,15101067288),(49,95118494408846),(50,309521583996838996413585424416),(51,75264524655613069126156304),(52,72543851193611650849702003),(53,5050916749138184143991039981133903),(56,129208120254671),(57,8782565638935674197615564604915744),(62,132506252378321),(64,132506654802034),(66,58654213782778251633642296189116481565),(67,136903694655602),(76,19647258443769735723343901),(77,1080977721767616624),(82,12885844032),(84,16107659376),(86,8855419042361449373723),(87,1121520017039065233),(88,544759510679549845812714528907),(89,15503941839),(91,29319845686888028321480733),(92,113813212414094),(93,9150666051479267655795),(95,136351992635512),(99,309519165923789312967666040849),(105,8892366595152122937458),(107,12886179873),(110,1532075),(111,12886081569),(112,16175128721),(113,128658364383439),(114,309519165923820841466545692704),(117,15033958433),(118,1139547611030298790),(120,9150666053128870641779),(121,8855365002463449587776),(122,12322861933837510909966),(123,1139547611030405301),(124,136345952133150),(125,15435980864),(126,19647110820264355939172366),(129,15100780689),(136,3579082724898160984081),(138,194621209362531),(139,1368202),(140,14228750536),(141,1466506),(144,8043645209524696244251),(145,14905419600110310195234),(147,1417354),(149,9335174021313803460781),(150,8265006135117924859937),(151,132506923147403),(152,1040451923734741107),(154,5030634339535233526442675079078002),(155,15705333875),(156,2213875024315052974106),(157,102815948218510),(158,111234531356220838533414989),(160,139104395993248),(161,309514329630138468605683499040),(165,9298023808194401697969),(167,136354878718048),(169,1532018),(170,1794162),(172,1121528814071357554),(176,309514329630174497402702397472),(177,5111761497232619485836955430944798),(178,33),(182,101716906524814),(183,309519165923762285324668370958),(186,1013431426018943090),(188,9335174024063186772175),(190,98967925956747),(191,614091105900306089425457766568),(193,309520072249192106574746091552),(195,932341891634405515),(196,132502762373262),(197,9731956875),(198,15503999174),(199,86446239720617418101612558),(200,71333560143779537324466315),(203,1288072926217838609),(204,11476983951),(205,9298212975317508284491),(216,1121528813467689120),(218,277328793864097631546246447120),(219,69820078178626566405488671),(222,4543804508915412578360487159398540),(225,123709286916303),(226,1080969473349263390),(236,1441278878714134560),(238,1892519),(242,8855085735304879136783),(245,16711639219),(246,34155991682703462462791694),(251,2072690),(254,9187577558973267321032),(256,136904298930380),(257,1384615),(262,864753807128240192),(266,9664208929),(268,16711885004),(269,132506252443808),(275,1085466478256726191),(277,13892706443),(280,37782916774043986778521632),(283,1080992561818869790),(284,69521278381151396480745587),(286,76171514199766513923522731),(287,1121516168144158835),(290,1085496714558021798),(296,1139547611097325772),(298,240188176272882659873069162527),(305,15571149026),(306,15436169331),(307,1121523865665241272),(308,6973711529761297465501),(312,136343804387358),(316,34155069282443883503108113),(317,139103053611165),(318,810745251450986526),(319,1121520013012082833),(321,123709286916241),(322,7362824205291480153206371719323709),(327,1925234),(330,102816351092904),(332,98967590625448),(333,16644923422),(334,1837523629186318408),(340,119860996235379),(341,123709890822301),(343,132505379938449),(346,9187559539076864057458),(347,8486515705333084176584),(353,9187514500330670375112),(354,14295916658),(363,116562259992721),(366,623997044287575771271648575603),(368,8633913994994620162220),(371,11811512335),(375,98967590600871),(376,8892172915076358291622),(378,136901748523174),(379,9298212976973084999866),(381,57491484122092335728539755907505143818),(382,9187564043223227007144),(384,1135035763589070963),(386,136903694655654),(388,1013430876934668495),(390,139101912785034),(391,1085496168627806416),(395,4564076983260720467581598351704078),(397,309514329630138468605683433504),(398,76473745654660274002067534),(399,13892706334),(400,1121528813467697312),(401,614091105900292572028834799814),(406,109412398870107956041179215),(408,136905641074802),(417,136904701649103),(432,126458870521952),(447,9298280541962477576307),(448,309512515282083774287235506190),(449,981903480251269235),(452,129208120107183),(459,9298194926832661831741),(463,9187564043226247241842),(464,119860794826867),(465,1121516167875862643),(470,9298280537015010918515),(472,37782879903088132489469969),(477,16644882547),(479,126457662562382),(489,1121528813467541680),(505,9187559533578030284881),(511,623997044287575774020696080499),(513,1121528813870030962),(526,9187564043226246914162),(527,2535541388329872973888874172645402),(531,4868357728522676066395152535781406),(532,136905372598441),(534,1121522765348323442),(537,896344759624742092240539213854),(540,1035946675645587662),(542,134704805863539),(544,136904365744242),(553,29079742750146929419105613692732178458),(554,4169319980766807187473),(555,8117414163180929843339),(562,1121515068766748853),(566,15705358563),(568,68010231737543660301041803),(583,15436030049),(588,12987016787981905428497),(591,10552573523844911292448),(593,126456320385082),(598,1053962164874338334),(604,1080992019110232232),(618,2535581004225145997741678519263246),(624,9335174029561080512725),(627,13577853039091116417041),(632,16643940382),(637,13892722831),(662,111225787599529899735916561),(665,62266763611189267447152654),(723,11812520075),(724,111230473644551594096066590),(737,139104932790453),(740,15089887040847405711394),(746,3318029),(750,114363102224523),(753,3416349),(764,215512333041766),(772,34156139261156903793066016),(773,1135030266030170142),(776,3416379),(790,3219811),(798,1130526),(802,264946674421302465400494309390),(806,15436169318),(809,15772000427),(811,11879686289),(823,16107257968),(831,3416427),(837,10470113308),(844,309519165923712737481087778833),(847,264946977058590268120166260767),(854,11806208973589243494429),(898,16174686381),(899,37781330205425513064038426),(933,12483379258),(935,12886032448),(941,14630862938),(943,15033516128),(947,16174686353),(1062,113813011112078),(1064,3383583),(1071,136355549855841),(1077,8486484160886587252763),(1080,8855473062466563088465),(1098,132506722082992),(1102,2398346971950310744078),(1106,3514721),(1114,3383643),(1118,16912564348),(1124,3416445),(1131,3383631),(1146,8486340029205837258813),(1149,2398328957551801262094),(1150,842269899086766219),(1155,1035930179346415643),(1159,3481969),(1160,1135030266030686301),(1161,1080987070167130256),(1162,3383659),(1164,127008761307302),(1176,1085491220020134095),(1177,14020088508102268911676),(1184,72543814313632103021019278),(1190,936862535705018507),(1219,1121528813870399654),(1220,1121517817747382456),(1239,34156139369260888311283782),(1244,136904298954960),(1248,130307229155533),(1254,66498742345067554189582476),(1263,9187514500330804592840),(1265,9298244509318174744777),(1267,4612203982417885093917),(1277,24181431311140196295327761),(1280,34155069322960336895287313),(1281,98967590600734),(1292,2398346976348357255194),(1302,11806479192865622065184),(1311,136904701657289),(1320,1288072926284996625),(1322,12986944725439192760337),(1327,136904298832075),(1329,96216999387166),(1332,9335151509361906786461),(1334,12987016787981905813536),(1338,136905372663977),(1340,132503232192542),(1345,1135026959375114270),(1346,119860392050843),(1365,15771516958),(1366,15771574302),(1386,11843372707404541820988),(1387,309519165923789313519502458912),(1400,1035926881885814886),(1409,927838292006977680),(1418,124806650757288),(1423,842272647530389643),(1425,10403045406),(1449,837770697841623155),(1457,1085497267669303441),(1486,27505460743210812423012383),(1490,12685058214),(1495,12550774955),(1496,11812520078),(1497,11812552870),(1498,11409866894),(1503,15503540366),(1506,9298140900131283918875),(1511,1507466),(1525,851283145185796126),(1528,16644882462),(1539,11812552846),(1540,128658296430698),(1566,131956831314032),(1587,1163402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x22036c2690011 0xbc4004406f85c2 0x1de47e800880eb 0x2203cca630011) (w 0x9f4004407b844e 0x22e1c4800880ff 0x22046c0bf0011 0x114c004408f848a)) (q (w 0x24e0c380088123 0x22006c00d0011 0x1ac0044095826a 0x26e04d800880d7) (w 0x2201bc0370011 0x5c10d40099606 0x664f38018813b 0xe8c10c84e10231))) (q (q (w 0x286080827e813f 0xdac17f80410a31 0xd408c404189de 0x1ca201ac21906fe) (w 0x28e00587970002 0x2ae00581630e65 0x27ea02bc70500ad 0x1d0c3f586e10336)) (q (w 0x17205ec743178a 0x53a02ec3870ece 0xb414d40bf90be 0x30605f80f10016) (w 0x2ce14780b301c5 0x99205fc0bf0182 0xa2028c58b00a2 0x273408682d70cae)))) (q (q (q (w 0x4c158827b0072 0xdc00583a3013e 0x4e13b858d01ee 0x24436b80850931) (w 0x103c008803b00c6 0x4c08588f50e2e 0x200c39c886b15e2 0x1e943dd8763101e)) (q (w 0xf42c68c3d0abe 0x2fc01b800b01ee 0xc0400e8c668023 0x1b5c43886988027) (w 0x20bc401801309f6 0x30f42af87a50f76 0x14400580111812 0x1b1a014c28f0023))) (q (q (w 0xe60d2817d018e 0x1e72031c09300dd 0x1ea43d7879f0072 0x2dc39040398f4e) (w 0x43406240859222 0x2a140108255080e 0x6f2010c00b05d6 0x250448983930652)) (q (w 0x214010884d068e 0x1f143fe86e106ce 0x31c3da40218016 0x1b3a042c7bd0d92) (w 0xbea048c7f50a5a 0x8c4499831505a6 0x107c0b0831b0306 0x243c048840d014e))))) (q (q (q (q (w 0x187430f88b51192 0x21451682530c36 0x54199800b0042 0x130411840218156) (w 0x2b4206841f0e0e 0x1efc41887f7107a 0x86055800b0042 0x1fb440682531739)) (q (w 0x2ac01c80210f6e 0x18c0d2814b02fa 0x11040fb800b18ce 0x44014846d02aa) (w 0x13540034021817e 0x26c3ad88bd0ebe 0x1d2c11584fb0076 0x13ec11581550156))) (q (q (w 0x1e00881f70042 0x1a008c1371231 0x1c0ee80110116 0x1e0b280070166) (w 0xa3a008c02d17e1 0x4ac031402180a2 0xd1c52f8201061a 0x1c07b817900be)) (q (w 0xdc01080130042 0x4c11582648027 0x2c00840138776 0x4642ee84708023) (w 0x9c63383090386 0x4400983e5056a 0x1341c04021800e 0x1d3c08d8117004f)))) (q (q (q (w 0x1d6c18f874b117a 0xec0aa81f70016 0x4c01080298456 0x1c4003401382ca) (w 0x13ec5d840218026 0x94c03281a5038a 0x3c40fb8743046e 0xb43a087290e7a)) (q (w 0x4c00f81dd0016 0x4c00383430042 0xb4278400782ca 0x119408c40138016) (w 0x8a4010c0470432 0x96020858b004a 0x45c45e80270eb5 0xec18f874f0236))) (q (q (w 0x162c251800b0456 0x4c01b80250b2e 0xf2c05c4025800e 0x1a013c00704a2) (w 0x2f3a01cc01304a2 0x13cc1b585150afa 0xc74013822b0072 0xccc00980070016)) (q (w 0xc0400e8264804f 0x18a00ec025004e 0x1c02c80050e0a 0x940148c66804b) (w 0x74008828f02b2 0x15c09b401d800e 0x3401b898705fa 0x740ee80070026)))))) (q (q (q (q (q (w 0x1e0b2801d0166 0x182a00dc01b01f5 0x18844528a6d0b2e 0x94c2af873903b2) (w 0x1cbc39e87330e86 0x1c00580a30002 0x6e147801b0b16 0x1ed200ec00b0149)) (q (w 0x1c3d981210c8a 0x2ec24740258016 0x136453440278e82 0xbcc2138579135e) (w 0x163415c8a0316a6 0x28fc182849d007a 0x774024818d009e 0x1cf4397855f0e72))) (q (q (w 0x1ccc01380370e76 0x2c003801d0002 0x18f2013c01b026e 0x157c39c81dd0b4e) (w 0x8dc1298609034a 0xd6c05180270e86 0x439e87330e5e 0x2c003801b003a)) (q (w 0x394243869e803b 0x1f140aa87b5081a 0x3cc00f87bb03ee 0x1efc3d987b70f7a) (w 0x6c00580010f2e 0x182a013c01d000e 0x1d0c1298ad702aa 0x1cf4399873b03ee)))) (q (q (q (w 0x9c394872b0e5e 0x74003801b0016 0x7608186d68037 0xa7401880830169) (w 0x12e4295813d0596 0x161c11d85d5093a 0x19fc48781230b92 0x87c11085e30c22)) (q (w 0x17a42f6815b043a 0x1c5c24f81391432 0x14c081890711ea 0x2c3dd873907ca) (w 0x6c40787630f4a 0x243c2738586804f 0x65c22a85ed043a 0x209c00a80270dae))) (q (q (w 0x1ce43dd87e10c9a 0x2c03085970abe 0x1c1dd83e5006e 0x9e400e40298036) (w 0x7600c82530e2e 0xbcc0138a010dad 0x74417858b104e 0x21ac3268061002a)) (q (w 0x1eec3d287e10fe6 0x2c014855f0e72 0xeec00d8007006e 0x760aa8015987a) (w 0x9e15a8017015d 0x1b243de803f0049 0x1c005872b0f66 0x6cc01f816e804b))))) (q (q (q (q (w 0x1e6c3ce86c70f4e 0x1f8a014c0070e52 0x10a018c6cd0d32 0x1b4c36c80a705e6) (w 0x1cea01cc6c10d9e 0x6cc34c8a2d00aa 0x9401480310072 0x9c0fb83f3017a)) (q (w 0x6c1478007002e 0xe6008801d002a 0xf9401381e5062d 0x20c405687f70fca) (w 0x4414780390e7a 0x7400a80070036 0x18f40c5816c802b 0x3b41828b53008a))) (q (q (w 0x2c050802b03ee 0x5400d801f03ba 0x94c11b8064803b 0x3c2d38743034a) (w 0x156c55681dd03ee 0x1d0439e87290e56 0x3e00a800b005a 0x1fc50186531765)) (q (w 0x76430d8851031e 0xdc00f80a1003a 0xc145a9816d0076 0x165c00a81dd07ca) (w 0x1b02013c01b001e 0x14cc15c861b0066 0x6941e7828d11f6 0x165c013800900d2)))) (q (q (q (w 0x87400f80070016 0xc145a9816d0076 0x77400d800f07ca 0x2643454027802a) (w 0x740c580790e96 0x7c007801b0142 0x7b4360401d802a 0x240d288fb0a66)) (q (w 0x63424e82b9003a 0xec013813704c6 0xc145a9821d02da 0x3c003800b07ca) (w 0x5400f81dd0036 0xb1419883c4803b 0x21c4dc80890506 0x28400383e5002e))) (q (q (w 0x6c00e800f02aa 0x29440db86ce804f 0x10cc398402b803e 0x186c42889150056) (w 0xa4129803103b2 0xfcc31680bd022a 0x120c00380170bf2 0x554147801f0ac6)) (q (w 0x5400e81f7001e 0xec0b6401d804e 0x69444e802796a6 0xf2c2d38253060a) (w 0x1634098866f107a 0x1ea400587bf02aa 0x3c00e81dd0e7a 0x9c18b4029802a))))))) (q (q (q (q (q (q (w 0x7dc0768831060a 0x2b40db883d0b16 0x540ee80290fee 0x2c3df801b001e) (w 0x1cf400387e50f52 0x174007c165003a 0x542478732802b 0x56005802d0e82)) (q (w 0x5400dc0e1001d 0x1ccc2478740802b 0x54005802d0202 0x69400440158036) (w 0x2c3958007051a 0x3e452a400983ba 0x115c0588bbe803b 0xaac5d282070c7a))) (q (q (w 0x55404a89e314f2 0x4c555808103ee 0x1884452801d0e66 0x3c0ee82710012) (w 0x1b04003872f0e56 0x2c0168011002a 0x1ccc0aa809c8013 0x41c360855b003a)) (q (w 0x1cbc3a0800f0036 0x18844528011000e 0x1ca439582710d5a 0x2c01680090e06) (w 0x2c000400982ca 0x5c0694001800e 0x9415780668023 0x83403581210222)))) (q (q (q (w 0x157c147842d02aa 0x2c3d987b70f76 0x40078009000e 0x10d425a83ac8027) (w 0x1c4dc82c302ea 0x2d8a00ac3e5001e 0x41c01a87671382 0x1c00581b10b1a)) (q (w 0x5e00483e5001e 0x52008c1550021 0x163400b803506f6 0x5e004800f000e) (w 0x8a4413812f0009 0xfc00183170c9a 0x28400a86d706f6 0x3c1f28a75000e))) (q (q (w 0x1d9c27a8b628007 0x5042e1810715e2 0xc38b8019105e 0x1e9400b87f310d6) (w 0x1c00583bf0abe 0x4c00483e514ea 0x1c1f28011001e 0xe0098009001e)) (q (w 0x1cc46b82e701e9 0x1984110821f036a 0x50c18d81730cda 0x29e40378253089a) (w 0x16c541806b0e62 0x10b40aa84ad02b2 0x14142af828f03ee 0x1cac39a87230e52))))) (q (q (q (q (w 0x1ce4003872f0016 0xc004800f0dca 0x7dc17b80d2800b 0x3c003828f02aa) (w 0x14399855f07ca 0xe00187390012 0x2c52002c89504cd 0x77401b8137011e)) (q (w 0x7a003c263001a 0x1a000c0030002 0xc004800f0956 0x10a420182fc800f) (w 0x3c1cf807d083a 0xc00080070012 0x7dc11e8bb28003 0x100c55581dd14f2))) (q (q (w 0x3c0018001000e 0x163c000c1650012 0x1e0f380008007 0x2004c5990001) (w 0x166c000400d8492 0x460a98000801f 0x2009cbaf0001 0x9ac00040158486)) (q (w 0x660178000802f 0x200dc2950001 0x4ec000401d963e 0x9e5f58000804b) (w 0x2014c06d0001 0xbd4000402b8152 0xbe0f58000805b 0x2018c0750001)))) (q (q (q (w 0x234000403380ee 0x606e8000806b 0xb201bc3bb0021 0xa2a01cc22f0406) (w 0x740d2839715aa 0x8a45e780010032 0x2c3dd8003105e 0x7627d80248033)) (q (w 0x7436b81b3018d 0x1eec206801915e2 0x157c60487f3105e 0xc00480390016) (w 0xdac4a640198056 0x62417782290042 0x8ac0018039176a 0xa64114802c803b))) (q (q (w 0x4e01c80130332 0x157c000801d0c99 0xdc0b28019003b 0xfd200cc361001e) (w 0x198419688b50a52 0x103456b8a6d050a 0x1fcc41787bb05e6 0xc2af83bf1812)) (q (w 0x64007800b0056 0xcc32640218012 0x20bc1d886d70ece 0xefc60487390fe6) (w 0x3c01080030abe 0x5941b080190012 0x17406f40198022 0xaa421c402181aa)))))) (q (q (q (q (q (w 0x941db81fc804b 0x961f283a10872 0xab41d682db0705 0xf9401282c31372) (w 0x85c1a0816c804b 0x26e42c38553079e 0xffc25c82dd087a 0x441f283a303fa)) (q (w 0x77a015c0030072 0x62019c029002e 0xae01b800f0056 0x5fc18783cb1261) (w 0x3c19180010096 0x4201ec01906ea 0x24015803d003a 0x3c0018024803b))) (q (q (w 0x7400c80370022 0x15fc2898028804b 0xc841c383b7020e 0xadc16189df0472) (w 0x7400583e5008e 0x3c00180390022 0xdc000800d0032 0x262422d4029804a)) (q (w 0x13dc28782010232 0x301c00281270322 0x6c00a821307a6 0xa4003803100f6) (w 0x9401b80390002 0x85c11f40058032 0x2ed2003c04713be 0x1fcc00383170076)))) (q (q (q (w 0x30241df83e50e72 0xc007801d0abe 0x9401080110002 0x240028097006e) (w 0xd2000c00b0032 0x2272002c0110ab6 0xcc01380a1025a 0xbc006824b002e)) (q (w 0x69401d801f0016 0x5b400980391766 0x140ee802d0452 0x23ec2d440078002) (w 0x35c146861f121e 0x4dc131849d000e 0x2c00180110012 0x69401d821d003e))) (q (q (w 0x8a40b680131766 0x40ee8005005a 0xec07e863c8007 0x3ac0508214800f) (w 0x87400f800b000e 0x25c0098bb3034a 0x8a40b680030046 0x40ee8005005a)) (q (w 0x35c07e8b22800f 0x2c0018097000e 0x69401d821d003e 0x8a40b680131766) (w 0x40ee8005005a 0xc38282fc8007 0x8a40b680131766 0x140ee8039005a))))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  intro h23 h59 h75 h91 h95 h97 h107 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4134,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1322 82),(R u125 Z2308 125),Z3517⟩,⟨Z471,Z1551,(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨Z818,Z1882,Z2804,(R Z3939 u76 76)⟩,⟨(R u82 Z1107 82),Z2054,(R (R Z3119 u123 123) u128 128),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4150,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1411,Z2358,Z3618⟩,⟨Z631,(R u34 (R u1 Z1668 1) 34),Z2653,Z3854⟩,⟨(R u18 Z890 18),(R u98 Z1936 98),(R u59 Z2914 59),Z3960⟩,⟨(R (R Z1180 u95 95) u119 119),(R u107 Z2102 107),Z3197,Z4057⟩⟩,⟨⟨⟨Z315,Z4166,Z315,Z315⟩,Z1478,Z2380,Z3682⟩,⟨Z719,(R u107 Z1777 107),Z2710,(R Z3897 u79 79)⟩,⟨(R Z966 u67 67),Z1991,Z2972,(R Z3979 u79 79)⟩,⟨Z1215,(R u98 Z2161 98),Z3321,Z4076⟩⟩,⟨⟨Z399,Z1527,(R (R Z2485 u111 111) u128 128),Z3758⟩,⟨Z783,(R u98 Z1837 98),Z2761,Z3917⟩,⟨(R Z1046 u23 23),Z2025,(R u59 (R (R Z3042 u27 27) u43 43) 59),Z4004⟩,⟨Z1235,(R u107 Z2252 107),Z3439,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4138,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1329 82),Z2330,Z3553⟩,⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R (R Z1629 u31 31) u64 64),(R u59 Z2608 59),Z3817⟩,⟨(R (R Z825 u76 76) u79 79),Z1894,(R (R Z2881 u55 55) u64 64),Z3945⟩,⟨(R u82 Z1114 82),Z2058,(R u127 (R u125 Z3151 125) 127),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u91 Z1424 91),Z2363,Z3633⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),Z2671,Z3861⟩,⟨(R u82 Z903 82),(R u98 Z1944 98),(R u59 Z2926 59),(R Z3965 u79 79)⟩,⟨Z1197,(R u34 Z2122 34),(R (R Z3201 u61 61) u64 64),Z4061⟩⟩,⟨⟨Z336,(R Z1494 u95 95),(R (R Z2456 u47 47) u64 64),Z3697⟩,⟨Z723,(R (R Z1795 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),Z3903⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z2992,Z3985⟩,⟨Z1222,(R u107 (R u75 Z2200 75) 107),Z3328,Z4083⟩⟩,⟨⟨Z403,Z1532,Z2512,Z3762⟩,⟨Z787,(R u98 Z1841 98),Z2778,(R (R Z3922 u23 23) u76 76)⟩,⟨Z1063,Z2039,(R u59 Z3075 59),Z4008⟩,⟨(R u91 Z1265 91),Z2261,Z3462,Z4112⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4142,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1337,Z2335,Z3591⟩,⟨(R Z587 u11 11),Z1646,Z2630,Z3829⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z2898,Z3951⟩,⟨Z1126,Z2062,(R u127 (R u125 Z3161 125) 127),(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4158,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1433,Z2369,Z3641⟩,⟨(R (R Z670 u73 73) u79 79),(R u98 Z1739 98),Z2681,Z3874⟩,⟨(R u82 Z910 82),Z1955,(R u125 Z2944 125),(R Z3971 u79 79)⟩,⟨Z1201,(R u34 Z2132 34),(R u125 Z3212 125),Z4065⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),Z1503,(R Z2461 u64 64),Z3726⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R u34 Z1803 34),Z2736,Z3909⟩,⟨(R u82 Z1007 82),Z2014,Z3004,Z3989⟩,⟨Z1226,Z2223,Z3341,Z4095⟩⟩,⟨⟨(R u1 Z415 1),Z1540,(R Z2539 u97 97),Z3773⟩,⟨Z791,Z1860,Z2783,(R Z3930 u76 76)⟩,⟨Z1074,Z2043,Z3085,Z4012⟩,⟨(R u18 Z1290 18),Z2285,Z3467,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4146,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u91 (R u75 Z1381 75) 91),Z2343,Z3613⟩,⟨Z621,(R (R Z1656 u95 95) u128 128),(R (R Z2645 u119 119) u123 123),Z3848⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3956⟩,⟨Z1167,Z2083,(R u127 (R u125 Z3165 125) 127),Z4051⟩⟩,⟨⟨⟨Z293,Z4162,Z293,Z293⟩,(R (R Z1469 u31 31) u61 61),Z2375,Z3654⟩,⟨Z695,Z1746,Z2696,Z3879⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z1983 u47 47) u55 55),(R u125 Z2956 125),(R Z3975 u79 79)⟩,⟨Z1211,(R u98 Z2152 98),(R Z3229 u128 128),Z4072⟩⟩,⟨⟨Z378,Z1513,Z2479,Z3738⟩,⟨Z779,(R u98 Z1826 98),Z2753,Z3913⟩,⟨Z1023,Z2018,Z3017,Z3997⟩,⟨Z1231,Z2241,Z3395,Z4104⟩⟩,⟨⟨(R Z429 u11 11),Z1547,(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨Z795,Z1872,Z2799,(R Z3935 u76 76)⟩,⟨(R u18 Z1087 18),Z2047,Z3112,Z4016⟩,⟨(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3493,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4135,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1323 82),(R u125 Z2319 125),Z3521⟩,⟨Z472,Z1606,Z2594,Z3808⟩,⟨Z819,Z1887,Z2805,(R Z3940 u79 79)⟩,⟨(R u82 Z1108 82),Z2055,(R (R Z3120 u123 123) u128 128),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4151,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1412,Z2359,Z3619⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),Z2654,Z3856⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R u59 Z2915 59),(R Z3961 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),(R (R Z3198 u61 61) u64 64),Z4058⟩⟩,⟨⟨⟨Z318,Z4167,Z318,Z318⟩,(R u125 Z1480 125),Z2435,Z3684⟩,⟨Z720,Z1778,Z2719,Z3899⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),Z2977,(R Z3980 u79 79)⟩,⟨Z1216,(R u98 Z2163 98),Z3323,Z4077⟩⟩,⟨⟨Z400,Z1528,(R (R Z2486 u111 111) u128 128),Z3759⟩,⟨Z784,(R u98 Z1838 98),Z2762,(R Z3918 u76 76)⟩,⟨Z1051,Z2027,Z3071,Z4005⟩,⟨Z1254,(R u107 Z2254 107),Z3452,Z4109⟩⟩⟩,⟨⟨⟨⟨Z146,Z4139,Z146,Z146⟩,(R u82 Z1331 82),Z2331,Z3559⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z1630 u31 31) u64 64),(R Z2617 u55 55),Z3823⟩,⟨(R (R Z826 u76 76) u79 79),(R Z1900 u97 97),(R (R Z2883 u55 55) u64 64),Z3946⟩,⟨(R u82 Z1115 82),Z2059,(R u127 (R u125 Z3152 125) 127),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u91 Z1425 91),Z2364,Z3635⟩,⟨Z653,(R u98 Z1735 98),Z2678,Z3866⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R u59 Z2927 59),(R Z3966 u79 79)⟩,⟨Z1198,(R u34 Z2125 34),(R u125 Z3209 125),Z4062⟩⟩,⟨⟨Z342,Z1500,(R (R Z2458 u47 47) u64 64),Z3703⟩,⟨Z726,Z1799,(R (R Z2726 u55 55) u61 61),Z3904⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z2994,Z3986⟩,⟨Z1223,(R u107 (R u75 Z2205 75) 107),Z3335,Z4085⟩⟩,⟨⟨Z404,Z1534,Z2525,Z3763⟩,⟨Z788,Z1852,Z2779,(R Z3924 u76 76)⟩,⟨Z1064,Z2040,(R u59 Z3079 59),Z4009⟩,⟨(R u91 Z1274 91),Z2266,Z3463,Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4143,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,(R u91 Z1369 91),Z2337,Z3595⟩,⟨(R Z588 u11 11),Z1649,(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z2904,Z3952⟩,⟨Z1156,Z2063,(R u127 (R u125 Z3162 125) 127),(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z275,Z4159,Z275,Z275⟩,Z1438,Z2370,Z3642⟩,⟨Z681,(R u98 Z1740 98),Z2682,Z3875⟩,⟨(R u82 Z912 82),Z1958,(R u125 Z2945 125),(R Z3972 u79 79)⟩,⟨Z1202,(R u98 Z2145 98),Z3220,Z4067⟩⟩,⟨⟨Z353,Z1504,Z2472,Z3729⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R u34 Z1810 34),(R u125 Z2743 125),Z3910⟩,⟨(R u82 Z1009 82),Z2015,Z3007,Z3991⟩,⟨Z1227,Z2235,Z3357,Z4097⟩⟩,⟨⟨(R u1 Z423 1),Z1541,(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨Z792,Z1866,Z2793,(R Z3931 u76 76)⟩,⟨Z1076,Z2044,Z3091,Z4013⟩,⟨(R u18 Z1296 18),Z2294,Z3488,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z4147,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2345,Z3614⟩,⟨Z622,(R (R Z1657 u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3849⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128),Z3957⟩,⟨(R Z1176 u95 95),(R Z2088 u43 43),(R u127 (R u125 Z3166 125) 127),Z4053⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,(R (R Z1470 u31 31) u61 61),Z2376,Z3661⟩,⟨Z697,Z1752,Z2697,Z3881⟩,⟨(R u91 Z948 91),(R (R Z1984 u47 47) u55 55),(R Z2962 u123 123),(R Z3976 u79 79)⟩,⟨Z1212,(R u98 Z2154 98),Z3317,Z4073⟩⟩,⟨⟨Z388,Z1515,(R (R Z2482 u111 111) u128 128),Z3739⟩,⟨Z780,(R u98 Z1828 98),Z2755,Z3914⟩,⟨Z1032,Z2019,(R u63 (R u59 Z3019 59) 63),Z3998⟩,⟨Z1232,Z2242,Z3405,Z4105⟩⟩,⟨⟨Z459,Z1548,(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨Z796,Z1875,Z2800,(R Z3936 u76 76)⟩,⟨(R u18 Z1088 18),Z2051,Z3113,(R Z4018 u23 23)⟩,⟨(R u18 Z1306 18),(R Z2301 u61 61),Z3495,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4136,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1325 82),(R Z2324 u111 111),Z3524⟩,⟨(R Z483 u2 2),Z1620,(R u59 Z2596 59),Z3809⟩,⟨Z823,Z1892,Z2859,Z3942⟩,⟨(R u82 Z1109 82),Z2056,(R Z3121 u123 123),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1413,Z2361,Z3620⟩,⟨Z633,(R u34 Z1714 34),Z2664,Z3857⟩,⟨(R u82 Z901 82),(R u98 Z1942 98),(R u59 Z2916 59),(R Z3962 u79 79)⟩,⟨Z1182,Z2117,(R (R Z3199 u61 61) u64 64),Z4059⟩⟩,⟨⟨Z329,(R u125 Z1482 125),Z2446,Z3686⟩,⟨Z721,(R u107 Z1780 107),(R (R Z2721 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨(R u18 Z983 18),(R Z2007 u119 119),Z2978,(R Z3981 u23 23)⟩,⟨Z1217,Z2166,Z3325,Z4078⟩⟩,⟨⟨Z401,Z1529,(R Z2487 u128 128),Z3760⟩,⟨Z785,(R u98 Z1839 98),Z2767,(R (R Z3919 u76 76) u79 79)⟩,⟨Z1052,Z2028,(R u59 Z3073 59),Z4006⟩,⟨(R Z1259 u27 27),(R u107 Z2255 107),Z3458,Z4110⟩⟩⟩,⟨⟨⟨⟨Z150,Z4140,Z150,Z150⟩,(R u82 Z1332 82),Z2332,Z3560⟩,⟨Z581,(R (R Z1631 u31 31) u64 64),Z2623,Z3826⟩,⟨(R (R Z828 u76 76) u79 79),(R Z1903 u97 97),(R (R Z2884 u55 55) u64 64),Z3947⟩,⟨(R u82 Z1119 82),Z2060,(R u127 (R u125 Z3153 125) 127),(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u91 Z1427 91),Z2367,Z3637⟩,⟨(R (R Z666 u73 73) u79 79),(R u98 Z1736 98),Z2679,Z3868⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),(R u59 Z2928 59),(R Z3967 u79 79)⟩,⟨Z1199,(R u34 Z2126 34),(R u125 Z3210 125),Z4063⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),Z1501,(R (R Z2459 u47 47) u64 64),Z3704⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),(R u34 Z1801 34),(R u125 Z2731 125),Z3906⟩,⟨(R u82 Z999 82),Z2011,Z2995,Z3987⟩,⟨Z1224,(R u107 (R u75 Z2211 75) 107),Z3337,Z4091⟩⟩,⟨⟨(R u1 Z411 1),Z1538,(R Z2537 u97 97),Z3764⟩,⟨Z789,Z1854,Z2781,(R Z3925 u76 76)⟩,⟨Z1065,Z2041,(R u59 Z3080 59),Z4010⟩,⟨(R Z1286 u73 73),(R Z2275 u76 76),Z3464,Z4124⟩⟩⟩,⟨⟨⟨⟨Z194,Z4144,Z194,Z194⟩,(R u91 (R u75 Z1370 75) 91),Z2339,Z3596⟩,⟨(R Z590 u11 11),(R (R Z1654 u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3954⟩,⟨Z1158,Z2064,(R u127 (R u125 Z3163 125) 127),(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z281,Z4160,Z281,Z281⟩,(R Z1446 u76 76),Z2371,Z3644⟩,⟨Z692,(R u98 Z1742 98),Z2690,Z3877⟩,⟨(R u82 Z914 82),(R (R Z1979 u47 47) u55 55),Z2946,(R Z3973 u79 79)⟩,⟨(R Z1205 u23 23),(R u98 Z2148 98),Z3221,Z4069⟩⟩,⟨⟨Z357,Z1507,Z2474,Z3733⟩,⟨Z777,(R u34 Z1813 34),(R u125 Z2744 125),Z3911⟩,⟨(R u82 Z1011 82),Z2016,Z3015,Z3993⟩,⟨Z1228,Z2236,Z3378,Z4099⟩⟩,⟨⟨(R u1 Z424 1),Z1545,(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨Z793,Z1867,Z2794,(R Z3933 u76 76)⟩,⟨(R u18 Z1077 18),Z2045,(R Z3097 u64 64),Z4014⟩,⟨(R u18 Z1299 18),(R (R Z2297 u47 47) u61 61),Z3489,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z4148,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1394,Z2356,Z3615⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2647,Z3850⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R Z2911 u128 128),Z3958⟩,⟨(R (R Z1177 u95 95) u119 119),(R u107 Z2091 107),(R u125 Z3175 125),Z4055⟩⟩,⟨⟨⟨Z305,Z4164,Z305,Z305⟩,(R (R Z1471 u31 31) u61 61),Z2378,Z3663⟩,⟨Z713,Z1753,Z2699,(R Z3895 u76 76)⟩,⟨(R u91 Z952 91),Z1985,Z2965,(R Z3977 u79 79)⟩,⟨Z1213,(R u98 Z2157 98),Z3318,Z4074⟩⟩,⟨⟨Z389,Z1516,(R Z2483 u111 111),Z3741⟩,⟨Z781,(R u98 Z1829 98),Z2756,Z3915⟩,⟨Z1043,Z2020,(R u63 (R u59 Z3023 59) 63),Z3999⟩,⟨Z1233,(R Z2247 u43 43),Z3417,Z4106⟩⟩,⟨⟨Z460,Z1549,(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨Z797,Z1877,Z2801,(R Z3937 u76 76)⟩,⟨(R u18 Z1094 18),Z2052,Z3117,(R Z4019 u23 23)⟩,⟨(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3496,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4137,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,(R u82 Z1328 82),Z2329,Z3546⟩,⟨(R Z484 u2 2),(R (R Z1628 u31 31) u64 64),(R u59 Z2602 59),Z3813⟩,⟨(R (R Z824 u76 76) u79 79),Z1893,(R (R Z2880 u55 55) u64 64),(R Z3943 u23 23)⟩,⟨(R u82 Z1113 82),Z2057,(R (R Z3122 u123 123) u128 128),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u91 Z1421 91),Z2362,Z3632⟩,⟨Z634,(R u34 Z1720 34),Z2666,Z3860⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),Z2922,(R (R Z3963 u23 23) u79 79)⟩,⟨Z1196,(R u34 Z2119 34),(R (R Z3200 u61 61) u64 64),Z4060⟩⟩,⟨⟨Z330,(R u125 Z1491 125),Z2453,Z3688⟩,⟨Z722,(R u107 Z1789 107),(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),Z2989,(R Z3982 u23 23)⟩,⟨Z1218,(R u107 Z2198 107),Z3327,Z4079⟩⟩,⟨⟨Z402,Z1530,Z2488,Z3761⟩,⟨Z786,(R u98 Z1840 98),Z2768,(R Z3921 u76 76)⟩,⟨Z1053,Z2031,(R u59 Z3074 59),Z4007⟩,⟨(R u91 Z1262 91),(R u107 Z2257 107),Z3460,Z4111⟩⟩⟩,⟨⟨⟨⟨Z159,Z4141,Z159,Z159⟩,(R u82 Z1334 82),Z2333,Z3589⟩,⟨Z585,Z1643,Z2624,Z3827⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z2897,Z3949⟩,⟨(R u82 Z1120 82),Z2061,(R u127 (R u125 Z3154 125) 127),(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z244,Z4157,Z244,Z244⟩,(R u91 Z1429 91),Z2368,Z3639⟩,⟨(R (R Z667 u73 73) u79 79),(R u98 Z1737 98),Z2680,Z3873⟩,⟨(R u82 Z909 82),(R u98 Z1950 98),(R u125 Z2943 125),(R Z3969 u79 79)⟩,⟨Z1200,(R u34 Z2131 34),(R u125 Z3211 125),Z4064⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),Z1502,(R (R Z2460 u47 47) u64 64),Z3706⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1802 34),(R u125 Z2735 125),Z3908⟩,⟨(R u82 Z1000 82),Z2013,Z3003,Z3988⟩,⟨Z1225,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3339,Z4093⟩⟩,⟨⟨(R u1 Z414 1),Z1539,(R Z2538 u97 97),Z3767⟩,⟨Z790,Z1855,Z2782,(R Z3928 u76 76)⟩,⟨Z1071,Z2042,(R u59 Z3081 59),Z4011⟩,⟨Z1288,Z2276,Z3465,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4145,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u91 (R u75 Z1375 75) 91),Z2341,Z3604⟩,⟨Z618,(R (R Z1655 u95 95) u128 128),(R Z2644 u123 123),Z3832⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3955⟩,⟨Z1161,Z2070,(R u127 (R u125 Z3164 125) 127),Z4050⟩⟩,⟨⟨⟨Z282,Z4161,Z282,Z282⟩,Z1455,Z2374,Z3651⟩,⟨Z694,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2691,Z3878⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1982 u47 47) u55 55),(R u125 Z2955 125),(R Z3974 u79 79)⟩,⟨Z1210,(R u98 Z2151 98),Z3222,Z4070⟩⟩,⟨⟨Z369,Z1510,Z2476,Z3735⟩,⟨Z778,Z1824,(R Z2749 u119 119),Z3912⟩,⟨(R u82 Z1012 82),Z2017,Z3016,Z3994⟩,⟨Z1229,Z2240,Z3380,Z4101⟩⟩,⟨⟨(R u1 Z426 1),Z1546,(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨Z794,Z1868,Z2795,(R Z3934 u76 76)⟩,⟨(R u18 Z1083 18),Z2046,Z3111,Z4015⟩,⟨(R u18 Z1302 18),(R (R Z2299 u47 47) u61 61),Z3491,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z226 65),Z4149,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1406,Z2357,Z3617⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),Z2652,Z3852⟩,⟨(R u18 Z886 18),(R u98 Z1932 98),Z2912,Z3959⟩,⟨(R (R Z1179 u95 95) u119 119),(R u107 Z2093 107),Z3177,Z4056⟩⟩,⟨⟨⟨Z309,Z4165,Z309,Z309⟩,(R (R Z1473 u31 31) u61 61),Z2379,Z3680⟩,⟨Z718,(R Z1770 u43 43),Z2700,Z3896⟩,⟨(R u91 Z961 91),Z1988,Z2971,(R Z3978 u79 79)⟩,⟨Z1214,(R u98 Z2160 98),Z3319,Z4075⟩⟩,⟨⟨Z395,Z1525,(R (R Z2484 u111 111) u128 128),Z3756⟩,⟨Z782,(R u98 Z1836 98),Z2757,Z3916⟩,⟨(R Z1044 u23 23),Z2021,(R u63 (R u59 Z3029 59) 63),Z4000⟩,⟨Z1234,(R u107 Z2250 107),Z3432,Z4107⟩⟩,⟨⟨Z462,Z1550,(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨Z817,Z1881,Z2802,(R Z3938 u76 76)⟩,⟨(R u82 Z1103 82),Z2053,(R (R Z3118 u123 123) u128 128),(R Z4020 u23 23)⟩,⟨(R u82 Z1319 82),Z2307,Z3505,Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
