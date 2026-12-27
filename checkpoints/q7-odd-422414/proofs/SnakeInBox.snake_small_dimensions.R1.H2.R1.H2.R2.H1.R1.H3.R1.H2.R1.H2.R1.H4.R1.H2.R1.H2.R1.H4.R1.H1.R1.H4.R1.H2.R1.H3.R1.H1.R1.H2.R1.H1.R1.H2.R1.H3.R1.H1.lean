import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 548875) (lf 1466419) (lf 108807751488355205487820872) (lf 133050571571216)) (node (lf 7674638256168252833928) (lf 139101174472885) (lf 134706483716275) (lf 14362632278)) (node (lf 103914654638221) (lf 5436465167) (lf 3178773) (lf 14630469699)) (node (lf 127005338427527) (lf 16711950489) (lf 3359067) (lf 127005338427527))) (node (node (lf 10134610055) (lf 4094074931) (lf 7181262891) (lf 131951596797976)) (node (lf 99516339658901) (lf 1433759) (lf 134706483601589) (lf 15033811040)) (node (lf 18144022470681) (lf 123159329702032) (lf 3326245) (lf 16643981390)) (node (lf 10994736873683535806474) (lf 1810525) (lf 3178857) (lf 10994736873683535806474))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 131957302050988) (lf 128653330300956)) (node (lf 118209782145159) (lf 696397) (lf 136905574121656) (lf 126456051843126)) (node (lf 53330676293649) (lf 981902380739747986) (lf 3440955) (lf 133055537627226)) (node (lf 15906250925) (lf 139103322218709) (lf 3375481) (lf 15906250925))) (node (node (lf 43432789794823) (lf 1414163272302936090) (lf 7583965233) (lf 126454441230366)) (node (lf 32437673615371) (lf 14027399367) (lf 3187075) (lf 133053390143546)) (node (lf 1368227) (lf 1540278906820018198) (lf 3293509) (lf 136354877866086)) (node (lf 62126769446929) (lf 133056612294818) (lf 85771570872336) (lf 62126769446929)))) (node (node (node (lf 1335431) (lf 63225878437907) (lf 132506789404841) (lf 86871619387416)) (node (lf 5570224147) (lf 139100905971869) (lf 134156727763122) (lf 16107044899)) (node (lf 8117414157133615939732) (lf 12322785372643846045710) (lf 3391773) (lf 15704342595)) (node (lf 3288670247) (lf 1117010369560772760) (lf 3539291) (lf 3288670247))) (node (node (lf 7305658333200028598407) (lf 16443154611) (lf 129207851638955) (lf 86871887822876)) (node (lf 30238650343447) (lf 35738222010401) (lf 139104664330421) (lf 16107552880)) (node (lf 18144022437905) (lf 63228026216531) (lf 3244331) (lf 14362124374)) (node (lf 129204361715851) (lf 53332555816989) (lf 3244397) (lf 129204361715851))) (node (node (lf 1155085) (lf 35737953558569) (lf 925799) (lf 138548935098396)) (node (lf 10330428900450345598996) (lf 1630279) (lf 1711436585663037500) (lf 136351656640566)) (node (lf 123705863938201) (lf 7852433429) (lf 3350935) (lf 128657893703776)) (node (lf 8707709976289488486540) (lf 1008927827197329564) (lf 3506553) (lf 8707709976289488486540))) (node (node (lf 96216999387271) (lf 35738222026805) (lf 132506990739632) (lf 136350046027806)) (node (lf 85232590957988797898440714) (lf 1712329) (lf 3293443) (lf 12885540928)) (node (lf 368675) (lf 16711868629) (lf 3440975) (lf 136355146301546)) (node (lf 132503030849705) (lf 1892455) (lf 11678122000) (lf 132503030849705)))) (node (node (node (lf 89070240874630) (lf 133603213615283) (lf 136905372803241) (lf 105563317338136)) (node (lf 10403111059) (lf 1581239) (lf 66528306159669) (lf 16912449571)) (node (lf 18144022421519) (lf 62128917192783) (lf 3440927) (lf 14362001486)) (node (lf 7046832169) (lf 1558296054712647706) (lf 3408225) (lf 7046832169))) (node (node (lf 1138699) (lf 16443154581) (lf 129207784521898) (lf 102265050841116)) (node (lf 47830836371475) (lf 1441187618644951072) (lf 1135043461982617780) (lf 102266795671606)) (node (lf 53328528793617) (lf 120410953392339) (lf 3309875) (lf 133055269191766)) (node (lf 3020251149) (lf 68725987057693) (lf 3309935) (lf 3020251149))) (node (node (lf 95118293082253) (lf 66524816023577) (lf 843855) (lf 100066161770526)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 139104664527037) (lf 12482887738)) (node (lf 106113677861009) (lf 1810645) (lf 3473729) (lf 138553498501216)) (node (lf 11745452199) (lf 193520556802080) (lf 3375485) (lf 11745452199))) (node (node (lf 44533509398537) (lf 68723570860077) (lf 1085497268139327664) (lf 12214255651)) (node (lf 120409073885339) (lf 1663051) (lf 3514795) (lf 126456722931776)) (node (lf 1417385) (lf 16711868617) (lf 3293523) (lf 138554572243056)) (node (lf 106114751766673) (lf 128108608643271) (lf 9664225296) (lf 106114751766673)))) (node (node (node (lf 4764852231) (lf 8929061900174174208146) (lf 1925227) (lf 119856968712216)) (node (lf 14161240211) (lf 1532079) (lf 136905641320661) (lf 1425475)) (node (lf 1288047087694561294) (lf 123709085524113) (lf 3178789) (lf 15435874382)) (node (lf 15637749927) (lf 120960977617098) (lf 3539297) (lf 15637749927))) (node (node (lf 5033287691) (lf 30239992635415) (lf 139104396091627) (lf 117658213859356)) (node (lf 47832446984199) (lf 680003) (lf 206716307144760) (lf 117659958689846)) (node (lf 53328528777233) (lf 133605361377491) (lf 3506487) (lf 14630559834)) (node (lf 11879686315) (lf 123709890977949) (lf 3424627) (lf 11879686315))) (node (node (lf 17043571204103) (lf 106115288604825) (lf 7584194641) (lf 10603839518)) (node (lf 32437539397651) (lf 126457260597382) (lf 139104597409980) (lf 12483076154)) (node (lf 319523) (lf 1761367) (lf 3178821) (lf 16912449637)) (node (lf 35737416605713) (lf 1859683) (lf 3506557) (lf 35737416605713))) (node (node (lf 7674566190327676371080) (lf 68723839311901) (lf 1666395641519816754) (lf 12886237248)) (node (lf 6862900449933387776138) (lf 15705137290) (lf 3211535) (lf 136352327729216)) (node (lf 1368103) (lf 15101239449) (lf 3424599) (lf 1368103)) (node (lf 132504104607913) (lf 127558852591782) (lf 9664503824) (lf 132504104607913))))) (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 108807456308923179341512744) (lf 136349106503696)) (node (lf 1812111379) (lf 106115557073053) (lf 134706483585203) (lf 15033720928)) (node (lf 103914386137229) (lf 5302214727) (lf 3424537) (lf 15033172035)) (node (lf 127005875298439) (lf 16711753881) (lf 3391835) (lf 127005875298439))) (node (node (lf 11208417415) (lf 4094107701) (lf 130307900334283) (lf 133051108442136)) (node (lf 117108525703317) (lf 864793395251757214) (lf 139104933028053) (lf 1425509)) (node (lf 18144022470673) (lf 1728595) (lf 3162407) (lf 16912449614)) (node (lf 129204361732267) (lf 53332555817045) (lf 3211625) (lf 129204361732267))) (node (node (lf 13624369291) (lf 1396146124410372118) (lf 138554371817644) (lf 131951865233436)) (node (lf 7896026205551422750854) (lf 11953940565911115726914) (lf 2072701) (lf 128655075131446)) (node (lf 123705863954589) (lf 1089988771796639890) (lf 3473723) (lf 136354072559706)) (node (lf 12684992653) (lf 139103322218653) (lf 3408249) (lf 12684992653))) (node (node (lf 9961593089371192508422) (lf 1414162721943142426) (lf 132507057856721) (lf 128653464518686)) (node (lf 50029859659787) (lf 1646791) (lf 3195139) (lf 136351925076026)) (node (lf 1400995) (lf 14430134471) (lf 3342661) (lf 138553901154406)) (node (lf 11216124826914660876304) (lf 827491) (lf 86871082516496) (lf 11216124826914660876304)))) (node (node (node (lf 1204363) (lf 92484965266054652776169490) (lf 136904835915977) (lf 11678187544)) (node (lf 5570256915) (lf 139100905906333) (lf 133605831098546) (lf 16107462768)) (node (lf 8117414155484147122316) (lf 1712209) (lf 3490077) (lf 16107044931)) (node (lf 3825541159) (lf 1117015867118911640) (lf 3244381) (lf 3825541159))) (node (node (lf 84122371432583) (lf 12685090997) (lf 129758144512202) (lf 10940022812)) (node (lf 47830836387863) (lf 11806208974138999439392) (lf 1135043461982863572) (lf 16241770610)) (node (lf 35736342749209) (lf 63227757748243) (lf 3309867) (lf 126458199326806)) (node (lf 6862972516324592599178) (lf 68725718605853) (lf 3309933) (lf 6862972516324592599178))) (node (node (lf 24740957921293) (lf 35737953558553) (lf 925775) (lf 10603487262)) (node (lf 10330428900450345598984) (lf 47834058006599) (lf 1711436585662906428) (lf 138550679928886)) (node (lf 106113677893777) (lf 1745107) (lf 3375425) (lf 131956428636256)) (node (lf 11879702699) (lf 1843297) (lf 3539321) (lf 11879702699))) (node (node (lf 1187857) (lf 35738222026797) (lf 1085497268139327664) (lf 138549069316126)) (node (lf 120407194837147) (lf 15638077641) (lf 3326211) (lf 117660629778496)) (node (lf 368681) (lf 14430150809) (lf 3457359) (lf 138554169589866)) (node (lf 106114751783057) (lf 7047274535) (lf 100065222246416) (lf 106114751783057)))) (node (node (node (lf 1105927) (lf 133602810945683) (lf 132506789159081) (lf 10201096216)) (node (lf 12013723795) (lf 1581231) (lf 68727597867093) (lf 12215238710)) (node (lf 17044242358287) (lf 53331750412305) (lf 3473695) (lf 14630469710)) (node (lf 7046897705) (lf 1558296054712582170) (lf 3440993) (lf 7046897705))) (node (node (lf 1006739467) (lf 9002857885867424759956) (lf 1941613) (lf 105563585773596)) (node (lf 30238650327047) (lf 869298094524989600) (lf 2039929) (lf 105565330604086)) (node (lf 53330676293663) (lf 133605092925651) (lf 3359031) (lf 136353804124246)) (node (lf 3288702989) (lf 105181121517887267174711324) (lf 3482023) (lf 3288702989))) (node (node (lf 94567664820362) (lf 106115288703129) (lf 1648379043383132238) (lf 102265185058846)) (node (lf 1269787) (lf 127007083520135) (lf 139104664395965) (lf 117660227125306)) (node (lf 123705863905425) (lf 2007253) (lf 3506497) (lf 15704342629)) (node (lf 11745452175) (lf 1585320401323032608) (lf 3391869) (lf 11745452175))) (node (node (lf 82209907429036952849072140) (lf 68723570860061) (lf 1990771) (lf 12482723875)) (node (lf 120407194820755) (lf 58829979639883) (lf 3547567) (lf 128655746220096)) (node (lf 1482921) (lf 14430052505) (lf 3342675) (lf 136355683172466)) (node (lf 132504104607917) (lf 128108608643239) (lf 9664315408) (lf 132504104607917)))) (node (node (node (lf 2617434119) (lf 8929061901273685835922) (lf 7315742795) (lf 123155503644696)) (node (lf 14161436819) (lf 1532063) (lf 136905641320629) (lf 1425486)) (node (lf 1288046537603203086) (lf 132505178546321) (lf 3195173) (lf 15704342606)) (node (lf 12416589993) (lf 120960977617050) (lf 3162467) (lf 12416589993))) (node (node (lf 2885902347) (lf 11437233557518980268054) (lf 132507057873069) (lf 119857237147676)) (node (lf 118207768879251) (lf 811075) (lf 206716307046456) (lf 119858981978166)) (node (lf 53330676293661) (lf 120410953375891) (lf 3522871) (lf 126458467762266)) (node (lf 12684992683) (lf 139103053766869) (lf 3506547) (lf 12684992683))) (node (node (lf 43431850270727) (lf 136902151184553) (lf 7584194609) (lf 117658348077086)) (node (lf 32437539397643) (lf 1646665) (lf 139104597278908) (lf 126456320278586)) (node (lf 352291) (lf 188022327492678) (lf 3195205) (lf 128658296356966)) (node (lf 62126769446957) (lf 106993846205060452603936802) (lf 3539325) (lf 62126769446957))) (node (node (lf 7674638247921714299016) (lf 106115557187741) (lf 1666395641519685682) (lf 639011)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 3244303) (lf 138551351017536)) (node (lf 10847144904496058220550) (lf 16711852185) (lf 3473751) (lf 10847144904496058220550)) (node (lf 132503030800529) (lf 127008761233574) (lf 126453501706256) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 136905372803303) (lf 138548129792016)) (node (lf 1812127763) (lf 139101174472877) (lf 134156727894226) (lf 15704342563)) (node (lf 121508719730829) (lf 5302214671) (lf 3522841) (lf 827459)) (node (lf 6715398561535624495238) (lf 1117015867253227720) (lf 3440987) (lf 6715398561535624495238))) (node (node (lf 13355901063) (lf 12416622771) (lf 130307900334251) (lf 136349643374616)) (node (lf 1237015) (lf 1581121) (lf 139104933028021) (lf 15436464230)) (node (lf 35736342749213) (lf 63227757764691) (lf 3309863) (lf 119861129461846)) (node (lf 129204227498123) (lf 53332555817037) (lf 3228009) (lf 129204227498123))) (node (node (lf 13624500363) (lf 1515577) (lf 138554573168812) (lf 133051376877596)) (node (lf 1253401) (lf 1745097) (lf 68727329235005) (lf 131953610063926)) (node (lf 123708011454623) (lf 1744981) (lf 3506491) (lf 138553095848026)) (node (lf 15906349229) (lf 139103053717661) (lf 3424633) (lf 15906349229))) (node (node (lf 87420906365067) (lf 12550824107) (lf 132507057856689) (lf 131951999451166)) (node (lf 50031738740763) (lf 15638012103) (lf 3227907) (lf 138550948364346)) (node (lf 1466531) (lf 118211594469526) (lf 3211591) (lf 131957099724906)) (node (lf 132503030849709) (lf 860261) (lf 9663963152) (lf 132503030849709)))) (node (node (node (lf 1335435) (lf 92487031301390908245950482) (lf 136904835915945) (lf 100065759117336)) (node (lf 5570453523) (lf 9298023808194401697964) (lf 2007157) (lf 16643981347)) (node (lf 8117414157133615890572) (lf 53331750412365) (lf 3359007) (lf 16643981379)) (node (lf 7046766631) (lf 1794139) (lf 3318163) (lf 7046766631))) (node (node (lf 92919001391241) (lf 16443187381) (lf 129758144512170) (lf 11678220316)) (node (lf 47832447000599) (lf 1441187618913452064) (lf 1135043461982863540) (lf 16644423800)) (node (lf 53328528793625) (lf 102157552558725185994768402) (lf 3211569) (lf 128657222615126)) (node (lf 1417261) (lf 68725987057749) (lf 3342701) (lf 1417261))) (node (node (lf 9887797121271134789642) (lf 66524816023607) (lf 876647) (lf 10940039198)) (node (lf 101715094446217) (lf 43435608825863) (lf 1711436585126035516) (lf 105565599039546)) (node (lf 123705863938193) (lf 14832804051) (lf 3408193) (lf 133055940280416)) (node (lf 11879702695) (lf 53332555735073) (lf 3187075) (lf 11879702695))) (node (node (lf 9346855575561) (lf 35738222026781) (lf 132506990543024) (lf 1425443)) (node (lf 120407060603027) (lf 1908937) (lf 3350935) (lf 119859653066816)) (node (lf 434221) (lf 15101255881) (lf 3162451) (lf 133057014022256)) (node (lf 132504104607919) (lf 6913024039) (lf 102264245534736) (lf 132504104607919)))) (node (node (node (lf 1543626759) (lf 6863008549520194945170) (lf 1117020816129196200) (lf 10201186328)) (node (lf 14161207443) (lf 1581215) (lf 68727597867061) (lf 12483674170)) (node (lf 1288047087694594070) (lf 62128917192721) (lf 3490079) (lf 15033172046)) (node (lf 89464347826477860678582280) (lf 1558295504352788506) (lf 3490145) (lf 89464347826477860678582280))) (node (node (lf 1812062219) (lf 1499191) (lf 68726792233005) (lf 10469531676)) (node (lf 47830836371463) (lf 581699) (lf 206716307144808) (lf 12214362166)) (node (lf 35736342732825) (lf 133605361361107) (lf 3408183) (lf 138552827412566)) (node (lf 7315267629) (lf 123709890978005) (lf 3359091) (lf 7315267629))) (node (node (lf 1171471) (lf 136902151184565) (lf 1974385) (lf 105563719991326)) (node (lf 32437673631771) (lf 127008023044231) (lf 139104127525053) (lf 119859250413626)) (node (lf 123708011454617) (lf 1745045) (lf 3522881) (lf 16107044965)) (node (lf 792729753094504590) (lf 193520556703776) (lf 3416479) (lf 792729753094504590))) (node (node (lf 114910844559497) (lf 68723839311925) (lf 64329148424243) (lf 12483584058)) (node (lf 120409073901723) (lf 129207314768011) (lf 3383707) (lf 131954281152576)) (node (lf 1482925) (lf 16711868569) (lf 3359063) (lf 138554706460786)) (node (lf 132503030833297) (lf 127558852821190) (lf 117657408552976) (lf 132503030833297)))) (node (node (node (lf 4765048839) (lf 1482805) (lf 7315742763) (lf 126454038577176)) (node (lf 10182981059645284720658) (lf 1499311) (lf 139104664576213) (lf 14362722390)) (node (lf 720663361889681550) (lf 132506252353681) (lf 3227941) (lf 16107044942)) (node (lf 15637815465) (lf 120960977551514) (lf 3309923) (lf 15637815465))) (node (node (lf 11476770955) (lf 1396146674501828646) (lf 139104127639725) (lf 123155772080156)) (node (lf 118208171532435) (lf 630857) (lf 16712114409) (lf 123157516910646)) (node (lf 35736342700049) (lf 133605092909203) (lf 3359035) (lf 128657491050586)) (node (lf 15906218155) (lf 121510733455517) (lf 3539315) (lf 15906218155))) (node (node (lf 43432789811215) (lf 1414163272303001642) (lf 7584161873) (lf 119857371365406)) (node (lf 50031738724379) (lf 5436416071) (lf 139104060407996) (lf 128655343566906)) (node (lf 417827) (lf 188022327492630) (lf 3227973) (lf 131956831289446)) (node (lf 35737416572945) (lf 133606435250403) (lf 3383707) (lf 35737416572945))) (node (node (lf 7674638256168252850316) (lf 139100906021037) (lf 1666395090623021106) (lf 1335374)) (node (lf 85837127663781805736280076) (lf 5436465227) (lf 3457297) (lf 639043)) (node (lf 127005338443943) (lf 16711950537) (lf 3490135) (lf 127005338443943)) (node (lf 132504104607889) (lf 1908841) (lf 128652524994576) (lf 132504104607889))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 132506789404873) (lf 85772107743256)) (node (lf 3422740499) (lf 139101174472861) (lf 134156727894194) (lf 15704809578)) (node (lf 8117288054694580748428) (lf 5302181903) (lf 3244315) (lf 15435874371)) (node (lf 1384489) (lf 1008923978503880856) (lf 3490139) (lf 1384489))) (node (node (lf 13356032135) (lf 12685058227) (lf 130307900137643) (lf 138548666662936)) (node (lf 17044108140563) (lf 35738222010417) (lf 136905641074869) (lf 15704899690)) (node (lf 53328528793629) (lf 63228026200147) (lf 3424553) (lf 123159664394326)) (node (lf 129205167055019) (lf 68725987057755) (lf 3342697) (lf 129205167055019))) (node (node (lf 7453250302387237781643) (lf 35737953558581) (lf 925803) (lf 136349911810076)) (node (lf 31338296188951) (lf 1736904) (lf 1711436585663037532) (lf 133053121708086)) (node (lf 88521223381137) (lf 6241820755) (lf 3522875) (lf 126458870415456)) (node (lf 15906218125) (lf 1135030266232520916) (lf 3449251) (lf 15906218125))) (node (node (lf 96216999387275) (lf 1548349) (lf 132506990739664) (lf 133051511095326)) (node (lf 50031738707979) (lf 13490512009) (lf 3260675) (lf 12885450816)) (node (lf 1859747) (lf 15101255893) (lf 3359055) (lf 133056611369066)) (node (lf 97318524493969) (lf 893029) (lf 10939924496) (lf 97318524493969)))) (node (node (node (lf 1335443) (lf 133602945179827) (lf 136905372803273) (lf 102264782405656)) (node (lf 12013707411) (lf 1581243) (lf 68727597867123) (lf 16644333688)) (node (lf 1302559) (lf 53331750412361) (lf 3408159) (lf 16912449603)) (node (lf 3825606697) (lf 1558296054712647754) (lf 3375457) (lf 3825606697))) (node (node (lf 110511187435657) (lf 16443220149) (lf 129758144315562) (lf 100066027552796)) (node (lf 30238650327059) (lf 1441187618913386528) (lf 1117027414004367540) (lf 16912859260)) (node (lf 35736342749201) (lf 102158438020455122562727954) (lf 3277107) (lf 131955757547606)) (node (lf 3288703019) (lf 68725987057741) (lf 3285391) (lf 3288703019))) (node (node (lf 86321394720907) (lf 66524279136281) (lf 876623) (lf 11678236702)) (node (lf 12416393353) (lf 98531217785703672605851654) (lf 139104664527069) (lf 12482797626)) (node (lf 123708011454621) (lf 16443416787) (lf 3440961) (lf 136354475212896)) (node (lf 11879702671) (lf 193520556802128) (lf 3219847) (lf 11879702671))) (node (node (lf 44533509398543) (lf 68723839311931) (lf 132506722107568) (lf 1425571)) (node (lf 120407060603019) (lf 1646729) (lf 3449251) (lf 123158187999296)) (node (lf 10773348927599370633250) (lf 15101255833) (lf 3277139) (lf 136355548954736)) (node (lf 132503030849681) (lf 6912794663) (lf 105562780467216) (lf 132503030849681)))) (node (node (node (lf 2617368583) (lf 8929061901273753084066) (lf 1117024664621220008) (lf 117657945423896)) (node (lf 12013756563) (lf 1532087) (lf 139104933028083) (lf 12886327360)) (node (lf 1288047087694594062) (lf 132506252353737) (lf 3522847) (lf 827470)) (node (lf 11879653543) (lf 121510733439179) (lf 3514795) (lf 11879653543))) (node (node (lf 2885804043) (lf 31339772796951) (lf 110016382146554406048989228) (lf 10469621788)) (node (lf 47832447049751) (lf 614467) (lf 1693419988130267192) (lf 12214452278)) (node (lf 35736342732817) (lf 120410819158163) (lf 3424567) (lf 123159932829786)) (node (lf 7315365933) (lf 139103322218715) (lf 3391859) (lf 7315365933))) (node (node (lf 43431850270731) (lf 136901614280857) (lf 7584194665) (lf 10603749406)) (node (lf 50029859676187) (lf 117661167575174) (lf 139104597410012) (lf 123157785346106)) (node (lf 123708011454609) (lf 16443482325) (lf 3547567) (lf 16643981413)) (node (lf 1450033) (lf 123709823778976) (lf 3441021) (lf 1450033))) (node (node (lf 6493974569610265067656) (lf 68723839311917) (lf 1666395641519816786) (lf 12885426211)) (node (lf 120409073868947) (lf 14631395466) (lf 3178765) (lf 133053792796736)) (node (lf 98967590600866) (lf 16711950549) (lf 3408215) (lf 138555109113976)) (node (lf 106114751733905) (lf 127558852821158) (lf 123154966773776) (lf 106114751733905)))) (node (node (node (lf 13355786375) (lf 3825639475) (lf 7181459499) (lf 128653061865496)) (node (lf 86321931657363) (lf 1499295) (lf 139104664576181) (lf 14631157850)) (node (lf 1318945) (lf 131956429430984) (lf 3309861) (lf 16241279054)) (node (lf 1400875) (lf 990912328639266970) (lf 3342691) (lf 1400875))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 139104396091565) (lf 126454307012636)) (node (lf 118209782145171) (lf 696393) (lf 136905641238713) (lf 12214640694)) (node (lf 53330676293657) (lf 133605361344659) (lf 3391803) (lf 131956025983066)) (node (lf 12685025453) (lf 139103053766813) (lf 3252619) (lf 12685025453))) (node (node (lf 43432789794827) (lf 1414163272303001626) (lf 7584161841) (lf 123155906297886)) (node (lf 32437673615379) (lf 7047028807) (lf 3162371) (lf 131953878499386)) (node (lf 811043) (lf 188022327394326) (lf 3260741) (lf 133056342933606)) (node (lf 62126769446953) (lf 133056343859362) (lf 83572547584016) (lf 62126769446953))) (node (node (lf 7674638256168252850312) (lf 106115557138589) (lf 134706483716307) (lf 14362001443)) (node (lf 103914386186381) (lf 5436465223) (lf 3522833) (lf 14362001475)) (node (lf 127005875364007) (lf 15101141145) (lf 3539287) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 66528037642343) (lf 131951059927056) (lf 7084346957107568115856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de63b7844b0e41 0x1dee224844b0e31 0x14323bec2e9058d 0x1dfe2a5850d8bba) (w 0x17742a54781822a 0x1e1607281148f07 0xac42aac4f30aa9 0xac427885528f0f)) (q (w 0x171c2e247898a2a 0x12dc3c6c54f0f17 0x1e46174838a8f1f 0xb1a3c9c3dd07e9) (w 0x171c2c9479586e6 0x12e41ea85c58b8a 0x1e6609983d48f2f 0x17023cdc50d0b1d))) (q (q (w 0x177429e479d8bba 0x14ca3cfc58f0a7b 0x66420b479d8f3a 0x145e27985168f43) (w 0x4cc3d1c0b70f09 0x1e9e13686428f4b 0x69e32781a70ca5 0x17da3d4c0e5022d)) (q (w 0x8f23d5c133025e 0x2a408c47ad849a 0x6f426c47af825a 0x14f42a547b18376) (w 0x9bc156825d0f67 0x10e423347b58266 0x1ee61a5877c8f6f 0xfda3ddc39b07ae)))) (q (q (q (w 0x125c24447bd82fe 0xabc3bf81188f7f 0x174c2ea85908f83 0xa54149864e8f87) (w 0x1f1e0a4865e8f8b 0x16523e4c4f50ba1 0x1f2e2a985958b2e 0x1f3e15787cd87a6)) (q (w 0x14da2b5c5b30ad5 0x1e6c1e944ef89de 0x174c2ea854c8a6f 0x1f4e2ee85808fa3) (w 0x13c42a247d58b1e 0x14fe2ea853e8faf 0x1f5c2c347d98a1e 0x1f6e3e985d08faf))) (q (q (w 0x4233cc6790021 0x19d400846838d06 0xdfc1bc82c68ceb 0x1f7e1e082c68fbb) (w 0x14ca3cac36b0f29 0x1e7412047e18bba 0x1f8e3c684b88f3b 0x97a3f2c7e10a95)) (q (w 0x13c429c47e78402 0x1fae28a82410fd3 0x14442bcc5c70af1 0x15d23f7c35f0fdb) (w 0x1fc62e085758bba 0x1cca3f9c4ef0a21 0x1fd637586b9049a 0x174a3fbc5750b1d))))) (q (q (q (q (w 0x13c428a45d38baa 0x1bbc126874e89e3 0x1a040bb45158d7a 0x1fe62ac82c28d03) (w 0x1fee332844b0cb1 0x1ff637a844b0dd1 0x13b60b784ed0a41 0x121a290c7cb055d)) (q (w 0xf7421647ff892e 0x159e2ee85669003 0x160a401c3170fbd 0x101439548058baa) (w 0x101435448078e5e 0x1fbc08c48098d4a 0x1962405c64f0d3a 0x198a406c66108a2))) (q (q (w 0x1922407c659089e 0x1aba408c26f04da 0x462409c62d04f2 0x19bc00848158f12) (w 0x1c44228872a8cdf 0x19f633e8010902f 0x20660cb819908dd 0x11b423482eb0829)) (q (w 0x198406a863e882b 0xbb4237463f8db6 0x111c353481b85d2 0x171c2dc481d8d52) (w 0x16d240fc5410b73 0x10cc23445dd8bba 0x208e3e882ac9043 0x14d2412c331058d)))) (q (q (q (w 0x16d2413c5b70baa 0x1ecc12f47c98f92 0x20ae2e684de9053 0x20b60b780030a32) (w 0x19a2417c3fd096d 0x17542db4831891e 0x20ce2e084b88b6f 0x16d627a85b508f1)) (q (w 0x20d63b4824d0de5 0xa418c8310cd5 0x8fa26fc4e109be 0x1892270c4f50a66) (w 0x98227ac24b049a 0x93434b45338f66 0x13cc2a348378d26 0x151e12784b889e7))) (q (q (w 0x17421efc16707bd 0xbac19048398a7a 0xac241dc46908da 0x10e4216483d849a) (w 0x210621c84d6907f 0x11f2421c24d0ca9 0xeec1634845840e 0x21261a984ae908f)) (q (w 0x135a425c7e5047d 0x97a426c4dd045e 0x101c233484f840e 0x214e1ab84dc90a3) (w 0x15642b6c5cd0ad9 0x215e247872290ab 0xb6242cc24f0df1 0xb1a16cc36505c6)))))) (q (q (q (q (q (w 0x9cc319485b8696 0x1e763ce84b690bb 0x8e011802706c9 0xba442fc351058d) (w 0x218e1a982c690c3 0x21961b3836d058d 0x219e16383510735 0xb1a434c37d058d)) (q (w 0x20ac2ac486b876a 0x12c22acc2c30006 0xb1a269c4d3045e 0xba41eb482b862e) (w 0x21be1a984d690db 0x182a438c34b0731 0xb5a439c6930496 0x14841e8487585c6))) (q (q (w 0xc5618a83d48a43 0xe6c43bc3570909 0xedc26d4879866a 0x21f6171836490f7) (w 0xf4243fc7ed06b9 0x2ac08a48818f36 0x22162ea850e9107 0x4bc12f87d9022d)) (q (w 0xb841fc488784de 0xf74242488985d6 0x22360e284d69117 0xe6c1cc804305f1) (w 0x8fc3f981188087 0x224613c82ac911f 0x11a2449c7e30559 0x1014237489583f2)))) (q (q (q (w 0xd7c3fb83d4912f 0x160e44285829133 0x22160eb83fd08dd 0x110a434c37710d1) (w 0x110e23784670382 0xc4c08b879b07a9 0x35408a489b80ba 0xb1c19882f6913b)) (q (w 0xe443ea83d0913f 0x1fa63f4857c8fab 0x1fcc11f48a1847e 0x462451c1150fe7) (w 0x342452c35d0fda 0x1fbc08a407580ea 0xc3c1ea47ef816e 0x158e2b182c2914f))) (q (q (w 0x1a5a3e8c7d10999 0x9bc34a48a98f8a 0x1f1414d86971157 0x114435248ad8c9e) (w 0x15f62cb857c915f 0x22c635284510d35 0x20e612f88390999 0x14ea459c3530909)) (q (w 0x9bc34b453b8aae 0x22c41ee88b2916b 0xf4c3cd81169163 0x22c645882c68f37) (w 0x2dc08a48b390b6 0x22e6225869a916f 0xb5a2aec55d0585 0xfd445dc3f7004e))))) (q (q (q (q (w 0xfd43d083fa917b 0x93c0aa860a8f43 0x135a45fc693106e 0xdd430548c1892e) (w 0x231614d86949187 0xb0a463c0e50725 0x8a425845618ac2 0x12d2464c4850916)) (q (w 0x12341e788cb8b8a 0x233626e84d90742 0x22a6096813f1151 0x1a4a42ac8550585) (w 0x7f42f448cf852e 0x234609981310d2e 0x16022c3c5970b0d 0x2dc11f45818f06))) (q (q (w 0x234e1dd84d68f07 0x3941e8879f04bd 0x10ac02282f68f3f 0xf0426b48d5885a) (w 0x2dc34948d7893a 0x236e1a883d691b3 0x23760eb83fd08d1 0x1ab445e83fd0969)) (q (w 0x2386202846691bf 0x862471c05d022d 0x5840c2421982ca 0xf860b383e0830b) (w 0x86a0d5c1630355 0x59410b421b82ca 0x8560b28214842f 0x682269c35709a5)))) (q (q (q (w 0xf9420041a182b6 0x100e1f284028803 0x82a106c15d0419 0xf9c21b420b82ba) (w 0xcbe15c832e886f 0x5ea196c2b90659 0xad4167417b82b2 0xf6e0af83da859f)) (q (w 0xa274c4e90005 0x138c00144eb89d6 0x1396272800289c7 0x5ba001c4e70005) (w 0x146c0b744e78a32 0x146e28e816e8a33 0x6520b7c51f02dd 0x156c16141958a4e))) (q (q (w 0xb0e2af82c28a3b 0x1422229c5b108a5 0x171c28145098baa 0x6562e381948a07) (w 0x142a27ec5b309f9 0x155c27f450b8b2e 0x14162ab850489ff 0x148a28fc5cd0b35)) (q (w 0x173c27145238b9a 0x14662e7851889c7 0x169228ec5cf0a39 0x16fc27245278b7e) (w 0x146e2df851a89cb 0xa2abc5bf0ab9 0x16bc16140038b5e 0x156e2c685708587))))))) (q (q (q (q (q (q (w 0x1582274c58d09d1 0x1524275455d8b1a 0x5860b0801089d7 0x420b3c1670021) (w 0x594008416382c6 0x1526326801082cb 0x422afc68b0021 0x1a3c00845618c56)) (q (w 0x163634380108ae3 0x5da008c5e70021 0x340bb40098012 0x3e0078176801b) (w 0x5de1f182bb07b5 0x97a1edc1311135 0x240b245978a7e 0x9b41564165801a))) (q (q (w 0x16963c584b48b37 0x193a2d7c555055d 0xa7c34945b1853e 0x16fe137825e8b67) (w 0x171e25c87f106b9 0x9b42e6c0d504bd 0x165e2cb850e8b9f 0x122a2eac34d10ed)) (q (w 0x1a4a1a7c487069e 0x113c35345e78522 0x193634d88b30c57 0x46405a80b109d5) (w 0x2d63e882ae8163 0x12ea343c2971155 0xff4345c2b10f1a 0x1a3e236846703ae)))) (q (q (q (w 0x3400780090cdd 0x1f4619184888f1b 0x220a43bc78f0559 0x53c305862d01ae) (w 0x110a44dc11f02aa 0x75c05a48ab880a 0x1014233846f0866 0x1f1414888d8816b)) (q (w 0x9bc078869491b3 0x2244156862d11cb 0x18b4075864e9123 0x94444881350256) (w 0x23a6246848491cf 0xab2475c2d506c9 0x1f6c1c848ed8aaa 0xf6421988d48fb7))) (q (q (w 0x16e42e88477098e 0x23be1c885850fa6 0x1e322e3c0ad0b8d 0x132a478c25504b6) (w 0x1f6e13980dd0fb6 0x2a4479c2071145 0x182c34988bf0d2a 0x5543e28291051e)) (q (w 0x6f422248bf823e 0x2ac43f48f58862 0x51432783291136 0x228243fc1550c16) (w 0xd74127889b840e 0xa3c46c86930d2a 0x22e435448a18522 0x171e12785c69173))))) (q (q (q (q (w 0x23de05581291149 0xca41bc88a10c15 0x1aac16383670d3a 0x1a1c34948a18c9a) (w 0x94424785c71126 0x23e621c862a8d0f 0x23ee34386af09ae 0xc7434d85e9027a)) (q (w 0xca4450869707ae 0xde41a9869d0c16 0x1ab442f82c706ce 0x228645c864d0d56) (w 0xd6a47ec43911a9 0x15742d548ff8606 0x168c20145ab886e 0x1a6a481c5191203))) (q (q (w 0xca443f869711f6 0xde41a9869d0c16 0x22e4450811f06ce 0x1aac356885f058e) (w 0x11d425c487f8c9a 0x17447b4475847e 0x514305864f1143 0x4a4441414582aa)) (q (w 0x81c07a869482ab 0x14ec0aa823f0c9e 0x2b425c85cb0a2e 0x17a41488693049e) (w 0xf5a07ac0d3063a 0x3d606980f5117e 0x1a5c12887e311cd 0x2104357848f01ea)))) (q (q (q (w 0x22e407ac39b0086 0xde41a9869d0c16 0x21fc34f83670696 0x1aac356885f058e) (w 0xeac3ed43678c9a 0x21fe069839a8fb7 0xb1a441c4a309ad 0x239e1b388bf86ee)) (q (w 0xeae06b83ab0721 0x182a47bc22f09b9 0x5340a485e91142 0x228611784ae8293) (w 0x119a47dc44b0d51 0x16143c584b507fa 0x135c45084dc920b 0x119c0fd83209143))) (q (q (w 0xf3a483c40908d2 0x15e42c8835b05fe 0xd6a484c585100a 0xbf418183cf0fee) (w 0x1e323fbc909071e 0x241e254828b120e 0x1a4a484c1930805 0x242e14f8695040e)) (q (w 0x1fda486c8950f19 0xf14163490f8652 0xa1c489c4dd1223 0x49c099862d0d2e) (w 0x23e647c86ae922b 0xb1c437c35110dd 0x23e635788f9122f 0x7ec48cc1f50f19)))))) (q (q (q (q (q (w 0x22e447c869a9237 0x247643788a091f3 0x10da48fc8d90d2d 0x10de26384cb036e) (w 0xb44490c40707e9 0x249619183909247 0x20dc25b88dd0561 0x1a5c1378695052e)) (q (w 0x23e61b988f891bb 0x21bc1c5879110a1 0x1abc21c83cb11f2 0x113c353844b0d52) (w 0x243c34e84510d4a 0x64c28e89008f23 0xe3c25a84b9064e 0x17442eb87d30f16))) (q (q (w 0x155c193838e91f3 0x10dc21985a9120a 0xc3c18688f9098e 0x113c228830b05fa) (w 0xaf421b4327891e 0x13b42d385ad0806 0x12e40db81930446 0x1e2c26384cb096a)) (q (w 0xf3c2c885930ba6 0x1e442478327057b 0x1ab433686990d46 0x113c228844b0d52) (w 0x13741628906864f 0x1a9c21c88a109ae 0x18b4228844f0d4a 0xe841d383a90d5e)))) (q (q (q (w 0x11cc22586a9064e 0xf7449143278796 0xb9417084668807 0x11b417584688b5b) (w 0x23e615886968f23 0xb1a480c1fd08dd 0xc9c35588b10666 0x241420188ae920b)) (q (w 0xc9c22586a90d56 0xf7446449058c56 0x22cc16288af120f 0x1aa419386ab0872) (w 0x1a743fb83230896 0x1a923fbc62b120a 0xe3446a845107ba 0xc9c3fb862b0d56))) (q (q (w 0x24161ee842a8fef 0xcce24e83330909 0x113c35383dd11f9 0x1aa4355838d0d4a) (w 0xe9c35783270896 0xfe2193c4510fee 0x246c19047f785a2 0x2284162846708d2)) (q (w 0x123411784b507fa 0x246e35684dd09ae 0xd6c1af8089065d 0x193c075811c8113) (w 0x101c3c9411d8222 0x2344456432f9166 0xaa615486970566 0x29408f80550239))))) (q (q (q (q (w 0x249e075839c823b 0xb1c20485ad0f25 0x6ec117849d0f1a 0x10e426e84d71002) (w 0x3bc17a839c9253 0x232419f866f1257 0x22cc19782c505a6 0x113c353892907ba)) (q (w 0xc3c42a8088925b 0xcd4458408985fe 0x24b43164855858e 0xe8449486af0762) (w 0x2472497c44f0d4e 0xe8435789318872 0x12d448484b89267 0xac411b820a9213))) (q (q (w 0x75c0fe869704de 0x22d410549358442 0x82e110823711b2 0x82c48f88910735) (w 0xd6c1af83230656 0x82e1d082ff079a 0x81c110c5e70d2d 0x3c432786950266)) (q (w 0xf54191839b01d6 0x132410585e788ee 0x17742e9859508f2 0x170c2e485550aea) (w 0x5dc48485cb0b82 0x15742d1859d0a62 0xe8434c86a30a3a 0x18b424783af08aa)))) (q (q (q (w 0x82e22784330762 0x237c0788423073d 0x236434b826f0d2a 0x164c2e9878b0992) (w 0x3c6219869d0b22 0x3ac3278133123d 0x1a7407883d50736 0x1a741ad835f0646)) (q (w 0x47c12282a881e3 0x13241ea84b904ce 0x15d42e985930b82 0xb2c07885770af2) (w 0x10cc10582db061e 0x1aac247869d0742 0x24cc1d8862d0d5a 0x113c353869f125e))) (q (q (w 0x3c619384510d4a 0x1774157893508f1 0x1a5c2e585c10aaa 0x14c40fe84b502ee) (w 0xff40eb832b0b3a 0xd6c1af855d0bd2 0xc4c1e6846708da 0x1a8c18582ff061e)) (q (w 0x123c1d7844f0d32 0xd7c08e83088417 0x16542f38478823b 0x5dc2e085c90bba) (w 0x15742d1859d1212 0x115434c86a30a3a 0xaa6316848f089e 0x123c34e88d911b9)))))))) (q (q (q (q (q (q (q (w 0xabc48f43cd8d5a 0xff423481d7079a 0x164c2aa878b096a 0x123c34e83d50b32) (w 0x28c03a43cd8d5a 0x119c234860b0642 0x12e41fe8245018e 0xb1c2b4878b096a)) (q (w 0x47c1cc82f1023a 0xd7c19180a5079a 0xaa416d82cb06b6 0x1a741d083cb0416) (w 0x1ab4355848f075e 0x24bc49983b10c5a 0x1a9422786a70d3e 0x1d6078832708a2))) (q (q (w 0x31e28e85a31211 0x10b40dc829b0355 0xc8c17a847707b2 0x193c075839b073a) (w 0x11a418583d511a2 0x170425a83fd08ce 0x15e42ba85b70b26 0x18b407880750aee)) (q (w 0x1aac49983b1091e 0x1a941d086ad125e 0x1a7c22786a708a2 0x24a44504075864e) (w 0xd141d686af0872 0x1a9422786a700ea 0xeca03ac3a108a2 0xfd2075c5570b16)))) (q (q (q (w 0x23ea078c47707b2 0x234196407580ea 0x1774046c47908ee 0x15b424780c70b82) (w 0x100c458411d8ff2 0x16740bb41b98672 0x182a08ec55d023a 0x16541ea88a90f2a)) (q (w 0x8c1fc420b8b92 0xbd4076866f05aa 0x2094011c3990736 0xc3c10584b507fa) (w 0x123c316811d05b6 0x1a6435183b1075e 0x6e435583590742 0x112c354844f0d4e))) (q (q (w 0xeb434f84510d4a 0x1a9c0dc89310d5e 0x112c22786a50d52 0xc9c34f86ad08a2) (w 0x1a9a03ac0750742 0x112c22786a91262 0x170c2e98436823b 0x123c2ab80c70b52)) (q (w 0x242429385a88417 0x174c2e082a9886e 0xc941ad85770aea 0xbfc187830d0416) (w 0xaf4247844f08a2 0x82e2278451091e 0x11b42f484091231 0xf3c18583130f6e))))) (q (q (q (q (w 0x228425485c90b2a 0x1abc21c88411236 0x113c35286a70416 0x19b434c86a308a2) (w 0x11cc35483cb0d5a 0xaf603a844b0d3a 0x148434b82811219 0xc960eb8267037e)) (q (w 0x1cc02d805709d5 0x13b4078804b0656 0x242410e81930b4e 0x136424684af0972) (w 0x17743c58325119a 0x163c2c9813909fe 0xc6c1e785e90b32 0x18b43db81d70616))) (q (q (w 0xb6c20385ad0f22 0x10e41dd8847077e 0x82c35286a70d5e 0x1a643518451089e) (w 0xc9c34f86ad0cda 0x1d422586a90d3a 0x222025c2bd08e6 0xc3c22880c70fe2)) (q (w 0x13b42d34057861a 0x24240db82230326 0x131c26584b50972 0x15dc2ba85d30b82) (w 0xd14483832306b6 0xc3c17f845100ae 0x9940fa81aa80af 0x2004482846d008a)))) (q (q (q (w 0x18b409388ac80b7 0x16c219892d099a 0x1a9c49486af00ea 0x1a7c22886a5089e) (w 0x174c2c983d1064e 0x121c04485770af2 0x17a402b848d0926 0x1a8c185830d0626)) (q (w 0x1a74356866d0d32 0x1a9c49486af07ba 0x1d422586a9089e 0x1144352804b0d56) (w 0xb6c4814057864e 0x237c0db82230326 0x131c26584b50972 0x1a94356866d0d46))) (q (q (w 0x1e4c203885480b7 0x16c19188e88113 0x15d42e9878b06b6 0xf3c2c785910b26) (w 0x1a7449480570d5e 0x1a9c04482c907ba 0x1aac22886a5089e 0x1d422586a90096)) (q (w 0x17a202bc3270d3e 0x47c01e803f00f2 0xf3c1e8866f0626 0x164c17382e105a6) (w 0xd6c21885791166 0xf74191833f072e 0x10e42d6403d8592 0x175401e89071162)))))) (q (q (q (q (q (w 0x1a9c1ee808900ae 0x1a74228844f0d4a 0x1aac03a844b0d52 0xf6193869f0096) (w 0x240446885b1106d 0xaa201fc3fd08de 0x16442c985d30f16 0xfc25c404b891e)) (q (w 0x2344236403f896a 0x132c26388ad0866 0xf4401f85c30ba6 0xc3418985e90096) (w 0x123c354830b061e 0x10dc160808c807f 0x156c28f85a902ee 0x88c0b784e70a36))) (q (q (w 0x12d425c81b70326 0x174c3c584cb098e 0x163c2c885930bba 0x1a8c247803f079e) (w 0x6e435583590cda 0x1144352844f0d4e 0x1eda01fc69f0d52 0x474423840705d2)) (q (w 0x1a9c0dc803f0d5e 0x1ab4228844f0d4a 0x119a01fc6a90d3e 0x112c01f404b899e) (w 0xf6193803d00ea 0x166201fc7cb07a1 0x23d4482405791da 0xb941fb405b87ba)))) (q (q (q (w 0xbb43db407587f6 0x2641a1407985d2 0x3d43054089873a 0xd9c45c80c786fe) (w 0x1ab401e86a10d3a 0x193c09282ae81e3 0x3d6148829f0d2e 0x5dc28f85a11211)) (q (w 0x3d4349820708f2 0x101c415846f03ae 0x114422586a50d52 0x175c2aa85dd0f16) (w 0x9cc26585db0ba2 0x123c1d083b90c5a 0xb1401e86a10d5a 0x5142f440f585b6))) (q (q (w 0x182c343869702ae 0x1ab43dd811f06fe 0x26401e86a10d3a 0x3c408ec3230686) (w 0xd9c16284ab01ea 0x1abc355803d0d42 0x239c35040f18832 0x52432740f5807a)) (q (w 0x20ac1eb41438286 0x50c43680f4828b 0x1a8434e869f0652 0x123c3ed862d007a) (w 0x1a7434f83290d5e 0x171c2d941438d5a 0xdfc072860b0c9e 0x1a7c194848f11de))))) (q (q (q (q (w 0x3c40a183a110be 0x1aac34e803d0d42 0x3c631586ad0d5e 0x1a520a1c2ed0885) (w 0x34c3f340f181e2 0x50a0a4c39b0912 0x22ba0a1c2c51056 0x64e32682e3065e)) (q (w 0x3c20dbc2e30f25 0x2ac1af41b98326 0x50e0a1864c8417 0x6e401e86a101e2) (w 0x47406340f191f6 0x1a7401e86a10d5a 0x882063c2c50d56 0x12e4305824f04a2))) (q (q (w 0x131c2eb878b06fe 0xc5c20384670866 0x1a8406383a1115e 0x1ab4355848f007a) (w 0x1abc07a82c50956 0x182c2e388ce818f 0x31c34f832906fe 0x1ab4355848f0d3a)) (q (w 0x3c407a803d0d42 0x3c60c980c78d5e 0x3c401e81430d41 0x110a063c8fb018e) (w 0xc8c23d40f1880e 0x31c1b680f4823b 0x23ea01ec03d0d42 0xf422786a700f2)))) (q (q (q (w 0x26417c839c807b 0x31e02183430016 0x1eda01ec03d01e9 0x113c35286a7080e) (w 0x3d622586a908a2 0xec421189270c59 0x101405a88bd08ce 0x64e1bd82c68287)) (q (w 0x22b40a141b9807a 0x50e32787c50d2e 0xa7c1ea887300ad 0x1f141858697115a) (w 0x6e422886a50286 0x15e01e83590c9e 0x152c10380ad09c1 0xabc34988730c16))) (q (q (w 0x1a5c456829f0706 0x1aac357864f0f8a 0xf4207846f03ae 0x2314357805705d2) (w 0x15e47d86a10c9e 0x182c0a1c3830325 0x1a8402b803d1152 0x13340eb882080af)) (q (w 0x16442aa85d3055e 0x2d418583d30b32 0x1f1434b88ad016b 0x23ec01e88af080a) (w 0xef41c182c68327 0x22a409d860b0c5a 0xb1a0dcc7c50d2e 0x6e401e421d877a))))))) (q (q (q (q (q (q (w 0x15c35783a10326 0xdc416340578d42 0x101401183310373 0x18b41d880b48047) (w 0x8e35784050046 0x88628d85290341 0x1a5c4568023115d 0x23ec01e86af0f8a)) (q (w 0x8c45488c28047 0x101405a4023807a 0xe840c986ae816b 0x1a8402b869d0046) (w 0x1a5c09f88c28047 0x15c34e80230f8a 0x1df2011c6a1007a 0x210420284670946))) (q (q (w 0x22bc01e88fb0872 0xc2c0eb87ce80af 0x23ec21c87b70f22 0xa6c09d869504da) (w 0x193c3e2840b0d2e 0xefc31688af007a 0x8c02b83a1108e 0x1332011c69f0d42)) (q (w 0x18aa02bc3d30f86 0x9c0c240238046 0x88e14d890a8327 0x64e1fb819307e9) (w 0xfdc0c1836310e9 0xe7421183f50326 0x239440941838736 0x45c286854b055e)))) (q (q (q (w 0x7ec34b818301a6 0x17a40eb88d103fa 0xc04189846708de 0x1aa420286af0616) (w 0x1144352803d0896 0x19bc19d88748307 0x9961fa83f7004e 0x99421187b908cd)) (q (w 0x10141cd839d05ea 0xaa61b482c684cb 0xfdc013887505c6 0x914260402787ea) (w 0x1a5c1a982b1057b 0x119c0eb81fd0efa 0xf543e5842308d2 0xb06211846911a2))) (q (q (w 0x2641a581b90685 0xf6c2f482c10732 0x60c13280d3004e 0x112c35286a9080a) (w 0x9e350803d08a2 0x8a0c1c3710551 0x22f2013c69f004e 0x22da0dcc3f505c6)) (q (w 0x202a132c32310fe 0x1a7405582ff0602 0x8741c181830c16 0x7f434b80b51026) (w 0xc4c23785e911a2 0xe84357810f0616 0x23e2154c03d080a 0x13040eb824511e2))))) (q (q (q (q (w 0x131c163848d1036 0xd441d084330876 0x2184233846f11a2 0x16642c885550ba6) (w 0x1abc20282a9079e 0x23ec457803d0742 0x1a7c01180270d42 0x2260448398804f)) (q (w 0x22542cc85af0d2d 0x6fc185878d07aa 0x129448a826703ae 0x1e426e846908ce) (w 0xaa621c8841080a 0x1a84457803d11f6 0x3d2011c0270046 0x9c011884710c2))) (q (q (w 0x9bc15640238d3e 0x3d6076839a804f 0x20b2160c26f055d 0x97c10f80610412) (w 0x145c27982ad022e 0x8c31542098aaa 0x4b405588988047 0xf44348022843f)) (q (w 0xb4e14584dc8047 0xff43db42db887a 0xb9e252878c85cb 0xbe6228844b1011) (w 0x1a72192c82b0f6d 0x8c1d3890f0306 0xf2193c03d0d56 0x2184154432b85f2)))) (q (q (q (w 0xf422586a90f6e 0xaa619386af0656 0x1562193c1830079 0x21405c82cb01ce) (w 0x161c1ae835b072a 0xe8c23e85bb0afa 0xca448783d9074a 0x1a54193869d0372)) (q (w 0xa7c111829b0d26 0x1a6435182a90c9e 0xcac35580230cda 0x15f447f40b98c56) (w 0xca41ec847d0b76 0x88c193869d0372 0xbcc35382a90c9e 0xcac35580230172))) (q (q (w 0xf443488af0d42 0x6e41b188b08047 0x2e63c983dd05c6 0x2302073c8230995) (w 0x7d42384223908e 0x2d613780b48537 0x22ba14fc0a90229 0xf431582f90172)) (q (w 0x14403b40238046 0x2e621f84d8807b 0x14b2154c86109ad 0xb1a0f1c1e30a32) (w 0xe72179c8471106 0x211c42042f9843a 0x12ec22f82b0864f 0xcbe24784ca8657)))))) (q (q (q (q (q (w 0x1e321a1c5c507a1 0xf221a2c2850502 0x77c2764363858a 0x2dc08c41db83b6) (w 0xd161a284da86cf 0xdee21c8079122d 0x11ba1cbc7870b31 0x89c10a419b8336)) (q (w 0xe6621c8790844f 0xf5207ac33f01e9 0x15f42dd43b39196 0x10de194835c879b) (w 0x224a1adc32906b5 0xca44524443891e 0xca42e344678156 0x8e011869a88ef))) (q (q (w 0xd1620884bd0689 0xd44255c2ed058d 0xdf61be87de89c3 0x17423344ed87ae) (w 0x13fe054888e88cf 0xd1228dc0f90735 0x3741c8434589c2 0x149e1ee87a089c3)) (q (w 0x14b6361844f0d6d 0x1b22298c26f0d61 0x9cc266455784a2 0x37c07084ea8ab7) (w 0xfe40e6881a8ad3 0x1a4c22886c105c6 0x15b6176844b0d8a 0x1ada2c3c1cd07f1)))) (q (q (q (w 0x17435b456d8ada 0x1ac409782c08b17 0x168e15082990ca2 0x7b40f786b30bd6) (w 0x169e349846d03ae 0xa4c14c85310d65 0x174c2d384330992 0x12d42e585c30aaa)) (q (w 0x12d61fe8693091e 0x1014298c58708dd 0x1b2c25a85308b4f 0x1a4c2d386c906f6) (w 0x1b1c35b84510d82 0xd2c24245318a5a 0xf7416385a786a6 0x1b0422886b68b53))) (q (q (w 0x14b42b685310b52 0x1b1422586b68a63 0xa8432845318a62 0x1e4c48786c68b5f) (w 0x1b041b484050d72 0xb1c22586c508a2 0x9bc19743698ada 0x1acc35886c70b63)) (q (w 0x1b2414982991116 0xf3c2c885d306d2 0x1144360830b074e 0x2104365834b0d26) (w 0xb1c1a9844b0d8a 0xda629888610ada 0x1944363812f08cd 0xa4c150888b0d66))))) (q (q (q (q (w 0x17ac34984510d82 0x1f7418e86b90c1a 0xe9c487446790ca 0x1e5435e86b90b67) (w 0x6bc10445bb8fba 0x45c130818f00be 0x145c27982c1055a 0x1e6413785990aaa)) (q (w 0x1acc32886b10266 0x34c14982a10532 0x1afc33886b50736 0xd2c18586bd0d26) (w 0x114436085a90d8e 0x112c36288410d96 0x21842b682c706a6 0xa4c35942098a62))) (q (q (w 0x1e2c25c82510b87 0xa8432881550a22 0x18342f580d3091e 0xc741cd86c90d72) (w 0x8241bb88650fba 0x16a442086c70d96 0x1144360853110c2 0xd4c349844b0d8a)) (q (w 0x5562b682c70696 0xd4c22584670d89 0x8262b682c70696 0x14c410483690d79) (w 0x169a0aac1550d76 0x55435b420987ba 0x82c30641558a5a 0xb2443287dd0d72)))) (q (q (q (w 0x8ac068420b82aa 0x119e14484da86d3 0x1af4185821f0b5d 0x1944189821e8a63) (w 0x11bc0f782a10bd6 0x60c30686b90a62 0x101443486bd0286 0x114436081550592)) (q (w 0x1adc349844b0d8a 0x16642aa85a2843f 0x17ac189814107aa 0x75c0f681ef0d66) (w 0x1b0c3db86cb08de 0x1a4c22586c5089e 0xa6428d41ed8d6e 0x9400f80d1028e))) (q (q (w 0xb5c35d8005000e 0x94430687950b76 0x1b1c24784b9048a 0x113c36181550412) (w 0x87c36484510d82 0xb1c1a5835506a2 0x171435b86930ada 0xd4c42086cb0f32)) (q (w 0x112c36282c706a2 0xc2c35b844f0d86 0x43c1e5856d0642 0x1a4c0f685c3003f) (w 0xd560be83f683db 0x7b634981ed0b5d 0xa4c328801f0d65 0x1b1a00fc6930542))))))))) (q (q (q (q (q (q (q (q (w 0x1144360888b096a 0x7b41a5821f0d92 0xd441a988410d96 0x112c362856d058e) (w 0x7c35b844f0d86 0x7b61378442803f 0x10bc1f881cb08d1 0x15d410544b58856)) (q (w 0x247436582c10a96 0x72c2f58801025e 0x113c36181d703de 0x1af410f84510d82) (w 0x194422586c5003e 0x1ac414986b30542 0x146e35b86930532 0x15ec02e856b0611))) (q (q (w 0xc2c18e820b0bd6 0xa84328851b08da 0x1af434981550592 0x1adc22586c5003e) (w 0x1b1434984b505e2 0x1b0c22886c10896 0x217c0aa86b7089e 0x9440f641558ada)) (q (w 0x194435986b10256 0x1b1c15082930532 0x1f7436582090c1a 0x1af40aa8439058e) (w 0x1a4c10f86c9003e 0x112c36186c10d8a 0x15b435b844f08a2 0x82425581b8803f)))) (q (q (q (w 0x126c243415587ba 0x6fc236420b8422 0x94609c8628843f 0x105225ac20708f1) (w 0x85228dc17103ca 0x14c624584850452 0xfd41fd81990309 0x9b409b82ae830b)) (q (w 0x15ee17683f88adb 0x11ea2d1c87d10cd 0x81c11e45af840e 0xaec1f1882c8b77) (w 0xd94168886687c7 0x170e20283f685a3 0x1b422e2c85f07ad 0x2dc1ae45c98896))) (q (q (w 0x195409885ee8bab 0x35431b45d78dde 0x190a2f3c6d10cb2 0x17a636f866501aa) (w 0x10b2315c3b107a1 0x2dc447462d8876 0x3400486748c9b 0x342a4466d801e)) (q (w 0x19e2337c00f0012 0x19c6004800d001e 0xb5a1a1c3430971 0xf741fb468780ea) (w 0x12be42984ae8d27 0x12b234ac43f0a35 0x20ac23744ad895e 0x1a6e21c8468895f))))) (q (q (q (q (w 0x136234fc8570e3d 0x12343e846a1892e 0xc6618c82c68d47 0x1a961758463063d) (w 0x1a9e0f481e50cdd 0x24443ef88470791 0x68c31646a986ae 0x8b411284868d5b)) (q (w 0xb1441580f0844b 0x10e447b8840845b 0x136435484dc8d5f 0x1afe20284688d53) (w 0xf2210fc43f043d 0xe5c1e8478786a2 0x9543048655027e 0x12942608143048a))) (q (q (w 0x10440cd47a18742 0x12c260419b90c2 0x12e20888610336 0x13620cdc6a70c9d) (w 0x113433146a78872 0x101433084bd1082 0x1e823dcc40f10be 0x21a432f846f03ae)) (q (w 0x12c33747a190c2 0x11ba025c7b90f42 0xaf4156419b8336 0x4fc1ea85990aaa) (w 0x195412d84c0857b 0x128c26d8267057a 0x21a416386090cbe 0x66c174830b0286)))) (q (q (q (w 0x66e02587b90cde 0x129426d822b0981 0x12e3dc804b0336 0x193a0cdc31b058d) (w 0xe9c32e42bd8346 0x6de17681b68f43 0x19ba206c40d07ed 0xbd42a442bd857a)) (q (w 0xb8c2d447b9867e 0x1f0e20382c68b53 0xd3c02dc49f00b6 0x614337820f090e) (w 0x1402281a9034a 0x1e4c1ee83fb0332 0x6042a440458b52 0x121424381ab0136))) (q (q (w 0x6aa0c2c49b0416 0x26c10885490302 0x16a0d2c485090e 0x109c33781a50942) (w 0xf741fd8199037a 0x16e02285a90f26 0x6ae0bf82970355 0xe9c31487c70211)) (q (w 0xe541c780dd0742 0x6f42d28584837b 0x197432d85c70c12 0x15243dc833d0132) (w 0x19443278181034e 0x232433583230356 0x12841178231093e 0x6140d28669091a)))))) (q (q (q (q (q (w 0xff41ee83fb02ea 0xbc402285a90f26 0x66415e805b120a 0x16a43c983dd07f6) (w 0x10b421c87fa808b 0x85202dc3dd008a 0x193c0ba817f0532 0xb14258848702ff)) (q (w 0x1e4c1fd8199082e 0x16c22281750b52 0x6161ee8045085a 0x102c163817f069d) (w 0xfec3c98445030a 0xf74022842d0b52 0x8243e1405b80b6 0x16e2d4879300b6))) (q (q (w 0x1f0c3378213069d 0x1e4c1fd81990c5a 0x16c1ee80450b52 0xb1424c852682ff) (w 0x232420582c6830b 0x1214337843d030a 0xfec0cc809b0426 0x11421685a90f26)) (q (w 0x16e0bf805b07ba 0x616337843d0961 0x6140ba849f0889 0x121c1a782c70816) (w 0x114216817f00b6 0x16a43c983fb0332 0x26c10c404587ba 0x199a02dc2290906)))) (q (q (q (w 0xf3423e409b808a 0xa7a0bfc329086e 0x50432f41858242 0x1eea0d2c7ab0bc6) (w 0x12a416341a78772 0x218c26d41ab89b6 0x175a0dec2e910c2 0x127446941a5834a)) (q (w 0x59600781648417 0x18a0afc15f07c5 0x3e2107c4e509f6 0xe6a002c005000e) (w 0xf7445d40078742 0xc4c30240f98f26 0xc4c31b42118e46 0x1d420b42138bc2))) (q (q (w 0x8bc260421987ee 0x8be222842c8453 0x24006800f0ae1 0xa5e34383fa8463) (w 0xa7e398848f0e69 0x11a215ec337073d 0x12b405c433d884a 0x3c0b3438f887e)) (q (w 0x5820b3c009001a 0x123c3b64161801e 0x12b426c439f8ee2 0xd94171885e87c7) (w 0x1e191800686cb 0x132a20bc7c9065d 0x8fa1c8c3910d46 0x223426d4427840e))))) (q (q (q (q (w 0x34004858c885b 0x240b14437801e 0x2433e4163801e 0x11a2222c00f001a) (w 0x11ba241c4c109a2 0x7e420881bd837a 0xa4c1a281bc890b 0x136423284c0837b)) (q (w 0x10140c94345837a 0xa4c17383448327 0x6f60de81f3090a 0xa14173c2930f19) (w 0x1442140c1bd0502 0x125c26043458b72 0x7e4208848288cb 0xb9a0dec1bd0502))) (q (q (w 0x6f412d8255087e 0x96c12a82e683f3 0x12fc05c4255837a 0xa140f981bd08d2) (w 0x185a0dec1f904aa 0x1a0a0fcc0b70152 0x956006800f0012 0x7e430680ab0d71)) (q (w 0x46006801084b7 0x902140c3390b45 0x3540c242e7816e 0x92c09582ac8907) (w 0x97c01d81a0890b 0x160c1d5449984ba 0x126e19485ae8757 0x12a635c825b11e5)))) (q (q (q (w 0x12fe39684470e5d 0x157227dc2db087e 0xeb42b14527875a 0xbd42184571875e) (w 0x10c61d7852685eb 0x5ea293c18902f5 0x16ec00d849902d6 0x14f43f08427040e)) (q (w 0x169600d817a8b07 0x12d22d4c48d0f1d 0x1caa25ac731053e 0x148c0bd45af87ba) (w 0x20022ebc01b09ce 0x16541e841a38346 0x193e07084de8c5b 0x1fd2341c4050981))) (q (q (w 0x1fd444946878286 0x5f420646a38e66 0xd4e1a984b0881b 0x185a258c44f0e21) (w 0x1cba3c6c24b0286 0x1f7430b478f8896 0x167a3c9c54b090a 0x12d400d81770ad2)) (q (w 0x17743d6842704be 0x19fc37f87e10a7a 0x1cc4103826f0986 0x1ccc3fa829f1066) (w 0xa7e35c86eb0986 0x160a196c32d08f9 0xec27485250a56 0x12d612f801b015e))))))) (q (q (q (q (q (q (w 0x1f8429e823d084e 0x4cc3da82ad0a96 0x9722c1c20704de 0x14f411e8427096a) (w 0x1c9c3c982070fc2 0x9bc33f86ff0b06 0x12d640b83e90e62 0x12d22c1c4610f31)) (q (w 0x205c1f4829f0f1a 0x1c9a14fc6b90dd6 0x185c09984b58fba 0xd3c1a0478d8256) (w 0x20141c843418916 0x12c414f434f8ba6 0x92c4258484853f 0xe4635c861704b6))) (q (q (w 0x205c22781550e59 0x196c369829f0e22 0xa7e05984de82ab 0x5e43c9c19f03a9) (w 0x46411d825d00aa 0x152c28687e10a7a 0x1eae0eb82ae8477 0x1c420aac2a102a9)) (q (w 0xa4c0aa47b980ba 0x1cb4349872a82ab 0x65c39784470892 0x1a020cbc1e9033a) (w 0x1cba3e2c2890516 0x102434d47c78822 0x13743c889108f93 0x10f40d147cf887e)))) (q (q (q (w 0x111c224872d0e56 0x20ba0d1c7cf0e5e 0x11a439987f5091a 0x122221ec8c109ae) (w 0x3942a587d3124a 0xefc12287250562 0x28426d82330742 0x75c0f28681093e)) (q (w 0x1d2050c1970f8a 0x8ce395817d07ba 0x1ac0f7878f00c5 0x1e3e3c8884680c7) (w 0x1f4639a81970f89 0x123424b85470e65 0x1c941df87d109b6 0x153c286878b0f0a))) (q (q (w 0x92c39a82b10a96 0x1ffc10c454783ae 0x1124396872b07ba 0x65c050872f088e) (w 0x55439a86d3039a 0x1102050c65b0dd6 0x121c21182c71036 0xd54395419789ae)) (q (w 0x12dc39783fd07fe 0x134423f8733087a 0xcd40cb848d092e 0x394392839d0736) (w 0x1134396419781a6 0x1cac224872f0d36 0x1e4a0ccc17d0332 0x45c130821980aa))))) (q (q (q (q (w 0x1c921ffc53d0a1a 0xffc0728197077e 0xab42a5854f0f16 0x1f140cc828b0dd6) (w 0xfdc40b41978d0e 0x394392839b08fe 0x6641fe83ff01a6 0x127c3998681096e)) (q (w 0x10f626d848d092e 0x165421e83a107a1 0x152c2a785530f16 0x244221ec1a3055a) (w 0x1fd424b84db0706 0x65e3758197087a 0x113423788890e55 0x10e4163872d0826))) (q (q (w 0x1cb411982c6887b 0x10f439784470892 0x127424f86810332 0x1fa220c4db09ba) (w 0x8cc396447f805e 0x1e4439784470892 0x8ce24f84cf0d02 0x8cc24483230fa9)) (q (w 0xefc488872501ca 0x99c0d184410742 0x1b4c05084b5032e 0x2860aa87350cb6) (w 0x65e35c85470cb5 0x5ec119c3e9102d 0x38400b84e90a4a 0x1f841ff87af0482)))) (q (q (q (w 0x6642a582050a1a 0x1f142428391030e 0x1b4c33f86ff04ce 0x92c12d81550e6a) (w 0x1102102c6b90c2e 0x1ee42fa41a38346 0x34c39287bb029a 0x14341ff87850232)) (q (w 0x12140cc87270a96 0x68c13387c5040a 0x55439a86b90da6 0x96c0cb825b0c2e) (w 0x1b4c0aa86170cb6 0x1c9c4408784840b 0xe841df83c30e4a 0x28412d82050723))) (q (q (w 0x1cd432d86eb0da6 0x125c35140a182aa 0x12c43964205891a 0x1cb2258c8410883) (w 0x151e22384490b5e 0x121c2a384b10e5d 0x18e4375826d040a 0x28436981550e6a)) (q (w 0x1b42008194840b 0x111c22685f51126 0x68403182bf0692 0x139c29584f9013a) (w 0x13a427185010b42 0x80c11b81b109be 0x2bc0598239006e 0x97c13080fd01f6)))))) (q (q (q (q (q (w 0x14f4284889d022e 0x152c2a6854f0a1a 0x19fc39486ff055e 0x1ae40eb80d504da) (w 0x18e1d0865b0dd6 0x1c941db83d10e4d 0x154c3e9859509c2 0xc8c34382ad0a96)) (q (w 0xe84375826d0912 0x1a0402481c880db 0x14240e8819901fa 0xab42a5854d07fe) (w 0x127c26984cf0fea 0x1bac136806d092e 0x1fd2024c3a101aa 0xdfc3ef406d8706))) (q (q (w 0x8140318048813b 0x196c0aa8735018a 0x12636980a10c72 0x18e06a850d0309) (w 0x9b4031854b0909 0x1bac32d86390c2e 0x1ae436980a10092 0x99c26d87348093)) (q (w 0x28629184e680c7 0x109c1f5818d0bad 0x1ccc3fa84b70f5a 0x1cc4103867f0e52) (w 0x1bac134826b0d72 0x111c16d872c81f7 0xfdc0ce88070d02 0xf640bc83ed0e56)))) (q (q (q (w 0x98c01b8116832b 0x2bc059815f01c2 0x16ec121824902bf 0x11e407d84a5032a) (w 0x17743c58063091a 0x153c28687e10a7a 0x1cc410387350a96 0x1bac134826b0d72)) (q (w 0x6540af824280c7 0x1f8429e85dd08f2 0x57e39882070a1a 0x79c39783150be9) (w 0x12fa0cac72703d2 0x1a020cec1e505b6 0x57c2c7819d032a 0x92426d848d094a))) (q (q (w 0x1ae403182b10fea 0x9ac13381d70e6a 0x1a02031c6eb04d2 0x1cbc39681e90d5e) (w 0x1c440ce844b089e 0x1044234415f8e6a 0x5da0cac7c509a2 0x107c274859d0466)) (q (w 0xc8c08c847d0166 0x1c940ea839b00aa 0x37c07280e1033e 0x17741ff825d01a6) (w 0x19fc37f850d0a7a 0x1f1a0cec731040e 0x9143fa84c10b06 0x152c2c782ad055e))))) (q (q (q (q (w 0x136c3e28199033a 0x1c920cec6eb0d72 0x34c07283230736 0x14f42ee825f08f6) (w 0x1a040cc843c8393 0x1cbc0ca84dd0f9e 0x1fd425284a30b06 0x152c2c782ad055e)) (q (w 0x1cd40ce848d0392 0x1cc410386eb02aa 0x65625a86d30d72 0x167c2e081770b69) (w 0xac422f81db096e 0x19fc39487330fea 0x67622484470dd6 0x1cbc223844902ed))) (q (q (w 0x664273843d0a3e 0x12942518681030e 0x17743c5847901f6 0x1ca42a5854f0fc2) (w 0x1ae439882070cfe 0x1234375826904d6 0x1cbc21c844081f7 0x1ae43988207033a)) (q (w 0x123426e86eb04d2 0x3ec0a1826709b6 0x99c26d84dd09f6 0x55439a86d3032a) (w 0x12432d815502be 0x152c34382ac81f7 0x81c0c3c25f0a7a 0x9b406a86b90e62)))) (q (q (q (w 0x3ec36986eb0c72 0x18e207dc0490cb6 0x14f412f80d502be 0x1bac0eb82af0a96) (w 0xa2410a415f8cb6 0x39439281a301ea 0xab42a5853d04be 0x55439a86d30fea)) (q (w 0x6540a182010dd6 0x18e406a8186832b 0x554369815f032a 0x3ec100865b0dd6) (w 0x42c0a3805282bf 0x25c04781750212 0x61e10d82170016 0x42c0a381c700a5))) (q (q (w 0x2c04b808f0212 0x1374240805b0a62 0x9b431c818709b6 0x1b4c07d815f04ce) (w 0x14e37581550e6a 0x80410380490e61 0xaaa024c6b90da6 0x196c12d81d71096)) (q (w 0x16e35c86170496 0x96c125823b0909 0x196c02d86170d72 0x3542cb848280b7) (w 0xe6c246811c811f 0x3942db872510f6 0x109c254853501a6 0x1cd40cb873100c6)))))))) (q (q (q (q (q (q (q (w 0x185c125865b04b6 0x9b431c82670d72 0x1cd2031c6eb00b6 0x9b431c82670346) (w 0x14c03186eb00b6 0x18e36981550092 0x11ec191887f0951 0x1e1439284db091a)) (q (w 0x14e429a84f10b6e 0x99c0318731084e 0x185c12d824b00b6 0x1cd435c86d300a6) (w 0x12432d86eb02aa 0x1c943cf872680a7 0xe8432d83bf0786 0x18e06a882880b7))) (q (q (w 0x2bc059803309bd 0x139c06a889d022e 0x142c27880fd0366 0x924123825f0a8a) (w 0x1ca437f82af055a 0xe8437586b90cfe 0x16c31c806301aa 0x1f5c46340338cb6)) (q (w 0x137c01b803904c6 0x45408b80af0166 0xc6c23f403981ca 0x77c2fa872f028e) (w 0xe402a84e703ba 0x19fc39486ff022e 0xac444081d701ca 0x1c94393803f00da)))) (q (q (q (w 0x18e41df89110786 0xcc135826d04d2 0xe8432d86eb0d72 0x18e4136808e8067) (w 0xcc30b825b0722 0x1ae4369804900a6 0x196c37581550e6a 0xce375865b0f1a)) (q (w 0x210201cc3770289 0xde418c4049891a 0x125c26d405387ae 0xce150803280b7) (w 0x18e2a5853d109d 0x1b62cc84f3109d 0xb1a019c2930065 0x37c327408f9036))) (q (q (w 0x3f6057829e81f7 0x2142019c0330d39 0x124423c410b9112 0x4762ce816f02ee) (w 0x11b20a2c49d09b5 0xc741eb41558872 0x61e12d865a82bf 0xd3a0cac351011d)) (q (w 0xca0cbc3a701ca 0x65a0ccc69d053a 0x21420cbc0e50fce 0xc6c237419d8636) (w 0x67448941a3880e 0x14e0a980528367 0x71e32d82a10d39 0x7263b3844f0e3d))))) (q (q (q (q (w 0x1d0a0efc24d0c5d 0x12e20f3c777074e 0x80e2e082ad098a 0x3a6272850701d1) (w 0x81615a82b906c1 0x85612481dd0561 0x85e05b87f3116d 0x11640780451019)) (q (w 0x86e0e281bf0d7d 0x8ce165830f1131 0x8ee22784470e39 0x13041a882ed070d) (w 0x13d42ab860c853f 0x13d442c86108557 0x96c0568608857f 0x113c30f42cb86b2))) (q (q (w 0x340b142db8c2a 0xc663f6836682c7 0x19aa1a4c1fb0f91 0x1ce4075434f8f42) (w 0xb9617286f481d7 0xd6639280b70d75 0x46004800f0021 0xdde07780ed0cf9)) (q (w 0x17821bcc40908dd 0x12ea1c1c13b0282 0x21840834387849a 0x77e0ef86468723) (w 0xfb635b824d0e41 0x34004800f0ac1 0x24007855e87ff 0xca423e4401801a)))) (q (q (q (w 0xe9c39e4411840e 0x70c083441f8ed6 0x49c3194107851a 0x49c09885e08387) (w 0x5960b28340887b 0x178a1a0c34b0709 0x18f2128c43d04a2 0x4b430843858246)) (q (w 0x4fc304443d8266 0x59c0b2413f8266 0xec4391400f801e 0x7f420041658c6e) (w 0x3943a243b183e2 0x240b044418dca 0x8d4165400d801a 0xb2e0fb83b082c3))) (q (q (w 0x16aa1c7c175071d 0x1c0407543b187ce 0x111e14587ce81d7 0x190a1c4c8db0711) (w 0x1c7222fc6650242 0x11e63bd875d08a2 0x11ee3a384510e29 0x17ea23fc4510e45)) (q (w 0x197a240c05d08a2 0x94612885f7070a 0x1cea1c2c45f0c41 0x9cc2e6445f874e) (w 0x121e22787188907 0xc5223fc47f0ec5 0x11243b043158262 0x4fc32a44498ede)))))) (q (q (q (q (q (w 0x40403d4497887a 0x51c068407b80fe 0x70c32a4101813e 0xbd60d482f48387) (w 0x164c2aa878b0655 0x1174345432b8b32 0xcae19583d508c2 0x18a2251c29d0045)) (q (w 0x4ee0e1813b0266 0x70e37481330cb1 0x1982254c3bf0735 0x1522258c6f10266) (w 0x191a25ac6790266 0x13543c744bf877e 0x1b6c22886d08983 0x121e243875a898b))) (q (q (w 0x121c22684510e35 0x133e1508022890f 0x25e04b80990915 0xe0c31981390bdd) (w 0x4e609586148133 0x23aa1c1c81f109d 0x5840c3448b814a 0x61e19a804282c3)) (q (w 0x6e219ac48f01cd 0x21ac0c341b9880a 0xafe15f86b289a3 0x134e11d844b0ec9) (w 0x135609781250bc1 0x1c5226fc05d0c09 0x4cc37941c38386 0x4cc37644e18e92)))) (q (q (q (w 0x13d60f7802289c7 0x198a271c4e30cb9 0x48432a44f989c2 0x181a090c6330c22) (w 0x2a43c044fb8256 0xa4c0114501890a 0x1ba422786f28a0f 0x1cf422787128a13)) (q (w 0x147e27187368a17 0x148e37484510de1 0x14c638984510e75 0x8ec269c4d30e35) (w 0x1cfc22587128477 0x196032858c8a8f 0x13ea0cbc53f032d 0x112c3b744fb824a))) (q (q (w 0x155e0e580228a93 0xf1e1a88865078d 0x1586391844f0ed5 0x17ca2c1c44b0ee1) (w 0x16363748659025e 0x1bbc31e81250cbd 0x113c3a445978276 0x1fac08a45a18e2a)) (q (w 0x16be0f781a28b57 0xcce1ee83330791 0x1f7a2dac0670969 0xf1c3c3836d86da) (w 0xfe40e680228b9b 0xbb41718487032a 0xdec2e683c71222 0x1e9c37a45cd878e))))) (q (q (q (q (w 0x17862e6823a8baf 0x17342f0833308f1 0x1c52199c3c706da 0x11e21b6c74b0896) (w 0x17843ca838b036e 0xccc1e185cd06a2 0x2444199438b878e 0xcce1c58371078e)) (q (w 0xe2e368844f0db9 0x13ec30481350c51 0x7ec33641218242 0xa64011413583ea) (w 0xb540c083fa83f7 0x18a409b85e2878f 0x1d3c099866889f7 0x178621c86a88b9b))) (q (q (w 0x1c8226ac4d509f5 0x113c3b444fb8d3e 0xbf43cd45f58e42 0xc041e942fd860a) (w 0x1f4c28b858f022e 0xbf617e83930b12 0x1bdc2c4c2930d55 0x96c0b086508bf7)) (q (w 0x96e0f2802282c3 0x1962303c7ed06c1 0x183638886b70c9a 0x46230bc2910065) (w 0xa84333463980ba 0x199c15086aa8c9f 0x1ea43bf80268cb7 0x15b43bf81168cc3)))) (q (q (q (w 0x35408b467981aa 0xd1c04585588cfb 0x23840e088968117 0x10ee21d86be8383) (w 0x29c06480830229 0x17ec099865a8107 0x3264308080814f 0x29e05387dd0e99)) (q (w 0x29c311812b0c9d 0x29e35585890dee 0x12e22acc1290c21 0x181c08d4589891e) (w 0x81c06a82168c9f 0xd6e2be835a8cb7 0x126a1e6c3cd06c1 0x12c33443838706))) (q (q (w 0x19fe10386de8097 0x8a155c2ab057d 0x96c3c842bf8f7a 0x1a1e21c82f28d03) (w 0x136a169c43f05a5 0x166c31e468b908e 0x140234ec6ef0dae 0xb841fa45018256)) (q (w 0xfb437442e1917a 0x1a7e055835c87db 0x1fa0c2c0d70309 0x71a351c0690056) (w 0xa3c30b41c78f1a 0xf420e3c1c70dd6 0x8ac114428f874e 0xce0fd80328453))))))) (q (q (q (q (q (q (w 0x12ba04ec09d00a5 0x8ae3ef83c1080e 0xe4a1e0c1911205 0x175220dc4cd0836) (w 0x161619485850af2 0x166a1ebc19507ad 0x3042af4617824a 0x93436640bf817e)) (q (w 0x29c1b340c18dc6 0x1b7a35cc6c70cce 0x1bba369c73f01ca 0x10fc20a443d887a) (w 0xeac0c2441582e2 0xeae3ec8482830b 0x2b436dc89b06bd 0x109c3f280268dd7))) (q (q (w 0x1c46183835e8de3 0x2dc28685750d72 0x1db2392c6670d8e 0xf541858311112e) (w 0x75c31183810e9a 0x152c2c782c1090a 0x1cc4228875f0e4a 0x1bdc363826f0306)) (q (w 0x199c3558293053a 0x1c7a1c0c0a7099e 0x50c3b946f78896 0x1c96125824d0c46) (w 0x2a439887950c45 0x9341c087728c47 0x1dd414e86c70703 0x1ca635c86228e4f)))) (q (q (q (w 0x9c2a5850d0232 0x199c05387750e4e 0x15414e86c7099e 0x1dcc2d4884080ab) (w 0x1afc17b83bb055a 0x10416382670e4a 0x10bc1fe85e107be 0x10e41cc869b107e)) (q (w 0x29c0e781d300aa 0x10614e86c70e3e 0x156163843910dd 0x16b41cc84070b0d) (w 0x20fc1ef80550872 0xf7c34388d480ab 0x73e1cc84390d7e 0x39424683270e81))) (q (q (w 0x14f43c58261096e 0x934156854b0a9e 0x178413381cf0ee6 0x72c1cc869b07fa) (w 0x199c0538055033e 0x15614e86c7099e 0x1cc416480b706c1 0x10a4191889f07f6)) (q (w 0x191410e82f90736 0x39406a875f0e82 0x15d4130845101a6 0x1c7c26786670a7a) (w 0xe0401341cf833e 0x73a0e9c0a70a96 0xa7436381a903a2 0x1cc441285a2839f))))) (q (q (q (q (w 0x1ae405280d30e82 0x17431c88e30f52 0xc9e2678667014e 0x5e417386230481) (w 0xc9c30081ef03aa 0x133c33381cf0e4e 0x9bc020829d0d8e 0x1f8428680550eea)) (q (w 0x1ca431c40418e3e 0x1042d7860100ba 0x74c28684510ebe 0xa7436380550eea) (w 0x1db42678667014e 0x1bdc0e480230e3e 0x682020c5fb0dc2 0x2a440a40558a56))) (q (q (w 0x4ac27f40a78496 0xbbc42f41c98496 0x54404041cf81a2 0x2dc303836683a7) (w 0xc9e095843c85df 0xd8624b861b0cbe 0xc7a1c0c34f0cbd 0x2b41af42eb85d6)) (q (w 0xeae1d5889c863f 0x19621ddc1eb0045 0x96415941398272 0x48c2f7442f83ee) (w 0x10f626a86330caa 0x10ba193c0c5064d 0x4ac053415182a2 0x56e0ad8220814f)))) (q (q (q (w 0xf02110c1250cf1 0x93c37543c187ca 0x22e15c808a87cb 0x18f2217c8430ca1) (w 0x137c33544d581ba 0x35e06b82fc89bf 0x1b72270c29309c1 0x142c17e80e50532)) (q (w 0x190227fc023089e 0x13fc20f83a9088e 0x8ec01181e509c2 0x13862d0844f0a16) (w 0x1b42083c1070211 0x13fe32c871301ca 0x1ac22c3c5cd0df1 0x9343b740c18182))) (q (q (w 0x23022d1c6c50dea 0x9a02dc05b038a 0xe9c39141c5849a 0x18c413c86e48b53) (w 0x127c23345cd9022 0x16a62d4871288cf 0x17ee39084510ec1 0x98c13782070ee9)) (q (w 0x133c1b0460184c2 0x1bbc09b85f68c0f 0x1ba204cc0990c7a 0x15c209bc6f50622) (w 0xc461e883d5061e 0x97401d81af02b5 0xa4c1b0462384be 0x1a4015803c8c63)))))) (w 0x19161bd8486807b 0x1c9c5810725 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,837756402579759239),(3,120406858768467),(4,98967590600839),(6,98967590600871),(7,8966099522201434030248),(8,810742502202146832),(15,1490998),(17,174),(19,11806479192865622130720),(25,14362787926),(28,1121528813467697312),(30,435807790716356108556700885127),(31,176478126571552),(32,16241868914),(33,128657626194130),(34,16308748318),(36,1139543212648267893),(37,9335137963375833579550),(41,123709823328401),(42,1819512526527094794),(43,37782916796576829731733536),(45,1139547611231649965),(49,11843327642267988451354),(50,70728027169676516144496746),(54,13023919262985399754778),(58,127008761258150),(60,139104396075209),(61,62871116281940435107168392),(65,86448526531346436739768339),(68,8929215044004330766538),(69,2028471242300489109506482273075206),(70,916177787583101432530488442964),(71,16174973104),(75,133605830647955),(76,1008911880117420065),(77,1058472916629209118),(78,139103321661585),(80,10884029392041627942946),(83,2398324453952106733582),(88,8296213655892576140887563882840074),(90,5050916748228279694518374927654944),(92,1139544862318100653),(95,8855405529915917942896),(96,9150449853955188408377),(99,8929278094949205328084),(100,8154253602084701175944),(107,29319845736435318991872029),(115,37783211921949166198521888),(116,1825580289944514897476308764278790),(117,539779337260333621221463228444),(120,9298244509318174605513),(122,1094495670428213395),(124,8966176093294126874824),(125,117570471193471488694116358),(126,117570471175457090184601610),(128,55616380669045303061651592),(131,5111711971772808855189187672096916),(133,1085497268072161446),(142,549957784193497929607120731413282958934050),(144,864778000343957537),(154,8892168412026620747834),(155,1080969470195408960),(156,711652309243273249),(157,864778000343506977),(159,711652310518341665),(161,2039961),(162,1139544311153205436),(164,777500098112323837167787278395),(168,869298093518168209),(170,1139543212648169648),(173,32040223802813787805122570),(175,1085491220019675281),(176,963870386419859479),(177,98967590625448),(178,1134992874514653262),(179,124806650757288),(183,14905419600110310195234),(187,194620672491619),(189,1324114368224616454),(191,4243192539750297124886),(193,2040023),(194,37782289539703984942719001),(195,1094503367077224661),(201,75264524642109965081100456),(202,16175046832),(203,1032515439619671655611281924127),(204,14362820694),(205,132505379938449),(206,1085497268072161425),(208,1342130966025822218),(209,1085494517279621265),(210,1008911880251637793),(211,1013430323420307610),(213,1139531665427103925),(217,76473450484245341574242449),(219,133606435250377),(220,1121528813870399702),(222,139104932995265),(224,1121528813870252205),(225,1008911880251097121),(226,96718677800160054364004384),(227,14362001441),(228,2398324455051618361358),(231,8154289630882257092756),(233,62871263855890825760309384),(237,123616834470152191827386402),(239,9150404801458388541468),(241,277328793864097631546246447120),(243,9298276025712023183453),(246,37783396492972694656450592),(252,963853886832238615),(253,187),(257,1020159311048953521964807815200),(258,188022327369750),(260,133606435250389),(261,1139544312226996437),(262,11289920813158069854226),(263,193138594659002634868287946758),(264,1134986279256858705),(265,702640713217220636),(266,11806208971389213605905),(267,26296202859679909463449626),(268,792729752825061391),(269,1121528813870096557),(270,121510733349021),(271,1139543210836074669),(272,19647221500728248306376718),(273,9335174031210750632136),(274,133605830893749),(275,851282596369686674),(276,136904768463029),(277,9335137995815923720368),(278,9298244509318174744777),(279,9298240006267967209642),(280,1116991675178483832),(281,3579060206902842753046),(285,1966314),(296,1008893188419747873),(298,1008905284121591904),(301,16174686381),(306,708168201471382084932696539167),(320,1094495120403939478),(327,1585335794821455904),(331,1040455773099180166),(333,8892393620597372199057),(335,75264635291046463315312792),(340,139104597410001),(341,1116998272919207993),(350,8117553797862142460051),(351,127558852821175),(352,11806479192865622065184),(353,14794739153262386675778),(357,869293696008462448),(359,12027736546106405347334),(360,8523382168583801094294),(361,1139543211641249949),(364,1035946125889290374),(365,15704719384),(368,1044962122311319761),(370,76473228997194221915807808),(371,11437373169657520111647),(373,131957033533649),(375,26297162157928485549760526),(377,1139547610761879752),(378,1058470171944280203),(380,986399382491603098),(382,29319845736435318991872026),(392,1010265462141132823406800551968),(394,1585329197751197713),(396,12654858277971051143182),(399,1540278906014588953),(402,9335137998015416770772),(403,1008911871862104089),(405,4464621025926280839200),(406,7505328435577908255056601729613842),(407,14020088512500852293692),(409,133605495619799),(410,309521584070553915114385768480),(414,8892389116999019921579),(416,1117015867253219528),(417,4464634536726974890016),(418,3039519),(420,9335137998015349203089),(423,9298140884736309698590),(425,138555110105268),(426,1044962122311000233),(428,8043744286519219970071),(429,1932107468168159302),(432,1008911880251703329),(433,1008927827197239452),(434,121510464995478),(435,10551929453568162258958),(436,57128423418805974448898184),(438,16107962464),(443,986374640459890766),(444,1085494517749383337),(445,16980517099),(446,139104932864221),(448,9298167939323516395550),(449,287236849089221411937397956634),(450,8855148809893817745441),(451,1693419987324641335),(452,74961702814824861019668632),(453,15704997946),(455,9335169527061702738093),(456,7711459685072970612876),(457,1445706064028319770),(459,1589806406348177440),(460,1139543212648112304),(463,9298249016208954138736),(469,37781108803955435071840278),(472,277331515939597768003812868140),(473,4464634540575601328160),(477,12953460881),(480,277330306866150144393750085666),(483,1040455773166362759),(486,1670883296013762582),(491,1085491219214500000),(493,436892596644823057),(495,16242229475),(496,16242262243),(497,9335169527061367193780),(498,36574249186331140179812377),(502,1116998272918601785),(511,810742502202245148),(512,1080962878159519856),(513,8966203116541158547657),(518,1121523315976298665),(520,111829881506892948957519927),(522,9335169526511208628397),(523,13688047119174080364604),(525,940939006552453628518105317402),(527,9298212975316300472413),(531,11437499272096421175318),(534,139104597278893),(535,7084369466306188484638),(536,122408351372412926619615298),(539,1053941280395296874),(541,9187564045425672847533),(542,864778000343892001),(544,9298140900131283918875),(545,37783396492972694723559456),(546,98967590600782),(547,1139543208688459933),(548,136355549855864),(553,1819515829223211086),(559,8486484127351483146333),(562,1139547611231748280),(563,1139544311152943261),(570,931024605758256125913531342870),(571,36574286205931623916429337),(572,1966310),(573,15436873824),(575,16913318012),(576,1035907084434268175),(577,11585118260681968443421),(578,11806208974138932191257),(579,1917158),(581,1040449725516537879),(587,864778000075071521),(588,94911671576630870917136428),(589,111829918476942290041921591),(593,183),(596,1139531116342124698),(597,1908948),(598,9150688575525389566132),(599,1085495068646342832),(600,8486367051903113371681),(602,58034269170230913495998497),(607,9335169515515353694236),(608,9335137990317962666160),(610,15436562490),(615,159),(616,8966171585845403492552),(617,16108044394),(618,8264843959346414444571),(623,9297870661063897899023),(624,8634085152670979055647),(625,8043645194133748531233),(626,14647012050793696149510),(627,14315123789751604543522),(628,14942159955973048975366),(629,15089733908562725388294),(630,1139547610023592096),(631,3449143),(632,3514655),(633,3547451),(634,16174686353),(636,8634085138376321482785),(637,1135043461780512846),(638,3481873),(639,981886983951990811),(640,2398346975798534291481),(641,3449113),(642,3547417),(643,193),(644,15705047104),(645,15705260122),(646,3383583),(650,9150593972441799458873),(651,3547423),(652,14499591230488700059682),(653,9150670557827942441133),(654,14499591248083033849922),(655,8265123235304366096417),(656,3579082717203525926944),(657,15436611648),(659,1324114368828596230),(662,15704965174),(664,15436824666),(665,1445688469694529562),(667,1292586425543950368),(669,3547447),(670,3383611),(671,3416379),(675,16107913306),(676,136355548954703),(682,3547457),(683,1450155),(684,7084234306634415071249),(685,14020088505352482938909),(686,14942313105852063088706),(687,1080944184179867760),(688,16913350780),(689,15052993570294320398402),(691,3383631),(692,123615100291544634567647238),(693,3481935),(694,11806208973588706598929),(696,123315045737123898500644930),(698,3383639),(700,3449175),(701,127007083511974),(702,3514711),(705,138554572243023),(706,12802558351145194414111),(707,9150593972440189042721),(708,1693422187489157176),(709,819684821075894287),(710,864777999538044961),(714,3514721),(715,1008911880251736097),(717,11806208973589243494429),(720,15705309280),(721,9150666030035837517881),(722,1324114368224616471),(723,16309305557),(724,1135026959375114318),(725,16926990787607296603275286),(726,132506990485703),(727,1085494517279613073),(728,114852565094406981989965883),(729,4612203985716957077583),(730,3894655970672827581642032573849633),(731,3416435),(732,3449203),(733,11437499272096421175334),(735,11585118263981107462170),(737,1121528813870399654),(738,123709018407072),(739,4464634531228745654297),(740,12483174458),(742,1135009371148263485),(743,11584848044704326213661),(745,3416445),(746,1540278906819895327),(747,8855301932278463569979),(750,3383667),(752,1139543212648104124),(755,837756402579128347),(756,8855274911783164182555),(762,16644915320),(765,16644882552),(768,777502515926371432365142917146),(771,123158188458017),(774,529893348768457662137108791310),(779,11806208973589243486237),(785,6368939089060312379133258705018920),(789,1585335794820972573),(790,235851754471456),(792,1008902534402867233),(796,10551893412126692392977),(799,8486340030308973068315),(802,16980517094),(806,26296202859679909463449614),(807,26297162157915291007500302),(813,284752505349182113926925770781),(816,309512515282083774287235506190),(822,837768498281513018),(823,810742502202261534),(824,864790096045736000),(826,837749804301860922),(830,10551803340134145040398),(831,8855274888140710928435),(832,132506990485677),(833,1121530463808970936),(837,1139544860841803964),(839,72846488431799445993488416),(841,1094503917638443174),(842,9335169526511208620205),(845,1139543212648366256),(846,792349332072929274772731658272),(847,1540278906819698713),(848,1139547611231781052),(849,62870636662092568835793031),(850,130307766091985),(851,1139544862318485692),(852,139104060244156),(854,1085496717980590253),(855,1139543212648267957),(863,1121528814205984944),(873,8855419042361449373723),(877,34759827362673827502284822),(885,34759827362673827502284825),(888,309519768837001462063827255318),(904,1540278906618298383),(956,16644964472),(958,1736913),(959,2629919),(961,11437373169657520209951),(962,10551947470165694996502),(964,1292568830941724704),(965,3449209),(968,132506990485680),(970,1761433),(971,4464634536726169583648),(972,1585320400517603359),(974,36574286156372784414244886),(977,86441553801713007995387935),(978,708131022280062442320593084447),(981,1441249191900184608),(982,11437526296992653131814),(983,10551974489564368805902),(984,139104596893867),(985,2629947),(986,309514328670813196232205615135),(987,1139543212648366288),(991,1139547611231568050),(992,19647258394216945615552526),(993,132506789404884),(996,9335137998015349260457),(997,2892097),(998,1445708812874547232),(1004,2580767),(1006,1843353),(1007,139103322218696),(1008,3383607),(1009,176479737380920),(1010,2629943),(1012,2810167),(1015,3210048751038095417370),(1016,3088727),(1019,1044962121573015718),(1020,14315123807345938333762),(1021,16107421726),(1022,16107700288),(1024,1094504467595583658),(1025,1139543211977187537),(1026,3416411),(1030,15436333086),(1031,15704768542),(1036,132505111175335),(1037,16174882992),(1038,16108044462),(1042,120410953375944),(1043,3039543),(1045,132506252378321),(1048,9298275992726473170974),(1050,9150639008432972570679),(1052,37782916774041237999468570),(1053,1085497267602194576),(1054,11806461178466844147744),(1055,1139543212648317098),(1058,13651108582383788974135),(1059,139103053766856),(1060,136355885498548),(1062,139104060407989),(1063,11585073225236054728730),(1064,1085497268072218825),(1069,1728712),(1070,7084252354570109820987),(1071,1810632),(1072,1810641),(1074,1843415),(1076,2040033),(1077,123709890977992),(1080,120960977641674),(1083,36574286156377732552261664),(1084,1094498968963555482),(1086,118211594494102),(1087,120960977616923),(1088,157786428899360),(1090,132505110650929),(1091,309504657042854804172140847118),(1092,127007620407462),(1093,1099011915513651410),(1095,16926990841650492131688462),(1097,4464634519132641361952),(1099,1121528813870252208),(1100,3579060207452397240342),(1102,10551803340134145040406),(1103,968389931986124938),(1105,16926990841650492131721238),(1107,1585320400450560032),(1109,9298280541963685781712),(1115,10551929453568162258970),(1119,16711950536),(1120,1139547611231781084),(1130,129758144512218),(1131,1139544312227045589),(1136,1121528814205984976),(1145,284744042757759830836367278102),(1150,1139543212648317146),(1155,76171477315286115515269330),(1160,139103053611165),(1166,1139547061408858332),(1168,1085494518957547718),(1169,1085494518957662409),(1173,1058466873409249419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc361883d0ed1 0x194622786408b03 0x18da32cc43f10a1 0x9b437446518ca2) (w 0x113c21b46678c6e 0x1a1e0f487c88cf3 0x1ae633281250c85 0x1e6209cc1390dd1)) (q (w 0x14442bc835f05fe 0x1b5a363c50d0b1e 0x18f432f86ef0442 0x25e1ee80968dc3) (w 0x14ce13685330c2d 0x197a0a2c3c50289 0x1b3237bc6bd042e 0x145c3c2871f8532))) (q (q (w 0xf5422e84ba8e4b 0xaac39285990b96 0x1bea22ec0230df2 0x12ec22e830b05ca) (w 0x16642e583d5051e 0xc9c15586f90e4a 0x184435980a90796 0x5c01a80e885cb)) (q (w 0x4540418241084e 0x145c282853b0f5e 0x123c31584b90b96 0xf5418587b70df6) (w 0xf2c19386770dce 0x109c38f40358152 0x4da041c0a90a76 0xf5425d83fd006a)))) (q (q (q (w 0xb9404185990b96 0xc9c15586b30df2 0xd601186110796 0x482041c37f10d5) (w 0x1bd209bc5970fba 0x4bc33242e58896 0x1562193c6f50bfe 0x177a1bfc5ef0fba)) (q (w 0xdfc095812f0fba 0x1176247849a86ff 0x82610481b7058d 0x126e013877f0f09) (w 0x15fc2ba85550405 0x116c23080568407 0x340b385c280af 0x45402c80fa801b))) (q (q (w 0x1abc0f340598232 0xa6402040fb8742 0x1c603880ca8083 0x902020c0410d55) (w 0x1f6433e40cb849e 0xe642f0445b8906 0x1a5a241c26708c3 0x18e2282c291053a)) (q (w 0x37431945598252 0x18ae22586208bdf 0xce40a446778c2a 0x9820a4c041091a) (w 0xe943fc415b82b6 0xa8409f43a38746 0x10209fc60b0c36 0x162c2f54197832e))))) (q (q (q (q (w 0x180c02e8720874b 0x17ae1db839a8b17 0x102305c7910d51 0xd1408d44d189a2) (w 0x46e05b80e50822 0x1021a2c2e307f1 0x102c1a246a98f7e 0x102e43281f8868b)) (q (w 0x7bc1eb46ab8fba 0x15d438883668e3f 0x2dc2cc858f0a2e 0x20142e9841a8e23) (w 0x4fe09f86108837 0x177e2f1812b0bbd 0x177c09e812f0c11 0x4f607285be825f))) (q (q (w 0x128648384a11115 0x63c10382470c45 0xc1c18088988b7f 0x2ac2efc6c70232) (w 0xc4c29b86388157 0x178e40080408a6f 0x10219cc3390081 0x1224020449f893e)) (q (w 0xf761ee80408913 0x1021f0c47307c1 0xcfc020449d893a 0xf7e23983de867f) (w 0x102311c4731091 0x2304020472590f2 0x1ca646b80408e4f 0x102395c9070081)))) (q (q (q (w 0x82c02044038806 0x31e23980c68417 0x2472044c4730111 0x169c020473188e6) (w 0x3d607a80408b4f 0x102256c4730959 0x6dc0204225844a 0x3e607c8040836f)) (q (w 0xe7a1c7c473071d 0x1a84020439f88e6 0xf8e23983e28d43 0x102232c4650081) (w 0xa0402042238446 0x11602280408503 0x102399c88b0081 0x61c02043338666))) (q (q (w 0x13ee23984fa830f 0x102007c00f0081 0x16c02046938d26 0x119e233804080b7) (w 0x102239c4730c01 0x25c0204145828a 0x8261048040812f 0x14a020c4a10081)) (q (w 0x175c36f40838106 0x152c3f084268943 0x18062e486de8baf 0x1cd632081270cc5) (w 0x31a044c8710111 0xab2063c0430696 0x174c264473984ce 0x1cfe2a587aa8e77)))))) (q (q (q (q (q (w 0x194628583a90ca1 0x16c35081bf0981 0x211c21f86808e83 0x1a5634a80228d03) (w 0x2642d083b30be9 0xc2c0cd882b07fa 0x1a542f1821f08d2 0xa140df81bb091a)) (q (w 0x1a0426e82d3085a 0x10fc3a0843f0416 0xa6e18d829a8133 0x10b21d9c4bd08d1) (w 0x6fc2348681097a 0x12f621f868109ba 0x6fc21f84c10e61 0x12f604c84bd071e))) (q (q (w 0xe3a260c4cf0b2d 0xb1c1768471037e 0x10b421f886106a2 0xf8a216c1750c46) (w 0x182a0bac17504fa 0x6920f9c43f03e6 0x11c60f983e3899e 0x11c41e481b30d29)) (q (w 0x136424e84dd097a 0x121a238c42d087e 0x20ac16380790cb2 0x10fc26c849d08e2) (w 0x133c09b442d885a 0xa2e216828b050a 0x47c01c880309d9 0xa2c0de84c08073)))) (q (q (q (w 0xa6e207829a885b 0x10fc14d891105a5 0xa2c0de842d07c6 0x64a01cc28b0072) (w 0x64e0b886bf03ca 0x111a0dec5ad1241 0xa140f9428b84b6 0xb9c2dd865283e7)) (q (w 0xa6e1fe84ba850b 0x146c1d982a908d9 0xece21f802303ca 0xd8a207c5ef0dd9) (w 0xf842f084dd062e 0x10fc0c988e10436 0x8ac1e986d68327 0x12dc24684d70742))) (q (q (w 0x153c2a9878b0b2a 0x1b8c06086cd055a 0x1cda10dc46907fa 0x213c1e9831789aa) (w 0x152c2a9853d0b2a 0xf4c06e806c86c7 0xab434e86ed0c66 0x3743a1406d86c6)) (q (w 0x213c20781df049a 0x14541e9859909e6 0xe84115823500da 0x6fc10f830b0436) (w 0x64c0ba838f04ce 0x7cc1d984bd0516 0x1b611a843f0072 0xfb439088770dd1))))) (q (q (q (q (w 0x64c036873081bb 0x12f421f82350766 0x93443b406d8516 0x64e0ca805a82eb) (w 0xe42fa81750a11 0x178c23483fd03e6 0x10fc34a860b0376 0x87c35041bb80da)) (q (w 0x16c0efc861087e 0x6ee12d806d0376 0x1f320c9c1bf0325 0x30423682ad0616) (w 0x10fc36686d70326 0x103a0c9c1bf04fa 0x13cc3c5825f070e 0xf4c2cc85930bea))) (q (q (w 0xe40f983a10326 0xd3424482010616 0x1ec42f1846907fa 0xa2c23683c9082a) (w 0x10fc26b80b9037e 0x1b40dd848d097a 0x133c37b421b846a 0xcc10d8515062e)) (q (w 0xd3424482010666 0xa2c25e81930792 0x2e421f84d70742 0x7cc03681bb091a) (w 0x135a01cc2350072 0x123401c843f03be 0x16a01cc06d0376 0x8ac34a405b86fa)))) (q (q (q (w 0x96c036803900b6 0x6fc415846c80b7 0x10fc394805b09ba 0x1a5201cc06d0072) (w 0x1a843ef882b10a2 0x137426c835700da 0xf2421f803904ce 0x99c26e84d906ae)) (q (w 0x10fc25e828b0072 0x9c421a84cc8073 0xb3c2b2851d0a32 0x16e0c682df003a) (w 0x1b611f85a50479 0x65205cc41308dd 0x6362cb825103fa 0x69416384f51035))) (q (q (w 0x6360c683c50a0e 0xb1a0c9c2e30af5 0xf7421c820b037a 0x6f622886c08377) (w 0x1e621c80790445 0x1b920dfc48f0b8d 0x1b2c313877707ca 0x7ce20b845c83bf)) (q (w 0x11120f3c1e70e9d 0x82e11d81e90cf2 0x1bea10dc24d0559 0x86a10fc5cd10ba) (w 0x1fc425d403f807e 0x4cc37a422386ba 0x87c2e686cc8457 0xd601a8654843f))))))) (q (q (q (q (q (q (w 0x32a11ec2990d9d 0x1dfc44e40cb815a 0x49609280b70c2e 0x422128c44f0df9) (w 0x8f2138c21d01da 0x8142bf8517113a 0x53438f423d816e 0x92c038427d863a)) (q (w 0xc2414986e7014e 0x144428985030ad6 0x17c402e81290ab2 0x1f74309840b04fa) (w 0x56a038c2b7056a 0x185c13681d9048e 0x152c373856d042a 0x143c28682930a7e))) (q (q (w 0xa6436780d50cfa 0x4382805d0246 0x21ac198839a8003 0x140438086ff01a6) (w 0x184c13c8185047a 0x54c3e1870f0dce 0x11bc0aa811f02ae 0xc740f785af07ae)) (q (w 0x1c431a80010be2 0x1c612887090572 0xcc4246848f0e65 0xff43e1870f02ea) (w 0x225c23781550e1a 0x66a053c2510e12 0x140430980a706d6 0x49c14986e704da)))) (q (q (q (w 0xa6436780d503de 0xea406b40a78c6a 0x1c0c09380a70e02 0x18d400085f100e2) (w 0x49c11e86ff04a2 0x603887030c6a 0xf7420185a7058d 0x35e14986e6814f)) (q (w 0x9bc01385bf0581 0x155427982930dce 0x29c103847d0b7a 0x1b3c15c87050576) (w 0x29e12887090532 0x7bc0e681930641 0x4a621c86bf11c2 0xac410d81d70905))) (q (q (w 0x1240ba4153849a 0xe641fe82671222 0x12621c846908c2 0x1240e588450bc5) (w 0x1c340a9854b0bba 0x10e414986e70252 0xa6436780a70e1e 0x94438482b90576)) (q (w 0x35a000c00100e2 0xaec42240a78266 0x1c3206bc6cf0572 0x1b9c0cd81c5112e) (w 0x6ec14987250e1e 0x1e8c38080d707ba 0x7bc06982990d9e 0x145c2db85f1116e))))) (q (q (q (q (w 0x15fc2bb805d0aaa 0x1bfc05b820505de 0x1c438180a70002 0x94438482b9056a) (w 0x1a62000c6990dfa 0x600086570542 0x1bf400084510e0d 0x1c2c22586fc8003)) (q (w 0xa7435a40018002 0xf3a000c6990002 0x227c1cd40718742 0x17c0718116814f) (w 0x4543bf82ac81af 0x4a63c4811681c7 0x12ec25c84910781 0x10424f873282ab))) (q (q (w 0x15e417f831e8083 0x1c443fd41578a22 0xbb43fb415b87aa 0x61625186c482eb) (w 0xa4c37a84a10a01 0xdd42d141bb8cca 0x152c45b86170e5e 0x173c2a2853d09e2)) (q (w 0x188414986f50d72 0x3cc33280d30376 0x1b7c10380ed0c86 0x17fa079c6c501ee) (w 0x49c091874b0106 0x3de3218665070a 0x8ea091c2930de9 0x3ca04bc479012e)))) (q (q (q (w 0x25e04b8023053a 0xd0a079c4cf0cc9 0x1dbc3a5824f025a 0x49e1d0837110ca) (w 0x3dc09683b90e95 0x49c16341cb8cca 0x1884244848d06ae 0x2f405d80930cca)) (q (w 0xcfc04b839b0502 0x3cc388871c817b 0x25c1cd83a107a2 0x1b1405e872f067e) (w 0x123426540f38e96 0x8042e98489040b 0x2dc44e83ab0a1e 0x21a4079421584e6))) (q (q (w 0x8f60a1862081e7 0xe6c07984cf0396 0x322079c33f012e 0x964165840100a2) (w 0x1222064c14b04a6 0xeec159425186a6 0x24c128827f04e7 0x27c01780c9039e)) (q (w 0xfbc02d40c98296 0x1e2c065835f0976 0x125429d85750ba6 0x16442c987110926) (w 0xf441a185990b1e 0x1d5434481cb049e 0x433280b70742 0x4c429b871c80b7)))))) (q (q (q (q (q (w 0x16c31080c90bfe 0xe84254821d0ee2 0x1b7c19f80970736 0x1cbc33280b70ede) (w 0x227202dc0bd0e96 0x16c32180f71102 0x25c1cd83a10e96 0x199405b86df067e)) (q (w 0x1dc202dc0bd0e5e 0x17ac32180f7042a 0x199436f83a10772 0x9bc25487708193) (w 0x1bd4099803f0942 0x1994064874b00b6 0xcfc04b839b0742 0x1dbc05e872f0dbe))) (q (q (w 0x128c36280f3099e 0x2ac310405b83f6 0x2ae3a581330e5e 0x1bc205ec39f0edd) (w 0x32612580a90256 0xd92065c5e90375 0x1740e440bb8176 0x53c0a686f50bfe)) (q (w 0x1b14103871d034e 0x17a40dd802281e7 0x1b143ee862101e6 0x7ec36f80970946) (w 0x1eba079c66500b6 0x1b140ad81570602 0x2ac09686f50522 0x1cbc332871d0c42)))) (q (q (q (w 0xcdc16340ab8e96 0x56a07bc21d0736 0x1b1c09981190602 0xc641af414b816e) (w 0x48a0a7c2ff0602 0x1cbc332871d0296 0x3ce01180f30e96 0xc8c17f80710735)) (q (w 0x612038c35d06be 0x2f409340f381e6 0x32c254821d06e2 0x2ec05f86210d8a) (w 0x11e4011839b05a2 0x25c00580f30676 0x133c33281fb00b6 0x16e2eb859a8017))) (q (q (w 0x23ca04bc2090475 0x139205dc6df0da6 0x400140bd8002 0x2fe00084e88007) (w 0x2c2065c00109d5 0x416140b18002 0x48e000855c81e7 0x15a2093c0010ac5)) (q (w 0x41d8414b8002 0x56e000843082af 0x3f20c2c0010ae1 0x407440fd8002) (w 0x6ee000820e81d3 0x1620e5c0010621 0x41d140598002 0x73e09885368003))))) (q (q (q (q (w 0x32a107c37f0349 0xce41cd421580be 0x3be07782f884a3 0xf5213ec24d08e9) (w 0x1ac1088141072e 0x18fc22885e68283 0x97401d825e8423 0xa2e3ee86208077)) (q (w 0x1994099812b0e96 0x18c15742938dea 0x12842f486b900c7 0x2ea15ac6df0dea) (w 0x8f405dc24b0152 0xab415282350b46 0x1b7c427853d0a96 0x1c1e8423d8da6))) (q (q (w 0x154c2ba859506ba 0xa8431840078a96 0x31601180c50796 0xa961e5850707c5) (w 0xf7420883290799 0x8ac33242b787b2 0x1a603485b48457 0x2dc15b83070235)) (q (w 0xca08dc3dd07b2 0x4cc366811b06d6 0x66c00f80c5027e 0x3bc271829d0532) (w 0x7541f984690846 0x13c03e831b0352 0x7bc09d8069023e 0x70c011844b0456)))) (q (q (q (w 0xade26782a50796 0xd3c103826f1071 0xadc32a86530cd6 0x108c077804701a6) (w 0xfcc234869b0866 0x7c0ea829907ba 0x1f418d81a9053a 0x1a408f813b009e)) (q (w 0x8ac152802303de 0x133c1e581c30896 0x235435283f4808f 0x13c03e804705ea) (w 0x7bc034811f0276 0x70c011844b0456 0x11e15284cf0796 0x66c023836b05ad))) (q (q (w 0x12d4027807d0636 0x4ec062813f023e 0x112c11581ef00d2 0xf2c0e18023054a) (w 0x98c3294047899e 0xc241af82390222 0x13cc2b38575050a 0x34c2e585c10a76)) (q (w 0x8941cd84bb05e2 0x2446a842b048a 0x118c06883510696 0x942c383fd0812) (w 0x170c1fb81c70592 0xac14c83c707f6 0x66c051830b007a 0x31409f811f0d46)))))))) (q (q (q (q (q (q (q (w 0x6040ea819f0276 0x11c14e801f00d2 0xa94225822b03de 0x133c1e581c30046) (w 0x9610e80888013 0x5fc11182070181 0x29401284e30652 0x161c3ca8029038e)) (q (w 0x11a435f83fd07e2 0xf641ee8429084a 0x75414e801f0012 0xac35181810636) (w 0x7bc0348299008e 0x70c22580230456 0x31409f82a5023e 0x26267813b0796))) (q (q (w 0x9636681330ca5 0xa633581330df5 0x125a015c4a3003d 0xcf4170403d86d6) (w 0x5f40f4807f03aa 0x87415e40478812 0x70c2d984e301da 0x71c01486930012)) (q (w 0xf40be87c90812 0xf2c0f4813b058a 0xf2c22881c2807b 0xf601e804f8962) (w 0x5cc13882990519 0xf203ec2c502e2 0x19c034807d05ee 0x69409d80a306f6)))) (q (q (q (w 0xf61e5811f092e 0x47c01e8047009d 0x125c1e581a5005a 0xb1a01ec49706d6) (w 0x69401e819b0172 0x1b1201ec3cb03d2 0xbf437440478cfe 0x228a027c26f01ca)) (q (w 0x112c39140678152 0x114422f40698ee2 0x16a203ec5a908fe 0x1fe2a383a70b06) (w 0x2e6103824f00cd 0x31642787b30435 0x35c45380fd0001 0x1a443ac84f10b2a))) (q (q (w 0x1abc3724001874e 0x6aa06bc3a1074e 0x1b32077c2891222 0x1d1a088c6ed01ca) (w 0x9436b413b8962 0x1e544328360804b 0x1d4209fc4cf0a0e 0x20c21e40298052)) (q (w 0x2428440838242 0x70c228813a8243 0xf2c26784f88277 0x404048839082e3) (w 0x1940614091813e 0x66c26940218042 0x24401080d10146 0x4fc14880770102))))) (q (q (q (q (w 0x10dc12c81f7005a 0x47c0b8828304fe 0x1cf420f81f280cb 0xd2c03bc39b0912) (w 0x8403d82e9058e 0x1b0c09f81c7044e 0x9ec36e82670522 0x10dc0fb82870ed6)) (q (w 0x860b8828304fe 0x84049809500ed 0x3440a1876906a6 0x194082810301fe) (w 0x1dac21b8259005a 0xa1c13f82830dba 0x71c08f826704f6 0x5c414886c3027e))) (q (q (w 0x10dc12982728043 0x840a8811f00a2 0x7f440e402d82e2 0x8408f82b303d6) (w 0x33c0e9405182e2 0xb408f810d10c2 0x144129843703e2 0x1960b8802102a2)) (q (w 0x334040819b0475 0x10dc0f880650146 0x54408f805104a6 0x8601681710042) (w 0x4b4016c2950cc5 0x860b880210c3e 0x842fe81310059 0xa540b8402182e2)))) (q (q (q (w 0x152010c0210e6a 0xb741ea402d817e 0x90a028c18506be 0x14343f08367002e) (w 0x99c10d4017816e 0x1664246855509b6 0x221202ac3d50f2e 0xf542c084bb0616)) (q (w 0x1f842ca854b0b82 0x12cc11a84270a72 0x1bcc010832b0eca 0x7ec36e40658a0e) (w 0x1e54396406580ca 0x198c05480b70c3e 0x19603280230542 0x1a3a01ac0350ddd))) (q (q (w 0xc1c44740778616 0x23f203dc6eb040e 0x119c328408187ba 0xc041ea40918742) (w 0x1b1c38881190127 0x15e413e835c8147 0x1492061c78b09de 0x16fa066c17b017e)) (q (w 0x34621380cf854e 0x2dc36880a30d99 0xf5403781ba81ff 0x6406f80e10562) (w 0x1b6c451854f0b26 0x1c841f6860d0186 0xcc05b80a30cf6 0x53c1ea406f840e)))))) (q (q (q (q (q (w 0x5c0a541018e22 0x76c16080630a96 0xb0200bc26f040e 0x155429d84f301a2) (w 0x40e357866e81a3 0x4163b0844d0ed1 0x43613780c5003d 0x22a096c26f0705)) (q (w 0x9041ea82dd003a 0x1f842ca835f0baa 0x154c10183af01c2 0x71401f80e30a96) (w 0x180a00ec24d04de 0xfe3718669110e 0x8741e9830b01e1 0x19ec00e408b8742))) (q (q (w 0xe2c05b80a30e2e 0x11428485f50a5a 0x11605b801e803b 0x7fa050c0a100d9) (w 0x1a9c0d984ad02e6 0x3c621c838f08c2 0x4c6169884d02cd 0x1b243bb826f109d)) (q (w 0xdbc0cc414f8df2 0x5ce3d1840b02a3 0x1bb409587dd0c31 0x1d3c0f382fc82f7) (w 0x168420f82fc82fb 0x154c06b862c82ff 0xe434381530cda 0x35e22786dd0046)))) (q (q (q (w 0x1b9424783a70685 0x1b8c35880c101ae 0x8c206bc6d70d9a 0xbf4343803901f6) (w 0x8c3a785f50d92 0xffc01c862e81f7 0xe841d486af0262 0x3ba098c43905fa)) (q (w 0x59c0cc863d06e6 0xe408d826d0c36 0x4c435e80c50172 0x39401188fd0d0e) (w 0x14b412680648237 0x196227811b0b42 0x1a1c33883a11099 0x142401c82fd0872))) (q (q (w 0x3ec03286b30dde 0x128c06b80e50046 0x16ec0c480a080cb 0x42a985390562) (w 0x314451826b04d2 0x1d643658207049a 0x39417e83a70d22 0x28613780c48003)) (q (w 0x39400087510d7a 0x46e1d382fc8003 0x5f400086ef0df6 0x128c06b80e500ca) (w 0xc0c327400187d2 0x2dc2c28395060a 0xca4072829d003e 0x409f81c7004a))))) (q (q (q (q (w 0x18e2000c023021e 0x1962a585ed0a1a 0x183c23b88650331 0xdec372848f0fba) (w 0x113c37186dd0d62 0x17d206bc4a30002 0x1f7430f413186f6 0x4c41bd852d0172)) (q (w 0x1f743124131889e 0x1b240bec7770192 0x434365419f8df2 0x228a086c0e5049a) (w 0x43400f82070d56 0x1842086c19f01ca 0x43435980b90fba 0x35c0728131033e))) (q (q (w 0x1c7a06bc0010946 0x35c08f820f063a 0x6011810f0002 0x35e36b80ff0331) (w 0x422782090db9 0xde4185805481ff 0x24421b820b00ab 0x14b417e88350742)) (q (w 0x3ec27085a10a12 0x128c011844f0102 0x24607f80e50002 0x244104844f02fd) (w 0x24600080ff01ca 0x38c2a5850d02e5 0x3ee072826d0c2e 0x10241338145095d)))) (q (q (q (w 0x187c21b820b0a02 0x19041e187dd08ce 0xe2c072803901f6 0x1584355849a81f7) (w 0xe2c296883501f6 0x128c04882090a12 0x2460008023089e 0x5c43a4831d07ad)) (q (w 0x10207dc11f0102 0x3e4204800f0682 0x13e41ee86ad036e 0x8b42e2400f827e) (w 0x3ec0078209063a 0x24408f820f03de 0x8c227810f0002 0x18ec0ba80ee8003))) (q (q (w 0x16ec2e7835902f2 0x152c3f0853d084e 0xe4343815302ce 0x1aec126820711fa) (w 0x3c0f68744801f 0x1b5414e86bb049a 0x5ec28f400f8e86 0x3c1044041821e)) (q (w 0x4376850b0082 0x71439140018046 0x1ba436887210d6e 0x7340858910801f) (w 0x10e402480f109ba 0x136c07786228083 0x1041f089231222 0x85c13386670332))))))) (q (q (q (q (q (q (w 0x1adc1f68207018a 0x1ba436884ff0e42 0x1062518001021e 0x9bc14e80c50d6d) (w 0x13fc39087230046 0x10408786e90da2 0x10841c940418002 0x194431b85330c2e)) (q (w 0x15422240498e36 0x12402ac4670416 0x20401187210e2a 0x12643283330072) (w 0x75c203888908dd 0x99c1588145058e 0x38c31b854b02f2 0x2dc092850d0b56))) (q (q (w 0xfb402481990f46 0x1b4427f84a30d6e 0x104000810f0dd2 0x16a43ee87148093) (w 0x1854104871b0836 0x1adc00785010a9a 0x13fc391826f0946 0x408786e90da2)) (q (w 0x438980490082 0x4e43ee81c28083 0x1040008049821e 0x18843ca81988003) (w 0x11c05d8041842e 0x407286c50b46 0xfb419540818896 0x20438e87210123)))) (q (q (q (w 0xdb400084a30c02 0x20600085470002 0x128c36280bb0515 0x2ee22580010102) (w 0x2e410b81510c29 0x1c8435b83ed040e 0x128c30080e50176 0x42a380810002)) (q (w 0x30419586d68103 0x43c14940bb8dc6 0x70a078c0810002 0x3c4040810f0896) (w 0x13ec096872281f3 0x112c09c858d013a 0x71c08785c901ca 0x128c00f8547027e))) (q (q (w 0x20400080f101f2 0x25a040c0010ffa 0xf4a000c0810002 0x612040c30d075e) (w 0x17e408a88a70296 0x14342ca83d30bca 0x154c180806100ba 0x9bc16087c10a96)) (q (w 0x2360bb808c812f 0x165435783a107a5 0x1a1c25e85530cda 0x123c3cb409d82a6) (w 0xc4c06086e30dca 0x8a078c6d70da2 0x17b418980f1013a 0x1b4437186b10dae))))) (q (q (q (q (w 0x1aba04ec4a30002 0x162c1188221097e 0x1f340a940f18c06 0xe841df862f0426) (w 0x10e4133826d09ba 0x2144077801081f3 0xf5418583130426 0x44c11f40118cfa)) (q (w 0xe94103824d018a 0x3ee05980be81df 0x38433d84530d6e 0x1f0408b8011010a) (w 0x14343f0859501de 0x3e4157854b0aa6 0x10e422a841907d2 0xefc357401181e2))) (q (q (w 0x17dc12a805d0dc2 0x1a1c0f280110e2a 0x75c04e84a3021e 0x8c00084391076) (w 0x13dc0d8804c8023 0x3f412e80730102 0x38429e84fd0b2a 0x1f042a585510aa6)) (q (w 0x88413782c1007e 0x162c3bb82070626 0x43c34686c90c06 0x18141268140809b) (w 0x1674046405d8d96 0x48c0b4856f0162 0xf9c0ab80f3024e 0x20445380e1075a)))) (q (q (q (w 0x165408b832f0992 0x154c28685dd0ba6 0x123c160854b0a9a 0x25a02ec05d04de) (w 0xe9426f80a10226 0x136087804d00ba 0xec02ec0df01f5 0x1bc413784530a7a)) (q (w 0x1c8c2a582070142 0x1c8400786b707da 0xe341f4804d0cf6 0x3f402c403b8002) (w 0x91c2a284e709e2 0x1360ee81d9019e 0x1ed402cc0b30059 0x38406f804d0de2))) (q (q (w 0x1ddc10381d9007e 0x1a3436486030b16 0x1b201fc10f0eae 0x136292811d104e) (w 0x13405f80e107b5 0x77444780af0166 0x1814103824d03b2 0xfa436586910eb2)) (q (w 0x206126844280e7 0xfc039826f0056 0x27400884550076 0x1bc2015c4190946) (w 0x137c12680a10226 0xfc087802b074a 0x27400884550076 0x172015c4190946)))))) (q (q (q (q (q (w 0x284378845301c2 0x19ec35b83ed0e46 0xfa401d803f0056 0x27425184550832) (w 0x14540f6402b8022 0xac01dc74f0ea2 0x46251809d0022 0x1abc09a87c90cd9)) (q (w 0x10e425e819d108e 0x123c3f182b08057 0x66c351403f8dc6 0xb4419d83310cea) (w 0x9e40a380e90062 0x1b94339838d043e 0x6141e9403181a6 0x17c18080cb00bb))) (q (q (w 0x229c3078031022e 0x29405780b30152 0x1e2c3ce85110b26 0x78c0c88189096e) (w 0x1b6403584550046 0x9dc13a81d70ce6 0xfc06b84430dca 0x1b5c01586e5091e)) (q (w 0x1b4437186b10182 0xc600884a30002 0xc2201fc6870461 0x56c030830f059a) (w 0x11f40bb859d017e 0xe6c1ce832305e2 0x1484039c4190742 0x38406f85670bba)))) (q (q (q (w 0xb04031854b01a6 0x1332042c26f040e 0x16e42e881b500e6 0x150429e81e30ad6) (w 0x63c06782470a86 0x34c13782070832 0x162039c0df01c2 0x1cc3da86f1035e)) (q (w 0x81c20c80e101be 0x5dc1964059810a 0xf4c2cf8573075a 0x18418080af0196) (w 0x45c08a88b700be 0x150427885950b72 0xe3402c814f0a8a 0x1ddc34687570832))) (q (q (w 0x16639086c9040e 0x184180814b00b9 0x24ac05382f880bb 0x4a410c847280c3) (w 0x5d410e806101a6 0x173c0bc81990c92 0x1f8429e87ad0f06 0x93410382b10a96)) (q (w 0x1704453815480c3 0x16ec29c87e10b2a 0x9ac13481e30312 0x934035845507d2) (w 0x132039c7590d22 0x6c0c481af017e 0x14f43d6842704ba 0x1cc10d854b0fc2))))) (q (q (q (q (w 0x10641f480e101be 0x1d64348824d040e 0x11cc02f802c809b 0x14d4278853f022e) (w 0x78c0c485bb0a72 0x9ac13480af0166 0x18402680c51146 0x115420c86910eb2)) (q (w 0x81c01181ef00d6 0x7c12681ed049a 0x1ac018837b00b2 0x422a84a30022) (w 0x7b4391402d87d2 0xfa402c802d07da 0xc41bd806b08aa 0xec00084a30022))) (q (q (w 0x46251803106f6 0x4436f84a30175 0xb5414d83f8805b 0x1e2c0c087830332) (w 0x153c2af80230fc2 0xac41df892b0a96 0xc6005810f056a 0x16f429d85270f59)) (q (w 0x167c292817708fa 0x157c009814b017e 0x12a41df892b0646 0x34c07080df0bd2) (w 0x2c3448419021e 0x2c05c80408017 0x11c36285a30062 0x112c1f485490002)))) (q (q (q (w 0x4e01680110946 0x1c84011829d0121 0x4e00880130e3a 0x15242d181ed0ee1) (w 0xb400884a30896 0x115c39d403b8026 0xa7400780dd0a9a 0x13ec391826f0046)) (q (w 0x44009803b0e3a 0x824008836d005a 0x4e05b86f08023 0x402016c0b70185) (w 0xd43ca8199016e 0x1bbc08785050d66 0x4610480110dd2 0x191c3bb858b08b5))) (q (q (w 0x21ac1dc83b70b5e 0x192406a80c4806b 0x174c19786e50d96 0x12bc0eb82af0a9a) (w 0xee41db8407043e 0xee1d0886b076a 0x5f425e86af007d 0x1b241038023006a)) (q (w 0x144413240358dc6 0x1f74307802d037e 0xac032402d8dca 0x1ac405b802d02a6) (w 0xd401d81990da2 0x400884a310ca 0x1c8c18381de8057 0x7e410386f10c9a))))))))) (q (q (q (q (q (q (q (w 0xdec3ee801f0556 0x4443281990056 0x1bc42c1402b8946 0xd64328010805b) (w 0x85c225800b0061 0x180400f824d040e 0xfa43bc80350332 0x2e00084a30056)) (q (w 0xac40a681e10be5 0x1f84069854b034e 0x196c21382170c6e 0x1adc1f680b7040e) (w 0x664300800b0e3a 0x44251802b006a 0x934016400b8002 0x1c8a016c01f016e))) (q (q (w 0xb435b83ed0026 0xd40cc86010016 0x824251802b0ef2 0x1844155807a8017) (w 0x6643ee86b3016e 0x1b340088505006a 0x2e104800b0dd2 0xe840c685b10051)) (q (w 0xb4c34382548023 0x162401440138d5e 0x174c2e080110026 0x14d43f0874b0046) (w 0x145410387830896 0x71c0e184a3003e 0x4fc2cb8587004a 0x824005810f0266)))) (q (q (q (w 0x43c0af820e8023 0xee40294013823e 0x163422583268053 0xa431581388057) (w 0xee4009812b0056 0x4005810f0106 0x165403840118022 0x131c2e885d90aea)) (q (w 0x3b40f7846b0866 0x7c05b81210d2e 0x123c203831b0a0a 0xefc22586fb0456) (w 0x43c0d283a1043a 0x1ba409f81c70dde 0xb4c1a486708053 0xbc1b4402b8d5e))) (q (q (w 0x3dc0838109012a 0x484076809f0736 0x6941b0811f0056 0x43c09b80290dde) (w 0x400580110df2 0xa600886e905ca 0xefc395833f0241 0x3d4090402b877a)) (q (w 0x43c09b80010056 0xa4008800b0dde 0xee400987fc8053 0x2c0878011026e) (w 0x1682005c0290002 0x43c008c52d00de 0x158412683348027 0x211c10f852d0bea))))) (q (q (q (q (w 0xf841c580131246 0x128c00083a10016 0xafa009c00b0476 0xe2a014c3e1080e) (w 0x43c49180290022 0x87411d800b07c2 0x4600580010026 0x4e27c844f0385)) (q (w 0x46005810f0022 0xf8449188250085 0xa4087806e8053 0x16841c584a30a5a) (w 0x4400580010476 0x1424005810f0026 0x2c2fa40118016 0xce41df80428057))) (q (q (w 0xbe005838a805b 0x14342ca80930cf9 0x19042cd854b0aa6 0x1852018c44f049a) (w 0x179c33385010f2a 0x7c0168031021e 0x52c0598118805b 0x2bc10a403180ba)) (q (w 0xc407181170166 0x229c3a986850396 0x1434137824d089e 0x7142a985950a96) (w 0x156c20e85328063 0x43c31b85e702ca 0xee0458250806b 0x34c1bb848b01c5)))) (q (q (q (w 0xc438d80350076 0x15342a985d30b2a 0xb42b0826f038a 0xb600f8339049a) (w 0x177c31b83bf00a9 0x93405b8099024a 0xbc01681990a5a 0x400580110946)) (q (w 0x742b040318056 0xbc01681990062 0x440058001021e 0x168401184a30056) (w 0x4c005823b0016 0x1422008c00b021e 0x21aa008c0110016 0x4400083b7045a))) (q (q (w 0xa406340138016 0x8ec009800b0002 0x7340c940138016 0xedc0c3808f058e) (w 0x8b426882c6803b 0x4400582a3003a 0x43c00080130946 0x1914000c00b0476)) (q (w 0x4e00084788023 0x20436040118022 0x1eb200ec26f08a2 0x152c10383eb0fc2) (w 0x3c38c86b701ba 0x123c13784a3003a 0x4262847f0bf6 0x165414740118022)))))) (q (q (q (q (q (w 0xdec082401d8a8a 0xae3ee861c8053 0x148a016c0010989 0x1122008c0010022) (w 0xfb2014c7770052 0x1a9a017c24d037a 0x166424685550e72 0x1a3c18583d50f2e)) (q (w 0x121c23d8439005e 0xc92018c0010946 0x121c21c87290956 0x4c00880010062) (w 0x423f80010052 0x1e06980068027 0xa740cb854d001d 0xbf4008802304de))) (q (q (w 0x1f4016853101ca 0x3e00984c30002 0x6840b686ab0419 0x2f400185290a5e) (w 0x9840ae8087006e 0x152c00a853d027a 0xbc01386610936 0x394007847b053a)) (q (w 0x17ec01184190a62 0x9bc0088001090e 0x812001c02d0026 0x80412884890742) (w 0xce4071823f01a6 0x8740a48892801f 0xa0443e82d9000a 0xce400f800f014a)))) (q (q (q (w 0x14f43f0826f021e 0x9c2a685d30a96 0x11400380e2800b 0xbc01380050332) (w 0x17ec137847b053a 0x4401680130006 0x1852007c0230002 0xe6c24083230d3e)) (q (w 0x69c3ee83b9029a 0x38c08c80d30422 0x6642868575008a 0xbc01380050a96) (w 0x42fd8023053a 0xc016801304de 0xe007810f0022 0xe00180010a45))) (q (q (w 0xc099800108f5 0x124228802a800b 0xc00080050256 0x7fa000c0010a46) (w 0x70444b8819039a 0x62c0ac80cc8007 0x81c21380df0486 0x14e42ca8314800b)) (q (w 0x37c07080050376 0x3e0108748800b 0x8a008c1d10045 0x16bc0114013881a) (w 0x863518022802b 0x8a014c3550045 0x1a1c011402b807a 0xb609f81c68047))))) (q (q (q (q (w 0xbe28380011019 0xe0407381f30059 0xb6335826f0cba 0xf52017c4cf005d) (w 0x15c031403180ee 0xde1258066806b 0xee3d187d90279 0xba01ec1430c4d)) (q (w 0x155c1cc403f8286 0x10621c883f05e6 0x2dc05181430c29 0x11fc01980c90087) (w 0x148c40680410306 0xbc28384c508f6 0x4ec23c83df046a 0x141c29140418a0e))) (q (q (w 0x11fc00e813c808b 0x11423d880d0a62 0x10447e84c5040e 0x141c09d847907be) (w 0x1f943c14041899e 0x1c2804045855a 0x5842ef8615090a 0x9bc01f81830066)) (q (w 0x11ec11a807908fe 0x203426285070a46 0xbc23c8041099e 0x143439f8194800f) (w 0x1c9c35087a504ce 0x8d40c184390066 0x9c11b8114807f 0x65c12f854d0a1e)))) (q (q (q (w 0xfc23f826f003a 0x2034003853101ca 0x141c23d8523098a 0xbc23c8041099e) (w 0x21a428384cf0276 0x2c3fd4007805e 0x762678507000e 0x9e33488310059)) (q (w 0x19aa016c7cb0061 0xb40a9402f83da 0x10bc0f6866b0872 0x197c32a82350cd2) (w 0xe40c68102805b 0x3b40d180f68063 0x13d40048031004e 0xb40d285970056))) (q (q (w 0x8d4334842f0cbe 0x8c08140098caa 0x19a401780390786 0x1b40b58498804f) (w 0x6c05f85250a56 0x3643f0853d0f5a 0x16c062854b01b6 0x9c314826d0b36)) (q (w 0x192c33483e90832 0x541c4401b840e 0x4fc08f812f063a 0x1954004801b0fba) (w 0x8d4334842f0ca6 0x7428380070016 0x133c04d4009899e 0x2400385070016))))))) (q (q (q (q (q (q (w 0x2e3f482408013 0x1200dc5070ff9 0x1b6c01b81c90032 0x2ac33d8615040e) (w 0x2dc0a185df0c02 0x60c019801b07d2 0x1fec11a8009000e 0x660218008800b)) (q (w 0xcc00c81430c11 0x92c11a80090306 0x19da002c01b000a 0x141b6401986ea) (w 0x3425282a8800b 0xe421c80230f6e 0x1c0048005080a 0x50c1b04005899e))) (q (q (w 0x24283801d899e 0x160048869000a 0x6941b08021052d 0x1b6a010c11f027e) (w 0xa7c43f4023848a 0x8c0a1834b0fde 0x1fec0c18033016e 0xb1c25380210c02)) (q (w 0xfec03a82eb0592 0x442ab816307ee 0x141c11784cf0026 0x1c0028009046a) (w 0x440c181b88023 0x19da008c0070012 0x1ff43fd80c90286 0x141c26780690c02)))) (q (q (q (w 0xc82010c009000a 0x238435f82e909ea 0x9405b80a28047 0x1b3436b86d10ca6) (w 0xc1a240258a0e 0x22442f8861002a 0x840c180230846 0x4400380090a0e)) (q (w 0x1fec06480188007 0x133c03486010ffa 0x8f407280348023 0x1ff43fd807f009e) (w 0x141c2a3836d00d2 0x5626780050c02 0x133c3fd40198006 0xdb43fe81330043))) (q (q (w 0x1fea00cc5070032 0x133c00d836d0266 0x60c01280328037 0x8e2678009046a) (w 0x1bb437481110235 0x141c32a86ef0df6 0x110401b803c804b 0x9401182070cd6)) (q (w 0x9e00480050006 0xdd401983590145 0x1cdc38980c90c32 0x2d2015c2350cba) (w 0xdd4019402d874e 0x197c064803b0c36 0x94013802b005a 0x640018005046a))))) (q (q (q (q (w 0x8c1038009000e 0x24283801d099e 0x2400280108007 0x116426640118a0e) (w 0x16642ed805107a6 0x19ec06880170afe 0x91c05b844b0e2e 0x5e103826f008a)) (q (w 0x8cc0f1815b039d 0x1d5438e808502de 0x91c12480170d12 0x81c20c80b7008a) (w 0xcc0d6802104de 0xdb403482350022 0xc1f486010ffa 0x542838007000a))) (q (q (w 0x1412d843a800b 0x6c00180070012 0xba40fa8320800b 0x2400281c10876) (w 0x244348003000e 0x8ec001c0070412 0x141c000880e800b 0x1a0a000c4cf0006)) (q (w 0x5e425285bb048a 0xf8400983f7001a 0x121a003c4050072 0x2c18f40098006) (w 0x1862005c60f015a 0x1c375853906b6 0x1a2c0c180330016 0x1a0c171824504ae)))) (q (q (q (w 0xb2400684a50452 0xfdc1fa802902f2 0xe4001823507c2 0x1e0028001080a) (w 0x1422005c0030715 0x216a006c0030a0e 0x8040bc86a90326 0x1194122878305ce)) (q (w 0x8d40c18033080a 0xbec1cd80ea8023 0xc8c1a382dd0742 0xd7c1e883d501a6) (w 0x16543d188b70baa 0x4429c84f10afa 0x12c00680b7024a 0x12cc01c84c3099e))) (q (q (w 0x60c01985a1048a 0x1194001800b046a 0x140048405000e 0x21a400040078002) (w 0x21a43034007800e 0x141c00080070286 0x6e41ba82da800f 0x2400083e10192)) (q (w 0x203c0038561000a 0xc1c585070a12 0x61c3be88aa8017 0x2d428583a10016) (w 0x14242d0838b005a 0x1400185070ac2 0x133c0008009000e 0x113c26781c28017)))))) (q (w 0xc283800b001e 0x2c11688be8017 0x1400380090002 0x7ec251801f0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h102 h103 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1235,Z2668,Z3915⟩,⟨Z405,Z1539,Z2947,Z3996⟩,⟨Z711,(R u55 Z1968 55),Z3412,Z4083⟩,⟨Z962,(R u108 Z2268 108),Z3733,Z962⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1293 18),(R u55 Z2716 55),Z3936⟩,⟨Z497,(R u127 (R u95 Z1599 95) 127),Z3001,(R Z4025 u23 23)⟩,⟨Z778,(R (R Z2059 u102 102) u103 103),Z3496,(R Z4112 u103 103)⟩,⟨(R Z1046 u23 23),Z2329,Z3793,(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),(R (R Z2802 u102 102) u114 114),Z3956⟩,⟨Z558,(R u34 Z1723 34),(R (R Z3119 u123 123) u128 128),Z4044⟩,⟨Z797,(R Z2112 u97 97),Z3593,Z4130⟩,⟨(R u82 Z1115 82),Z2367,Z3858,(R u82 Z1115 82)⟩⟩,⟨⟨Z318,(R (R Z1471 u31 31) u61 61),(R u55 Z2869 55),Z3975⟩,⟨Z632,(R u98 Z1826 98),Z3318,Z4062⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2196 u47 47) u59 59),Z3639,Z4156⟩,⟨Z1202,(R (R Z2539 u97 97) u114 114),Z3896,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1254,Z2680,Z3919⟩,⟨(R u1 Z421 1),Z1545,(R (R Z2961 u123 123) u125 125),Z4009⟩,⟨Z720,(R Z1980 u47 47),Z3452,Z4093⟩,⟨(R u18 Z971 18),(R u108 Z2273 108),Z3741,(R u18 Z971 18)⟩⟩,⟨⟨Z139,(R u82 Z1323 82),Z2745,Z3940⟩,⟨Z518,Z1618,Z3010,(R Z4030 u23 23)⟩,⟨Z782,Z2076,Z3521,Z4116⟩,⟨Z1065,Z2333,Z3813,Z1065⟩⟩,⟨⟨Z247,Z1399,(R u63 (R u55 Z2811 55) 63),Z3960⟩,⟨(R Z588 u44 44),Z1746,(R (R Z3199 u61 61) u64 64),Z4048⟩,⟨Z816,(R u34 Z2137 34),Z3613,Z4136⟩,⟨Z1126,(R Z2377 u102 102),Z3863,Z1126⟩⟩,⟨⟨Z332,Z1501,(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨Z643,(R u108 (R u98 Z1836 98) 108),Z3325,(R Z4067 u103 103)⟩,⟨(R u18 Z886 18),(R u108 Z2252 108),Z3683,Z4160⟩,⟨Z1215,Z2594,(R Z3900 u23 23),Z1215⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1268,Z2691,Z3925⟩,⟨(R u65 Z443 65),(R u127 (R u95 Z1586 95) 127),Z2969,Z4015⟩,⟨Z729,Z2019,Z3463,(R Z4103 u103 103)⟩,⟨(R u18 Z983 18),(R (R Z2299 u47 47) u61 61),Z3759,(R u18 Z983 18)⟩⟩,⟨⟨Z194,(R u82 Z1334 82),(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨Z525,(R (R Z1631 u31 31) u64 64),(R Z3017 u114 114),Z4034⟩,⟨Z786,Z2091,Z3560,Z4121⟩,⟨(R u18 Z1082 18),Z2345,Z3824,(R u18 Z1082 18)⟩⟩,⟨⟨Z287,Z1413,(R u63 (R u55 Z2823 55) 63),Z3964⟩,⟨Z612,Z1780,Z3221,(R Z4053 u103 103)⟩,⟨Z820,(R u108 (R u98 Z2154 98) 108),Z3617,Z4140⟩,⟨(R u95 Z1166 95),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3873,(R u95 Z1166 95)⟩⟩,⟨⟨Z372,Z1509,(R Z2911 u128 128),Z3983⟩,⟨Z654,Z1852,Z3337,Z4073⟩,⟨(R u82 Z906 82),(R u108 Z2257 108),Z3704,Z4164⟩,⟨Z1222,Z2623,Z3904,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1286,Z2700,Z3930⟩,⟨(R u65 Z450 65),(R u127 (R u95 Z1594 95) 127),Z2994,(R Z4020 u23 23)⟩,⟨(R (R Z749 u31 31) u47 47),Z2055,Z3488,(R Z4108 u103 103)⟩,⟨(R u82 Z1000 82),(R (R Z2323 u111 111) u125 125),Z3764,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1355,Z2781,Z3950⟩,⟨Z532,(R u34 (R u1 Z1668 1) 34),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4039⟩,⟨Z792,Z2102,Z3578,Z4125⟩,⟨(R u82 Z1103 82),Z2359,Z3837,(R u82 Z1103 82)⟩⟩,⟨⟨Z305,Z1437,(R u55 Z2862 55),(R Z3969 u103 103)⟩,⟨Z624,(R (R Z1795 u97 97) u103 103),(R (R Z3225 u125 125) u128 128),Z4057⟩,⟨(R u18 (R u1 Z833 1) 18),Z2170,Z3632,Z4151⟩,⟨Z1196,Z2488,Z3878,Z1196⟩⟩,⟨⟨Z401,Z1516,(R (R Z2934 u59 59) u61 61),Z3988⟩,⟨Z665,(R (R (R Z1901 u97 97) u102 102) u103 103),Z3384,Z4077⟩,⟨Z917,(R u108 Z2262 108),Z3719,Z917⟩,⟨Z1226,(R (R Z2645 u119 119) u123 123),Z3910,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,Z2670,Z3916⟩,⟨(R u1 Z411 1),Z1540,Z2948,Z4000⟩,⟨Z714,(R u55 Z1970 55),Z3434,Z4085⟩,⟨Z963,(R u108 Z2269 108),Z3735,Z963⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),Z2732,Z3937⟩,⟨Z498,(R u95 Z1600 95),Z3003,(R Z4026 u23 23)⟩,⟨Z779,Z2064,Z3498,(R Z4113 u103 103)⟩,⟨Z1053,Z2330,Z3794,Z1053⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u31 31) u59 59),(R (R Z2804 u102 102) u114 114),Z3957⟩,⟨Z564,(R u34 (R Z1729 u2 2) 34),Z3177,Z4045⟩,⟨Z807,(R Z2114 u97 97),Z3594,Z4131⟩,⟨(R u82 Z1119 82),Z2371,Z3859,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z1473 u31 31) u61 61),Z2897,Z3976⟩,⟨Z633,(R u108 (R u98 Z1827 98) 108),Z3319,Z4063⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 Z2198 108),Z3641,Z4157⟩,⟨(R Z1205 u23 23),(R u34 (R u18 Z2551 18) 34),Z3897,(R Z1205 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1256,Z2681,(R Z3922 u23 23)⟩,⟨(R u1 Z424 1),Z1546,(R (R Z2964 u123 123) u125 125),Z4010⟩,⟨Z722,Z2011,Z3456,Z4095⟩,⟨(R u18 Z972 18),(R u108 Z2275 108),Z3745,(R u18 Z972 18)⟩⟩,⟨⟨Z172,(R u82 Z1325 82),(R (R Z2747 u119 119) u125 125),Z3942⟩,⟨Z519,(R Z1627 u31 31),(R Z3012 u114 114),(R Z4031 u23 23)⟩,⟨Z783,Z2080,Z3524,Z4118⟩,⟨Z1070,Z2339,Z3816,Z1070⟩⟩,⟨⟨Z261,Z1400,(R u63 (R u55 Z2814 55) 63),Z3961⟩,⟨(R Z590 u44 44),Z1751,(R (R Z3200 u61 61) u64 64),Z4049⟩,⟨Z817,(R u108 (R u98 Z2145 98) 108),Z3614,Z4137⟩,⟨(R u95 Z1157 95),Z2435,Z3864,(R u95 Z1157 95)⟩⟩,⟨⟨Z353,Z1502,(R Z2908 u119 119),Z3980⟩,⟨Z648,(R u98 Z1837 98),Z3327,Z4068⟩,⟨(R u18 Z890 18),(R u108 Z2253 108),Z3684,Z4161⟩,⟨Z1216,(R u55 Z2601 55),Z3901,Z1216⟩⟩⟩,⟨⟨⟨Z88,Z1271,Z2692,Z3926⟩,⟨(R u65 Z446 65),(R u127 (R u95 Z1588 95) 127),Z2977,(R Z4017 u23 23)⟩,⟨Z735,Z2020,Z3464,(R Z4104 u103 103)⟩,⟨(R u18 Z985 18),(R (R Z2300 u47 47) u61 61),Z3760,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1337,Z2753,Z3946⟩,⟨Z529,(R Z1658 u128 128),Z3071,Z4035⟩,⟨Z787,Z2093,Z3572,Z4122⟩,⟨(R u18 Z1088 18),Z2354,Z3830,(R u18 Z1088 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z1432,(R u55 (R Z2829 u23 23) 55),Z3965⟩,⟨Z618,Z1782,Z3222,Z4054⟩,⟨Z821,(R u108 (R u98 Z2157 98) 108),Z3618,Z4143⟩,⟨(R u95 Z1169 95),(R (R Z2459 u47 47) u64 64),Z3874,(R u95 Z1169 95)⟩⟩,⟨⟨Z377,Z1510,Z2912,Z3985⟩,⟨Z657,Z1866,Z3339,Z4074⟩,⟨(R u82 Z907 82),(R u108 Z2258 108),Z3706,Z4165⟩,⟨Z1223,Z2624,(R Z3906 u103 103),Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1287,(R u55 Z2703 55),Z3931⟩,⟨(R u65 Z452 65),(R u127 (R u95 Z1595 95) 127),Z2995,(R (R Z4022 u23 23) u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),Z2056,Z3489,(R Z4109 u103 103)⟩,⟨(R u82 Z1007 82),(R (R Z2325 u111 111) u125 125),Z3765,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1362 u31 31),Z2783,Z3951⟩,⟨Z542,(R u34 (R u1 Z1669 1) 34),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4040⟩,⟨Z793,Z2103,Z3579,Z4127⟩,⟨(R u82 Z1107 82),Z2361,Z3840,(R u82 Z1107 82)⟩⟩,⟨⟨Z307,Z1438,(R u55 Z2863 55),Z3970⟩,⟨Z626,Z1799,(R (R Z3226 u125 125) u128 128),Z4059⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3633,Z4153⟩,⟨Z1197,Z2511,Z3879,Z1197⟩⟩,⟨⟨Z402,Z1529,(R (R Z2935 u59 59) u61 61),(R Z3993 u103 103)⟩,⟨Z694,(R u34 Z1916 34),Z3385,Z4078⟩,⟨(R Z940 u23 23),(R u108 Z2265 108),Z3721,(R Z940 u23 23)⟩,⟨Z1227,(R (R Z2646 u119 119) u123 123),Z3912,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,Z2678,Z3917⟩,⟨(R u1 Z417 1),Z1541,(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨Z717,(R u55 Z1974 55),Z3439,Z4087⟩,⟨Z964,(R u108 Z2270 108),Z3737,Z964⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1316 82),Z2733,Z3938⟩,⟨Z512,Z1606,Z3004,(R Z4028 u23 23)⟩,⟨Z780,Z2067,Z3505,Z4114⟩,⟨Z1059,Z2331,Z3795,Z1059⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R (R Z2805 u102 102) u114 114),Z3958⟩,⟨Z565,(R u98 Z1736 98),Z3196,Z4046⟩,⟨Z813,Z2117,Z3595,Z4132⟩,⟨(R u82 Z1120 82),Z2374,Z3860,(R u82 Z1120 82)⟩⟩,⟨⟨Z328,(R u95 Z1484 95),Z2898,Z3977⟩,⟨Z634,(R u98 Z1828 98),Z3321,Z4064⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2222 u111 111) u123 123),Z3644,Z4158⟩,⟨Z1212,(R u34 (R u18 Z2557 18) 34),Z3898,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1259,Z2682,Z3923⟩,⟨(R u1 Z426 1),Z1548,Z2965,Z4013⟩,⟨Z723,Z2013,Z3460,Z4099⟩,⟨(R u18 Z974 18),Z2276,Z3756,(R u18 Z974 18)⟩⟩,⟨⟨Z184,(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),(R Z3943 u23 23)⟩,⟨Z522,(R (R Z1629 u31 31) u64 64),(R Z3013 u114 114),(R Z4032 u23 23)⟩,⟨Z784,Z2086,Z3546,Z4119⟩,⟨Z1076,Z2341,Z3817,Z1076⟩⟩,⟨⟨(R Z272 u2 2),Z1401,(R u63 (R u55 Z2817 55) 63),Z3962⟩,⟨Z605,Z1753,(R (R Z3201 u61 61) u64 64),Z4050⟩,⟨Z818,(R u98 Z2148 98),Z3615,Z4138⟩,⟨(R u95 Z1160 95),Z2450,Z3866,(R u95 Z1160 95)⟩⟩,⟨⟨Z354,Z1503,(R (R Z2909 u119 119) u128 128),(R Z3981 u23 23)⟩,⟨Z651,(R u108 (R u98 Z1839 98) 108),Z3328,Z4069⟩,⟨(R u18 Z894 18),(R u108 Z2254 108),Z3697,Z4162⟩,⟨Z1217,(R u55 Z2607 55),Z3902,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1282,(R Z2697 u114 114),(R Z3928 u103 103)⟩,⟨(R u65 Z447 65),(R u127 (R u95 Z1589 95) 127),Z2978,(R Z4018 u23 23)⟩,⟨(R (R Z747 u31 31) u47 47),Z2031,Z3465,(R Z4105 u103 103)⟩,⟨Z995,(R (R Z2302 u47 47) u61 61),Z3762,Z995⟩⟩,⟨⟨(R u1 Z205 1),Z1341,Z2773,Z3947⟩,⟨Z530,(R u34 (R u1 Z1663 1) 34),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4036⟩,⟨Z789,Z2096,Z3574,Z4123⟩,⟨(R u18 Z1089 18),Z2356,Z3833,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1433,Z2859,Z3966⟩,⟨Z621,Z1792,Z3223,Z4055⟩,⟨Z822,(R u108 (R u98 Z2158 98) 108),Z3619,Z4145⟩,⟨(R Z1178 u119 119),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3875,(R Z1178 u119 119)⟩⟩,⟨⟨Z398,Z1513,Z2922,Z3986⟩,⟨Z660,Z1898,Z3341,Z4075⟩,⟨(R u82 Z910 82),(R u108 Z2259 108),Z3716,Z4166⟩,⟨Z1224,(R (R Z2641 u119 119) u123 123),Z3907,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1288,(R u55 Z2704 55),Z3934⟩,⟨(R Z483 u2 2),(R u127 (R u95 Z1597 95) 127),Z2997,(R Z4023 u23 23)⟩,⟨(R Z772 u111 111),Z2057,Z3491,(R Z4110 u103 103)⟩,⟨(R u82 Z1009 82),(R (R Z2326 u111 111) u125 125),Z3773,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1363 u31 31) u59 59),Z2788,Z3952⟩,⟨Z551,(R u34 Z1719 34),(R u108 Z3111 108),Z4041⟩,⟨Z794,Z2106,Z3589,Z4128⟩,⟨(R u82 Z1109 82),Z2362,Z3841,(R u82 Z1109 82)⟩⟩,⟨⟨Z309,(R (R Z1469 u31 31) u61 61),(R u55 Z2865 55),Z3971⟩,⟨Z628,(R u34 Z1800 34),(R (R Z3227 u125 125) u128 128),Z4060⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3635,Z4154⟩,⟨Z1199,Z2525,Z3881,Z1199⟩⟩,⟨⟨Z403,Z1535,(R (R Z2938 u59 59) u61 61),(R Z3994 u103 103)⟩,⟨Z695,(R u55 Z1961 55),Z3395,(R Z4079 u103 103)⟩,⟨Z950,(R u108 Z2266 108),Z3722,Z950⟩,⟨Z1228,Z2647,Z3913,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,Z2679,Z3918⟩,⟨(R u1 Z420 1),Z1542,(R (R Z2960 u123 123) u125 125),Z4008⟩,⟨Z719,(R u55 Z1977 55),Z3445,Z4091⟩,⟨Z970,(R u108 Z2271 108),Z3739,Z970⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),Z2736,Z3939⟩,⟨Z513,Z1617,Z3007,(R Z4029 u23 23)⟩,⟨Z781,Z2070,Z3510,Z4115⟩,⟨Z1064,Z2332,Z3800,Z1064⟩⟩,⟨⟨Z244,Z1395,(R u63 (R u55 Z2808 55) 63),Z3959⟩,⟨Z571,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R Z3198 u61 61) u64 64),Z4047⟩,⟨Z814,(R u34 Z2122 34),Z3596,Z4135⟩,⟨(R u82 Z1121 82),(R Z2376 u102 102),Z3861,(R u82 Z1121 82)⟩⟩,⟨⟨Z329,Z1500,(R (R Z2906 u119 119) u128 128),Z3978⟩,⟨Z638,(R u98 Z1829 98),Z3323,Z4065⟩,⟨(R u82 (R u65 Z866 65) 82),(R u108 Z2250 108),Z3680,Z4159⟩,⟨Z1214,(R u34 (R u18 Z2560 18) 34),Z3899,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1265,Z2690,Z3924⟩,⟨(R u65 Z440 65),(R u127 (R u95 Z1583 95) 127),Z2966,Z4014⟩,⟨Z724,Z2016,Z3462,Z4101⟩,⟨(R u18 Z981 18),(R (R Z2297 u47 47) u61 61),Z3758,(R u18 Z981 18)⟩⟩,⟨⟨Z185,(R u82 Z1332 82),(R (R Z2750 u119 119) u125 125),Z3944⟩,⟨Z524,(R (R Z1630 u31 31) u64 64),(R Z3015 u114 114),(R Z4033 u23 23)⟩,⟨Z785,Z2089,Z3559,Z4120⟩,⟨(R u18 Z1077 18),Z2343,Z3823,(R u18 Z1077 18)⟩⟩,⟨⟨Z275,Z1404,(R u63 (R u55 Z2820 55) 63),(R Z3963 u23 23)⟩,⟨(R u108 Z611 108),Z1769,Z3220,Z4051⟩,⟨Z819,(R u98 Z2151 98),Z3616,Z4139⟩,⟨(R u95 Z1163 95),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3868,(R u95 Z1163 95)⟩⟩,⟨⟨Z363,Z1504,(R (R Z2910 u119 119) u128 128),(R Z3982 u23 23)⟩,⟨Z653,(R u108 (R u98 Z1840 98) 108),Z3333,Z4070⟩,⟨(R u18 (R Z900 u2 2) 18),(R u108 Z2256 108),Z3703,Z4163⟩,⟨Z1218,(R u55 Z2613 55),Z3903,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1283,(R Z2699 u114 114),Z3929⟩,⟨(R u65 Z449 65),(R u127 (R u95 Z1592 95) 127),Z2992,(R Z4019 u23 23)⟩,⟨(R (R Z748 u31 31) u47 47),Z2054,Z3467,(R Z4106 u103 103)⟩,⟨(R u82 Z997 82),Z2307,Z3763,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1344,Z2776,(R Z3949 u103 103)⟩,⟨Z531,(R u34 (R u1 Z1666 1) 34),(R (R Z3093 u59 59) u64 64),(R Z4038 u103 103)⟩,⟨Z791,Z2097,Z3575,Z4124⟩,⟨(R u18 Z1094 18),Z2358,Z3835,(R u18 Z1094 18)⟩⟩,⟨⟨Z304,Z1436,(R u55 Z2860 55),Z3967⟩,⟨Z622,(R (R Z1794 u97 97) u103 103),(R (R Z3224 u125 125) u128 128),Z4056⟩,⟨Z823,(R u98 Z2160 98),Z3620,Z4149⟩,⟨Z1182,(R (R Z2485 u111 111) u128 128),Z3876,Z1182⟩⟩,⟨⟨Z400,Z1515,(R (R Z2933 u59 59) u61 61),Z3987⟩,⟨Z663,(R (R (R Z1900 u97 97) u102 102) u103 103),Z3372,Z4076⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 Z2261 108),Z3718,Z4167⟩,⟨Z1225,(R (R Z2642 u119 119) u123 123),Z3909,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1290 18),(R u55 Z2713 55),Z3935⟩,⟨Z486,(R u127 (R u95 Z1598 95) 127),Z2998,(R Z4024 u23 23)⟩,⟨Z777,(R (R Z2058 u102 102) u103 103),Z3495,(R Z4111 u103 103)⟩,⟨Z1023,(R Z2327 u125 125),Z3774,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),Z2794,Z3955⟩,⟨Z554,(R u34 Z1720 34),Z3112,Z4042⟩,⟨Z796,Z2109,Z3591,Z4129⟩,⟨(R u82 Z1113 82),Z2365,Z3854,(R u82 Z1113 82)⟩⟩,⟨⟨Z315,(R (R Z1470 u31 31) u61 61),(R u55 Z2866 55),Z3972⟩,⟨Z630,(R u34 Z1802 34),Z3317,Z4061⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3637,Z4155⟩,⟨Z1200,(R (R Z2538 u97 97) u114 114),Z3895,Z1200⟩⟩,⟨⟨Z404,Z1538,Z2946,Z3995⟩,⟨Z705,(R u55 Z1964 55),Z3399,Z4081⟩,⟨Z961,(R u108 Z2267 108),Z3724,Z961⟩,⟨Z1229,Z2652,Z3914,Z1229⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
