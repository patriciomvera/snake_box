import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906250925) (lf 66526426882133) (lf 3522881)) (node (lf 113811198697607) (lf 12416622771) (lf 123709890961569) (lf 10469212184)) (node (lf 10671579283) (lf 1630279) (lf 16175194287) (lf 16241680498)) (node (lf 417827) (lf 62127843434513) (lf 2072701) (lf 133055269191766))) (node (node (lf 13355835527) (lf 1071953480082866318) (lf 136904298930377) (lf 3539291)) (node (lf 3422724115) (lf 101167352037526) (lf 1941733) (lf 16912449560)) (node (lf 1288046537603203086) (lf 4899528713) (lf 1085498367919587504) (lf 105565330604086)) (node (lf 1026919682631073954) (lf 132506252353681) (lf 3326211) (lf 133055940280416))) (node (node (lf 9597722763) (lf 97318524493969) (lf 53332555767837) (lf 3375473)) (node (lf 1237015) (lf 864792845495992488) (lf 1044962122311188646) (lf 95668115193886)) (node (lf 53328528793629) (lf 13691871370) (lf 66528306159701) (lf 12885639232)) (node (lf 6715398561535624495238) (lf 5704933397) (lf 3440927) (lf 16643981418))) (node (node (lf 43433863553039) (lf 1466419) (lf 14967038159) (lf 3219847)) (node (lf 963857191810515078) (lf 106115288670369) (lf 136905372803241) (lf 11678277678)) (node (lf 53330676293649) (lf 1504246261309030414) (lf 1693419988130136120) (lf 13825163342)) (node (lf 15637749897) (lf 1540278906820018198) (lf 3244337) (lf 15637749897)))) (node (node (node (lf 1335431) (lf 1360113478899417126) (lf 66526426882073) (lf 3293509)) (node (lf 82209907429036952849072140) (lf 1499191) (lf 1013431976714698912) (lf 12214255640)) (node (lf 51131384569877) (lf 98531217785703672605851654) (lf 1080995317645164718) (lf 105564793733166)) (node (lf 1466531) (lf 132505178595533) (lf 16980541660) (lf 827482))) (node (node (lf 7305658333200028598407) (lf 35737416622125) (lf 6241869907) (lf 3440993)) (node (lf 5570453523) (lf 35737953558553) (lf 1612345848116297798) (lf 100066027552796)) (node (lf 122606352326807) (lf 14564270279) (lf 1990771) (lf 123157516910646)) (node (lf 56628540203047) (lf 1728595) (lf 3514795) (lf 868453))) (node (node (lf 11476787339) (lf 132503030849681) (lf 105181121517887267174711324) (lf 3506545)) (node (lf 47832447000599) (lf 1116998273120764072) (lf 66528037642343) (lf 117658348077086)) (node (lf 35736342749201) (lf 14027432139) (lf 136905641320629) (lf 126456722931776)) (node (lf 3288670247) (lf 7852433429) (lf 3178789) (lf 138554706460786))) (node (node (lf 25840603750407) (lf 16308936883) (lf 1843297) (lf 86871082516496)) (node (lf 84626873552489231146975240) (lf 106115221553312) (lf 8855486620552901755048) (lf 12886237248)) (node (lf 106113677910161) (lf 8191291231262545068174) (lf 136905641107641) (lf 126457662455886)) (node (lf 58827026554891) (lf 122610110881991) (lf 3326259) (lf 58827026554891)))) (node (node (node (lf 89070240874630) (lf 97318524510375) (lf 53332287234073) (lf 3359055)) (node (lf 114910844559501) (lf 1396146674501730326) (lf 106994141370980030466244642) (lf 737304)) (node (lf 990879889489084564) (lf 127008023109831) (lf 1657386792527921200) (lf 11677679662)) (node (lf 1417379) (lf 123709085573265) (lf 1958111) (lf 16107044954))) (node (node (lf 110512261111943) (lf 62125695688721) (lf 6107521051) (lf 3539297)) (node (lf 14161207443) (lf 66524816023577) (lf 131407277777123) (lf 10469720092)) (node (lf 999887088878043286) (lf 15638077641) (lf 134706483585203) (lf 12214681654)) (node (lf 127005338443943) (lf 133605092925651) (lf 3293453) (lf 16644874360))) (node (node (lf 9887797121271134789642) (lf 106114751733905) (lf 123709890863261) (lf 3252619)) (node (lf 100615985488019) (lf 1392794) (lf 66528037642281) (lf 15369224222)) (node (lf 35736342732825) (lf 15906513101) (lf 139104933028021) (lf 136352327729216)) (node (lf 11879653543) (lf 14832836821) (lf 3309861) (lf 11879653543))) (node (node (lf 87420906365067) (lf 16308920467) (lf 1585320401054597152) (lf 113259361976336)) (node (lf 17044376608787) (lf 696393) (lf 1941613) (lf 737315)) (node (lf 123705863938193) (lf 8781650092016033906830) (lf 136905573990584) (lf 136353267253326)) (node (lf 783720904639398026) (lf 118211661586583) (lf 3506487) (lf 783720904639398026)))) (node (node (node (lf 2617368583) (lf 131403384971431) (lf 123709622509769) (lf 3424599)) (node (lf 7674638256168252850312) (lf 101717107859607) (lf 860261) (lf 868376)) (node (lf 10551681742394114621454) (lf 963883583378350214) (lf 132507191877809) (lf 11677810734)) (node (lf 1876137) (lf 132505178579089) (lf 3195139) (lf 15369764960))) (node (node (lf 1138699) (lf 91882494582086001678942224) (lf 53332555816989) (lf 3457383)) (node (lf 29139004497941) (lf 136902151184567) (lf 131407143526567) (lf 136349911810076)) (node (lf 1318945) (lf 50033081294923) (lf 134156727763122) (lf 138550679928886)) (node (lf 100617059360903) (lf 1744981) (lf 3490073) (lf 136354877866086))) (node (node (lf 918828892453707914) (lf 8855301943827497320616) (lf 1008927826794610844) (lf 3473785)) (node (lf 118208171532423) (lf 11658900734476825231388) (lf 136904835915977) (lf 133051511095326)) (node (lf 53330676293661) (lf 1695823) (lf 9298276040562678857908) (lf 737347)) (node (lf 11879653513) (lf 1761367) (lf 3440943) (lf 11879653513))) (node (node (lf 113810124955787) (lf 3557187605) (lf 123710025212065) (lf 126453501706256)) (node (lf 87421711769747) (lf 1745101) (lf 139104127393965) (lf 1876131)) (node (lf 1008911880453079196) (lf 53331750412361) (lf 1024091) (lf 15369683030)) (node (lf 4094042157) (lf 972895731106496662) (lf 3375425) (lf 4094042157))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 66526963769431) (lf 3547567)) (node (lf 113811198828687) (lf 16443154611) (lf 123709890896033) (lf 10603446296)) (node (lf 10671579275) (lf 47834058006599) (lf 16040911055) (lf 16644333688)) (node (lf 811043) (lf 53331750363153) (lf 139104664527069) (lf 136353804124246))) (node (node (lf 11208417415) (lf 1071953480082833550) (lf 1008925627905638600) (lf 3244381)) (node (lf 5570207763) (lf 100617260679318) (lf 2007269) (lf 86871887822876)) (node (lf 88521357615255) (lf 5436416009) (lf 1085498367919390896) (lf 113261912113206)) (node (lf 1368103) (lf 8855446076609906966728) (lf 3350935) (lf 136354475212896))) (node (node (lf 10403029131) (lf 132503030849705) (lf 68725987057741) (lf 3441009)) (node (lf 17044108140563) (lf 1116998273120780468) (lf 1071984270166769830) (lf 100066161770526)) (node (lf 18144022437905) (lf 1679437) (lf 66528306159669) (lf 123158187999296)) (node (lf 8486285992611741450374) (lf 7852466261) (lf 3473695) (lf 16912449642))) (node (node (lf 25840603750411) (lf 11289920812058490978322) (lf 14967038111) (lf 3383707)) (node (lf 963870386419851410) (lf 12953518256) (lf 132506789159081) (lf 12214255651)) (node (lf 88521357631633) (lf 1504245711217672206) (lf 1693419987324829752) (lf 123159127523406)) (node (lf 8560118009301034123400) (lf 122610110882003) (lf 3162419) (lf 8560118009301034123400)))) (node (node (node (lf 1204363) (lf 1360113478899417102) (lf 66526963769429) (lf 3342661)) (node (lf 82209907429036952849072136) (lf 11437233557518980268054) (lf 1013431976446263456) (lf 12885426200)) (node (lf 121506840682651) (lf 118211393167559) (lf 1974385) (lf 11677491246)) (node (lf 1859747) (lf 123709085573321) (lf 16980476124) (lf 1876058))) (node (node (lf 1122313) (lf 35737416622121) (lf 6241869899) (lf 3473761)) (node (lf 12013707411) (lf 66524816023607) (lf 1612345848116297766) (lf 105563585773596)) (node (lf 87421577519247) (lf 15638012103) (lf 7852679219) (lf 12214640694)) (node (lf 88859811084653856798556166) (lf 50033618231379) (lf 3547567) (lf 1876074))) (node (node (lf 13624270987) (lf 106114751766673) (lf 139103322218709) (lf 3539313)) (node (lf 30238650327059) (lf 12013887643) (lf 66527500755017) (lf 10603937822)) (node (lf 53328528793617) (lf 14832738507) (lf 139104664576213) (lf 12885770304)) (node (lf 2751782921) (lf 14564368595) (lf 3195173) (lf 138555109113976))) (node (node (lf 43432789794823) (lf 12282388627) (lf 1585320401323098192) (lf 95667175669776)) (node (lf 84628054252200188107210772) (lf 581699) (lf 9150634525732254580904) (lf 13825064995)) (node (lf 123705863954577) (lf 8781587041621250719886) (lf 136904835801273) (lf 13825294414)) (node (lf 11745468587) (lf 122610110881943) (lf 3359031) (lf 11745468587)))) (node (node (node (lf 1105927) (lf 97318524510351) (lf 66526963769369) (lf 3457359)) (node (lf 7674566190327676371080) (lf 1396146124410372118) (lf 126459139874978) (lf 15033171992)) (node (lf 990878240020267148) (lf 118211393151111) (lf 1657386792527724592) (lf 123156980039726)) (node (lf 1482915) (lf 132505178595473) (lf 1949918) (lf 16241279066))) (node (node (lf 110512261177481) (lf 62126769446957) (lf 12765561280206010400794) (lf 3260771)) (node (lf 12013756563) (lf 106115288719541) (lf 128108608643271) (lf 123155772080156)) (node (lf 999887088878043278) (lf 15638143177) (lf 133605898215603) (lf 131953610063926)) (node (lf 100616656707719) (lf 133605092909203) (lf 3522833) (lf 16913309820))) (node (node (lf 86321394720907) (lf 132504104607913) (lf 139103322218653) (lf 3375481)) (node (lf 118208171532435) (lf 11946770586) (lf 108807456308923179341512744) (lf 126454441230366)) (node (lf 53328528777241) (lf 15906611405) (lf 9298276040563618513076) (lf 138551351017536)) (node (lf 12416524455) (lf 16443449557) (lf 3326245) (lf 12416524455))) (node (node (lf 87420906365063) (lf 8929043885775664726162) (lf 12986944727638820388896) (lf 117657408552976)) (node (lf 17044376608779) (lf 11953940565911115726914) (lf 68727060930667) (lf 1335386)) (node (lf 123708011454621) (lf 1712209) (lf 136904768684216) (lf 138552290541646)) (node (lf 1417261) (lf 122609976533143) (lf 3522871) (lf 1417261)))) (node (node (node (lf 10134560903) (lf 131403384971407) (lf 136904298930391) (lf 3473751)) (node (lf 7674638256168252833928) (lf 828762948696850582) (lf 958565) (lf 16107044888)) (node (lf 1288047087694594070) (lf 1035941177416278150) (lf 132507057856689) (lf 131953073193006)) (node (lf 1482925) (lf 132506252353737) (lf 3227907) (lf 126458870415456))) (node (node (lf 1812062219) (lf 106114751783085) (lf 51133398229021) (lf 3211625)) (node (lf 10182981059645553156114) (lf 136901614297257) (lf 127008828350631) (lf 138548935098396)) (node (lf 18144022470681) (lf 58829174317131) (lf 1099011914909499570) (lf 12885450816)) (node (lf 127005875364007) (lf 5973385299) (lf 3522841) (lf 138553901154406))) (node (node (lf 1171471) (lf 8855234388183685070992) (lf 15101321431) (lf 3506553)) (node (lf 118209782210711) (lf 1581121) (lf 136904835915945) (lf 136350046027806)) (node (lf 35736342700049) (lf 44535523106831) (lf 2039929) (lf 15033172035)) (node (lf 15637815465) (lf 1540279456911474758) (lf 3457327) (lf 15637815465))) (node (node (lf 113811198697611) (lf 7852171315) (lf 123710025179297) (lf 9664544784)) (node (lf 10671595675) (lf 1876173) (lf 1080994217999302828) (lf 868387)) (node (lf 1008911880453079184) (lf 62127843434569) (lf 942187) (lf 126458199326806)) (node (lf 11879686315) (lf 999917878962077846) (lf 3440961) (lf 11879686315))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 53332287348761) (lf 3178821)) (node (lf 7600770206283894702214) (lf 12416622741) (lf 1013431976714764496) (lf 1335320)) (node (lf 711654513434574986) (lf 56630687948871) (lf 16040911023) (lf 16912769148)) (node (lf 1368227) (lf 62128917192721) (lf 139104597410012) (lf 138552827412566))) (node (node (lf 13355901063) (lf 1071952929991475342) (lf 1117012018962530504) (lf 3318163)) (node (lf 3422740499) (lf 1515577) (lf 1892455) (lf 10940022812)) (node (lf 88521357615247) (lf 7047159881) (lf 1085498367650955440) (lf 117659958689846)) (node (lf 56628540153895) (lf 8265082710607389065360) (lf 3449251) (lf 138553498501216))) (node (node (lf 11476770955) (lf 106114751783057) (lf 53332555702301) (lf 3457393)) (node (lf 30238650343447) (lf 1116994424628740264) (lf 1071983720075411622) (lf 105563719991326)) (node (lf 35736342749209) (lf 5167996941) (lf 112434676543674628493180980) (lf 12885729344)) (node (lf 8486322021408760414342) (lf 7852499029) (lf 3490079) (lf 136355548954736))) (node (node (lf 43432789794827) (lf 12282405043) (lf 14966972575) (lf 9663873040)) (node (lf 963870385950048390) (lf 12953518240) (lf 136904835670185) (lf 12215148598)) (node (lf 106113677910173) (lf 122609439662223) (lf 136905641238745) (lf 13825253454)) (node (lf 1400875) (lf 119311441748167) (lf 3277107) (lf 1400875)))) (node (node (node (lf 1335435) (lf 1360113478899384334) (lf 53332287332377) (lf 3162439)) (node (lf 97316511015053) (lf 1396146674501828646) (lf 1013430876934635680) (lf 13825064984)) (node (lf 720662262378037388) (lf 127008023060679) (lf 62129454063665) (lf 113261375242286)) (node (lf 10773348927599370633250) (lf 132505178595529) (lf 139104597410012) (lf 15435874394))) (node (node (lf 40133852274697) (lf 35737416622097) (lf 6241869851) (lf 3490145)) (node (lf 10403111059) (lf 31339772715033) (lf 1612345848116068390) (lf 113260167282716)) (node (lf 122606218076311) (lf 13490512009) (lf 134706483716307) (lf 15369420854)) (node (lf 100617059377319) (lf 63228026216531) (lf 3178761) (lf 16107044965))) (node (node (lf 11476885643) (lf 132504104607917) (lf 123709890928797) (lf 3309941)) (node (lf 30238650327047) (lf 1458346) (lf 66527500754985) (lf 123155906297886)) (node (lf 53330676293663) (lf 15906480331) (lf 139104664576181) (lf 131954281152576)) (node (lf 3288670217) (lf 14832804051) (lf 3227941) (lf 3288670217))) (node (node (lf 43433863536647) (lf 16308953267) (lf 1585320401323098144) (lf 100065222246416)) (node (lf 84628054252200188107210760) (lf 680003) (lf 9150666052578913616040) (lf 13825761358)) (node (lf 123708011454623) (lf 8781650092566125297806) (lf 136905574121688) (lf 131955220676686)) (node (lf 11611234443) (lf 119311441649815) (lf 3424567) (lf 11611234443)))) (node (node (node (lf 1006706695) (lf 131403519221931) (lf 123709622509781) (lf 3539279)) (node (lf 7674638247921714299016) (lf 101717107957927) (lf 133056209641634) (lf 1875992)) (node (lf 990879889489035404) (lf 127008023044231) (lf 1657386792259289136) (lf 11677769774)) (node (lf 1417385) (lf 132506252353741) (lf 3162371) (lf 16643981402))) (node (node (lf 109962438189190) (lf 62126769446953) (lf 1810525) (lf 3359079)) (node (lf 14161240211) (lf 136901614297269) (lf 131407277777063) (lf 10469851164)) (node (lf 999887088878010510) (lf 14564270217) (lf 134156727894226) (lf 133053121708086)) (node (lf 127005875314855) (lf 117661972979858) (lf 3178773) (lf 15435907174))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 139103053717661) (lf 3424633)) (node (lf 118209782145171) (lf 35738221977629) (lf 132506789404873) (lf 10604068894)) (node (lf 35736342732817) (lf 14832738445) (lf 9150688575524852891828) (lf 13825065027)) (node (lf 15637749927) (lf 14564368533) (lf 3211559) (lf 15637749927))) (node (node (lf 96216999387271) (lf 1482805) (lf 123710025212121) (lf 9664413712)) (node (lf 50029859676187) (lf 1679561) (lf 139104396091597) (lf 15033172003)) (node (lf 123708011454609) (lf 53331750412365) (lf 1024115) (lf 14362034262)) (node (lf 3288703019) (lf 999917878962176198) (lf 3277117) (lf 3288703019)))) (node (node (node (lf 10134610055) (lf 792729753094504590) (lf 136903762043081) (lf 3490135)) (node (lf 1204243) (lf 101167352135846) (lf 1876195) (lf 16241279000)) (node (lf 1288047087694594062) (lf 1035945575462789254) (lf 132507057660081) (lf 133052584837166)) (node (lf 1876141) (lf 123709085524113) (lf 3285391) (lf 15033253984))) (node (node (lf 5033385995) (lf 132503030849709) (lf 68725718605853) (lf 3342697)) (node (lf 99516339626131) (lf 136902151184565) (lf 1071984270166999238) (lf 10603487262)) (node (lf 18144022470673) (lf 58829979639883) (lf 133605831098546) (lf 113262583201856)) (node (lf 127005338427527) (lf 6241820755) (lf 3244315) (lf 16107044970))) (node (node (lf 25840603766799) (lf 8855301943827497320592) (lf 15101321423) (lf 3539321)) (node (lf 118209782145159) (lf 1441187618913452064) (lf 128108608430249) (lf 138549069316126)) (node (lf 53328528744465) (lf 1504246261309063238) (lf 1693419988130267224) (lf 868419)) (node (lf 12416524425) (lf 1540279456911474710) (lf 3506479) (lf 12416524425))) (node (node (lf 96217938911367) (lf 4094074901) (lf 123710025113761) (lf 131951059927056)) (node (lf 10537361555) (lf 1876181) (lf 16175194343) (lf 1335402)) (node (lf 319523) (lf 62128917192783) (lf 942171) (lf 14362165334)) (node (lf 11611234445) (lf 999917328870719638) (lf 3473729) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 26941189316623) (lf 66526426882121) (lf 3227973)) (node (lf 1187857) (lf 16443187381) (lf 1013431976714764448) (lf 11677319192)) (node (lf 1286173) (lf 47834057990151) (lf 16040714415) (lf 100067235512366)) (node (lf 1400995) (lf 123709085573325) (lf 16980541676) (lf 15033172058))) (node (node (lf 13356032135) (lf 1450033) (lf 1117015867454554312) (lf 3375457)) (node (lf 3422773267) (lf 31339772813337) (lf 57731273252903) (lf 95667980976156)) (node (lf 122606352326811) (lf 14027399367) (lf 1085497268139327664) (lf 12214550582)) (node (lf 30239724199943) (lf 8855378520966094717072) (lf 3482023) (lf 15436914790))) (node (node (lf 10403045515) (lf 132504104607919) (lf 68725987057693) (lf 3482023)) (node (lf 47830836387863) (lf 1116998273120780456) (lf 1908841) (lf 113260301500446)) (node (lf 53328528793625) (lf 6241787981) (lf 139104933028083) (lf 15369502784)) (node (lf 1384489) (lf 6241820693) (lf 3522847) (lf 138554572243056))) (node (node (lf 43433863536651) (lf 133602945179827) (lf 1008928926440472734) (lf 85771570872336)) (node (lf 963870386419851398) (lf 12953452704) (lf 9150666052579048063176) (lf 12885426211)) (node (lf 123705863954589) (lf 8781650092566125297862) (lf 136905641238713) (lf 15369617486)) (node (lf 58827026571307) (lf 119311441748119) (lf 3309875) (lf 58827026571307)))) (node (node (node (lf 1335443) (lf 1360112928808026126) (lf 66526963769417) (lf 3293511)) (node (lf 114909770817679) (lf 1396146674501828630) (lf 1859683) (lf 14362001432)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 1657386792527921232) (lf 117659421818926)) (node (lf 1384611) (lf 132506252353743) (lf 139104597410012) (lf 868442))) (node (node (lf 9740205152083120300038) (lf 62126769446959) (lf 6107586587) (lf 3514795)) (node (lf 12013723795) (lf 66524279136281) (lf 1612345298024710182) (lf 117658213859356)) (node (lf 122606218076303) (lf 14564335817) (lf 134706483716275) (lf 126456051843126)) (node (lf 96218610196615) (lf 50033618214931) (lf 3211529) (lf 16242221170))) (node (node (lf 13624369291) (lf 132503030833297) (lf 139103322218701) (lf 3342709)) (node (lf 47832447049751) (lf 1458330) (lf 66528037642313) (lf 10604027934)) (node (lf 18143888220177) (lf 14832771277) (lf 139104933028053) (lf 133053792796736)) (node (lf 7046832169) (lf 16443416787) (lf 3260709) (lf 7046832169))) (node (node (lf 43433863667727) (lf 133602945163411) (lf 1585320401323032608) (lf 105562780467216)) (node (lf 1269787) (lf 811075) (lf 7315742819) (lf 14362632278)) (node (lf 106113677893777) (lf 8781650092566125265038) (lf 136905574121656) (lf 133054732320846)) (node (lf 11745452171) (lf 122609976631495) (lf 3473719) (lf 11745452171)))) (node (node (node (lf 4764803079) (lf 96218744414351) (lf 136903762043093) (lf 3359063)) (node (lf 7674638256168252850316) (lf 101717107957911) (lf 827491) (lf 15435874328)) (node (lf 1302559) (lf 1035945575865450695) (lf 132507192107185) (lf 15369355310)) (node (lf 1482921) (lf 123709085556881) (lf 3187075) (lf 16912449626))) (node (node (lf 109962438246537) (lf 62126769446929) (lf 68725987057755) (lf 3424615)) (node (lf 14161436819) (lf 106115288719529) (lf 131407143526599) (lf 131951865233436)) (node (lf 999886538786652302) (lf 8560262142083443769480) (lf 134156727894194) (lf 136351656640566)) (node (lf 127004935774343) (lf 133055135768722) (lf 3424537) (lf 131956831289446))) (node (node (lf 918828891648401546) (lf 132504104607889) (lf 139103053652125) (lf 3449251)) (node (lf 100615985488007) (lf 35738221912093) (lf 132506789404841) (lf 131951999451166)) (node (lf 53328528777233) (lf 15906480269) (lf 9298262528114529304756) (lf 14362001475)) (node (lf 12416589993) (lf 16443482325) (lf 3359023) (lf 12416589993))) (node (node (lf 113810124972175) (lf 4094074931) (lf 123710025212113) (lf 123154966773776)) (node (lf 10404368996933625331722) (lf 1745097) (lf 139104396091565) (lf 15033720928)) (node (lf 1008894837821505680) (lf 62127843434573) (lf 1024107) (lf 123159664394326)) (node (lf 3020251149) (lf 999917878962176150) (lf 3350935) (lf 3020251149)))) (node (node (node (lf 11208351879) (lf 1071953480082866342) (lf 136904298930389) (lf 3539287)) (node (lf 1812111379) (lf 101167352135830) (lf 1908965) (lf 16643981336)) (node (lf 1288047087694561294) (lf 1646665) (lf 1085498367919587536) (lf 136351119769646)) (node (lf 1876149) (lf 132505178546321) (lf 3293443) (lf 131956428636256))) (node (node (lf 5033517067) (lf 106114751783081) (lf 68725987057749) (lf 3285391)) (node (lf 116560313360530) (lf 136902151184553) (lf 1071984270166999206) (lf 10940039198)) (node (lf 35736342749213) (lf 50033081278475) (lf 2007157) (lf 117660629778496)) (node (lf 127005875298439) (lf 7852433491) (lf 3359007) (lf 16241279082))) (node (node (lf 43432789811215) (lf 8855301943827497287824) (lf 15101321375) (lf 3187075)) (node (lf 819742003734659206) (lf 1441187618644951072) (lf 136905372803273) (lf 11677319203)) (node (lf 53330676293657) (lf 1504246261309063182) (lf 1693419988130267192) (lf 117661569302606)) (node (lf 15637881001) (lf 1540279456911376406) (lf 3522863) (lf 15637881001))) (node (node (lf 113810124955783) (lf 7852236853) (lf 123709890961617) (lf 136349106503696)) (node (lf 10537361547) (lf 125358554317000) (lf 16175194319) (lf 16107044899)) (node (lf 352291) (lf 53331750412305) (lf 876635) (lf 131955757547606)) (node (lf 15906218155) (lf 1777753) (lf 3506497) (lf 15906218155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2611882370e11 0x1c24335822f0cdd 0x1f361be835c8e13 0xdb23e7c32f05fd) (w 0x18d23e8c371064e 0x198c2df46358cc6 0x1f4e08d85f90b7f 0x1a5a3eac6570bb1)) (q (w 0x1f6626487d78826 0x1a6a3edc6630bf1 0x1f763e2879f0826 0x1e6a300c5ab0c01) (w 0x17fa3ebc7b90fae 0x1f7e2e282df0b52 0x19523f0c0ef059d 0x1f962fd87e38cae))) (q (q (w 0x195c32147e78abe 0xcbc21346438caa 0x1fae33185d68fd3 0x18a23f6c5bf0ca5) (w 0x11c432ac6550cae 0x11c23f8c5610fdf 0x13242ae47f3829a 0x1fde2df86268feb)) (q (w 0x198c32947f9823e 0x1edc1c286788ff7 0x18e62d386388ffb 0x1ffe15181d3053d) (w 0x17aa2ebc7db0bad 0x104c34747db8ff6 0x20061a487ce8ff7 0x822401c5ab0b8d)))) (q (q (q (w 0x79416848058352 0x20262048692900f 0xb7a405c0ef05a1 0x10e435b480d845e) (w 0x191c2e1480f8f22 0x57423848118bb6 0x52433b4813870a 0x9c40084815829a)) (q (w 0x197c2f148178312 0x206606d81368bc7 0x156240dc2ab0519 0xcbc1fd481d850e) (w 0x204408e481f864e 0x472411c20f1043 0x176c2d385c30fc2 0x51c062811e904b))) (q (q (w 0x20a60ff8586904f 0x14e2400c3cb1001 0x1bbc008482b8a8e 0x20be317862c905b) (w 0x191c30948318bfe 0x20d612982e89067 0x17b241bc39b0915 0x1fdc23745a58b4a)) (q (w 0x1bce37980109073 0x4241dc0fd01fe 0x1bdc00846e98dd2 0xbcc2d1860a8def) (w 0xe2c17f483d8ba6 0x121c245844f0896 0x113c22582fe907f 0x162c10082e69083))))) (q (q (q (q (w 0x176e2d385da9087 0xbfa422c5fd041a 0x1be40084387870e 0x17ae33185ea8df3) (w 0x17e2423c7e50ac1 0x212e14888498bd6 0xa44426c5a90be1 0x128c2c2484f8b8a)) (q (w 0x195c30c48518942 0xf7c429c5c10c33 0x215e331861690ab 0x16942e048598ca6) (w 0x1714426829290b7 0x217e2d5861e90bb 0x177a372c6e50021 0x215c31345ab8b56))) (q (q (w 0x16a62d485c48bbf 0x1e8a2e2c1d50341 0x218639487430556 0x1792431c8550231) (w 0x16762e782630b3a 0x1bbe3bc86ef0341 0x1284432c4a30b0d 0x1ecc38281a090cf)) (q (w 0x6342d185d28e0b 0x174e02382248b47 0x164a434c5470ae1 0x7ec166486b88b6) (w 0x15242e2486d85c6 0x6142b885730946 0x21be25185368b8b 0x1341664871893a)))) (q (q (q (w 0x6241514873859e 0x4043794875830a 0x119409b48778206 0x151c29b48798106) (w 0x21f622e859290f7 0x189c308c6630c21 0x22062a3856c90ff 0x130a441c4f50a45)) (q (w 0xf7a442c1b109ae 0x17b242fc5f310be 0x93417345ed8faa 0x215642a811e8fab) (w 0x221e0dd85050985 0x47a256c4c90959 0x174c16848898fbe 0x422e9c59103de))) (q (q (w 0x21d400846e18dc2 0x1bb6376801090eb 0x222e35980f50f0d 0x223624e84a30a69) (w 0x223e1068811023d 0x14920e1c1850385 0xcc4275489183aa 0xb32449c5230a42)) (q (w 0x128c2b7489584ca 0xccc2924897893e 0x169c3224899865e 0x1c3c201871e9137) (w 0x1e9421e8786913b 0x65c161443d8d66 0x66c16242c3858e 0x8b416f42c7832a)))))) (q (q (q (q (q (w 0xd261a48340913f 0x228639381a90f19 0x228e0f282610599 0xb3a239c65508e5) (w 0x57c34748a58502 0x22a62f6820e914f 0x1724455c65f0b29 0x7a4456c18d0006)) (q (w 0x1cc33a41e783ce 0x104c2b041e990ee 0x165c2ca8002915f 0xa443ed85628b2b) (w 0xaa4155869e8b2f 0xe361c682fe9163 0x22ba459c2af0ac1 0x104c23988af855e))) (q (q (w 0x12be0d484ae88e7 0x148429183310749 0xb7c424881a916b 0x22e615582de916f) (w 0x17f245dc4c90ac5 0x16222d3c6450b4e 0xf4c2aa46458a7e 0x22fe424828e917b)) (q (w 0xb8a460c1d10441 0x147427d48c3856e 0x23160d4828c8a3b 0x1a4a463c3d70b15) (w 0x14943a648c98192 0x1c6c116867c9197 0xabc3a847098e12 0xfdc194831a919b)))) (q (q (q (w 0x13cc28948cf87fa 0x18de32b863689e7 0x2346281831106e1 0x234e011802707f9) (w 0xda246ac3d105fd 0xfea46bc01f004e 0x76c27548019002 0xbfa46cc51f0a46)) (q (w 0x106417f48db87a6 0x13fc2c948dd882a 0x238618983fc91bf 0xb22471c42105fd) (w 0x10242b048e5832a 0x97c0ca825c91cf 0x97e14082c084bb 0x15b42b881df09d1))) (q (q (w 0x23ae0ed857291d3 0xdc21c3c38b070d 0x70a1c5c5070106 0xa8c476c29f03a6) (w 0x1a16342801091df 0x65c0cd825b05cd 0xc455860491e3 0x1414249460585e6)) (q (w 0x63e0c780109157 0xb94479c1d70589 0xe6c17f48f585ce 0x23de24785368737) (w 0x63247cc26d0545 0xcbc243483d907a 0x5ac09948fb8912 0x127424948fd80e2))))) (q (q (q (q (w 0x66401982fe8927 0x23fe1c284708067 0xb3a480c62f0c91 0xf5c29a490384da) (w 0x241e202846c920b 0x1396272841d0ad9 0x24262b681df0ae1 0x242e383805d0cd9)) (q (w 0x14ac2cec59d0319 0x15fc3c8490d84f6 0xd3c1aa8094921f 0x46c42983dc9223) (w 0x46c3fb846c9227 0x245e063811a922b 0x122248cc26d0a79 0x47a48dc175072e))) (q (q (w 0x155248ec28f10b6 0xe9a48fc2830a62 0xbdc242848702e2 0x94c29043a785f2) (w 0xf7c2ef84709243 0xebc1d586049247 0x89c26385248757 0x249615882df0ac6)) (q (w 0xe6a471c41f11c5 0xa0c1664395872a 0x249e3fb84708737 0x17c1bf8929823a) (w 0x104c3f785629257 0x4f434047ef8992 0xc441fe492d8cca 0x2304112492f88c2)))) (q (q (q (w 0x240431648c18a0e 0x240613685368c5b 0x24c6238887f06b9 0x2136147884d0c39) (w 0xa3a499c261051d 0x10bc1ee493590b6 0x198c2e386170236 0x171e31886270c06)) (q (w 0x185e1ee8853023d 0x11c2331c37d0a1d 0x9b429c493786f2 0x24ee12882e89273) (w 0x13449ec26d0599 0x182e30582f2927f 0x143a30ec62f0c39 0x180c2f949418c86))) (q (q (w 0xfd401283f68be7 0x251642085889287 0xfd24a3c25305c5 0xfd24a4c9430636) (w 0x8c0e1494b87fe 0x46a0e1c29d053e 0xd44242494d819e 0x1324254494f86a6)) (q (w 0x254615b829c8953 0x136c25f81d30ae5 0x181e30382f292a7 0x16124aac5470b0d) (w 0x75427449578a8e 0xf7c2ef846a92b3 0xbce30482f28bbf 0x472304c4271291))))))) (q (q (q (q (q (q (w 0x184e30986470b86 0x122a323c0cf051d 0xb3a4adc48907a2 0x77c171495d81f6) (w 0x1f3618287cc92bf 0x4724b0c31107e9 0xaa416f496380be 0xa7c011829c92cb)) (q (w 0x25a6232859292cf 0x124a4b5c2b90ae1 0x6140e044938316 0x155625185548383) (w 0x12522abc4a30aad 0x62413944958316 0x7c60c381f084e7 0x154a0e2c1850389))) (q (q (w 0x128c40e45538946 0x15662518558903b 0x139a27dc4a109f5 0x127c27444e7893e) (w 0x13b624f84ec89d3 0x1c22275c49f09d5 0x128c45e470985b6 0xe2e232838a917b)) (q (w 0x247a455c18b1155 0x1264269491f8946 0x151624d854489a7 0x6aa131c18104c5) (w 0xbac18441ab82fa 0x60e0c184908613 0x1472248c46111c1 0x117c47e451d8942)))) (q (q (q (w 0x20fe22e883e91c3 0x24321d3c44d074d 0x5fc0f3449b8936 0xeae17683aa83cf) (w 0xa2cfc59f0005 0x166400145a18b42 0xe2cd80028b33 0x6322cdc5c90319)) (q (w 0x17340c645c98b96 0x17362e7818c8b97 0x16da0c6c5d10319 0x18bc2dc45b78cae) (w 0x16ce30185b28b73 0x18322ddc6030b75 0x19842cc45cf8cbe 0x172633085c88b33))) (q (q (w 0x172a001c6510005 0x194430345cb8ca2 0x180e31f86328ba3 0x16c22e6c63f0b99) (w 0x189430745b18c4a 0x167e312859e8c0f 0x17a2179c62505e5 0x17dc2d045e98bee)) (q (w 0x6160c280108b43 0x420c9c1930021 0x61c008418b8316 0x6260c48010830f) (w 0x420c8c1910021 0x1c0400845f78d7e 0x183e35280108c1b 0x42312c7030021))))) (q (q (q (q (w 0x240d040118dfa 0x3600681a08013 0x60a007c00f0341 0x12520c1c49705de) (w 0x127445541a1893a 0x12561e7891e85df 0x126a24bc3510a39 0x52c495449b8302)) (q (w 0x101c20082f28a3b 0x1c642bf87108c5f 0x3400481888c67 0x19461a985228c7f) (w 0x7c232bc01d01c9 0x2c4477465f809a 0x4141674661800e 0x1afe05a82ce8d4b))) (q (q (w 0x253237ec59f0bcd 0x13d446c470181ea 0x22ae1e689048e07 0x236629b83cf0a79) (w 0xd0247ec5030b25 0x12e1b783670096 0xed2482c89b0a25 0x5c4244490d8162)) (q (w 0x7c248fc451072e 0x1f942b1492b8092 0x89c26387e585be 0x164a4b6c5230a3e) (w 0x24370496f89fa 0xb224b8c00d001e 0x25ce47c829f036a 0xe04309c61306bd)))) (q (q (q (w 0x98447b497580be 0x25de0a1897491ef 0x25e613780d1053d 0x4624bdc0c71225) (w 0x3241ee411990a6 0x25f600f818490a7 0x102406381430c2d 0x194c322856092ff)) (q (w 0x172431d84d29303 0xc1402f88628c77 0xb7c2d3851490c7 0x260e15b825a8b4f) (w 0x25c2330c0b70cc1 0x115c17f47178e2e 0x57c16e497188aa 0xfd405883b6930b))) (q (q (w 0x135425e498787f6 0xb9a4c4c30d09fa 0xcc4290498b84ae 0x95c29243318a46) (w 0x152c1d88534931b 0x26462a68536931f 0x11262e886230891 0xf4c2e8c329084d)) (q (w 0x188e06a853907fa 0x12fa4c9c30d07e9 0x18124cac4c50656 0x14bc2c3499780ca) (w 0x266e18a83fa9333 0x24ca4cec8390235 0x9a429b499f8be6 0x3fc16849a18a9a)))))) (q (q (q (q (q (w 0x2696059829e9347 0x1afa4d3c30507b5 0xc9c4c340b7816e 0x9b414e46bf85ee) (w 0x14dc13883b4930f 0x168c32749a98a6a 0x26b606c899a9357 0xb8a4d7c30f07f5)) (q (w 0xdd44cb49b18572 0x107420b82fe932f 0x26d606e899a9367 0x1f3e1e8834f0f9d) (w 0x9ca4dbc5510b11 0x9ce16682d10166 0xb3a4dcc26b0545 0xfa425e49bb84ca))) (q (q (w 0x26f613687e087d3 0x14e24dfc0c50235 0x161a4e0c54904d2 0x13d44ab49c389ee) (w 0x9b40e1495785fe 0x271e00280de938b 0x4ca4e4c2810599 0x13a24e5c07702c6)) (q (w 0xc4425e44e983b6 0x1dc09949cd8a06 0x214e2028852939f 0x11624e8c65508d9) (w 0x69425549d385ee 0x33c08f44cd899a 0x275e15c82e493ab 0xa324ecc34b11a9)))) (q (q (q (w 0x3541fb49db854a 0xe241c649dd8766 0xe361d983f68713 0x24824efc30b0095) (w 0x9c4169492189ae 0x143c316847093c3 0x278e1e583b68a1f 0x13ea4f2c4610b25)) (q (w 0x9fc2af49e785f2 0x27ae3f688ae93d3 0x23fc316c62d0a29 0xeb41ee49ed870a) (w 0x276e2f989da93df 0x185a4f8c817059d 0x4c21d6c0c7075a 0x15442b8461781a2))) (q (q (w 0x27d6062891c93e7 0x161a4fbc54d0b11 0xf4c2ab49f98402 0x2c40c243d38ade) (w 0x6f424945578046 0xc4c1fd49fb8446 0x27fe2bf873093fb 0x1a22500c15b0d11)) (q (w 0x1cda501c7370812 0x1340c342b18562 0x175e2eb820a940b 0x281e228844d05fd) (w 0x1b92441c3991105 0x1b96396800f001a 0x1b92504c37f0cd9 0x1d411146e58012))))) (q (q (q (q (w 0x283606386889417 0x230646081c50449 0x12fa42ac0c710a9 0x59c0994a0f8362) (w 0x24320b3c45f01f6 0x26ac2a243cb8796 0x21fe43f835e921b 0x1222372c72d0dc9)) (q (w 0x92c17349ab8722 0x284e13882ce9423 0x285639385790e71 0x1f9611784c90fc9) (w 0x87a50bc2010b15 0x2cc16641b18362 0x2c0724a1985a2 0x287607a811c9437))) (q (q (w 0x179e13d85e704c5 0x144a50fc1a30419 0x155c1fd4a2189e2 0x740c44a2387ea) (w 0x8f44494a25815e 0x212c16f4893832a 0x278e4f183fa9097 0xe2c1a4c34906dd)) (q (w 0x2006400836e944f 0xe2e18984910716 0x892248c7e30abd 0xe2a514c187030a) (w 0xe2e283808301b2 0x702425c2a91095 0x28ae25e84c503aa 0x1312516c0d30261)))) (q (q (q (w 0xd4c22c4a2f8622 0x28ce2c485871463 0x1e9a51ac8970f61 0x1e9e24e849f139a) (w 0x24ba4b2c22f12c9 0xc4618888d11002 0xfea400c24d05c5 0xa32468c3330656)) (q (w 0x13124e6c5f90bd6 0x277a51bc01f0042 0x286a4efc2f5103e 0x14fc3fa4a1b800a) (w 0x28ee0d4879a9473 0xc7251ec4f90b15 0x151c4804a3f8652 0x290e26f851e9483))) (q (q (w 0x2916030806f0cd1 0x2914363805d0ce1 0x1d042bc8752948b 0x1e942bc8786948f) (w 0x1dcc2bc87608f4b 0x292e18283609493 0x1f1e3e385790f21 0x1ca2287c37d0a1d)) (q (w 0x21fc2384a3b9476 0x8bc444487f86fa 0x293e06783dc949b 0x1d0c362814b0cdd) (w 0x2316462863294a3 0x1b2a529c0cf1239 0x1b1236ec6dd0af2 0x183252ac73d00de)))))))) (q (q (q (q (q (q (q (w 0x18363d7800d0012 0x295e11f823b0011 0x296611f823b0c7d 0x240c38185043d) (w 0x11c4be4a5b801a 0x25f650c8221043e 0xb4252dc00f14b5 0x29760f5897d92fa)) (q (w 0x17da1dbc3cd076d 0x3c3688009001a 0x3c37445f78da2 0x1b463a38009001a) (w 0x1ba629b88d91039 0xc6240ec9d10ac1 0xf341da4319932a 0x155252fc53913a3))) (q (q (w 0x140427d48c7918e 0x16242c381f106a6 0x14040f84a619052 0xf5c2c581ff09f6) (w 0x224a531ca6105f2 0xb42449c4f70a02 0x231c2a94a6583d6 0xdfc1c2876c8aa7)) (q (w 0x10dc21c86ba918f 0x1aee1778536886f 0x299e35c84130d01 0x29a63ca84130d21) (w 0x1492535c8d109d5 0xe143f74a6d872a 0x29c627e889894df 0x233a537c15d14dd)))) (q (q (q (w 0xcf41af48cf8a0a 0x118c0808a2c94e7 0x234c01389e2945b 0x6e60dc82a293c7) (w 0x29d615e82bf0011 0x36c038807310e9 0x1ac4223879694ef 0x7fc2c54437886e)) (q (w 0x4cc02482d0888f 0x13f42494a798206 0x4cc51282ce94f7 0xce41d54a2594f2) (w 0xd4c27d433f867e 0xa1c1d5c5890b0e 0x4441aa805694fb 0x10dc21e4a7f821a))) (q (q (w 0x10f615f82e8886f 0x2a0650980b50a71 0x37a541ca7d05c9 0x282a4a1c3f71286) (w 0xcf436a4a85835e 0xbfa544c35f150f 0x88a1cbc397073a 0x1162545c01d0046)) (q (w 0xf5c4b8834f1082 0x15c41998958951b 0x13416749598ade 0x87a1cdc2830736) (w 0x2a3e2c881ff0402 0x1442548c37d08dd 0x15f43654a938992 0xd3c22c4a958db2))))) (q (q (q (q (w 0x161c546858a952f 0x2a662bf86d4951b 0x13f42754a9b8d96 0x1b62275c5230a4e) (w 0x57c34146d98af6 0x2a7e1ca8484953b 0x2a7e54f859114d9 0xbfa550c33d0d95)) (q (w 0xccc2764aa3873e 0x1a0a2b5c56b03be 0x88a552c6a302a6 0x13b2553c4bf03b6) (w 0x16441b54aa985ea 0x13fc292436986d2 0x5bc022805886d7 0xbd41968099012a))) (q (q (w 0xcb615c829c808b 0x15ca44ec89d0e25 0x100c4044aab8572 0x1a7c20287a29013) (w 0x1fec3bb48099012 0x2ab615b82e88ff7 0x1fee40487fb0f05 0x202634684050ebd)) (q (w 0xb8a557ca5905c5 0x13ec2c74ab18476 0x15a2c7c2f90896 0x4542c5804306ae) (w 0x9342fb4ab38222 0xe845224ab584a6 0x324341438f871e 0x40c0808874956f)))) (q (q (q (w 0x1f4255cc0db1032 0x26fa3e8c2f50682 0x3c00849bf8276 0xaf43d58a75001a) (w 0xc144914a75857e 0x2af628285929577 0x205433481610d99 0x92c12886e4902b)) (q (w 0x2afe0a186888dcb 0x1c92560c8dd0915 0xdf44944a0d941a 0x2b0e1be84709253) (w 0x125a55fcabf0d85 0xf9c1e544978402 0xede05a83b68797 0x29421f3c4631031))) (q (q (w 0x13f44904815902a 0x248623089609033 0x272a442c4fd1109 0x3c31f496188ca) (w 0x14ae29585e68c7f 0x224a0d8c5050361 0x140c51745e7833a 0x6e606e81b89127)) (q (w 0xe2a197c32f0d7d 0x1644467438b88c2 0x230628388c08d7f 0xc42467c46113bd) (w 0x66c541431188c2 0x256644b89589397 0x289a4efc2ef13f5 0x14042c949fb88ca)))))) (q (q (q (q (q (w 0x38c00380e6944f 0x39e28386be81c7 0xc4235fc2711501 0x118c55c43118a06) (w 0x27ee04189fa945f 0xd82528c1ff09f5 0x2a06182837f00c2 0xd02541c2c705c5)) (q (w 0x156429b404f809e 0x3e453f455991b2 0x1ca205ec00b017a 0x5a40b6866d070a) (w 0x29fe15982e281f3 0x2ae615b82b30e2d 0x2b1624f84a10a41 0x1dce3b983050f75))) (q (q (w 0x13b23ddc01d0541 0x185a4cac4bf132a 0x26a230bc0d1134a 0x59417248ab9156) (w 0x19dc1c08762934b 0x2b260ae8682958f 0x295c006800f1451 0x1312514c23b047e)) (q (w 0x14fc3f843198632 0xf3e1e783f694af 0x162565c0ad0209 0x9344d8405986ae) (w 0x2b3e05682ce959b 0x2254568c65f059d 0x94c4614ad38336 0x148c2a58a9695ab)))) (q (q (q (w 0x224623e8890952f 0x162a374c26d0dd1 0x6d42494ad789ee 0x9b44c38ad98ab2) (w 0x13dc2a989c295b7 0x2b7e0ff82cc95bb 0x2b864e281d1130d 0x62a109c2131451)) (q (w 0x1274004800d001e 0x2b96132863e95c7 0xb8a573c00f0309 0x17d2574c8950422) (w 0x8fc17145f58b9a 0x1c92576c2bf15d7 0x13242af4aef9406 0x2bce283887c95e3))) (q (q (w 0x2bd607980f10b41 0x2bde125825115c9 0x1fd257cc1fb05cd 0x8c14f4afb8caa) (w 0x29f257ec26d130e 0x154c2c34aff8336 0x12541db85889603 0xff419488d49607)) (q (w 0x10244f748d587ee 0xa1c528858693df 0x77c27682c505ea 0x2c044f3855489db) (w 0xc5426149e78756 0x412582c49305de 0x7c3dd4b078216 0x2c26056829e8f77))))) (q (q (q (q (w 0x2c2e4f382011601 0x2aaa586c2310cd1 0x1b1a1e9c4e107a6 0x3242cb44e1860a) (w 0x21f22cbc2af0812 0x14140f8487d8a06 0xb042b84b0f83fe 0x3400786849623)) (q (w 0x1a5634a80090d2a 0x3c00680090021 0x240c34b138f56 0x2b8c2ac4b15801e) (w 0x1bb258bc2b9056e 0x1d9c007800d0012 0x1da40d487228ddb 0x161c28d856e9633))) (q (q (w 0x15ec5894b1b85c6 0x2c7e007860d163b 0x2c6c25185470aa2 0x251e171824d128e) (w 0x2458dc1870599 0x18fc590c00f001a 0x2c962a3856e9647 0x2c9e3b1833d0f0d)) (q (w 0x25162b384df1289 0x11dc2c94b29893e 0x14642454b2b8a3e 0x149a28cc59105c2) (w 0x2cac28c82e70906 0x2ca42c385690b16 0xb842464483928e 0x153c2c18395153e)))) (q (q (q (w 0x128427a88e30ada 0x12844a289470906 0x2c7a241c9470906 0x2b8c250863f10f6) (w 0x251c15e82bf09ee 0x18342bd8a74891b 0xafc571818910f6 0x2228cc947057a)) (q (w 0xafc15e851910ca 0x3228cc48d128e 0xafc246851910ca 0x3a28cc947057a) (w 0xaf4246851910ca 0x270a28cc947057e 0x9344a385210ace 0x18ca432c48d0a32))) (q (q (w 0x219643289458a02 0x1c9634789f50e49 0x1ca434484050759 0x1cd21d6ca530e4e) (w 0x98439283ad14a6 0xb3c5228a9b065e 0x5bc0858165074a 0x120c15c82a508b2)) (q (w 0x4e42a7886512aa 0x148427f85910faa 0x161c2b38527069e 0x123428c824d128e) (w 0x33c062868e865f 0x1234197858a875b 0x3c00486f6865f 0x54c3324483801a))))))) (q (q (q (q (q (q (w 0x10c02b415782ae 0x2832021c1150222 0x31434b4057875a 0x29cc39141118352) (w 0x51c33b43ad8e62 0x1e64241448d8286 0x146615786988907 0x18322a7c2af0d2d)) (q (w 0x6a44474567801e 0x1cdc0d487b88c1b 0xdae1c9836a8e4b 0x1cd6548806f0ff1) (w 0xb9a3ccc0cf0521 0x14fc47b486582d2 0x18dc2af881b0956 0x4c2255c7e30b4a))) (q (q (w 0x51434948f7803a 0xaa40a282dc941b 0xe6c567818494e7 0xa1c14e829f0046) (w 0x1bc447439b8506 0x293609f8a4c94eb 0x15b22f4c5e90c9d 0x1ed254fc4a3093e)) (q (w 0xd841af8305067a 0x24c0ec82589653 0x9141734097812e 0x87a595c17504b3) (w 0x24f2596c2cd052a 0x22fc4b24b2f83da 0x2bc1fb48bf8552 0x2cce17781f09663)))) (q (q (q (w 0x88a472c19b11c9 0x1743644b35835e 0x28965128130966f 0x10fc3054b3981f6) (w 0x103c49b443f8886 0x2cee02b86c8926f 0x20b24b0c0fb12c1 0x5143474b3d81fa)) (q (w 0x229e4538776967f 0x289218cca370631 0x1dd251bc0fb02ca 0xe442454b418af2) (w 0x56c3474b4388ba 0x2d1e0a8868e968b 0x2d2629e88d90769 0x88a5a5c1d10389))) (q (q (w 0x50c3474b4d80b6 0x2d460668594969f 0x2d4e339815d0d1d 0x4525aac4df14d9) (w 0xe5c048811587aa 0x1622048c4870912 0xa1c2c443d58a8e 0x22641a982fe96af)) (q (w 0x95c1b54b598a46 0x2d460658b5086d7 0x238a235c40f08d5 0x1146244848b08a2) (w 0x167e03480630b3d 0x2d625adc54b0b11 0x21042434b5987a2 0x2d7e408820a96bb))))) (q (q (q (q (w 0xa82551c3991545 0xccc2744a1f943e 0x25c2274c869164a 0x21a459283d50666) (w 0x99e133899096c3 0x157c2b183c30a89 0x13541cf85248787 0x2d9627182fe96c7)) (q (w 0xa825b3c8e3090d 0x2da608f81a30182 0x1cfa59fcb3f0d91 0x15e43c74b45968a) (w 0x15d43c94b6b8aee 0x1bf637e826296db 0x11c245cc22d1171 0x7bc4d147f98ff2))) (q (q (w 0x2dbe18084c29347 0xe00185bd01ed 0x3de08f8811041d 0x88a2dec1ff05a1) (w 0xbb41f04b718102 0x88c31942eb85d6 0x89c02d81a3040e 0x60405386fc85db)) (q (w 0x60602e8674814f 0x1bf606789351299 0x244a16cc5f505b1 0x15e45b645f58852) (w 0x12be18284ae96db 0x199a5b9c0810449 0xdf433e4b7581ea 0xb425bbc8c70ce2)))) (q (q (q (w 0x1f225bcc2e303f6 0x1f265b687970afa 0xb3a48ac0f51229 0xccc2114b6d8216) (w 0x108e2b8856f07a2 0x2dac3e1857f0f2d 0x1e5e06488be8adf 0x1f0e3448a530d05)) (q (w 0xac645882b10d11 0x22c645888cd0d15 0x2ada001c6f10005 0x1a82466c3d900ae) (w 0x47a350c6910af2 0x2dae0638ab780de 0x26a258ac00d1629 0x340824b7b8a8e))) (q (q (w 0x15fc3df4b7d801e 0x95431f47bf8afa 0xe6c2c34b7f849e 0x245621c89149703) (w 0x162c29f84351039 0x15fc3ce4b838b0e 0x1dac2bd876e970b 0x2b4656882cc8edf)) (q (w 0x1daa2b3c7af0acd 0x170a5c3c7610afe 0x61414e4905920a 0x2e2e004800d1713) (w 0x18fc13685bd1601 0x21425c6c867059e 0xbee17d82fd08b2 0x2a425c7c1951719)))))) (q (q (q (q (q (w 0x412316c37d0c5a 0x3d43c84b91808e 0x20c440646b78d6e 0x1e242244b939522) (w 0x1e442bf87bc972b 0x148c1cc8458972f 0x2c545be82d28733 0x1114220860a96fb)) (q (w 0x2b5c1eb83988883 0x93c2c889c309ee 0x1d642bf875c8733 0x2e6621a846e888b) (w 0x1d3a5cdc5a10881 0x200c2be811d137a 0x2a424d4b9d8c62 0x2e860e88520973f))) (q (q (w 0x2e8e3ba80cf0e4d 0x2e961668adf1629 0x17d2424c8490f31 0x9a456845f5885a) (w 0x171c2fa846c974f 0x17d64f482d88b8f 0x9b457e818b1691 0x1e3c2bd879293d3)) (q (w 0x7b416847938f7e 0x2cf607f8b3c9753 0x2eae00280070209 0x1dd43c0c57d0f01) (w 0x2df631f8b7c975b 0x28f25d7c2830c7d 0x18fc5c54bb188ae 0x2e260c48b889717)))) (q (q (q (w 0x220a5d7cbaf0b11 0x259c0c348838b22 0xa4a5d9c2cd10e6 0x119436548a99152) (w 0xc662c88318976b 0x2ede24981bf0315 0xb3c43981011692 0x11aa5dcc26d11f2)) (q (w 0x100c2b1446b86f2 0x27fc3934bbb8556 0x1c8c155877093ff 0x24007860e977b) (w 0x10402c460f801a 0x106291809b0132 0x1e2437887591079 0x20f64cc82cc8133))) (q (q (w 0xdfc291824f0cdd 0xa4a4ccc59106e6 0x2f061668bbf84c2 0x26625e1c1410d55) (w 0x26661be874d09ee 0x18fa5e2c1fb1629 0x2f1e43389e704a6 0x25d619e80f512e9)) (q (w 0x2f2631f800f1691 0x2f2e21c88391439 0x2f363e0857f0f29 0x94c126863f15a1) (w 0x1ed42bf878c979f 0x2c3658686d697a3 0x2f225e9c63f1691 0x2e2a5e4cae308c6))))) (q (q (q (q (w 0x66c12d4b8b801e 0x2e642c54bd5832e 0x2f5e0e882a09733 0x9345e7826515a1) (w 0x82a5e7c2e310ce 0x15341d54bd98b56 0x2ed25eec19b17b7 0x41254cc4651532)) (q (w 0x16225dac2cf10e6 0x2f862a88bdf8846 0x2f8e0a681470d15 0x2f964338ad7175d) (w 0x229254ec14d1539 0x108c1ea4be781f6 0x15f434e4be98a8e 0xfa44a94beb8d22))) (q (q (w 0x10142e343e98b22 0x2f8c39f85c7818e 0x11843a086c50d16 0x47c3fb881292a7) (w 0x171c0c086750f22 0x1fde2308bad080a 0x2fa43fb80c71759 0x5bc5f5846908c2)) (q (w 0xae44a382e517d2 0x1bba3fbc46108d2 0x162427b854d15aa 0x204c21a877f0b16) (w 0x26f408e481388da 0x17440986311006 0x2b8c5e948138ce6 0x94415989bd801e)))) (q (q (q (w 0x5bc17382e50496 0xd1c1de8b94975b 0x189c238846d0706 0x19d44bf811f0b7e) (w 0x6063ac80c70302 0x3c00680090de5 0x92c12882b3001f 0x6040b782e705ca)) (q (w 0x41c2e3878b0f2a 0x1de45d688128303 0x16040c087750f02 0x1a620c0c4690ff6) (w 0x6041c1c6910afe 0x60654c84610fee 0x51c332824b0d29 0xacc54c83bd8296))) (q (q (w 0x4e417382e503ae 0x2f845c541818302 0xb940bb82510496 0x245435c47819362) (w 0x2b2c14f46b98f2a 0x5dc57b82cf10e6 0x2e923fbc2e305ca 0x1ae45c1879304da)) (q (w 0x1df235cc46905f6 0x31c409c7750afe 0xacc15b86b90706 0xbec3fd87f7054a) (w 0xae43c046b988d2 0x60417d84610d72 0x1a0235cca9908d2 0x1e0655281470282))))))))) (q (q (q (q (q (q (q (q (w 0x5da0c0c1810d72 0x1ae617282e304ae 0x1eda0c0c18112a5 0x11a42334915860a) (w 0x1bc4948b9692a7 0xe640bb4929970e 0x104c3b843998faa 0x2f2c5344aa58d1a)) (q (w 0x1f74552806f06fa 0x3bc1cc892914ce 0x11a417d8b8d16fa 0x11b21ccc2b70566) (w 0xbec3fb480f901e 0x28c21ccc39908d2 0x25ac2c48587082e 0x92c1288b8b0aa2))) (q (q (w 0xbec17282e302ee 0x11a44a983990572 0x1fc21ccc7811536 0x5bc5bb441796ee) (w 0x2e945728be51086 0x11b423884350b16 0x1bc08e85bf0c4e 0x2e340778867170e)) (q (w 0xa5c24a83f88fef 0xc042c58589174a 0xdf45488361086a 0x42c3ea449590ce) (w 0x12543ee8b2315ae 0x170c2df88330c4e 0xffc552806f023a 0x219c5c680ef0fee)))) (q (q (q (w 0xadc15c82b308d2 0x1fde0b78a10892b 0x22d2007c78b001d 0x2ec43fb84f7049a) (w 0x12544a948438b22 0x42c2c544958732 0x2e2c1008b79116b 0x24a617182e510ce)) (q (w 0x16ac4018b690419 0x8045bb8b9892a7 0x28c6234884312d7 0xdfc33f84130cc9) (w 0x299e236846f154a 0x28c41028bcf04b5 0xb8c172816f0c62 0x162c51087dc95ef))) (q (q (w 0x11bc1ff84350ae6 0x94c0ed8b7708e2 0x254c318864b15ee 0xb8c0b78227148a) (w 0xe64234849505ca 0xacc15b83bc892b 0x125409c82e505ce 0x1b5c543887e877b)) (q (w 0x210c20986cb148a 0xadc2fb86db0fee 0x1a0c1cc82b30572 0x12561de86c708d2) (w 0x1b4c20984c913d9 0xfcc2b984c30db6 0x119c150859107d6 0x1b5c49481d103b6))))) (q (q (q (q (w 0x89c2348683156a 0xb940b7866905c6 0x1442d8818c87d7 0xfc0fb81cb068a) (w 0x82c045808906be 0x16ac2d98611041a 0x104c23886310c4e 0x9d45ea832f0db6)) (q (w 0x2914334837f07d6 0xb94171816f044e 0x1a0c1cc8107092a 0x1b1c36786bd040a) (w 0x92c2fb403f877a 0xb9c33482b3056e 0xfc09c815d05ca 0x1d2a01fc3bd0d06))) (q (q (w 0x18441af8741067a 0x15ec3a540518c4e 0x10d41ea80898e9e 0xb244cc805108de) (w 0x23e2045cbe30da2 0x15f408f874f0182 0x232a0e5c6311006 0x7de2c8837306fa)) (q (w 0x7dc23881cb0e81 0x74c0ef87510826 0x2f8c34582bb03ae 0x11b45ce87408397) (w 0x16243a884350826 0x72c0458287056a 0x2f8c52a868b0e7a 0x22e0c0803f0d8a)))) (q (q (q (w 0x16243a885470111 0x11bc23884350826 0x1a2c39e899900a2 0xfc3628be314aa) (w 0x3bc4dd40518302 0xe6c2c441cb823a 0x1d421a2c46d086a 0xd141ff841313e6)) (q (w 0x1a2c0e585bf0c4e 0xfc3628be314aa 0x83a0e5c08b0302 0x3bc15081a3100e) (w 0x200c08f811d0182 0x15fc22443458b56 0x138c3a582ff0772 0x19bc12a81f71106))) (q (q (w 0xdf41bf83790e9a 0x1604238846d06ea 0x1d1439d87470e7a 0x2221ccc6c517c6) (w 0xffc209875110d2 0x1b441a286310732 0x41c04580510396 0x1b145f18a550d16)) (q (w 0x1d02028c181007e 0x2f8c4cc80899796 0x7dc0f080408117 0xdfc3a6866f04aa) (w 0x2242c8837306fa 0x5e404581cb0da2 0x29545f180510d56 0x60401f86c50e7a)))))) (q (q (q (q (q (w 0x24f42a9403f88d2 0x82c0f282010b0e 0x10631885ab044e 0x146007857f1625) (w 0x295c2c340418082 0x210c100867f16ee 0x18402884690fee 0xa9415c87fb0082)) (q (w 0x11a40b289a505ce 0xb9a020c46508c6 0x49c5dc80519616 0x2262318b8d025a) (w 0x93456e8a970b15 0x22e2c884f71386 0x11a402082b90112 0x5e612588648113))) (q (q (w 0xb8c0948227143d 0x18c42d5808905ca 0x6065e48b1e8113 0x19d40e5c57f0cf5) (w 0x2240bc806103ef 0x11a402082fb0302 0x59451882e68083 0x11c2044c17908ca)) (q (w 0x11a43fd808b16ee 0x251c4b589b08117 0x5e4044808b0572 0x1efa044c46508c6) (w 0x11b421a88511792 0x1a5400786ef080a 0x2e1c23180410112 0x99414f404188ca)))) (q (q (q (w 0x10415982e50252 0x219c5728b208083 0xb8c0948bd68113 0x24ea045c2b705ca) (w 0x22c020412982d2 0xacc07d8b8c8083 0x574333408b8572 0x183a0abc1570d02)) (q (w 0x55c0bc869502a6 0x11a4159808b05f6 0x10409c82e50082 0x269409481568117) (w 0x106020808b056e 0x1d04045c57f0e95 0xfe01f80410253 0x159a020c05d023d))) (q (q (w 0xdf43ee41578aea 0x11a4236846f154a 0xbee0a58ac88303 0xbec33481470cc9) (w 0xd1615b883485f7 0xe663b080610ce9 0x1da21cdc0fb05a1 0x1dc4338876d14de)) (q (w 0xfc2b743bd8d1a 0xfae0608734807f 0x240a24ac63f10f5 0x2bf414f80e1015a) (w 0x66c56e40e184da 0x271453d86e88aa7 0x23e22bac96f0b26 0x10d422345b1803a))))) (q (q (q (q (w 0x189c48c846d1666 0x245c4bd85bf0752 0x24f416780ef009a 0x10140a3826d0b26) (w 0xb345698b148b67 0x219c197855315ca 0x15bc2d987928c1f 0x14f22d9c2db007e)) (q (w 0x1af6196864b8972 0x2aaa325c64b0539 0xa7c19683cb096a 0x18fc58b46d18572) (w 0x2b644a847358566 0xacc58b473b832e 0x70c36886bc8e9f 0x1af62c9826d0572))) (q (q (w 0x1d7c3bf87fb1585 0x62c2df80dd0c4e 0xb3c07780ad0236 0x15d42ac8ae3165e) (w 0x2b4c23480c10d7a 0x12e4249457584da 0x23e415c86e90da3 0x124a3bfc26d053e)) (q (w 0x1af42ba855911fa 0x9b456985930efe 0x35406e818a8aeb 0x2aac1e589188d7b) (w 0x75456d829f0926 0x15d415b8951036a 0xfc102826d15a6 0x15d62d9814705b6)))) (q (q (q (w 0x1fe2382c1570e09 0x2b4a3dfc06f06fa 0x15ac260426584ca 0x7b443a83151336) (w 0xb3c168826b052a 0xadc0cb83d28ad7 0x15d62ba87c887a7 0x934293881f1519)) (q (w 0x2447747f989ee 0x99c3fc88078c7e 0x13f41978a6b14f6 0x42c5d542678b26) (w 0x1f5427b858b0ff3 0x1984026818703e2 0x9b448c82cd059e 0x8142c984fd14f6))) (q (q (w 0x2b9a40fc2db007e 0x183a41ac00d0012 0x81440f860f95aa 0xf2c29a481f8aea) (w 0x21a425a84b10542 0x109a1e5c547164a 0xff419484b7131e 0x27e41d544b587ee)) (q (w 0xfdc2e883fc9087 0x21fe2a389588ba3 0x1fa417a834111ad 0x141898a23084e) (w 0x70c0e882e28fd3 0xf3c2aa41c3853a 0x2dc2e843cf917a 0x23e43af81bf030a))))))) (q (q (q (q (q (q (w 0x46c08e80c100de 0x10d423686311006 0x2c3c531858b12aa 0xb6c01f859308d2) (w 0x9b4167804d01de 0x26d431240b7927a 0xffc20987fb13ba 0x142458780b712aa)) (q (w 0x164c0a38469040a 0xb3c02682db007e 0x61a05bc93d04da 0x15562c582e70ff2) (w 0x24640ff81fb0cc2 0x2dc281849303e2 0x9b449e82cf009a 0xb6c01f82050b26))) (q (q (w 0x2de2ba881f0b66 0x15d61e788d50b11 0x2b922d9c8b505a1 0xb8c14f82a103a2) (w 0xadc40345d190ce 0x2de05b87928c4b 0xb3414f80ad1409 0x1fe61368afd059e)) (q (w 0x2a52403c0b70db9 0x1fc23fcc0b70ff2 0x7ec29f82e70272 0x1b6c597893d14c2) (w 0x23f4363837d0b26 0x1b5436c896f0dae 0x7fc05a8554903f 0x24f448c82cf03f6)))) (q (q (q (w 0x1b642aac26d165e 0x104c36a881f0926 0xae415b86db0bee 0x201c3fc82a50566) (w 0x2de16d803f016e 0x14522fbc20104b5 0x145626483850462 0x155a36cc0b70d41)) (q (w 0x21b4132864b001a 0x9b414f8a350b26 0x1562325c987036a 0x261c2c982650972) (w 0x2cbc57147f984da 0x1cec56981850ab2 0x82a403c26d130e 0x21b458a481f9042))) (q (q (w 0x24f457084b91322 0x219c2c9826d130e 0x7ec2d9482185c6 0x2084307825b0bee) (w 0x96e172817705c6 0x7444c380b717d5 0xfc234820504b6 0x96e36c82e305b6)) (q (w 0x92c12882650d29 0x2dc10282e304b6 0x3bc118881e84b7 0x29ec16781e50d36) (w 0x164c136893d0aaa 0x15ec34e45b380ba 0xfc0a585b30af7 0xacc34a869905b6))))) (q (q (q (q (w 0x2dc12d86d9056e 0x1a341f588f88b67 0x162c47e84b9086a 0x29ec0ff84930d36) (w 0x15ec2c9893d0aaa 0x16cc33287f70f02 0xacc15b86950d32 0xb6c01f86d904b6)) (q (w 0x2de05b8683016e 0x1be415b81910e69 0x13e1a5804e8323 0x233202cc20300b1) (w 0x3fc5d4425b8512 0xd2e27e8b628513 0xfa21f5c50716e5 0x141c4fd43e989b6))) (q (q (w 0x16ce0578ace8af7 0x2e3a05ec19b0179 0xcbc1e9460f8336 0x1a56225858887a7) (w 0x2d52022c3270089 0x1d64001469d85ee 0x4f609e89748007 0x1a5205ec1650179)) (q (w 0xacc57446958a96 0x1be65628b588db3 0xd7a0a0c1411795 0x48c3bf473586fe) (w 0x1f241368593059e 0x207e16d803f016e 0x34606b80d1030d 0x201e4bc8afd100d)))) (q (q (q (w 0x156c3258ae105d1 0xfc10287c9100e 0xba640f80b705b6 0x9b43a78af91279) (w 0xba640f82e90f92 0x36c09289e3145d 0x21d403f85088c97 0x24ac024826b0ad6)) (q (w 0x36c1688593059e 0x10e433343e787ce 0x7fc58a456b8cea 0x207e5ea8b0a900f) (w 0x2d22410cbd514fd 0x48c08082a30da2 0x164c441c26d059e 0x1e4c16d803f116b))) (q (q (w 0x7ec0f848bd816e 0x24f41738a791197 0x2dc3c988bd119b 0x22f610282db007e) (w 0xb9246bc2511559 0xedc46a48ef8566 0x1624171835307ce 0xf3c40f8b010342)) (q (w 0xede433882101b6 0x21d40df87e90a11 0xb3c0268a630202 0xedc13688f9127a) (w 0xede0b480db0b26 0xfc1028469016e 0xf3e17488bd05b6 0xf9e43386250ba1)))))) (q (q (q (q (q (w 0xf9c0ca82670aa5 0x99e433826512de 0x22f405b80db079e 0x81416d803f05d2) (w 0x9ac3258b78879f 0x36c150829f0ba2 0xf2c43f43e78572 0xcbc15083e70b26)) (q (w 0xb6c01f83cf0572 0x2dc45e80db05d2 0x80453b89828543 0x2c0451682e505ce) (w 0xf2e06d813511de 0x11c30b87bb10e9 0xf3e06d8131026a 0x36c13388cd0795))) (q (q (w 0x22f415083cf0572 0x81401f80b705d2 0x15f43c3403f85b6 0xa8601f80db8f42) (w 0x131c29342e982da 0xba645a82e88797 0x1b4a1e7c03f0f49 0x102433243e789c2)) (q (w 0xba454a44698cfe 0x19745228bd889c3 0x124c4738b0d10fa 0x21b42aa82a514f6) (w 0x13453081f10a7e 0x9b449e82cf03ca 0x1b2401f86cd040a 0x1b3434181750db6)))) (q (q (q (w 0xba42708593007e 0x2f1c46144e18ade 0xb44167880703fe 0x245a2becb0110ce) (w 0x1fec34985610fda 0x7c429f886d054a 0xb3c0268a6101de 0x1ddc3d1826d127a)) (q (w 0x164c2708139040a 0x138601f856f0f26 0x2b42aa86d10545 0xb3c02681f1020a) (w 0x814056c26d127a 0x1e4c27081730b26 0xf3a174c56f05d2 0xba415c82a117d2))) (q (q (w 0x1e4c15c80e08543 0x386150816d05d2 0xa86245895b0849 0x4562268115090d) (w 0x1a0a174c1430ccd 0x4ec174444d925a 0xc143c642e9889a 0x1f24477805089c3)) (q (w 0x2c742b3405181c2 0x14447783450faa 0x14607089d701c2 0x9b449e81fb0e9d) (w 0x17461c08a4a8acf 0x384173856705c9 0xbac3ab456780a2 0x1df4204869885d7))))) (q (q (q (q (w 0x38415b82e48c2f 0xb9c0fd80888c4b 0x1894325c8ef127a 0x146070856700a2) (w 0x38625182fd1351 0xbf654986430fe9 0x1a5a08cc0f50231 0x18ca2b3c77b0812)) (q (w 0x1b644c3462580a2 0x18cc17786e90ab2 0x1f24028859304da 0x1b6609d86b28c87) (w 0x9b424982650ab1 0x1edc11886788e9f 0x1d3e3a787c88eaf 0x261c10c88950ab1))) (q (q (w 0x1f24374859304da 0x642374c74f0926 0x3542ac8ae3165e 0x1cec13287f901ba) (w 0x164c13685050efe 0x64632186e90f92 0x15d22acc99305fd 0x201c16682971606)) (q (w 0x2c2c0ca82e309f2 0x9942be89e71602 0x644312857590ce 0x5b41db88828afb) (w 0x7c40ca864b0aaa 0x24f4167804d0926 0x6442be859304da 0x154c13280888afb)))) (q (q (q (w 0x99c441455395aa 0x19840c3855501ae 0xb3c29e804d03e2 0x9b449e864b0926) (w 0x15f456a85530b26 0x5cc08242678322 0x7ac4a880888aa7 0x24f424989910432)) (q (w 0x99c3c9859304da 0x53c33440898322 0x99e174844d0d46 0x24c208cc11913dd) (w 0x168c30583010676 0x133c2a185410982 0x1fc414a84c709a2 0xa94166837d0a1e))) (q (q (w 0x2274389870d0e3a 0x1b7c385871b0e32 0x7cc0ff871f0e2a 0x279c02884f105c6) (w 0x6842ba8b011616 0x2240c888fd04ca 0x1af429683fc8343 0x18941db8555096e)) (q (w 0xb3c02681f114c2 0x164c0d0826d127a 0x68609c81910112 0xb9458582b70c95) (w 0x6840f9c8ef05ce 0x17c08c41a18322 0x1b043358711018e 0x1c3438e86a70d0e)))))))) (q (q (q (q (q (q (q (w 0x15d4028870f0e3e 0x2242c980ad11fa 0x5cc0b681390322 0x6440f981a102ea) (w 0xb9c24b858a80a3 0x142056c4530912 0x2244b78089157a 0xa7410882cc80a3)) (q (w 0x4660f58b148113 0x188a044cae50111 0x6461d989dd04de 0x6865f18a9d0d89) (w 0x23e2108c15d0cdd 0x26e214ac26d11da 0x2d22135c26b11da 0x9b45a442e98926))) (q (q (w 0x846108868a8677 0xdc21dbcbc30d89 0xec429c43718a0e 0x6240c382d28763) (w 0x63c0c982c887fb 0x53435141939712 0x1b1a1dbc3b702b2 0x1b4a226c73d029a)) (q (w 0xbfa267c749029a 0xcc19b44d18e06 0xe241b3403389c6 0x10e0bd804286cf) (w 0x143e05980b50a79 0x5860b0815f0cc9 0x462056c1730159 0x466111822503ae)))) (q (q (q (w 0x14f21d8c54b0761 0x9be13785418766 0x169a2a1c0c50d31 0x96c59d4555846e) (w 0x10643d882fe84b7 0x93458a45758836 0x188e18588408afb 0x199a312c1550cc9)) (q (w 0xe32321c15102b6 0x189434040d381a6 0x242412f8536871b 0xf5c29d425f8ae2) (w 0x237441f453b879a 0x19860f788c08c4b 0xe32333c10311c1 0x22c4390438d8c86))) (q (q (w 0x1d2430687208c87 0x1b32306c6c514aa 0xbee17d8693091a 0x1d02226c44d0ec5) (w 0x1ad2246c6cb029a 0x1ac2335c69902a2 0x1b12343c6cb027e 0x1a9e355868b0276)) (q (w 0xb9a340c1450d01 0x3143e946ab82ea 0x56c33b46bd94e6 0x1e1a0b0c1610d26) (w 0x20e44b1448d891a 0x93c00746c186fe 0xd3c328424f84aa 0x156644685588ca3))))) (q (q (q (q (w 0x122a36fc1450cc9 0x2a7c47446e9873a 0x1c2e23189ac8e07 0x12ce2b684b30a69) (w 0x10f615f88eb0879 0x1a02386c4b307e9 0x5243384681827e 0x1e1a389c73d0d8e)) (q (w 0x1c563a086b102b2 0x1d0c359813f0d99 0x283436643b7876e 0x1c760d087430e33) (w 0x12f238fc84f0235 0x127424f888d07de 0x193c1e1449f8b22 0x1d3e17a89d28e77))) (q (q (w 0x1b5a3bfc7ef0d21 0x26ba3d0c6c706fa 0x29a423647b181ba 0x1d040ac86b08f77) (w 0x14dc14b825e8f93 0x210426c88d10926 0x151c2b68a9f10d2 0x5841088742852f)) (q (w 0x84625983f882c3 0x12ce3ce857f0f0d 0x1fa6275895f0a4d 0x1ba23f6c24d0a4d) (w 0x31434846e982ea 0x20642c185388ff3 0x8c06f81c1015e 0x135418683f90986)))) (q (q (q (w 0x1c7a057c4630b22 0x96417d41c1818a 0x106442042598272 0x20662bf87aa8833) (w 0x1fb240fc2b105bd 0x199c33247ed89ee 0x199e0a881550d0a 0x1a0434181510d45)) (q (w 0xe042d346818d4e 0x1a8e07a89be8d0b 0x19b2353c2af0381 0x18fa410c6790352) (w 0x250a41cc26903d6 0x268c4f848759662 0x220e22d8a2690ff 0x20e61688839059d))) (q (q (w 0x25ba446c1bd1415 0x37447c489588c6 0x3f40c3489d837e 0x22d649e8903009a) (w 0x62a45ec45b1579 0x6f426248c381fa 0x2c6a466c505062a 0x268c43f881701fa)) (q (w 0xb3c07f88c281fb 0x36144800c90ff 0x1a6c144c0c5156d 0x28da461c7330dae) (w 0x21d429e48d588c6 0x23ae0f7818691d3 0x25f2476c10b05cd 0xaac2554929844e)))))) (q (q (q (q (q (w 0xb9447888f28957 0xf444a448f185ce 0xf5c49c48f3879a 0x16cc0c3492d879a) (w 0x1edc0d487329263 0x27044848b108f6f 0x1cea49dc3cd07ae 0xb543f181a50b46)) (q (w 0x1af42e0871f05ae 0x4fc15589bf018a 0x1cee22d896e834b 0x1ed240cc8190f15) (w 0x22e40e549438afe 0x40c16749478bf6 0xc3c2bf801112a7 0xa4413080c107f6))) (q (q (w 0x6a44a385a51036 0x34e04580d31286 0x6a411688451171 0x1d041cc878d0cea) (w 0x5ac4588bcd01a6 0x206420c884108b6 0x702069c1390ade 0x1ad436a869901ea)) (q (w 0x18cc4a181a90afe 0x116c41b81391106 0x213c55b41c18556 0x1e340d487f90733) (w 0xaac0e087f98d96 0x20dc09c88830c66 0x34c0948bcd08b6 0x210441b8633170e)))) (q (q (q (w 0x1cec40c841908b6 0x34e4ff856f1106 0x70645f8261059d 0x443de86670206) (w 0x1cee35a874b0d32 0x1a4443b86670381 0x15fc35887410f22 0x2af4319870b0e76)) (q (w 0x116c18683fb0182 0x1ad452687bc8383 0x1ac452687908ccf 0xaac03786670afe) (w 0x18cc0e081291536 0xc341fd80c1157a 0x15641d98bcd08b6 0x113c40c88410832))) (q (q (w 0x116c0698b870896 0x19ea0e0c9ff0ade 0xdcc1c0848b02d6 0xe740b5848a8ccf) (w 0x199c0a885548e77 0x1ef434c867b0992 0x1a122aac6b50f6a 0x19d42648155046e)) (q (w 0x15fc358878d0f22 0x1cec5e681290aaa 0x1064420845b1162 0x1a622aac56f1032) (w 0x1ef407a84c9034a 0x1ea435a86d50f6a 0x22c294857f0df6 0x8dc4444667979a))))) (q (q (q (q (w 0x13bc549468580be 0xd6c31a889b0952 0x169c44485f90bfa 0xd6e26482ab103e) (w 0x47c24d84910b81 0x17ea248c0c513ea 0x2e416e80e90b6e 0x16b42cd802f05aa)) (q (w 0x8d4248806b0b2a 0x3cc342835b0466 0x1a4406281a501e2 0x4fc15586f10f12) (w 0x1e343c887950992 0x1ac43c787410d96 0x160429485550cce 0xc7c5c380d3088a))) (q (q (w 0x15bc0e088191082 0x32c2d040b993fe 0x46c305806500d6 0x3d4205840f143a) (w 0x1ea436a879d0b7e 0xb7c2bf85f90df6 0xd4c328896d044e 0x1ae1558343069e)) (q (w 0x11bc06680cb132d 0x20bc08d8a1d08d6 0x3d42fc85ff0b7e 0x8e4037814081a7) (w 0x172c29285e106e6 0x270c58981c709ae 0xb7c16e82d705aa 0x1b0433d8b7f01a6)))) (q (q (q (w 0x1ea436a879d01ea 0xec4134857f0df6 0x1ac22c83b907ae 0x111444a84fd0a16) (w 0x1ad2035c2ab086a 0x22c5e6806b0afe 0x15bc44a83b71032 0x19d2035cb870172)) (q (w 0x11bc13a837f049e 0x19343f1882f0786 0xb7c17985fb0bfe 0x89c263840f0816) (w 0xd4c328851f12da 0x1d6421a8343069e 0x20bc3dd40d38f12 0xf0a074c7870bfe))) (q (q (w 0x18a420787e309a6 0xdcc2a2846f0fe2 0x168c292863d0c9e 0x270c00781c709ae) (w 0xb7411382d705aa 0xec413480e905be 0x34c22c83b907ae 0x1e543a087870556)) (q (w 0x1ac3c486f10d62 0x13f444a83b7170e 0x160429484350a16 0x1ae25280b90ade) (w 0x15fc3de8b930f39 0x2af431940d38556 0x34e231843501a6 0x15fc35a81590f39))))))) (q (q (q (q (q (q (w 0x2af438840d381a6 0x1e443c381591726 0x2f3415580d30d62 0x2e1c0948463086a) (w 0x166a069c06b0172 0xb74119823505aa 0x1943008b5105be 0x2a444ce81410c62)) (q (w 0x1b543de80f506fa 0x15fc37d87a90d6a 0x22c5e682ab170a 0x472045c445076e) (w 0x98c077881b05da 0x178c0c3809d1426 0x25f42cd888d03de 0x8cc11a82d50cea))) (q (q (w 0xb7c16e8227046e 0x141430088030be6 0x2e4c54887110c62 0x1b2c3c887870556) (w 0x1bc435887950e82 0x22c1db85290f12 0x10d403580d3170e 0x12aa035c9ff0172)) (q (w 0x102c302408b8796 0x11b40368067014a 0x83440d82910996 0x1fac2f584ab105e) (w 0xb7c2fc85fb0bfe 0x42033c2ab0352 0x494039807113c2 0x654488809b1256)))) (q (q (q (w 0x149c275867b03c2 0x10d40338227045a 0xd541a9834f0686 0x1f043d486fb0c66) (w 0x1b62bf87b50e96 0x27635a81590e95 0x2e1403680a58afe 0x1c44f083fc80db)) (q (w 0x24440f4892b00e6 0x13ac33a81e1032a 0x19c113822d0a4e 0x1d043c6878702b2) (w 0x1e2437886b10f2a 0x2e1c222834300da 0x1d3c26885010c66 0x11641a783531032))) (q (q (w 0x10d42b78493131e 0x1702036c06b0172 0x19c50e82270116 0x1b543da806f0352) (w 0x15fc37d87a90d6a 0x22e2228bcd170a 0xb7410782d503cd 0x131c25585fb0bb2)) (q (w 0x8ac06680cb0a4e 0x6a40338399044e 0x1e343c382ab00de 0x1ac43c787950d96) (w 0x4a404587890de2 0x11144ff806d076e 0x13442808633170e 0xd0c21a88190e9e))))) (q (q (q (q (w 0x263c22c8353069e 0x2e42b7806b0926 0x1b63f7869880cf 0x1ed43de82ab06fa) (w 0x2e142bf87c10e96 0x103c20580988117 0x1f8c16e856305aa 0x18a411982350c02)) (q (w 0xaac548862d0c62 0x1e343c887870992 0x22c35887950e82 0x15fc04e8b848117) (w 0xd0c04580998e2a 0x15bc249898f08b2 0x2e40358067170e 0xb7a033c9ff086a))) (q (q (w 0x1bc54d406b9252 0xb7c2fc87eb041a 0x2e4c5cb408b8556 0x25bc2598bcd0556) (w 0x19c2298435170e 0x27fc55e86330ade 0x22e44628678813b 0x299c31886010be6)) (q (w 0x2894167816304c2 0xaac319843501f6 0x6a42a183988173 0x18cc069c6d50f6a) (w 0x1fe2074c2ab144e 0x2e407480f18afe 0x15bc22982ab0966 0x2e1c5e68a270c66)))) (q (q (q (w 0x1ed205cc09d00ce 0x1dfc3c6406d80da 0x2e5c1be806d0afe 0x2e1c4588bcd0966) (w 0x15bc03384530172 0x1b6a04ec9ff013a 0x1c7205cc7a3029a 0x114c04e81391672)) (q (w 0x276094856f00ce 0x240f58a8f1079 0x2c1426a84dd17ba 0x219c07e81bd119a) (w 0x8b41a581f681d3 0x22c5e640f3844e 0x135426181a301e6 0x22e18684630b22))) (q (q (w 0x18c4079c8031185 0x22c25981811726 0x2e1c4ff82b108c6 0xa045c0e90c66) (w 0x4741af803d0862 0x18c431388030c22 0x247406584b308de 0xa9429b8a9b04c2)) (q (w 0x16c0f183730b06 0x6bc01885250662 0x242718243166a 0x118c2c884350bce) (w 0xe00984931342 0x2e5c2bf837d00d9 0xb72018c2ab0027 0x8d430087e30bea)))))) (q (q (q (q (q (w 0x18b431886290466 0x1e343c884c91522 0xaac01887890de2 0x160400184b3179a) (w 0x22c5c380fd020e 0x114c04e886712e2 0x27fc21a80670ade 0x27fc07880d28063)) (q (w 0xc431982b1170e 0x118c22984350116 0x19c04e886712e2 0x2a7438c40318ade) (w 0x27423184530062 0xc6094856f00ce 0x1fc201ec3bd0ec5 0x2f345bb801314d2))) (q (q (w 0xb8c152803d0966 0x5a429882cd042a 0x268421388f51292 0x4e429f859305de) (w 0x164c17789a111ea 0x7bc5d581868027 0xecc29882cd059e 0x28cc009860900cf)) (q (w 0x210455e8a2711e6 0x4e2b7803110ce 0x22e1d588431505 0x2f341c1847313fd) (w 0x5a45bb8139013b 0x22c29f854d11ea 0x21044b784350966 0x3c62b7803110ce)))) (q (q (q (w 0x1fa4129824d1645 0x268422c834f06a6 0x164c24988f30a12 0x4fe2b788671082) (w 0x274318837d01e5 0x23d409c84b30302 0x2e1c045853f0a9a 0x18cc09f896f01e2)) (q (w 0x219c21a88410026 0x23c2009c56f0062 0x2eac16740f182da 0x3c404580df0a62) (w 0x25bc2ac83fb0766 0x1ba417b830d157a 0x3c643382f511ba 0x1a9a079c16d11e9))) (q (q (w 0x2c64363868d01ea 0x1d843b886ad0e46 0x1cc428c80d2827f 0xe62069cbcd0afe) (w 0x1a440d480c5055e 0x34c39387950f1a 0x18cc09c813f1536 0xbd446e8883106e)) (q (w 0x3c424989a101e6 0x19c47440d390ce 0x3cc06985090116 0x237407884931342) (w 0x219c00982f50e9e 0x4e2b780310b26 0x19e48e81110519 0x34e1d985311769))))) (q (q (q (q (w 0x37c19988d30981 0x14bc29884b510ea 0x23d40858a13059e 0x114c2c9808b0a9a) (w 0x25c446a896f061a 0x28241b040f190ce 0x189c2f9861100ce 0x2a6c2598a670c62)) (q (w 0xc04033ca45170e 0xb8c06f82a507f6 0x161c5308517000a 0x23d409c88e90a62) (w 0x164c13084931342 0x1cba079ca270c66 0x158c413820f094e 0xe0c2d588030fc6))) (q (q (w 0x299c3188629179a 0x291454d84b300ce 0x94c17182a500cf 0x1f3c19987ed0c7e) (w 0x289c31980f307fe 0x5bc09c886712e2 0x98416881e51426 0x268447a810b059e)) (q (w 0x114c46a80f10926 0x10d42b780310026 0x2f3420b84b281e7 0xb8c43a82a507fe) (w 0x22c10a853f0a62 0xb4416780f30a12 0x23d409c810b02de 0x268446a84530b26)))) (q (q (q (w 0xc400980f10926 0x2a8436a40138ade 0x3c61b0835d00de 0x1844313846f0965) (w 0x88c3198b8701e2 0x130c1b9808f0602 0x18fc26b81d3131a 0x194422c83b104d2)) (q (w 0x10d409c817705c2 0x23e35c82c710ce 0xb9c47a8247174d 0x164435c82c7011e) (w 0x1e82047c46308b6 0x16c0778361023a 0x205c08c8301059e 0x13b40f781d30986))) (q (q (w 0xb8c4be888d058a 0x23d409c8867048a 0x230c1be809c81e3 0x200c30880f10c66) (w 0x5dc0c086310c4e 0x23d4259853f0272 0x23c5ee808b170e 0x16442b78031086a)) (q (w 0x23e009846308b6 0x12cc04e837d172d 0xd3c29f813909a2 0x268422c8a3311ea) (w 0x23c2498b87131e 0x15bc0188867086a 0x4c22d874f0b22 0x116c00189fe811f)))))))))) (q (q (q (w 0x3f40748259170e 0x41c009846308b6 0xc4433808f12e2 0x94c53840038ade) (w 0x14cc2c380af100e 0x2db416882690a5e 0x2be4c488670216 0x3a647a87d5174d)) (q (w 0xe0a078c2530af9 0x19c5e680f38826 0x3c417182a50966 0xb44130826903ca) (w 0x42c0b78b6d015e 0xc31980e90272 0x4c231845b086a 0xc4433808f12e2))) (q (w 0x2ddc04e40038ade 0x14fc09c816f0966 0xc5ee808b11ea 0x23c009845b086a) (w 0x1c56f0062 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9150679556779853594806),(4,1026919682631073927),(6,1026919682362548363),(7,98967590600794),(8,80273610948714),(25,4888595568657767060404891605606545),(30,614090803521236687582734696504),(31,106115153797167),(32,10551749296938616537105),(33,4543804506497560867061540144185488),(34,497712046973484638866670493838),(37,8781650092566125314246),(39,14832722075),(40,136354341593271),(43,117659958239255),(44,130302598029450),(53,96722847007572817363796000),(54,569488992246759864536675057696),(68,68915560944109038406566056),(69,9335169528161147297974),(72,564568668182831986207658057873),(75,4868293345967603203088656224075916),(76,123158188490785),(82,864776896872407073),(83,34456821063449881121734662),(86,1139534415682609309),(91,869295344000442415),(92,9150593953745940783137),(94,7121258451406152687760),(104,824252750724522122),(105,9039999089038792573084),(109,16242180192),(112,133606032556246),(113,117659959279767),(115,8818512056613516525702),(121,8120967257),(123,14206428078128464511811598),(124,58337386136415646721384502),(126,133602408112262),(138,8302034749395301539980),(140,71939498815632946306007182),(148,1572928),(158,34156102417216046910119953),(171,1089970077414260861),(176,123158188392481),(179,123705729720462),(188,106114483216529),(193,194621209395299),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,74962366942655208425447571),(201,9150449852303505703046),(208,105563720261665),(213,10847144907794660253702),(216,1040428282691272873),(220,968374537145409671),(225,8486371569801828384942),(226,1035927981128999046),(229,9664421904),(244,716157562500366352),(248,95669055742090),(249,9335169525958969843872),(251,1179664),(264,616567893005273939377871536278),(265,71939498851661743459262635),(301,963870386419064855),(302,1080969475564880016),(303,75264635376617605148704950),(305,1378164161628233746),(306,12282405038),(307,86871888756769),(309,8486326528305781694598),(311,1094498968694874259),(313,133053122248874),(324,86441110935733452277014553),(330,8966153548354129412230),(331,5132066197313982312978073809248448),(336,74961702850856957110714528),(344,136351656190009),(353,136352328261814),(355,136351858475181),(364,307039355139001662269479469084),(372,1094501167650979986),(373,188030850195478),(375,16040878255),(381,123155906691105),(382,36574286196933771584536624),(388,12027736546106405347334),(392,8523422700980246069390),(396,69823805015486530030190735),(406,1121502422369714342),(407,139104932995265),(413,1094498968627765394),(415,2028466291749516073564784185065478),(418,1085473625350676640),(420,71939277553795899520565386),(435,596759038434535576228230414534),(436,936862535504150670),(437,1085495067438227601),(440,8191286724913870004366),(449,24),(451,1026944424327389391),(452,1085492868750647503),(453,8412683685342639022215),(454,85771571175457),(455,8892344068353730928655),(458,1085492869623087313),(459,1026944424327389329),(460,195611453197918226425913270294),(461,11409809565),(467,72543851211628798608523421),(469,139104597442732),(470,100952906816085069752877070),(472,1139544310817661106),(475,1008911880251736097),(481,931043344219167655751412285492),(487,1135030264353185839),(489,9187568552321285021865),(490,139104933011676),(499,8486430102296889712670),(500,9187519004481060266153),(501,932341341542989959),(524,9335079445721964552407),(529,9187577550176570228920),(539,138553498763357),(542,1121515067424448672),(543,123315045737123898500644930),(544,123314123386407213708361757),(546,67),(547,139102986281131),(548,2515266406971510306941989988876316),(550,8265069192108837552161),(552,75264044999740253589995677),(564,1116971878398484496),(577,1008905284121591904),(582,1008911880251195425),(585,1884387),(586,626472924476817994559859818664),(587,15906513073),(591,1094501718413795543),(598,13208413754460270542886),(599,108202661326189092844003375),(601,1835104),(614,13208413748962376736809),(615,8486367051903113371681),(616,5132063720829920483788770913157320),(624,1035877398157582407),(626,1121530462063894697),(627,1117024664621465800),(628,76473745663680668939780273),(633,13577366650333239574576),(637,131957301805228),(647,133605830647955),(650,111225640025575111036100625),(654,3579064710499651502097),(661,222109200965650),(669,1094498969097773234),(672,1094498968694833299),(674,13724936101522781667380),(679,1035894441594265655),(681,68009198521701754792460426),(683,116009685147786),(684,601708682750104822894095384780),(691,1035945570160394329),(693,702640713217318928),(695,252),(698,8302012232500166361208),(701,932353986262196362),(711,9335151511562608091308),(715,4464580488031405129753),(716,14499438098204019736582),(717,14315123789751604543522),(718,282280554021248159845097685010),(719,122406174417886809864421391),(720,15089733908562725388294),(721,15089887040847405711394),(722,3449143),(724,3514655),(725,3547439),(728,1094475325906215047),(729,1237139),(731,3449113),(732,3514649),(733,3547417),(734,15906218138),(735,3383583),(738,9187573042176412975271),(739,3579078225696647274521),(740,14499591230488700059682),(742,14794739135668052885538),(743,3187015),(744,100949475365900790123339790),(745,122607291908235),(747,1445681871819456526),(749,3481903),(751,29319845722928921377816598),(753,3186995),(756,3055923),(757,3383607),(758,2548015),(761,3547447),(763,8855504605810728960144),(768,3547457),(769,3285347),(771,3318087),(773,15052993570294320398402),(774,38219483530618670629929661365341126678),(775,1139547057448919194),(776,3383631),(777,24181431311140196295327758),(779,117655865213017),(780,3449175),(782,3514711),(785,76472970819354333479035079),(786,76472970819351034407256224),(791,122408203798455938494070850),(793,1425454),(794,3383655),(795,3449191),(796,3481959),(797,2271889873848535090615370251567138),(799,1026919683100868776),(801,1116998272918487097),(802,16980344949),(803,11437373169657520209951),(805,9335146982121638527136),(810,3088737),(811,963870385950048399),(815,95669055742107),(816,69520872399639042279432326),(817,13577312604388730871887),(821,85769021038625),(832,105563720744993),(834,279798327561762279809043578897),(835,711654509071835169),(842,139104530211029),(846,75264524673636264870224048),(848,2064408),(849,10551947467966604615705),(850,801727605560721546),(853,123708011577489),(859,1080949679992332315),(861,1099011915781652655),(862,19647258425742143007178777),(863,16376553619),(864,29319845682366284873023505),(872,16040878247),(876,8264843959342521901081),(878,16912728094),(879,648554082684100624),(880,783706608773414958),(882,7121262966551994310710),(886,927840490828922958),(887,963869287847886934),(889,80273610948698),(891,1008886590141939808),(892,8892402621749917253808),(894,26296202859679909463449626),(896,86441553801710807428620317),(897,9187577558973267247304),(898,1135040159085330600),(900,1080959577744744497),(901,1040450275608092807),(902,616567893005273942676473569490),(905,7600923336367873310753),(907,810743601982406702),(910,123158188507169),(911,16926990787607296603275286),(914,9150620988537844391975),(922,12322861933837510909966),(925,8302034751047320461457),(935,123160135016604),(939,8855473062466562695215),(951,16242032718),(953,9298194954321929101383),(960,86871888371745),(969,242),(971,279800745413397015364444094489),(972,11437373169657520111647),(978,16913268832),(979,125908511481958),(984,8191327264457543311495),(987,8855473083357954695207),(991,279803768576604364068803043350),(993,450657930079738895810215215118),(995,16913399920),(996,864776896872398881),(998,100949475365906288218857546),(999,125359158403281),(1000,8781650092015966339210),(1001,1445673074652561430),(1002,132504104575136),(1003,1117019166458298457),(1004,8486047271590759768153),(1005,3088695),(1006,1117024664016519257),(1007,1292568830941724704),(1008,1458203),(1009,3449209),(1010,299615645461891771489036132384),(1011,1445722008624889912),(1013,3383599),(1016,36574286124865180886564896),(1017,12986944725439260139551),(1018,13872496542763753201752),(1019,106114483200145),(1021,136354475982937),(1022,8855473062466563088465),(1023,100617260703894),(1024,132504104665261),(1025,3547423),(1026,11142297321521979711530),(1027,1067478468093370536),(1028,963883576465236046),(1029,1392667),(1030,11806425149669892284448),(1031,106394327265865868990152736),(1032,2482463),(1033,1753174),(1034,1008911880251637793),(1035,133602676392070),(1036,229),(1037,11437526296992653131814),(1038,36574286124867380446691360),(1039,11807033199941621514272),(1040,8486322008206566809616),(1041,14206428078128464511844366),(1042,1364688545775869966),(1043,10551974489564368805902),(1044,139104596893867),(1045,1139547611231568050),(1046,963850593868234838),(1047,3514721),(1048,2892097),(1049,3481935),(1050,1026919682631073959),(1052,1094500065522024602),(1053,86322065752154),(1055,9335079445721628926112),(1056,1139536065151606984),(1057,139104597442737),(1058,1445681871819423758),(1059,1445722008624758840),(1060,11843201539279130247199),(1061,19647073926779507122053142),(1062,1544765462205054998),(1064,16980418780),(1065,12618009843415447429145),(1066,26599578080260235488075790),(1067,3383639),(1068,3088727),(1069,2547999),(1070,1292563332980850710),(1071,1400667868462891030),(1072,9150593972441799458873),(1073,2089306092920087586909012038434833),(1074,106114684543121),(1075,2072805),(1076,1139547611231617208),(1077,15973753047),(1078,106115221569709),(1079,133606032556210),(1080,16309330098),(1081,1458315),(1083,87421577379930),(1084,932341340804694166),(1085,1139547611231699122),(1086,15503990991),(1087,124806516416646),(1088,1139547611231748312),(1089,132506252402863),(1090,1085494517078286505),(1091,1044962120432017583),(1092,19647110820264355939139598),(1093,1008892084880662555),(1095,14508844000472858901004302),(1096,596759038323859595591840751777),(1097,1040455773166624934),(1099,16711983288),(1100,1085498366644265136),(1101,3481969),(1102,1094501717473943687),(1103,11806208971939372072977),(1104,1035927975893524519),(1105,417835),(1106,12416622746),(1107,1008923970047057953),(1108,16624574905800796888285198),(1109,1099011914909589718),(1110,2028404384168011861222355525255174),(1111,13872496542762679066649),(1113,13872496542762075086873),(1114,133602944983174),(1115,299601136617913825975664427040),(1116,96718529974000387191210001),(1117,13872496541113814548536),(1118,127008694263983),(1119,279794095952431733781381193750),(1120,69520872399639044158505094),(1123,1080977166776803345),(1124,1008859098928046103),(1125,97318457401482),(1126,1040455773166362759),(1127,1071974922707345558),(1128,1049460773398061206),(1131,869295344739156113),(1132,133605831123122),(1133,1103507267595632840),(1134,1026944424662982860),(1135,16175055055),(1136,1013397337668722827),(1137,1121521666642092236),(1138,136352328261805),(1139,13872496542762007986201),(1141,96218744242310),(1142,995401632333406363),(1143,106115154485408),(1144,74962256122557184735445136),(1146,1116998822675251360),(1147,8191075032088930541703),(1148,133602945056918),(1149,1013431976714641568),(1150,15503966415),(1151,12987016787981636993041),(1152,134156727894199),(1153,16308953242),(1154,1292595222710714416),(1155,12986944727638752886809),(1156,136905573990569),(1157,6715398548333900587023),(1158,2515308503280075497716417898545186),(1159,16107044971),(1160,8154384215269987958920),(1161,26599578134303431016529942),(1162,8855473044873370263623),(1163,10551929440923711389721),(1164,133605831098551),(1165,8302034753246612430993),(1166,16926990841650492131688462),(1167,1013431975707648145),(1168,1040450275608510671),(1169,29319698144468883111936022),(1170,62480206769723252257225476491819876377),(1171,1292586425275514912),(1173,95669055742095),(1174,133605495578807),(1175,1040449725517127830),(1176,94018378743942),(1177,1396214294534086678),(1178,1292563883072307222),(1179,12987052816778052313120),(1180,134156727763127),(1181,75264598384044768167985334),(1182,16308953258),(1183,133602944966795),(1184,1697919189174255696),(1185,15435874395),(1186,16175194158),(1188,69521425955105635693084872),(1189,999917328870719577),(1190,10551929453568162258970),(1191,1067476821644869837),(1192,869295345343209638),(1193,11946680459),(1194,139104933011692),(1195,626472924476876542457211945160),(1198,11946680477),(1200,113810125070481),(1201,10551893412126692425745),(1202,96718234826095207838384153),(1203,101167352135815),(1204,15973605535),(1207,16175128798),(1208,1139536064882999453),(1209,614091710252350758871991992470),(1211,34155069322960336895287313),(1213,26599578134303431016529945),(1214,130853696299178),(1215,36573216146123571549315086),(1216,15201256648396795215928),(1218,11806353092076122865689),(1219,133603012305062),(1220,1085494518957662409),(1221,132504104468625),(1223,1139544311555875029),(1224,1139544311555596466),(1226,74962256325246109491724454),(1230,29319845686869884500394006),(1231,1950157048700657686),(1232,139104530219189),(1234,106115221414045),(1235,12618036865563303231567),(1236,1099011914909532372),(1237,8302034753246746378385),(1240,136902151168176),(1241,1121521666105204940),(1243,139104932823221),(1244,100616455241875),(1246,8966144558197707735208),(1247,10551785325185745502233),(1251,819742003734659211),(1252,12416622762),(1253,1139542660073562272),(1254,1445686270402904102),(1255,8191286701821508403345),(1256,121510397894802),(1258,10551929453568162258958),(1259,136902151168160),(1260,1026942225639629000),(1261,1950160347168391206),(1263,1022413884181561479),(1266,15973671119),(1267,9335169527061635563692),(1268,8966081491310451245194),(1269,10588976097642378879001),(1272,133600998670470),(1274,16926990841650492131713038),(1275,139104530170037),(1278,8191327264457945694343),(1279,1490998),(1280,819690869933482001),(1281,1116992769119412278),(1282,94018647244934),(1283,1026944424931295389),(1287,8781695141208057569449),(1288,106114483224721),(1289,16308715667),(1290,16912924726),(1291,139102986313901),(1292,1392787),(1293,117659959222411),(1299,16175055023),(1300,71939498851661743459262606),(1301,71939609680754869359984774),(1305,1139544861177446556),(1306,15369437304),(1308,13873054991866326212696),(1309,8486511180284925698087),(1310,139102986543277),(1311,1035947225669755014),(1312,1139547611231699127),(1313,9187564047075276095689),(1314,927828394320977935),(1315,16913006656),(1316,16913121358),(1319,12617969311018801094687),(1320,131957301805227),(1321,26296202859679909463449614),(1322,7600923336362504347663),(1324,68915892971992665942253714),(1325,71939498793112749145948328),(1326,130853696299181),(1327,9003105604190109843602),(1328,1139544862183743626),(1330,11745468570),(1332,136345952141401),(1334,72846562326920966499369136),(1335,36574175471427282584936465),(1338,23878056036510077672480790),(1340,122056529404043),(1341,16175194339),(1342,1139542659536691372),(1344,100949106403997718168330257),(1345,1116998822675218605),(1346,8781442908838773792903),(1348,100951135518820380163948558),(1349,1071953480082710663),(1353,13577348635934797389872),(1356,14966972446),(1357,1294366),(1359,16711983320),(1361,1085492868750647441),(1363,71939609680742224103784590),(1364,1117024664621260968),(1367,68915892990007614341767314),(1368,106115221545133),(1369,76472675432724834878128272),(1371,10551893420373096783894),(1372,7121276478999942758446),(1373,255044967790932805512935505942),(1374,15503966383),(1375,819741997224173585),(1376,68917073752784360993030304),(1377,12987016787981637378080),(1379,8265069165717538734161),(1381,711654513434615946),(1382,1121528811319910573),(1384,11946803372),(1387,139104395952301),(1391,15906259117),(1392,8966153548904489427118),(1393,124806650757288),(1394,1026921332368310440),(1397,106115221545129),(1398,136902151102633),(1399,1117010367546597430),(1400,13872496542763753201720),(1401,15101190319),(1402,123615100178952994481725446),(1405,13023946315373113827416),(1406,133603012305031),(1407,139104328556725),(1408,1139547061408858292),(1410,8560311685525890449543),(1411,8154186046991450128522),(1412,828762948696760467),(1414,8855148803289835233310),(1415,1076490618572988554),(1417,98967590600810),(1418,1026919682631098536),(1420,8486430115490425069607),(1424,1026919683033759912),(1425,125356406571176),(1426,1139547611231748280),(1427,1008919573410086987),(1428,100953791849970842697588750),(1429,123708011569297),(1430,8781483445633936646314),(1433,1076485117055426698),(1434,8781442908838773768327),(1435,7895918079570966880271),(1436,122056529404061),(1438,963856642323038294),(1439,963857187447775265),(1440,14362320982),(1441,1013428677307007121),(1442,963875879145185297),(1443,963817603619627037),(1444,1094498968627724434),(1445,1035927981732978822),(1446,1071953480082833423),(1447,963817601472126993),(1449,963849491604750369),(1451,139102986379445),(1453,139104530170069),(1454,76472970819354883301900448),(1455,1292559484488859662),(1456,9335174031210213474461),(1458,8892380107599735521449),(1459,75264044999740254395662496),(1461,86441406191725022686732313),(1462,121507981566109),(1463,1071984270166507591),(1464,8781582520977380917383),(1466,5756032719373581115408),(1467,1080977169931051089),(1469,9335174031210079502548),(1472,139104060104885),(1475,1687630),(1477,8412544060560386654376),(1480,711654513434574991),(1483,1966192),(1485,16617317571321613030285861654378921990),(1487,526966789557813288),(1488,8892402629997260775591),(1489,963870381855465495),(1493,86871888846983),(1495,9335079442970366541992),(1497,101167352135826),(1498,97867139350674),(1499,1022417731935420554),(1501,113643491624268673533354039),(1502,9150512902143969075257),(1503,1396214294466838550),(1504,1396209346664513558),(1506,1026919682966642856),(1510,2031736),(1512,1884262),(1517,1139544312495120556),(1519,9335174031759701098680),(1521,105559626096671),(1523,101716973576349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b32009c41b052d 0x1e743cf8677027a 0x24ea018c7870d66 0x19e2a38a3307a2) (w 0x4e2b780030026 0x19a047cae30929 0x15bc001801308b6 0x2eac06f88d08027)) (q (w 0x19e22d816d1082 0x8442318bab01bd 0x28cc38183cd0e1a 0x286417380670e9e) (w 0xaf4403884305a2 0x26cc434856d1212 0xcbc2c3886706a6 0x15bc00185470026))) (q (q (w 0x1364249825e8027 0x151c43389b30ada 0x19e433897108ae 0x201c42188ed05a1) (w 0x15b426f8067057a 0x25c44d98b6109ca 0x4c22b895510ce 0xe2b780030a8e)) (q (w 0x240c49e87b11409 0x240425188410832 0x23941d5401384de 0x156425c852d130e) (w 0x12742498a7b0832 0x24b42b7844f0026 0x2bf2009c0030b26 0x64c033c1f111ca)))) (q (q (q (w 0x9bc481893d009a 0x2762c98a2714f6 0x64c057c93f1205 0x3c6001889d01d3) (w 0x3c428481b901d1 0xc04e859304da 0x4e00180130322 0x41204ec26d12e5)) (q (w 0x2bc4f8809d01aa 0xd4c231889d1702 0x276496845b08b2 0x9bc48180af0209) (w 0x4c231809d0926 0x19a009c0030ade 0x22d449e80af0372 0x4e001826d0026))) (q (q (w 0x19e00980510005 0x124c25d842707f1 0x34c06a826f1372 0x9b4519874f176a) (w 0xd14325409d925a 0x118c04e8b6d03e6 0x15bc009806708b6 0x62a009c00304da)) (q (w 0xecc520889d015e 0x290424985471272 0xe2b780030026 0xa8c0dc80d5030d) (w 0x19e42889568027 0x1b0a04ec61d07bd 0xa2069c05704b6 0x12741ca4037806e))))) (q (q (q (q (w 0x3a6037885481ab 0x15cc2a481d71379 0x290c26f82010ada 0x21044718a9f0d3a) (w 0x26a424e8a7b01aa 0x3562a3844b089e 0x2a7c2b684df1081 0x3562a380d50836)) (q (w 0x1d7c3918a530d8d 0x1b4c529872e81e3 0x6a41cc41118ef6 0x50600f81c4827f) (w 0x56615f82bd14b5 0x60619e8b290ef9 0x19ca0c8cb750ce9 0x17c08f4193966e))) (q (q (w 0x14e029810e834b 0x43e20684110c15 0x122a0dcc83108e1 0x3744fe41c18df2) (w 0x2d7c08f41c588c2 0x4c20f3c05d03c3 0x46a0b1c0fb02c6 0x27e06180eb013e)) (q (w 0x242046c08d0219 0xdf40dc409188a6 0x15142f482628187 0x17042d28798821b) (w 0xbbc14381188373 0x6220f9c9191272 0xdc2108c3eb00f6 0x10944a742338692)))) (q (q (q (w 0x13e02783688473 0xa3a127c10108cd 0x1ee212cc30110be 0xac4321425b860a) (w 0x5ac1cb848884bf 0x114c0b8848684df 0x5ac39d8b5c84eb 0xafe4aa8792852f)) (q (w 0x25a2176c8671645 0x8f452e42f389fe 0x514425431f8a02 0x117c14b4331818a) (w 0xd0e0a286bc8667 0x144a1a4cbbd0e79 0xc64553434b846e 0x88a18cc591132a))) (q (q (w 0x245a1a7c5911452 0x11743b74355828a 0xd7622e8b8686b7 0xdc61368b0913d1) (w 0x2baa0c0c18106bd 0x22417143b9856e 0x67c044cab10772 0xe4c27f85228773)) (q (w 0xef65a087848727 0x1a3a1e5c5790f09 0x23bc37743d7829e 0xfae09c8a1111ae) (w 0xcd441680730125 0x1f3c420810100b2 0xa5c2c482cf14f2 0xa043bc83bd0b0e)))))) (q (q (q (q (q (w 0x4e422f82e5050e 0x59c07d808c80b3 0xb9414282e700b2 0x2441e540598272) (w 0x482046c7750ef2 0xd74037820b1022 0x3bc4e481e5011a 0x34c09d86af114a)) (q (w 0x1c3c11380590d92 0xb9434782e7048a 0x1b2202cc3eb0272 0x54c0a386af17ce) (w 0xb9434780590eee 0x94417340598272 0x4e450880590dde 0x1645a3873e80b3))) (q (q (w 0x1cc2d9882c811b 0x117c0b388e102c6 0x1cfc59f808d0d5e 0x3ec59f407380b2) (w 0x1abc02c873f00e6 0x16439f88a7011a 0x1645a9877680b3 0x3ec47b816680e7)) (q (w 0x275c028408d88be 0x50c04686c88123 0x53c357813900e6 0x23602c86730d1e) (w 0x242049cb4f0d91 0xe6c36440918272 0x2f140a781430d5e 0x19cc3bc82bd0d1e)))) (q (q (q (w 0xb9c17281d700b2 0x24447a41638272 0x3920b1c1630272 0x2cf43648131017a) (w 0xf5c34786af0286 0x164339813902c6 0x24a046c091011a 0x164339808d08be)) (q (w 0x1643398b4500e6 0x135c27e852480b3 0xb7c286847080e7 0x1f8c2fc86270ac6) (w 0x25f2046c5c10b7e 0x175a048c1eb0476 0x24e117880d00de 0x236405ec0b50769))) (q (q (w 0x87a072c2cf0a7a 0x22220a0c2210282 0x13c42c3416381a6 0x66c2a883aa82cf) (w 0x8860e7863a843f 0x9164e4865f1149 0xa1619782c71001 0x162429c86bf13a1)) (q (w 0x9a415ec54d052f 0x1afc1348a5e866b 0x14f428783b48737 0x2f21ebc2cf0797) (w 0x66c56840bd879a 0x2e8c09043cd84d2 0x22ec39743eb8d96 0x194c49243fd8e6e))))) (q (q (q (q (w 0xddc305440b8bf2 0x75c5e2437786f6 0x11c21bdc2e705ca 0x9f4456440d880a) (w 0x3ac0e6801503f2 0x47c07682df013e 0x58e12f8162802b 0xdb41b7832913b1)) (q (w 0x1c6c283876c84fb 0x1b5c33e805d00be 0x279a194c16d02ea 0x5416e436d95fe) (w 0x103e1d4897a802b 0x2462208c7d305b9 0x261c0dd85570926 0x1a1c3a0441783de))) (q (q (w 0x10c65f18742884b 0x2c32104c22f0411 0x16ac401820b023e 0x1994157867e88cf) (w 0xbe0e6802e88d7 0x2cb20e6c2b30771 0x1644558823b03d6 0xe9e1d383a28773)) (q (w 0x5944d288a506f5 0x22da239c0fb05a2 0x2cc5c8448b8556 0xb94140837a8167) (w 0xaa40a289f48923 0xaa414d8726892b 0x1fac2fc82df054a 0x79400f822d0416)))) (q (q (q (w 0xb3443b81e90256 0x214a0f4c05b059e 0xaa4148429b90ae 0x1060a480408937) (w 0x8b402e8845113d 0x8f611e863e8953 0x3a2255c26d0f25 0x1a5a074c305028e)) (q (w 0x12d6369879b028e 0x1a5a218c1450861 0x1b4c3bd879b0b8e 0x5c45b344d38f1a) (w 0x28f226aca07123e 0x3fc02944df889e 0x14e09c83b7102a 0x13965bb8ac70f3d))) (q (q (w 0x2e2a063c0c70eed 0x2e2a0e6c1cd035a 0x156c51a81cd04ca 0x6d40e142658572) (w 0x28d443681cd04ca 0xae4255832d0ab6 0x1bdc01f86e08387 0x259c14f88730b66)) (q (w 0xa7443681cd0956 0x24040ab41cd8956 0x664436819f093a 0x128c25085870f66) (w 0x1c120abc4ab039a 0x67425089010b0e 0xadc159849d0946 0xee4590419f82ae))))))) (q (q (q (q (q (q (w 0x2ae20e6c2b70566 0xadc1598483007e 0x49c05b87a48773 0xb3415982cf06f6) (w 0x120e0ab84ab033e 0x16c1fc80c701ed 0x9ac48881a30976 0xd405a850f11f2)) (q (w 0x2b2c0bb8bab084e 0x2db43a78459176a 0x161c580858b0a96 0x7ec0ff81e510e6) (w 0x49c36686930272 0xadc15982cf06f6 0x67c0e683b9059a 0x120c0e181570956))) (q (q (w 0xb341bd8127016e 0x12ac159819f059e 0x67c0e6863302ae 0xa05ac4ab02ae) (w 0x184a05bc59113ca 0x2c52063c79d067a 0xf7a0abc1d3114a 0x70e202819f8192)) (q (w 0x141c57980b50b25 0x9ae1f68a3e839b 0x1bb219ec5471085 0xee615c8ab1043e) (w 0x64e02e84690325 0x7340288aed0771 0x2b8406d41cd816a 0xae44d8876311fa)))) (q (q (q (w 0x18cc05a8051007e 0xf3c31940db839a 0xae444b808901b6 0x22206dc0b500a2) (w 0xd7402882b9112e 0xd74028408981b6 0x12ac19640db81b6 0x12ac4368ad0839b)) (q (w 0x22606d82b90112 0x22419784ff1491 0x164c23d80b481b7 0x275c15c85c501b6) (w 0x36e0448acd039a 0x2b3406d83d304c9 0x14406dc089039a 0xa7c2d98bb2839b))) (q (q (w 0x1bb457282b304cb 0xace05a845d0ece 0x7360e6835b0169 0x94c1a2889112a1) (w 0x7fc29142b98b22 0x1f54126847d127a 0x164405a82b90566 0x1440e6826d0112)) (q (w 0x13fc5c3408981b6 0x9447c40b58b26 0x7c2d840db804e 0x736571886e803f) (w 0xa52126c9311279 0x240c28782ef0972 0x9b400385b30546 0xa8c3688592852b))))) (q (q (q (q (w 0x15a416442b384da 0x6fc284833b038a 0xa8c0e98593052a 0x9b414f8537050e) (w 0x7140578184838b 0x164c14a80b50112 0x61613682b30546 0xa8c0c282191279)) (q (w 0xba20c2c59304da 0xbbc07241c58a06 0x93406e859304da 0x712072c185015e) (w 0x71606e829504da 0x8bc0a287df06a9 0x1cf4363868d0ebe 0x39431981c50eda))) (q (q (w 0x2bf406e80d7054a 0x240c05780ef049a 0x22405a8593030a 0x3963f3880c816b) (w 0x29b20c2c19b04e5 0x100c3fa41c596ca 0x29440c284fa8433 0x9ce4e6880c830b)) (q (w 0xb7214ac4ab0539 0xa5214ec0eb0212 0x258a0d9c1b30576 0xd9a14ac237120a) (w 0xe6c2c442b389fe 0x124c0c5889d0ade 0x2bc14389010d7e 0x105c14f42b98f26)))) (q (q (q (w 0x24f456882b905d3 0xf7215cc19b0f26 0x7ca196c77d0c2e 0x1b5400f8145081e) (w 0x344126877d0c2e 0x23e400987c10d32 0xadc0d682bb0e96 0x1eac0f582e91626)) (q (w 0x3bc49e80af0572 0x15ba009c7931206 0x7ce3c982c912aa 0xfc1bd85530f39) (w 0x1eac2d980d103e6 0x1e4c49e80af1206 0x1bc09c8822807f 0x2260f2808906f6))) (q (q (w 0x1ef403783930ed5 0x1ef2068c209041e 0x1bc406876b0726 0x3443f588250bf2) (w 0x1a62068c4a90cf6 0xa9406881f3828a 0x3bc3d580890e96 0x2bc46581e51206)) (q (w 0x7fc01f88f90346 0x18cc5688195127a 0x3463c982b90026 0x2d2423180510591) (w 0x61c4aa81bf0926 0x34436a81010ade 0x240c15c803f11f2 0x7fc0ca8633015e)))))) (q (q (q (q (q (w 0x1e4c49e801315a2 0x2bf4126829e8027 0x4e3c980af0026 0x104201fc0af0499) (w 0x3463658741084a 0x13ea0dfc93d0f25 0x221c2c6851b1552 0x7c4249839b13be)) (q (w 0x66c2a68991056a 0x36c0028265032e 0x46206dc793003e 0x65e10a81d7039a) (w 0x7c40cb89df1691 0x1c00282650532 0x15bc06d8793003e 0x162a00fc1bf01ba))) (q (q (w 0x7fc472837b160e 0x14132801f033a 0x15bc06d80d7000e 0x201a00fc1bf01ba) (w 0x6cc4aa80d78942 0x1e4c2b780db003e 0x1e4c48180dd037e 0x36e0e68b14803f)) (q (w 0x7e3c9801f007d 0xfe4d0887b0591 0x7fc0cd89550591 0x15bc49e804d03e2) (w 0x240c13288f903a6 0x264206ec793003e 0x7ac0dd80db0926 0x1e4c00f88f903a6)))) (q (q (q (w 0x3740cbc56f04ca 0x66c0448793127a 0x1340cb81f10c66 0x15fc365878b127a) (w 0x3bc47c81a30026 0x4e3c9801f1206 0x21ec2318051007d 0x40c0808bb71692)) (q (w 0x240c0e9856f0026 0x1e4c132801f11f2 0x7e05287c88027 0x19ac4ae81f30da9) (w 0x5441c1403f8e96 0x2263a086b100a3 0x257436581450705 0xfc2bf87410112))) (q (q (w 0xdec12389ca807f 0x219c167804d1196 0xfc052c2cd05ce 0x15d201fc56f0272) (w 0x151c29a40dd882a 0x65e28083cc828b 0x1cea0d9c0b71155 0x141450741bb88be)) (q (w 0x38624e80e0837f 0x8ca0a5c14b0d81 0x117c13741cd8a0e 0x83e22d8ac083e7) (w 0x91210ac4990441 0x45c0c942218336 0x8ce0a385c68327 0xf5a019c2f70065))))) (q (q (q (q (w 0xbdc1d342458a76 0x9961c08294849b 0x134a137c1510539 0x941354295896a) (w 0xa660a4868484d7 0x932019c39f0065 0x524132424d85f2 0xf745cf856084cb)) (q (w 0x239c29f8538853b 0x1e4c19686990752 0x1f2a14fc7c107b2 0x139a15ac7c10aee) (w 0x2ccc2c942b785ea 0xbbc5a442b990f6 0x15340ec80da8577 0xea418085390052))) (q (q (w 0x19ba0ecc8530386 0x91c12483d5103e 0x11c45cb843506fe 0x18043138ac308da) (w 0x89c0ec861f10ae 0x6f4112822303d6 0x2e1c249818b080a 0x27fc0968b490966)) (q (w 0x4c22f8465025e 0xe0c081856f007e 0xf6416781010576 0x284086412d8f26) (w 0x3ac147827b0792 0x102406482af1166 0x194c30f85f30b76 0x76c06d40a190ae)))) (q (q (q (w 0x6f4261854d0446 0x443da853900fa 0x26f2086c56f0f26 0x14e44ef81db0a9a) (w 0x6f426284c300fa 0x15fc3c5878d10ee 0x15ec5c38305021a 0xf7c1ee83010752)) (q (w 0xae45e684090142 0x160401f852903d6 0x40415d81030ade 0x27fc064879307b2) (w 0x15fc008410d8026 0x4b408682cc825f 0x26a086c2cf0706 0xac259839502d6))) (q (q (w 0x3b44838b970cf6 0x20bc2a589651172 0x196c29c86010b76 0xea421481290cba) (w 0x28419682e3053e 0x2f341638409055e 0x7c40fe81ff12aa 0x15fc3d582cd1196)) (q (w 0x160401f87930a52 0x43431983d90ade 0xe0c00989ff0192 0xe5404a409b8206) (w 0x2e5c33a802b0f0e 0x22e4076826f120e 0x18042dd882f12ca 0x152c2b0865d0cb6)))))))) (q (q (q (q (q (q (q (w 0xea40f485390a7e 0x28417183dd0252 0x2f341638409055e 0x7c40fe81ff12aa) (w 0xfc3c985291196 0x32408686330b02 0x40c1c1801313fe 0x15bc4ae86b10f16)) (q (w 0xae16782cd0136 0x26e080812f10ed 0x165a080c4db0925 0x4b60d4810d8992) (w 0x1e4c197833d05cd 0x296052856e825f 0x12cc0dec4031039 0x76621a8479179a))) (q (q (w 0x76455e82c715a1 0xfc00982e3054a 0x124c2a3853f014a 0x15bc3c983d9052e) (w 0x232c5998212814b 0x2cac12741d983f6 0x841b2818f010a 0x77c2c9834f0986)) (q (w 0x35c5878ad103a6 0xb8c052858b03fe 0x219c015849303b2 0x153416682cf009a) (w 0x15bc3c983d9052e 0xa5c2a582cf0796 0x2963c9856f07b2 0xbfc2c4835312a9)))) (q (q (q (w 0xb3a0ecc54709b2 0x151c1ec8589017a 0x7a65e687930ade 0x1e4c0f4882b1799) (w 0x4c12f41e98ade 0xc9413b821483fb 0x17e42af856105ba 0x5f4114822f0fc6)) (q (w 0x222452985c10b7e 0x33c0378ab70732 0xdf432287f08427 0x9be2538308849f) (w 0x9be13780a907c1 0xb5401d8019014d 0x27544a687990c8e 0x180440185f305ba))) (q (q (w 0x98c000826e8033 0x181c32785e30786 0xb5c0c685a30b36 0xb7416f81c904ee) (w 0x16942fc87990c8e 0xaac06785c10b7e 0x9be0e4829c814f 0xb7416f840705ae)) (q (w 0x187c32e85f9014e 0x6437e871f0b7e 0x33c15580f50e02 0x7e40e482d884f7) (w 0xb740fcc2df04ee 0x1c7c4a685bf0bf2 0x1f8413bc0cf0dfa 0x1e4c294827b053f))))) (q (q (q (q (w 0xaac2b78581007e 0x294094801313fe 0x1bec0158a9b03d2 0x9ee2bf875d0f52) (w 0x15bc2c0803f053d 0x7a405281290556 0x4c4ff802b1536 0x15fc3d486fb0573)) (q (w 0xce41d784328577 0x179431782630876 0x7242e6818d053a 0xb7416f82d505ae) (w 0x187c310865d0bf2 0x6437e871f0b7e 0x9ec15d80f50e02 0x15fc37d87a90eba))) (q (q (w 0xaac01f87930a52 0x33c0f480a50252 0x4c4ff802b1536 0xc1410981aa81eb) (w 0x98c00080a907c2 0x17942ea84010a8a 0x17342e4829d0c9e 0x17e416f81c90b46)) (q (w 0x253416a82d70b7e 0x33c06886fd0e3e 0x187c08387890de2 0xaac3ac80190cba) (w 0xfc3c985290fc2 0x4c4ff856f0b02 0x2a6c0f480a50252 0xfc14f80f50056)))) (q (q (q (w 0x4a4155856f0b02 0xac54d81e9014a 0x1e24378801313fe 0x1bc415c418d81ea) (w 0xb7a109c0f50f12 0x29c2fc840704de 0x1c7c4a682d70b7e 0x19743f080d10dfa)) (q (w 0x84c08380190c3e 0x1bc43ac8789031a 0xaac54d80cf01ea 0x2940f489ff0252) (w 0x1e4c29480130056 0xae2b78581007e 0x203425988bd0c65 0xbc41e2821508da))) (q (q (w 0x193c2498545094a 0x73c29f85a30a6e 0x189c32985630ac2 0x204c2b785810a52) (w 0xfc16f87930056 0x14f41d98bb4814b 0x81c0d584a50926 0x17242ce85d5051a)) (q (w 0x1e4c01588130a52 0x243c18f800e814f 0x124c0c189910afe 0x15bc29484a5099a) (w 0x36a007c1c70f26 0xc1668a5d13ee 0x1e4c01588130ade 0x3c5e883110a0a)))))) (q (q (q (q (q (w 0x18cc13185e50c06 0x72411a822b1036 0x33402d80a7038e 0x46c08e80c10196) (w 0x2942df85eb0c6a 0xb7c16a82d7044e 0x21c401f852905ba 0x41c3c9802b1026)) (q (w 0x1d645cd400f822e 0x12cc23689370872 0x1bc31986bb10d6 0x124c1888b8700ca) (w 0x33402d853f0a6e 0x4742b080c10196 0x16fc3f1882f0236 0x3c2fc85fb0bfe))) (q (q (w 0xac4098871007e 0x15fc3c4400f8f26 0x4c4ff800f0f52 0x203400081aa801f) (w 0x172410a859d0baa 0xc940e782d505ae 0xa3c16e82df0932 0x1f8c2d285f90abe)) (q (w 0x46c38f85c10b7e 0x1961138b4c8003 0x129400080c50705 0x14e429e853f0926) (w 0x27fc3c9803f0a52 0x2ed2000c00f0026 0x1342007c117020e 0x29627f8389119e)))) (q (q (q (w 0x204c00083b3001d 0x1bc2000c7930056 0x600086fb0afe 0x3e16d855b03f9) (w 0x29e25981f303ed 0x14fc296894b0ac1 0x20342fd87e30b12 0x140c25b86330006)) (q (w 0x25bc5cb8593157a 0x32e3c984630926 0x204c007856f007e 0x198c05340cd8056) (w 0xc11b858b09e2 0x226c1c582df170e 0x197432c86330c02 0x1e4c264855f01ca))) (q (q (w 0x162c27b8ad0814f 0x289c05280030ade 0xfc06c80a7172e 0x1e4c438856f0762) (w 0x204c231800f0ab6 0x2965e88a9b0056 0x3460c3809b05a5 0x29654d80a512a6)) (q (w 0x4dc0d183f10981 0xb4c0f280490412 0xffc38580d10206 0x17ec3f587e30ac2) (w 0x39440684c70bf2 0x25bc55e8b970c66 0x14f429f83b3014a 0x2a6c23180cd0a6e))))) (q (q (q (q (w 0xac409803f0002 0x1ac2000c00f0f26 0x2574024c6b50afe 0x1e4c43f853c814b) (w 0x4407f82ce819b 0xac40980cd0766 0x111c0f840cd8f26 0x36607987f081a3)) (q (w 0x2a1206dc50713c9 0x2e5c33d85010486 0x52a072c37d06fe 0x39406c40f38856) (w 0x36606d8b870afe 0x2944132891f0cf5 0x12cc441845b172e 0x2406d8b8701b2))) (q (q (w 0x1624278853f0a9a 0xfc06881eb0b16 0x1e4c015881310e2 0x334002856f001e) (w 0x29454d80490afe 0x46a004c2cd0002 0x3142098b97011a 0x12cc1a083830566)) (q (w 0x114c22b80b70626 0x33400280090006 0x15bc1d8803f0afe 0x1e4c015881310e2) (w 0x2a6c00989ff001e 0x260008049014a 0x16942fc81f9051d 0x46c38f85c10b7e)))) (q (q (q (w 0x1e241c180c50686 0x27fc54d80090de2 0xfc0078001014a 0x6009856f0b02) (w 0xe0c25989eb137d 0xc2c58b0f10d6 0x14e4249853f125e 0x1ac456583b30a1e)) (q (w 0x21dc41d86f31536 0x27fc3c9802b1026 0xb34167804d0026 0x237c5cb40098ade) (w 0x1fc41bf8385170e 0x5a4259867514d2 0x14fc2a6837b02da 0x1e4c231859314c2))) (q (q (w 0x22bc259400f8ab6 0x164453080ad0a7e 0x2dc32288ae811b 0x23443585930966) (w 0x31408d85c10fc6 0xabc0078a9b1756 0x2402687930706 0xac4098871007e)) (q (w 0xb3400989ff0f26 0x15bc0008129059e 0x2c3c43584b28013 0xc3f1858b115e) (w 0x46c29f892f0b82 0x143c06285390926 0x4454d83b30b66 0xac409803f0136))))))) (q (q (q (q (q (q (w 0x13400989ff0f26 0xe0c2b782cd059e 0x1472007c0090afe 0x5cc33d84b30826) (w 0x4654d8bab02de 0x19ec5cb88c700d9 0x5b40b48a270966 0x2c140df801108c6)) (q (w 0x36c1718b8703be 0x35c56881af047e 0xabc167803f03fe 0x27fc004857f0706) (w 0x4a4166837b001e 0xac40988710002 0x21b2004c7930026 0x1534004400f858e))) (q (q (w 0x36c00185890b16 0x1e4c094800f15a2 0x4c01588130ade 0x28ca000c0010ab6) (w 0x26cc20d83d508ae 0x151c24981d91102 0xec40008bcd10f6 0xac40988710ade)) (q (w 0xe0a000c7e10f26 0x289c27d40098552 0x5cc243400f9562 0x1ebc00185848023) (w 0x1dd201fc4a30942 0x1360c0836109c2 0x1e4c009c26d0025 0x1e442e8878c80db)))) (q (q (q (w 0x1a4a046c7750cea 0x25f204dc7810db2 0x7bc2c885d31696 0x4e447a81a0814b) (w 0x3464c7856e819b 0x18fc26b8ba1097d 0x35e2c88ad709ea 0x27fc1578413049d)) (q (w 0xe0c5e68b97170e 0x9b405b846101b3 0x262406b82fe81cb 0x127c06880b701ca) (w 0x15bc231826d019a 0x14d42b283f8819b 0xf8c298857081af 0x28ac04882c101ae))) (q (q (w 0xfa431f8591097a 0x9c413680df093e 0x5142b740d788c6 0x33606680d707de) (w 0x35e0df81db0361 0x2443a182a900d5 0xd8c593879c80d7 0x18cc515806f0602)) (q (w 0x16fc41985f900d6 0x222c04d811b0b86 0x164431f800d03da 0x1bdc2308763093e) (w 0x1ca434980c504e2 0x118c06686cd04da 0x23d4029400d88b6 0x118c3198ab70272))))) (q (q (q (q (w 0x35a029c0b708b6 0x17c42d4805303de 0xfa43d182af051e 0x1a4c05f80c5001a) (w 0x1b343b187290dee 0x116c2318461019a 0x9c4136826101a2 0xbec3fb8430801b)) (q (w 0x3143518ab70d66 0x1d0a029c6cd0d26 0xa94154822705c6 0x16942ed828b041a) (w 0x31402985c10b86 0x1d8c394869300de 0x2ada029c6cd0f0e 0x3140a3826110ba))) (q (q (w 0x3bc02a811280d7 0x1a8c08d8a450d5a 0x2efc2f885a9104e 0x1184062806b0ec2) (w 0x13140d180b708c6 0x9b44ff81470b22 0x9c406880bf0706 0x127c0db863f00a6)) (q (w 0x164418a84c50346 0x9b400688cd0c66 0x1184231845b04c2 0x162a006c4631536) (w 0x20d42b7805395be 0xfbc25e84c503aa 0x2dc2c8800d0a7a 0x9c429e400d893e)))) (q (q (q (w 0x2c042406b8766 0x2ac2a04085800e 0x2e43a8409b817e 0x15bc05b83d48157) (w 0x1a2c52a89f48173 0x2dc2c440bf8e42 0xcc02140cd8ade 0xce0ca84f505fe)) (q (w 0x1b5c33482af14dd 0x1b4c36186db0d06 0x250457840438d9a 0x3963f887d70fb2) (w 0x1a7c33f80f312ed 0x39602180e50f2a 0x3943e287dd0fe1 0x1d8a072cb77007a))) (q (q (w 0x31e3668787018e 0x33606685310001 0x13d455183270749 0x162a079c5210a4a) (w 0xc9c17f80f586a2 0xc6c17a84fa81ff 0x2b1c063411d800a 0xb4407780e50f3e)) (q (w 0x4e407f8095148a 0x3406880b708b6 0x14d429f89190172 0x164408c8633054a) (w 0x1184294856f007e 0xb9c16140c788c6 0x4641ab81f1018e 0x205c187802105fe)))))) (q (q (q (q (q (w 0x116c2c880f3023a 0x14a401f800d01a2 0x246429e80b908c2 0x1ca2063c56f09e2) (w 0x10c52280e5123a 0x3040778acb02de 0x7c416840e58272 0x118422d846301ca)) (q (w 0x18cc27882a5001a 0x39605c82c311ea 0x291454d891d13fd 0x4e407285251546) (w 0x2a2c161863311ea 0xfc06884630b22 0x14f413084610a52 0xa9405c89190a7e))) (q (q (w 0xfe406085350ade 0x1ac23180df018e 0x271c06383f91232 0x7742c580c707f2) (w 0x118c0eb81d303be 0x654035856f016e 0x13ea063c0cd1232 0xb445658033056e)) (q (w 0x78c2c5819503e2 0x116c2c882e30446 0x14a42b7803f016e 0x31c00680b908c2) (w 0x14068809b07e6 0x37c00d801d0046 0x118c03580cd1232 0x4e406c84b28067)))) (q (q (q (w 0xd5c12e809701cb 0x125c19b82ff09a2 0xfc068845b0b22 0x3405c84610a52) (w 0x3fe05b856f0b16 0x291444780d91475 0x94c12881390086 0x2dc22d80ff11ea)) (q (w 0x2e40ca84610ade 0x741f980c1001a 0x1ac48c80df0036 0x18cc01981db044e) (w 0xc200dc463019a 0xf4559803181b2 0x90412f82fb02f6 0xcc00d834f0486))) (q (q (w 0x26c06f8023003a 0x34405b845b08c6 0x1184294856f007e 0x33448c819500d6) (w 0xc200dc00d0172 0xb2c17d803d0226 0x8459a82250482 0x13ec40b8357004e)) (q (w 0x162c2c88195023a 0x138c079401d84be 0x8e27a824305fe 0x162c0118aaf0039) (w 0x2dc22d84630b22 0x1184294856f007e 0x2e448c853d00d6 0x6c1fc80c7001a))))) (q (q (q (q (w 0x6e068809b019a 0x2e1a00ec0bf0d89 0x2a6c011c9f500de 0x97c1c181a113fe) (w 0x94c07240318966 0x18cc01888f505c6 0x116c23184610036 0x14f4130856f016e)) (q (w 0x33406380b91232 0x4145d580a48037 0x13ec12188988067 0x116c2c8842705ea) (w 0x6c0ca80b901a2 0x10e05b856f0b16 0x6542c8889909f5 0xbd405b856f0b16))) (q (q (w 0x116c05c80d1084e 0x65427d406b8036 0x26c12980308137 0x18cc21382f500d6) (w 0x2464130858b0086 0x118c00d83e30a7a 0x15bc06880b708b6 0xb3200dc0b908c2)) (q (w 0x285c31f4043978a 0xb8c01840438086 0x98413682c50c66 0x502018c0430002) (w 0x7ac136858b0402 0x6c0188b2300a6 0x342b7803f0172 0x118c23085910a52)))) (q (q (q (w 0x2a12006c0b708b6 0x147a00dc2410b22 0xc62c8852303b6 0x2b4201fc2ab049d) (w 0x14bc568404384c2 0x14bc2c4406b8b12 0x2dc2b7809b8002 0x2dc04d40a5801a)) (q (w 0x9a4000400d801a 0x8f2052c0a50137 0x16242b740b78486 0x141c3f287168173) (w 0x1e9c3a382af02a2 0x22c0258199033a 0x11fc46e80dd0706 0x27fc1ff841b07ca))) (q (q (w 0x114c024844f172e 0x224c5e840bf8ade 0x72a063c1a30352 0x4e404481551686) (w 0x2f32044c1290092 0x9cc24582a50ae2 0x984094822f0112 0x2cc02740898002)) (q (w 0x1894168830b02da 0x219c5288841070e 0x2fc06380890b0e 0xc05285310a66) (w 0x9a4229844f0896 0x2e5c00989ff0002 0x22631183f48027 0x15bc32986451165))))))))) (q (q (q (q (q (q (q (q (w 0x1e4c000826d13fe 0x429880b8817f 0x29c33c40b98f26 0x2e5c55e80e7046e) (w 0x162c16f84f50e12 0x14fc2b0865d0c02 0x4a406580b90a6a 0x2a6c0f9816d10d6)) (q (w 0x17ac14780c1018a 0x341308139017e 0xabc20a83ff04d2 0x413689ff0706) (w 0x106420d8bcd0f26 0x1222053c8dd0ade 0x106446e80a701ea 0x42b78269001a))) (q (q (w 0x13fc00940a78f26 0x22418586330096 0x112c42080db070e 0x9a40068003089e) (w 0x29c2b787930002 0x15bc2c580139032 0xc9c34a82fe8097 0x9a4006848507ea)) (q (w 0x121402583510172 0x15bc00680a70026 0x20643c9800104d2 0x12e4a188a08027) (w 0x22bc1c140898352 0x9b44ff85eb0ca6 0x124c29a853f014f 0xcac4408bcd061a)))) (q (q (q (w 0x9a42b7800d07ea 0x4c25987930002 0xb8c28b85088173 0xaac0948593001e) (w 0x413689ff054a 0x31c319400f8f26 0x413689ff0a12 0x12b45e840cb8f26)) (q (w 0x31c14985ef0c72 0x9844a480db0c66 0xfdc060826d13fe 0x15bc00683f50602) (w 0x3363c9800104d2 0xf545e680a70001 0x15bc2c4853f0f26 0xa3c1578382814f))) (q (q (w 0x14c41fb80c1014e 0x9841ea8589179a 0x27fc134856f001a 0x12cc3c9800104da) (w 0x2ce454d40a78026 0x4a409c801f029a 0x124c2998920803f 0x376108822481a3)) (q (w 0x205c04083130399 0x3413880dd03de 0x1e4c00082690ade 0x1e4c06d800281bf) (w 0x15bc006859281b7 0x1e4c072c00104d2 0xbfc1a9858681cf 0xfdc1fd85310616))))) (q (q (q (q (w 0x3413082930182 0x206413689ff04d2 0x29c00180d1131e 0x3ce3c9856f0002) (w 0x255429880cd1799 0x34417a83530b0e 0x13fc5cb85030002 0x15bc3c980a70006)) (q (w 0x46c528880a819b 0x14c454d80c10b0e 0xc2c05c847307f6 0x3406682ff08b2) (w 0x263c009881904d2 0x13fc2b7800101a2 0x1e4c053800301ce 0x2e607985f10b52))) (q (q (w 0xaac15288691799 0x15bc05c812904e6 0x413689ff04c2 0x13fc5cb80db0c66) (w 0x1e4c053800301ce 0xc2c29883f48173 0x33417382ff1086 0x13fc05c8139003e)) (q (w 0x2064134800d01ce 0x3444c780130966 0x15bc00080a70006 0x141c06f40b98f26) (w 0x2e40d180c70c66 0x27fc053800301a2 0x29e3c9800104da 0x15bc01f83d51799)))) (q (q (q (w 0xc000826d13fe 0x2e1c05383ff0f26 0x36201fc0130966 0x15bc05cc5890a8e) (w 0x1e4c001800104da 0x31e00984b30a02 0x4e400f8a5905cd 0x15bc0068271018e)) (q (w 0x20643c9800104d2 0x23d2063c0130966 0x4e400f85890a8e 0x413682690ade) (w 0x13f402540cd8f26 0x31c31981a901b2 0x12cc066826d13fe 0xf54134800d0026))) (q (q (w 0x15bc00180e70002 0x2244ff404b8f26 0x2263c9800104da 0x141c27f84930195) (w 0x12e073804b0a06 0x89c32e89db05c5 0x13c429f82fd0fea 0xf542c58589179a)) (q (w 0x9b44ff82610ade 0x2f32063c7930002 0xb9c09788431472 0x20bc329846d0272) (w 0xa9414685f10bd6 0x9b44ff82610ade 0x31c21a87930002 0x2bec23640cb972e)))))) (q (q (q (q (q (w 0x210c09c8bcd0a7e 0x32c17182e509d2 0x1e4c2b780c7086a 0x9ca063cbd1172e) (w 0x984094801f0012 0x27fc134856f001a 0x12cc3c9800104da 0x18ca004c04b0026)) (q (w 0x2401f80cb8a0e 0x15bc0068129003e 0x12cc3c9800104d2 0x33405c40098026) (w 0x2406385030006 0x15bc006826d172e 0x12cc3c9800104d2 0x12c05383ff0026))) (q (q (w 0xa342f580be8013 0x2f3427a800f0706 0x27fc130832f0b16 0x12c05383ff04da) (w 0x2427f800309fa 0x4134856f001a 0x17ac4c0400f8f26 0x19a00fc81b0556)) (q (w 0x4a400f8bcd083a 0x13fc4c78003001e 0x15bc130800914f6 0x1e4c000826d13fe) (w 0x164c02580a707fe 0x4134856f001a 0xc0404e40038f26 0x32434b40098be2)))) (q (q (q (w 0x3e48a876c801b 0x1cba00fc1af0c65 0x364d383dd001a 0xfe3a6837d0e79) (w 0xdf43b48a930ee1 0xde421f404b8a26 0x24f2033c46d08e2 0x22d204ec0af03e2)) (q (w 0x86c16840a795fa 0x11441ce84d48173 0xe5c1d0824c818f 0x9d447d88da819b) (w 0xe4406640d188a6 0x33648f820f11ba 0x1cc206ccaef07f9 0x1ccc354866d027a))) (q (q (w 0x37e00281cc81b7 0x2ed2079c201057d 0x3cc47a40f58b66 0x3ce036819b05ce) (w 0x1e4a07fc43d11e9 0x4161408287052e 0x44e22d847905ca 0x1b407080ff1379)) (q (w 0x11e423a80f30226 0x299207fc79308b6 0x117c54d411381de 0x102405083de8233) (w 0x1b0c06986830d92 0x19744738382823b 0x1244ff8bcd0032 0x9b434084450252))))) (q (q (q (q (w 0x26a41228b7b0a7e 0x1e4c08c852908a6 0x116c22580ff08be 0x8c08986328033) (w 0x27fc1c182610dfa 0x2bc1b840238002 0xb2401180af8c1e 0x136444040238d02)) (q (w 0x114c00c84930046 0x4644de884108ea 0x38422e80ff08be 0x97a00cc45b0f26) (w 0x8e1528869015e 0x11d401180191025 0x116c07089bd01fe 0x136442040198f26))) (q (q (w 0x2be2a389088047 0x6d41da80b111f1 0x98400040b19272 0x4be4ff86fd0227) (w 0x6409ec1950755 0x9840b1801c8283 0x9543198ad1148a 0x5040e282270486)) (q (w 0x26a424980b104be 0x113c225845d0b22 0x114c22f80ff0d02 0x65408c845b01c2) (w 0x11d43c98019015e 0x63c00d8190803b 0xa64049863303de 0x284c16881e50252)))) (q (q (q (w 0x97c09780ef0d6e 0x2c6340881301a6 0x27407a81ad0545 0xc41ae80b104da) (w 0x116c22f801d0b06 0x46407f847708a6 0x1e4c00c80af032a 0x15341cd401988ea)) (q (w 0x6600c845b0f26 0x71200ec5290f25 0x804541403189ea 0x2c600c858b00da) (w 0x23d2039c25300e5 0x5cc1ea80e180da 0x38207fc01913ee 0x2bc0474119850e))) (q (q (w 0x21445d78b20811f 0x21440478792825f 0x1622047c019136e 0x124a0a0c0190ad2) (w 0x116c5bd8b2503b2 0x5043c9801910a2 0xb8a047c08f083e 0x18cc11f834f03a6)) (q (w 0x1a920a0c05b00de 0xd3c2e98261010a 0xb8c15281d3123a 0x2cac11f80ff04ce) (w 0x1534097885108ba 0x117c00c87930b12 0x21622d8813019e 0x29d20a5c2510d55))))))) (q (q (q (q (q (q (w 0xb9425f81390112 0x89c0eb81db03a2 0x116c40980cf0b22 0x99c152891c8113) (w 0x98404482e301fe 0x2140358ad10c66 0x4bc0a588510282 0x643c985890a9a)) (q (w 0x116c40980cf08be 0x13d412981c480d7 0x117c0358a9a810b 0x5cc070406b86ba) (w 0x1e4c2c4854d011e 0x21406d40898032 0x164403586c30e4e 0x1b42a5858b10a2))) (q (q (w 0x16242a6812f0296 0xd7422f80190f26 0x3d43ff406b8112 0x17b4147408584da) (w 0x1bc15580cf0416 0x2263e086d50e62 0x2e8c1f582ab1269 0x1bc2bf87950e4e)) (q (w 0x216c09040db9536 0x1bc15580cf0c8e 0x36c3e086d50e62 0x52413b40db9026) (w 0x1bec398867b0556 0x3863e086d50f52 0x170c2bf88330119 0x204c4ff80cf0242)))) (q (q (q (w 0x41c02d80e11536 0x9040e88033044a 0x36c319897d01ae 0x204c22f859106ba) (w 0xb341308a1908b6 0x2e1a019c2d101de 0x71405b863301b6 0x14bc077803309ea)) (q (w 0x160416682d104c2 0x4bc094854b0b16 0x6442885890a9a 0x1e4c035859108ba) (w 0xce22f845b011e 0x162a046c3810695 0x1534097854b0062 0x164400c88510b12))) (q (q (w 0xb2c00040318f26 0x62206bc033016f 0x1b2a00dc1ef0036 0x4e42bf825f0126) (w 0xd5c11780970112 0x116c40984fb172e 0xc2049c45f0c66 0x16242a6812f04aa)) (q (w 0xd7204bc0190f26 0x6c49580970126 0x4a42a5858b072e 0x21442c4854d025e) (w 0x794047806b0032 0x9843c98a130066 0x10200dc0d7059e 0x17743658ba30b52))))) (q (q (q (q (w 0x8b4044820b0afe 0x3c2020c81303ee 0x291402083490e26 0x4bc12180308083) (w 0x643c985890a9a 0x13402f8a9a8063 0x2341c086410c22 0xd745cb831903ee)) (q (w 0x7bc0c481af0062 0x14bc00d80410c66 0x35c1678a1304c2 0x162c278803303ca) (w 0x16242a6812f0252 0x1e4c035845d0032 0x6e22f845b011e 0x29c45a81d71515))) (q (q (w 0x9b43ff809d010a 0x16242a6812f0036 0x6422f85910f26 0x6c25580528037) (w 0x164452e40318032 0x6c00c858b0402 0x2c406d81288067 0x117c0c283d50c66)) (q (w 0x2b5c1ae84df08b6 0x16f4077805304c2 0xcc00d80190b16 0x173c2da40198062) (w 0x9e401680bb0612 0x16dc07580ed0782 0x47c4bf85c10152 0x16dc076401b8812)))) (q (q (q (w 0x47c00d85c1002e 0xabc20480c513ea 0xb604d87928037 0x1b32018c45516b5) (w 0x37a019c7290dfa 0x20c11288c1004e 0x2943c9404188ca 0x21a44718422809b)) (q (w 0x2d43c940538a8e 0x19f402e86d680d7 0x19941198676810b 0x22633986750cd2) (w 0x1a7c3ca82330db5 0x1982046c7830f46 0x2032002c00500f6 0x165c3d1407b8186))) (q (q (w 0x332047c7290d26 0x1542c7409382e2 0x247c1cb80d1022a 0x15622980190912) (w 0x3144df82af1269 0x26e11881e6812f 0xf7a04ec1c10911 0xa42053c3050806)) (q (w 0x10240cf40a9855e 0xf5401188808163 0x1a0422984868047 0x1f44f840b58272) (w 0x2dc4be407d824a 0x13ec17a82388177 0x1fc400c87288187 0x1ccc29f83810b26)))))) (q (q (q (q (q (w 0xb8c152806d0756 0x442066c2e70272 0x3344428855060a 0x27d450187370cda) (w 0x9843e1886702b2 0xb9c09c80e51026 0x33603682e3054a 0x18741ef84c307cd)) (q (w 0x1b0c204828f0be2 0x3c43e180cd0db6 0x77c5428b710042 0xb3c41c8261102e) (w 0xa9402d82170176 0x25f40f782e70272 0x219c04881591026 0x39403680d305c6))) (q (q (w 0xb2c15e82ec8043 0x2ee433815703a6 0x2ec111807d0041 0x2444be80e503de) (w 0x1b6a010c2e705c6 0x204c182807d823a 0x280c431866c8123 0x3c403a809113ea)) (q (w 0x205c06987c30222 0x3bc092804704c2 0x16c10d80b9059a 0x141c09c85291026) (w 0xbd418b40478a0a 0x63c2c5802909f6 0xbb4165850f048a 0x280c42a40759342)))) (q (q (q (w 0x24640987c313ea 0x2e6336805f0e45 0x17e33f805f0ee1 0x17c1948af10acd) (w 0x187432983df0ff6 0x2e432385f10bd6 0x34c09c88130122 0xc5c022807d00da)) (q (w 0x98440b80290602 0x14a40718075059e 0x1b41738139054a 0xeac2a3853f0b02) (w 0x268417681dd03a6 0x1d409b402985c6 0x1fc412d8922808b 0xf402280c10966))) (q (q (w 0x5b443287fb09ca 0x11c10e81ef0052 0x14fc2a381d303ba 0x160440983ab05da) (w 0xb9c09c82e3054a 0x268428085070b22 0xa6036850505de 0xf61ea80bd0289)) (q (w 0x11605e85310b11 0x7ac168803d058d 0xb8c03682ef0052 0x2f6c17640218042) (w 0x84123823f0476 0x26c33a40218f26 0x2a0a014c6cb0f22 0x1b441481fb0a8e))))) (q (q (q (q (w 0x2f3404b8048807b 0x11e1c189ff1536 0x8c249405f8a8e 0x120402f808b028a) (w 0x984077806d10ce 0x2b434a83b5059a 0xf41688a190032 0x17dc541405f8f26)) (q (w 0x654036858b07aa 0x3cc0ba805f00eb 0x1b414280210f26 0x17c0b680f280bf) (w 0xe0c15789fe80bf 0x14fc5e684b3037a 0x161c4aa843500fb 0x2004125820100ea))) (q (q (w 0x84036881305c6 0x1e4c079813900be 0x12dc25c803680eb 0x48c2c9874f0316) (w 0x5e40938103024a 0xb440858a19032a 0x164c4ce8a98806f 0x25425883730746)) (q (w 0x2cc1e880351102 0xb84519874f1756 0x255427c8203086a 0xdc085817701a6) (w 0x1140a285470926 0x66c162832f07aa 0x17c16880ef032a 0xb34079813900ea)))) (q (q (q (w 0xcc0368793007a 0xf540a28493006e 0x98403a82a5058a 0xb3409c80ef008a) (w 0x17c01e80f305a2 0x204c0cd81950f26 0x151c1d5403380da 0x1e4c01ac32f0066)) (q (w 0xf603688f0806f 0x1160f088a31239 0x19fc410810d0cf1 0x17e042805d0cca) (w 0x11439281a90a9d 0x1b4a022c05f111e 0x1b0c36b86db025a 0xa943cc40758d06))) (q (q (w 0x170417181a90b4a 0x11408f82270eae 0x116036807500be 0x144402fc53f02cd) (w 0x170c3f1889b0aba 0x47c26482310b82 0x1cdc33687330e5e 0x1d40228a031216)) (q (w 0x4e40b6863301a6 0xdc0108813007a 0x237c391403d80da 0x1a243978855060a) (w 0xdc4098a031216 0x8409c803d0032 0x16945e0408580da 0x47c07b85c103ca)))))))) (q (q (q (q (q (w 0x24148408b8352 0x17427f846b06de 0x16c0c9838f148a 0x27d202dc1a90116) (w 0x1a5c02e82af0086 0x21402d87b90cf2 0x6401b80331026 0x843198139007a)) (q (w 0x2a6c036816d01a6 0x88447a403d82da 0x1b401e805b85ca 0x23d201ec0370042) (w 0x5d44c582e514fa 0xdc019806d007a 0xb9408288f4807b 0x432042c03700da))) (q (q (w 0x1da43b8868d1632 0x1e4a048c76d0e46 0x13240474095866a 0x1e8c51d879b0f3e) (w 0x25e1198726811f 0x10bc45082930e4d 0x17cc42b811b07ba 0x11b431886271006)) (q (w 0x1e5204dc075011e 0x17ac21686530ac2 0xb8c15286470dfa 0x1b403a804504a2) (w 0x11404b8688808b 0x26c21a85890a7e 0x21409c87fb04c2 0x23c019809505da)))) (q (q (q (w 0x18cc03a80d3007a 0x1b440980370042 0x23410c8790808b 0x10a42c4853f052a) (w 0x1f8c313846d086a 0x46c48985c10b7e 0x1d402282cf01de 0x21409c87fb01a6)) (q (w 0xf40108633011e 0x1160368813006e 0x1fc092807913e1 0x13ec1a6835106d2) (w 0x1d6019858b13ce 0x10d403cc07d0755 0x25409c803300ea 0x1b44098037007a))) (q (q (w 0xa4203ac045010a 0x3e41c281a908d6 0x189c407816900da 0x1ff430f88570be6) (w 0x1d4180892307be 0x18cc04781390ff6 0x204c01b803d0042 0x5a4433847300da)) (q (w 0x1cca03ec085008a 0x1a5a03fc69b0192 0x26e34f86650a2a 0x1cdc39785150cd9) (w 0x19d2056c09b0192 0xf6c23688ff0852 0x19043248857105e 0x1d4180807f015a))))) (q (q (q (w 0x23c09c87fb00fa 0xdc01e80210c66 0x1140b4806d1026 0x2b403f4075810a) (w 0x22cc02f804a80fb 0x26c39787b90eae 0x1f4491800f060a 0x18ac314889b0fc6)) (q (w 0x1d404884e508e2 0x18cc047804502d2 0x4e43fd806d1026 0x8401e8037010a) (w 0x116179868c801f 0x11c431386111502 0x34c0b486650272 0x21400786330d2e))) (q (w 0x204c01e80370ff6 0x112025c02100da 0x3c332804b06fe 0x21403680d302d2) (w 0x12c06489fe8097 0x1ca2025c06d1026 0x1b4409804b1192 0x4b807a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,178),(1,215),(2,1035941725963935883),(4,1400728891425480726),(6,103371643899028217363316815),(7,1139542662556860609),(8,8302034753247350628509),(9,1843415),(10,239478555724302879372056982676053456799775627191435274),(12,16980386015),(13,1349333934173743100870158449731975586219433998),(14,115),(15,92919940833326),(16,139102583791791),(17,76473745663675721003573464),(20,594258976739924952840136818710),(21,1458263),(22,181),(23,9740205157030922625030),(24,139104530112669),(25,139102583791789),(26,1139547611231600833),(27,139104932774081),(30,1139537164663177409),(31,8855365002463449587776),(32,71939572701689532458025119),(33,11678351411),(34,132501822095384),(35,9150404802564007018522),(36,1277980),(37,1139537163924807703),(38,1827031),(39,8154397743114857177230),(40,4362346525),(41,626472924476817991813362712760),(42,76473413554725096722243729),(43,117659958239255),(44,14362001441),(45,1116998822675202208),(50,1071952929722081295),(51,8276094665860160089353458796740640),(53,14899667022),(54,183),(57,1085494517749522601),(60,5132063720527172303847473258618912),(61,279803768576604373966018437152),(66,139102583791776),(68,1008923974879543312),(69,31131869208611586052374542),(70,1117015867252785272),(73,8412728729587934273681),(74,16980295861),(75,6715051739826511667225),(76,123158188490785),(78,72846562295392469431746720),(79,708186330525489717430808944659),(80,849264348114804446112893894681),(82,16309280983),(83,103367622153040725921095702),(84,11437526291493953937430),(85,9150593972440189042721),(87,1139547611231617193),(88,12618117929805699014681),(90,76472860125376342016639009),(91,1400987),(95,1855604000876593177),(97,614090803779495617015087530156),(99,75264044999740250368745617),(101,16040714286),(104,5132056289260196206371665603698833),(105,117659959279639),(106,9335174031211086225629),(108,931005871429888218022766116918),(110,71938724025357503626002578),(115,1949911),(116,255044967790932804961032200217),(123,14206428078128464511811598),(126,133602408112262),(128,136904835883177),(135,123314123386405014953541657),(136,4665484102188652763256395961466894),(137,51),(140,1117027410715812000),(148,1572928),(150,36574175471421784959868953),(158,139104597442729),(159,255039526444008785631066185750),(162,1139547611231699154),(176,123158188392481),(203,133606837969077),(210,10551893412126692392977),(217,1099011914909606109),(220,10588822942266880737311),(221,1013428676904345745),(222,36574286124867380379582496),(225,12618009843414642122777),(230,8191286722713302974602),(240,14508844018487257410486286),(248,95669055742090),(260,11142342363015744405542),(271,139104932987061),(272,12416622766),(281,436899197472727065),(300,60147306544628731920924694),(303,136352328237113),(309,126458401448087),(318,589328375662908828270603133070),(324,86441110935733452277014553),(333,15237447501882203758617),(336,74961702850856957110714528),(344,136351656190009),(346,16913465464),(373,188030850195478),(374,139100301918376),(375,16040878255),(377,16174932127),(408,2398324453952576544793),(409,9335079445721628532881),(415,2028466291749516073564784185065478),(437,1085495067438227601),(438,9335169527061635604652),(443,123314603015258981840576578),(449,24),(454,85771571175457),(459,1026944424327389329),(469,139104597442732),(470,100952906816085069752877070),(475,1008911880251736097),(478,16913186902),(490,139104933011676),(499,8486430102296889712670),(517,8356949515742184425547805761994777),(518,12986944724889504055321),(524,9335079445721964552407),(539,138553498763357),(544,123314123386407213708361757),(546,67),(548,2515266406971510306941989988876316),(550,8265069192108837552161),(563,8782877617357913024864466516492302),(565,1116971876250738704),(569,125357278879901),(582,1008911880251195425),(584,1026926829926441120),(585,1884387),(586,2398324455051618361358),(589,11437274089914821189654),(599,108202661326189092844003375),(601,1835104),(615,8486367051903113371681),(633,13577366650333239574576),(661,222109200965650),(691,1035945570160394329),(693,702640713217318928),(695,252),(701,932353986262196362),(715,4464580488031405129753),(716,14499438098204019736582),(719,122406174417886809864421391),(720,15089733908562725388294),(721,15089887040847405711394),(722,3449143),(724,3514655),(731,3449113),(732,3514649),(735,3383583),(749,3481903),(751,29319845722928921377816598),(757,3383607),(761,3547447),(768,3547457),(774,38219483530618670629929661365341126678),(776,3383631),(780,3449175),(782,3514711),(793,1425454),(795,3449191),(802,16980344949),(803,11437373169657520209951),(810,3088737),(811,963870385950048399),(832,105563720744993),(848,2064408),(878,16912728094),(879,648554082684100624),(882,7121262966551994310710),(894,26296202859679909463449626),(910,123158188507169),(911,16926990787607296603275286),(914,9150620988537844391975),(922,12322861933837510909966),(953,9298194954321929101383),(969,242),(971,279800745413397015364444094489),(978,16913268832),(987,8855473083357954695207),(991,279803768576604364068803043350),(993,450657930079738895810215215118),(995,16913399920),(998,100949475365906288218857546),(1000,8781650092015966339210),(1005,3088695),(1009,3449209),(1013,3383599),(1017,12986944725439260139551),(1021,136354475982937),(1025,3547423),(1026,11142297321521979711530),(1028,963883576465236046),(1030,11806425149669892284448),(1033,1753174),(1034,1008911880251637793),(1035,133602676392070),(1036,229),(1043,10551974489564368805902),(1047,3514721),(1049,3481935),(1052,1094500065522024602),(1055,9335079445721628926112),(1056,1139536065151606984),(1059,1445722008624758840),(1060,11843201539279130247199),(1062,1544765462205054998),(1066,26599578080260235488075790),(1067,3383639),(1068,3088727),(1072,9150593972441799458873),(1074,106114684543121),(1075,2072805),(1084,932341340804694166),(1085,1139547611231699122),(1086,15503990991),(1092,19647110820264355939139598),(1101,3481969),(1108,16624574905800796888285198),(1113,13872496542762075086873),(1119,279794095952431733781381193750),(1134,1026944424662982860),(1137,1121521666642092236),(1141,96218744242310),(1149,1013431976714641568),(1150,15503966415),(1151,12987016787981636993041),(1158,2515308503280075497716417898545186),(1165,8302034753246612430993),(1166,16926990841650492131688462),(1167,1013431975707648145),(1169,29319698144468883111936022),(1171,1292586425275514912),(1177,1396214294534086678),(1186,16175194158),(1198,11946680477),(1200,113810125070481),(1204,15973605535),(1207,16175128798),(1208,1139536064882999453),(1215,36573216146123571549315086),(1216,15201256648396795215928),(1218,11806353092076122865689),(1231,1950157048700657686),(1234,106115221414045),(1237,8302034753246746378385),(1255,8191286701821508403345),(1256,121510397894802),(1258,10551929453568162258958),(1267,9335169527061635563692),(1272,133600998670470),(1279,1490998),(1280,819690869933482001),(1281,1116992769119412278),(1290,16912924726),(1292,1392787),(1293,117659959222411),(1299,16175055023),(1309,8486511180284925698087),(1314,927828394320977935),(1315,16913006656),(1316,16913121358),(1319,12617969311018801094687),(1322,7600923336362504347663),(1341,16175194339),(1344,100949106403997718168330257),(1346,8781442908838773792903),(1348,100951135518820380163948558),(1357,1294366),(1371,10551893420373096783894),(1373,255044967790932805512935505942),(1374,15503966383),(1375,819741997224173585),(1384,11946803372),(1393,124806650757288),(1400,13872496542763753201720),(1402,123615100178952994481725446),(1418,1026919682631098536),(1420,8486430115490425069607),(1426,1139547611231748280),(1436,122056529404061),(1451,139102986379445),(1461,86441406191725022686732313),(1463,1071984270166507591),(1475,1687630),(1483,1966192),(1501,113643491624268673533354039),(1510,2031736),(1512,1884262),(1519,9335174031759701098680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7942d7802f1009 0xec02e82d10b32 0x1b3438f808b01de 0x5c182876305e6) (w 0xf7c1ee80a30642 0x16e430e80eb01da 0xa442f785f10bb6 0x1d6c3948693055e)) (q (w 0x1e8c51d879b0dea 0x21400786330272 0x204c01e80370ff6 0x5e025802100da) (w 0x165c263836b0111 0xf400786330352 0xbb2017c0211026 0xdac17181df0442))) (q (q (w 0xbc33c403b84ae 0xcc010803b0cfe 0x11b2017c00f006e 0x17c457a882f0882) (w 0x1ab426582910e3e 0x5bc2cb82af00d2 0x1d5437587650116 0x2c6433887690ee2)) (q (w 0x18cc09c802f0d8e 0xf401b87fb010a 0x12c010806d1026 0x22c54d402f802e) (w 0x17c02e8a9a80bf 0x17400d885480bf 0x41c02f86d30f72 0x4e4017808702ee)))) (q (q (q (w 0xdc3fd80850c66 0x12c0108813007a 0xabc021891c8037 0x18cc36987b900de) (w 0x200c1448a9a805f 0xbc18283df0c3e 0x18cc09c80330036 0xf401b87fb010a)) (q (w 0x6e02580211026 0x20cc1488a8108d5 0xf7c30f861b0be6 0x1dc2017c1a9060a) (w 0x1912021c2af05e6 0x1dc42368561086a 0x17ac417865305e6 0xbc02182910be2))) (q (q (w 0x3c31981390352 0x204c01e80370ff6 0x5a400b804b0042 0x18c2021c0850036) (w 0xdfc2388ad1133e 0x19e415782f30ed2 0x6c0b480430f72 0x21400781390066)) (q (w 0x8401e80370ff6 0x11200dc0170096 0x5c0258169005e 0x3c319801b0d2e) (w 0xf401b87fb010a 0x1992017c0211026 0x1bc02e868d0076 0x1a5c01786830116))))) (q (q (q (q (w 0x18cc09c80330036 0x12c0108085001e 0xbe04b86c28037 0x1b400b88130d12) (w 0xdfc491403b8036 0xbcc3914043860a 0xec0b4866d0086 0x12c00b801b0e5e)) (q (w 0x1fec0428139001e 0x1b401b8813007a 0x3c2818968801f 0x279c14183aa802f) (w 0x5c017401b95a2 0x1b439186891026 0x1ca443e800e802f 0x5e0368723002e))) (q (q (w 0x18441ac83ad0e4d 0x1ca41bf84710c4e 0xdc4098a0302da 0x84036870700c2) (w 0x1c9a017c139002e 0xc0c39586e3067e 0x25bc399403b860e 0xd7c39483810032)) (q (w 0x170c419803b0e6a 0x1b0c0d2885512fe 0x3c09c802f01a6 0xdc39b88131406) (w 0x1b438380610d12 0x19b402d80170042 0xbe01b802100da 0xdcc110807305d9)))) (q (q (q (w 0x189c12b847105c6 0x2adc3df85bf0e66 0x5a439480d30d86 0xbc042813902ea) (w 0x204c5018707002e 0xdc019802100da 0x2dbc1ef4017801e 0x98414785f10c3a)) (q (w 0x1302017c4fd15a2 0x984297828f0012 0xa9456883ab06da 0xa940e981df005e) (w 0xbb2004c25105c6 0x1fec0698009012a 0x3c00b817502d2 0x204c0108033006e))) (q (q (w 0x74c017400980da 0x94c26b82e3054a 0x84409809505da 0x1fec00780170066) (w 0x3241c1402f806e 0xbe00b8813005e 0xbc007801912dd 0x247420486da805f)) (q (w 0xddc544403b8f86 0x78436786d70d8e 0xec15282e3044e 0xf841dd83af0b42) (w 0x1374260830107be 0x185430f884105d6 0xe40d1817d034e 0x7c445484670052)))))) (q (q (q (q (q (w 0x5c433881303ca 0x21f452280d30272 0x1b4319816d001e 0x152c061858b0012) (w 0xbc010801b0756 0x3e01b80330032 0x3c16880ef008d 0x6c141852f05da)) (q (w 0xbc01b80330756 0x1b4010817302da 0xcc0108ad104c2 0x23fc2b5846c801f) (w 0x6c32a88b28037 0x2f345cb83830a7e 0x2a6c23983ab0966 0x4e400b803310ce))) (q (q (w 0xdc00787fb0012 0x2fc1c14017805e 0x10d408f85bf011a 0x204c044807900ba) (w 0x18cc02b81170ff6 0xdc01781390066 0x3c00b802100da 0x512004c0850012)) (q (w 0x1e4a007cb250202 0x5e1d4848f0a7a 0x400dc8170f25 0x15ba005c00b000e) (w 0x6cc1ea40218032 0x14a014c56f0a8e 0x16242c384f90582 0x29401a849d15c6)))) (q (q (q (w 0x130c0648258805f 0xffc15281d30706 0xbc057800f09b6 0x14cc29789ff0ade) (w 0x98401685910052 0x294000826d1026 0x1dcc2bb87b4801f 0xa2017ca49060a)) (q (w 0x19a2007c00f0926 0x52434140298dbe 0xef2014c02902b6 0x1e4a019c01908b6) (w 0x151c3c940358a72 0xe643d8792806f 0x1e4a01dc3d50f25 0x20e43c9403d81fa))) (q (q (w 0x1164f887928087 0x1e4a023c1450f25 0x65c3c9404b81aa 0x15e057879280a7) (w 0x1e4a018c0310f25 0x3c3c940238046 0x13c281826a801f 0x13e232812b04fa)) (q (w 0x249a02dc0090e71 0x1ca202ecb6b080a 0x25c442086a902a6 0x11cc354405f8e5a) (w 0x57c0a986c30e42 0x22030c72d028e 0x19b436181bb0832 0x5440a7813b0e42))))) (q (q (q (q (w 0x18439484530d52 0x17e396868900be 0xccc48d88dd0011 0x1c8436187290032) (w 0x1aa40a8813b02a6 0x186344805f0e5a 0x26944328b570dc9 0x1ca400c8b3880d3)) (q (w 0x4e4034872102be 0x1a6030868900be 0x6448f80d10b11 0x1a436181470e52) (w 0x4e4396868900c2 0x2afc336406180be 0x15a408c406980c2 0x1ca400c80110b12))) (q (q (w 0x17c09c868902ba 0x1a44d280610cda 0x4450087208023 0x1a22008c0610cda) (w 0x19b400886a9029e 0xea008ca1500c2 0xc004404b8096 0x186404876280bf)) (q (w 0x1d32034c8590ac5 0x258404c4073829a 0x2064049407582c2 0x1f640c883e80f3) (w 0x238a03fc8191081 0x20641cb40859032 0x22640c8b14810f 0x31a021c8190085)))) (q (q (q (w 0x206402a408b9032 0x23640c849080ab 0x13a011c8190045 0x324054404f9032) (w 0x2464308646811f 0x22049c0090db9 0x19408f409581ce 0x196300880305be)) (q (w 0x1b1203cc45b00f1 0xa4345866f0286 0x25e12086328053 0x11204dc0a10161) (w 0x44c1474007800e 0x1f6c2b040458b4a 0x29622e89aa8147 0x167a054c4450891))) (q (q (w 0x111408740ad888a 0x562228014815f 0x23ea033c44500cd 0x51c02e40b38032) (w 0x2e628380dc80bb 0x2d205dc40501d1 0x23416840b58032 0x1b5a046c0fb12ba)) (q (w 0x211c16f407380e6 0x2fe267879a817b 0x15ba060c2490c65 0x24cc01a40c38012) (w 0x6f4318853f0be6 0xc061403588da 0x31e0f586328187 0x336026800f0ff5))))))) (q (q (q (q (q (q (w 0x102415a40338066 0xce06680190066 0x12bc1498261002d 0x3c01940178352) (w 0x6606680190d42 0xa6a019c3470151 0x11b401a86270752 0x2a61b9840a806b)) (q (w 0x9844c085eb051d 0x40648035086a 0x645e6856f13fe 0x1b4158804d1026) (w 0x24e04986c4819b 0x1d442bc80090f95 0x16c39040d18f2a 0x98442681c280b7))) (q (q (w 0x35e004812881ab 0x291c21b81650119 0x324157803501ae 0x8cc2bc809300b6) (w 0x1b440980cd01a2 0x1d0200cc04d0032 0x12cc06680190186 0xd606181288033)) (q (w 0x84259801902be 0xdc5ef40198706 0x3e00780188043 0x16e42d485f90029) (w 0x660dc89d4802b 0x11ba026c00f12dd 0x19a02dc3750886 0x3c55e4067815e)))) (q (q (q (w 0x82437f408d8c66 0x3c47e409382fa 0x1560b88054815f 0x5c404380b30541) (w 0x1e6007845300f2 0x164a043c8330f99 0x3c4e740b3801e 0x3460078134819b)) (q (w 0x4c206bc00f026d 0x3c09940db801e 0x37e007891e81bb 0x289a070c00f0fa1) (w 0x3c0e640e3801e 0x1ae007806a81cb 0x272045c00f0115 0x3c59c409d801e))) (q (q (w 0x2060408632801f 0x1422041c0830c65 0xbbc31940e7840a 0x3c62bd863281d3) (w 0x18ca079c8790c65 0x10c31940e381c6 0x39607286328087 0x18ca05cc0b90c65)) (q (w 0x10431940f5950a 0x1600286328083 0x18ca01ec03d0c65 0x19431940f991d6) (w 0x166001805880cb 0x4e406d865701b9 0x102403440db8006 0xea034c3050162))))) (q (q (q (q (w 0x37c34040b1886a 0x21605a80850052 0x25141d080c10139 0x394070831c813b) (w 0x274401d40b58196 0xe613080388183 0x19a04ec09d0051 0x2c4236405b80b6)) (q (w 0x2c6060804680cf 0x39204bc09701e9 0x19432e4027804e 0x132400f80cf1776) (w 0x3e404482ab1026 0xd454d800317a2 0x2c0168b9713fe 0x7e5e680c70196))) (q (q (w 0x205401e80970085 0x12ca016c095076e 0xb44065802d003e 0x100c0678aba803f) (w 0xc5e8837d1026 0x27fc54d8bcd170e 0x30c38e801f172e 0x2dc00fc56f0966)) (q (w 0x2e40408026805b 0x141668a190036 0x1bf4409401b805a 0x2a6c00182610556) (w 0x2f34000803513fe 0x7e00f802781de 0x177c30d842b010d 0xc1454d80cf014e)))) (q (q (q (w 0x1cc226840306fa 0x16405580bf091a 0x1b740a386a0805b 0xc008802d0012) (w 0x26259801b003e 0xc005c00b0161 0x15bc00484930023 0x3ca004c06d01c6)) (q (w 0x10405a8025016e 0x32c041800501e2 0x6e00480058006 0x2f34182809b0705) (w 0x27fc00fcb8717a2 0x74012c0031026 0x6e2b785810036 0x4e402f800f0131))) (q (q (w 0x1b4004801b0ade 0x46008856e8013 0x2bc2004c0090926 0xeac2f5853f0ca6) (w 0x204c13082ab0c8e 0xd45e88b9713fe 0x4c54d8bcd0002 0x38c2b780c70012)) (q (w 0x272000c02705a2 0x154014401b8272 0x30c340801b0ade 0x42000c0010012) (w 0x1400080b301d2 0x1606c87328003 0xaac26480690705 0x2f445c38b9713fe)))))) (q (q (q (q (q (w 0xc4098bcd006a 0x122000c0e30002 0x44000400980a2 0x6046806d0926) (w 0xb72008c0910e51 0x5c1f0401b9092 0x5fc04986e6802f 0xfc02e868a804f)) (q (w 0x102415780a2805b 0x286c06b403d811e 0x126c346403f80e2 0xc1400b40419632) (w 0x10e0b580cc802f 0x44439480bb0d11 0x31409f4049923a 0x1b14390873d0e92))) (q (q (w 0xc403c40518d16 0x1cf2018c6810052 0x1c8a016c743005a 0x1cca02ac68d0552) (w 0x22242e0822f008a 0x116000806f156e 0x189c0fa85a300b5 0x6a42df860d01ee)) (q (w 0x209c15682a7018a 0x1d4c52a874900a2 0x1d0c390873d0d16 0x1c7436286e70e8a) (w 0xaa400b869680b3 0x18dc30c85a50002 0x1a2405d872e802f 0x2adc2e080170e52)))) (q (q (q (w 0x13401640178002 0x436280031026 0x97c01c8292805b 0x1d2402880590352) (w 0x17042d2802d0926 0x1cf43458289018a 0x1c7400086c50e42 0xe608988be805b)) (q (w 0x134323880d0e65 0x204c0008021054a 0x1a24054873680a3 0x11432387f309fa) (w 0x14412f87fb0022 0x9842d285f90c4e 0x2adc01585c10b7e 0x1db2008c8130002))) (q (q (w 0x1a343918039009a 0x400180d30022 0x1252008c02d0e3a 0x285401586a104c2) (w 0x204c0008a4900de 0x4601680110006 0x5c01582610091 0x34c409800100de)) (q (w 0x17ac0318014802f 0x18402080190be2 0x1a343918b1900aa 0x34c00b87650dd6) (w 0x400880031026 0x4654d802d0e3a 0xe0c03781130929 0xd45c389ff0002))))) (q (q (q (q (w 0x1341f3809a802b 0xe436b804b0db6 0x1604009881301a6 0x1b0c3418001003a) (w 0xc436e40138dba 0x4e434080290116 0x4400a86c50026 0x1c06d401180da)) (q (w 0x2640b080fb007e 0x4e0648038800f 0xb0200ac6930e52 0xdc10f8021027a) (w 0x13cc39c40178006 0x18ac154889b0e62 0x8bc202840d00f6 0x1e9452486a106fa))) (q (q (w 0x204c00380170f8e 0x401a80110006 0x1a340098722802f 0x1fec5cb801500f6) (w 0x97c0018813000e 0xd40088001002e 0x215c31380668027 0xea402b83ff001a)) (q (w 0x204c01080470582 0xac01780d4801b 0x285435082a90192 0x2cc0298a7b001a) (w 0xd400180071026 0x360088013009a 0xc8c08483c70065 0x11c44c2857f0aee)))) (q (q (q (w 0x17e407680eb08da 0x17c42f585b9105e 0x1dac03080c90082 0x1d94346872300aa) (w 0x1c4098001001a 0x4c02680350006 0xea4023400d8022 0x17c430e83e10f4a)) (q (w 0x32415483050522 0x1d8c3948a3b0f36 0xc409800d0d26 0x4059804d14f6) (w 0x7a006c013006a 0x15bc00e8581009a 0xc409800713fe 0x1e0088013001a))) (q (q (w 0xea006c2610f2d 0x39c011842100fe 0x1c2b780b30002 0x4c025856e8027) (w 0x341c14007800e 0x27fc006c02b172e 0xd400080031026 0x4400780088027)) (q (w 0x4c004c139006a 0x1342c080248023 0x15bc0038011003a 0x1d42003c06d0012) (w 0x1c843a68749025a 0x2b429540098d16 0x1b4c34b8889013e 0x1c940d48567017a)))))))) (q (q (q (w 0x9c002828f0522 0x1fac2f587e30b6e 0x20342fc85fb0b7e 0x97c00480d3045e) (w 0x2bc00340059026 0x44249800a8023 0x9fc486400b8006 0x8a41158a4f077e)) (q (w 0x6c20480a1007a 0x1bfc3e287b70662 0x1b5c399869b0f5a 0x2c12f8009000a) (w 0x204c2c080010022 0x1c1ac806b0006 0x13fc0594005803a 0x160028009800e))) (q (q (w 0x1438e80850061 0x3440940058ade 0x2401a80010006 0xd6403589fe8003) (w 0x342000c0070002 0x10c0528391009e 0x3c03e838d00ee 0x403a81290272)) (w 0x30c2b78007000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h76 h93 h94 h95 h97 h109 h117 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1115 82),Z2226,Z3619⟩,⟨Z345,(R u82 Z1316 82),Z2474,(R Z3918 u76 76)⟩,⟨(R u93 Z656 93),Z1746,(R u127 Z2841 127),Z4012⟩,⟨(R u18 (R u1 Z838 1) 18),Z2021,Z3177,Z4121⟩⟩,⟨⟨(R u65 Z127 65),(R Z1179 u95 95),Z2266,Z3741⟩,⟨(R u1 Z414 1),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),(R Z3939 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1803 34),(R Z2907 u128 128),Z4035⟩,⟨(R u82 (R Z916 u66 66) 82),Z2057,Z3327,Z4138⟩⟩,⟨⟨(R u65 Z221 65),Z1214,Z2342,Z3826⟩,⟨Z512,(R Z1441 u76 76),(R Z2644 u123 123),Z3963⟩,⟨Z781,(R (R (R Z1903 u97 97) u109 109) u117 117),Z2968,(R Z4069 u109 109)⟩,⟨Z964,(R u34 Z2126 34),Z3463,(R Z4160 u117 117)⟩⟩,⟨⟨Z310,Z1235,(R u127 Z2425 127),Z3868⟩,⟨(R Z560 u76 76),Z1649,Z2691,Z3982⟩,⟨Z797,(R (R Z1983 u47 47) u55 55),(R (R Z3094 u59 59) u64 64),(R Z4104 u109 109)⟩,⟨(R u82 Z1012 82),(R (R Z2196 u47 47) u59 59),Z3547,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1151 u31 31) u55 55),Z2233,Z3639⟩,⟨Z377,Z1341,(R Z2485 u128 128),(R Z3923 u76 76)⟩,⟨Z690,Z1769,(R Z2855 u117 117),Z4019⟩,⟨(R u82 (R u65 Z864 65) 82),Z2040,(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4125 u109 109)⟩⟩,⟨⟨Z139,Z1184,(R u61 Z2282 61),Z3760⟩,⟨(R u1 Z426 1),Z1400,(R (R Z2615 u55 55) u59 59),Z3944⟩,⟨Z757,(R u98 Z1827 98),Z2912,Z4041⟩,⟨Z935,Z2064,Z3337,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1218,Z2354,Z3831⟩,⟨Z522,(R Z1446 u76 76),Z2652,Z3970⟩,⟨Z785,(R u98 Z1932 98),Z2995,Z4073⟩,⟨(R u18 Z971 18),(R u34 Z2137 34),Z3488,Z4166⟩⟩,⟨⟨Z317,(R u93 Z1268 93),Z2435,Z3897⟩,⟨Z586,(R (R Z1657 u95 95) u128 128),Z2696,Z3988⟩,⟨Z811,Z2006,Z3113,Z4108⟩,⟨Z1039,Z2201,Z3561,Z1039⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1156,Z2241,Z3680⟩,⟨Z395,(R (R Z1366 u31 31) u59 59),Z2513,(R (R Z3930 u76 76) u109 109)⟩,⟨(R Z720 u94 94),Z1789,(R (R Z2881 u55 55) u64 64),(R Z4024 u109 109)⟩,⟨(R u82 Z902 82),Z2046,(R u127 Z3260 127),(R Z4129 u109 109)⟩⟩,⟨⟨Z177,Z1192,(R u61 Z2296 61),Z3764⟩,⟨(R u65 Z447 65),Z1413,Z2621,(R Z3951 u109 109)⟩,⟨(R Z773 u95 95),(R u98 Z1837 98),Z2948,(R Z4045 u117 117)⟩,⟨Z950,Z2093,Z3378,Z4150⟩⟩,⟨⟨(R Z272 u2 2),Z1225,Z2370,Z3854⟩,⟨Z550,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2665,Z3974⟩,⟨Z789,(R u98 Z1943 98),Z3004,Z4077⟩,⟨(R u82 Z997 82),(R u98 Z2154 98),Z3495,(R u82 Z997 82)⟩⟩,⟨⟨Z328,(R u93 Z1280 93),(R (R Z2460 u47 47) u64 64),Z3906⟩,⟨Z619,(R u34 Z1720 34),Z2753,(R Z3997 u109 109)⟩,⟨Z818,Z2010,(R (R Z3120 u123 123) u128 128),Z4112⟩,⟨(R Z1072 u117 117),Z2211,Z3578,(R Z1072 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1168,Z2254,Z3719⟩,⟨Z404,Z1375,(R u34 (R u18 Z2557 18) 34),(R (R Z3935 u76 76) u117 117)⟩,⟨(R Z746 u47 47),(R Z1794 u97 97),Z2895,(R Z4029 u117 117)⟩,⟨(R u82 Z909 82),Z2053,Z3319,Z4134⟩⟩,⟨⟨Z194,Z1205,Z2333,Z3789⟩,⟨Z471,Z1427,Z2633,Z3959⟩,⟨Z777,Z1854,(R (R Z2961 u123 123) u125 125),Z4049⟩,⟨Z960,Z2117,Z3437,Z4156⟩⟩,⟨⟨(R Z298 u66 66),Z1230,(R Z2377 u109 109),Z3862⟩,⟨Z556,(R Z1525 u29 29),Z2681,Z3978⟩,⟨Z793,Z1958,Z3017,(R Z4083 u109 109)⟩,⟨(R u82 Z1008 82),Z2170,Z3539,(R u82 Z1008 82)⟩⟩,⟨⟨Z341,(R u18 Z1296 18),Z2465,Z3912⟩,⟨Z645,(R u98 Z1739 98),Z2799,Z4004⟩,⟨(R Z826 u76 76),Z2016,(R u63 (R u61 Z3127 61) 63),Z4117⟩,⟨(R u18 Z1087 18),(R Z2220 u123 123),Z3614,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2229,Z3620⟩,⟨Z346,(R u82 Z1323 82),Z2476,(R Z3919 u76 76)⟩,⟨(R u93 Z658 93),Z1751,(R u127 Z2849 127),Z4014⟩,⟨(R u18 (R u1 Z840 1) 18),Z2029,Z3220,Z4122⟩⟩,⟨⟨(R u65 Z128 65),(R Z1180 u95 95),(R Z2271 u76 76),Z3745⟩,⟨(R u1 Z415 1),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3940⟩,⟨Z751,(R u34 Z1812 34),(R Z2909 u128 128),Z4038⟩,⟨Z917,Z2058,Z3328,Z4139⟩⟩,⟨⟨(R u65 Z225 65),Z1215,Z2343,Z3828⟩,⟨Z513,(R Z1443 u76 76),(R Z2645 u123 123),Z3964⟩,⟨Z782,Z1905,Z2969,Z4070⟩,⟨Z966,(R u34 Z2131 34),Z3464,(R Z4161 u117 117)⟩⟩,⟨⟨Z314,(R Z1260 u29 29),(R u127 Z2427 127),Z3881⟩,⟨(R Z561 u76 76),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2692,Z3983⟩,⟨Z805,(R (R Z1984 u47 47) u55 55),(R (R Z3096 u59 59) u64 64),Z4105⟩,⟨Z1021,Z2197,Z3553,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1153 u31 31) u55 55),Z2235,Z3641⟩,⟨Z378,(R Z1362 u31 31),(R Z2486 u128 128),(R Z3925 u76 76)⟩,⟨Z701,Z1777,Z2859,Z4020⟩,⟨(R u82 (R u65 Z866 65) 82),Z2042,(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4126 u109 109)⟩⟩,⟨⟨Z141,Z1187,(R u61 Z2284 61),Z3761⟩,⟨(R u65 Z440 65),Z1401,(R (R Z2616 u55 55) u59 59),Z3946⟩,⟨Z761,(R u98 Z1828 98),(R u61 Z2919 61),Z4042⟩,⟨Z940,Z2065,Z3339,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1222,Z2367,Z3832⟩,⟨Z524,(R u93 Z1490 93),Z2655,(R Z3971 u109 109)⟩,⟨Z786,(R u98 Z1936 98),Z2997,(R Z4074 u117 117)⟩,⟨(R u18 Z973 18),(R u98 Z2145 98),Z3489,Z4167⟩⟩,⟨⟨Z318,(R u93 Z1273 93),(R (R Z2456 u47 47) u64 64),Z3900⟩,⟨Z588,(R u34 (R u1 Z1663 1) 34),Z2697,Z3993⟩,⟨Z812,Z2007,Z3117,(R Z4109 u117 117)⟩,⟨(R u93 Z1051 93),Z2203,Z3572,(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨Z88,Z1158,Z2242,Z3684⟩,⟨Z401,(R (R Z1367 u31 31) u59 59),(R (R Z2537 u97 97) u117 117),(R Z3931 u76 76)⟩,⟨(R Z722 u94 94),Z1790,(R (R Z2883 u55 55) u64 64),Z4025⟩,⟨(R u82 Z903 82),Z2047,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4130 u109 109)⟩⟩,⟨⟨Z186,Z1197,(R Z2298 u47 47),Z3771⟩,⟨(R u65 Z449 65),Z1421,Z2623,Z3952⟩,⟨(R Z774 u95 95),(R u98 Z1839 98),Z2958,Z4046⟩,⟨Z951,Z2106,Z3399,Z4152⟩⟩,⟨⟨Z275,Z1226,Z2371,Z3858⟩,⟨Z551,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2670,Z3975⟩,⟨Z790,(R u98 Z1948 98),Z3013,Z4078⟩,⟨(R u82 Z998 82),(R u98 Z2157 98),Z3496,(R u82 Z998 82)⟩⟩,⟨⟨Z331,Z1285,(R Z2461 u64 64),Z3907⟩,⟨Z620,(R u34 (R Z1729 u2 2) 34),Z2755,(R Z3998 u109 109)⟩,⟨Z819,Z2011,(R (R Z3122 u123 123) u128 128),Z4113⟩,⟨Z1076,Z2214,Z3579,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1171,Z2255,Z3721⟩,⟨Z405,(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),(R Z3936 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1795 u97 97),Z2898,Z4030⟩,⟨(R u82 Z910 82),Z2054,Z3321,Z4135⟩⟩,⟨⟨(R u1 Z205 1),Z1210,Z2338,Z3794⟩,⟨(R Z484 u2 2),Z1429,Z2636,Z3960⟩,⟨Z778,Z1855,(R Z2962 u123 123),Z4065⟩,⟨Z961,(R u34 Z2119 34),Z3439,Z4157⟩⟩,⟨⟨Z300,Z1231,(R u127 Z2414 127),Z3863⟩,⟨Z557,Z1606,Z2682,Z3979⟩,⟨Z794,Z1965,Z3071,Z4085⟩,⟨(R u82 Z1009 82),(R (R Z2191 u47 47) u59 59),Z3540,(R u82 Z1009 82)⟩⟩,⟨⟨Z342,(R u18 Z1297 18),Z2468,(R Z3913 u117 117)⟩,⟨(R u93 Z647 93),(R u98 Z1740 98),(R Z2802 u117 117),(R Z4007 u117 117)⟩,⟨(R Z828 u76 76),Z2017,(R u63 (R u61 Z3135 61) 63),Z4118⟩,⟨(R u82 Z1103 82),(R Z2221 u123 123),Z3616,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,Z2230,Z3632⟩,⟨Z348,(R u82 Z1328 82),(R Z2482 u128 128),(R Z3921 u76 76)⟩,⟨(R Z666 u109 109),Z1763,(R u127 Z2850 127),Z4016⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,(R (R Z3224 u125 125) u128 128),Z4123⟩⟩,⟨⟨(R u65 Z129 65),(R Z1181 u95 95),(R Z2273 u76 76),Z3756⟩,⟨(R u1 Z420 1),Z1394,Z2594,Z3942⟩,⟨Z752,(R u34 Z1813 34),(R Z2910 u128 128),Z4039⟩,⟨Z926,Z2059,Z3333,Z4140⟩⟩,⟨⟨(R u65 Z226 65),Z1216,Z2344,Z3829⟩,⟨Z518,(R Z1444 u76 76),(R Z2646 u123 123),Z3966⟩,⟨Z783,(R u34 Z1912 34),Z2990,Z4071⟩,⟨Z967,(R u34 Z2134 34),Z3465,Z4163⟩⟩,⟨⟨Z315,(R u93 Z1262 93),(R u127 Z2428 127),(R Z3895 u76 76)⟩,⟨(R Z562 u76 76),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2693,Z3984⟩,⟨Z806,Z2002,Z3111,Z4106⟩,⟨Z1023,Z2198,Z3559,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1154 u31 31) u55 55),Z2236,Z3642⟩,⟨Z382,(R (R Z1363 u31 31) u59 59),(R Z2487 u128 128),(R Z3928 u76 76)⟩,⟨(R Z718 u94 94),Z1780,Z2878,Z4022⟩,⟨(R u18 (R Z900 u2 2) 18),Z2043,(R (R Z3228 u94 94) u125 125),(R Z4127 u109 109)⟩⟩,⟨⟨Z159,Z1190,(R u61 Z2286 61),Z3762⟩,⟨(R u65 Z443 65),Z1402,(R (R Z2619 u55 55) u59 59),Z3949⟩,⟨Z763,(R u98 Z1829 98),Z2946,Z4043⟩,⟨Z948,Z2076,Z3351,Z4145⟩⟩,⟨⟨(R u65 Z237 65),Z1223,Z2368,Z3848⟩,⟨Z529,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2656,Z3972⟩,⟨Z787,(R u98 Z1937 98),Z2998,Z4075⟩,⟨(R u18 Z982 18),(R u98 Z2148 98),Z3491,(R u18 Z982 18)⟩⟩,⟨⟨Z319,(R u93 Z1274 93),(R (R Z2458 u47 47) u64 64),Z3901⟩,⟨Z590,(R u34 (R u1 Z1668 1) 34),Z2699,Z3994⟩,⟨Z813,Z2008,(R (R Z3118 u123 123) u128 128),Z4110⟩,⟨(R u93 Z1057 93),Z2205,Z3575,(R u93 Z1057 93)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1159,Z2250,Z3688⟩,⟨Z402,Z1369,(R (R Z2539 u97 97) u117 117),(R Z3933 u76 76)⟩,⟨(R Z723 u94 94),Z1792,(R (R Z2884 u55 55) u64 64),Z4026⟩,⟨(R u82 Z906 82),Z2051,Z3317,(R Z4131 u109 109)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1200,Z2329,Z3784⟩,⟨(R u65 Z450 65),Z1424,Z2627,(R Z3956 u117 117)⟩,⟨(R Z775 u95 95),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z4047⟩,⟨Z952,(R (R Z2112 u97 97) u109 109),Z3412,(R Z4153 u117 117)⟩⟩,⟨⟨Z287,Z1227,Z2374,Z3860⟩,⟨Z554,Z1512,Z2679,(R Z3976 u117 117)⟩,⟨Z791,(R u98 Z1949 98),Z3015,Z4079⟩,⟨(R u82 Z1000 82),(R u98 Z2158 98),Z3500,(R u82 Z1000 82)⟩⟩,⟨⟨Z332,Z1288,Z2462,(R Z3908 u109 109)⟩,⟨Z622,(R u98 Z1735 98),Z2793,Z3999⟩,⟨Z823,Z2013,(R u63 (R u61 Z3125 61) 63),(R Z4114 u109 109)⟩,⟨(R u18 Z1077 18),(R Z2217 u123 123),Z3602,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1176 u95 95),Z2257,Z3722⟩,⟨Z406,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z3937 u76 76)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1796 u97 97),Z2901,Z4031⟩,⟨(R u82 Z912 82),Z2055,Z3324,(R Z4136 u117 117)⟩⟩,⟨⟨(R u1 Z212 1),Z1212,Z2339,Z3800⟩,⟨Z491,Z1433,(R Z2641 u123 123),Z3961⟩,⟨Z779,Z1866,(R (R Z2964 u123 123) u125 125),Z4067⟩,⟨Z962,(R u34 Z2122 34),Z3445,(R Z4158 u117 117)⟩⟩,⟨⟨Z308,Z1232,(R u127 Z2416 127),Z3864⟩,⟨Z558,(R (R Z1629 u31 31) u64 64),Z2683,Z3980⟩,⟨Z795,(R (R Z1979 u47 47) u55 55),(R (R Z3092 u59 59) u64 64),(R Z4093 u117 117)⟩,⟨(R u82 Z1010 82),(R (R Z2193 u47 47) u59 59),Z3542,(R u82 Z1010 82)⟩⟩,⟨⟨Z343,(R u18 Z1305 18),Z2470,Z3914⟩,⟨(R u93 Z650 93),(R u98 Z1742 98),(R u127 Z2837 127),(R Z4008 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,(R u63 (R u61 Z3136 61) 63),(R Z4119 u117 117)⟩,⟨(R u82 Z1108 82),(R Z2222 u123 123),Z3617,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1135,Z2231,Z3635⟩,⟨Z353,(R u82 Z1329 82),(R Z2484 u128 128),(R Z3922 u76 76)⟩,⟨Z671,Z1764,(R u127 Z2852 127),Z4017⟩,⟨(R u82 (R u65 Z862 65) 82),Z2039,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R Z2275 u76 76),Z3758⟩,⟨(R u1 Z423 1),Z1397,Z2604,Z3943⟩,⟨Z754,(R u98 Z1826 98),(R Z2911 u128 128),(R Z4040 u109 109)⟩,⟨Z934,Z2060,Z3335,Z4142⟩⟩,⟨⟨(R u65 Z231 65),Z1217,Z2345,Z3830⟩,⟨Z519,(R Z1445 u76 76),Z2647,Z3969⟩,⟨Z784,(R u34 Z1916 34),Z2992,Z4072⟩,⟨Z970,(R u34 Z2135 34),Z3467,Z4164⟩⟩,⟨⟨Z316,Z1265,(R Z2430 u109 109),Z3896⟩,⟨(R Z563 u76 76),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2694,Z3987⟩,⟨Z807,Z2005,Z3112,Z4107⟩,⟨Z1027,Z2200,Z3560,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1155 u31 31) u55 55),Z2240,Z3649⟩,⟨Z388,(R (R Z1364 u31 31) u59 59),Z2488,(R Z3929 u76 76)⟩,⟨Z719,Z1781,(R (R Z2880 u55 55) u64 64),Z4023⟩,⟨(R u82 Z901 82),Z2045,(R (R Z3229 u94 94) u128 128),(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨(R Z164 u2 2),Z1191,(R u61 Z2295 61),Z3763⟩,⟨(R u65 Z446 65),Z1404,(R (R Z2620 u55 55) u59 59),Z3950⟩,⟨Z765,(R u98 Z1836 98),Z2947,Z4044⟩,⟨Z949,Z2077,Z3352,Z4148⟩⟩,⟨⟨(R u65 Z238 65),Z1224,Z2369,Z3849⟩,⟨Z531,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2664,Z3973⟩,⟨Z788,(R u98 Z1942 98),Z3003,Z4076⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),Z3493,(R u18 Z983 18)⟩⟩,⟨⟨Z320,Z1277,(R (R Z2459 u47 47) u64 64),Z3903⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R u61 Z2705 61),Z3996⟩,⟨Z817,Z2009,(R (R Z3119 u123 123) u128 128),Z4111⟩,⟨(R u93 Z1063 93),Z2207,Z3577,(R u93 Z1063 93)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1167,Z2252,Z3716⟩,⟨Z403,Z1370,(R u34 (R u18 Z2551 18) 34),(R Z3934 u76 76)⟩,⟨Z724,(R Z1793 u97 97),Z2889,Z4027⟩,⟨(R u82 Z907 82),Z2052,Z3318,(R Z4132 u109 109)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1202,Z2332,Z3787⟩,⟨(R u65 Z452 65),Z1425,Z2632,Z3957⟩,⟨(R Z776 u95 95),Z1850,(R (R Z2960 u123 123) u125 125),Z4048⟩,⟨Z953,(R (R Z2115 u97 97) u109 109),Z3434,Z4154⟩⟩,⟨⟨(R Z296 u66 66),Z1228,Z2375,Z3861⟩,⟨Z555,Z1514,Z2680,Z3977⟩,⟨Z792,(R u98 Z1950 98),Z3016,Z4081⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3536,(R u82 Z1007 82)⟩⟩,⟨⟨Z335,(R u18 Z1293 18),Z2463,Z3909⟩,⟨(R Z643 u29 29),(R u98 Z1736 98),Z2794,Z4000⟩,⟨(R Z825 u76 76),Z2014,(R u63 (R u61 Z3126 61) 63),Z4115⟩,⟨(R u18 Z1082 18),(R Z2219 u123 123),Z3613,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1177 u95 95),Z2261,Z3724⟩,⟨(R u1 Z411 1),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z3938 u76 76)⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,(R Z2906 u128 128),Z4032⟩,⟨(R u82 Z914 82),Z2056,Z3325,Z4137⟩⟩,⟨⟨(R u1 Z213 1),Z1213,Z2341,Z3823⟩,⟨(R (R Z509 u66 66) u76 76),Z1438,(R Z2642 u123 123),Z3962⟩,⟨Z780,Z1867,Z2965,Z4068⟩,⟨Z963,(R u34 Z2125 34),Z3460,(R Z4159 u117 117)⟩⟩,⟨⟨Z309,Z1233,(R u127 Z2418 127),Z3866⟩,⟨(R Z559 u76 76),(R (R Z1631 u31 31) u64 64),Z2690,Z3981⟩,⟨Z796,(R (R Z1982 u47 47) u55 55),(R (R Z3093 u59 59) u64 64),Z4103⟩,⟨(R u82 Z1011 82),(R (R Z2195 u47 47) u59 59),Z3543,(R u82 Z1011 82)⟩⟩,⟨⟨Z344,(R u18 Z1306 18),Z2472,Z3916⟩,⟨(R u93 Z652 93),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 Z2840 127),Z4009⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,(R u63 (R u61 Z3138 61) 63),Z4120⟩,⟨(R u82 Z1109 82),Z2223,Z3618,(R u82 Z1109 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
