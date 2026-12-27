import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (lf 1368103) (lf 12027736546106405347334) (lf 123709890961617)) (node (node (lf 43433863553039) (lf 102265050841116) (lf 43433863553039) (lf 43433863553039)) (lf 4094009387) (lf 15906480331) (lf 129758144315562)) (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (lf 63225878470707) (lf 63227757748243) (lf 13872528070709319761976)) (node (lf 51129237069837) (lf 8120639529) (lf 66526963769417) (lf 3277107))) (node (node (node (lf 11208302727) (lf 3539307) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 5436416071) (lf 16242262243)) (node (node (lf 113811198697611) (lf 123155906297886) (lf 113811198697611) (lf 113811198697611)) (lf 26941189349415) (lf 12322848423588720590862) (lf 62129722695729)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 1089990970819895442) (lf 1056865)) (node (lf 17044242358287) (lf 1414162721943142426) (lf 51133398212635) (lf 3408193))) (node (node (node (lf 1812062219) (lf 3342709) (lf 1812062219) (lf 1812062219)) (lf 12416589993) (lf 8560262142083443769480) (lf 66528037642343)) (node (node (lf 88520417992841) (lf 117659958689846) (lf 88520417992841) (lf 88520417992841)) (lf 11745419407) (lf 62128917192781) (lf 63228563054643)) (node (lf 5972877333) (lf 12685058197) (lf 16443482325) (lf 3244303)) (node (lf 2214846493) (lf 103916332548252) (lf 53332555816989) (lf 3293515))) (node (node (node (lf 9887797121271134789642) (lf 85771570872336) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 10994736874783114616842) (lf 120410416439435) (lf 1080992019110232232)) (node (node (lf 3422740499) (lf 1523770) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 132506252353741) (lf 66528306159669)) (node (lf 87421711769747) (lf 12282388647) (lf 118761685926086) (lf 3309861)) (node (lf 270353) (lf 1441222253529661472) (lf 6510338139) (lf 3539287)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (lf 30239724199943) (lf 127008023060679) (lf 123709823844560)) (node (node (lf 25840603750407) (lf 123155772080156) (lf 25840603750407) (lf 25840603750407)) (lf 7315365933) (lf 14027432077) (lf 62129722712109)) (node (node (lf 116560313360530) (lf 128657491050586) (lf 116560313360530) (lf 116560313360530)) (lf 11289920813158069854226) (lf 120410953392339) (lf 136905574121688)) (node (lf 121506572230797) (lf 101717040857256) (lf 123709622509781) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (lf 1035927981128999046) (lf 7047159881) (lf 1612345848116297766)) (node (node (lf 113811198828687) (lf 136350046027806) (lf 113811198828687) (lf 113811198828687)) (lf 1360113478899417126) (lf 113813078204559) (lf 13577380161132188794928)) (node (node (lf 47832446984199) (lf 136355146301546) (lf 47832446984199) (lf 47832446984199)) (lf 4094107701) (lf 6241820755) (lf 3227907)) (node (lf 10551960965571011592206) (lf 12550758555) (lf 12765570287405265141786) (lf 3522881))) (node (node (node (lf 5033385995) (lf 3449251) (lf 5033385995) (lf 5033385995)) (lf 15637881001) (lf 50033081278475) (lf 66528037642313)) (node (node (lf 114910844559501) (lf 128655075131446) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688749) (lf 62128917192721) (lf 1666395090623021106)) (node (lf 1269787) (lf 1499191) (lf 1761367) (lf 3244315)) (node (lf 2214846481) (lf 1532063) (lf 123709890978005) (lf 3440975))) (node (node (node (lf 95118293082253) (lf 102264245534736) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 981897982156300426) (lf 58830516477995)) (node (node (lf 10134659219) (lf 126457662455886) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 123709085524113) (lf 136905641320629)) (node (lf 102814874558611) (lf 828762948696850582) (lf 118211594469526) (lf 3309863)) (node (lf 88521357631633) (lf 1679561) (lf 6376087639) (lf 3473755)))) (node (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (lf 10846928735012546469894) (lf 118211393151111) (lf 1859683)) (node (node (lf 81605370723237347941498886) (lf 136349911810076) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12685025453) (lf 8707854109071898132620) (lf 132507057873069)) (node (node (lf 5838659603) (lf 1785946) (lf 5838659603) (lf 5838659603)) (lf 133602810945683) (lf 120410819158163) (lf 136904768684216)) (node (lf 8117288054694580748428) (lf 1531963) (lf 136903762043081) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825606697) (lf 15638012103) (lf 128108608413863)) (node (node (lf 7600842271574581174410) (lf 117659421818926) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318524510375) (lf 114363102445710) (lf 132507057660081)) (node (node (lf 118208171532423) (lf 1966192) (lf 118208171532423) (lf 118208171532423)) (lf 93091568025198314593337364) (lf 7852499029) (lf 3326211)) (node (lf 88521357582479) (lf 4094124077) (lf 120960977617098) (lf 3227973))) (node (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (lf 32438747504683) (lf 12175328519691929477130) (lf 13282196226605859799080)) (node (node (lf 7674638247921714299016) (lf 113262180548666) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703087) (lf 132505178595533) (lf 133605898215603)) (node (lf 50031738724379) (lf 1396146674501828630) (lf 12617996333166656897094) (lf 3440927)) (node (lf 53328528793617) (lf 102266796621982) (lf 121510733389981) (lf 3342673))) (node (node (node (lf 918828891648401546) (lf 123154966773776) (lf 918828891648401546) (lf 918828891648401546)) (lf 129205167022219) (lf 5436448843) (lf 1630361895557480490)) (node (node (lf 10403111059) (lf 136353267253326) (lf 10403111059) (lf 10403111059)) (lf 1080961229026295952) (lf 8265082710607389065360) (lf 134706416484532)) (node (lf 120407194820755) (lf 3825655849) (lf 53332287348809) (lf 3359023)) (node (lf 88521290514576) (lf 1630279) (lf 6376054815) (lf 3342685)))) (node (node (node (node (lf 4764917767) (lf 3359083) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 963883583378350214) (lf 194621209395299)) (node (node (lf 113809185431687) (lf 102265185058846) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 44535523106831) (lf 130307833036972)) (node (node (lf 3691175943) (lf 133055940280416) (lf 3691175943) (lf 3691175943)) (lf 1089973376620331187) (lf 133605092909203) (lf 8658034785)) (node (lf 8117414157133615890572) (lf 32439015923739) (lf 1117012018962530504) (lf 3522875))) (node (node (node (lf 109962438189190) (lf 3424627) (lf 109962438189190) (lf 109962438189190)) (lf 11879653543) (lf 14027399305) (lf 1044962122311188646)) (node (node (lf 82209907429036952849072140) (lf 136351119769646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524477583) (lf 53331750412361) (lf 132506990543024)) (node (lf 963857191810515078) (lf 16443154611) (lf 14295916693) (lf 3514795)) (node (lf 10671579279) (lf 11658617006051033448476) (lf 120410617757850) (lf 3211591))) (node (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (lf 58827831894059) (lf 129207314784459) (lf 136904835915977)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 3288670225) (lf 114912858284177) (lf 1099011914909499570)) (node (lf 50029859659787) (lf 101717107957927) (lf 119311441748167) (lf 3178789)) (node (lf 6509830173) (lf 3825606689) (lf 1008927827197329564) (lf 3408215))) (node (node (node (lf 17043571204103) (lf 136349106503696) (lf 17043571204103) (lf 17043571204103)) (lf 1053944578930204810) (lf 7315529805) (lf 129207851638955)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 63225610018867) (lf 63227757764691) (lf 66527500640313)) (node (lf 6862900449933387776138) (lf 8120639543) (lf 8120901719) (lf 3506479)) (node (lf 1417385) (lf 47834057990151) (lf 106390194929471084095537232) (lf 3490145))))) (node (node (node (node (node (lf 141838208024582) (lf 3342691) (lf 141838208024582) (lf 141838208024582)) (lf 30239724216359) (lf 118211393167559) (lf 123709890961569)) (node (node (lf 25840603750411) (lf 113260167282716) (lf 25840603750411) (lf 25840603750411)) (lf 7315234859) (lf 13758980237) (lf 129207784521898)) (node (node (lf 117108525670547) (lf 1753174) (lf 117108525670547) (lf 117108525670547)) (lf 63225610002451) (lf 63228026183699) (lf 136905641238745)) (node (lf 85837127663781805736280084) (lf 991289) (lf 6510288969) (lf 3309875))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 819750800968704134) (lf 5973286983) (lf 1892455)) (node (node (lf 96217938911367) (lf 126454441230366) (lf 96217938911367) (lf 96217938911367)) (lf 26941189349391) (lf 12322848423038629232654) (lf 62129454063665)) (node (node (lf 30238650327047) (lf 136354877866086) (lf 30238650327047) (lf 30238650327047)) (lf 3825639475) (lf 1089990970954113170) (lf 3162371)) (node (lf 10551960966121102983190) (lf 12685107371) (lf 12765570287955625001034) (lf 3440961))) (node (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (lf 11879653513) (lf 1663051) (lf 62129454243913)) (node (node (lf 97317584773263) (lf 119858981978166) (lf 97317584773263) (lf 97317584773263)) (lf 792729753094504590) (lf 62127843418129) (lf 1666395641519816786)) (node (lf 5972877321) (lf 16443220149) (lf 14832803989) (lf 3490065)) (node (lf 18144022470673) (lf 103916332482716) (lf 53332555767837) (lf 3342667))) (node (node (node (lf 86321394720907) (lf 86871082516496) (lf 86321394720907) (lf 86321394720907)) (lf 10994736881380184383498) (lf 129206509461643) (lf 1117020816129196200)) (node (node (lf 5570224147) (lf 117661569302606) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 123709085556881) (lf 1675403390463148084)) (node (lf 87421711769739) (lf 12282388631) (lf 972895731106496662) (lf 3326245)) (node (lf 6509830161) (lf 1441222253261226016) (lf 6510338135) (lf 3359067)))) (node (node (node (node (lf 9799024774) (lf 3457383) (lf 9799024774) (lf 9799024774)) (lf 56628540203047) (lf 118210990497927) (lf 123709823844512)) (node (node (lf 43432789794823) (lf 126454307012636) (lf 43432789794823) (lf 43432789794823)) (lf 11879686315) (lf 15906611405) (lf 1639370194860736556)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 11289920815357093109778) (lf 133605092925651) (lf 136905574121656)) (node (lf 121508719763613) (lf 136351858475188) (lf 136903762043093) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 5973286921) (lf 1612345848116068390)) (node (node (lf 6420178585566483398790) (lf 1294366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1360113478899417102) (lf 114363102478534) (lf 13577380161131920359472)) (node (node (lf 118208171532435) (lf 1917034) (lf 118208171532435) (lf 118208171532435)) (lf 7852204085) (lf 7852433491) (lf 3260675)) (node (lf 88521357615255) (lf 846779546229620890) (lf 121510733439179) (lf 3547567))) (node (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (lf 15637749897) (lf 58829174300683) (lf 66528037642281)) (node (node (lf 114910844690577) (lf 131953610063926) (lf 114910844690577) (lf 114910844690577)) (lf 3288719401) (lf 101553310987325458780586000) (lf 134706483716307)) (node (lf 32437673631771) (lf 31339772796967) (lf 48934106587207) (lf 3522845)) (node (lf 270367) (lf 1499311) (lf 123709890977997) (lf 3457359))) (node (node (node (lf 112710479126669) (lf 113259361976336) (lf 112710479126669) (lf 112710479126669)) (lf 129204227498123) (lf 1053955576194228362) (lf 1630362445917470794)) (node (node (lf 10403094675) (lf 128656685744206) (lf 10403094675) (lf 10403094675)) (lf 797232803100295312) (lf 132505178546321) (lf 134706483601589)) (node (lf 120407060603027) (lf 1515577) (lf 1777753) (lf 3162411)) (node (lf 123705863954589) (lf 1745097) (lf 6376087631) (lf 3490139)))) (node (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (lf 10847144907794660253702) (lf 127007486173319) (lf 63229100089443)) (node (node (lf 87420906365067) (lf 1277980) (lf 87420906365067) (lf 87420906365067)) (lf 11879686285) (lf 1695823) (lf 130307900154029)) (node (node (lf 2080563207) (lf 126458870415456) (lf 2080563207) (lf 2080563207)) (lf 133602945163411) (lf 133604958691475) (lf 1056863)) (node (lf 8117414157133615939732) (lf 33539064487979) (lf 136904298930389) (lf 3359035))) (node (node (node (lf 1140924423) (lf 3539313) (lf 1140924423) (lf 1140924423)) (lf 3288670217) (lf 13490512009) (lf 127008828350631)) (node (node (lf 7600842271574581174406) (lf 119858445107246) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11879702699) (lf 113813011087502) (lf 132506789224625)) (node (node (lf 118209782210711) (lf 136355683172466) (lf 118209782210711) (lf 118209782210711)) (lf 12416622771) (lf 14564368595) (lf 3350935)) (node (lf 10805829783) (lf 4094124061) (lf 990912328639266970) (lf 3293509))) (node (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (lf 58827026571307) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 7674638256168252850316) (lf 117660227125306) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688721) (lf 114912858316945) (lf 134156727894226)) (node (lf 32437673615379) (lf 1396146674501730326) (lf 12617996333166656897046) (lf 3473695)) (node (lf 6509830175) (lf 4094107697) (lf 123709890928797) (lf 3162451))) (node (node (node (lf 918828892453707914) (lf 126453501706256) (lf 918828892453707914) (lf 918828892453707914)) (lf 837765199746654346) (lf 6241755211) (lf 130307900334283)) (node (node (lf 12013723795) (lf 1687630) (lf 12013723795) (lf 12013723795)) (lf 1080961228892078224) (lf 8855378520966094717072) (lf 136355885252788)) (node (lf 120407194820747) (lf 466999) (lf 66526963769431) (lf 3408175)) (node (lf 123156108132496) (lf 47834058006599) (lf 6375989279) (lf 3318163)))) (node (node (node (node (lf 4765048839) (lf 3391851) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 1035941177416278150) (lf 133606435250403)) (node (node (lf 113810124972175) (lf 113260301500446) (lf 113810124972175) (lf 113810124972175)) (lf 15906218125) (lf 43435743043599) (lf 131957301805228)) (node (node (lf 5838921751) (lf 136354475212896) (lf 5838921751) (lf 5838921751)) (lf 1089971177462849682) (lf 133605361344659) (lf 1056889)) (node (lf 1302559) (lf 1414163272303001642) (lf 1117015867454554312) (lf 3277117))) (node (node (node (lf 109962438246537) (lf 3539315) (lf 109962438246537) (lf 109962438246537)) (lf 12416524455) (lf 15638143177) (lf 127558852591782)) (node (node (lf 82209907429036952849072136) (lf 1425454) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702671) (lf 62128917192783) (lf 132506722107568)) (node (lf 963870386419851410) (lf 12685090997) (lf 14832836821) (lf 3547567)) (node (lf 10671546511) (lf 103916399665309) (lf 1810525) (lf 3293511))) (node (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (lf 58827026554891) (lf 120410282221707) (lf 136904835915945)) (node (node (lf 1812111379) (lf 128655343566906) (lf 1812111379) (lf 1812111379)) (lf 7583703081) (lf 132506252353743) (lf 133605831098546)) (node (lf 50031738740763) (lf 101717107957911) (lf 119311441748119) (lf 3195173)) (node (lf 2214830097) (lf 1441184869865881632) (lf 1008927827197264028) (lf 3424599))) (node (node (node (lf 43431850270727) (lf 1179664) (lf 43431850270727) (lf 43431850270727)) (lf 1053944579064422538) (lf 7315628109) (lf 129758144512202)) (node (node (lf 14161436819) (lf 128657222615126) (lf 14161436819) (lf 14161436819)) (lf 63225878454323) (lf 63227623530515) (lf 13872528070710125199448)) (node (lf 8043618171440365453450) (lf 466997) (lf 66526963769429) (lf 3522863)) (node (lf 1482921) (lf 56630151012359) (lf 106390194929471084095537184) (lf 3514795))))) (node (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (lf 56628003282983) (lf 127007486189767) (lf 123709890896033)) (node (node (lf 43432789794827) (lf 117658213859356) (lf 43432789794827) (lf 43432789794827)) (lf 4094042157) (lf 14832771277) (lf 1941613)) (node (node (lf 117110136348821) (lf 123159932829786) (lf 117110136348821) (lf 117110136348821)) (lf 63225878437907) (lf 12470512451469814947858) (lf 136905641107641)) (node (lf 88521223397517) (lf 136901614297269) (lf 8120967257) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (lf 1035927981531660455) (lf 7047028807) (lf 57731273252903)) (node (node (lf 113810124955783) (lf 128653464518686) (lf 113810124955783) (lf 113810124955783)) (lf 26941189316623) (lf 114912858300615) (lf 13577380161132188991568)) (node (node (lf 47830836371463) (lf 1884262) (lf 47830836371463) (lf 47830836371463)) (lf 4094074931) (lf 1744981) (lf 3187075)) (node (lf 10551960966121102983182) (lf 12550824107) (lf 12765570287955625000986) (lf 3473729))) (node (node (node (lf 5033287691) (lf 3375481) (lf 5033287691) (lf 5033287691)) (lf 15637815465) (lf 50033081294923) (lf 62129454243881)) (node (node (lf 97317584773261) (lf 123157516910646) (lf 97317584773261) (lf 97317584773261)) (lf 1450033) (lf 62128917192777) (lf 1666395641519816754)) (node (lf 10330573028833030750228) (lf 16443154581) (lf 16443416725) (lf 3522833)) (node (lf 2214846493) (lf 1532087) (lf 53332555702301) (lf 3359055))) (node (node (node (lf 95117487743115) (lf 95667175669776) (lf 95117487743115) (lf 95117487743115)) (lf 129204361732267) (lf 129207314768011) (lf 1117024664621220008)) (node (node (lf 3422773267) (lf 119860592590926) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 132505178579089) (lf 1675405039931916340)) (node (lf 102815008792731) (lf 100617327796375) (lf 118761685926038) (lf 3162407)) (node (lf 794657) (lf 696393) (lf 6510338127) (lf 3391835)))) (node (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (lf 56628003266567) (lf 127007083520135) (lf 123709823778976)) (node (node (lf 43433863536647) (lf 128653330300956) (lf 43433863536647) (lf 43433863536647)) (lf 12684992683) (lf 14832738445) (lf 1639371844329504812)) (node (node (lf 2080563219) (lf 133055537627226) (lf 2080563219) (lf 2080563219)) (lf 133602945179827) (lf 118211795902611) (lf 136905573990584)) (node (lf 121508719730829) (lf 136351858475176) (lf 123709622509769) (lf 3473719))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 14027399367) (lf 1612345298024710182)) (node (node (lf 7600770206283894702214) (lf 100067235512366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1360113478899384334) (lf 936862535504150670) (lf 132507057856721)) (node (node (lf 118209782145171) (lf 133057014022256) (lf 118209782145171) (lf 118209782145171)) (lf 4094074901) (lf 6241853525) (lf 3285391)) (node (lf 88521357615247) (lf 1548349) (lf 121510733439131) (lf 3178821))) (node (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (lf 8560118009301034123400) (lf 58829979607051) (lf 13282160193960348811304)) (node (node (lf 6493974569610265067656) (lf 136351656640566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 134706483716275)) (node (lf 50029859676187) (lf 31339772796951) (lf 48934106587159) (lf 3359007)) (node (lf 6509830175) (lf 1499295) (lf 123709890977949) (lf 3490127))) (node (node (node (lf 774704907479523466) (lf 117657408552976) (lf 774704907479523466) (lf 774704907479523466)) (lf 129205167055019) (lf 1053962173263995018) (lf 1630362445917470762)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 1080961229026328744) (lf 132506252353681) (lf 136905641074869)) (node (lf 102814874558603) (lf 3825655861) (lf 53332287348821) (lf 3244331)) (node (lf 123705863954577) (lf 1745101) (lf 6376087583) (lf 3539291)))) (node (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (lf 10847144912192706764806) (lf 127008023044231) (lf 194620672491619)) (node (node (lf 113809185431691) (lf 95668115193886) (lf 113809185431691) (lf 113809185431691)) (lf 15906250925) (lf 44535523139655) (lf 132507057627309)) (node (node (lf 3691241495) (lf 128657893703776) (lf 3691241495) (lf 3691241495)) (lf 133603213598867) (lf 133605361377491) (lf 25636634718)) (node (lf 8117414157133615939724) (lf 33539064487963) (lf 136904298930377) (lf 3391803))) (node (node (node (lf 92918464454791) (lf 3359091) (lf 92918464454791) (lf 92918464454791)) (lf 7046832169) (lf 14564335817) (lf 127558852821190)) (node (node (lf 7600842271574514024582) (lf 123156980039726) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 97318524510351) (lf 1712209) (lf 132506990739664)) (node (node (lf 118209782145159) (lf 1982578) (lf 118209782145159) (lf 118209782145159)) (lf 12685058227) (lf 14832804051) (lf 3449251)) (node (lf 10805829775) (lf 33539064504349) (lf 120960977617050) (lf 3342661))) (node (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (lf 58827831877675) (lf 129206509478091) (lf 132506789404873)) (node (node (lf 7674638256168252850312) (lf 119859250413626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702993) (lf 123709085573321) (lf 134156727894194)) (node (lf 50029859659795) (lf 1396146124410372118) (lf 12617996333166656798742) (lf 3490079)) (node (lf 2214830097) (lf 4094107681) (lf 123709890863261) (lf 3342675))) (node (node (node (lf 1171471) (lf 128652524994576) (lf 1171471) (lf 1171471)) (lf 1053944579064430763) (lf 7315497035) (lf 130307900334251)) (node (node (lf 14161207443) (lf 119861129461846) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 8855446076609772716176) (lf 2039929)) (node (lf 120409073901723) (lf 8120639543) (lf 6510288983) (lf 3440943)) (node (lf 368681) (lf 56630687899719) (lf 1843297) (lf 3375457)))) (node (node (node (node (lf 9597689991) (lf 3441003) (lf 9597689991) (lf 9597689991)) (lf 127005875364007) (lf 1035945575462789254) (lf 15705358563)) (node (node (lf 113811198713999) (lf 117658348077086) (lf 113811198713999) (lf 113811198713999)) (lf 8707709976289488486540) (lf 12322848423588720623686) (lf 1974385)) (node (node (lf 30238650327059) (lf 1835104) (lf 30238650327059) (lf 30238650327059)) (lf 1089973376486105234) (lf 981902380739747986) (lf 8657969249)) (node (lf 18144022454287) (lf 1414163272303001626) (lf 1794139) (lf 3350935))) (node (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (lf 11342766217) (lf 14564270217) (lf 127008761233574)) (node (node (lf 97316511015053) (lf 102266795671606) (lf 97316511015053) (lf 97316511015053)) (lf 11745452199) (lf 53331750412305) (lf 1990771)) (node (lf 963870385950048390) (lf 12416622741) (lf 16443449557) (lf 3383707)) (node (lf 720663361889681550) (lf 103916399599773) (lf 53332555817045) (lf 3342663))) (node (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (lf 58827831861259) (lf 129206375243915) (lf 136905372803273)) (node (node (lf 3422724115) (lf 131953878499386) (lf 3422724115) (lf 3422724115)) (lf 7583703057) (lf 123709085573265) (lf 2007157)) (node (lf 85231410240267290920763402) (lf 12416639143) (lf 119311441649815) (lf 3227941)) (node (lf 53328528777233) (lf 1441222253529727024) (lf 995415378645057692) (lf 3473751))) (node (node (node (lf 25840603766799) (lf 86871887822876) (lf 25840603766799) (lf 25840603766799)) (lf 1417261) (lf 14027432139) (lf 129758144512170)) (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225475784723) (lf 63228026216531) (lf 13872528070710125199416)) (node (lf 8043618172539877081226) (lf 8120639541) (lf 6510288981) (lf 3211569)) (node (lf 1482925) (lf 56630687883271) (lf 106390194929471084095471648) (lf 3539297))))) (node (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 113812943986823) (lf 123709622460577)) (node (node (lf 43433863536651) (lf 119857237147676) (lf 43433863536651) (lf 43433863536651)) (lf 7315267629) (lf 15906513101) (lf 62129722712141)) (node (node (lf 116558702747794) (lf 126458467762266) (lf 116558702747794) (lf 116558702747794)) (lf 11289668611578937106450) (lf 12470512453668838203410) (lf 136904835801273)) (node (lf 121506840682651) (lf 136901614297257) (lf 8120901705) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 7047094345) (lf 1612345848116297798)) (node (node (lf 113811198697607) (lf 131951999451166) (lf 113811198697607) (lf 113811198697607)) (lf 25841409253391) (lf 114912858267791) (lf 13577380161132188991536)) (node (node (lf 47832447049751) (lf 131957099724906) (lf 47832447049751) (lf 47832447049751)) (lf 7852171315) (lf 5973385299) (lf 3195139)) (node (lf 10551960966121102950414) (lf 12550824091) (lf 12765570287955624935450) (lf 3506497))) (node (node (node (lf 2885902347) (lf 3424633) (lf 2885902347) (lf 2885902347)) (lf 12416524425) (lf 58829979639883) (lf 66527500754985)) (node (node (lf 114909770817677) (lf 126456051843126) (lf 114909770817677) (lf 114909770817677)) (lf 3288719405) (lf 62127843385361) (lf 1666395641519685682)) (node (lf 10330573028833030750216) (lf 9002857885867424759956) (lf 9003002018649834406036) (lf 3522841)) (node (lf 53328528793629) (lf 1532079) (lf 12839352759550854397980) (lf 3408207))) (node (node (node (lf 112709673787531) (lf 100065222246416) (lf 112709673787531) (lf 112709673787531)) (lf 102815948431499) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 5570256915) (lf 123159127523406) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 132506252353737) (lf 136905641320661)) (node (lf 120407194837147) (lf 12282290327) (lf 118761685827734) (lf 3211559)) (node (lf 6509830161) (lf 178126521466952) (lf 6510338079) (lf 3440987)))) (node (node (node (node (lf 1006706695) (lf 3539303) (lf 1006706695) (lf 1006706695)) (lf 56628540137479) (lf 127008023109831) (lf 123709555343520)) (node (node (lf 43433863667727) (lf 131951865233436) (lf 43433863667727) (lf 43433863667727)) (lf 15906218155) (lf 15906480269) (lf 132507057873101)) (node (node (lf 3691175955) (lf 136354072559706) (lf 3691175955) (lf 3691175955)) (lf 133603213615283) (lf 133605361361107) (lf 1121530463204868280)) (node (lf 6936696433977169445004) (lf 136351858458792) (lf 136904298930391) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 14564270279) (lf 128108608643271)) (node (node (lf 7600842263877932630150) (lf 113261375242286) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1360112928808026126) (lf 114363102478478) (lf 132507057856689)) (node (node (lf 100615985488007) (lf 136355548954736) (lf 100615985488007) (lf 100615985488007)) (lf 7852236853) (lf 7852466261) (lf 3293443)) (node (lf 10805829787) (lf 4094124085) (lf 120410684874907) (lf 3195205))) (node (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (lf 1400875) (lf 12175328513094859710474) (lf 13282196222757367775272)) (node (node (lf 7674566190327676371080) (lf 1490998) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719377) (lf 123709085573325) (lf 134706483585203)) (node (lf 32437539397643) (lf 1396146674501828646) (lf 48934106488855) (lf 3408159)) (node (lf 2214846481) (lf 1433759) (lf 121510733455517) (lf 3539279))) (node (node (node (lf 918820095555379338) (lf 119856431841296) (lf 918820095555379338) (lf 918820095555379338)) (lf 129204361715851) (lf 1679437) (lf 1630362445917274154)) (node (node (lf 14161191059) (lf 133054732320846) (lf 14161191059) (lf 14161191059)) (lf 1080961229026328720) (lf 8855446076609906966728) (lf 136355885498580)) (node (lf 120407060603019) (lf 66524279136309) (lf 66526426882133) (lf 3309867)) (node (lf 123705863938193) (lf 14228750536) (lf 6376054863) (lf 3244381)))) (node (node (node (node (lf 2617434119) (lf 3342697) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 1035945575865450695) (lf 194621209362531)) (node (node (lf 87420906365063) (lf 100066161770526) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 44535523139599) (lf 131957302051020)) (node (node (lf 5838725143) (lf 131956428636256) (lf 5838725143) (lf 5838725143)) (lf 837769598330101906) (lf 120410953375891) (lf 8658034801)) (node (lf 8117414155484147122316) (lf 33539064422427) (lf 1008925627905638600) (lf 3506491))) (node (node (node (lf 92368641532038) (lf 3391859) (lf 92368641532038) (lf 92368641532038)) (lf 7046897705) (lf 15638077641) (lf 127558852821158)) (node (node (lf 1187857) (lf 131953073193006) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 53331750412365) (lf 132506990739632)) (node (node (lf 819742003734659206) (lf 2031736) (lf 819742003734659206) (lf 819742003734659206)) (lf 12148170901) (lf 16443416787) (lf 3482023)) (node (lf 10671579287) (lf 4094074909) (lf 120960977551514) (lf 3162439))) (node (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (lf 32438747488267) (lf 113813212455051) (lf 132506789404841)) (node (node (lf 7674638256168252833928) (lf 123157785346106) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703085) (lf 132505178595529) (lf 134156727763122)) (node (lf 32437673615371) (lf 12416639155) (lf 12617996332616565440534) (lf 3522847)) (node (lf 270365) (lf 4094042145) (lf 1008927827197329612) (lf 3359063))) (node (node (node (lf 17043571204107) (lf 131951059927056) (lf 17043571204107) (lf 17043571204107)) (lf 1053937981860438154) (lf 6241787981) (lf 130307900137643)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 1728595) (lf 66528306077785)) (node (lf 120409073868939) (lf 66524279136297) (lf 5973401673) (lf 3457327)) (node (lf 160532187676712) (lf 56630687948871) (lf 53332555800657) (lf 3440993)))) (node (node (node (node (lf 10134560903) (lf 3457387) (lf 10134560903) (lf 10134560903)) (lf 127005338427527) (lf 1646665) (lf 16242229475)) (node (node (lf 113810124955787) (lf 119857371365406) (lf 113810124955787) (lf 113810124955787)) (lf 1433647) (lf 12322848423588720623630) (lf 62129722695761)) (node (node (lf 47830836371475) (lf 128658296356966) (lf 47830836371475) (lf 47830836371475)) (lf 1089973376620322962) (lf 1089988771796639890) (lf 1056881)) (node (lf 18144022421519) (lf 1414163272302936090) (lf 51133398278171) (lf 3375425))) (node (node (node (lf 1812045835) (lf 3309941) (lf 1812045835) (lf 1812045835)) (lf 15637749927) (lf 15638012041) (lf 1908841)) (node (node (lf 114908697059469) (lf 113261912113206) (lf 114908697059469) (lf 114908697059469)) (lf 96218744414351) (lf 62127843434513) (lf 64329148424243)) (node (lf 963870386419851398) (lf 16443187381) (lf 14564368533) (lf 3326221)) (node (lf 1318945) (lf 103916332548268) (lf 53332555817037) (lf 3162443))) (node (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 10994520702001000833034) (lf 129207314800843) (lf 136905372803241)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 132505178595473) (lf 66528306159701)) (node (lf 85232590957988797898440714) (lf 12416639127) (lf 118211661586583) (lf 3260709)) (node (lf 6509830173) (lf 1441222253529727008) (lf 1008927826794610844) (lf 3490135))) (node (node (node (lf 43432789811215) (lf 100066027552796) (lf 43432789811215) (lf 43432789811215)) (lf 3288703019) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 3557007381) (lf 133055269191766) (lf 3557007381) (lf 3557007381)) (lf 32439284424723) (lf 50033618214931) (lf 13872528070710125068344)) (node (lf 1286173) (lf 466985) (lf 8120901717) (lf 3162419)) (node (lf 12081004712) (lf 12027664488512367419398) (lf 106390194929471083827036192) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22d249cc5150ac1 0x219245ac87105a6 0x1272432c2dd05a2 0xfba49dc4bb0bca) (w 0x12d4257493d886a 0x12cc21684ae927f 0x250e03e82aa9283 0x1d32402c8551009)) (q (w 0x25163cf874d90aa 0x1e7a4a3c8490ee9 0x161448b494990aa 0x56c0d1494b925e) (w 0x253e02a80aa929b 0x1ea24a8c4d3095d 0x1ce43d347a98e76 0x211a4a9c75507c6))) (q (q (w 0x25563d188479092 0x235a4abc2dd07c5 0x186c31a495982b6 0x257642a877092b7) (w 0x257e0e985e70bfd 0x1fd24b0c6410df5 0x25960d389638e9a 0x1cf639e88530e29)) (q (w 0x214a4b3c8551089 0x1c543fa896990aa 0x21124b6c5ff12d7 0x21543c9496f900a) (w 0x229c26488628f27 0x25ce39b880a92e3 0x25a442249758c5a 0x25844bbc71512d3)))) (q (q (q (w 0x1dc64a4877092c3 0x16c24b3c9670f0d 0x8fc332497988be 0x25f601284b092f7) (w 0x12c44bfc47d1279 0x134c26c83ee9303 0x261622b83ee9307 0x20924c3c73b0ead)) (q (w 0x7dc345875d1086 0x1d0e3fd87429313 0x82c154498b9062 0x263e365867a931b) (w 0xf8a4c8c95d1055 0x217438a499385a2 0x1c5439d885e932b 0x20bc3a947578eae))) (q (q (w 0x49c4a649978eee 0x223a4ccc5e303a6 0xfc4258499b8766 0x13240f185fe933b) (w 0x17842f188f483c7 0x23dc2f48904933f 0x56c0d2499f933e 0x26064c084b29343)) (q (w 0x268e2f085e7113d 0x268c48285ed1141 0x269e12c82aa934b 0x21c244ac8951132) (w 0x1aaa4d4c1d3039e 0xf8c2ff86f98df2 0x26ae3cf87f51056 0x12c24d6c3150015))))) (q (q (q (q (w 0x21343bf49af89ba 0x1dfe0fb83090eb2 0x1bca4d8c375069d 0x8401c49b3867e) (w 0x10b421a8566936b 0x106c26883ee936f 0x265c0d249b9885a 0x26f619983169377)) (q (w 0x25fa4dfc7930f3d 0x182c30689c18a66 0x18da4e1c5b70b6a 0x136c30749c5843a) (w 0x27263fd87f8938f 0x20bc3e549cb8f4e 0x183a4e6c85b0f97 0x1fec3e649cf89ce))) (q (q (w 0x1e2a4e8c7790f9b 0x258c2fe49d38e6a 0x275e2f4889e93ab 0x27660b5816f0015) (w 0x1fd43f1c8550fc5 0x1e5e39c879693b7 0x1d3c4eec8510f29 0x1e5e3cb87ea93bf)) (q (w 0x2a4f0c9d911a9 0x27844f1c16902da 0x24442f4890293c3 0xf9c39987b493cb) (w 0x13541f749e78ec6 0x27ae20784aa93d3 0x1c524f6c5cb13d1 0x2a4472485990b2)))) (q (q (q (w 0x17bc47a49ef9166 0x27c47249f18bd6 0x1cdc3bb49f38016 0x27de3d282ad13eb) (w 0x27e6005809f11cd 0x23da4fdc09f0015 0xd4a4fec5e50bde 0x133c1f749ff86d6)) (q (w 0x22ac2f889029403 0x226c2f888e29407 0x17cc2f7889c940b 0x17844884a05940a) (w 0x21543c34a07923a 0xd4c504c79f0f0f 0x283639c878e9417 0x1f6a507c75506a6))) (q (q (w 0x28463a887db9092 0x21543eb4a138aaa 0x28564e987508faf 0x285e3aa8a0d06a9) (w 0x1c543bb882f10b5 0x1dea50cc2ad0eef 0x1f84156877b8e76 0x23042b988cc9437)) (q (w 0x1f5c3fa4a1d918a 0x1ce639c8754943f 0x1d5646283751235 0x1d7c185872d0f01) (w 0x28863d683e68e5b 0x1cce0fb87330ec5 0x16d23b1c4610b6d 0x25743fa4a2381ea)))))) (q (q (q (q (q (w 0x178c4694a25855a 0x145c2b24a2791ae 0x28ae13686809453 0x19f2516c0f70015) (w 0x27dc1f04a2f8c36 0x1f1642a87c49463 0x21443f24a338fea 0x16943ecc7d9146b)) (q (w 0x28e63298930946f 0x100c2584a3b924a 0x28fe404862a947b 0x23cc520c4db1261) (w 0x29163e587529487 0x1cd451f4a478942 0x1c5c38e891a8e6b 0x29264b987dc947f))) (q (q (w 0x2aa3c5c9470f15 0x251e25884ab00ae 0x1834255847f07dd 0x293650981a69497) (w 0x1f22525c4cf1495 0x275c44e4a4f9092 0x17c42f688f493af 0x11842d849d793ae)) (q (w 0x294e1d9889294a3 0x1c541f0894910a5 0x22a42f6890e9293 0x254e4a981a694ab) (w 0x245252bc6131149 0x265c0d34a598c26 0x26e435d4a5b855a 0x994349867e9373)))) (q (q (q (w 0x1a5435a467f88aa 0x297e286856494bb 0x298611c823f0d75 0x69a42ec7fb10b9) (w 0x1c644974a638eae 0x1aea51fca3f122e 0x13d2532c4350876 0x12c4259843508fa)) (q (w 0x29a639b882c94cf 0x2062535c4870d35 0x104c258481990aa 0xe340fd838a94db) (w 0xe3616783e28717 0x1c4c16789f707c5 0x29be27b85b893ef 0x11b241cc8491071))) (q (q (w 0x12c42598a7188fa 0x20d642a883494e7 0x21ba53ac24105d5 0x27bc04d820b13ee) (w 0x1d42f285e111ca 0x230c105890693df 0x29e610589f694ef 0x1e2253dc50907dd)) (q (w 0x1c0253ec83710a2 0x26fc1ce4a7f908a 0x1e2c1a74a8187be 0x2a0e1808259055e) (w 0x2a1647385eb1209 0x1d64543c84d0e45 0x96c544c1f70006 0x1b7c37f4a8b84a6))))) (q (q (q (q (w 0x20de4288836951b 0x19aa547c259055d 0x1dc41f04a918886 0x1c8c00147718556) (w 0x10b420e47238e4a 0x2a4e01684b08e4b 0x2a561a989670e01 0x1c962598725095d)) (q (w 0x1dce3ca88510ee5 0x22e23cac9bf073d 0x23ba54bc8df04b2 0x22fa54cc9190bca) (w 0x247254dc8c50bca 0x239254ec8f30bca 0x2a1654285e10bca 0xfba2b1c3f10ac5))) (q (q (w 0x1cec3cc4a9f89ae 0x1e66105862c8e77 0x1a0a3c6c7370f19 0x12ca550c05900b6) (w 0x15c3414aa388be 0x178c4714aa580aa 0xdd41f14aa791ce 0x29fe3208a7e9553)) (q (w 0x2aae26482d30d55 0x1e92556c6410e01 0xecc54047378e6e 0x1cdc4164a818e26) (w 0x2abe18088d68e6f 0x2a9a558c3011501 0x28241a849fd93fa 0x20bc40f4aa787be)))) (q (q (q (w 0x1e363c6880a9567 0xe72405c62d069e 0x9643374ab58602 0x206e428881a8cdf) (w 0xe6a55bc5370a3d 0x26441554ab98e76 0x2aee10086389323 0x2944fc85e113e5)) (q (w 0xd3a4f9ca850926 0x178448349f98416 0x17944744abd9226 0x21343e94abf9226) (w 0x1bfa560c7ad0fa7 0x21343df4ac38dba 0x27b62e489ec8f7f 0x16e2562c4db0c11))) (q (q (w 0x1c4c4ab4ac788be 0x22dc167887692af 0x2b2614f82d1116f 0x2ab245bc865116d) (w 0x16241f74aad8e26 0x2b2e2b485650806 0x15a42b2842f0835 0x16342018566959b)) (q (w 0x18242528566959f 0x2b2c1f785330a6a 0x14542dc4ad1959e 0x2126424880895a7) (w 0x16da56ac40f0965 0x14c2574ad78b96 0x2b6e2e583ee95b3 0x182a56ec5cb0b61))))))) (q (q (q (q (q (q (w 0x14ec1f74adf83e2 0x12144db856515c3 0x2b9605484ae95c7 0x1822573c4030955) (w 0x10bc2b24ae98b92 0x2bb623f85b495d7 0xbca577c4370c11 0x27042b342f383fa)) (q (w 0x1ae412286629383 0x16341f74af18d6a 0x10442b44af38b12 0x2bde0f5860c95eb) (w 0x2be61f7853b0b69 0x1e2e1a9878b0551 0xe3a57dc59507dd 0x6d4306438f83f2))) (q (q (w 0x2bfe29a83ee95fb 0x1c24388833f0de1 0x2c0e2e48ada9603 0xbba582c1b5095d) (w 0x2b8a177c2f103f2 0x100c2db848515fe 0x2c1e0d9860e85e3 0x1582584c1f90711)) (q (w 0x6cc3054b0b894a 0x18ac3c68352961b 0x2c3e19983888f1b 0x1c2438682490cc1) (w 0x2c4e2998b0c9623 0x1aa2500c4d51401 0x136c25549919322 0xc54387ac962b)))) (q (q (q (w 0xbfc54447ad87ce 0xd0c3794a8785ee 0x159429a860a962f 0x2c6e27383ee9633) (w 0x2c7646185eb117d 0x2c7e30784850c15 0x2c861f483ed0b32 0x27c447285e911c5)) (q (w 0x279e4f381f693e3 0x2c8e30684350c15 0x2c9643685ef10d5 0x2c9e47e85ef11d9) (w 0x1062594c0f50279 0xfb42ed4b2b885e 0x13242ff45d98bb2 0x6f402d84b28bb7))) (q (q (w 0x1fec4184b2d813e 0x2cc628a8564965f 0x16d4599c5410da5 0x117c2554b358a1e) (w 0x1c24124870c966f 0x2bae57585689673 0x28261a88a0907c5 0x7da59dc07d10cd)) (q (w 0x1234068472d8e5a 0x4d40054b3d890a 0x2bb42dc4b3f825a 0x17c408b81a295db) (w 0x2d0e319861e9683 0x1bfa5a2c8510e9d 0x17ea4b4c71512d2 0x28d442b4b4792d6))))) (q (q (q (q (w 0x2d2e38a85a31693 0x111622284490f59 0x112621b842d0c75 0x15925a6c61b0da5) (w 0x16c2354b4f8b1e 0x69a5a8c5b50b62 0x13ca5a9c351142a 0xfac304860b03de)) (q (w 0x122c34c4b5587da 0x19c41cc86c896af 0x157c2ae854696b3 0x8c219803896b7) (w 0x1aea5afc24716bb 0x2d143f24b618ca6 0x56c2d3894d0fcb 0x216e42d8714968b))) (q (q (w 0x18fc35d4b63905e 0xf8c38082c516cb 0x164c57d4b678706 0x2c6e2708b1a95f7) (w 0x2da6223814d0b4d 0x1aec35a829516ad 0x1fac3fd899496af 0x207c41787e896d7)) (q (w 0x207e22386710b46 0x694417c9630bfd 0x68a5b6c07f097a 0x14242344b6f8296) (w 0x103c2b44b7187de 0x12c4013894696e7 0x2b6602d8ad896eb 0x113c398879d0f85)))) (q (q (q (w 0x26c25847c38006 0x1fe659787f896ef 0x1f7a597c2f50dad 0xd42506c351141a) (w 0x1a440ff4b79942a 0x154c50881a696f7 0x20be41781a296fb 0x68a5bfc4bb0d49)) (q (w 0x2e060938a139426 0x8645c1c6570c6d 0x2e1e25c85fe970b 0x155438a885d0fbd) (w 0x2e263ab894c90bb 0xf9a42bc8570e29 0x86c5c147b58f6a 0x68a5c1c1ff0d36))) (q (q (w 0x26f43864b8b8eae 0x2e3e3568708971b 0x1f7a416cb631059 0x49c42e47df8ff6) (w 0x2d8e004827290bb 0x1cec42f4b91862e 0x2e5638a83a11727 0x1e425cbc4630015)) (q (w 0xd4442f87918f56 0xb42b24b998e2a 0x7945a34b9b8ac2 0x12bc01484aa973b) (w 0x17e64b585f8973f 0x2e7a5d0c3330e19 0x6fc3064ba389b6 0x2e9e3c88354974b)))))) (q (q (q (q (q (w 0x2ea65cd841b0ac1 0x2eae2558b9f0839 0x1aa25d6c3870e21 0x163c5884baf8976) (w 0x2ece2c786089763 0x68a5dac5990c11 0x121c3044bb7824e 0x1fcc41f4bb98916)) (q (w 0x2eee1f386e30f66 0x154a5dec6410c4d 0x1c423fbc7f70fb6 0x2efe32d86370476) (w 0x18da5e0c3570da9 0x1b525e1c65b0432 0x10625e2c6e9061a 0xf9a5e3c469000a))) (q (q (w 0x12ec2fc47b18f62 0x18dc01784188bf3 0x18f25e5c6351793 0x25ec31e4bcd8826) (w 0x194c384497b8c6a 0x2f4629b8708979f 0x17f25e9c15b0741 0x214c42a87f5039a)) (q (w 0x11545d548538e2a 0x2f561f78a0110ab 0x1b5a56ec45915b9 0x169a5ebc6e9061a) (w 0x1ecc1f34bd982b6 0x2f6e22c85b08f67 0x1b4c36d83390de5 0x25de4bb870097bb)))) (q (q (q (w 0x1ba436b4bdf86f2 0x2f8e2c78ba897c3 0xf9a5d0cba10dad 0x1fec3f54ac19582) (w 0x1fee0bb85b88fd7 0xd425c9cb930e29 0x2e4c1ce4be5824e 0x2f9e2c48ba89727)) (q (w 0x19f433d805d08d1 0x2026527880897d3 0x293e38a8b490b49 0x2d26306853b0c1d) (w 0x12725f5c5c912f1 0x103c2b04bed87ee 0x2fc632986b497df 0x6924e6c9cd0e29))) (q (q (w 0xdcc1f14bf380fe 0x1fc52381a497eb 0x8f611e89b4948f 0x257a4d2c9f31349) (w 0x17b44a6495f8e42 0x78e38e81e2929b 0x2d522edc71d0bb5 0x27bc4d149b58ba6)) (q (w 0x27be2f98b6c9347 0x291a417c5e7105d 0xfa452549f38be6 0x26ae38d89aa948f) (w 0xa397c72f0005 0x1c9c00147318e62 0x1ca639480028e4f 0x7da001c72b0005))))) (q (q (q (q (w 0x1d6c0fb472b8eb2 0x1d6e3ae81f68eb3 0x7da3aec75f03ed 0x1e1419841f78ec2) (w 0xf9e3d783e68663 0xcc238ac85f0e29 0x1eac3a2433190a2 0x1d1e3d587468e8b)) (q (w 0x1ffa3a5c7ab0e95 0x21343db475f909a 0x1d9642687648ec3 0x1c9a3b5c84d0ed5) (w 0x213c3ac4727909e 0xf9e42783e68eb3 0x1d6a394c8430e51 0x210c3d8475b9086))) (q (q (w 0xe41480028f0b 0x1eea3aec8290eb9 0x1fcc3e047ab8fe6 0x1cbe3f9872e8f5f) (w 0x1cfa3d8c7f30f65 0x1e74398473f8f3a 0x1e762f88bb68e63 0x27ba3d9c5ed1689)) (q (w 0x17c442e47b783a2 0x1f0652486268f77 0x14723f9c47f0c11 0x1ffe07d800b082a) (w 0x1aea414c44717d9 0x1a6414a81f90cc6 0x26f2426caf11087 0xecc1ef435b86b6)))) (q (q (q (w 0x147407d86d4909f 0x217624586b890a3 0x1e7a42fc61d17b9 0x1cbc3c149ef8e7a) (w 0x292e2298baa9493 0x2cca5a2c79106a1 0x14dc36d4b338a6a 0x29140d24b558daa)) (q (w 0x1f642d44b6d8946 0x2fb602b846c976f 0x1a625fbc4b10956 0x2fe635a86bb052a) (w 0x1cc25fdc1af0b69 0x69c5fec125023e 0x30063738bce97ff 0xfce1fc83f30f59))) (q (q (w 0x1472601c9ef07c5 0x1bcc36b4c0581ea 0x30263988802980f 0x138c605c1ef0c19) (w 0x25543804c0d8baa 0xb1431f8c0f87c6 0x1f52608c6b90d6a 0x13dc36b4c138e62)) (q (w 0x80431d4c1585ea 0x194c5ab4c178c7e 0x306e23e85b09833 0x30762e58bb30a2a) (w 0x15a260fc7571681 0x10542b44c218a32 0x30962c98c009847 0x189c2d187eb1019)))))))) (q (q (q (q (q (q (q (w 0xf7a613c44707ee 0x1f2c2514c2993de 0x1420e84b09857 0x25141ef4c2d80ae) (w 0x30c6147869a985f 0x30d633d8c338d06 0x154a61bc10b0acd 0x9c0054c398236)) (q (w 0x28361808a0c9877 0x193261ec1e107c5 0x1f72409c7591026 0x184c2a8866b1566) (w 0x30fe27e844707ee 0x25ea620c0f10015 0x1ef42004c438c42 0x117c61a4c458e62))) (q (q (w 0x311e0a4879c986b 0x1aaa624c6531795 0x42239bc3e30e6e 0x3ae0cc819501d6) (w 0x1582625c0290ad1 0x24ec2d183f109ee 0x1412626c7c50fc6 0x111c5a54ac19582)) (q (w 0x18fc10086369697 0x313e18087011362 0x168a628c08b0f59 0xfb42cd4c5389ee) (w 0x315e399882698ab 0x148262cc1e50bf5 0x316e2b3856101ea 0x317620486550c69)))) (q (q (q (w 0x317e1f5840918b5 0x18d2630c1b30ac9 0x186c62e4c638812 0x10c421686b498cb) (w 0x31a630d8bdc98cf 0xfe42aa80110945 0x31ae30d867a87f3 0x1bec380832b0dc5)) (q (w 0x1bee204863a8657 0x31b623b84730939 0x127402280110e61 0xfc431a4c6f8942) (w 0x31ce23285b698e3 0x1fbc2e34c7582de 0x116433d47ef8f0a 0x1142284c778d1e))) (q (q (w 0x33a63cc4a1093a 0x4d46114c7b8906 0x31f6217859a9847 0x159a63fc5170015) (w 0x1ccc40b4c8187e2 0x321620485609907 0x18ea643c9cb0bf5 0x102432a8aeb06ce)) (q (w 0x18f421886369913 0x1fde3fb85fa9917 0x186c635847f17d1 0x323e20a8566991b) (w 0x3152648c40b07dd 0x27540d14c5587d2 0x32563cf83e29927 0x325e2db80f90a3d))))) (q (q (q (q (w 0xfb42e5845915ba 0x326e58d860c9933 0x1542629c44318a5 0x16243054c9d87ee) (w 0x19545fc4c9f9936 0x13dc3634ca187d2 0x329622185b69947 0x329e25f82dd0d55)) (q (w 0x32a62e885cf07dd 0x19ec341848b1861 0x1d6c3b682609863 0x32ae0988c8e8edb) (w 0x17f2656c1310acd 0x1efc510496b92d6 0x159a63ccc79195f 0xc143634cb18816))) (q (q (w 0x18d401782229967 0x14dc5804cb58c6e 0x32d265bc653179e 0x18dc5df871106ba) (w 0x1a3c27286b49973 0x140408f85569977 0x32fe347867a997b 0xfba660c65d07dd)) (q (w 0x9ca661c5910b16 0x19ec341869300b2 0x331e32c8634998b 0x323a631c65918c5) (w 0x10bc5e54cc9826a 0x45c4174ccb8c6a 0x333e2a08b00999b 0x24f2668c653179e)))) (q (q (q (w 0x2c0249ec53b090a 0x2ea2669c3eb0cba 0x1a3c35a4cd595fe 0x214e25d885299af) (w 0x16c266cc24103fd 0x50c0d34c97992e 0x5ac2da41438176 0x33763298cb899b7)) (q (w 0x337e1f584371601 0x3386395876b04bd 0x1b0a671c23b0711 0x254a672c8591072) (w 0x13dc5764ce780fe 0x33ae31f863499d3 0x1c24676c63f0c55 0x33c61c2870c99df))) (q (q (w 0x1cf43fa81e50bf9 0x33d614582ea99e7 0x33de23e847f1765 0x33e633081fb0de1) (w 0x335a64ec4fd1939 0x1ba46784cd79636 0x33ee5df8cb499e3 0x32e267ec51b0db5)) (q (w 0x10d46504cb98c36 0xd5c1d3831699ff 0x1b5c680c33301ee 0x122c24085b09a07) (w 0xfa41f685969a0b 0x342624283ee9a0f 0x1b5a685c5bb0b61 0x1ad2686c6e9061e)))))) (q (q (q (q (q (w 0x21443694d0f88fa 0x318e30d8c6290a3 0xfba688c005026d 0x103c31a4d138d1e) (w 0x12ac2178baa9a2b 0x346629989789a2f 0xfba68dc453192d 0x4ac52f4d1d88aa)) (q (w 0x348614782729a3f 0xb7e16f87590ef9 0x1df6208897d0acd 0xfba4bec0950965) (w 0x2540054d238a6e 0x113a693c0991a4b 0x25e23dfca210f7e 0x30e2694c5410a6e))) (q (q (w 0xfb468d4c398aea 0x34b665485b69a57 0x154c2a880190801 0xfac2018c5a9a5f) (w 0x34ce02a84ae9a63 0x346269ac4630d06 0x10142554d198a76 0x32fe22a8cbe9a6f)) (q (w 0x1cca1f3c3e70f71 0x18a269cc2d705b6 0xd4269dc647040e 0x49c0d34d3d8d7e) (w 0x3506191877e9a7f 0x88a6a1c3f10c4d 0x11fc5704d45804e 0x352631f863a9a8f)))) (q (q (q (w 0x15926a5c463095d 0x1b4a6a6c519025a 0x35462858d4f8dce 0x1ad24a8c45512a1) (w 0x194c4f58d538902 0x15642554d5589a2 0x356622a84aa9aaf 0x2fe254fc4d1153d)) (q (w 0xfbc26b8d5b8cba 0x357e26b8ae69abb 0x32e26b0c5190ac9 0xfa442a4cb98ca6) (w 0x358e28786d290ab 0x2cca6b2c2410d75 0x2fb42584d678c3a 0x25325f6c40f13d6))) (q (q (w 0x12044214d69824e 0x354e6a98bf89087 0x2bfa421c84315e1 0x1e041834d6b88fe) (w 0x1e063d8883e860f 0x2fe23d8c7f90bfd 0xfc422986270c7e 0x16ca6b6c4b1095e)) (q (w 0x12ca6b7c5690952 0x14442da4d718826 0x35ce1808aa68a23 0x2f3212ec25d0ce1) (w 0x88431d4d758442 0x336e28d8cda9aef 0x35e611084130c75 0x2fba6bdc5330a41))))) (q (q (q (q (w 0x35f6207856701ea 0x25ea6bfc2390c75 0x331a6c0c6350876 0xda41e84cc7880a) (w 0x361611c82229b07 0x1c2a6c3c48707dd 0xf8a6c4c65b070e 0x1e7c2ff87010d46)) (q (w 0x216439e89c9108e 0x1fe435546a3932a 0x12c26c5c4c90bb6 0x13f42a94407880e) (w 0x363e0b081bc9b1b 0x2a6c8c4fd0aa1 0x13f45be4d9388c2 0x1cf453f4b7d822e))) (q (q (w 0x168c3ec855694ff 0x1e5e3cb839e9b2b 0x334a68dc5cb1a35 0x172c64b4d978d7a) (w 0x15826cccafb0b1e 0x2fda6cdc5150806 0x15041f74d9d885e 0x368639d839e9b3f)) (q (w 0x368e1f7848b0d69 0x2bea6d2c53316a1 0x14f43784da7899e 0x36ae0a885a49b53) (w 0x2a6d6c61b12f5 0x36c60158daf81ea 0x16e26d9c4110acd 0x12a628b85690952)))) (q (q (q (w 0x1a0a6dac3831199 0x134c2364db78c36 0x16bc25944d38966 0x26026dccaf50822) (w 0x36f62b38dbb8a66 0x1cc26dfcaf50822 0x1caa6e0c15302ae 0x1cba6e1c2c70596)) (q (w 0xfba6e2c15502b2 0x18246e3c5d50ba6 0x372e23c868c9b93 0xdee1d7837b07bd) (w 0x373616382cb03ed 0x2d745af824b0e21 0x9c15c8d849b9f 0x14f429986d28573))) (q (q (w 0x12ca6e8c61b1b0b 0x14cc28e4dd38142 0x375e24386809bab 0x28de6c884fd146d) (w 0x2d0a6ecc0450f85 0x14ec56d4b438d7a 0x16dc07c85b095b7 0x293608b8a4c9bb7)) (q (w 0x37762c98cd715f5 0x12c26efc2170c6d 0x14cc6024de18152 0x13f45db8c9c980b) (w 0x16a43ec8550976f 0x19f424084688fb3 0x1e041954c9d8d06 0x1e0626e860c8657))))))) (q (q (q (q (q (q (w 0x2d726f1c7211329 0x379606780d30486 0x303e1688641181d 0x1904380896f0c55) (w 0x8fc114496f8706 0x31ac30d8c329bcf 0x37a621d83ee9867 0x37ae30d8dd11996)) (q (w 0x37b618786e90da9 0x1c26f7c0090279 0x37c60c88193052e 0x37ce0a685ed0349) (w 0x21f26fac40507dd 0x26425841dd83ba 0x21243144df78822 0x24f402985b29bf3))) (q (q (w 0x37ee23084ab0966 0x2c42667cccf0e11 0x2a67ccb0119f2 0x12aa6fec0a1014e) (w 0x1b743874dff89ae 0x380e34286a89c03 0xdac3618a7d06a5 0x381638487110dba)) (q (w 0x381e2b08db10acd 0x382645585e71239 0xaaa705c0250015 0xdcc53c4e0d8ef6) (w 0x384623e84f09c1f 0x2a9a3cac79507c1 0xecc553c71306e6 0x28261b98a089c27)))) (q (q (q (w 0x159a70aca0b07c5 0x3cc0054e179af6 0x16dc29a8d089c33 0xce418b4d098b72) (w 0x387636d86d31c37 0x12c2538ca710961 0x282c1ef49c19382 0x1c4c1d98a0b86e6)) (q (w 0x388628a86da9c3f 0x145436983390db5 0x38961408a889c47 0x145471183170db5) (w 0x28263898a089c47 0x282a57ccaed15f1 0xdcc70a4a0b8e26 0x38a61e78e089c4f))) (q (q (w 0x38ae098812b0015 0x18d431e823f0445 0x95c1048a889c5b 0xab419483710762) (w 0x1dec1f183e10556 0x1844364883b0f52 0x79c16783011c5a 0x36428c886f121a)) (q (w 0x1d44d2809b014a 0x159c27b85331302 0x2414704871316e6 0x2a142078e291166) (w 0x1cba4d2c8c3133e 0xd4c6e682ff0412 0x1e441f1837b06a2 0x96433888210f52))))) (q (q (q (q (w 0xdcc22184631212 0xf4259861103ca 0x4c471581bb1c5a 0x230c46a89a50216) (w 0x1c4c20783cd0792 0x24144cf8a851c12 0x21ba410ce291166 0xb44167890b09be)) (q (w 0x42c6de8568934b 0xf8c3cf878706a6 0x12c44d281e506e6 0x21bc0f38e0e9b7b) (w 0x1c4c6de80750136 0x36f61e688c30416 0x38417b86471511 0x18ac12882570022))) (q (q (w 0xaa41568353069e 0x1e7c4ae8787100a 0x383e105871307c6 0x21bc331824b01a9) (w 0xb3c4d286638d76 0x25bc4858e0f058a 0xdcc1058713121e 0x12bc2418de492df)) (q (w 0x383e16789a510de 0xc0430886db1219 0x20141a7862d05ea 0x383c1f1879f0f0e) (w 0xdcc4d1896f1986 0x1c4c2b5855903ca 0x230c10583c911aa 0x36f420183f1079a)))) (q (q (q (w 0x25be6048618921b 0x95c00880e10602 0xd4c1a7862d04b2 0x1e1c40282a9055a) (w 0x1c4c1f1879f12ba 0x373c06a4c098416 0xb1416789a510de 0x373e1f889a31812)) (q (w 0x38241e683731185 0x2694331890a9c1f 0x302416282d1059e 0x100c1f88dcf1346) (w 0x36f448681e51c1e 0xf341e488c311aa 0x24144cf8a851c12 0x208455e8e291166))) (q (q (w 0x1dce3b9839e8cc7 0x20861d981db07c1 0x159a486c3731189 0x267e2088af50a66) (w 0x30224d1c1e112ad 0x26961b982cf03c2 0x178633185e11239 0x245c331c4df10e1)) (q (w 0x19c2542c2d1059e 0xc045534abd8c22 0x30260528a6c954f 0x36f62b28aeb15f1) (w 0x95c3974dcf8a2e 0x1cec1ee839f1b9a 0x203c17f82f70f52 0x82c389862d1016)))))) (q (q (q (q (q (w 0x1a0c690867a9017 0x383e21d863a9a43 0x3822717c40f0c79 0x34242554e318376) (w 0x240a719c3e908a6 0x178c2f081710952 0x38c47048a9d123a 0x2a7404f80a50016)) (q (w 0x202c55f44a99c12 0x15a430883f1082a 0x2ac454c85151c46 0xdcc1d98a9b001a) (w 0x2a6c468888303be 0x38a40058db9115e 0xf241e6891d0bca 0x6f40b981670292))) (q (q (w 0x202e70484a90bc2 0x24742f183731181 0x18b254cce09079a 0x184447c820307e2) (w 0x1a0c30d81f70966 0x95c47d872f08be 0xe7c127825904a2 0xbfc3cf8793100a)) (q (w 0x2a041ef88ff05ee 0x77c1d98a991562 0x23045138885001a 0x202c4fe800b1162) (w 0xf240a4816702e6 0x382438981bd079a 0x24742f185e11c52 0x206455e480b8952)))) (q (q (q (w 0xf7c47c879f0c7a 0x96470f83b30416 0x382438983c9144e 0x110c0ec8e291162) (w 0x1784259845f11f6 0x12a448e85e313fa 0x22dc105878a9033 0x136422484d711f2)) (q (w 0xeb4553478b9162 0x14e4287819311fe 0x1e2c65483ef0b6a 0x117c0f288fb04b2) (w 0x12c42598e33144e 0x206444281670792 0x3824015802d06e6 0x27f408584a90bc2))) (q (q (w 0x24742f18e291162 0x12bc2168d088f17 0x11840b988198966 0x4bc3c588c09163) (w 0x38244fe88b10016 0x12a448e85e30bc2 0x22c4005412f9016 0x10241f7478b8262)) (q (w 0x4bc3c588f29163 0x17942f08e091016 0x240a097c4a9123a 0x4bc0b881bd0256) (w 0x178c2f08e090952 0x103c716412f923a 0x8341028a888953 0x17861698868841b))))) (q (q (q (q (w 0x1e2e09781af1c11 0x202e09781b31c11 0xbc625782f10965 0xffa47cc76b0e55) (w 0x145c6c943e787ce 0xbc66de8dbf05e2 0xaa2363c8370d8d 0xc041a748fb8ef6)) (q (w 0xde4388892293fb 0xb445fa4a2786d6 0x2b544e08b729533 0x202c17849c1881e) (w 0x159a178c78b140e 0x2a723c5c43b0862 0xa841cd42f185e2 0x281e22d800a9017))) (q (q (w 0x320254dc1711b9d 0x15413d4a9d8ad6 0x9c014863c84f7 0x2af62048566954f) (w 0x4bc70481b505e1 0x37ba097c5e31206 0x14d42db42f1800a 0x24723fdc7fb0a3e)) (q (w 0x14d428f412f825e 0x2fd61058912957f 0x135c5fc84310961 0x364e32986369903) (w 0x389a5b2c4b516c9 0x36e60f087130236 0x373e30785d31401 0x24426f7cd470c19)))) (q (q (q (w 0x10147074e098bd2 0x387e5328d129c1f 0x4bc3058da70c19 0x384e1808e129c53) (w 0x1072718c4310839 0x25545564e33885e 0x1c4c1c1857907c6 0x38de32e86b49c6b)) (q (w 0x37a64de8de90e15 0x7e412086bb0d35 0x25fc21d870b0712 0x37b433e868307de) (w 0x1b4c07d8de9074a 0x1a0a4bfcd850daa 0x22aa6f4c67d0902 0x21b24f9c4bf13e6))) (q (q (w 0x1c7c4f98863183e 0x6fc4988a0511e6 0x16dc068860d0292 0x10543ff8b5d0b2e) (w 0x87c1e7863d07e2 0x2c1398b9f154e 0xe9418b81fd03f6 0x156420c47ff81f6)) (q (w 0x141378d351c5a 0x9cc15987fe93e7 0x3ec1d2831703fa 0x123c347866113e6) (w 0xfa424584870902 0x37a41d2831703f6 0x18f433047ff81f6 0x156415982bd0d72))))))))) (q (q (q (q (q (q (q (q (w 0x117423e885104e6 0x1c2c3ff867b08b2 0xc5c4de81fb03fa 0x25fc1f48de9074a) (w 0x361436a86d301f6 0x20404788628cc3 0x226c03e886a8fff 0x45453147ff8ffe)) (q (w 0x27ce0478a6292ff 0x154a502cbf51189 0x116456b4b5d824e 0x27e64fc88ba97eb) (w 0x234444d814b1105 0x229c0a5888e983f 0x52c4444e3991ba 0x38f608a89529c77))) (q (q (w 0x1c3271fc6910cf9 0x1b543308b39161e 0x39060938b528cc3 0x127a721c71f1261) (w 0x1c745bf4e458976 0x10d421b870e96ff 0x2ae655c87149c8f 0x97c724c72f0edd)) (q (w 0x16b429a852084bf 0x393624386989c97 0x1062727c6b70d76 0x186c31e4e519916) (w 0x395630d86369ca7 0x23b272bc5350a39 0x224a72cc4bd0992 0x16144484e5b8b82)))) (q (q (q (w 0x397e2c2890e9cbb 0x1272730cb1b0d75 0x14645664e63888e 0xfc461587e89ccb) (w 0x14341f74c2b8b46 0x396e72d89109ccf 0x2c7e3058b1f0bb9 0x3272734c613118d)) (q (w 0xfac2ee4c9d84da 0x396c48e4e6b87d2 0x39b67358b229cb7 0x39be2b28b9b026d) (w 0x39c627184e907dd 0x39ce0df84b50c1d 0x17f273ac3ed09e1 0x2ccc3044e778976))) (q (q (w 0xccc36a4e799b0a 0x19043534333867e 0x39f617481fe9cf7 0x2c6c6504e7f85ce) (w 0x194c35b4ca187d6 0x3a0e02d81789d03 0x4bc742c7211739 0x197c6b24e878bea)) (q (w 0x3a2658d86089acb 0x169a745c77b0fc1 0x13ac1f74e8d888e 0x202640486269d1f) (w 0x148462d80070835 0x3a466618dd48837 0x2f0630d8bc10cc1 0x1c1c124843b0cc9))))) (q (q (q (q (w 0x3a5612c866c9d27 0x256a0ecc1d910f9 0x18da74bc43b085e 0x1c28e4e998cb6) (w 0x14640054e9b8832 0x3a7e4e882ac9d3b 0x3a8636a830d0cc1 0xfba67dc3c719f5)) (q (w 0x1b8a751c68f0caa 0x19641f74ea59082 0x3aa602d817c9d4f 0x12ba755c3670acd) (w 0x2742574ead88be 0x7f41e14eaf89ba 0x1c6449b43c18782 0x1c8448e43c3923a))) (q (q (w 0x1c841b98c029d63 0x25d442d4eb383ca 0x13f46ca49758c26 0x3ade2bc88de9d6b) (w 0x246a75cc4370cc9 0x23da75dc5790aea 0x3ec18e48f78b0a 0x240275ec3390d9e)) (q (w 0x24aa47bcebb11ee 0x10c45d44ebf888e 0x13b43ff4ec18ac2 0xd8c70d4ec389b6) (w 0x142c2b286d301e6 0x387a70dcb551b0a 0x1c44727870b0a7a 0x32061f48c809c3f)))) (q (q (q (w 0x1c42762c65f1c9d 0x2262763c5610862 0x2282764c3c5079a 0x26a64d4886303ce) (w 0x270a765c5d50c19 0x2bcc3074ecd8b9a 0x3b4608b88c09d9f 0x3012769c58d15b5)) (q (w 0x3e47254c058ab6 0x2f662f68bd89c97 0x2d7276ac4d71c6d 0x17a46c64b5d8be2) (w 0x2da62f58b689b1b 0x2fca414c5eb1051 0x17b44d04bf38be6 0x32f62f88cbc9343))) (q (q (w 0x378a69fc5f11a7d 0x1c7473b4de38bce 0x3b1e2c88ec69cef 0x384a523c3ed148d) (w 0x7e47624e1383ae 0x258638b89609d8b 0xfe240fc5eb103d 0xfa452543f98bde)) (q (w 0x17e638e85f89497 0x1f625dbc5eb176d 0x17a46ca47d98bd2 0x2df62f68b7c9b2b) (w 0x2ffa526c5f11499 0x164c6cc4bff8be2 0x309e2f78c269b33 0x2d9a608c71b1821)))))) (q (q (q (q (q (w 0x140594b678e36 0x1c09f40b18162 0x178c61c40b38276 0x4fe2f48d908277) (w 0x39122f1c5911a61 0x179473b4c398bca 0x2a6638f8a989a63 0x2d2a2fcc5e50bf1)) (q (w 0x17a451b4b4b8bd6 0x17a62f48eb4946f 0x303a61fc5ef187d 0xecc4a44c0f8e3e) (w 0x1ca43a080909b23 0x2d5437986d48123 0x312e0128c4a8e83 0x3916002800702f1))) (q (q (w 0x22f273bc37f0e55 0x117c7574eb5822a 0x3b662dd85b49daf 0x2f264ad861b1791) (w 0x206276dc6130c51 0x1a1c4f34edd88be 0x18c46f349e78d12 0x12f443d4631805e)) (q (w 0xfdc3154de791e6 0x3b8623e84689dbf 0x3b8e47983f71249 0x3b9631b8c8b0cc9) (w 0x3b9e4928641126d 0x19f433d805d04e5 0x3bae3b382109dd3 0x1c2a641cc830c9d)))) (q (q (q (w 0x12fc47343438686 0x37a434d4eed90e2 0x394431e4eef8cfa 0x1423187249ca3) (w 0x188436885b89de3 0x3bd622386709de7 0x1ca21fc43f0071 0x2740684ef7891e)) (q (w 0x3bee2ea8af29df3 0x4e21f3c57f07cd 0x1bc14e4efd805a 0x262c05d406f8d2e) (w 0xa7629b86f08177 0x1e6a34bc28119c1 0x2bec304479b8eba 0x190437e498b88a6))) (q (q (w 0x35c60538d709dff 0x2e6a780c5150da5 0x34e43da4f038a2a 0x15a42178ae09e0b) (w 0x15e46c64ae18aca 0x10dc21a87109e0f 0x3bbc14a867c9e13 0x3c3616988629e17)) (q (w 0x3b62775c7591dd5 0xfdc44d4ed989ee 0x3c466d487109e1f 0xde42bc811b1529) (w 0x3c4e1808350952b 0x3c561c2838703fd 0x3c5e02c805d15a5 0x268270ac7131c29))))) (q (q (q (q (w 0x22fa3abc07f0eae 0x221a78cc8e90416 0x6944d08f1b8296 0x3c7e3298cb49e3b) (w 0x3c8647384471209 0x1eca78dc15b1e35 0x2bfc5cd47b3888e 0x1e36105878c95ff)) (q (w 0x2d1a791c71912d5 0x4bc46b87190b0a 0x64c02680709e4b 0x1c644b64f278332) (w 0x5440ad887c9e53 0x17ac2f6889a9e57 0x3cbe0a688809e5b 0x3cc644c811711a5))) (q (q (w 0x2682768c1151da1 0x127a799c2ab132e 0x3cca79ac2ab13a2 0x23ec38a4f3380fa) (w 0x248a79bc20b11f7 0x1aea79cc8cd0416 0x14546de4f3b89be 0x10b421a89389e7b)) (q (w 0x34c404789649e7f 0x2db62f98b6c92cb 0xd4a7a0ca0115b1 0x10c7124f43824e) (w 0x15927a2c2ad0552 0x93c1544f479c32 0x3d2e16883e09e93 0x3d361b981cb07bd)))) (q (q (q (w 0x1a6a7a7c2ff06a9 0xe1409b448f891e 0x239a7a8c009000a 0x1ac2eb4f53811e) (w 0x254a7aac193031e 0x247a7abc2cf00fa 0xab44d388c90416 0x3d6e12082ec9eb3)) (q (w 0x300a7aec1cb1145 0x3cc2b24f5f86ea 0x3d8e1fb84a09ec3 0x169a1c7c1fd071d) (w 0xa5406947978f2e 0x1f40d24f658536 0x9647994f6782b6 0x3da603e889c9e67))) (q (q (w 0x1a0a7b5c04304c5 0x3dac1564f6d88ca 0x16045c34f6b8552 0x2f3610f8bcc970f) (w 0xaa415580130429 0x3dc600b82129edf 0x1cca44eced11139 0x63a1b7c37706de)) (q (w 0x1d47564f7380c6 0x1cac3b28f6e9eeb 0x3dde04c8a6c9edf 0x376a7bccab30cd9) (w 0x2a9c7284f7b88be 0x3df611c8cb49ca3 0x2e7a7bfc4611b61 0x11842574f8188be))))))) (q (q (q (q (q (q (w 0x55c3914f83812a 0x2e8e22f8ba29f0b 0x3a627c3c6530e15 0x3e2630d8e99842e) (w 0x393a7c5c677095d 0x1c527c6ce81051e 0x292c6ae4da19b42 0x179c0e98c289f1f)) (q (w 0x1a3c22a86809f23 0x1a3c22c86809f27 0x3e5e26e860e9f2b 0x183c30585d31ce1) (w 0x292c2e48d5c9f33 0x14727cdc4db158a 0x2c6a7cec6db16aa 0x133c5254f9f984a))) (q (q (w 0x346e1f68d1a9f43 0xb0a7d1c1230e45 0x3e9e1008fa5849e 0x2da2782c4c11e09) (w 0x1d47d24fa98fca 0x3eae50086089f4b 0x1caa295c52b0dc9 0x1b7465146e58eca)) (q (w 0x3eb632e8e609947 0x3ebe64d85930c15 0x3ec63cf87931569 0x25aa77fc7171dfd) (w 0x12d45f84fb38b82 0x18b421286509f6b 0x7f41c446518c52 0x3ee624583ee9f6f)))) (q (q (q (w 0x183c532c6b914ca 0xd3a7ddcb491936 0xd527dec3770406 0x3e127dfc2af0342) (w 0x3f063958f8582a6 0x2ae27d1c11d1f45 0x2bec4e74ab984b2 0x3f1657d860e9f87)) (q (w 0x3f1e2e985d51402 0x183430785d515f5 0x1b1429586c89f93 0x1d7c42086150a57) (w 0x1b127e5c72b0e66 0x20040fb86150dc2 0x224041872e8d8b 0x3f3612882a89003))) (q (q (w 0x1aa435384270c9d 0x1832327c2850512 0x302a7e7c1ed09da 0x14ec5324fd189da) (w 0x3f4e26d86ba94cb 0x1a0c55280591031 0x3f5e22f8d211fab 0x1a026b1c6e71ac5)) (q (w 0x33027ecc28b052a 0x330635c86bb0d2a 0x3304747c4e51d1d 0x1a603480d29983) (w 0x127a7edc09b095d 0x14bc3714fdd8102 0x1a327efc6fd0e02 0x11d43464c5798ae))))) (q (q (q (q (w 0x195427586ba9fc3 0x3f9616889489fc7 0x19c27f3c42f0c75 0x3fa630988571036) (w 0x1ccc7f5c8170ca1 0x302e2e68c0a9fdb 0x26824ebc3cd13ad 0x7bc7e44fef811e)) (q (w 0x2bec5744ff189ba 0x20046e64ae987de 0x33f61898cfc9fe7 0x182a337c4470cdd) (w 0x2c6c7e44ff595f6 0x1dcc4d34ff78ba6 0x387c35b477384b2 0x387e1ba887e8d6f))) (q (q (w 0x2aa2185ca490615 0x1d240af4a49859e 0x265c157415f8e52 0x3941854aa9834e) (w 0x49c5bc879c8617 0xee63cd83b896f3 0x1a023cdc04f032d 0x1b2c38646938d26)) (q (w 0x3fee1fb87989ff3 0x57a7fec36d0e55 0x19827ffc0850116 0x3a02367c6cf0da2) (w 0x1a4a800c2990522 0x12ec43b500384d2 0x18ea72cce5910d6 0x2246e250058cb6)))) (q (q (q (w 0x197c17486baa00f 0xdcc6da500989be 0x9a61348e3e9b6b 0x1692805c08f034d) (w 0x19ea2a6c7eb0a9a 0x28446c6500d9a3a 0x20b641686aaa01f 0x28623e1c4730f85)) (q (w 0x15345c54a198416 0x154a2a6cb47132a 0x2d1c5c587df0b3e 0xb445d7459f932a) (w 0x40463918822975f 0x170e2e285c30f69 0x3d8a2a6c15b0a99 0xaaa2e2c20b1d3e))) (q (q (w 0x194c3884e9f872e 0x23d409388c2a027 0x1a6173806891eb 0x169a80ac4230801) (w 0x215c4b58a3508e2 0xce40ff50178b7e 0x14003817ca033 0x1a626f8068a037)) (q (w 0x64280ec15b1179 0xb3c799501f80d6 0x40860b5800a9e67 0x35254bca971251) (w 0x195c35d50238472 0x409e1d98860a04b 0x40a638d82d11ebd 0x40ae6e187650429)))))) (q (q (q (q (q (w 0x2e4a7f2c71f1fc9 0x1d240ae502d8602 0x3b7a0aec0e70e52 0x15cc38047298416) (w 0x6423a4c72106ea 0x387c4484edf927a 0x22fc1ba88f09c3f 0xc0427e86c8a05f)) (q (w 0x1c840ef8d90a063 0xefc14b819083bf 0x36467088bf0852f 0x2dfe1f88ceb16fd) (w 0x2f4a675c4f90f59 0x11342d44bd384b2 0xa2c0ff444d82b2 0x82c76d4e11848a))) (q (q (w 0x22947b38874a067 0x3d9c435503591b6 0x74443050379136 0x88c7725039838e) (w 0x3c3678688a6a077 0x40f646e8259124d 0x40fe47089a11155 0x77681c81dd10c5)) (q (w 0x40e6468808f1131 0x2dba2f0c5e111b9 0x1a144c841c7838e 0x70c4444991849e) (w 0x21a40a58860a083 0x40d681a8908a087 0x167e2ba81170b3d 0x2e2a0ecc1cd03b1)))) (q (q (q (w 0x16144785045983e 0x41262c288dea08f 0x50e4c387450285 0x1d166db828f18d5) (w 0x2d02825c585126d 0x15d4481504d983e 0x23cc0478df2a09f 0x12ec4a550519126)) (q (w 0x17d42fd85fd208e 0x6542a181089297 0x27cc8225053831e 0x4156298832aa08b) (w 0x244282bc4bb12d9 0x18cc2b4503fa07e 0x23840ad89108c67 0x416e24086b8a0b3))) (q (q (w 0x159a82ec07d10f5 0x12142eb505f9b02 0x418e03280d0a0c3 0x1f4437815b10d1) (w 0x16ca832c1a70346 0x40dc472506782de 0x103c82f503791a2 0x238412c892aa0bf)) (q (w 0x25f6231897ca0d3 0x2fbc62f8f7f13d5 0x34546c0897b1d72 0x159a62fcee5081e) (w 0x9c43414f7f881e 0x159463e8568a0d7 0x41b6207898098fb 0x2fda837ccc90015))))) (q (q (q (q (w 0x103c4f586b90902 0x41ce5ba8e2ea0e3 0x211426084c520a9 0x1cf47948b4712c2) (w 0x157459549618c82 0x53446a4b2b805a 0x190455550559102 0x20b6320882c9557)) (q (w 0x221a6c5c2d31b15 0x18da5b7cb6f129a 0xaaa83ac219048a 0x30c464b49bb9376) (w 0x23f283bc3ed08b2 0x15d446950798aea 0x3c9679288dea0f7 0xe283ec1731e79))) (q (q (w 0x41fe06680d30872 0x420643c808111e1 0x3bda21fc24b087d 0xa6c2474ef78536) (w 0x3d8e2f78f62891f 0x329a731c5eb1cc5 0x179c0e34ca78e3e 0x11362f6844c838f)) (q (w 0x2e1a4c9c71f1325 0x1c5c73d4b878bca 0x2aae38b8aaa9cf7 0x3eb2720c5f11c81) (w 0x17c45c04fad87d6 0x2e060e78f568be3 0x25922f3c5e71925 0x1c847c845e58bca)))) (q (q (q (w 0x7d60fa864e92cb 0x50a327c5f313e5 0x3ab46b641438392 0x2e1e38c8b8693e7) (w 0x337a649c5eb1d19 0x17b47b34cdf886a 0x2ebe38f8bae9adb 0x3d7a524c71b1491)) (q (w 0xb9c6604e8d8e36 0x3d5e63b90769983 0x39d23abc5eb0ead 0xa470b4e7587d6) (w 0xa3c0ff4e179896 0x3c3e78788a29ebf 0x21d27b3c57910f1 0x3e4612c903d05a6))) (q (q (w 0x41de3078b490b31 0x224a75bceb711a5 0x3b9c4bb508382a2 0x421e0e48860a10b) (w 0x224c03e81c31be5 0x70e455887b1222 0x422645581c11125 0x422e45381c1111d)) (q (w 0x41da843c1c1210d 0x2c86590860f1b3a 0x235a6cec2991ddd 0xc1a469c8d30ae6) (w 0x1fc52640038006 0x22ac43d88f31dc6 0x410445043079206 0x24c20eec1dd10e2)))))))) (q (q (q (q (q (q (q (w 0xfc461b5041a10a 0x41de3de83fe986f 0xad634082b5095d 0x1f8c1ce8c151b55) (w 0x142c5d44c158f26 0x39b479f860ea10b 0x2bcc5d4508d8b1a 0x317a847c51515ba)) (q (w 0x3454717905f047e 0x417e28a85b098bf 0x2c62848c14b0739 0x2c662718e7115e6) (w 0x41ca642cc8507dd 0x852839c40f09b6 0x1d643bf87670002 0xa14192822d0003))) (q (q (w 0x269c5e9839f055e 0x1d4c4ee89f504b2 0x22923bfc15b0e9e 0x7544314895912a) (w 0x226a843d08710fa 0x15cc48b504da09a 0x237a47ec92f11fa 0x3c6c44f48d391a6)) (q (w 0x3fc19850939e56 0x23c3bf8fee81ff 0x3cd62238f348663 0x303a514c12d1451) (w 0xb4415450958706 0x16141c19040a12f 0x426e2a086d6a133 0x1fda84ec16f1a59)))) (q (q (q (w 0x16e42db84f70b76 0x1ec63d886aa8fef 0x3db284fc0951a95 0x74c44d4f6d84de) (w 0x19a63348626a143 0x1cca84cd099126d 0x27bc1c650a38762 0x34ce02e8d3293df)) (q (w 0x1e7c42c884716cd 0x426479484b50e7a 0x120457850998b0a 0x42965fb84ab07d2) (w 0x89a853c3cb1175 0x2a7c255422794c2 0x3c9e0f98f26a153 0x42ae02d80530e49))) (q (q (w 0x42b607b80f90db5 0x42be4528c931135 0x427a84cc1e52131 0x2ccc2eb50b189be) (w 0x42d626f84b0a167 0x24da675c50119d5 0x137c7c150b7a132 0x4bc2c78cc89f07)) (q (w 0x42ee1e68a02a173 0xf0403750b9a172 0x4bc7448cf880df 0x16b4284840b19f3) (w 0x163c2b28f030ace 0x42e409790bb026a 0xf141e6901aa173 0x114c57d50b9a172))))) (q (q (q (q (w 0x4bc4c585b6a17b 0x117c6848b369317 0xfbc67b8ad6a17f 0x15942b385090816) (w 0x4bc85d81350b1e 0x42e64eb8ad7a172 0x3cb444f85f311c9 0x1044860c3cd1e5b)) (q (w 0x42e409a858f0ace 0x2a0256bc12f15ae 0x17bc44188d103b6 0x38d449b4a819206) (w 0x3484209861ea173 0x430e002845f1546 0x28041f78453173d 0x42ec09a8acf133e))) (q (q (w 0x2bcc09750c5825e 0x432684a88a6a18f 0x21ea2f9c5f311e5 0x22aa865c8ab039e) (w 0xf3486285f38be6 0x4336040887aa18b 0x257445d88f3055a 0x22dc38983e30f3e)) (q (w 0x189c1f38700a19f 0x1e7c3d18805108e 0x1cdc4ab84c3098e 0xe0c389864105ba) (w 0x130e86289d687cf 0x2e6c2b3850b1921 0x228a263c12f15e6 0x22aa4ebc9070bda)))) (q (q (q (w 0x242a648c9110bda 0x6fc86485ed212a 0xfbc1e58a471176 0x2b3c4eb8ad714aa) (w 0x159c2b5899f025e 0x4d48628f2d0822 0x17ac47445ed8986 0x148457a49d7920e)) (q (w 0x385a52ac007133e 0xf342f64e17800e 0x432652a90c08bdb 0x21ba868c4112149) (w 0x434486050d38bd6 0x4bc09a84c709c2 0x17b426190c515ae 0x130c09a90c52192))) (q (q (w 0x1df46ac8af2898f 0xf34796841109b6 0x131c09784c3218a 0x3a4c1b444c78bda) (w 0x17b671786d10c76 0x105411081352182 0x4bc66485890a42 0x131c6118007218a)) (q (w 0x29d483850c18986 0x186c0978b1b1eee 0xda41e6838f1e5a 0x430431e86d10796) (w 0x332420a85890a42 0x4d426382211846 0x1c56b90c50986 0x2804255438f825e)))))) (q (q (q (q (q (w 0x131e02b84b08987 0x2b5e5008bb317b9 0x4bc285855f0985 0x19041c187368987) (w 0x157c26384c29993 0x37240f84f2d9402 0x4bc2858f2ca183 0x33263898cc89e5b)) (q (w 0x2b2a862c6e71761 0x43262678a010a16 0x434618985190db5 0xf7c4ab902710d1) (w 0x240bb87faa04f 0x2b3c7338aca8ff7 0x2c2e58585b09597 0xe3c0054e678a12))) (q (q (w 0x435e2298acaa1ab 0x435c6ed85cb218d 0x4b428b8a29159a 0x280c1c7812f21aa) (w 0x3d0409750d59922 0x280c52885b70a12 0xfba7a0d0d508c2 0x280c0978a0115ce)) (q (w 0x17242e590d508c2 0x16c27a0c12f1e82 0x3d042f950d588b6 0x5c42884f419922) (w 0x435e0b987628a23 0x43661f68481192d 0x17bc4748e3511e1 0x409e38990269c6b)))) (q (q (q (w 0x19043158a9d1559 0x1e8c423879f100a 0x3d061e68f40953b 0x100c578848b1099) (w 0x30c4a7484da14a 0x253e7c984af0d72 0x418a86dc19703e1 0x418e04a81ff05ce)) (q (w 0x117c421843b1aa5 0x9b417550dd9a2e 0x240c2f788f284db 0x24442f588f2a1bf) (w 0x118456c85b6a1c3 0x439616882aca1c7 0x2a6a5c09f1a95 0x2cfc6104d7d9afa))) (q (q (w 0x41ca610c6210016 0x87483880c3079a 0x30844bd8c9f1c5e 0x2bcc6a384531ab2) (w 0x15c6be858f0b1a 0x4bc4f5840f0962 0xe3e85d8f41071e 0x25ee28a85591885)) (q (w 0x2d421c7c38f0be5 0xf341c74c21a1aa 0x22bc2f588b2871f 0x22be869886a8bd7) (w 0x22ec52982cf1461 0x310e38988e110f6 0x16c2839ceab0c75 0x280285dcb5108ca))))) (q (q (q (q (w 0x14245f750d38a12 0xe3c2678a0115e6 0x17cc6488f41025e 0x142c5f7438f9406) (w 0xe3a7a0ca0115e6 0x1c4c6b9438f879a 0x306e60d8b509ae7 0x323c20a802b0c79)) (q (w 0x439e2298af2a1ab 0x43a61ba820b1c29 0x16c2875d0e7025d 0x18242f990eb1aae) (w 0x231a6abca03025e 0x43ae1c788cb1992 0x355c26790c71615 0x355c86985f3025e))) (q (q (w 0x1fea6abc5f3025e 0x355c50147fb88c2 0x120415c86b89aaf 0x27ac717906d17da) (w 0x43b622a8af2a18f 0x4da6abcd571921 0x431c62f50ef804a 0x6fc60850c78c42)) (q (w 0x227608d889ca1e3 0x163c5d98b0b1835 0x1b5a585c12f0a2a 0x120487850f3961e) (w 0x156456b50f193d6 0x2ecc878861d214a 0x183457985890ad6 0x115c6be4ad7825e)))) (q (q (q (w 0x35f2852c9eb17da 0x43c63be89eb08c6 0x88a87ac61f1861 0x110453082b70042) (w 0x43de32a86bb0c76 0x145c2d590ef0959 0xfbc2018acf0ac2 0x4bc7698d56a1f3)) (q (w 0x172c1c790f8a1f7 0x355c2f990fb0b92 0x366c1f750f9825e 0x27b40974d9b95e6) (w 0x43e46ab85f321f7 0x2cdc67f90dc8be7 0x91c1c44d57885e 0x43763888709067e))) (q (q (w 0xe3c20286590882 0x17ce2f98a02a1f3 0x280e4f5847f17d9 0x27ac578484d909a) (w 0x403287ec47f0916 0x17cc648500d8916 0x32466b58c308be7 0x271a87fcb3317ba)) (q (w 0x253a880d0fd15e6 0x36f24a7c47f0916 0x16c422d800b02e2 0xe3c716855d0ab2) (w 0x4bc57986210be6 0x440e0d785f28abb 0xe3c46683831821 0x24d48408a82a20b))))))) (q (q (q (q (q (q (w 0x24a409785f303da 0xdcc60888b911be 0x16dc1e48481220a 0x105431e82012206) (w 0x18340df856b0aba 0x4bc57986210be6 0x2a0e1c788ce8abb 0x210c608d1030b6d)) (q (w 0xf3c097860d0aba 0x440c6de455d8be6 0x82c45d497b92f6 0x17cc0f681bf219e) (w 0x2a0c1b98925025e 0x25ee2f983cf12f6 0x156c0d58a070b65 0x17cc4bd812b0262))) (q (q (w 0x33224bdc12f15e6 0x25ea503c2dd097e 0x1576097860d0aba 0x157428a910315f1) (w 0x23422aec12f0c1a 0x134036497b9562 0x1b62ae90e0809b 0x294c2aec3c911c1)) (q (w 0x2fd45794a838be6 0x183409785f3035e 0x1b6870806d025e 0x1b48708ed3025d) (w 0x2be61c78db480db 0x2a3435486e113cd 0x29a432586490dfe 0x1e8c3d28737108e)))) (q (q (q (w 0x23cc16e89a3097e 0x24c449a892b10f6 0x17cc0f681bf0e26 0xbe44d84649825e) (w 0x2a360d585b493cf 0x2c0c0368609025d 0x2a342b2406d825e 0x1b48704a8d8be6)) (q (w 0xfb42878b5080db 0x27c45818bb49993 0x38d25dac12f00da 0x2cbc5404dbd85ba) (w 0x16d46da814902ea 0x7b4287853d164a 0x18243068bb503d6 0x4bc58185f3071e))) (q (q (w 0x3692540c06d13e2 0x2c0c3048bb507da 0x2cbe097806d13e2 0x23bc45f897b1105) (w 0x5d46da89030bde 0x6fc0f585b50292 0x4bc304860d0a66 0xfbc4f885f3071e)) (q (w 0x2c0c5408b2f1932 0x1b6097806d13e2 0x25ee0eb81e110c1 0x82c874810b1539) (w 0x27ac57289251176 0x233c1ba81bf12ae 0x7b443d82dd071e 0x1772540c12f0be6))))) (q (q (q (q (w 0x35ac23f8bef1ace 0x4bc6e386031502 0x249484a88ba9503 0x351c4f58ae503ae) (w 0x224c540860f0ad6 0x4bc4268dc71262 0x2a0649b806d0be6 0x16242f981b520d9)) (q (w 0x2b5c3044a9d825e 0x2a747734ad7825e 0x255c3d188470e02 0x1c4c43d8ad71262) (w 0x7b40df856b00da 0x18242f9860d1b6a 0x24dc1c7812f1502 0x2a761e785f29503))) (q (q (w 0xf9c402820f0c51 0x255c77386130f3e 0x24ac43d8931124a 0x213462f8935119e) (w 0x6fc31085490926 0x4bc2f98db503da 0x210c582420f871e 0x21ea1f3c5f300da)) (q (w 0x2ab442587a912ae 0x431c49283e71262 0x83c304856b0b12 0x4bc0df81ed1b6a) (w 0x2a0403685f3071e 0x22ec0eb8c0e841f 0x36d44498931124a 0x371c2f98ae5071e)))) (q (q (q (w 0x15ac863884d1a8e 0x83c3078b490c1a 0x2a04036838f025e 0xf9e1e488de841f) (w 0x3582107c20f126d 0x212e2f988058256 0x352c3be884d8016 0xf8a4abc5f300da)) (q (w 0xaac4ae879f12f6 0x122c45b8681049e 0x6d43068ecb2202 0x2bcc25780750136) (w 0x2a7445d871321da 0x1b409789571b6a 0x183a4abc38f0be6 0x2a0609785f318c2))) (q (q (w 0x1b487e83ef0a6a 0x2a0256bc12f0c12 0x187c09786091922 0x83c4ab8ad721e2) (w 0x40340364ad780da 0x2bcc57e89570c3e 0x17cc25789eb0b12 0x2b5c097806d21da)) (q (w 0x4ac565420f841e 0x18224abc5f3025e 0x83c0978acb9606 0x15640d684ac95af) (w 0x18342f985b10b6e 0x1b409790e715b6 0x2794036cad7041e 0x4bc3048b03035b)))))) (q (q (q (q (q (w 0x14cc5fd81ac841f 0x4bc2f9860d0b32 0x6b4581820f00da 0x440c2da406d825e) (w 0x1874604800a835b 0x10240d98566841f 0x2b5e097858d0be6 0xfc404089a511a1)) (q (w 0x6cc2f5856714f2 0xe3c58e83c9079e 0x7b445781bf13e2 0x2b5c4eb812f0be6) (w 0x27c42c68af90c1e 0x12c22f5c12f00da 0x100c30788af836a 0x4bc2f985eb0b1a))) (q (q (w 0x17ae704890300da 0x233445c8f391c29 0x6cc3c548b9871e 0x22ec0408a78934b) (w 0xe3c43d88cf11e6 0x4bc2f981ed037e 0x17cc6da83cf124a 0x275e0368ad7071e)) (q (w 0x27c64798a071261 0x183a503c17318e5 0x1b4097858d13ae 0x90c01b49d7a1be) (w 0x220a53cc6bb0882 0x23ba442c8850bde 0x17ca477c8ff0bde 0x6c456748ff8792)))) (q (q (q (w 0x100c09785f30962 0x1634307806d13ae 0x22ba0d8c06d025e 0x275c03685f3080a) (w 0x282408d8902959f 0x42e257cc1bf05ea 0x2bf6492893105ba 0x1b42f981b51901)) (q (w 0x6d47564b1d93ae 0x21ec57e8902965f 0x4bc2f981ed037e 0x17ac5678b2f163a) (w 0x2b3e2f981b113ae 0x10146048de11c59 0x275c03685f3071e 0x2ab6556892495fb))) (q (q (w 0x383c1e482011885 0x25ec03a8acf0c1e 0x5c428d85b50b9a 0x2bf42558461041e) (w 0x26c6f0812f166e 0x275c03684050962 0x271a107c5f30bd6 0x17ac036812f1aae)) (q (w 0x2bf656781b113ae 0x345c59b85ab10bd 0x275c03683eb085e 0x183c2f5820f0362) (w 0x4ba107cacf025e 0x83e1078acf0c1a 0x211c31c8aad1261 0xf8c4fb87a30402))))) (q (q (q (q (w 0x25ec45b887b1176 0x378403a809b0c42 0x10ec2178981166e 0xfac2f987130ad6) (w 0x2bf44eb85eb00da 0x1734567860f041e 0xf9a036c5eb025e 0x24cc448811b1c26)) (q (w 0x36d40368901119a 0x83c0d885f3071e 0x18342f5812f0b9a 0x437a036cacf025e) (w 0x17cc0d781b31e7a 0x22c449c41b1a1c2 0x23042f788be841f 0x26f436c43e7871e))) (q (q (w 0x10ee373850b0e1a 0x177467b89fb095d 0x17cc0f5838f0876 0x1df4852861d1096) (w 0x4bc301806d0362 0x17ae6a5800a8877 0x17cc3be88ff0876 0x4bc301884b0362)) (q (w 0x18e62088cac8877 0x10ec48146d98be6 0x2ecc481443b9c12 0x1b40978e090876) (w 0x17242e58d9a8877 0x2be4467485f825e 0x22dc30e85ab0db6 0x35740da90f91282)))) (q (q (q (w 0x2cbc0f6838f1606 0x17cc2e485cb153a 0x217c036812f0c06 0x262a42fc1b10876) (w 0x6c421d885f035e 0x2c0a0d8c06d0be6 0x180c8708ccf134a 0x1b486f812f0be6)) (q (w 0x194c665443b8362 0x46c70988d090bf 0xf9e1f389030bde 0x2ecc44288ef0792) (w 0x17cc0f5806d0876 0x2c1221dc1b1025e 0x10ec2f18a811ad6 0x180c0d8806d0be6))) (q (q (w 0x178e7048903025e 0x1ad4122828b04d9 0x22ba136c6b90cfa 0x6c46678b030862) (w 0x4bc2f185f30c06 0x27922f1c06d0876 0x4bc03685e31766 0x18dc11c8ec48bdf)) (q (w 0x325a457cf1f0ca6 0x164c5d9843b217a 0x4bc03685e30c12 0x27920d8c5ef0362) (w 0x4bc0d8860f0b1e 0x2c0c306443b80da 0x4bc0d8860f0b2a 0x1592036c43b00da)))))))))) (q (q (q (q (q (q (w 0x211c62741b1961a 0x1c4c3cf87a30f0e 0x30042858be28877 0xe2438845e38b1e) (w 0x2f3c5df86530dda 0x2cb46b584c28bdf 0x17cc2078bef1afa 0x180436c860509aa)) (q (w 0x2802261c06d025e 0x1874036812f1666 0x4382261d0e10986 0x2306036812f1482) (w 0x240616e8ee70e6d 0x36d44bd88c110f6 0x137425a838f0e26 0x2306036812f21c2))) (q (q (w 0x130c3108c5f1b8e 0x1b409784d509b6 0x133c7a044c3a1c2 0x2402499c12f00da) (w 0x36d403684b50e26 0x2c348644901871e 0x1b426785f315e6 0x4384261898b825e)) (q (w 0x17cc0f588c0934b 0x78448048c1825e 0x2304579860a9203 0x188462f84c3099e) (w 0x4bc87084db134a 0x182a261c9e500da 0x13542678af31b8e 0x2ec2460c06d025e)))) (q (q (q (w 0x163c29a854117de 0x275e1e784a8934b 0x17cc1c789330c42 0x4bc2c790e10db2) (w 0x26940d849f78986 0x27dc58885370be6 0x163c50084db09aa 0x1b487084c3025e)) (q (w 0x130e23684b28363 0x306a0d8c1b113c9 0x4bc79f85151606 0x327a4d2c1b100da) (w 0x1b409784e71606 0x2bcc2848a8c93cb 0x138458d89e51606 0x1b4097893109ce))) (q (q (w 0x10b42b049e58362 0x11ae23e846a93ef 0x27ee0d889c3025d 0x42c5058abb1201) (w 0x26dc43d81db1506 0x39c44498437085a 0x4bc2e485cd1606 0xe3c46781b100da)) (q (w 0xbe41db80fe9417 0x1a2434387b50e66 0x29a432586f70d52 0x15fc3d087a50e6e) (w 0x19244d1858705ba 0x7ac0f6889310f6 0x17cc0978713037e 0x24ac34e806d096a))))) (q (q (q (q (w 0xe3c4678375126a 0x268c21d890081ff 0x15ac2c48e7110f6 0xdd4036812f0c16) (w 0xe3c4678a0b126e 0x3fc310893511c2 0xede4f289a5126e 0x3fc1db817513f5)) (q (w 0x27940d885f31416 0x3fe49b89a50c42 0x399a1dbd0fb00d9 0x135426783ef15e6) (w 0xede1db806d025e 0x337a07fc0ff0362 0x4bc0368b031e7e 0x13cc2f783ee8877))) (q (q (w 0x15940d585b319ee 0xedc036838f17c6 0x163c21d860b03da 0x182a0d5c12f0be6) (w 0x14241f7847d1822 0x18840368cdf0356 0x163c0d8843b1616 0x437c07fc12f01fe)) (q (w 0x6c42e489e90357 0xede0368485025e 0x4bc0368a410355 0x104c60b87368aff) (w 0xb7448081e11b72 0x21ec2bf84b50e26 0x2804288800b09ba 0x6c486b806d025e)))) (q (q (q (w 0xde42f981ab076e 0x233c07f8903126e 0x46c70943b7871e 0x233c47089351126) (w 0x3fc48185f303d6 0x2c0c66440ff871e 0x280428781ac8a23 0x1b409781b10c0a)) (q (w 0x15fe4f68e28835b 0xedc0d8806d035a 0x3fc09741ad825e 0x6c207fc1ab035a) (w 0x1b409783b70afe 0x17cc1e481ab01fe 0x240c4ad8dbc81ff 0x10b45938b2512f6))) (q (q (w 0x2c6c7388f3f086e 0x172407f806d1606 0x24c20d5c12f0b9a 0x1b409785c91636) (w 0x389c15488ac835b 0x7fc177824d0402 0x2c1a38a9d04d6 0x1a0418f8107049e)) (q (w 0x16ac28b810b0262 0xe3c3898561136e 0x2c6c07f86010be6 0x2c0c21c842d086e) (w 0x1b42e48e7112f6 0x23ba083c12f0b9a 0x41a0d8c88507ce 0xb744ae8a691c06)))))) (q (q (q (q (q (w 0x409c43d879f0f4a 0x1c4c73881ad12f6 0xe2c6da806d096a 0x1bbc2e683c1071e) (w 0x6ac0d8812f0b92 0x41e09790e10b9a 0x41c870843b21bd 0x2ea430d8e1c820f)) (q (w 0x2bcc781884c8357 0x4bc82f845908ca 0x41c87090df01fe 0x440c5fa83ee835b) (w 0x142407f812f15ae 0x2c6c4f88614849b 0x13dc28488030d92 0x1e7c2da8731106a))) (q (q (w 0x43c08c8149029e 0xc046b98ab107be 0x224c47089350766 0x7b449b88cf10f6) (w 0x4bc38981bf03d6 0x3fc333806d0be6 0x6b486f810721c2 0x24d208cc38f1b6a)) (q (w 0x233c44988e11562 0x59c2c48e7112f6 0x4644e1860b0292 0x438403685f3025e) (w 0x36d40d690df020e 0x142467c4119871e 0x182c66f8a8d049a 0x53e097806d0b1e)))) (q (q (q (w 0x2bec30581eb0361 0x3fc2f9814f1932 0x438408c81ad025e 0x41e2f983c9020e) (w 0x22e417a8a0921d5 0x1504085897b0dae 0x280486488c11e5a 0x1b6454e800b116e)) (q (w 0x12d430286011096 0x1b409784dd09b6 0xe3c6da81071266 0x280208cc1071316) (w 0x136c4998119218a 0x1b4097810709aa 0x2f542878bea8233 0x240c704845f1866))) (q (q (w 0x136c26780ff0232 0x1b4097810709aa 0x19ec1358a6a8233 0x129430f8d210d06) (w 0x2a740d98567081e 0x181c26d80ff0be6 0x464083812f00da 0x43d20a7ce091206)) (q (w 0x14d40058bef08c6 0x2bcc4ab860b0db2 0x136c26780ff1402 0x41c0a7806d025e) (w 0x53e70489030232 0x2c05284131545 0x187c58190d71bb6 0x4640a7845f186a))))) (q (q (q (w 0x136c26780ff0be6 0x1b4097810709aa 0x121c33d406d91fe 0x41e74688c881ff) (w 0x3cd208cc1d71101 0x23cc48890690102 0x4be036892b10f6 0x24420a7c7171261)) (q (w 0x6b649588f31926 0x119a0d8d0831221 0x41c49b424d88fe 0xf6c3cf895d134e) (w 0x237a083c06d14a6 0x1b408388bd1d1a 0x41e6da82cf12f6 0xc7e01480250acd))) (q (q (w 0x227c44d8b4b1149 0x1b40ad85a4868f 0xe3e03f887a8717 0xb7408a837319cd) (w 0x1b40df81ef10d2 0x25343f2838a876f 0x24442b0810b09ee 0x371c218878b1156)) (q (w 0x2c6c3078b57037e 0x28621e0c5d30b76 0x232448f83e7811e 0x239a21cc06d114a) (w 0x74c48a443ba142 0x734453457f914a 0x111c79587968b0f 0x5b380da)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(38,774704908217745549),(52,72845418363038630533013646),(54,95),(55,39881586462530488251073778030933573770),(72,23575750664013640577925126),(88,927837191354318991),(89,117659959279767),(93,111526358554691710335696904),(117,66498742345067554189582476),(127,1058470171273437386),(131,5030616993865765752671367870947342),(140,102265050841121),(151,579421832443623273012044103727),(157,1540284404713799735),(159,12618090910408166268998),(161,1072084487061781021329096581134),(167,16107184249),(174,25087350714439489479065606),(175,27202970889757340920266758),(213,40380067273078762264651694579526320274),(214,12766200861180407021594),(216,119857236893723),(225,10552519481752519049263),(227,10551974491763392094230),(236,86871888371745),(238,1008893188419747873),(239,436900844861259805),(241,12987016787982040104977),(250,911232676960712175905661231149),(251,222104838832168),(262,31131758528153741401669642),(263,73450766923757856256327884),(275,8892366585803186692230),(286,13423141001),(294,1053963823470985419),(302,13355924648406880313355),(303,17531121683048928624328710),(308,1085496717980688557),(310,72846488553454369890590864),(317,1053944579064422543),(331,544750745893543643508466991252),(334,134706416476340),(346,71335294263840300300902575),(348,100067437764751),(367,33851841631294956146851856),(375,131953275027600),(376,117659959222411),(377,1080963428250878096),(387,69521130762133119555010592),(389,34456525915544701768908806),(399,118761685377159),(405,7626502960197297506168624367894600),(408,18943669410329915909079727572120764447),(409,133605830893749),(417,1121523863249158325),(419,579421832443497163427190292510),(429,837771247530205330),(439,1842038771873669164),(445,1441222253462593568),(453,12765561280206010277919),(454,11806492698715896414225),(455,79170139054095),(475,37388310308301185847306183533889249311),(476,2250764014361208225820),(480,40047740014007664035814535179235729467),(481,16644833409),(499,316943783365256127543173832735),(505,26297235985448724523532298),(508,103375480398456633684475911),(515,936862535436583047),(525,4908912642396202648349303235002568),(540,4746653354684516694242061787201583),(541,1008919576832491553),(543,15637487750),(546,27506161805062804009533446),(548,127007620407462),(550,12765628834200420605963),(565,1053957225595887754),(583,16108069005),(596,69823804979453883109982342),(609,70730204160229230425260170),(611,936862535571259531),(617,579421832554398342737652990090),(648,73450877631245545411035336),(661,112443752355270242096021554),(678,2596388618048186549767325564010527),(686,1302586),(689,972895731106103367),(703,1053965468711075873),(707,1080950779504500769),(719,38689205319406831834234911),(729,3205006987011381251101328037863466),(737,1837521980522823709),(738,2089320948200596116642836349575182),(748,123160135155868),(749,106389641527148872540094481),(752,8855274904080005603375),(753,616567590700005037278085365960),(754,279803768724178316658479456278),(755,316941969902744220258676195350),(756,34760011924705551143452694),(757,8670906577176107303046),(758,330794342172799683370721218246018749218966),(759,75264524642109967363121334),(760,26599578080272879938953242),(764,508960090381549647),(792,128106460790951),(793,8523418197380820164758),(796,972895730904850567),(807,4722722293080878473238),(808,891425031574052344718489354278),(816,9187577560622870315190),(817,8892339564757392293904),(820,108202808927172076109348907),(823,109411771653779054783848495),(831,8670987641972487217325),(841,1058458625931321514),(843,18438258805648117498970122),(849,316949224232501754411876810784),(859,9187564043773251289260),(866,8195009592078595304595239553302568),(867,1878064824006098994),(871,9187573052623585460403),(882,162181455118376),(892,911162559004888571988586995760),(893,1044962121573015718),(906,28992077918),(913,213856219643910),(914,8486466158039661658246),(915,216055242899462),(916,108202698242195238399959087),(917,213308745809960),(918,34456525915544702910005266),(919,222652312666118),(920,224851335921670),(921,224853617901608),(922,1896072624640409638),(923,38689795660247137419395104),(924,3514655),(925,3547451),(926,27717009502),(927,3350797),(928,1117026313418735794),(929,3514641),(930,1094503917571096749),(931,3547417),(932,13872496536165609562167),(933,3547421),(934,3383583),(938,1117015865104793657),(939,38688983890906357032017937),(940,216057524879400),(941,218256548134952),(942,220455571390504),(943,3187043),(944,3187015),(945,990912328437547147),(946,3186983),(949,3186987),(950,32038452888361113923944458),(952,38687840053155602192662542),(953,32340979549718945017839630),(955,20335034462),(957,3547439),(958,972895730972352647),(959,47688366808428672603897123629693132814),(960,1013430876330262673),(962,218258695880776),(963,3383607),(965,128107534688406),(966,31435871654542306642878486),(968,3547447),(969,3383611),(970,38687840102695747849551898),(971,232760536037143348928926007322),(972,13208332681418425950255),(973,66497856824778177679360139),(974,10551929453568162258970),(980,3547457),(981,3318087),(982,3099395317538511470598),(983,3318091),(984,2596428235151942711924782415609888),(985,264946977058585753522872246294),(986,224306009833544),(987,38689205292378633242099729),(989,4722762847470307696671),(991,32039633624114613744893962),(992,1544791853705740358),(993,32039965665507386935296006),(994,3383631),(997,3481935),(998,3514703),(1001,3187027),(1003,3383639),(1004,27506309415048039130251290),(1005,3449175),(1007,3514711),(1009,3383643),(1010,2842911),(1013,3514715),(1015,3431499767861029175324),(1017,1013428677374484683),(1019,36391713812676230963383885471431262230),(1020,3023201),(1021,8929210537655454359691),(1023,927828394320977935),(1024,1823983689688825871),(1026,1094493471136538771),(1028,1508763056686776390),(1029,94902890714777104454901799),(1033,33853797224871843798024232),(1036,986402131404865678),(1037,3416427),(1039,32342381650910976496230442),(1040,11806492700365230940177),(1044,100949254004974105169363023),(1046,38690090848697360352673840),(1047,316941969755170267668999782422),(1051,3416435),(1052,3449203),(1057,74962293200719307437859016),(1059,3449209),(1060,3449191),(1063,11806492700365767835677),(1064,9003105606939157643476),(1065,38689795628729639025369119),(1066,8671005660219488985293),(1067,27918336094),(1068,28186771550),(1069,28455207006),(1070,1085489020191482032),(1071,75264524642109967430238414),(1074,95667176218673),(1098,747786512751789650465547075598),(1102,963870386419064855),(1111,75264524655623515695136942),(1112,1040449725651321031),(1114,8264925050529462878257),(1115,131953073455153),(1129,9150593984536695742522),(1146,8043744286519219970071),(1147,136354475982937),(1148,164380478373928),(1149,4722789847626051567654),(1150,9150666047630171045977),(1158,123157516910649),(1180,1094495120471548102),(1181,12322934001327489499206),(1182,14832836817),(1183,113813010628689),(1184,113813011112078),(1185,11142049619144025038865),(1186,2629919),(1187,62871780463815627174445190),(1188,576512433376854048),(1189,7140022271288023349795986162286624),(1190,10551947470165694996502),(1191,40047760286509817958410237625177981062),(1192,1058459725644046478),(1193,316941061880069820791631560718),(1194,3088705),(1196,8264979067335235330075),(1197,1094503917638443206),(1198,3383599),(1199,1585320401054597151),(1200,2596448045215476163393457832525856),(1201,2892063),(1202,53330340937759),(1203,3088695),(1204,4722911482202540408888),(1205,4722803383716721328160),(1206,4722803383716452892704),(1207,4206335084793312657414),(1208,8855148803293056737310),(1209,3481959),(1210,38689869460746878073749542),(1211,4722911475605470642232),(1212,1058466873409683663),(1213,10470162465),(1214,1058459725174284427),(1215,4722789851473335541774),(1216,977397681265098894),(1217,116562259992721),(1218,954876934080757899),(1219,3547423),(1220,4021867631414115401768),(1222,11142297321521979711530),(1223,9039999100585275711690),(1224,586835264922934209310628372494),(1225,1441214006924009504),(1226,28723642462),(1227,2482463),(1228,86441775180671684450902047),(1229,1080949679992578107),(1230,114363101986887),(1231,968391031765778567),(1232,10551947470165694996494),(1235,11142315338119512449038),(1236,123155906691105),(1237,1020099166546597750554042433568),(1238,1094477525801844870),(1239,1013423728900579470),(1240,1396182408629731366),(1241,136355885252793),(1242,8855450584058294812829),(1243,118211527385238),(1244,72846340956976084891861126),(1245,232747236229669978938445873166),(1246,837771247731761298),(1247,2629947),(1248,1040449725315334286),(1249,1013430877135569050),(1250,1044962122311065775),(1251,1085491219751624864),(1252,3514721),(1253,2892097),(1254,22482518110),(1255,1085491219751575712),(1256,2744623),(1257,3449143),(1258,86745150360733360006496288),(1259,69823804979453883109859462),(1260,120407060603014),(1261,2892123),(1262,3416379),(1263,2580767),(1264,707150362641645626),(1265,102814874558598),(1267,11437526324480443850790),(1269,1040449725382910154),(1270,1013431426891784399),(1271,4722789852024097996817),(1273,886437913989574825051809439842),(1274,3481903),(1275,972895731106586825),(1276,11437765008663691845682),(1278,11437499272096421175334),(1279,1396217593001721878),(1280,123709286916303),(1281,70730683838633239379574991),(1282,8486511180284925698087),(1283,1058466873409265803),(1286,12654984380961251581974),(1287,1292563883072208918),(1288,2810143),(1289,232759326963731751916523438102),(1290,2547999),(1291,1292563332980850710),(1292,38689426680315922522431502),(1293,1544761063621574670),(1294,9150593984536427307062),(1295,2892119),(1296,213310893555784),(1297,990912324880752787),(1298,1589797059895279630),(1299,8560325196869628534839),(1300,986407080079843475),(1301,1062978718233223343),(1302,98416693690502),(1303,1094504467595583658),(1304,38687840053155601924227086),(1305,2892111),(1306,3416411),(1307,34760011924706101771681818),(1308,136904835915888),(1309,136904834941030),(1310,968388282987126926),(1311,136355549806721),(1313,123709084794958),(1314,2744607),(1315,1013423729370775712),(1316,11806461172968749006865),(1317,8486488679886492393677),(1318,3247018808625517027342),(1319,4722789871818260496410),(1320,990912328639307915),(1321,10469482555),(1322,8929206034605582499975),(1323,8633787858466026315806),(1324,8634085096041432768608),(1325,232747236229651964539936358414),(1326,1085495067505434797),(1327,972895731307430035),(1328,132505111175335),(1329,4722789838828884639758),(1330,1085489020795486384),(1331,72543814295617704243101838),(1332,3481969),(1333,131957301846188),(1334,1040445877024571527),(1335,120410080493651),(1336,70730204160228680669446282),(1337,8634058125027579117706),(1338,833263249520951440),(1339,8486484158686758821927),(1340,596757224603021240072737521798),(1341,986406530055766216),(1342,3039543),(1343,38690090848697360352739384),(1346,8265082711149895884847),(1347,17833685210871661313736710),(1348,1918659564040838266886),(1349,32340684347767820887670790),(1351,11142315338119445266446),(1352,1630414672786972770),(1353,936862532081139847),(1354,4722911475605000609830),(1355,9150639005139001606187),(1356,1441214006856900640),(1357,986406526565662867),(1359,132505379938511),(1360,129207784136843),(1361,1058466322848465038),(1362,129207784038539),(1363,127008760782983),(1364,232746933813729620145547165710),(1365,111225640025575111036100625),(1367,8264979077780931534899),(1369,3481963),(1370,11585073225236054728730),(1371,1103514963975757970),(1372,38689574254271261716135983),(1374,1040450275608436886),(1375,1089992620221554834),(1376,34457559077345613054541842),(1377,13873054995715153657912),(1378,1085491220020134095),(1379,1058466323049865370),(1380,131951059410991),(1381,1013430327178821832),(1382,8486470663288824971398),(1384,8302003220902328230038),(1385,1094495120404332698),(1386,1040449725315760270),(1388,114363102093451),(1389,1013431426891849928),(1390,1058469622188753101),(1391,8302025743845180014736),(1392,995413729243398294),(1393,995413729243439254),(1394,936862535503962271),(1395,968388282987135177),(1396,9187491979033998622920),(1397,118211594494102),(1398,120410617782426),(1399,1049462423001170121),(1400,9150670557827942711496),(1401,123709622509772),(1402,968389382498336903),(1403,1013430876397363357),(1405,136904298930380),(1407,8154433776310325674119),(1408,1121529363693240532),(1409,123709890977992),(1411,1013428677374107799),(1412,101717040857261),(1415,101717040849064),(1416,9187577558973267247304),(1417,8302025742199469367447),(1418,1085491219147604166),(1419,136355885252797),(1420,8302003221998886633617),(1421,132506252378321),(1423,8302016736649549185180),(1424,614088989948012807706455433376),(1425,123709823721632),(1428,963886330949066886),(1429,119310837670039),(1431,8670956117324985540767),(1432,1094495120471548054),(1433,133605831188693),(1434,1094498968963555482),(1435,1058466322915647686),(1436,136905573990569),(1437,6715263390866586460175),(1438,8154384215269987958920),(1439,118209782145162),(1440,1288077324331507738),(1441,124807925784691),(1442,1950089428668399638),(1443,4722803383716721393696),(1444,123709354016928),(1445,4722848418613416312911),(1446,1099011915513651410),(1447,1121520016703504534),(1448,8634067138824709456076),(1449,232749654376493142173167042574),(1450,133605831123122),(1451,1085496168627806416),(1452,7505387856700126030729720984199195),(1453,73752592532275843088703636),(1454,12617969311018801094687),(1455,13356179593),(1456,1121528813870252208),(1457,837765199746654355),(1458,132502963167313),(1459,113650834045464184061886496),(1460,104576031414278396255133725),(1461,23287824478),(1462,23879015370781403396653070),(1463,708167594684214036332414230550),(1464,64987548258139110620332170),(1465,1040449725517127830),(1466,62871780463815627778539664),(1467,936862535235395729),(1468,26296202859679909463449626),(1469,1085497818096238760),(1470,34759975017706602023346190),(1471,911193692718559914615343013959),(1472,38689094467781410722856977),(1473,71637378225854510466957447),(1474,1085494518957400233),(1475,12987052816778052313120),(1476,38689094625413994817773590),(1477,4722789838828884672534),(1478,75264635254998422695338130),(1479,9187577559523492823249),(1480,56221766037669437796352171),(1481,4722789854223926706202),(1482,4722789853673566847002),(1483,1058459725509836934),(1484,4722789852024635015190),(1485,118761685926023),(1486,576514084926357592),(1487,114363102478471),(1488,9187577560621595115701),(1489,8892389113150192607367),(1490,123709823778849),(1491,1950088878576943126),(1492,8486475169637500305608),(1493,8486466158589753508040),(1494,1121523865061089449),(1495,13577312604388260962351),(1496,75264635363109005894017224),(1497,1121520017039089872),(1499,284757342233196325944452268058),(1500,130307229155533),(1501,4317051569790144544820),(1502,13208413754460270772294),(1503,1121523315976634537),(1504,9187577560622870356153),(1505,1121523315976364201),(1506,1121529913046130869),(1507,65894353303314524758671559),(1508,73450914556265487358607560),(1509,8560329705974331457736),(1510,1040455772629491847),(1511,1121530463808970968),(1512,1121523865061335251),(1513,94904624852840169098043423),(1514,71032878418060948539039944),(1515,1121529911972389045),(1516,12765561280205473407007),(1517,1058466873409683661),(1518,1117026313418997970),(1519,4722911475605470642231),(1520,1121529911972372658),(1521,75264118786712700272099528),(1522,11437373169657520209951),(1523,69521536631065378811396296),(1524,8707921672962785788108),(1525,8670983144970466771151),(1526,70730683825120790760251596),(1527,1040450275608510671),(1528,1121528814205984976),(1529,10551893412126692425745),(1531,8634058125577939419334),(1532,1085496168627699916),(1534,1842020078430904330),(1535,123623216985036756824997898),(1536,9187573055923462799573),(1537,576512433108418592),(1538,119861331779735),(1539,9150679551831715512498),(1540,1040445877024710791),(1541,1013430326641533073),(1542,123708816728209),(1545,186368428949510),(1546,68626344792006845190309010120823250970),(1548,9187564044875917402320),(1550,9187573047126564462797),(1551,7600896314770914394139),(1552,8634067138824709456011),(1553,1040449725516931207),(1554,9187573055923462873301),(1555,2170475350252355925755882562535503),(1556,576512433376919584),(1557,492728548786953075409384194062),(1558,69521130771167260804972683),(1559,1292603465826500640),(1560,1080993118353596618),(1561,8966198612941531087050),(1562,8855495625552529318092),(1563,118761684787223),(1564,12322934001327489499150),(1565,91819019985034),(1566,1441222253261226001),(1567,284758853980834210783664201807),(1568,85222285721734),(1570,30830486416546749686562822),(1571,10552235715936553009183),(1572,75264524642109967228846280),(1573,118211594018951),(1574,68625776815219043325679982822327705674),(1576,207997805689110650529914150922),(1577,12766097270135124099163),(1578,136354476007629),(1579,4132561606655254822952),(1580,12987084341976450695256),(1581,8929206035155875692742),(1582,1085494518957662409),(1583,74962330121229603585056975),(1584,972895731106193567),(1585,9187573052624927908041),(1586,8966203116541158547657),(1587,132506990485703),(1588,9150679564477508780242),(1589,1094504467595583690),(1590,12322848430735546228806),(1591,1012735900909727103666564030482),(1592,127558852821063),(1594,1058466873409249419),(1595,1085496717980950733),(1596,55497418992198156086805039802011418694),(1597,62871706699349633019265160),(1598,9150593985088197378198),(1599,986406530055225478),(1600,1085496166949920910),(1601,36271648864101102147436584),(1602,8523368657785053659340),(1603,97021019827457707991564320),(1604,8892371093253520957623),(1605,127008761258150),(1606,73450951463264434129682638),(1607,1040450275608019079),(1609,12765628834750780792858),(1610,1855553418979311648),(1611,8929215044004330766538),(1612,8929282601297611768013),(1613,1085491220020101280),(1614,71032730812578761746538634),(1615,1085491220020125856),(1616,1085496168560730313),(1617,1666466566462398514),(1618,120960977158219),(1619,1657386792259280913),(1620,121510733349021),(1621,1040450275608092807),(1622,972895730300870791),(1623,181974812164168),(1624,972895730502123655),(1625,13651113095329265180691),(1626,8560329705972183711912),(1627,9187568552323835429075),(1628,75264598474127207284015278),(1629,1085496718383489169),(1630,12618090908207934595091),(1631,1085496717980852429),(1632,1121528812594897041),(1633,136903762043084),(1634,71032730754029767500349595),(1635,1121523315976560841),(1636,8966171583096624423118),(1637,8560329705974532849870),(1638,316941969755201819254737592346),(1639,1121529363693281496),(1640,9187568552323835470040),(1641,1121529364297220297),(1642,69521389061617488005529800),(1643,8892389116998885998797),(1644,101716906614956),(1645,1094495670428213395),(1646,9187564043226314375342),(1647,136905439715529),(1648,17531343052985563827470346),(1649,101717040857255),(1650,4722888963654916227154),(1652,120410281820243),(1653,34759827421229969580310534),(1654,1612416766616059942),(1655,108208048433055081739894822),(1656,1121529912375042229),(1657,576514084926357584),(1658,797232803033186448),(1659,1121520016703463627),(1661,75264192600716640590979254),(1662,1094498968963309715),(1663,1085496168560664777),(1664,12416606363),(1665,1099011913835552923),(1666,130306826453197),(1667,123159866687693),(1668,986403230916870298),(1669,120410617757789),(1670,1121529911972421813),(1671,1085497268139303115),(1672,819742003734659211),(1673,1085497818096500936),(1674,1044962122311327951),(1675,8486479672687237652682),(1676,1058466323519676623),(1677,8929237562002467578061),(1678,1058462474557808840),(1679,972895731307503763),(1680,8670987639222433071242),(1681,134704336044232),(1682,932325396946477190),(1683,113809252556943),(1684,1103511116020621519),(1685,8929215044004330725581),(1686,986399382491603098),(1687,6937391252185562137352696987500616),(1688,12987016787981905813536),(1689,114363102224523),(1690,1058470171206344843),(1691,1040445877025063113),(1692,224857711607857),(1693,13208413748962376736809),(1694,93696068076206599713513494),(1695,10551929453568162258958),(1696,34456489031063754745643026),(1697,1612398074985767010),(1698,819750800968704143),(1699,121510599155912),(1700,127006881923177),(1702,1094493471136735379),(1703,1121529913046376658),(1704,1121529913046393045),(1705,1085496168627699915),(1706,9187564043225576104141),(1708,1058460275534569670),(1709,9187564044874373759177),(1710,9187564044874642219212),(1711,1085485721589465289),(1713,1121529913046425813),(1714,1121528812326559913),(1716,86441553801713007995387935),(1717,121510196502728),(1718,86441553675605619815735313),(1719,544759813907237043329574289551),(1720,1040445326933483655),(1722,1040455772629557383),(1723,1044962120432017543),(1724,1044962121035997319),(1725,1089990971155439762),(1726,8523368657784717525126),(1727,1044962120431968425),(1728,9150666051479267909830),(1729,56221839815635784063762582),(1730,133605831155925),(1731,130306356682952),(1732,1121530463137489065),(1733,2596428235151942711924780200886289),(1734,12618090910408166268950),(1735,5903674262249538740366),(1736,5050916749743348250800121921994896),(1737,1121528813870399654),(1738,27808651550416138681237526),(1739,1121528812863561843),(1740,9187568543526937108682),(1742,8855504637700055998634),(1743,134705007132872),(1744,4722789854223926640666),(1745,8892375600151817486536),(1747,1121520016837714127),(1748,134706416525492),(1749,104575551798932480008347677),(1750,74962367014719950362837190),(1751,116008611299462),(1752,116009685147786),(1753,972895730904776839),(1754,16644489273),(1755,1094503917571096746),(1757,977397131509285006),(1759,968387729405624455),(1760,1842004685268148230),(1761,213308745850927),(1762,1824007878944710662),(1763,123709890822301),(1764,1013428677374443677),(1765,1639371844329545772),(1766,222104838873135),(1767,8302030247448095752349),(1768,1094503917571219669),(1769,932356186829086859),(1770,981904030141407378),(1771,1058460825156141226),(1772,32039412254177976394047494),(1773,120960977551507),(1774,9187564045425740357849),(1775,1044962122311000233),(1776,936862535235526815),(1777,28723388447),(1778,7674741838959682371724),(1779,113259362132049),(1780,129207784546474),(1781,73450914551754191149842636),(1782,1121529913046163637),(1783,8302012228651271651488),(1784,544755278406032920444406988938),(1785,10551947455322220896270),(1786,1040448076048335047),(1787,968388282986668167),(1788,1896072624640639014),(1789,8080651300866537078923),(1790,113811198722191),(1791,1085481323207401670),(1792,1121523865061097589),(1794,5050894460773731803735194545209366),(1795,972895730300936330),(1797,83022926962826),(1798,1950085030084952078),(1799,1040450824827379878),(1800,128105185681579),(1803,8929206034601757237383),(1804,98416425255046),(1805,1094498968695120058),(1806,8966135548799832473746),(1807,1116992773615460380),(1808,1094498968963571890),(1809,73450582456316567458594962),(1810,18438037404183536125165574),(1811,4722614207239980056598),(1813,118208171532426),(1814,8523413684433464967302),(1815,1040455773166624934),(1816,1049465171377447046),(1817,1035947225669755014),(1819,1121528814205796553),(1820,8855274911783164182555),(1821,8264843959344266731547),(1822,316941061880101354785183358990),(1823,1085496717980573866),(1824,26296202859679909463449614),(1825,1966209),(1826,837756402579759239),(1827,1121530461661241528),(1828,164378196393990),(1829,133055739748507),(1830,130307833077932),(1831,1085496168627437740),(1832,8523413693231168536719),(1833,1094503917571063974),(1834,1094503917638443174),(1835,995415378779332754),(1836,1080977169931051089),(1837,123159933321309),(1838,1116978476005138460),(1839,1117012560865607769),(1840,1085495068646342832),(1841,12322906976431257542726),(1842,73450730012249808406995078),(1844,8486321992267675230262),(1845,121510666248348),(1846,1013429776415981724),(1847,7969961829223346978962),(1848,123709286916241),(1849,123709554303009),(1850,1008923428546789520),(1851,213309081419820),(1852,1094498969366208720),(1853,13577348635934797389872),(1854,1085466478122467473),(1855,132503232192657),(1856,1121528814205984944),(1857,7490215850328657715346),(1858,53332622934104),(1859,6510313560),(1860,1085491220020134100),(1861,2810159),(1862,544987235649716256),(1863,132505379938449),(1864,9187460452737296728210),(1865,131957033476281),(1866,13355929156955920621615),(1867,1094503917571219657),(1868,1121523315976298665),(1869,65894353330339971014918343),(1870,1094492921112117382),(1871,91276150149420264703877134),(1872,9187577560622870315189),(1873,8892398125847945208020),(1874,1837532977048485940),(1875,1121524415823773900),(1876,8043694749126906568850),(1877,972895730301067431),(1878,1058466322915647630),(1879,1013423729169260689),(1880,1835137),(1881,53332622630960),(1882,837769590141607959),(1883,1117010367815032890),(1884,1117024664621293736),(1885,136354474958935),(1886,134704335896755),(1887,128648968003659),(1888,8597218685024632193230),(1889,8892344068353730928655),(1891,1121514518809747640),(1892,12281397278),(1894,1013430323420307610),(1895,1013428127618662560),(1896,117659958239255),(1897,1013431426891849943),(1898,1121528814205788361),(1899,8670983144970063831185),(1900,120406858768467),(1901,13208386729564038815782),(1902,1058466322848104590),(1903,65591937173778705698422924),(1904,981899631557959818),(1905,126457662332999),(1906,9150666051479267508390),(1907,136354877808745),(1908,8707921672960638042284),(1909,16322417233370934451429382),(1910,8265069165717538734161),(1911,1080993118353195178),(1912,8671005660219421343883),(1913,8634098664021563957402),(1914,13355924648408021327914),(1915,130302598029450),(1916,62871780364736984255660168),(1917,1013431426757615773),(1918,963879732268687506),(1919,13872496542763753201720),(1920,1099011914909573335),(1921,1094495120471548039),(1922,34155733450810477590773809),(1923,12618117945200271351830),(1924,136903225057464),(1925,1080993118353236138),(1926,8855148803289835233310),(1927,8486430102296889712670),(1928,9187582063672540201140),(1929,11437499272096421175318),(1930,136901614297260),(1931,1094495120404078731),(1932,8486430115490425069607),(1933,981870484633411611),(1934,708167594684214036332414230542),(1936,8265123242997524987979),(1937,4464548966684787605536),(1938,9150593969137224466464),(1939,4543804506497413293108950467772560),(1940,4464548966684519170080),(1941,711654509138894875),(1943,6862891406993494630427),(1944,963872585442344983),(1945,32342123247850964247633937),(1947,38689426680315922522431530),(1948,9150620988537844391975),(1949,1085495067438088337),(1950,1094495120403939478),(1951,1094495120404390089),(1953,11437373169657520111647),(1954,6125438744705404038538038238920710),(1955,7969961829223145488518),(1956,1360181098931675174),(1957,11806492730052850343968),(1958,1441222253529718815),(1959,11437247068317056942099),(1960,9187311814154826997899),(1961,8265069139324829949967),(1962,4543799557155107736773363735101585),(1963,8929282601847367581901),(1964,747786514375139103323181146126),(1965,1080965627274182828),(1966,126454441230369),(1967,130304208887976),(1968,972895731106341011),(1969,12322888959833724805134),(1970,8744693534779314937998),(1971,1116971878398484496),(1972,7895918079570966880271),(1973,747805852612901954708832616486),(1974,1058470171944280203),(1975,6125540256393235927987932551790632),(1976,10847144907794660253719),(1977,56825417187140972093513867),(1978,1058466322915647503),(1979,1040445877024596103),(1980,1914089222441812010),(1981,1058466873409659027),(1982,70126220951324129169359015),(1983,1040450275608486038),(1984,1058466322915647623),(1985,1085487920612253835),(1986,1751932692720738310),(1987,1121530463808970936),(1988,9187573052624927580329),(1989,8744815151213861757070),(1990,75264524655624065786445995),(1991,5050916749138848424991060429242575),(1992,594281947880267333963476230187),(1993,1085496716705767594),(1994,1085496717511073962),(1995,1013428677307007121),(1996,1013428674152865937),(1997,5050916749138848452015407241019599),(1998,8966135553199758000274),(1999,9187573055923462873297),(2000,8486515704233438339277),(2001,1751930493697449994),(2002,792729752825061391),(2003,792729751214448679),(2004,86744375574962615928217629),(2005,1013430876934668495),(2006,1121528813467541680),(2007,1121528813467697312),(2008,11843327642267988451354),(2009,38689205319406831364472861),(2010,1121528814205984849),(2011,101717040799912),(2012,130306960687304),(2013,1085491219214500000),(2014,11437526291494759424041),(2015,6288294709540321106910483858055195),(2016,17833574498879822037737478),(2017,9187564039926302974112),(2018,1121520016233693344),(2019,9187491980133442781341),(2020,1121520016233332893),(2021,7504788693721075031186426613301288),(2022,11142099159290017587238),(2023,1085491220019667089),(2024,1085491220019650705),(2025,1085495068646301872),(2026,8670987648569691422859),(2027,8670987648569691291822),(2028,129206173704365),(2029,936862535503831185),(2030,100948774286038799349047313),(2031,931043344366741608341088698420),(2032,1639371844329496620),(2033,1085494517279621265),(2034,508958438966288416),(2035,1044962121707233446),(2036,38689869460746878073782314),(2037,1010267275345448851108805279782),(2038,7261399777570449922909246547361830),(2039,86441553765684210439553055),(2040,1121520016166199441),(2041,1918682085888138297359),(2042,1121520017038999712),(2043,9187564039927443488925),(2044,9187573048225874731192),(2045,108202661326189092844003375),(2046,1747427995192492072),(2047,222853085496267777941774155791),(2048,1121528813870096557),(2049,1058458625931436205),(2050,1121523314097201318),(2051,14942272553111431372815),(2052,1121528812259319953),(2053,86441664446142054620454934),(2055,10588949062300115591190),(2056,200662080110598),(2057,1121528813870317752),(2058,12027736552154121953286),(2059,38689205319406831163146266),(2060,134702188298408),(2061,981886983952621703),(2062,6863008500583537827867),(2063,66498483964537087903039633),(2064,986374640459923590),(2065,62870378371646739346210952),(2066,1085494517749383337),(2068,4464621024276342235168),(2069,252556090431464459462022324230),(2070,38689869402176441069002778),(2071,1117005969499996217),(2072,111829881506892948957519927),(2073,108203104088588605979025455),(2074,47524647472956074956047890093449797664),(2075,47524322924691855586471973741706731552),(2076,7600896314764337471503),(2077,614090803558139169737283010694),(2078,8855491099955487432747),(2079,10552519497145815138318),(2080,614090803520804295285907587128),(2081,6862891436128740794384),(2082,34231393810884068181906870472183898134),(2083,1117005963795832910),(2084,1116994968679555130),(2085,16643792985),(2086,708163969013848120573620240416),(2087,14362091609),(2088,86445796863615927129997343),(2089,56826155070416369027793036),(2090,8043618171433854951451),(2091,38689795628729638756933664),(2092,119859249930267),(2093,1085481873164558512),(2094,79167991570447),(2095,1094495670428688586),(2096,1008927827197329617),(2097,596749970715936040035852312712),(2098,5801308944721869864786460504481814),(2099,8117553796212875042955),(2100,128655343083563),(2101,1058470170803527819),(2102,8523373161384681005198),(2103,8523368657783106977930),(2104,596757829619378413292138127536),(2105,8560329700476840362167),(2106,1040455771018895529),(2107,15052930516600733884422),(2108,1080981565830078553),(2109,963872581348958266),(2110,8966104026349407748235),(2111,53198934889708114599313542),(2114,73450730016758360065032392),(2115,86871888756769),(2116,10604478497),(2117,1080950782457413665),(2118,8966131047949990625436),(2119,601709891971112877298493800648),(2120,11584825526706189361181),(2121,981871590654828571),(2123,1360149213027319846),(2124,9150620958851097960542),(2125,1094496219781808306),(2126,986399382491603083),(2127,1058460275534078091),(2129,1842005786659029032),(2131,1499182),(2132,1085484072322023622),(2133,8486466158036507517062),(2134,133605830647955),(2135,856725236946700783730016108570),(2136,1085496716705276043),(2137,8966135556498762973388),(2138,1085481322938507406),(2139,1117019160015806558),(2141,8117553796213143863435),(2142,9187491979034602627275),(2143,8670956116774760267930),(2144,68010047283621418065182864),(2145,599234011486632664189098901639),(2146,616567590663134072626495529160),(2148,8966131047950527881366),(2149,10604380193),(2150,79170139185167),(2152,1094498968694874259),(2153,8302021239699354034383),(2154,1040455773233799303),(2156,8929291605748087439565),(2157,544750442739652453674754637964),(2158,1121523865061081225),(2161,990912328505090187),(2162,1360149213027287054),(2166,8670983143871089336523),(2167,819742003734659215),(2169,9003105598140849766568),(2171,72846304000435343800713398),(2175,74962367014719950027464904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fa2f9c1c51119 0x1926036889117be 0x17ea325c06d168d 0x2dac6d546d99466) (w 0x273a377cba909ee 0x177237bcdc703d6 0x323430d848b1666 0x111c52987968e27)) (q (w 0x24ac48881b120d2 0xf3c45d88f30b76 0x1e5e37b806d0722 0x1a0435c865f19e9) (w 0x2ee423f8cd715e2 0x2c7c2ee860503da 0x39ac3898ba90a6a 0x1e5c37b87a1879e))) (q (q (w 0x1e9612c85b28f2f 0xb945ab86310585 0x21ec1e5856709da 0x93c45d80750216) (w 0x1e944d087b317e6 0x22ac52981c50b66 0x324c3f689871126 0x24440d885bb1256)) (q (w 0xf422d9c79711e6 0xacc38681ff070a 0x1ae432f86cb0516 0x335c578867b0d02) (w 0x17743028bb908fe 0x1c4c5d48535163e 0x1e5c1c88e6b0b66 0x3cc5f089368b67)))) (q (q (q (w 0x233c73781ff1d1a 0x1b416283cb05c6 0x7ec5d68c068c0b 0x18141e882eb06c6) (w 0x3b0463389b90d22 0x13dc57585611736 0x2fcc3a78a350716 0x2444455887b02b6)) (q (w 0x31941c885bb11e6 0x273c0f781bf0ba6 0x16cc3cb83c11b8e 0x3d94049800a8717) (w 0x1ae4245869915fe 0xfa41f585d68783 0xc5c19a8f728b67 0x159436b800b036e))) (q (q (w 0x2bfc29a85430a82 0x17641e084850bae 0xf061e688050b66 0x2f3a2a1c1e51229) (w 0x13dc5a546058dd2 0x7940f088708d33 0x6ae40281aa8f2f 0x1e9612782c51e6d)) (q (w 0x379c43d82cf025d 0x1a645d4412f8722 0xb1475947b391e6 0x7a41e688cf0782) (w 0xe2c48e85d9025e 0x1b41c883cf1176 0x1ae43d28924825f 0x12142458c8d0d02))))) (q (q (q (q (w 0x6ac29a8d6b0bae 0x22ec09783cd119e 0x3ac42d98391079e 0x21ea097c06d0716) (w 0x1b44798de71fba 0xf063f28c928357 0x1b41058777055d 0x186c24590b28eef)) (q (w 0x27545f947a5991a 0x2f6241ac06d097a 0x121442e484b892e 0x30646009060909b) (w 0x12142458af090bb 0x6b2442c5d710ff 0x212c81f48ad96d6 0x215c4b58987146a))) (q (q (w 0x22ac48883910e2a 0x197c5d6484b80da 0x3ac40e9884a9173 0x23cc1c5891d0b76) (w 0x30ca097c12f1156 0xe2e0368c6918a6 0x252a425c4e90c1d 0x1b4473889b039a)) (q (w 0x175475387089183 0x1b2c31a48ef8ba6 0x321447fc6590812 0xd6a480c8ef1b8e) (w 0x18bc369435b81e6 0x4542f249338e12 0x24cc2b045e5839a 0x255e29a85411297)))) (q (q (q (w 0x16ec38981b11159 0x1b409789310e3e 0x28d41c5892a915b 0xe2e03688571696) (w 0x13dc1c588ff11dd 0x174c2ea8dc7190a 0x244447985bb115a 0xe2e09789310e3e)) (q (w 0x34c2456c06d1899 0x111c45687f503ca 0xe2c48e87a51256 0x24c448888f30b76) (w 0x1bbc449438b825e 0x1c7c48885bb1cd6 0x1b41c5812f1262 0x21ec0f7884a8ddf))) (q (q (w 0x3b9c39e882b194e 0x1b4498871f11e6 0xb743d48c3c9097 0x3c2443d836b0e2a) (w 0x1c7c0f5860f1ce2 0x371c42585d31262 0x1b4097838b0dde 0x7bc3ab887a8717)) (q (w 0x1d5a425c71f037e 0x183c738887b039e 0x174c1c588ab1096 0x1c7c48888f30dde) (w 0x33ca1c5c12f1262 0x247425d806d0b76 0x24c438f88f30716 0x53c49b412f825e)))))) (q (q (q (q (q (w 0x239425d890a8717 0x2d1c2fc85868ddf 0x211c561458780da 0xf7c3cf87a3182a) (w 0x294c38d838303ae 0x6c444989110b76 0x163c77d893700da 0x2f722fcc12f0ad6)) (q (w 0x1a66495861d0d32 0x24742b585bb1d09 0x4be03685f9025e 0x22822fcc06d0e79) (w 0x7660ec8889038a 0x159470e80f30db5 0x1e8e0e588a08eaf 0x283c0d1484b83ca))) (q (q (w 0xb947f148ad80da 0x23fe1be872a91df 0xf724c5c1351961 0x1c5c45349a385a2) (w 0xac71649a59152 0x26e62048c8b0ace 0x36d41f149d58c36 0x2526036894893cb)) (q (w 0x22a238dc71b126d 0x23c4448892916d2 0x233c3cf8e8d0fc6 0x1b42dd8db507c6) (w 0xf1442682c513d3 0x1c6c09788e10792 0x176458f81bf0bba 0x233c746893693e3)))) (q (q (q (w 0x1b41e2884d058a 0x21a4040810693f7 0xf3c1e488bb11a2 0x2fe41b184ed026e) (w 0x15845d480f30c5e 0x2ccc57f86d715c2 0x27c41f685350a82 0x41e2ec8e6b025e)) (q (w 0x27ec31f81d70c91 0x238438d8b57078a 0x15ac29d86010bba 0x41e2ec812f020e) (w 0x27a2324c06d1851 0xf141e4893105a2 0x40a449b49e98e36 0x27c60368931119e))) (q (q (w 0x24ac4558fa920a1 0x22ea4fdc8f31126 0x4bc47083c713d2 0x75c43e4107820e) (w 0x41c4f4c1cb0792 0x3352083c12f11c2 0x238243fc87f15e6 0x14d45f34a09825e)) (q (w 0x1c543d489e49417 0x21fc1e289f0941f 0x11fc5048a2b1176 0x1c4c50585dd0916) (w 0x27a473585d9020e 0x22aa083c9111412 0x23cc449892b16d2 0x1ece3d9892a90ff))))) (q (q (q (q (w 0x24440df83c913f5 0x16ec47083c71176 0x178c4f4cb1f025e 0x41c2ec8e6b0b1e) (w 0x27ee1e388e093e3 0x27a42c789572189 0x41c2c78e6b13e2 0x5344dd49578bb2)) (q (w 0x23c3bb49e9811e 0x224c4f488aa93e3 0x24444f4c06d11e6 0x93c16282b31176) (w 0x35ac3d08681109a 0x6fc2ee848b17c6 0x255c3898a0b163e 0x1764083858f1cd6))) (q (q (w 0x21cc10588668f43 0x1e844c78b109483 0x282c6b585dd0916 0x163c4ab871317c6) (w 0x41e73585d9020e 0x426a2eccf611cdd 0x411c74347138a6a 0x32841f747a191ce)) (q (w 0x5724abc5d30baa 0x168c649804100f6 0x1fd43e287e3093e 0x1b422384bd0bfa) (w 0x282203dc8a510c6 0xf0443a415d878e 0xf060368835034a 0x41c4ab85bb1e49)))) (q (q (q (w 0x24f442e4835825e 0x255c41a885d9832 0x13dc2b14835820e 0x1b42238b4b0946) (w 0x159c27b8c2a8ac7 0x2b024c7c06d0aca 0x149c0718581096e 0x2d2c5a3896b0c9e)) (q (w 0x24ac455891d126e 0x1af42dd854911e6 0xf2445d89571d62 0x1b40ae8107106a) (w 0x2444083895710ba 0x21760f288d6906b 0x255c42e83c90f45 0x41c41a812f03ca))) (q (q (w 0x23445a588da8f47 0x24524abc3c7106b 0x16ec4ab4a0b9696 0x2f7427b871b025e) (w 0x255e3d1861d1666 0x298c085878b17f1 0x1ffc0df806d0e36 0x1bdc4e7834703de)) (q (w 0x22ec6e38efb1636 0x13dc4ab81070baa 0x1c6c30e8b3317ba 0x1e8237bc5bb0f46) (w 0x16ec37b871b0d32 0x1a663d1861d1666 0x17546e38b1b1ab5 0x255e1e48a088def))))))) (q (q (q (q (q (q (w 0x274c48682f513f1 0x282c27b88590db6 0x1b430e8913118a 0x2d1c2b587b293f3) (w 0x3ac447989f900da 0x239c75988be8f67 0xf9c4504a0b80da 0xf9e0368913118a)) (q (w 0x1bdc2d985bb0f65 0x187459981070d32 0x27e23d9c15d0f46 0x16ec3d9843b03ca) (w 0x1a6437b8eb102ba 0x1e8c30e8b33020e 0x244450483c512ae 0x226c4bf88be8877))) (q (q (w 0x3bec642469980da 0xeaa37bc5d30baa 0xaac0a483ad049e 0x27d439c81a907ba) (w 0x23c1ba82d10f3e 0x249c39e885b132a 0x2d2c49488a51192 0x16ec45d83c911e6)) (q (w 0x1b436884f70e36 0x10242b3810b078a 0xf1c77d8dc70dee 0x3bec4dc8dc68def) (w 0x1bde1e286f7078e 0x249a3d1c64f1155 0x23c3e584bb0ac6 0x22ac42d896b0216)))) (q (q (q (w 0x1e8448e81e50f46 0x22ec38d85bb0792 0x10ec47086f713f6 0x158e036812f020e) (w 0x16cc2b1853b0b35 0x41c21d88e10dee 0x12ec4934563825e 0x17542c789008def)) (q (w 0xf0403d47a18ba6 0x85e10b90048783 0x1e8e36d8b9b1359 0x1ece20a821f0c79) (w 0x240b482770755 0x1c443668b091cde 0xf1431783c91296 0x5744708d0d0ac2))) (q (q (w 0x5a62b1812f020e 0x22fc0f28c871531 0x240603688e711da 0x128c25084470ded) (w 0x23c45546f780da 0x17ec3fa87c50dee 0x15a40df83f1123a 0x15ac480813720a6)) (q (w 0xaaa4a5c06d1d62 0x1ffc48e86f713a2 0x18ec59e83f11592 0xa2c0fc82230072) (w 0xeac381824f04ee 0x2418a80b50dae 0x24041e489e31296 0x3ac42dd83c51176))))) (q (q (q (q (w 0x12342b58d0d0f42 0xf0448e40b59986 0x61c06789a90ffe 0x3ac40bf85bb0292) (w 0x261c80588aa8783 0x6fc48e85fb0ffa 0x22ec48083c120a6 0x15a40858131003e)) (q (w 0x1c20a83c51896 0x330c49e848d016a 0x16cc68681690ad6 0x1e840ae88e11d62) (w 0x4bc21d81070ac6 0x159a05ac06d0b76 0x1c3431781ff1ea2 0x249a0b4c7091672))) (q (q (w 0x22941e0c8c90bca 0x24042f2c81f122a 0x93c13381690ad6 0x2c1d588bb0792) (w 0x5a630883c513c6 0x261c0d2807b1141 0x33c3f689a90ffe 0x16ec0a481870b4a)) (q (w 0x1c3240fc06d02fe 0xeac13b8b391f6e 0xc7c00f88f3103e 0x147588cab191e) (w 0x316448e401f9176 0x5242d287e30fea 0x179213bc06d1d62 0x9dc1d583c9049e)))) (q (q (q (w 0x22ec00f856b1202 0x12142468169078a 0x14d436886cb0bae 0x3ac405a84f70a32) (w 0x1e840ae861111c2 0x4bc21d81070ac6 0xf04857401f8b76 0x254c03d40b59926)) (q (w 0x42c06b8ac90ffe 0x91c2eb8565090a 0x1504365836b1eb6 0x4bc0f28b390e22) (w 0x22ec2dd891d1d62 0x196c0bf83c900da 0x1ee09788e111e6 0x1ff43d48f4b1261))) (q (q (w 0x15ac1d681e50bf6 0x3ac403d891d00da 0x7fc45d818b031a 0x238400f83bd0776) (w 0x4bc21d81070f42 0x7e0ae85630b76 0x1bda03dce9d0f45 0x99c02f8075139a)) (q (w 0xfc44f1807b03fe 0x3ac448e8e2d177e 0x23844798ded091a 0xf1486a806d0f42) (w 0x23c71e407b91c2 0x245c48688a105a2 0x402a06bc06d118a 0x1b446588a7022a)))))) (q (q (q (q (q (w 0x35c36c86f682d3 0x414c02f81bf00ea 0xc541d383a5135a 0x38b41f885590db6) (w 0xf1445d89010792 0x1b42b58ded1d62 0x22840e580d6831b 0x17ec4ed80b481af)) (q (w 0x5240b280d703ca 0x2d6036856b1202 0x843d882c51679 0x18d431e8aa70c7e) (w 0x1ff44c381690976 0xf2406b81f30bf6 0x240405a9053037e 0x1c20a83c51176))) (q (q (w 0x1e8475885bb031a 0x1b42b58ded091a 0x261c7a581688043 0x7942fd87fd0f52) (w 0x3ac445d83c901ae 0xf1403688f30ad6 0x238403d8021075a 0x57400f8b330bae)) (q (w 0x4bc2dd85630f42 0x244421d824d020e 0xe2c2dd8834803f 0x2f7427b83c70043) (w 0x10ec00f861d1666 0xb44493407b825e 0x23cc5a580b58872 0x16ec03d83c51176)))) (q (q (q (w 0x13dc01083c90716 0x7c30e8b3317ba 0x230a010c12f0876 0xf1404782d11432) (w 0xf241e3889f1166 0x1b4483890b0716 0x4bc01088e511aa 0x402a010c01f0876)) (q (w 0x1f2c085849f1ce6 0x1fb43f4898f130e 0x1b41a385a3011e 0x13dc2ec86da80f7) (w 0xf2405a844700f6 0x23cc30e83c71176 0x8409788e10b1e 0x390c2dd843b003e))) (q (q (w 0x10ec09788e1078a 0x247442988aa8043 0x1ee0368e431262 0x13dc5d4856b0b0d) (w 0x27e41e480b51696 0x23cc0ae88bb1c86 0x16cc09788e10b76 0xf1421d801f0042)) (q (w 0x7e488812f11c2 0x86245847f1455 0x218c43381150c9d 0x1ffc34c8db513de) (w 0x1c6c0df81ef00da 0x371c1e489cf1176 0x57450483c51df6 0x3bec4ea40b5820e))))) (q (q (q (q (w 0xd4a0b2c61b21fe 0x229c1ba820b022a 0x283a0b4c9211196 0x228a0c6c06d05a2) (w 0x39c44168873039e 0x6340df860f096a 0x21644e9816905a2 0x43920b4c06d0716)) (q (w 0x22a44978f39011e 0x216c4fa816911e2 0x28241e4806d0716 0x7c05a81650ba6) (w 0x57445d81071df6 0x2ea205aca09078a 0x22140aec5350a76 0x7c05a87a50b66))) (q (q (w 0x82c08a88a282cb 0x272403d88c082d3 0x16ec03683c3132a 0x2d40b28a090792) (w 0x7bc3488a7480f7 0x273c71b8fad0e22 0x3b1a05acb1b0cba 0x1e7c1f1836b1ff2)) (q (w 0xaac234895d1862 0x2b243ff824f04e2 0x62c0c381ef0756 0x390c2c785d5037e) (w 0x5b41de83aa82cb 0x2fa4234869b051e 0x1c242b086cb1862 0x5947e48437085a)))) (q (q (q (w 0x2d41e488bb0baa 0xf1c2e9858f1b8e 0x2d6083801f1412 0xf2405a86cf0bb1) (w 0x7c03d8a090b1e 0x5961e28a08816b 0x34c446e40b5816a 0x226415981d3109a)) (q (w 0x122c2dd83cf0d02 0xb147a4416d88fe 0x11fc245884d0d02 0x237442e8d308317) (w 0x5b445d820b0316 0x236446b88d10b76 0x1c5439e877b0fea 0x5742eb812f117a))) (q (q (w 0x3ac42d9801f0f4a 0x300a097c06d016a 0xdac19e8f55037e 0xf9a0b6c06d1d62) (w 0x1c342b58a0b173a 0x1ba40368eb102da 0xe8c1d48cf503fe 0x1a0416283c90cbe)) (q (w 0x16ec42686b52006 0x22ec23f848b090a 0x23ea0b6c5d70042 0x1b44768f1905a2) (w 0x248410588ca831b 0x2ea43658b10848f 0x15ac2c380d6849b 0x1a04127818d049a)))))))) (q (q (q (q (q (q (q (w 0x3ac42dd83c90cf6 0x1ec083816d1176 0x4bc010847f0916 0x16cc3d2815d0bae) (w 0x229a00fc01f016a 0x8649088cb13e2 0x37e200fc165003d 0x1ad43ba86110c7e)) (q (w 0x122c242818b0cf6 0x1fc434407b88fe 0x35e0368e8c816b 0x41e0f281d71111) (w 0x1ad2097c06d149d 0x57420d41658cbe 0xb0a0b6c01f1752 0xd4c16280750402))) (q (q (w 0x261c3c883e3034e 0x68a0c5c06d0f52 0x1b40d3418d80da 0x69e03685508347) (w 0x17ea126c06d0bfd 0x1b40d2426780da 0x6a603681a8834b 0x169a0f1c06d03c5)) (q (w 0x1b42d1427780da 0xd1e03685fc863f 0x155a1c5c06d0aa9 0x1b42a943a380da) (w 0xeee03685a88753 0x127a1dec06d1355 0x1b425043c180da 0xf9e036849c8787)))) (q (q (q (w 0x298a20dc06d0945 0x1b452d443980da 0x123603689528877 0x176a24ec06d16a5) (w 0x1b45cc449f80da 0x128e03689688943 0x21622a8c06d0e29 0x1b442b455380da)) (q (w 0x155e03689948aab 0x31ba2b1c06d10b5 0x1b45ca458780da 0x16960368b8a8b47) (w 0x31e22d3c06d18d9 0x1b469745a980da 0x175e036896c8bab 0x25d22edc06d1b55))) (q (q (w 0x1b467245e580da 0x17f60368eb28bf7 0x3c722ffc06d12d5 0x1b45c9469980da) (w 0x1bde0368f288db3 0x2ae238ac06d1e45 0x1b47d9473d80da 0x1e8e0368fe88f43)) (q (w 0x15323d2c06d11f5 0x1b450c454d80da 0x171603685c48fc7 0x368240fc06d202d) (w 0x1b45c0482d80da 0x77e03681de906b 0x167a0a1c06d0285 0x1b4814459f80da))))) (q (q (q (q (w 0x215e0368fe490a7 0x258242cc06d2059 0x1b481a485b80da 0x227e03689ba910b) (w 0x4102459c06d1b15 0x1b453f48c180da 0x2406036903691f7 0x2dba4a5c06d1551)) (q (w 0x1b4832495380da 0x2586036897692af 0x1ec24b4c06d2089 0x1b484c47b180da) (w 0x25b603689ee92d7 0x1a8a4bac06d20ad 0x1b450946a380da 0x25fe0368b8892ef))) (q (q (w 0x1fda4c7c06d2015 0x1b485b47f780da 0x3e1c3298f1080db 0x26ae04790a6932b) (w 0x6324dcc20b0875 0x9dc08587ed130e 0x26ee2218cf715a2 0x27362458bf11755)) (q (w 0x2c3a0b6cb0302d9 0x3e1c35d8f150482 0x1a54347861d0ca6 0x27561b9878c93a3) (w 0x3b8c46789250236 0x422418349e39206 0x4241e68ea9032e 0x22ec4f183c50626)))) (q (q (q (w 0xa441498fd905c2 0x163c2b581ff1cfe 0x1f7c1c549ef8c3a 0x27e61e7830693e3) (w 0x22ec172887b03c2 0x15ac4f7830d13c6 0x197c56e8bd50b1e 0x2fc435a861d0c7e)) (q (w 0x2c6c57d89d10d72 0x16542c786d70da6 0x3b4444e889693a3 0x24943e081a6913b) (w 0x18fc48187c19dc6 0x15ac30e8ddd17aa 0x278e30885950b1e 0x6fc0d78b411155))) (q (q (w 0x24442db8c9b0292 0x261c559866b088e 0x46c1d487e10fba 0x27be49588cf11e6) (w 0x326c06182bb14e9 0x3c5448189ef095e 0x1a1434a84810d76 0x2fc43298f870c36)) (q (w 0x184458d8afb13c6 0x274427b858f0ad6 0x438c209800a8577 0x194c42f863509b6) (w 0x42f468b49e38b1e 0x8924f7c58f09b6 0xf424fdc2b706c2 0x7fc175830f03da)))))) (q (q (q (q (q (w 0x65c1e481f0861f 0xa4417383170212 0xf3c86d4a0983fa 0xc3c19a833705ca) (w 0xc2187ca0903fe 0xd8c73f80b10076 0xc3c18683cd0796 0x1ae432f800b13f6)) (q (w 0x120c6a985af08b6 0x27bc20b80fb0902 0x2bec30685950b1e 0xa4c0c2804c8077) (w 0x13635c8491018a 0x22aa058c3571379 0x1f844c38185831a 0xc34481889d0752))) (q (q (w 0x2c4385865f03fe 0xe9c0d7804d0d2a 0x31dc01d85b70292 0x15ac3068afb037e) (w 0x1b5407d89e309ee 0x163c15d885113a2 0xda4467403b9636 0x1f6c1c5810b0236)) (q (w 0x1b341f8866d103a 0x18dc31d82590c22 0x7fc17182391176 0x15ac481892b11c2) (w 0x393c38286e90b1e 0x1c0c58d86b50d0a 0x374545404d8076 0xd4433683250066)))) (q (q (q (w 0x2acc1ed8147028a 0x1f743d487470f22 0x46c1b9838b0fc2 0x18441f888cf03c2) (w 0x18dc31d83c510f6 0xb8c11c82e91176 0x240c49581ff0456 0x1a140268e4f058a)) (q (w 0x163c2b58b1b0d6a 0x297401d87030dd2 0xec3818b1b15f6 0x82c50d838a8067) (w 0xf34467404d8236 0x78402683070163 0xba445d887b0102 0x7fc4798ee305c6))) (q (q (w 0x345c1628903124a 0x39846a986b50d2a 0x163c2b58b1b15f6 0x6c467481a681bb) (w 0x1dd43b987db0292 0x41a447082ab14a6 0x433447940fb9256 0x22ac0478a4c8457)) (q (w 0x37215dc8f31dc6 0xec38186e90066 0xce01d87031bba 0xee42886e903fd) (w 0x1c2438886e919b1 0x3eb471b865d052a 0xfdc404841a81bb 0xce0198e88861f))))) (q (q (q (q (w 0xcde3488fd90d71 0xf6e01985930c11 0x2f94042808b0615 0x1e440d1894d031a) (w 0x13dc1d187e1130e 0xe24190833d0a8e 0x6fc1fb836b119e 0x253405a433d9156)) (q (w 0x4c22240b58346 0x3d8c1f384ff0aee 0x1f2c1d1838b0c56 0x1d443a987db1092) (w 0x45c19e83c5016a 0x1c3459c85251156 0xfdc37387090c7e 0x2d62c9860b037e))) (q (q (w 0x1e3419ec3cf1175 0x2d41e688cf0236 0x12d4386836b0c7e 0x24941fb870909da) (w 0xf6c48188f3184a 0xfac56285e30dce 0x2d649a80330b26 0x24442878d030b69)) (q (w 0x164c373870d016a 0x22ea019c9350066 0x330417089870386 0x187443f803b0fda) (w 0x1b9c7dc40b59222 0x233a1edc7090d6a 0xbd41ab880f168a 0x1b5c313836b022e)))) (q (q (q (w 0x1b9c29a86110e1a 0x27a445d44179666 0x2d4340824f0566 0x2ee423f884d058a) (w 0x23cc1fb841707de 0x6fc48189110b76 0x249449a80331b8e 0x1d472040b59156)) (q (w 0xbd41ab84b1119e 0x1c3436b83f106d6 0x35ac2ee86e7082e 0x22ac05a8bab08fe) (w 0x371c30781bf1206 0x194c492865f0c7e 0x2d649a803307b6 0x1b9c29a90f30e19))) (q (q (w 0x23cc1fb89d4882f 0x105c1f7847f1756 0xf3c46788bb0236 0x194c49280b5079a) (w 0x24d41ed863f0cbe 0x24d406e89030066 0x3ec1e288ce816b 0xb1445d8925009a)) (q (w 0x15ac17289f8809b 0x204340804c81bb 0x24941fb887b19ea 0x82c03d404d9176) (w 0xec1e6861d119e 0x22ec15d804d1982 0x23cc44981d701ba 0x299435a8d170cbe))))))) (q (q (q (q (q (q (w 0x371c2458bf1124a 0x164c2ca8d4715f6 0x24d448180b50ad6 0x20142f5404d8066) (w 0xcdc5d081fe80f7 0x17744dd86e70a6a 0x1ec455894f029a 0x183c0df877d0b76)) (q (w 0x5fc73583db0cbe 0x2444026801f0b1e 0x9da03dc9350066 0x28d4424889f0cd2) (w 0x22ac3a78751029a 0xfc403a81b50386 0x12ac25782c50186 0x39e41f78cf7109a))) (q (q (w 0x16ec03d861d1256 0x18fc14f860f037e 0x39ac1ed8a3b0ca6 0x13400f858f02fe) (w 0x1a7449a80331222 0x19742018a7880f7 0x2d62c78dc703de 0x37658a8d6b0ac1)) (q (w 0xf3c455814d1375 0x1ec45d81bf0b76 0x183c3be80b51126 0x244449a801f0b1e) (w 0x7c207dc033009a 0x22ec07d8ae51d5e 0x1df405a889300f6 0x24d400f858f0c1e)))) (q (q (q (w 0x105a026c033009a 0x2ce429a86d706ae 0x180458d86e70e1a 0x1360198935009a) (w 0x7fa03dca110745 0x3eb471b8241052a 0x1c2438886e909ce 0x13458185950cba)) (q (w 0x2fa2019c033126a 0x3cba026c4e10d5a 0x177205ac18d129a 0x21b207dce89109a) (w 0x1fc0d141c39ed2 0xaee22989ea8483 0x22ea1edc0251c2d 0x30dc1e144178586))) (q (q (w 0x15f42c187b4888b 0x15f619f83888a8f 0x429a2c1c3f10785 0x25140d245e39e96) (w 0x18060a588210bd7 0x297a334c0950961 0x11ec3544695825a 0x13043fa882b068e)) (q (w 0x1c1609a8db28d5b 0x1c44386865d1a45 0x1dd604783c28ee7 0x1c341b483c51d79) (w 0x12dc2df83469013 0x207652283c2901f 0x4e2410c14b0349 0x932436c0050012))))) (q (q (q (q (w 0x1eb243fc74d0fea 0xaa23d6c52901ce 0x8bc712494f845e 0xaac06f8047002e) (w 0x1dec0d181a5055a 0x2dca4ddc329130e 0x197435d49bd8a2e 0x2756519834693a3)) (q (w 0xa565f8829516c1 0x1a2a4f1c6911d01 0x8dc64149e984b2 0x27ee4a78f6e93f3) (w 0xf823adc37f0eb5 0x26ee3d483e31376 0x4340a280db0319 0xdb41d783dc81b7))) (q (q (w 0x94412b872f03ee 0xab415582030412 0x33a504c7a90ef6 0x3240cc41898312) (w 0x6664c385508193 0x282e03181630321 0x168a507c1fb0cc9 0x274c7a14a1384b2)) (q (w 0x10bc59b4a198ea2 0xb4c4a14a1b886a 0x5d60ba85b69287 0xa52515c7d70751) (w 0x13f40974a3389b6 0x293e27e83ba825f 0xeea52dc6131251 0x184c61347e58fca)))) (q (q (q (w 0x194c6ee8bce94bb 0x45c8078b4094bf 0x332a531c56b0396 0x29e63298ddd0c42) (w 0xc1e2c7856b060e 0x12bc1f880751499 0x25cc6a14a4d962a 0x184c03a87dd1302)) (q (w 0x18fc51d8b7d1b1a 0x42f44958d531222 0x45c1838a4d08aa 0x30340df81eb1156) (w 0xcc35e869d1f92 0x163c48185930ad6 0x390c38d8afb09c2 0x53453143079d62))) (q (q (w 0xcc52690bd1222 0x13842c789030ad6 0x224c0eb8e4315f6 0x1f76758871b060e) (w 0x22ac18381b10ab9 0x3ac438d90bd0fba 0x4441938a8a8abb 0x1b0c36488bb040a)) (q (w 0x378431486711b1a 0x25cc55987db1072 0x1fa43f383f107fa 0x184c2ae83bb0fb2) (w 0x244431f8a3b09fa 0x115485e892b1aa6 0x15ac34e80330886 0x2bec270858f1206)))))) (q (q (q (q (q (w 0x22ac7218eb10e36 0x7ec6d441118fba 0x2d8453a82eb0e16 0x2eac57286531466) (w 0x1af43018fcf0222 0x13842ca858f0066 0x390c758871b15f6 0x2732088c7dd1156)) (q (w 0x163c0888c9b08fe 0x2bec27085930b2a 0x4467588e430e36 0x1f04309867b1255) (w 0x13f4492861f0c7e 0x122c4888bf10d6a 0x15ac01986bd15b6 0x13842c789030b2a))) (q (q (w 0x3ac4721871b15f6 0xf3c0f842058222 0x197c14980c505d6 0x183435a86b90922) (w 0x390c38d8afb09c2 0x366448840c59d62 0x1a14347892b187e 0xcc35e8925018a)) (q (w 0xc1c2c789030ad6 0x2bec102811111e6 0x29e47588e430e36 0x163c72180330d7a) (w 0x3160888eb10e36 0xa0c02190110d19 0x206c1fc866b0ce2 0x203440387cd0fbe)))) (q (q (q (w 0x1f04313830f0a02 0x24ac30986b50c7e 0x11bc2b5869d0066 0x3b8c492844311e6) (w 0x1384062848117e2 0x163c4818e4315f6 0x8160888eb10e36 0x22ac4708fcf04d9)) (q (w 0x24445db814d0362 0x249430f82051932 0x110c2408d4717e2 0x224c08888f3018a) (w 0x15ac01986bd060e 0x13842c789030b2a 0x3ac4721871b15f6 0x3146678ac4818b))) (q (q (w 0x1c6c72180330d7a 0x45c2f441119d62 0x30c45584b107e2 0x136c4e3803303da) (w 0x197458189110b76 0x3ac4562871b0222 0x271a102c0c51c86 0x44432e8dc903e2)) (q (w 0x1c6c0628eb109b6 0x46c058426d9c86 0x16ec1f885e904da 0x2eac58184431222) (w 0xcc35e8ac519a2 0x197475884db018a 0x390c38d89030222 0xbac67a8e3e84db))))) (q (q (q (q (w 0x2b14668861f0152 0x390c01986bd018a 0x2202183ceb10e36 0x1a646f988cf078a) (w 0xc1c455830f9a7e 0x81413684b100ea 0x372432f89c7037e 0x261c23f8c2d08da)) (q (w 0x2eac221831f0fda 0x16ec35e8cd109b6 0x2c0c488803309fa 0x1c6c48181110cba) (w 0x3147218eb1158a 0xc1e1878910840b 0x1d418381b51155 0x136c6e489c7037e))) (q (q (w 0x1c6c088865d1606 0x3147218eb1158a 0x9b401180d0860f 0x3bdc18384b11c62) (w 0x1fb44c382050d72 0x110c61684fd063e 0x37245818bab1222 0x16ec66881110cba)) (q (w 0xcc35e84db158a 0x314758871b1c86 0x11fc23441119206 0x60c0a083a2840b) (w 0x1fb43f3874b0fb6 0x224c0d885db146e 0xcc48884fd14a6 0x506758871b1c86)))) (q (q (q (w 0xb3c1558e8b0745 0x21ec11588cf0236 0x414445581ed079a 0x24941fb860f037e) (w 0x31435e860919a2 0x240c27e811111e6 0x3ac438d8e430066 0x46c1d187e1130e)) (q (w 0x22ec12783c5119e 0x5044708c9d0d06 0x16ec30781bf040a 0x334449283f70c3e) (w 0x182408888f30d7a 0x240c48884fd018a 0x3ac438d8e430066 0x5060a088e08307))) (q (q (w 0x46c2f4844320d6 0x390c0198911037e 0x502136ceb10e36 0x60c13688cf078a) (w 0x187c2dd860f037e 0x1824668892507ee 0x31475880330d7a 0x444479871b1c86)) (q (w 0x334c58141419206 0xcc35e86090282 0x1c6c72180c51d62 0x5046698dc68283) (w 0x3ac401986bd0c12 0x50638d8e43018a 0x244427e8a5d1255 0x2d5c31f865d1606))))))))) (q (q (q (q (q (q (q (q (w 0x16ec08888f31206 0x1af43048cd1124a 0x390c0628eb10066 0x22ea0a0c1410e36) (w 0x261c0d24183855a 0x2e3c5f4426d8f9e 0x334458185410c3e 0x31438d80330d7a)) (q (w 0x2c6c27384e10222 0xc1e7588e430282 0x16d40a481af0309 0xe8c27b84fd1222) (w 0x6fc38d8e430066 0x261c75880c50c16 0x6163e487db0f9e 0x233c1e681171155))) (q (q (w 0x240c0c2830f8236 0x12d408888f30786 0x233a0c2c3070282 0x8041ae82411432) (w 0x404c31d836b022e 0x6fc481871b0ca6 0xfc406283070c16 0x13b443d807f030a)) (q (w 0x23cc7588e430282 0x6141fb89250222 0x444479890300fe 0x390c0a084ed10f6) (w 0x1bb467143079d62 0x194c5e790130c76 0x1c6c1f883f7124a 0x4444798903018a)))) (q (q (q (w 0x3ac472181411636 0xf3c11588ba87f3 0xf341fc81850457 0x13b408883071156) (w 0x6167588e430282 0x23843648301119d 0x22ac0ba84f7079a 0x1fc2218b0316a2)) (q (w 0x398c1e183e71222 0x203440387cd106e 0x24941fb86130c4e 0x1c6c019863f0ca6) (w 0x12d408888f31206 0x13b443d84e709c2 0x24ac7588e430282 0x2f445a84175830a))) (q (q (w 0x444062871b1606 0x50458d84e709c2 0x5d40c28eb11c86 0x1f6c18783a2860f) (w 0x244427e8e630f92 0x1c6c7218033060e 0x44447989031d62 0x6144958141096a)) (q (w 0xfdc5e58924860f 0x6143108175060e 0xcc35e814109ce 0x240c758871b1c86) (w 0x8aa088c11111e6 0x390c75884db09da 0xfec106825e8283 0x11c14180e5064e))))) (q (q (q (q (w 0x1b24313862916b2 0xeec77a866b0d86 0x28d440d88371092 0x111c30987c70f92) (w 0x1fc0a088aa81cb 0x12d422380e50782 0x249447984ed10f6 0x18fc284891109ee)) (q (w 0x334c5f185370e12 0x2c6c26d80330d7a 0x1c6c0888eb11c86 0x2fa449540e5818a) (w 0x142429b8b8f01ca 0x1af4669861f17c6 0x1c6c06281110066 0x390c58d84db09c2))) (q (q (w 0x207412040e59d62 0x6cc455414180fe 0x158408583f10282 0x6fc0728cb70aca) (w 0x31408880330d7a 0x13b443d84b50e36 0x3ac472184db11e6 0x327c668815c81cb)) (q (w 0x334c26d8b1b01ca 0x3ac401986bd0222 0x396721871b018a 0x1824307853518c1) (w 0x3140888eb101ca 0x5b43be800a8283 0x1af4669860919a2 0x3147588e430066)))) (q (q (q (w 0x418c07281110e36 0x333c32f8695070a 0x33440b680dd16be 0x1c34307814103e2) (w 0x3946e486090a82 0xcc35e811119a6 0x3ac4721871b018a 0x1cc1728ef882bb)) (q (w 0x1e340fe8f511176 0x7c40ae88cf0712 0x42c1b58b5f0282 0x14d42a085650e1a) (w 0x24946e4860f07da 0xfc4667865f0c7e 0x334c668816d01ba 0x1c6c01986bd0222))) (q (q (w 0x3ac407286091c86 0x2a40f84073818a 0x30c0fe8a750153 0x2a417540dd8712) (w 0x30c38686f103fa 0x3741e681f08153 0x33dc25780c30152 0x2c0c03980fb07de)) (q (w 0x33440b6860f1b92 0x3943048ccf0cbe 0xcc35e811119a6 0x390c38d80c51d62) (w 0xfbc5f888548067 0x2372039ced5153e 0x359438840a98602 0x34cc050805e818b)))))) (q (q (q (q (q (w 0xea206ec46115b2 0x39c430640e59422 0xc041aa40fb83da 0xf045228bf28223) (w 0x57613683c08283 0x5d60ad87e51341 0x6920c2c5f91929 0x1f8c45e41b380fa)) (q (w 0x2e7a0f6cf5911b2 0x13f41d1422b88fe 0xc1e2fc87f484db 0x1922187c5f90f3d) (w 0x213c44443f98066 0x23521fdc03311ae 0x25b223fc953016a 0x11f45f444e783c2))) (q (q (w 0x16ec1a3455d8cf6 0x4540e58e268bb7 0x2f2c21686348bd3 0x189e53485628c07) (w 0x1b0e2bc81170751 0x158c0c28a690df1 0x1c6e0e58b408df3 0x15523a5c7df0745)) (q (w 0x23c0d446c78d8e 0x6a424d83a28f1b 0x137c35c47c18776 0x1f261e388ba8f8f) (w 0xd0a05fc0bf1dbd 0x18bc38443438676 0x7ec0fe82ec8fb3 0x1c242be87108fbb)))) (q (q (q (w 0x1f9e55985628afb 0x6123f4c2a506a5 0x114c6fa47ed85a2 0x201e4c184af0962) (w 0x1cb240ec4c9068d 0x12ec126472d864a 0x254e2e0827690ab 0x1942409c2351025)) (q (w 0x1f342ab49c78696 0x286674786ba939b 0x30ea51bc4470775 0x34242dc84490a36) (w 0x1b5c2a08982949b 0x2c0b880f70156 0x12ac2598a4d0b5a 0x15041d386d694bb))) (q (q (w 0x112465483ef1c8a 0x16b452e80a5004e 0x12ac24284b3149a 0x26a45648a30874f) (w 0x158a2d6c3ab075a 0x3e442f04a3193ea 0x16b451882ad055e 0x88c11d870f147e)) (q (w 0x135c21b84490402 0x16e477986cb1176 0x24f44f68db71a12 0x27c04a80531c5a) (w 0x12ac1d3800500aa 0x2a221d3c4b300ea 0xe7c021801104aa 0x155c39c85a5034a))))) (q (q (q (q (w 0x1ed22d6c55513ba 0x5022f0c56d0ae2 0x2734414414180fe 0x1e7c4228b669053) (w 0x145c28a831a9463 0x254e0a88952947f 0xecc526c0331291 0x155a0edc1db14bb)) (q (w 0x2a22531c3f713e2 0x8cc0078285065a 0x51c1f180db028a 0x10bc6a3400f8346) (w 0x16d206dc4af0962 0x5b20a2c5b11d06 0xda0a3cbb30b1e 0x12c411d80c1003a))) (q (q (w 0x183c38884410c76 0x762ca8659080a 0xf7a01bc1c5109d 0xcc2aa400f801e) (w 0x8ce3f386708183 0x612196c37511bd 0x56c46e442f8066 0x2e9c2a844419216)) (q (w 0x29a618085a28fcf 0x15e408d8a0d0715 0x10d621a84f4941b 0x34cc147867704f1) (w 0xcc3d242798586 0xe8c293850694f3 0x1a3c0394a7f8716 0x12c4318827880e7)))) (q (q (q (w 0x27479d87c7095e 0x9e626f83cb05ca 0x692540c1991341 0xdb41b883b11f82) (w 0x6144a489870246 0x2a0e01985510872 0x3e8c1ce83af0e55 0x3e147fe4a8d8342)) (q (w 0x2a1c54685a50942 0x2a3601985510e76 0x2a76231826f0d05 0x2d42554c1990349) (w 0x22c5464aad8a12 0xec41b88ab1810a 0x1e7c1f083e31506 0x416a541c0330bf2))) (q (q (w 0x37fa559c5b708fa 0x17ac1f04ab9880a 0x2aee22f8fd48bd7 0x288a561c47d18f5) (w 0x160c2b34a2381e2 0x2b3e08a897e8b07 0x25024dac9b509dd 0x4542464ad188be)) (q (w 0x12d45364ad786e6 0x61e0c3818895b7 0x106a064c0cb0191 0xdcc1a940cb811e) (w 0x49c03d8d3e8313 0x299649e8a6495cb 0x175a57ccdf90aa5 0x29644894afd83ca))))))) (q (q (q (q (q (q (w 0x192c76c83a894b3 0x3fd257fc5530fb6 0x2c166e38c0d03de 0x375a136c3f704d9) (w 0x330c09c4b0988fa 0x2c3601985569617 0x2c32587d079122d 0x14dc29049f193e2)) (q (w 0x2c7e1688930963b 0x2c766bd8b1d0e19 0x2c964c78a450195 0x245a593c08f1145) (w 0x1882596ce591dda 0x2cf67178ad508c6 0x41fa5a3c5a51141 0x22aa032c00500ca))) (q (q (w 0x2d2e47088931042 0x1dfe0ad877f0349 0x1b9c5a8c3891f0d 0x2d4e0fc81fd1982) (w 0x27e25accf9f0529 0x1ba47c34b5f884e 0x46c1c54385870a 0x42aa5b5c57516d3)) (q (w 0x11f42584b6f800a 0x10ec4504b818966 0x70a21dc917116a 0x24420e1c07d1ece) (w 0x1a643a78a3504ee 0x13dc0d348b59e36 0x146409685689713 0xcc6174b8b881e)))) (q (q (q (w 0x2e562b982669727 0x262a5ccc65f0d75 0x18724c5c3ef1986 0x18ce71085150c66) (w 0xe2a334c669128d 0xfb466b4a119422 0x7626a801c973b 0x282a5d0c71f1e95)) (q (w 0x1c7440e4a0b83d2 0x215638e8854903b 0x43624b5c71912d5 0x29446104ba78916) (w 0x294652890ba975b 0x2b5a356c71d0d59 0x7e40324ad78396 0x22ce38e88b280cb))) (q (q (w 0x18023d8c71d0f61 0xde45064601838a 0x70e0cd81c2941b 0x167a334c0050cd1) (w 0x1c7c39b459f839a 0x178e38f85e28e6f 0x1a8a38fc3eb1369 0x17b45b946a38e42)) (q (w 0x1c8614189e88bdb 0x3f6a0a7c14f1181 0xcc1f048c189ba 0x25ae37a896a936b) (w 0x265238bc71711f5 0x1c744ba48fb83fa 0x13626d804c8e3b 0x17b238fc3ed0e3d))))) (q (q (q (q (w 0x1bd40a745ed881e 0x1f416785ea829f 0x25d623e86088bd7 0x3a045b08b531c99) (w 0x82c3208a94932b 0x2a561bc889693d3 0x2a5a9c2c71025 0x3cf42b48171082a)) (q (w 0x37da0b8c51520fa 0x361c2574bb59306 0x1b2c2b04bb79282 0x2f46276887a9773) (w 0x5021c7c38f1155 0x124c4828f2102b6 0x119e23e84668283 0x244c48c8a5915f1))) (q (q (w 0x5060a088709233 0x2be602980571a11 0x1b5a5eac5330ee5 0x15d4126435b86b6) (w 0x24ce373893297b3 0x1ad25efc69b17d1 0x1a3c2ae86b91c22 0x4544614be19bd2)) (q (w 0x2f9e08a88ce97c7 0x6b645590590359 0x238214bc2970325 0x22ac49589110662) (w 0xe0c46f433191e6 0x2fd61bc84a297e7 0x226c472815b11a1 0x28de0ad8a3697f7)))) (q (q (q (w 0x24144628acf11ad 0x41540d24c039142 0xc5436d46998d32 0x14c0be43158a32) (w 0x24ac2238174980f 0x23cc455891111c2 0x24540a088d682eb 0x2b20a0c8a111ce)) (q (w 0x2442056c0070012 0xc8c1854c0f9d7e 0x6fc0ca81d88647 0x305654a88a89823) (w 0x24ba196c32d1179 0x24ba60bc8cb06ea 0x2b2444f4c1b8e3a 0x14f43794c218ffe))) (q (q (w 0x22fc56788d0984f 0x218a614c89b11ca 0x692615c8a705ba 0x3d4c450487f90fe) (w 0xc1e0198306985b 0x65a529ca5311c1 0x69a025c04b180e 0x2afc2dc4c0787ee)) (q (w 0x3d7c3414abf8b6e 0x37bc7cb4c2f8cf6 0x230673684dd1182 0x182261bc4612139) (w 0x297c6ee801d1b3e 0x2e7632984db173a 0x30ee3ef88f70751 0x30f61d083011269)))))) (q (q (q (q (q (w 0x30fe46381271145 0x310e29d893d1b45 0x69a626cafb0e21 0x12ec46e4a1f943e) (w 0x186c5df8c2e989f 0x2e661718b9898a7 0x3a820b2c68f02c9 0x31042da4c598dd2)) (q (w 0x14545cd84650aca 0x11cc2d44c41a0be 0x316461745a987ce 0x319e45b894898c3) (w 0xe6c023827f0ed9 0xe0c4544c6d873a 0x2a7c2638d5e98df 0x13a458244c78806))) (q (q (w 0x13b438f44e99f92 0x30347678af31ce2 0x303426e8ece8e3f 0x27bc565471f8e3e) (w 0x2e2c30e86da9597 0x1dc25c5c3130a32 0x218c12c82cf03c2 0x1d46fe8d271176)) (q (w 0x30ac4a44c0d8066 0x22645298c0c9857 0x2e2e45283c51716 0x30363298c4319a1) (w 0x171604082d30b89 0x23540a68f2b1101 0xecc4414c739e36 0x31ee2bc8a3098f3)))) (q (q (q (w 0x642641c2591059 0x321618e80f701da 0x26ea643d01d1185 0xcc5648877039e) (w 0x30ae0198c2a9923 0x35f264ac5791151 0x1df44f584b100ae 0x23c460d891a993b)) (q (w 0x257c2b885c29837 0x2b4c00f4ca7868e 0x5441d9882c9963 0x334e0038e6482a3) (w 0xdc46e18fcd0e55 0x21c3bb4cd586da 0x4847a74cd784ae 0x11c423c866a99b3))) (q (q (w 0x3a042438b6088e3 0x1ce1f6807299c7 0x27461f78a9f13a1 0x346436b8d010e19) (w 0x2a7c68486e70a1e 0x2082672c45f09ae 0x2ec35541998332 0x42b205dc4290856)) (q (w 0x381c645442b8c36 0x339e30d84091d2e 0x142c5aa8d851e8d 0x2f8663b8be099d3) (w 0x33ce46d861311b1 0x175a67bce691191 0x9644c64cf98ae6 0x346450d83ee9a03))))) (q (q (q (q (w 0x340e01985509437 0x106a57bcdc715ed 0xcc4e6441b8f9a 0x1dbe3b782629a1b) (w 0x4222625c5151895 0xcc0cc4d178b9a 0x345e68b884a8333 0x6a4691c7391619)) (q (w 0x25842a783529a4f 0x18a430c880306de 0x15443c8856312e6 0x137426d8ac886df) (w 0x19ec4c886829a5f 0x21dc0e788a68d07 0x350e2318dd29323 0x351e6e88e9707dd))) (q (q (w 0x18c08483410329 0x45c4bf43418012 0x13f40ad83ba9a97 0x189e31386aa9aaf) (w 0x356e167807d1375 0x3f247e38da70c15 0x21dc03e88a69ac3 0x359e45b81849acb)) (q (w 0x1e926b9c1cb1151 0x168a6bec24f058a 0x11546904d87a0d2 0x36666ad85509b17) (w 0x2262115c4850455 0x361c6cdcf310b4a 0x361e0a48a5302ce 0x370c4538f850e35)))) (q (q (q (w 0xb4446e837b079a 0x15440c287390f52 0x22ec0068033161a 0xe2c08b8ec89b3f) (w 0x2646d0c4b107e2 0x175c0f184b510d2 0xcc46e88d720f6 0x2c344e487df1206)) (q (w 0x110438d41e3878a 0x3f045a04da3914e 0x229c16582c706f6 0x15443d488571292) (w 0x2d047c28e769b4b 0x36941d883291156 0x340f18d9f079a 0x22ec58687391206))) (q (q (w 0x78e1e280330796 0xea26cfc6531af1 0x1f7c6d04da58fbe 0xcc2eb8de3096a) (w 0x1ec656d87b09b43 0x22640d180751b41 0x240c46b907b1e62 0x18fc3d84da1878a)) (q (w 0xf2c45d82d11af2 0x143c37386d68f63 0x941b18b8107de 0x36ae6bc86590826) (w 0x33364538ccd122d 0x52466687b11239 0x2bec49e884b0b6a 0x1b5c1ab870d0ad6)))))))) (q (q (q (q (q (q (w 0x12d41f7850f0dce 0x27045368b811206 0x35e41e686590066 0x1ec66d58d9f0826) (w 0x22ce49888b310f5 0x15ac57d884b123a 0x1b9c36b83570e1a 0x33321abc3ef0a1e)) (q (w 0xda41b58737161e 0x133c0a486d11096 0x2e7c2db85b1096a 0x240c1ab822b08a6) (w 0x1ec404c8c4b1592 0xcc1e588bb1b56 0x18fc6cf86591aea 0xd5e6bc83cd0442))) (q (q (w 0x26441b581170919 0x286c313870d114e 0x1c4818d2b156e 0x12d403a863f0066) (w 0x29c45d8ac9166e 0x32a44bc80991b3e 0x2a8c05290bf1c8a 0x35e432c83c50826)) (q (w 0x1b466ba83570c42 0xda413981fd1909 0x3a4c0f98b090912 0x1424647858f07de) (w 0x391465489790da2 0x26405280a7004a 0x2a8c85f83c5166e 0x88400283570c42)))) (q (q (q (w 0x367c32c8d750826 0x17b452a43579af2 0x8840028b3f191e 0x13d404c84b28bdb) (w 0x165c1f6846d17ee 0x35e432c8413000a 0x13d66cf83570bda 0x4240cb83ad18cd)) (q (w 0xcc1e58369061a 0x164c1ab83c52036 0x291c0f881bf0456 0x1c6cf8e93079a) (w 0x369c5cf84831eee 0x88472984f515f6 0x29b40128d790826 0x88472984f51b4e))) (q (q (w 0x2f6448e44f58826 0xb4435588311392 0x240c6bc863f0066 0x17b442583cb1176) (w 0x33322c9cd9f06ae 0x1b464538b0f0882 0xcc1e6884b0b26 0xd5c2f683c51206)) (q (w 0x2c3c57e45939b3e 0xd5c2f68033122e 0xf3442547379b3e 0x9436683688f63) (w 0x35d41108a6d0e1a 0x2b6c2c9483189ea 0x221412c8f309323 0x26415588950346))))) (q (q (q (q (w 0x1d344ae899100ea 0x20c41b589930f3e 0xb442c984b51812 0x104c1108e53078a) (w 0x17b43d883cb1176 0x229a2c9cd9f06ae 0x1cdc2cf84b51812 0xcc2c989171216)) (q (w 0x367c1ab85ed1206 0x18241158bf68b27 0x182c0df81848e6f 0xbbc45b806f0ba6) (w 0x12cc1b580a704f6 0x133c373846d0e1a 0x7fc39b84dd1402 0x394c27a859319e2))) (q (q (w 0x196c20982210066 0xd5c1e280051af2 0x189c51d406f9b3e 0x13741e5863f116e) (w 0x367c6bc86230066 0x1b44481427b896a 0xbbc168862685df 0xf2c42588bb05df)) (q (w 0x18fc01984b504f6 0x17b41e283cd1af2 0x209213dcd9f06ae 0xec423c868b0eb6) (w 0x1ce44158da10d4e 0x2c342fc81850652 0x188433382d110ae 0xf2c45d82ef1aea)))) (q (q (q (w 0xf1403783cd1096 0x35e431f83570bda 0x392177c0331b3e 0x229c6d184fd022e) (w 0xbbc587892d1216 0xf14481806f079a 0xbbe6cf83570bda 0xfbc57d90c11691)) (q (w 0x9ec1778d591eee 0x19640378621079a 0x1be2098d791aea 0x2d0213dc1ef09d1) (w 0x1ce4177c8ab20b2 0x42221abc903161a 0xd5c27ac1bf1ac2 0x164e2c7870486af))) (q (q (w 0xd5e2c983cd06ad 0x294c019908907c1 0x2e7a2e9c4dd1816 0xf141ab8609217a) (w 0x294c84383e08bdb 0x101c574468b8b9a 0x22ec45b8d2f0132 0xcc18785d2880f)) (q (w 0x1bc7d08407079a 0x164c1e283570796 0x17b43d4868a8ba7 0x101c1e680330aa2) (w 0xd5c1e5806f1f42 0x17b62e98593078a 0x1dec155905d1155 0x361c2a88d9b0726)))))) (q (q (q (q (q (w 0x34a42da83e10292 0x182c5888537037e 0xcc5818afb07de 0x3e8420388bb079a) (w 0xf141ab83cb00de 0x17b426a85d30b26 0x3e6a187c033061e 0xd5c1878ba313de)) (q (w 0xc3e0378593078a 0x1bc5cf845f1f1d 0x41a43d1892a86af 0x2a4a1f0c925126a) (w 0xcc1f04407804a 0x2e7c22f8443078a 0x358c1e588bb00de 0x2e7c22f83570c3a))) (q (q (w 0x352c455435780de 0x167c46a43e19222 0xc3c01988d71132 0x1ec41ab83cd07c2) (w 0xc3c01983c51206 0x238445a8b8a86af 0x406c08481911cb6 0x35ec30e83c5178a)) (q (w 0x114c6ac84830f62 0x1d405281f30886 0x2e7c66185911ad6 0x2bd44cf8dbf1bee) (w 0xd5c38281350822 0x1be187806f000e 0x1bc2688cc30e09 0xd5e827891c8213)))) (q (q (q (w 0x1ec41ab85d71239 0xcc03784b50212 0x18fc459406f861e 0x15ac1b48ebd0e16) (w 0x80482e82ac8213 0x25c42a881090ef6 0x22dc01983c5079a 0x78c382813515ea)) (q (w 0x175c037829f061e 0x78c382856b0066 0x359a084c06f061e 0xa7c019810906d6) (w 0xc3c0f1410980de 0x4d46df435780de 0x42404c83570907 0x26604c84828213))) (q (q (w 0x1c14208806f14cd 0x22821abc099061e 0x21c41ab80a51b32 0xc3c08480330132) (w 0xc3c0f183cb1176 0x1be18787b100de 0x1a0204cc13515e9 0x42a2084c4631a66)) (q (w 0x15843b9853708ae 0xbce0fd82f283c7 0xc3e16886f90ded 0xd5e1f8807515c9) (w 0x6f2241cd9d0cf9 0x38722c9c1630126 0x31722cfce2d0abe 0x2fe41f7842d1772))))) (q (q (w 0x30045e783ef18c6 0x174e3298ce31986 0x36fa2f6cf7d0c6d 0x38bc2548d450056) (w 0x1b465c083ee8d17 0x1b9c2b2835b0e19 0x1be61f786f78a16 0xcdc35c82b504e5)) (q (w 0x13447c984550d1e 0x31632f80c48e6f 0x197e1f5858b2109 0x2dca3adc9f71751) (w 0x27c00585190256 0x2a3d8d06d014a 0x2bb4098812b02e6 0xb8c51502e2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(7,53174921293828390166813329548462178314),(14,1121523315909451977),(15,1094496220117393614),(16,4868347812306426716789043829792810),(25,129),(27,11806492700365767827485),(29,616567590146571189319584022696),(37,36558191914900458220800452084559372427),(38,72846451650959024357851345),(50,6494033124651959435403),(52,72845418363038630533013646),(54,136354877931617),(55,136903090692231),(57,9187564045424532250829),(61,1292580927314640918),(72,23575750664013640577925126),(76,968389382498607239),(84,8855274888140710928435),(86,927828394523099279),(88,1302582),(89,117659959279767),(90,86445058993852977741291542),(93,2596428230617843604473831256891406),(95,537329149327595157081480634511),(96,416),(98,1121528812863619241),(100,66498631664601462463430801),(101,12322780866295170981919),(107,66524144861216),(109,995414828620832910),(110,8080610766818475344011),(114,1292581477406097430),(117,66498742345067554189582476),(125,1013430876665798801),(127,1058470171273437386),(131,15033663521),(132,1062978718636040331),(136,11437499272096353927190),(140,102265050841121),(151,4722884447410435317786),(157,1540284404713799735),(159,12618090910408166268998),(160,38884462676264130927647717288361721888),(161,130869503854043089011351566),(162,66499000698567076326113426),(163,75264118786712700137881800),(167,1080990362527006776),(168,576510784042254365),(174,24181431311140196295327758),(175,27202970889757340920266758),(178,9187564045424129581225),(180,8486213872887242481687),(182,69521536658088626178605256),(184,8966158071747717996703),(186,579421832443623280708759584782),(193,1360182748199043086),(194,70372502667296),(195,66800826086393288456257672),(196,170427993604118),(197,8782716688778993129001801920798742),(198,1288047087694594070),(204,265729972281516046),(209,1288047087694561294),(210,1288047087694594062),(211,1540279456911474758),(212,1288046537603203086),(213,12323352861932566167599),(214,104580717454789900630212700),(216,119857236893723),(217,10551749296938616569873),(225,74961296671137834283032591),(227,10551974491763392094230),(236,123155906789409),(237,32438814482449),(238,1008893188419747873),(239,53330273763357),(241,5050926654774266365506549070626955),(246,6125867125761287662362824324538382),(250,911232676960712175905661231149),(251,222104838832168),(258,995415378242396298),(262,31131758528153741401669642),(263,73450766923757856256327884),(267,1121523314097250473),(275,8892366585803186692230),(277,121509928083591),(281,576519582752784426),(286,13423141001),(288,10551893412126692392977),(291,8855473083357954695207),(294,12987084341976047943712),(302,13355924648406880313355),(303,17531121683048928624328710),(307,12987084341976316444704),(308,1085496717980688557),(310,103367400792108542871592982),(315,1558296054712582170),(316,1085481322133446801),(317,136904298438801),(330,1121528813870252205),(331,66497783078335928956305556),(334,134706416476340),(346,71335294263840300300902575),(348,100067437764751),(349,8523382168583667310797),(367,33851841631294956146851856),(375,10552519497145815588896),(376,117659959222411),(377,131953543487632),(387,353),(389,34456525915544701768908806),(391,38690090848694060877996064),(394,1094498968694907027),(399,1558296054712647754),(401,34456525938062699905761286),(405,7626502960197297506168624367894600),(406,1116994974383554617),(408,38884340952089902412462124257499275296),(409,133605830893749),(411,1085496716772851885),(414,1302574),(416,544757696257672149702823518347),(417,136904768463029),(419,12987084341976316379168),(427,60149335686491133622616095),(429,9003105598140916899991),(439,174244678749413909686316129146863970779174),(445,1441222253462593568),(450,9187573055923462529205),(453,1540279456911376406),(454,11806492698715896414225),(455,86871082917903),(465,1540278906820018198),(467,4929197528786737898674918973161646),(468,1540279456911474710),(475,37388310308301185847306183533889249311),(476,2250764014361208225820),(477,1558295504352788506),(478,124523824041332732282142752),(480,1504246261309063182),(481,1504246261309030414),(493,1089990971020664967),(496,8043492055253072175136),(499,1504246261309063238),(505,26297235985448724523532298),(508,4026990624),(509,96722330548270654896406560),(515,114363102060679),(523,792727004046802990),(525,1932087675817869326),(533,1094503917570711699),(535,3758489632),(538,8855446081008154804368),(540,576478346570022926),(541,326708294157513406181957256344753058005006),(543,15637487750),(544,8855419042361449373723),(546,100953275899579284265820174),(548,127007620407462),(550,12765628834200420605963),(563,1053962173599563979),(565,1053957225595887754),(568,1630361895557537869),(575,86446239720617418101612566),(577,1080993118353334442),(582,38687692479194765440761870),(583,16108069005),(590,16926990841650492131688462),(591,12987016787981636993041),(592,576491542320398358),(593,576527280542253112),(596,69823804979453883109982342),(609,70730204160229230425260170),(611,8892299034010014261387),(617,579421832554398342737652990090),(627,70372502659089),(628,1121520013012082833),(634,1121520016166207521),(648,73450877631245545411035336),(661,112443752355270242096021554),(673,128657893703713),(675,224306882355276),(678,316941969902793790093026131999),(680,3539072),(681,3440768),(682,3408000),(683,3506304),(686,8707921672962785812686),(689,3473536),(702,1121523865061081256),(703,1053965468711075873),(705,100953275899617767240359950),(707,123624987840968476690931730),(713,5903674262249538723979),(719,40379986168199147558125788063388024966),(721,576493191252230170),(722,576478346570055702),(723,1504253408134668358),(724,6774587279018832520536411041497158),(726,21269818298956882983922769333749760018),(729,123160135155913),(737,1837521980522823709),(738,279805581928444819058503049233),(745,9187573055923462791344),(746,846849518089030855946956030024),(747,576514084523606048),(748,7969961829223347151006),(749,12987503193784427610144),(752,1837521980254511180),(753,1441252493656293408),(754,4722884455657577693222),(755,316941969902744220258676195350),(756,576490992094724127),(757,38687840048643755489837073),(758,8560329705972183736494),(759,75264524642109967363121334),(760,26599578080272879938953242),(761,1053928081825472543),(764,3383424),(765,576524531696156754),(766,6510010416),(767,576514084792041504),(768,38687803159658657807998990),(769,8560329705974331482318),(770,9187573055923462799541),(787,576522881690370096),(792,128106460790951),(793,73450877604221746274427030),(796,972895730904850567),(804,70372771168288),(805,576514084792107040),(807,4722722293080878473238),(808,891425031574052344718489354278),(815,9187573049875075080398),(816,9187577560622870315190),(817,8892339564757392293904),(820,7674777888649368551563),(823,109411771653779054783848495),(831,8670987641972487217325),(833,4766925866811376307484243003826190),(837,69823804979453883109982376),(841,1058458625931321514),(842,972895731307700371),(843,18438258805648117498970122),(844,86446239720617418101612558),(849,4464621025927824343072),(854,15200626076826045120544),(859,9187564043773251289260),(865,1540297598853333023),(866,8195009592078595304595239553302568),(867,576524531696025650),(871,9187573052623585460403),(872,954876933879414926),(876,576493741612089370),(882,162181455118376),(887,8855419053355559501905),(891,9187573042178493685946),(892,75264598361526219671404730),(893,1044962121573015718),(898,972895730905047175),(905,133605495578802),(906,544988887400448032),(907,544997684231733304),(909,157236001497114),(910,508960090113040416),(911,1013428124397052049),(912,13429720619805338624043),(913,213856219643910),(914,8486466158039661658246),(915,216055242899462),(916,108202698242195238399959087),(917,213308745809960),(918,34456636623030742931537938),(919,222652312666118),(920,224851335921670),(921,224853617901608),(922,1896072624640409638),(923,8892389103253648261258),(924,3514655),(925,3547451),(926,4722848401019082522671),(927,3350797),(928,1117026313418735794),(929,3514641),(930,1094503917571096749),(931,3547417),(932,13872496536165609562167),(933,1932092074401251350),(934,3383583),(938,1117015865104793657),(939,73450582442805770187129014),(940,216057524879400),(941,8486475169637500330190),(942,220455571390504),(943,3187043),(944,3187015),(945,990912328437547147),(946,3186983),(949,3186987),(950,32038452888361113923944458),(951,14905446625006609326090),(952,38687840053155602192662542),(953,9187564034978970435768),(954,12322785372643577421855),(955,4722830383870988599310),(957,3547439),(958,972895730972352647),(959,18943669410329915171187442776304508942),(960,1013430876330262673),(962,218258695880776),(963,3383607),(965,128107534688406),(966,10551893420373029634070),(968,3547447),(969,3383611),(970,38687840102695747849551898),(971,15033565217),(972,13208332681418425950255),(973,66497856824778177679360139),(974,10551929453568162258970),(976,4722803382066648186909),(977,4722884455657577725994),(978,576487143736950822),(980,3547457),(981,3318087),(982,28110587807869520008265734),(983,3318091),(984,73450766914750107044405407),(985,1040455773166362759),(986,224306009833544),(987,38689205292378633242099729),(989,4722762847470307696671),(991,32039633624114613744893962),(992,57496048109911269118111202800784588822),(993,32039965665507386935296006),(994,3383631),(995,1085497266461343889),(996,1531950),(997,3481935),(998,3514703),(1001,3187027),(1003,3383639),(1004,9187577554025263595719),(1005,3449175),(1006,131953543487662),(1007,3514711),(1009,4722830383871055749134),(1010,1292583126337929242),(1011,576490992228941846),(1012,93693817303194937204064271),(1013,3514715),(1014,576522878468874272),(1015,3431499767861029175324),(1017,1013428677374484683),(1019,4442347877523953975019148354519062),(1020,3023201),(1021,8929210537655454359691),(1023,927828394320977935),(1024,1823983689688825871),(1026,1094493471136538771),(1027,8523382166934332252302),(1028,75263602214811197378969750),(1029,94902890714777104454901799),(1031,106390194929469433955590176),(1033,33853797224871843798065196),(1036,986402131404865678),(1037,3416427),(1038,12987016787981905428497),(1039,4722803382066446860314),(1040,10551803340134145040398),(1044,38689574294820702671994959),(1046,576493741612023834),(1047,316941969755170267668999782422),(1050,4722618710289381769233),(1051,3416435),(1052,3449203),(1057,74962293200719307437859016),(1059,3449209),(1060,3449191),(1061,15033679905),(1062,132505983885488),(1063,11806492700365767835677),(1064,9003105606939157643476),(1065,544997681010171936),(1066,12987016787981637378080),(1067,62126433886240),(1068,4722884429816101527578),(1069,316949224269467305101740408864),(1070,123157785034785),(1071,75264524642109967430238414),(1074,95667176218673),(1078,117658348609675),(1087,316941969755170267668999782414),(1098,747786512751789650465547075598),(1102,117659959279639),(1103,14508844018487257410519054),(1110,16926990787607296603275286),(1111,75264524655623515695136942),(1112,1040449725651321031),(1115,131953073455153),(1116,1121528812863414441),(1120,68010121066072122909229201),(1129,9150593984536695742522),(1143,1085494517279613073),(1146,8043744286519219970071),(1147,136354475982937),(1148,164380478373928),(1149,9187568552323835166893),(1150,9150666047630171045977),(1151,1747463179698798632),(1152,5801308950768048777645503533146144),(1158,123157516910649),(1164,599233709661082659456545456166),(1177,75264598429080764441837767),(1180,1094495120471548102),(1181,12322934001327489499206),(1182,14832836817),(1183,113813010628689),(1184,113813011112078),(1185,11142342353119804121105),(1186,2629919),(1187,62871780463815627174445190),(1188,70372771102752),(1189,14206428078128464511811598),(1190,10551947470165694996502),(1191,11142090152090762821673),(1192,1058459725644046478),(1193,12765583798203610259485),(1194,3088705),(1195,708167595791243854139286085654),(1196,8264979067335235330075),(1197,1094503917638443206),(1198,3383599),(1199,1585320401054597151),(1200,576527279736946744),(1201,2892063),(1202,53330340937759),(1203,3088695),(1204,4178636939805184104210838994542614),(1205,15436030049),(1206,576491541783379985),(1207,4206335084793312657414),(1208,8855148803293056737310),(1209,3481959),(1210,1013430876934611147),(1211,26599578080260235488083990),(1212,1058466873409683663),(1213,10470162465),(1214,1058459725174284427),(1215,4722776342873476685846),(1216,977397681265098894),(1217,116562259992721),(1218,954876934080757899),(1219,3547423),(1220,4021867631414115401768),(1221,9187446939189165613191),(1222,11142297321521979711530),(1223,10551893420373096783894),(1225,1441214006924009504),(1226,616567590700045578468744102033),(1227,2482463),(1228,86441775180671684450902047),(1229,1080949679992578107),(1230,114363101986887),(1232,10551947470165694996494),(1233,11806492730052850417711),(1234,1117024659587473438),(1235,11142315338119512449038),(1236,123155906691105),(1237,100610615795727),(1238,1094477525801844870),(1239,1013423728900579470),(1240,1396182408629731366),(1241,136355885252793),(1242,175925887369248),(1243,118211527385238),(1244,255032272593907155633241767950),(1245,130870942555965100591931406),(1246,8523382168583599734931),(1247,2629947),(1248,1040449725315334286),(1249,1013430877135569050),(1250,1044962122311065775),(1251,59822521210098784730594229708680224808),(1252,3514721),(1253,2892097),(1254,2744448),(1255,1085491219751575712),(1256,9187564032779678744752),(1257,3449143),(1258,12359895043470191624224),(1259,69823804979453883109859462),(1260,120407060603014),(1261,2892123),(1262,3416379),(1263,2580767),(1264,707150362641645626),(1265,9187564045425672847533),(1266,11807033199945849372704),(1267,11437526324480443850790),(1268,38690090848697359882706991),(1269,1040449725382910154),(1270,1013431426891784399),(1271,75264524637605818181296335),(1272,48384350666774),(1273,886437913989574825051809439842),(1274,3481903),(1276,36271648864101102483046444),(1277,6125540257300004097690147737665578),(1278,11437499272096421175334),(1279,1396217593001721878),(1280,123709286916303),(1281,70730683838633239379574991),(1282,8486511180284925698087),(1283,1058466873409265803),(1284,1072094761824330511264897974286),(1285,8117283551094550700171),(1286,4464630027628313010231),(1287,1117024664621220021),(1288,1292581477405999126),(1289,4722848400468722704410),(1290,2547999),(1291,1292563332980850710),(1292,1085495067773632657),(1293,1058466323519627468),(1294,9150593984536427307062),(1295,1589819052812550214),(1296,213310893555784),(1297,120960977133715),(1298,1589797059895279630),(1299,8560325196869628534839),(1300,986407080079843475),(1301,1860035030454779926),(1302,98416693690502),(1303,1094504467595583658),(1304,15201202598604197003296),(1305,9187564043226247192749),(1306,3416411),(1307,104576031409769848825667615),(1308,136904835915888),(1309,136904834941030),(1310,968388282987126926),(1311,8080642294215360282803),(1312,8486322008206566809616),(1313,123709084794958),(1314,2744607),(1316,11806461172968749006865),(1317,8486488679886492393677),(1318,4026925088),(1319,12765664862997775466522),(1320,990912328639283339),(1321,12483526717),(1323,8633787858466026315806),(1324,8634112177563386011744),(1325,9150638968851158327395),(1326,32438814507037),(1327,9187577559523358728417),(1328,132505111175335),(1329,4722830402015615115286),(1330,132505983983792),(1331,72543814295617704243101838),(1332,4722884429266077171738),(1333,131957301846188),(1334,1040445877024571527),(1335,120410080493651),(1336,70730204160228680669446282),(1337,8634058125027579117706),(1338,833263249520951440),(1339,8486484158686758821927),(1340,26391433527334),(1341,986406530055766216),(1342,3039543),(1343,846853145309220564801958363154),(1344,4722776342873476685838),(1345,2914851306263915266079),(1346,8265082711149895884847),(1347,17833685210871661313736710),(1348,1918659564040838266886),(1349,32340684347767820887670790),(1350,1196798353319429846262175928238086),(1351,11142315338119445266446),(1352,1630414672786972770),(1354,819742001720664094),(1355,9150639005139001606187),(1356,1441214006856900640),(1357,986406526565662867),(1358,1058470171138973835),(1359,132505379938511),(1360,129207784136843),(1361,1058466322848465038),(1362,129207784038539),(1363,127008760782983),(1364,576478346570055694),(1365,111225640025575111036100625),(1366,70730278001254769113022668),(1367,8264979077780931534899),(1368,195612359892269427698423816207),(1369,8892321555856307388570),(1370,11585073225236054728730),(1371,1103514963975757970),(1372,1085494517682487497),(1373,1058470171944542347),(1374,1040450275608436886),(1375,8929210537655118545042),(1376,34457559077345613054541842),(1377,7564079388915934544008),(1378,1085491220020134095),(1379,1058466323049865370),(1380,131951059410991),(1381,616566985831266862540575596744),(1382,8486470663288824971398),(1383,4722776342875020197919),(1384,1058466322848489614),(1385,1094495120404332698),(1386,1040449725315760270),(1387,576490992094666766),(1388,114363102093451),(1390,1058469622188753101),(1391,8302025743845180014736),(1392,995413729243398294),(1393,995413729243439254),(1394,26297162157928485549760526),(1395,968388282987135177),(1397,118211594494102),(1398,120410617782426),(1399,1049462423001170121),(1400,9150670557827942711496),(1401,123709622509772),(1403,1013424278790725789),(1404,986403230782185611),(1405,136904298930380),(1407,542264285573855104046893105174),(1408,1121529363693240532),(1409,123709890977992),(1410,1121520015696437393),(1411,1013428677374107799),(1412,129206643695786),(1413,75263639076759851607670918),(1414,428),(1416,9187577558973267247304),(1417,8302025742199469367447),(1418,1085491219147604166),(1419,136355885252797),(1420,8302003221998886633617),(1421,132506252378321),(1422,9187568539678109270162),(1423,16106528815),(1424,614088989948012807706455433376),(1425,123709823721632),(1426,23879015370789649801011222),(1427,8486213898727913283599),(1428,963886330949066886),(1429,119310837670039),(1430,1080987069696835665),(1431,8670956117324985540767),(1432,1094495120471548054),(1433,133605831188693),(1434,1094498968963555482),(1435,1058466322915647686),(1436,136905573990569),(1437,6715263390866586460175),(1438,73148535450834849361936523),(1439,118209782145162),(1441,124807925784691),(1442,1950089428668399638),(1443,67705675646060057011109910),(1445,10552375366564442275854),(1446,1099011915513651410),(1447,1121520016703504534),(1448,75264635367613152391233704),(1449,33853797224871843798065199),(1450,133605831123122),(1451,1085496168627806416),(1452,9187573055923462873261),(1453,73752592532275843088703636),(1454,12617969311018801094687),(1455,36271648864106050285371436),(1456,1121528813870252208),(1457,837765199746654355),(1458,132502963167313),(1459,113650834045464184061886496),(1460,1540279456911376439),(1461,1540284404713701431),(1462,23879015370781403396653070),(1463,1035945575932190859),(1464,64987548258139110620332170),(1465,1040449725517127830),(1466,62871780463815627778539664),(1467,936862535235395729),(1468,26296202859679909463449626),(1469,1085497818096238760),(1470,34759975017706602023346190),(1471,911193692718559914615343013959),(1472,113813212414094),(1473,71637378225854510466957447),(1474,1085494518957400233),(1475,12987052816778052313120),(1476,1540347076943732806),(1478,75264635254998422695338130),(1479,9187577559523492823249),(1480,56221766037669437796352171),(1481,157783945576480),(1482,106390195037559124419862560),(1483,1058459725509836934),(1484,1121528812326477993),(1485,118761685926023),(1486,9187564045425673248975),(1488,1441214007192444960),(1490,123709823778849),(1491,1090001416650145997),(1492,8486475169637500305608),(1493,8486466158589753508040),(1494,1053963273782313099),(1495,13577312604388260962351),(1496,75264635363109005894017224),(1497,1121520017039089872),(1498,968390482009923719),(1499,1067469673812541582),(1501,4317051569790144544820),(1502,13208413754460270772294),(1503,1121523315976634537),(1504,9187577560622870356153),(1505,1121523315976364201),(1506,1121529913046130869),(1507,65894353303314524758671559),(1508,73450914556265487358607560),(1509,8560329705974331457736),(1510,1040455772629491847),(1511,1121530463808970968),(1512,132506252353552),(1513,94904624852840169098043423),(1514,9187564033329702994104),(1515,1121529911972389045),(1516,12987084341975980834848),(1517,1058466873409683661),(1518,1117026313418997970),(1519,72544220164525770350887084),(1520,8892389113699075989684),(1521,981884780364947479),(1522,11437373169657520209951),(1523,12214067223),(1524,8707921672962785788108),(1525,8670983144970466771151),(1526,70730683825120790760251596),(1527,1040450275608510671),(1528,1121528814205984976),(1529,136351924568121),(1530,576527280542253111),(1533,8043708259925788049435),(1534,1842020078430904330),(1535,123623216985036756824997898),(1537,554663030920027897866973085728),(1538,119861331779735),(1539,12618036865563303231567),(1541,1013430326641533073),(1542,9187568552323835470024),(1543,128657490829387),(1544,67707963312575267686416417),(1545,186368428949510),(1546,1116992773749678110),(1547,1117024661197946937),(1548,9187564044875917402320),(1549,74962256262181963698995232),(1550,9187573047126564462797),(1551,7600896314770914394139),(1552,4868288383930469227183953877917722),(1553,1040449725516931207),(1554,9187573055923462873301),(1555,136355885293748),(1556,539804123671144490680659329056),(1557,8855148803290573307934),(1558,8265069173412978876431),(1559,1058470170803470504),(1560,1080993118353596618),(1561,8966198612941531087050),(1562,8855495625552529318092),(1563,986402131270672523),(1564,12322934001327489499150),(1565,129666444747653509039144982),(1566,11585645181838706425882),(1567,8486322015906839584791),(1568,8966176086696251818199),(1569,1085495068377948360),(1570,30830486416546749686562822),(1571,10552235715936553009183),(1572,75264524642109967228846280),(1573,1094495120403849351),(1574,1121523865665241272),(1575,8855274878243026100282),(1576,207997805689110650529914150922),(1577,75264598447103409489789108),(1578,136354476007629),(1579,4132561606655254822952),(1580,1121529913650462901),(1581,8929206035155875692742),(1582,1085494518957662409),(1583,74962330121229603585056975),(1584,9187573052624592257192),(1586,8966203116541158547657),(1588,9150679564477508780242),(1589,1094504467595583690),(1590,6368939076971017257972522568499240),(1591,136350045511710),(1592,127558852821063),(1593,8043618172539943247899),(1594,1058466873409249419),(1595,1085496717980950733),(1596,927827290380279867),(1597,15201202598604196995104),(1598,9150593985088197378198),(1599,986406530055225478),(1600,1085496166949920910),(1601,4722848401019082498074),(1603,8043618185727237677083),(1604,8892371093253520957623),(1605,127008761258150),(1606,73450951463264434129682638),(1607,1040450275608019079),(1608,130875075059018910893596686),(1609,12765628834750780792858),(1610,1116979574979878942),(1611,8929215044004330766538),(1612,8929282601297611768013),(1613,1085491220020101280),(1614,8523368657784785199302),(1615,1085491220020125856),(1616,1085496168560730313),(1617,1666466566462398514),(1618,120960977158219),(1619,8276094666766743728559590945841181),(1620,121510733349021),(1621,1040450275608092807),(1622,972895730300870791),(1623,181974812164168),(1624,8966113033551817031834),(1625,13651113095329265180691),(1626,8560329705972183711912),(1627,9187568552323835429075),(1628,75264598474127207284015278),(1629,1085496718383489169),(1630,12618090908207934595091),(1631,1085496717980852429),(1632,1121528812594897041),(1633,136903762043084),(1634,71032730754029767500349595),(1635,1121523315976560841),(1636,8966171583096624423118),(1637,8560329705974532849870),(1639,1121529363693281496),(1640,9187568552323835470040),(1641,8966153565948462940307),(1642,117276946601783268303298598),(1643,38689426612764127604891659),(1644,11437373171306787553299),(1645,1094495670428213395),(1646,9187564043226314375342),(1647,136905439715529),(1648,17531343052985563827470346),(1649,1121528813870227632),(1650,75264598474127206478651599),(1651,8966176092743297212554),(1652,8966135551550423122054),(1653,34759827421229969580310534),(1654,1612416766616059942),(1655,108208048433055081739894822),(1656,1121529912375042229),(1657,8634112156672665083962),(1658,797232803033186448),(1659,8634112154473641828406),(1660,4722911471756710117408),(1661,75264192600716640590979254),(1662,1094498968963309715),(1663,1085496168560664777),(1664,91277847448039477437923375),(1665,432),(1666,130306826453197),(1667,123159866687693),(1668,986403230916870298),(1669,120410617757789),(1670,335),(1671,1085497268139303115),(1672,819742003734659211),(1673,1085497818096500936),(1674,1044962122311327951),(1675,121510733004833),(1676,1058466323519676623),(1677,8929237562002467578061),(1678,1058462474557808840),(1679,972895731307503763),(1680,8670987639222433071242),(1681,287),(1682,932325396946477190),(1683,17044175241230),(1684,1103511116020621519),(1686,986399382491603098),(1687,1013424829015400495),(1688,12987016787981905813536),(1689,114363102224523),(1690,1058470171206344843),(1691,1040445877025063113),(1692,224857711607857),(1693,13208413748962376736809),(1694,93696068076206599713513494),(1695,10551929453568162258958),(1696,34456489031063754745643026),(1697,1058459725174530187),(1699,1094503917571219660),(1700,127006881923177),(1702,1094493471136735379),(1703,1121529913046376658),(1704,1121529913046393045),(1705,1085496168627699915),(1706,9187564043225576104141),(1707,104576326557677776622018591),(1708,1058460275534569670),(1709,15975456854425446113297),(1710,9187564044874642219212),(1711,1085485721589465289),(1712,1121520016166224029),(1714,8855148803294063091727),(1715,8855220860889174835232),(1716,86441553801713007995387935),(1717,121510196502728),(1718,86441553675605619815735313),(1719,544759813907237043329574289551),(1720,1040445326933483655),(1721,136350046027809),(1722,1040455772629557383),(1723,1044962120432017543),(1724,1044962121035997319),(1725,1089990971155439762),(1726,797231150879072294),(1727,1044962120431968425),(1728,9150666051479267909830),(1729,56221839815635784063762582),(1730,133605831155925),(1732,1121530463137489065),(1733,71032730763038616022532234),(1734,12618090910408166268950),(1735,5903674262249538740366),(1736,5050916749743348250800121921994896),(1737,1121528813870399654),(1738,27808651550416138681237526),(1739,1121528812863561843),(1740,576486592974413841),(1746,1932092624492707862),(1748,134706416525492),(1750,74962367014719950362837190),(1751,116008611299462),(1752,116009685147786),(1754,16644489273),(1755,1094503917571096746),(1757,977397131509285006),(1759,968387729405624455),(1760,1842004685268148230),(1761,213308745850927),(1762,1824007878944710662),(1763,123709890822301),(1765,1639371844329545772),(1766,222104838873135),(1767,8302030247448095752349),(1769,932356186829086859),(1770,981904030141407378),(1772,32039412254177976394047494),(1773,120960977551507),(1774,9187564045425740357849),(1775,1044962122311000233),(1777,28723388447),(1778,7674741838959682371724),(1779,113259362132049),(1780,129207784546474),(1781,73450914551754191149842636),(1782,1121529913046163637),(1784,544755278406032920444406988938),(1787,968388282986668167),(1789,8080651300866537078923),(1792,1121523865061097589),(1794,5050894460773731803735194545209366),(1797,83022926962826),(1798,1950085030084952078),(1799,1040450824827379878),(1804,98416425255046),(1805,1094498968695120058),(1806,8966135548799832473746),(1807,1116992773615460380),(1808,1094498968963571890),(1809,73450582456316567458594962),(1811,4722614207239980056598),(1813,118208171532426),(1814,8523413684433464967302),(1815,1040455773166624934),(1816,1049465171377447046),(1817,1035947225669755014),(1820,8855274911783164182555),(1821,8264843959344266731547),(1823,1085496717980573866),(1824,26296202859679909463449614),(1827,1121530461661241528),(1828,164378196393990),(1829,133055739748507),(1831,1085496168627437740),(1832,8523413693231168536719),(1833,1094503917571063974),(1834,1094503917638443174),(1835,995415378779332754),(1837,123159933321309),(1838,1116978476005138460),(1839,1117012560865607769),(1840,1085495068646342832),(1841,12322906976431257542726),(1845,121510666248348),(1848,123709286916241),(1850,1008923428546789520),(1852,1094498969366208720),(1853,13577348635934797389872),(1854,1085466478122467473),(1855,132503232192657),(1856,1121528814205984944),(1860,1085491220020134100),(1863,132505379938449),(1864,9187460452737296728210),(1866,13355929156955920621615),(1868,1121523315976298665),(1869,65894353330339971014918343),(1871,91276150149420264703877134),(1873,8892398125847945208020),(1874,1837532977048485940),(1875,1121524415823773900),(1877,972895730301067431),(1878,1058466322915647630),(1879,1013423729169260689),(1882,837769590141607959),(1883,1117010367815032890),(1884,1117024664621293736),(1885,136354474958935),(1888,8597218685024632193230),(1889,8892344068353730928655),(1892,12281397278),(1894,1013430323420307610),(1895,1013428127618662560),(1897,1013431426891849943),(1898,1121528814205788361),(1899,8670983144970063831185),(1901,13208386729564038815782),(1902,1058466322848104590),(1904,981899631557959818),(1906,9150666051479267508390),(1907,136354877808745),(1908,8707921672960638042284),(1909,16322417233370934451429382),(1911,1080993118353195178),(1912,8671005660219421343883),(1917,1013431426757615773),(1918,963879732268687506),(1919,13872496542763753201720),(1920,1099011914909573335),(1921,1094495120471548039),(1922,34155733450810477590773809),(1923,12618117945200271351830),(1925,1080993118353236138),(1926,8855148803289835233310),(1927,8486430102296889712670),(1929,11437499272096421175318),(1930,136901614297260),(1931,1094495120404078731),(1932,8486430115490425069607),(1936,8265123242997524987979),(1938,9150593969137224466464),(1939,4543804506497413293108950467772560),(1945,32342123247850964247633937),(1948,9150620988537844391975),(1949,1085495067438088337),(1950,1094495120403939478),(1951,1094495120404390089),(1953,11437373169657520111647),(1954,6125438744705404038538038238920710),(1958,1441222253529718815),(1962,4543799557155107736773363735101585),(1963,8929282601847367581901),(1966,126454441230369),(1967,130304208887976),(1973,747805852612901954708832616486),(1974,1058470171944280203),(1975,6125540256393235927987932551790632),(1976,10847144907794660253719),(1978,1058466322915647503),(1979,1040445877024596103),(1980,1914089222441812010),(1981,1058466873409659027),(1983,1040450275608486038),(1984,1058466322915647623),(1985,1085487920612253835),(1986,1751932692720738310),(1987,1121530463808970936),(1988,9187573052624927580329),(1989,8744815151213861757070),(1990,75264524655624065786445995),(1991,5050916749138848424991060429242575),(1994,1085496717511073962),(1996,1013428674152865937),(1998,8966135553199758000274),(1999,9187573055923462873297),(2000,8486515704233438339277),(2001,1751930493697449994),(2002,792729752825061391),(2003,792729751214448679),(2005,1013430876934668495),(2007,1121528813467697312),(2008,11843327642267988451354),(2010,1121528814205984849),(2013,1085491219214500000),(2014,11437526291494759424041),(2015,6288294709540321106910483858055195),(2016,17833574498879822037737478),(2017,9187564039926302974112),(2018,1121520016233693344),(2020,1121520016233332893),(2021,7504788693721075031186426613301288),(2023,1085491220019667089),(2024,1085491220019650705),(2025,1085495068646301872),(2027,8670987648569691291822),(2028,129206173704365),(2031,931043344366741608341088698420),(2032,1639371844329496620),(2035,1044962121707233446),(2037,1010267275345448851108805279782),(2038,7261399777570449922909246547361830),(2039,86441553765684210439553055),(2040,1121520016166199441),(2041,1918682085888138297359),(2043,9187564039927443488925),(2045,108202661326189092844003375),(2047,222853085496267777941774155791),(2048,1121528813870096557),(2051,14942272553111431372815),(2052,1121528812259319953),(2057,1121528813870317752),(2058,12027736552154121953286),(2060,134702188298408),(2063,66498483964537087903039633),(2064,986374640459923590),(2065,62870378371646739346210952),(2066,1085494517749383337),(2069,252556090431464459462022324230),(2071,1117005969499996217),(2072,111829881506892948957519927),(2073,108203104088588605979025455),(2076,7600896314764337471503),(2077,614090803558139169737283010694),(2078,8855491099955487432747),(2079,10552519497145815138318),(2081,6862891436128740794384),(2083,1117005963795832910),(2084,1116994968679555130),(2085,16643792985),(2086,708163969013848120573620240416),(2089,56826155070416369027793036),(2092,119859249930267),(2094,79167991570447),(2095,1094495670428688586),(2099,8117553796212875042955),(2100,128655343083563),(2101,1058470170803527819),(2103,8523368657783106977930),(2104,596757829619378413292138127536),(2105,8560329700476840362167),(2106,1040455771018895529),(2107,15052930516600733884422),(2109,963872581348958266),(2111,53198934889708114599313542),(2115,86871888756769),(2116,10604478497),(2117,1080950782457413665),(2118,8966131047949990625436),(2119,601709891971112877298493800648),(2120,11584825526706189361181),(2121,981871590654828571),(2123,1360149213027319846),(2127,1058460275534078091),(2129,1842005786659029032),(2131,1499182),(2132,1085484072322023622),(2134,133605830647955),(2136,1085496716705276043),(2138,1085481322938507406),(2142,9187491979034602627275),(2145,599234011486632664189098901639),(2148,8966131047950527881366),(2149,10604380193),(2152,1094498968694874259),(2153,8302021239699354034383),(2158,1121523865061081225),(2166,8670983143871089336523),(2167,819742003734659215),(2171,72846304000435343800713398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b422c9c1e90b25 0x276c18f46d1881e 0x2fbc28586d09063 0x1f663ec85608da3) (w 0x5121adc35b0e1d 0x15820b8c51502e2 0x1c3e66183ef1266 0x1d5e2b0862f0ead)) (q (w 0x1b5c31780f30ad1 0x18bc18a48858da6 0x221438185610eae 0x22ce1868f9c8eaf) (w 0x22d654b83cf1151 0x68c0c680791f09 0x24b60f7871e80f3 0x20724c8c37b1f81))) (q (q (w 0x2c0a4cfc2d3144a 0x276e7d785cb1f86 0x175c2de84b90f69 0x272440785470c96) (w 0xdfc0c249f78aae 0xcc2fc41858596 0x169407183ba86ff 0x155e2ab87eb02aa)) (q (w 0x110c2dd89d50781 0x16c22fcc5b90b6a 0x1d3422187f50bb6 0x17e40a481a502ba) (w 0x11e623c898882bb 0x4542d2839506a1 0xd4a2edc5510f22 0x15e45b445f986f2)))) (q (q (q (w 0x36e06d860e8af3 0x13fe27f811f0f81 0x1f0614a86530c05 0x204a4eac6531f19) (w 0x29c2594a25884e 0x35fa208c45f0822 0x133c6ac4245848a 0x29944e78dc6948f)) (q (w 0x2d847e98602939f 0xe542504a558ca6 0x2a4e01985a50c92 0x1b2256dd001077d) (w 0x1c8c3c282fd09f6 0x1a3462b8823104a 0x5414382350d42 0xabc3d28425008a))) (q (q (w 0x25cc2a8877b1db6 0x11d42aa88370ac6 0x1922143c6130466 0x142c3ad42fd9b6a) (w 0x11d656286091d12 0x327227dc3eb098d 0x155626d8551881e 0x2c0a324c9cd1cc5)) (q (w 0xcc17e468d9e7e 0x1a36346801e85fb 0x111603f84450481 0x2882350ce531269) (w 0x282a3adc5bd0b7e 0x14fc1a047858682 0x164a1a0c1631416 0x330c37c47a585e2))))) (q (q (q (q (w 0x20960358de48df3 0x2dda1a0c93d0681 0x27364c183ef0806 0x202e180880b13f9) (w 0x3102574ce211269 0x1fc45f4af59a8e 0x27a4451407f90ce 0x225c45388a9134a)) (q (w 0x1c6638c824c934b 0x21c4093807d0875 0x26e221dc8c5140a 0x1f4498892505a6) (w 0x204640886509373 0x24d24f4c4db095d 0x144449a46db8db6 0x184436086da8a23))) (q (q (w 0x20e47e54afd89ee 0xed417d839c961f 0xed6646893485f7 0x17125a0c6591fcd) (w 0x334c49a44bf897e 0x266c84589488b8b 0x7fa4a4c03311ba 0x2aa2302c2950c0a)) (q (w 0x23cc554c033011e 0x2da65cc88ba9693 0x189a4d1c0331345 0xa4407546278066) (w 0x1345e442938526 0x55427f4b8b8c36 0x31a43758b4c89ff 0xc041b68c6c8dd7)))) (q (q (q (w 0x32a48334b4d8462 0xa9c3f34b9f88c2 0x1f9e0198a690602 0x20652080811e31) (w 0x3162517ca2f1269 0x145449a4ba38c36 0xc7635e831c8a2b 0x24d2186c30d1269)) (q (w 0x1ba449a43118622 0x1b5636a89348dd3 0x24d2369c6d31269 0x186c49a46d78dae) (w 0x1bc635e86f08c37 0x18824d6c9ad1269 0x1b3449a46218d7a 0x1b2e36589348d9b))) (q (q (w 0xf721f1c03307c5 0x1af418d43dd8066 0x148635e85208637 0x99a126c0330499) (w 0xcc37f42678066 0x1c0601987008dff 0x24d237ec0330df9 0x143c49a450b8a16)) (q (w 0x144e28989348a1f 0x148a28fc6bd0a3d 0x146c49a45238d7a 0x146628c89348a37) (w 0x1a92354c0330d51 0xcc35346a58066 0xd1e01983468d4f 0x24d218cc6bd0631)))))) (q (q (q (q (q (w 0xc4c49a46e78dce 0xf7e01983de8627 0x10e2355c0330d55 0xcc24644398066) (w 0x2b4e5698934891b 0x187a55bc6bd156d 0x1af4580461f8d7a 0x192e019864a9603)) (q (w 0x24d259acb351269 0xcc3db4bb997ba 0x128601984a08f6f 0x24d2417c033105d) (w 0xcc3dd4bd797ae 0x2f7660e89348f77 0x316a5fbcc691269 0x309449a4bf98d7a))) (q (q (w 0x302663289349803 0x128a4adc95b1269 0xcc2a944a38066 0x158e01985628aa7) (w 0x24d22d1c0330b45 0x2d5449a4b339666 0x169601985a496ab 0x334260ecd511269)) (q (w 0x32e449a4c258d7a 0x318e635893498b7 0x325a49cc9391269 0x1af466f4c658d7a) (w 0x2146428893498cf 0x24d2634cd4d1269 0x1af464c4c6b99e2 0x32166d6893498db)))) (q (q (q (w 0xdea646cd851269 0x336c49a437b8066 0x1dc60198770992f 0x24d264cce231269) (w 0xcc2eb46618cc2 0x32760198e268baf 0x24d2619cc331269 0xcc1954cb99bda)) (q (w 0x333635e8cce8657 0x392a667cdeb1269 0xcc2f24cd18d7a 0x2f065e089348bcb) (w 0x24d22fdc0330bf5 0xccc49a4cd39cf2 0x1d063a089348667 0x24d25e4cbc91269))) (q (q (w 0x3c0449a4cdb9e06 0x17fe01985fe99bf 0x24d22f3c0330bcd 0x387449a4cf19c36) (w 0x351678b89349a57 0x3d3236cc0330db1 0x3cf449a4d4b8066 0x354635e8da89a9b)) (q (w 0x24d239ec0330e79 0x3e7449a4bc5978a 0x358e0198fde9ab3 0x1e8268dc6bd1a35) (w 0xcc0fa47a18066 0x35fe6db893483eb 0x24d23d1c0330f45 0xcc2a64d859f12))))) (q (q (q (q (w 0xe36019838c8a9b 0x193a3f1c0330fc5 0xcc40f464f8066 0x20b6019882c903f) (w 0x24d241ac0331069 0xcc42c47458e8a 0x216e019885a90b3 0x24d262fc6bd18bd)) (q (w 0x423449a4d87a11e 0x258601989609b37 0x3d5a4b4c03312d1 0xcc4b64d9d8d7a) (w 0x367e868893492db 0x25fa67eccfd1269 0xcc3fb497f8066 0x2e9e35e8ba68fef))) (q (q (w 0x24d21edc6bd07b5 0x1af48614da1a192 0x1b6019806c9b47 0x24d23fdc6bd0ff5) (w 0x7c49a4da7a15a 0x1dde0198776803f 0x24d24f2c03313c9 0x417c49a4cc99992)) (q (w 0x62e019818a9b53 0x24d2107c20f1269 0xcc0104805900a 0x1b3e36789348043) (w 0x32da1dbc033076d 0x1af447d4cb78d7a 0x203e019880e91f7 0x4ba4ddc0331375)))) (q (q (q (w 0xcc2f4412f8066 0x28260198a088bd3 0x24d20f6c03303d9 0xcc273403b8076) (w 0xa7635e829c89cf 0x180201bc033006d 0xcc53446018066 0x16b601985ac94d3)) (q (w 0x2b5a567c033159d 0xcc4274ad78066 0x3e019800e909f 0x298a6d5ce551269) (w 0xcc1194a638066 0xe9e1d389348467 0x2e52414c0331051 0xcc57f4b958066))) (q (q (w 0x2d1e0198b4695ff 0x24d25ecc03317b1 0x265449a4385870a 0x2c7635e8b1c932b) (w 0x35ea5accb591269 0x1af448c4d7b8d7a 0x18cc49a49198066 0x1b1e01986c68c67)) (q (w 0x17aa59ec6bd1679 0x24cc49a45eb8066 0x353e6a789349267 0x21fa55fc6bd157d) (w 0x310449a487f8066 0x32c665889349883 0x24d2629cc531269 0xcc0a84c5998b2))))))) (q (q (q (q (q (q (w 0x284e0198a1282a3 0x30f25fac03317e9 0xcc5404c3d8d7a 0x30a60198c289503) (w 0x300a653c033194d 0x339449a4c038066 0xc5618a893499cb 0x24d205dc0330175)) (q (w 0xcc66b4c6198c2 0x5c60b8893499af 0x6121f0c03307c1 0xcc6cc41858066) (w 0x339e67389349b33 0x24d235ec6bd1819 0xcc64148b39166 0x10ae2158934981b))) (q (q (w 0x24d2442c8851269 0x1ec449a4c839a8e 0x1fb601987ec8f63 0x24d26a3c0331acd) (w 0xcc187470f8e1e 0x27de01989f6861f 0x24d22cfc59f1269 0xcc6be435b86b6)) (q (w 0x35f67cf89349acf 0x24d2368c6d11269 0x33a449a46f78dee 0x2cc6598893499d3) (w 0x356a341c0330d05 0xcc4c84d5b8066 0x174e2e989349323 0x24d232fc65f1269)))) (q (q (q (w 0xcc2ed47578eae 0x312e62589348bb7 0x155a0aec03302b9 0xcc1b745578066) (w 0x1e56019879486df 0xa1a67cc03319f1 0x11d449a42878066 0x1c4e389893488eb)) (q (w 0x24d2019c0330c91 0x1be449a46498d1a 0x1be657a89348d1b 0x24d2302c6051269) (w 0x1bac49a4af59716 0x24d65d189348dd7 0x23720c1c8650305 0x10f401848659336))) (q (q (w 0xc663e859b0ab2 0xfe22cdd04b1239 0x36d4217499b86e6 0x1e6e02c879a9717) (w 0x2e8e2b186131ef1 0x36b646d85e511b1 0x3b6a50bca170351 0x2d7c3534db38c82)) (q (w 0x13a443746a78d52 0x75c0f08905110e 0x22f2443c1bf03ca 0x2d7e46d88d92066) (w 0x23426dbc4c51e09 0x36e646e88d70e3a 0x284a6dec3010941 0x16ec3254dc98602))))) (q (q (q (q (w 0x31926ebc56b1ba3 0x154a6f0c5b10a66 0x37b66c68deb8fb6 0x9326f7c045149d) (w 0xf241df4df38fea 0x3dc36b4df58522 0x37f614883be9bf3 0x3e626ffc2f50dad)) (q (w 0x373c3054e0383de 0x381e1b5842e9b9f 0x15f2704c5cd003d 0x32d2708c0c50cba) (w 0x22d41cd4e13878e 0x38562b9864a916b 0x1f8a70bc6dd0df9 0x25cc2b14e1b80fa))) (q (q (w 0x2aba710c6291c3b 0xfe2557c4a10bfe 0x220e44188d10766 0x20f440b89c70a55) (w 0xdb41b8875d0e66 0x20f61d683f88ebb 0xdd437e895507bd 0x25561628a4c8dfb)) (q (w 0x1fd41a349c7909a 0xd447b8834e9c47 0x1f9e3f38d269c4b 0x1582713c7911a05) (w 0x38a60678de5087a 0xab2405c3d71015 0x3e8c3958203059a 0x3940d14e35833e)))) (q (q (q (w 0x369c0798d4c81cb 0x37fa079cc9915d2 0x1cc42a34c998dba 0x310c6ee85b28a8f) (w 0x369e1628e068b67 0x17526ffc3f116ed 0x109c3f745d589fa 0x38de0a4887e9c0f)) (q (w 0xc6271ec2e519c5 0x20e42a94319866a 0x39161d88fca9c87 0x392e46b907b1b71) (w 0x7fa2bac57510e1 0xb848098bcf067e 0x217472542e185c6 0x392e27e813a85c7))) (q (q (w 0xf72726c37507bd 0x230a729cd030f52 0x6244674e558312 0x312442f8d969cb3) (w 0x39344e58b949893 0xdd42b986a29397 0x39966db85fe9cc7 0x26a270dc2d31c35)) (q (w 0x37ac1d44d259a4a 0x20c641883469bd7 0x261627d89852151 0x12b604a89830959) (w 0x12cc03a81cb0871 0x1f92733c8ab0216 0x21a44ab87e582b6 0x2c23083c510de)))))) (q (q (q (q (q (w 0x1f421c49578886 0x255e27b89571cd3 0x39b659e84490da1 0x1c1473390cb12ad) (w 0x42c07a88ab0ab6 0x1f963f2894c92af 0x23724abc957214d 0x1b448e4e6f8fda)) (q (w 0xd9c58e8e6d00db 0x12c426e89830a16 0x2541af855b01ea 0x2c733846112ae) (w 0xd7e07a855b0e0a 0xea40e184dd11ed 0x22ec21c85530fb6 0x1bc20389030796))) (q (q (w 0x3d427b810b0272 0xfba09cc35f1156 0x2e0431084490a1e 0x9431e8aa3080e) (w 0x13746058dd48387 0x212c84490cb1c06 0x4e61af813901ea 0xd7e028805b0321)) (q (w 0xd9e48287e511ad 0x3bf2382c74b1619 0x4e607a81390abe 0x219c439903310e9) (w 0x233c4dc887a8e97 0x12d4221883092af 0x9401684070966 0x2ce09c80b29063)))) (q (q (q (w 0x4e407a8bb5026d 0x22aa4dcc0b30a16 0x22ec4d4810b12ae 0x2a7c01586a11372) (w 0x4dc3be850b0abe 0x2cc2ad80f50272 0x2ed682c85a492af 0x26e44d4810b1156)) (q (w 0x179a4abc957078e 0x396c455836718e6 0xf1c0be81f31be2 0x144d484f70216) (w 0x7ce07a8443026e 0xdcc03e82cf0919 0x22ec45588cf10f6 0x1df425984b503e6))) (q (q (w 0x42c09b89a9004a 0x14e41f680f50272 0x157c4ab8bf90a6a 0x31ca0f9c0b30ab6) (w 0x16940a483ab032e 0x120c24781fd0636 0x1df630f867d1dde 0x39524dcc10b1769)) (q (w 0x3756681879114ee 0x151e2eb85bf0a8d 0xb3416482f903ed 0x28144c68dc51f7e) (w 0xc7c2a388c5122e 0x1e440208dd50aae 0x10e42d287eb0ef6 0xf1c45d8b0d1a06))))) (q (q (q (q (w 0x2494006810b1372 0x14e4085877d049e 0x12d42ad8bf90a6a 0x110c0f98df709be) (w 0x22ac2af80250966 0x255c07a8139026e 0x151a18fc4f70166 0x10e42d285570082)) (q (w 0x151e085800d1062 0xf1c45d8a850c4d 0x42c2a3891706ce 0x18ec31f8911096a) (w 0x36c427b88ab063e 0x110c0f98df709be 0x4e409b80250966 0xc7e059855f01ea))) (q (q (w 0xd9e58687eb0775 0x7cc4be884b063d 0x29aa0f9c0b30abe 0x1a04224822303f2) (w 0x350c02a8af90c3e 0x2cdc551845f1576 0x117c01290a90016 0x7cc28a85091546)) (q (w 0x2cc2af813901ea 0xc7e07a8e0a83e7 0x151e059855f0966 0x82c454863f1c09) (w 0x228c55586270c26 0x228445389711e1a 0x1df644b88a510c6 0x18fc2fd8e0110f1)))) (q (q (q (w 0x21d43a586131b66 0x82c2a988491c36 0x35940e881a28bf7 0x17ea3a5c877122e) (w 0x340c3c8820b13fe 0x244c0e88e688bf7 0x17ec46741d190e6 0x1df40e8c74b03a2)) (q (w 0xdfc586882b0e72 0x12b46e988bb0952 0x42c8548547000a 0x157c2ad813909ee) (w 0x2cc28a86210a12 0x74445d454783e6 0x1ce42ad84f70216 0xa0c12f41d1961a))) (q (q (w 0x97e14f86710cd6 0x57c39885c31039 0x97c43a8927122a 0x1fd436483030602) (w 0x206c2a9883906fe 0xdac549415f8182 0x24a41e3871111b6 0x289c789425f8b0a)) (q (w 0x97c30983c719e6 0x1040af8a59049a 0x344d484390b4a 0x1e441bf87f50216) (w 0x2c3108e2f1a06 0x12c425a8437119e 0x3d427b831f03a2 0x110c2ce855f0ab6)))))))) (q (q (q (q (q (q (q (w 0x142422983ef083e 0x151c2308db11c5e 0x145409c81f30c42 0x101c005400d8166) (w 0x142407a800d153e 0x36059854708c2 0x344c1831f0961 0x151c23085090abe)) (q (w 0x29ca006c8ab0166 0x157c07a800b004a 0x34440f980b3001a 0x2382006c0f50272) (w 0x250a0afc9110fca 0x101a0e8c93120d2 0x434c25841f3953e 0x12c426784c284bf))) (q (q (w 0x4e407a90ef04be 0x97e00680b30abe 0x3d40128139026d 0x187c78582c2804b) (w 0x36d441e81968507 0x1c430581bf03e2 0x13745d8828304ca 0x14e426a8d6b09b6)) (q (w 0x1c6500850b0a6e 0x9141c4870d1d71 0x38bc33c82c305e6 0xf1c0be80710c76) (w 0x13745c084b31546 0x12c4500853709b6 0x229c41a887680e3 0xdac697817d8c4e)))) (q (q (q (w 0xa0e26d84dd096a 0x12d46978db502f9 0xa0c38684db09ba 0x27920bec63b0c7e) (w 0x1e7c26e8d2f2196 0x22ec0be8bb106fe 0x280426d853700e2 0x97c01284b109aa)) (q (w 0x4e407a810b1b62 0x34059855f0ab6 0x229c60a87ec801b 0x4e4688800c804b) (w 0x14d4589800d81ea 0x156c58340719402 0x2ca2059c071001a 0xf3403880b3080e))) (q (q (w 0x1f5c6f94071801a 0x1f7c31283a28167 0x9645868a790c4e 0x245446b891305a2) (w 0x28ac3fa4139922e 0x137c3cb8575049a 0x320bec4f7096a 0x16ac72b425f879a)) (q (w 0xbce038891c8507 0x2ca18fc96d0679 0x23dc20383a9096a 0x13dc0858903027a) (w 0x2ce12f807101ea 0x397c2e081971cb9 0xf7c1268347075a 0x1441bf879f0fea))))) (q (q (q (q (w 0x14d4284846d00b6 0x12d454f84d10a72 0x12c402b800a883f 0x4c407a841f00af) (w 0x107e00680b30abe 0xcec0cb8e5b0bfd 0x11b41c4805b00a2 0x14d428487731672)) (q (w 0x2a7c26885390a6e 0x156c2af8057096a 0x1c400680f50262 0x146179841f04be) (w 0x4f4203831f02f9 0x3d408580511206 0xbcc12f8071001a 0x7cc5c08bd480a3))) (q (q (w 0x3d409e80a5005a 0x2a02bc25f001a 0x156c2af870d03c6 0xdac6da80570262) (w 0x97c00680f500a2 0xdac3b98db480a3 0xf3c1c688ba80af 0x2f643fe87a900ae)) (q (w 0x4f420384b502fa 0x3407a810b1206 0x1154179825f00e2 0x38ac028845f180a) (w 0x146006805108c6 0x15e00681311b5d 0x91a02dc10b1cb1 0x274c467805b1532)))) (q (q (q (w 0xcf41bf879f0aa6 0x279202dc00d04be 0xdfc11d879f1c8e 0xf3c45d82231592) (w 0x1b2c28586d1139a 0x154473689d70c42 0x156c098825f00b6 0x115c0068057013e)) (q (w 0x15e028805708c6 0x29401581c314e1 0x4f4178802d001a 0x16e02b80f504be) (w 0x233c492820b1939 0x78e1b9842e82fb 0x143c4c18ac902f9 0x2adc1f58b1082fb))) (q (q (w 0x36ec19e817d0a3e 0xbcc08584b10166 0x4f4016800d014a 0x11b4028805b01ea) (w 0x16e12f805705e2 0x5f61f684530a39 0xfac29b8b110165 0x36ec291851d0d42)) (q (w 0xb40be805b08be 0x15c09e802b014a 0x3407a82f300a2 0x157c594405184be) (w 0x12ca02bc25f005a 0x3402880570376 0x148c30d846c80a3 0x36c407a81c30c7a)))))) (q (q (q (q (q (w 0xb45c084b30262 0x15e0068daf014a 0x137c5888c3b1619 0x2a8c28e83eb0f2e) (w 0x13dc30f861d0d96 0x198447b405b9b76 0x34098825f00e2 0x13dc0858deb0a6e)) (q (w 0x4c428e85231206 0x2ce23680f5001a 0x137c3ef813b0271 0x22ec1e48797161a) (w 0x2cc2d78edd079e 0x240c25a805700b6 0x4c420384b31702 0x42c6d780a5005a))) (q (q (w 0x1c400680f509ee 0xb612f8051119e 0x27346b5853906bd 0x2e043cb810709b2) (w 0xbc42af84b30962 0x1440df825f00e2 0x36006802d013e 0x1c02016c521003d)) (q (w 0x32fc5f0405191ee 0x340c0408e0c80af 0x12145ab405b94f2 0x20608d85f880e3) (w 0x149c0738c130a0d 0x22c1fb8a630e0a 0x2ce21c85a50082 0x182073c5591c65)))) (q (q (q (w 0x1ce405c81a50302 0x1ed439f8b0d0e86 0x14b435486890d0e 0x20ca030c2d30176) (w 0x127c1a380610286 0x2e2030c30705a6 0x250c01f87790e86 0x184169825b113e)) (q (w 0x347bf403f80ea 0x2e6661806197de 0x32fc64140bb9aaa 0x346485440f58c36) (w 0xfbc2a086f88273 0x186c6048c7719be 0x18420781388277 0x42c2f3413988be))) (q (q (w 0x18fc70b413d95c6 0x5f630d8fd68287 0x2b1a0c0c58f00c1 0x2bca0ddc42b0a36) (w 0x143c6a741c3948e 0x16ec25a813c83e7 0x22e463581fe827b 0x4242178c33704bf)) (q (w 0x2dc42da42f38766 0x24f44f5430788b2 0x16244c0431f80c2 0x2b1219bc40f00c2) (w 0x43b44f5433b9606 0xe2608b848c86bf 0x29b450086e71d71 0x28bc6f4869108d2))))) (q (q (q (q (w 0xce41d281ff185e 0x8fc36986db1a56 0x2a9c003800512b6 0xce635082210c36) (w 0x334c367804d1909 0x256c30d83eb16aa 0x3a8c6b386b8880f 0xfbc6428de909c2)) (q (w 0xce4203851d19ce 0x1c30d895b0402 0x88410f88bb000a 0x11f43f9421f8d42) (w 0x3184373870307de 0x186c10f86610cb2 0x1a84110895b047e 0xfbc00f8aee843f))) (q (q (w 0x33c46f483371906 0x1a841e382bd0582 0x87c30d8e2d12b6 0x107e2898d4e8673) (w 0x12c4500804d1d72 0x13611f800b08d2 0x2469584070a39 0xb046bf8de9009a)) (q (w 0x256c35083c7057a 0xce410f861b1c5a 0x186c1b086da809b 0xd845aa42c18d42) (w 0xce602686a10c36 0xb0419c8eab0a39 0x1a8430d8de91906 0x30ca160c009009a)))) (q (q (q (w 0x2d54751866507d2 0x318c617830d178a 0x8fc30d82c100ba 0xb0602686a112b6) (w 0x9cc18981fd0e81 0x87c30d83c50016 0xb04350804d043a 0x1c0c6b589748673)) (q (w 0xd8436a86db07de 0x8fc30d865918c2 0x1344ad86a10672 0x2d54189800a8673) (w 0x1774701894686c3 0x320c5008fab079a 0xce46bf8de908d2 0x13410e82c106c2))) (q (q (w 0x13630d86a1043e 0x322c1ac8c4d17ed 0x87630d8de907de 0x8746958cfb17ed) (w 0x11a40048d590a3a 0xfbc20284310812 0x186c6f48c831afe 0x2f04386421d809a)) (q (w 0x8746f48c830dce 0x118c5e4421f8c36 0x3b94332802f0016 0xb0630d869b03f2) (w 0x142c1608ac5178d 0x320c6bf8a2f0a26 0x2ccc1f5804d1bd2 0xce610f861b043a))))))) (q (q (q (q (q (q (w 0x32c817849d117d 0x3b0c0d187530f96 0x182408581bf1156 0x22ec2b28c9f0792) (w 0x195c6ef84191a56 0x2b1480c8b83170a 0x110c51783f11c7e 0x1346f48c831afe)) (q (w 0x2d5417a8b3307d6 0x1bac30d86d3043a 0x34aa1acc21f0672 0x3b9433283651c26) (w 0x1a6c16081f90aca 0x320c6bf8a2f06b2 0x2d541f5804d1bd2 0xce410f861b043a))) (q (q (w 0x11a42528cd2843f 0x37a46bf821f0012 0x87630d821d009a 0x3a6a10fca010ab9) (w 0x101468e42c18ab2 0x2ecc3818bc88673 0x186c16086d317ee 0xfa4160c609009a)) (q (w 0x87c19c8be9076a 0x87e631804d0c36 0x2ccc5f484a50c11 0x318c10f83ed191a) (w 0x334a10fc04d0c36 0xe9467843398c36 0x30cc562833915ea 0xfb46468b551666)))) (q (q (q (w 0x87c33b861b07d6 0xc3465a4339843a 0xc5a1acc61b03f6 0x36ac1ac8c2f0432) (w 0x121c16043598c36 0xce410f83ef0916 0x35641e28b628583 0x8e41589019196a)) (q (w 0x10246198e6110a2 0x186c1f48c8b0862 0x87c1478677009a 0x252a158c339043a) (w 0x6d40df88ab113a 0x22ec6c583c50c1a 0x122c1278201057e 0x103c1f784871a6a))) (q (q (w 0xb045db80750c36 0x87c33b804d0562 0x1bca15fc339043a 0x3b921b0c1fb0cb6) (w 0x214431b83610076 0xb0465f840f057e 0xa3c19c82b107de 0x186c026821d043e)) (q (w 0xfbc32c857c809b 0x2140ac81a4843b 0x87e74786b882b3 0x238a147cb930319) (w 0x73c21742b18e36 0x25141f142bf85ba 0x1b8440942c1834a 0x3e0219cc7010dfe))))) (q (q (q (q (w 0x3fe61a845f01fe 0x5e62db8ddb02f1 0x1c421b0cb271e31 0x137c6fb43659986) (w 0xed653d8ae0874b 0xd547a180410645 0x261c3c8879d1a7e 0x10c63738596880f)) (q (w 0xee42e083d71cc9 0x2eea21bc2d705b6 0x240a229c5bf0b7a 0x115e1f8840f0f76) (w 0x1d02236c12d1379 0x24b443d447d8c36 0x42240e681c9123a 0x2b7457941cd9156))) (q (q (w 0x213a246c5151882 0x50c36a449f83ae 0xfbc6418abc8287 0x130e1ba8960894b) (w 0x256c31f8937119e 0x133c3818660899f 0x15ac4ad86a10442 0x133e30d8c8f082a)) (q (w 0x2428c8ce917ed 0x283c1ac44d98c36 0x7ec81d4507862e 0x120413785070e82) (w 0x142c25283e91bd2 0x1364005861b1a56 0x142c2b24507899e 0x129664184a50a3f)))) (q (q (q (w 0x2c240906b0a0d 0x1364252861b0d1e 0x1a0c2204507899e 0x2cb45648c210ffe) (w 0x41d41258c1101a2 0x1d040ff83bf06b2 0x22ec30d8aa5009a 0x265c34c424b9156)) (q (w 0x1e6c479808f055e 0x80458b83451822 0x7ec1868ee50daa 0x141c1e688ab0496) (w 0x13c65888bb0d1e 0x9c463184871a6a 0x16402e826f04d6 0xfb426784d90016))) (q (q (w 0x186c2528de9049e 0x2f140ff404f809a 0x314a02ec61b1786 0x38b4695855918b2) (w 0x9bc135827100ba 0x37a4267800908ba 0x176027861b094a 0xaf411181f91721)) (q (w 0x1d5c36d8dab0622 0x2c28c83151b3e 0x37a4267804f00ba 0x2ba2027c61b094a) (w 0x13c6a28d4d145a 0x186c26784a51bd2 0x2e8460b83f8809f 0x1fb202ec37f0f3e)))))) (q (q (q (q (q (w 0x26ea125c8ed205e 0x1c8a135cd03011e 0x3e8a043c08d010e 0x10e2137caa9008e) (w 0xc464658271822a 0xd3c7d183250e55 0xc44152808306a6 0x35c4e982c70596)) (q (w 0x24bc465855300ba 0x42c4e04311982e 0x363a1acc903062b 0x614399445d83d2) (w 0xa94203418593ee 0x10e4681842f0112 0x401c0c64407824e 0x5462244a58346))) (q (q (w 0x1c142b8804102aa 0x13f46f684390b4a 0xbd436e86d489b3 0x14862b987188a0f) (w 0x148e5b08e751601 0x1d6a293c38307f5 0x12e40ac85379f46 0x2c342eb864b0e72)) (q (w 0x1d6c21180328a8f 0x28540c640338bee 0x1e2c37d435186a2 0x15764c1909e8aa3) (w 0x10d22afc4150d41 0x12ac2b0809515e6 0xac2af44358966 0x29c456a402b899e)))) (q (q (q (w 0x157e6a48960899f 0x232c2c784c3125d 0x103c6c044c38ad6 0x161668687748aeb) (w 0x20b439c82a31041 0x23744538b0d1292 0xa8e8458865111e 0x286c4bc84851d59)) (q (w 0x2ba459885c50c3a 0x3e607c80f701e2 0x175a2cbc1270b49 0x10e224cc9f10932) (w 0xd5c59b45ab824e 0x3fcc53c43579dba 0x17062b189f5151e 0x249a2e1c64f214d))) (q (q (w 0x169c2ff45f78c26 0x178410984b707ee 0x126439787310ed2 0x169421c81570116) (w 0x84e58687cd0c9e 0x71e0e389df05e5 0x28242fcc3d91015 0x6f41e780751176)) (q (w 0x4ac02745fb837e 0x18de1b989fc8c4b 0x61224fc373093d 0x82c040418586f6) (w 0x195e0e588a686f7 0xd42338cd991175 0x19de46e84410602 0x1ea44c38747001d))))) (q (q (q (q (w 0x36345be87e100ee 0x99c1938452801f 0x108442387f50dfe 0x20bc5bc87510e9a) (w 0x17c6093879d0be2 0x24bc4658c1703a6 0xc9c21384528d13 0x1fd437f870104ce)) (q (w 0xd443a8874d108e 0x4da193c18d105e 0x45446541378012 0x229c18888ba88a7) (w 0x142c00587b10142 0x1b3e4e08b730a32 0x1b462518c990941 0x31ca13cc3c704f1))) (q (q (w 0xb472b46d58336 0xa4e0fe8292805b 0x12a36ecff71f5d 0x66c4b4404b8012) (w 0x3e0e4800e8dd7 0x7ec124831d06d1 0x5bc15141c99d72 0xf1423085b90292)) (q (w 0x260c56c4249879a 0x229c43285eb10ee 0xc761e588bb0292 0x422418e8a5310ad) (w 0xf141e6850f02de 0x12ba18ec3cb1176 0x1184029831d153e 0x15cc438431d8a1e)))) (q (q (q (w 0x1f6c16781a7126e 0x22ec4818553149a 0x30dc581908914a6 0xf146bf8c19080a) (w 0x13dc56985b7079a 0xfc454f8d331f06 0x2842dc850f2152 0x2182379c4611032)) (q (w 0x366443446f99b32 0x66637c81990df7 0x226443e82cf14b9 0x22ec844819910c6) (w 0x1be674f89b48333 0x2744438896b10f1 0x69238cc2c5059e 0x1ce43d4877b0df2))) (q (q (w 0x1bec38dcb0d1a06 0x22ec1e288ab0e32 0x292c0cc85cd1a4a 0x206403a80a10de6) (w 0x240028f83153e 0x143c56983cd078a 0x1bce23085b70b72 0x374068828b04e9)) (q (w 0x12b4031843300be 0x118404a89830aba 0x10ce230881881bb 0x324438d84c910d1) (w 0xf1468188ab0bfe 0x28445b88bb123a 0xf1406e843300ea 0x143c68b86f30b76))))))))) (q (q (q (q (q (q (q (q (w 0xf3423085b70b72 0x666050819881bb 0x10cc04a83c500ea 0x1dc206ec3cd01ba) (w 0x1d404a88b720d2 0x122c08488191176 0x30dc1f783cb14a6 0x1bcc1e280dd1a12)) (q (w 0x16dc2dc850f1a2e 0x19a206ec3cd08c2 0x2540cc44ad880a 0x3742e6843300ea) (w 0xf341e284610b6e 0x14c230894081bb 0x121456c419981ba 0xc741e68009028a))) (q (q (w 0x157606e816f078a 0x1874778836315c1 0x15741f78b330e26 0x5bc0a2819900a6) (w 0xf1406e831d0012 0x1e7c2f14363879a 0x924470839d0f26 0x22ec52990890292)) (q (w 0x150436b82f50796 0x14c257848507de 0x5bc0a2819908c2 0xc741e683c50012) (w 0x17ac43a424981ba 0x33e446b455d914a 0x2f3c49b855d1426 0x1b5c17a82491f06)))) (q (q (q (w 0x24f424283ef0a82 0x12bc45d8903096a 0xd8c6bf83cb15aa 0x42240cc8b0314a6) (w 0x5bc029831d028a 0xf3406e814900b2 0x3762308009078a 0x3b220ccc1cf1d91)) (q (w 0x21a40cc88bb1b32 0x2e7a0ccc3cb1f06 0x240c47b83f11712 0x18f46458d9313d2) (w 0x224c1008075167a 0xb3c0ed8a79134e 0x2c3468187df0ef6 0xf2c45d80dd04b2))) (q (q (w 0x374310892b08c2 0x6667c1887b0332 0x1844c285331bf5 0x1fec0cc41db881e) (w 0x2afa0ccc0dd03b6 0x1184004854916de 0xb3c44a424981ba 0xed218ec8bb10c6)) (q (w 0x30dc2db8a53138e 0xc740e581a30216 0x2c3468187390ef6 0x1d4029809f0142) (w 0x9244818d5f1f06 0x246a18ec4610332 0x15ac661824d0a4e 0x2d1c71d88d6849b))))) (q (q (q (q (w 0x342c2ff43639142 0xed40998362876b 0x1ea412685650216 0x14245868d031392) (w 0x13442848b9f0f2e 0x27a425784b5153e 0x9244818d5f1f06 0xf1418e84610332)) (q (w 0x21ec2f588aa8267 0xf2c52990871176 0x1fec55f814902de 0x2aec1e6861f03b6) (w 0x11840048f830266 0x215c453413381ba 0x4cc42b82a28333 0xf2c45d81730292))) (q (q (w 0x76e0b9908914a6 0x662124c3cd2111 0x180443b419994a6 0x66442b88dd111e) (w 0x27c05088bb1592 0x9240998075012a 0x6660ed843314a6 0x2e7c1f484030869)) (q (w 0x26dc25541db88c2 0x76c0068c370806 0x11840048abf08c2 0x4cc0cc816f01ba) (w 0x4ce33888a681bb 0x233a06ec3c501b9 0xfc41008dad10b2 0x76e4aa82c28333)))) (q (q (q (w 0x374c30f8abb0332 0x42241e38a530292 0x118456a80dd00b2 0x6660b781730142) (w 0x8a434d86b10585 0x1c4c18b81fb03fa 0x121430e85df0d02 0x6646d480f31606)) (q (w 0x24002805902de 0x2b541e384af1282 0x206406e80a108c2 0x25da0ccc0a108c2) (w 0x14cc56f42299d76 0x3abc5818a010b62 0x118405084af1282 0x76a124c16f02e6))) (q (q (w 0x14cc38481db8c62 0x76c666424d956e 0x241268bad127a 0x5dc0b78a5300b2) (w 0x2eb449e893283b7 0x76e0ed824d8a1e 0x1ee093807b0f39 0x16c427b8c2b119e)) (q (w 0x76c1f78983090a 0x12bc6e983f11282 0x66439280dd1206 0x52423080050142) (w 0x5bc52981732112 0x378465b41db82ee 0x2a7c12686bd0b62 0x12bc4a08dd303b6)))))) (q (q (q (q (q (w 0x1405081990e4a 0x227411441db88c2 0x374c1f889031156 0x5cc844814908c2) (w 0x3740cc81db0492 0x49c46741db82de 0x1ac47ec869a8453 0x35fc5a184870586)) (q (w 0x374c0ed8abb0d02 0x11840508725095e 0x20640cc800500b2 0x219a050c4610142) (w 0x66646588c5103a 0x272440e890d1a8d 0x2282099c133161a 0x22a20edc8bb0876))) (q (q (w 0x1c2450e8573024e 0xfc471881a70746 0x25486542499206 0x12b2126c433013e) (w 0xb0e0508b0313da 0x2c5444e80e51349 0x240c2b580e70b2a 0x7c430740e589ee)) (q (w 0x28445d846101ca 0x1734126809500ea 0x1d8c16189ed1606 0x10cc04f80dd000a) (w 0x27b457384610b72 0x39623087631606 0x3425589b715f1 0x60a161c43308c2)))) (q (q (q (w 0x1dec09989311482 0x25403a88bb1a06 0x3941268433013e 0x2132099c0dd0142) (w 0x340c3bd81ed058a 0xa4451f83aa8307 0x213406282eb03fa 0x122c099818315e2)) (q (w 0x129c20180e707de 0xc7c30f8abb0586 0x37400285b70b76 0x25403a80a11176) (w 0x1184569843300aa 0x39e23085b90a12 0x232c46484c9007d 0x82c4cf403f90ce))) (q (q (w 0x225c45388631146 0xfc03a85aa8267 0x2b9450e864a807f 0x42a452583f11aba) (w 0x25403a803f153e 0x240c072824d0866 0x14d42dd84f701ce 0x37423085b90b6e)) (q (w 0x231201fc0a11176 0x10cc03a803f0b56 0x39c48180e5049a 0x2b94467403f81ba) (w 0x28401f83a707e2 0x240c126843300ea 0x39c0048abf01ba 0x11842dc85b709ee))))) (q (q (q (q (w 0xfe219809f1156 0x18b440687df0491 0x4cc10590a907e2 0x22ec44b88a11146) (w 0x287450f8b948267 0xfc47188709119a 0x240c54f90a906ae 0x1b2c2458a1b0266)) (q (w 0x1a046bf8abb0c22 0x16ec29a803f00aa 0x2afc2dc84f70b6e 0x93407280e70012) (w 0x10cc03a8095013e 0x1423080dd0142 0x12d43a68e228307 0x1aa2124c3571a7e))) (q (q (w 0x66426482d30ff2 0x60c12488671196 0x4cc34289031176 0x1844365848b1436) (w 0x1543408d7f1576 0x16dc2dd8535007e 0x2455f85b909ee 0x27c12680e501ce)) (q (w 0x2842198075012a 0x60e002846101ba 0x23140ed8a9f06ad 0x122c50d81330306) (w 0x1a046bf86110d96 0x16ec29a803f1576 0x16e42db8abf09ee 0x93407280e71206)))) (q (q (q (w 0x1d404a8055013e 0x118400480050866 0x285a01fc0a101ba 0x4f44388a0500fa) (w 0x15438a88a080ab 0x3e0c5c781dd126e 0xc5c08581fd14d6 0x1c4c2dd8ae105ea)) (q (w 0x145468c8d2917d6 0x12d424388cf1b52 0x3ab4778861f176e 0x11840048abb0d02) (w 0x52405088bb01ba 0x5dc029816f00b2 0x21ca02ac03f02e6 0x6cc43a8a410bca))) (q (q (w 0x3cc58687391156 0x27a40ee872507e2 0x11840028f830966 0x14c0b7814901ba) (w 0x187401f817302ee 0x16605088bb00aa 0x15430e80f316dd 0x25606e803f02ee)) (q (w 0x179204fc0dd119d 0x82c398864320ee 0x372446e88d916be 0x169408a809e81cb) (w 0x29fa04fc03f0292 0x2a1c3e983fd0022 0x1f7c16689030e56 0x3cc19282ff050a))))))) (q (q (q (q (q (q (w 0x3034586877714f2 0x9641058dc90b46 0x22944518899114e 0x39e30e859d112e) (w 0x49c3f381c11101 0x39c04f88cf1206 0x37405088bb0292 0x5bc02c8173007a)) (q (w 0xfc0bb8055012a 0x4f618183548267 0x236c044820b01ca 0x1e443f38d2711b2) (w 0x60e2a988491a06 0x223416482fb1c69 0x67c07281ed11b6 0x15240c1811d0246))) (q (q (w 0x1dec39d88490266 0x422c04a8d030aa6 0x164073809f119e 0x37401e849300aa) (w 0x5bc0a480a11176 0x15601f817302ee 0xfc0b9816f03b1 0x16426e908680b3)) (q (w 0x14c257817302de 0x22aa02cc461007e 0x233a04ac03f02e6 0x25402c81490b2e) (w 0x118402a8ad51206 0xfe06e803f00a6 0x14e01f8f7b0015 0x12e419782851025)))) (q (q (q (w 0x128c4b08965085e 0x240c02ac1d319f2 0x16d202cc8cf06ea 0x1c7c3d240958a2a) (w 0x2862ac8808813f 0x379c6ad87fd12bd 0x14540ba40dd90f6 0x41645b640e589ee)) (q (w 0x10546bb40e7981e 0x5d64928a3b0267 0x39c6828d0f0b61 0x22ac0e6808f01ca) (w 0x23cc1e28071079a 0x5d4311865f1316 0x5de1f8806f0d3a 0x3942b287030da5))) (q (q (w 0xf3445581cd011e 0x5dc09a806f11e6 0x5d4311861d078a 0xf3445540e58d3a) (w 0x14543f58911146e 0x3942b48b0d09ee 0x1bc47981351256 0x4162072c3c511c2)) (q (w 0x23cc2b48aa90a2a 0xf2c45d83c500de 0x4d41e681cd1156 0xb3c660887a82ef) (w 0x22e41b582c103fe 0x1564050905918d6 0x7fa050c3c50a2a 0x3742728cc102ca))))) (q (q (q (q (w 0x2d3c5eb856b123a 0x5dc01780a10aca 0x22ec45581cd011e 0x23cc09a83cb079a) (w 0x5d4311865f1316 0x429a050c06f0d3a 0x3b6a050c0a101ca 0x42439b40dd9c3a)) (q (w 0x3692072c4d10d1e 0x2fd42508b0d0d7e 0x1eb2084c3790236 0x1bfa0bac42108ee) (w 0xfca0bbc3751a7a 0x11bc21c89f1010a 0x23cc28084f90ad6 0x66624c84388307))) (q (q (w 0x67e0e588f30ad6 0x247457d81831bd5 0x60e2b581cb033e 0x124c52180db0c19) (w 0x194c170852281b7 0x244454088aa833f 0x22ec03e8a808367 0x244447081cf0796)) (q (w 0x70645588cf078a 0xf144888a8111c1 0x35020ecc8ab0396 0x54436c823104fe) (w 0x294c52683f90aae 0x36c22181ef1126 0xd240ec807513d2 0x4164488869d11c2)))) (q (q (q (w 0x36e45581cb078a 0x238404781cb0365 0x36c47983c51156 0xf341a481c110f6) (w 0x32f47ff40dba14e 0xa8a0d9c26d07ee 0x112c12e41c19c72 0xe6c023839c83b3)) (q (w 0x1b641a685a483b7 0x9367d889b483bb 0x9761b981150ced 0x1db2148c9c11205) (w 0x29a454083b10086 0xdb41b883010db2 0xb0e03b8fa28547 0x34aa169cf8100a5))) (q (q (w 0x74c44c42fb8c36 0x3c4c1ea839a863b 0x154c68189d30e76 0x12ec0ae432f8602) (w 0xa1e1438ba2869b 0xd5e1fb841b1619 0x27e2054c0a91195 0xf8c42a83290852)) (q (w 0xd8e3cf87f5136a 0xe9e6718cc3179d 0xed632988fb0d6d 0xf1e6718cc32025) (w 0xe9a1f9c11506a1 0xfca1e3c3c7067e 0x23c445f830106f2 0x2ad44df8e4c87fb)))))) (q (q (q (q (q (w 0x5645c385368807 0x22fa20dc7391392 0x11cc2ff4429959e 0x2c343e684b70782) (w 0x10d617490248867 0x1aac354828906c5 0x108c391875a8877 0x16841f383c1002a)) (q (w 0x28821f3c15902aa 0x5647d185470af6 0xb7a230cb0d0e72 0x26c41d783b1045a) (w 0x2b1a242ce4d01ae 0x1bda24cc51702d6 0x95c54444a78b16 0x75444044ab84a2))) (q (q (w 0x95c54344ad90d2 0x1cec1ce882d04a2 0x75444642579a06 0x20040fb41d590ea) (w 0x139630d8cb4873b 0x34b2291c7270f71 0x312c00f445b88b6 0x14646fc40af815e)) (q (w 0x159c6bd85688a4f 0x35424480cc8a6f 0x41c07d897a8913 0x6fc0de8cd102ce) (w 0x78443c40fb8a66 0x163c31f8db512c2 0x25c01387970c76 0x15a4655856b01f6)))) (q (q (q (w 0x1c09884150a6e 0x78443d40fb879a 0x1c0bd892d0a93 0x15a428a80050792) (w 0x157609880fb082a 0x7944828f2106cd 0x36fc2ae83678a86 0x13c27b81490372)) (q (w 0x4c420a85690a2a 0x189c26141b981f6 0x183431f8ac9096a 0x22ec3cb863b193e) (w 0x25c01380a5015e 0x6e40de83cd079e 0x4c400281bf01f6 0xf6a013c4151956))) (q (q (w 0x1832052caf30b96 0x2b24155824f1612 0x340c3bd80a5193e 0x1e5c5798075037e) (w 0x1d41e681ec814b 0x2b241e480a31176 0x1dec2c68b03193e 0x28c45d80a51a06)) (q (w 0x1e5c0df8029195a 0x28e1ed8027012e 0x2b244988ee70c4d 0x182c64f84b50b1e) (w 0x6fc3cb8dc715ee 0x21746e48542814b 0x1834769860e815f 0x144968b1902f6))))) (q (q (q (q (w 0x372425640fb800e 0x102c29b417b83aa 0x3ec0bd8167014a 0xf344678007015e) (w 0x22ec0de81490792 0x6fc09880a3079e 0x102c57b40a5804e 0x140b385371dc2)) (q (w 0x1e5c4bd8131000e 0x2946908dbf037a 0xf3c013861f000a 0x6fc09880a30792) (w 0x3b844128468815f 0x3ec08381670a6e 0x36fc0528d21015e 0x28c0de83cf0792))) (q (q (w 0x1c00281bf0c3e 0x221a051c0270262 0x15a401884f70776 0x2b0c6f2823d0ace) (w 0x11a41f483ed00d6 0x52400284431dc2 0x41c0b38b0d0fd6 0x36fc1e481bd01f6)) (q (w 0x2960df8131012e 0x1abc30e83330e15 0x7fc17686e90d1e 0x34c24880350526) (w 0xd60358c55019e 0xc421e90230449 0x1c01a8e9107de 0x7c1e783cd004e)))) (q (q (q (w 0xf2407d810702ce 0x25c0df8dbf037a 0x159c2b48533014a 0x3aa018c1310146) (w 0x1a04139828d03fa 0x13bc035848706ce 0x14cc0188e8f136e 0x142b3856909ee)) (q (w 0x59c00f8149079e 0x6f41e480fb020e 0x4c404b81bf1b7e 0x150a018c0a50146) (w 0x3ac34083ad181a 0x122414987dd04e6 0x13bc1f6806b090e 0x217408388bb037e))) (q (q (w 0xa840878a08806b 0x168c1a784a1054e 0x36d429e86d705ea 0x22ec28584a71736) (w 0xd2057cd030f22 0xfbc03580cf1d1e 0xc4011840b015e 0x21740b3801f014a)) (q (w 0x36fc07d8149020e 0xf3c1e481bd119e 0x140df8097079a 0x21a2018c0a30262) (w 0xdcc1ee834f0726 0x290201ac2a703c2 0x16c01a82ad03c2 0x1dec1bf879f119e)))))))) (q (q (q (q (q (q (q (w 0x9c1e68d030f22 0x327c45d8ac90792 0x28c0988da10c92 0xd601881bf0f2e) (w 0x3b3c306822b003d 0xd401887970146 0x2ee201ac1bf079e 0x12342c785890c3a)) (q (w 0xd459885151da6 0x9c05180310f2e 0xc7446b40278262 0x9e01381cc8063) (w 0x2a01ac12b1535 0x294c42c405b804e 0x2962b580608147 0x17c13a828b00c9))) (q (q (w 0x17e0b1809300c6 0x33c06982430071 0x2be0b187848073 0x2472069caeb07dd) (w 0x78443440eb83ca 0x5ee0df860e81f7 0x2e9477d81d71125 0x347c02d417b82f6)) (q (w 0x5ec2718af31ce2 0x394a02dc54901d6 0x75c1b9888f05a2 0x27c52984ed119e) (w 0xf3c45d81bf079a 0x27e075854900b6 0x163457980670071 0x6fc04980270c1e)))) (q (q (q (w 0x3ac2a4805b013e 0x16e5228774804f 0x19e013892d2111 0x226204fd09310b1) (w 0x36f20bdc881038a 0x432a0dcc85907aa 0x36f2033c02700ce 0xb6c39541d58216)) (q (w 0x9c033884a83af 0x19e37386d6804f 0xb9445d41e18a16 0x8ae18d83aa844b) (w 0x9e01383c90399 0x6161bf879f0309 0x23cc3bb80870e55 0x10bc1d883930596))) (q (q (w 0xd3c17f82f707f2 0xdcc713820b004e 0x2c04b81311b7e 0x6120e6c3cf1176) (w 0x9c45f882d04a2 0x8f41d88184847b 0x73446188c5117e 0x5246df83cd004e)) (q (w 0x7a409881bd02ce 0xf3c45d800b012e 0x24ac22388f2839b 0x2c343f581490776) (w 0x25c0f481bd1b7e 0x4c420a856909ee 0x4c40de81671222 0x8f6492809703d2))))) (q (q (q (q (w 0x249420a8537009d 0x6f40b381cd047a 0x2c098809703d2 0x407a04bc3c911c2) (w 0x642098c469040a 0x1e2c1f7806b0916 0x736747821f0d76 0x34840f682c5163e)) (q (w 0x3bc681877b0262 0x1714566861f0a1a 0xd400388bb079a 0x26c03a816103d2) (w 0x3d52098c12b08ba 0x9c4988857075a 0x7a401a83cf1176 0xd6077850d02c2))) (q (q (w 0x63c1d686bd05f9 0xae405e85510322 0x14340778035039a 0x7a41e680270a32) (w 0x4c4095845d02c2 0xd61e483cf012e 0x1ac73f8335031d 0x39f2035c0d3039a)) (q (w 0x31f47478b611982 0x1aea069c1010206 0x64418c80bd110a 0x1ac29d853d0326) (w 0x7a406980fd017e 0x58422e83c9079a 0x2a62035c12b0aca 0x233c05ec37f0f3e)))) (q (q (q (w 0x4c401a806b1262 0x22ec1e483cd004e 0xe201ac097079e 0x7a41a040399c52) (w 0x25e21f90dc80d7 0x33c17486b30af9 0x3c9205fc097019a 0x42c01385bb1b7a)) (q (w 0xd42c983cd1b6a 0x2ba067c3c90162 0x2be0f48a0b0a72 0x14d406785150059) (w 0x164c004800d015e 0x32a404a402d806a 0xf3417d805f08ce 0x18c01c81630012))) (q (q (w 0x17e0f480050126 0x9c2dd8aaf119d 0xd42c98db50216 0xefa057c3c9079a) (w 0x24c0f48df500ca 0x2bc5058195020a 0x3a3c26f8ba900be 0xb401c84b509d6)) (q (w 0x141e783c903d2 0xd403181630126 0x156c0358038805b 0x18c049800503d2) (w 0x2fc01640398b26 0x24c00283cd03d2 0xb601a803900c6 0x9c82983ad00b9)))))) (q (q (q (q (q (w 0x240b180631176 0x41fa02fc3cd03d2 0x332032c1fb0fba 0x414c02f80971bfa) (w 0x18c01c802d00ca 0x14004809302c6 0xf341e483cf006a 0x26ec681402d83d2)) (q (w 0x1cd42a9403585a2 0x104c269403986de 0x1692002c0051eee 0x1f342df83e708c2) (w 0x2c342c087150e72 0x794475871d0976 0x1d84200405f924e 0x1cc42f040639442))) (q (q (w 0x1ae0858b3080cb 0x24e2eb8b6512c1 0x330c38783eb041d 0x1e8424a8952812f) (w 0x2fe0aa85a4815f 0x33600980150bc9 0x33e809833f179d 0x161a069c231129d)) (q (w 0x22ea077c11f0a9e 0x2cc48340fd842e 0xd5417a8afc8203 0x27ea081c20b1ff6) (w 0xec44da41058762 0x4c60ad83268257 0x274c3ed81770751 0x258c1334161908e)))) (q (q (q (w 0x192c0ba85d682c7 0x169421c8041002a 0xe2c58687df0752 0x2c3453187df11ce) (w 0x23a40cc891282eb 0x1d843ad417582ea 0x1f7c09f84210baa 0x4fe586864b0bae)) (q (w 0x5de0ba8f0f13e1 0x2140d2804906ad 0x169c25c8c0719d6 0x4944c387db0f96) (w 0x154c2b1864b0bae 0x1261fb8a631a06 0x24120c8c72f0ed1 0x37640d2419392b2))) (q (q (w 0x1fac39c881f149e 0xf4c5a64195961a 0x259c4fe41cd9e26 0x4420f6c63f0e02) (w 0x7345414111824e 0x2ff42f04205824e 0x4fe09f84d9103e 0x5dc0938049117d)) (q (w 0x5de6cc886a8093 0x24444678d6911c1 0x4fc6f78a80842f 0x1fac46288bd190e) (w 0x13640c94231961a 0x1ce411881270f3a 0x17c2118c903161a 0xfa420c423d86ea))))) (q (q (q (q (w 0x9d63728e248487 0x175c3e680ef0bc1 0x1fc25e8de30866 0xc2a077c12710ce) (w 0x371a145c325072a 0x125c13b428d8cba 0x294c1fc42778bfe 0xf2c55488ba8527)) (q (w 0x10e42bd8c508543 0x2e1c16284610126 0x203c19688df085e 0x64c0ad8155190e) (w 0x2c3439c81591392 0x22f45c384608327 0x2c344e4880f11be 0x151c7d1803285db))) (q (q (w 0x56446689290067 0x121217ecb0d0e72 0x106c467430b8602 0x6942d28277126e) (w 0x247413bcb0d0e72 0xc6e2b584448633 0x1b7c1d786fd0429 0x1ed46e187670c9a)) (q (w 0x1cc43918727102e 0x32a18ec2cb002e 0x1ebc39784510032 0x6615783990d8a) (w 0x1c8a065c2ed11ad 0x288422382af8aae 0x2c3439c81591192 0xc641e5819285db)))) (q (q (q (w 0x64e0608a350796 0x64c45d808f207d 0x72c0cd8b0d0e72 0x24b448141939222) (w 0xc9e5f3897e8633 0x56c55488bb0796 0x3eea199c1cb11c2 0xb1419ac4ed03de)) (q (w 0x36644dd869910de 0x2c3439c8d03011e 0xdd45f18a928683 0xd0445d83cb1186) (w 0xccc46a890f0396 0x13c48141938326 0xc52199c10b024e 0x1f0c527431580ea))) (q (q (w 0x2704481812f023e 0x42c03a80830112 0x2c344bf8a810fd6 0x198c257434182b6) (w 0x240c5278443027e 0x1d4041807d1382 0x25fc5408a350216 0xd9e0ad86230182)) (q (w 0x103c83880c316e9 0xdbe26d83371c5e 0x1d4527844313d1 0xf2c5a488ba8717) (w 0x64c0cd8bfb0753 0x22ec1b388e0877f 0xf3e1df81930796 0xd7e26d835f0aa9))))))) (q (q (q (w 0x2c343ef86c311bd 0xf2c45d834107b7 0xf3c1af890309fa 0xd7e1df81930cce) (w 0x326a052c0a51205 0x15542c4836f1406 0xe2c540436f89b6 0x30451a83db02b6)) (q (w 0xf2c1b7890309fa 0xefc1af8621079e 0xc54540435f8336 0xdbe470831592fe) (w 0x23cc1b782171205 0x64c1af8b0d0e72 0x137c82e887e86bf 0xd621b7c8bb096a))) (q (q (w 0x20043c1438b80ea 0xefe19283098612 0x7fa0c9c19311e5 0x2423188b30e8a) (w 0x19544ad43cf8c36 0xc4c5aa83ef080a 0x320c03083cf0016 0x186c5c28d75197e)) (q (w 0x155c1df8c0c879f 0x12bc221815b1426 0x1d4799887b09be 0x24ac31183490efe) (w 0xf3c47083cb1176 0x2fb21dfc35f0326 0x1e7c06118aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(2,70730683825116388485349511),(6,14161666199),(7,284753715345052496969391587345),(12,685564712868342685824319915616079098963386802244172411413955265564327857541464074),(14,1121523315909451977),(15,995415378846400626),(16,594280738806936846278479700010),(18,74962256073004386170961950),(19,1761313),(21,1058472920454586482),(22,1008924524702572689),(24,1008908581716049953),(25,17780392067639157296429785479467163658),(26,508932598563856398),(27,1441184320109928477),(28,2454453844411180794473893188698150),(29,616562451916671906465533198450),(31,14698537099),(36,2564890625063095503373131948253274828727123999),(37,4462669911486872341406305186078859),(38,1058472921126355058),(39,1058472920454709362),(40,113648177637759674756169784),(41,1058466873409659014),(42,2454448891441839511367139683926047),(43,1085496717980836020),(44,4340886301929895922580312742813727),(45,10588791429714879569951),(46,9150666024530091565088),(47,4868357723078930759370126230216735),(48,127008090284239),(49,30830707804499984368852998),(50,29319735037954828017942534),(51,1121513419297931378),(52,72845418363038630533013646),(53,986407080079278103),(54,16644882656),(55,136903090692231),(56,1085496168627806413),(57,9187564045424532250829),(60,117578587760862821385158673),(61,26297162157928485549760538),(63,7600878292668978028559),(64,1396182410777255974),(67,1751943688910684175),(72,23575750664013640577925126),(73,72844274430684240670031904),(74,990912328974418034),(75,75264155653179249926963314),(76,968389382498607239),(79,65892287042749350055206967),(80,9187564034427335008370),(81,6862891420187701469210),(82,127007485272150),(84,8855274924974552252467),(86,927828394523099279),(87,856683826994272049810003722269),(88,1302582),(89,282281462117727569246406565910),(90,86445058993852977741291542),(92,1121523315238363340),(93,1121528813870309583),(94,62126098341920),(95,409845160357314579),(96,416),(98,1121528812863619241),(100,66498631664601462463430801),(101,41210611589652314130810148616587698199),(102,517972787932028935),(103,1121528813870317749),(105,1360118426701742121),(107,66524144861216),(109,1085491219885645938),(110,517972787999858726),(114,1085496716705767610),(115,579421831705271584218381803534),(117,1835041),(119,4178627032051452552086747426840599),(121,8338914727845095194738),(122,8892389116448593272946),(124,69521315270104604231188594),(125,102264245534753),(126,1121523314097201198),(127,8855495625552529318023),(128,4665493985154719288114523450630166),(129,7261870192064704909931283600498710),(130,50180425797706665224329715836525076522),(131,15033663521),(132,544998782736719927),(136,93695994163116321102151711),(140,102265050841121),(149,1441184319573172256),(151,517964540790104090),(152,164715609056293214607369159134857245483030),(153,1044962121572868231),(155,819742003734601862),(156,8892389116448727556303),(157,8892389116448727556210),(158,11437499269896189689875),(159,19109721485375612037220242445979303946),(160,38884462676264130927647717288361721888),(161,113647624244424871515144248),(162,66499000698567076326113426),(163,75264118786712700137881800),(167,1080990362527006776),(168,50031738830877),(172,10551947481160811274251),(174,542281209391555010140188172302),(175,65893319727128563497033750),(176,127243907144467899847467030),(177,1292586425544015904),(178,9187564045424129581225),(180,8486213872887242481687),(182,69521536658088626178605256),(184,4685781378257443082445601746600050),(186,569520125517628268653828104214),(187,7600707119598784479263),(188,66499000662538279307149450),(189,837756402578964513),(190,71032915284523648158122098),(192,1121523315909517519),(193,75263639085743407066505238),(194,29319808788892981934784544),(195,66800826086393288456257672),(196,170427993604118),(197,1072108970797892674968132771862),(198,1288047087694594070),(200,162179173138438),(201,9150670547930727268383),(202,156547503022194906266844678020992598163462),(204,29319698144468330805977110),(207,5050916748231932685836004621418611),(209,1288047087694561294),(210,1288047087694594062),(211,1540279456911474758),(212,1288046537603203086),(213,12323352861932566167599),(214,104580717454789900630212700),(216,119857236893723),(217,465525387689586840804952064356009705127951),(220,4243016879569996300310),(221,8671010166567827824754),(224,8855274911783164182575),(225,8670983143871089336518),(227,3578934090167539179542),(228,41210936224580500004994884107664244851),(230,6369444173131509738296707431907350),(232,91282754872004453815541777),(234,680106769611423799),(235,1747458781316784172),(236,13355924648407215857675),(237,1414163272303001611),(238,18136064266755552825303066),(239,53330273763357),(240,1121514519010885746),(241,3691380768),(246,576916632556178036795283791910),(249,1121520566727778418),(250,111234457600773039487164461),(251,222104838832168),(258,427446162770274949605395556754547580076063),(262,31131758528153741401669642),(263,69823546729544850863652978),(265,16118654214139981993130127107647782930),(267,86446239720631715443769375),(270,75264155639666801374576808),(271,1085497266796888209),(274,132503030603822),(275,8892366585803186692230),(276,100061396852759),(277,465521978768795551508016021619),(280,304929226564942226107159912208006857883679),(281,58830449360938),(286,20106885871129542798877218296721301530),(288,10551893412126692392977),(289,963883583713894534),(290,127006882013353),(291,8855473083357954695207),(292,2620635682577669083426277507141292302430101518),(293,74962256181103973447884832),(294,34758831188952051725107226),(299,18136064257743956060880902),(302,594277112176858300195044327455),(303,9187564034977091125362),(307,1585320401323098144),(308,1085496717980688557),(309,355810761995714591),(310,103367400792108542871592982),(311,963141228878316783729903919127),(312,30238717501454),(314,6287799533827022899667315317899304),(315,7018327796132667385989024960471066),(316,132505044115601),(317,136904298438801),(321,995413179554685074),(323,34760565381062160053256230),(325,4206132396422405898246),(326,9187564044325758935197),(327,2213861508018545573910),(328,1040445323443552342),(329,102265050824736),(330,1121528813870252205),(331,66497783078335928956305556),(334,134704335847539),(336,824202164665835546),(337,19109802600149073659012238385443233818),(343,117571393598228069070487558),(344,10552501493737053216794),(346,71335294263840300300902575),(348,100067437764751),(349,8523382168583667310797),(351,62126165319697),(352,2066251526631850197006),(353,14351814604369510408207),(361,1058466873409667279),(367,33851841631294956146851856),(368,9187564043225642967215),(369,8855446079358685888570),(374,318534537220809780375818313409131528314886),(375,10552519497145815588896),(376,616566986015693764833307975794),(377,1414162721943052317),(381,71032915243979706371031154),(382,337598991596143347338865185276669200687127),(387,4766911016672049768654339180806282),(388,282266651374322593258251894799),(389,53175407677990017190696068302084767760),(390,100617462112370),(391,4464621025927287398432),(392,74962256072979097403523103),(393,100617327632498),(394,69823399114991684550918175),(396,123705595404374),(397,6775032974305175844178465715904529),(398,90553455227922992405824350100167018017512343820451850),(399,1040453024387555530),(401,34456525938062699905761286),(403,819705163920179231),(405,930967483754975380807849967688),(406,1116994974383554617),(407,4243016879570600337430),(408,38884340952089902412462124257499275296),(409,8671010108833265868823),(410,1085491217066860689),(411,1040455223410811022),(412,62476170258213150600719049684406378540),(413,8892344073855182692552),(414,1302574),(416,38385657121835650653391171471360131103),(417,136904768463029),(419,1585320401323032608),(422,542281209981927381692559122446),(424,16926990841650492131721238),(427,463918595677175822),(428,1040445322906222615),(429,616567892599378012461369319538),(431,5030634338628059519325150617272351),(432,569514684466311547505743290383),(433,68457675951881792599830447052164530208),(434,1121523864994152632),(435,328070587713935261378736514046296269783071),(439,4888578235984804930018450623160346),(445,11437526317885521584175),(447,413),(450,9187564043223428407410),(452,3209985696795021533198),(453,1040445319147610127),(454,1441182670238515217),(455,86871082917903),(462,15717769847113483886411791),(465,1540278906820018198),(466,1085485721588998279),(467,9187577559523090161840),(468,927842130700001306),(474,9187564043223495475315),(475,4564002723181297032928555589623839),(476,2250764014361208225820),(477,1558295504352788506),(478,124523824041332732282142752),(479,5030634338628059519362534012616735),(480,1504246261309063182),(481,1504246261309030414),(483,9187564043225575891120),(487,614088990169400760388227301583),(495,175925887434784),(496,981871586024316960),(497,175925618933792),(499,454664764074847113837390175494599036100635),(505,2066283061724913590298),(508,4026990624),(509,96722330548270654896406560),(510,5030547668012167736727966079770650),(513,36574249064727902658232346),(515,282276625233717865230715060255),(520,8670956121173276352647),(523,792727004046802990),(527,1121520566324584562),(532,62266394734866683778039839),(533,1058472916428152946),(535,3758489632),(536,75264672184532411711291506),(537,436892599731879950),(538,1085494517749325969),(539,279803768687307354207523602481),(540,17594266599438),(541,560846487607681651636061303842872865718304),(543,15637487750),(544,8855419042361449373723),(546,6775032974612055878588697816588305),(548,127007620407462),(550,12765628834200420605963),(553,1080963973643493399),(555,8523328116583991533599),(557,8080597252170094690443),(565,1053957225595887754),(566,8523382168583600005267),(568,1630361895557537869),(570,72846267147486191104483442),(572,4021867634162894471208),(574,9150643533478043730034),(575,86446239720617418101612566),(577,1080993118353334442),(582,8670983145520625279090),(583,16108069005),(588,8670956121173276205203),(590,16926990841650492131688462),(591,175925820317725),(592,30790016974870),(593,66528238829624),(594,122414291183444772564230166),(595,1121514519010951282),(596,69823804979453883109982342),(597,17833574512392270791196678),(607,34155954825249060334985233),(611,8892299034010014261387),(615,579425761895389517357620773002),(626,71032952232041246404968562),(627,3758481425),(628,1121520013012082833),(634,1121520016166207521),(637,1085485721589457035),(639,856757880895007686586643243027),(643,124252666609715),(645,118211795902578),(647,120410819158130),(648,70730462468694406227099762),(649,117112149532786),(650,120410953375858),(653,120410684416114),(655,972895731307430002),(656,12987052816778589241376),(657,179771359182854),(659,1098996516981465202),(661,112443752355270242096021554),(673,128657893703713),(676,1179681),(678,29319845736439718850330655),(680,1040449724912812182),(681,420),(683,409868250168680467),(687,8523287566047618203704),(689,424),(698,74962256293718162717466831),(700,1540297598853234743),(702,1121523865061081256),(703,1053965468711075873),(705,100953275899617767240359950),(706,360331405596942367),(717,16644833369),(719,38386042735230309766337391595998986354),(721,32438948806682),(722,17594266632214),(723,1504253408134668358),(724,6774587279018832520536411041497158),(726,2170366398229017461856369264246802),(729,75264524660127664743071961),(736,264937001981583770549313855506),(737,824202164665835542),(738,8486470661086043594866),(745,9187564043225575850098),(747,53332220182560),(748,7969961829223347151006),(749,2250768520160596983839),(752,1837521980254511180),(753,1441252493656293408),(754,517972787932479526),(755,29319845686869884500394006),(756,30239791300639),(758,8560329705972183736494),(759,75264524642109967363121334),(761,1053928081825472543),(763,8855491060922825105507),(764,777520040665255825968759955489),(765,589421237993840665280265473181736889491474),(766,6510010416),(767,53332488618016),(769,8560329705974331482318),(770,75264524642104469267742834),(781,129208120270962),(783,15436898419),(784,15705333875),(786,8671010164365583343730),(787,62129386946608),(793,70730241089731879131857010),(795,1396179110363324454),(796,972895730904850567),(805,53332488683552),(807,355810211233259542),(808,891425031574052344718489354278),(811,131951999451169),(815,9187514494833447780466),(816,9187577556224219463794),(823,109411771653779054783848495),(824,95659659354129),(831,8670987641972487217325),(833,581900130225930512271197724686),(836,337599988517125335278917836081066196328474),(837,69823804979453883109982376),(838,9187446934790850691186),(841,1058458625931321514),(842,972895731307700371),(843,18438258805648117498970122),(844,86446239720617418101612558),(848,1058472919313989746),(849,4464621025927824343072),(850,1657386792527921232),(851,7464223873909382567510261274902572),(853,1657386792259289136),(854,15200626076826045120544),(862,9187564043225978699891),(865,1540297598853333023),(866,8195009592078595304595239553302568),(867,63779392602162),(869,134705409843314),(870,134705409581170),(871,2765619114075901564025577667179988459075797024),(872,63473070155292609173970966),(874,981886983817388059),(875,134154512908402),(876,32989308665882),(877,124258908258418),(878,1121528813467205789),(883,136905641074802),(885,62266542601536204991356950),(887,8855419053355559501905),(888,134704402956403),(892,792372901218956279758641651726),(895,1693419988130136120),(898,47834259308566),(903,75264155635162102235725938),(905,121510330515570),(907,544997684231733304),(909,2176931999320511864846),(910,508960090113040416),(912,13429720619805338624043),(913,213856219643910),(914,8486466158039661658246),(915,216055242899462),(916,108202698242195238399959087),(917,213308745809960),(918,34456636623030742931537938),(919,222652312666118),(920,224851335921670),(921,224853617901608),(924,3514655),(925,3547451),(926,481918149437308975),(932,13872496536165609562167),(934,3383583),(938,1117015865104793657),(940,216057524879400),(941,1747449987975569480),(942,61484056204830836598152633370943086636),(943,3187043),(946,3186983),(949,3186987),(951,14905446625006609326090),(953,9187564034978970435768),(954,12322785372643577421855),(955,463901001343385614),(957,3547439),(960,1013430876330262673),(963,3383607),(966,10551893420373029634070),(968,3547447),(969,3383611),(970,2213875027614258954266),(971,15033565217),(972,13208332681418425950255),(974,10551929453568162258970),(977,517972787932512298),(980,3547457),(981,3318087),(983,3318091),(984,69823472938063306794721394),(985,1040455773166362759),(986,224306009833544),(987,3579064710499651502097),(991,32039633624114613744893962),(992,75264524642109967228846253),(994,3383631),(995,1085497266461343889),(996,1531950),(998,3514703),(1003,3383639),(1004,75264635322574959376261330),(1007,3514711),(1009,463901001410535438),(1011,34758794277445106609111062),(1012,93693817303194937204064271),(1013,3514715),(1014,62126165450784),(1015,3431499767861029175324),(1019,542278793642921171429886263318),(1023,927828394320977935),(1024,1823983689688825871),(1026,972895727683526770),(1027,8523382166934332252302),(1031,12986944727088460570656),(1032,960749673774033640112840310822),(1033,33853797224871843798065196),(1036,986402131404865678),(1037,3416427),(1039,436899196801646618),(1044,3948067152569081397327),(1047,29319698112917294823981078),(1050,252227419736555537),(1051,3416435),(1052,3449203),(1057,74962293200719307437859016),(1059,3449209),(1060,3449191),(1061,15033679905),(1062,132505983885488),(1063,1441184320109936669),(1065,544997681010171936),(1066,12987016787981637378080),(1067,62126433886240),(1068,517946946456313882),(1069,36574212409954727564607520),(1070,123157785034785),(1071,75264524642109967430238414),(1078,117658348609675),(1089,7600896313666168094752),(1102,117659959279639),(1110,16926990787607296603275286),(1111,75264524655623515695136942),(1112,1040449725651321031),(1114,6369290704535133238451958136061982),(1115,131953073455153),(1116,1121528812863414441),(1120,68010121066072122909229201),(1129,9150593984536695742522),(1143,1085494517279613073),(1146,8043744286519219970071),(1147,136354475982937),(1148,164380478373928),(1150,9150666047630171045977),(1151,1747463179698798632),(1152,5801308950768048777645503533146144),(1164,70730646958599258543751206),(1174,123709487816849),(1177,75264155639667351533183090),(1178,1121525515335147634),(1180,986407080079966322),(1181,12322934001327489499206),(1182,14832836817),(1183,113813010628689),(1187,62871780463815627174445190),(1190,10551947470165694996502),(1192,1058459725644046478),(1197,1058473471284658290),(1198,3383599),(1199,1585320401054597151),(1200,66527433523256),(1202,53330340937759),(1205,15436030049),(1206,30789479956497),(1207,4206335084793312657414),(1209,3481959),(1212,1058466873409683663),(1213,10470162465),(1215,409860003831472150),(1217,116562259992721),(1219,3547423),(1220,4021867631414115401768),(1222,11142297321521979711530),(1223,10551893420373096783894),(1224,792299458421976331781568421894),(1225,1441214006924009504),(1226,616566985978867816384903127154),(1228,86441775180671684450902047),(1229,4026982432),(1230,114363101986887),(1232,10551947470165694996494),(1233,1441214007192518703),(1235,11142315338119512449038),(1237,100610615795727),(1238,842271545871089778),(1239,1013423728900579470),(1240,1396182408629731366),(1241,136355885252793),(1242,175925887369248),(1245,15975096566455256473614),(1248,1040449725315334286),(1249,1013430877135569050),(1250,1044962122311065775),(1252,3514721),(1253,36573585126071830688751648),(1255,8892344074952009580701),(1256,9187564032779678744752),(1257,3449143),(1258,9187564044875917033643),(1260,120407060603014),(1261,1121528813467689120),(1262,3416379),(1264,707150362641645626),(1265,9187564045425672847533),(1267,11437526324480443850790),(1268,1085491219147604110),(1270,1013431426891784399),(1271,75264524637605818181296335),(1272,48384350666774),(1273,886437913989574825051809439842),(1274,3481903),(1277,6125540257300004097690147737665578),(1278,11437499272096421175334),(1282,8486511180284925698087),(1283,1058466873409265803),(1284,130868396936808676827742222),(1286,4464630027628313010231),(1288,1292581477405999126),(1289,481917599077490714),(1292,1085495067773632657),(1293,1058466323519627468),(1294,9150593984536427307062),(1296,213310893555784),(1297,120960977133715),(1298,33853797224876791600390188),(1300,986407080079843475),(1304,15201202598604197003296),(1305,9187564043226247192749),(1306,3416411),(1307,104576031409769848825667615),(1308,136904835915888),(1310,968388282987126926),(1312,8486322008206566809616),(1316,11806461172968749006865),(1318,4026925088),(1320,990912328639283339),(1321,12483526717),(1322,75264524642109967967109296),(1323,8633787858466026315806),(1325,9150638968851158327395),(1327,9187577559523358728417),(1328,132505111175335),(1330,132505983983792),(1331,72543814295617704243101838),(1332,517946396431958042),(1333,131957301846188),(1335,120410080493651),(1338,833263249520951440),(1339,8486484158686758821927),(1340,26391433527334),(1341,986406530055766216),(1342,3039543),(1344,409860003831472142),(1345,2914851306263915266079),(1347,17833685210871661313736710),(1348,1918659564040838266886),(1349,32340684347767820887670790),(1350,1196798353319429846262175928238086),(1351,11142315338119445266446),(1352,1630414672786972770),(1353,2176968032515577339926),(1354,819742001720664094),(1355,9150639005139001606187),(1358,1058470171138973835),(1359,132505379938511),(1360,129207784136843),(1363,127008760782983),(1364,355810211233259546),(1366,70730278001254769113022668),(1368,195612359892269427698423816207),(1369,8892321555856307388570),(1370,11585073225236054728730),(1372,1085494517682487497),(1375,8080637785666051260531),(1376,34457559077345613054541842),(1378,1085491220020134095),(1379,1058466323049865370),(1380,131951059410991),(1381,616566985831266862540575596744),(1383,409860005374984223),(1384,1058466322848489614),(1387,30239791243278),(1389,9187564043223831101620),(1397,118211594494102),(1398,120410617782426),(1401,123709622509772),(1403,1013424278790725789),(1405,136904298930380),(1407,66194370657973198062354454),(1408,1121523865061326963),(1409,123709890977992),(1410,1121520015696437393),(1413,75263639076759851607670918),(1414,428),(1415,8539191583507310222807736428888104),(1421,132506252378321),(1422,9187460449436949430387),(1423,16106528815),(1424,614088989948012807706455433376),(1425,123709823721632),(1426,23879015370789649801011222),(1429,119310837670039),(1431,8670956117324985540767),(1432,986407080079573106),(1434,1017933926604423282),(1435,1058466322915647686),(1437,6715263390866586460175),(1439,118209782145162),(1440,1121523315372531878),(1442,1950089428668399638),(1444,927767363909312538),(1445,10552375366564442275854),(1447,1121520016703504534),(1448,75264635367613152391233704),(1449,33853797224871843798065199),(1451,1085496168627806416),(1452,9187564043226246914162),(1453,73752592532275843088703636),(1454,12617969311018801094687),(1456,1121528813870252208),(1459,113650834045464184061886496),(1460,1121528812326428718),(1461,1540284404713701431),(1465,1040449725517127830),(1467,936862535235395729),(1468,26296202859679909463449626),(1469,1085497818096238760),(1471,911193692718559914615343013959),(1472,113813212414094),(1474,1085494518957400233),(1475,12987052816778052313120),(1477,136351656050720),(1478,75264635254998422695338130),(1482,12987052816778924843040),(1483,1058459725509836934),(1484,1121528812326477993),(1485,118761685926023),(1486,9187564045425673248975),(1488,1441214007192444960),(1489,517973337956999210),(1491,1067473522573025395),(1492,8486475169637500305608),(1493,8486466158589753508040),(1494,1053963273782313099),(1495,13577312604388260962351),(1497,1121520017039089872),(1498,981886975495888918),(1499,1067469673812541582),(1502,13208413754460270772294),(1503,1121523315976634537),(1505,1121523315976364201),(1506,1121520564311597170),(1508,71032952232058840738758770),(1509,8560329705974331457736),(1510,1040455772629491847),(1511,1121530463808970968),(1512,132506252353552),(1513,94904624852840169098043423),(1515,1121511768218574962),(1516,1585320400987488288),(1517,1058466873409683661),(1518,9187491979034468393074),(1519,72544220164525770350887084),(1522,11437373169657520209951),(1523,12214067223),(1524,8707921672962785788108),(1528,1121528814205984976),(1529,136351924568121),(1531,9150643533480191475826),(1533,8043708259925788049435),(1535,123623216985036756824997898),(1536,9187564043226247241842),(1537,67707889516604968001077280),(1539,12618036865563303231567),(1541,1013430326641533073),(1542,481918149437284378),(1547,1117024661197946937),(1548,9187564044875917402320),(1549,74962256262181963698995232),(1550,1121520566459342962),(1551,7600896314770914394139),(1553,1040449725516931207),(1554,9187564043225978830963),(1555,136355885293748),(1556,65894058065325255209631776),(1558,8265069173412978876431),(1559,1058470170803470504),(1560,1080993118353596618),(1564,12322934001327489499150),(1566,11585073224686030372890),(1567,8486322015906839584791),(1568,8670960626972531286130),(1569,1085495068377948360),(1570,30830486416546749686562822),(1571,10552235715936553009183),(1572,75264524642109967228846195),(1575,8855274878243026100282),(1579,4132561606655254822952),(1580,1121525514999603314),(1581,75264524660127114651353202),(1582,1085494518957662409),(1583,74962256293718162583183475),(1584,9187537018878160076914),(1586,8117553798412569755763),(1587,136903225057395),(1588,972895729294139506),(1589,1121515066753458290),(1590,8670983144970533838963),(1591,136350045511710),(1592,127558852821063),(1594,1058466873409249419),(1595,1085496717980950733),(1596,927827290380279867),(1597,15201202598604196995104),(1599,986406530055225478),(1600,1085496166949920910),(1601,1058472920589369458),(1602,74962256311735308865028210),(1604,8892371093253520957623),(1605,127008761258150),(1607,1040450275608019079),(1609,12765628834750780792858),(1610,1116979574979878942),(1611,990912325082046578),(1615,1085491220020125856),(1616,1085496168560730313),(1617,1666466566462398514),(1618,120960977158219),(1619,1010265461108056599134906605597),(1620,121510733349021),(1623,181974812164168),(1625,13651113095329265180691),(1626,8560329705972183711912),(1627,9187564043225643245683),(1628,1121520564580032626),(1629,1085496718383489169),(1630,12618090908207934595091),(1631,1085496717980852429),(1632,1121528812594897041),(1633,136903762043084),(1634,71032730754029767500349595),(1635,1121523315976560841),(1636,8634067138824910782578),(1637,8560329705974532849870),(1638,1121523865396904051),(1639,71032915275520298536501362),(1642,117276946601783268303298598),(1643,3800385095994014294027),(1644,11437373171306787553299),(1645,986407080079450226),(1646,9187564043226314375342),(1648,17531343052985563827470346),(1649,1121528813870227632),(1650,75264524660120517112094834),(1653,34759827421229969580310534),(1654,1612416766616059942),(1655,108208048433055081739894822),(1656,1017931727581429874),(1657,8634112156672665083962),(1658,797232803033186448),(1659,8634112154473641828406),(1660,544988887064903712),(1662,1017933924591100018),(1663,1085496168560664777),(1664,91277847448039477437923375),(1665,432),(1666,130306826453197),(1667,123159866687693),(1673,1085497818096500936),(1674,1044962122311327951),(1677,8302021239149329752179),(1680,8670987639222433071242),(1681,287),(1686,986399382491603098),(1688,12987016787981905813536),(1691,1040445877025063113),(1692,224857711607857),(1693,13208413748962376736809),(1695,10551929453568162258958),(1701,175925887426591),(1702,986406526230118514),(1704,134704738500723),(1705,1085496168627699915),(1707,104576326557677776622018591),(1708,8338910223695174844530),(1709,1950084479322415121),(1710,9187564044874642219212),(1712,1121520016166224029),(1713,113652751966364216383176756),(1716,86441553801713007995387935),(1718,86441553675605619815735313),(1719,544759813907237043329574289551),(1720,1040445326933483655),(1721,136350046027809),(1722,1040455772629557383),(1724,1044962121035997319),(1726,9187564043226247209074),(1729,56221839815635784063762582),(1730,9187537021625127215218),(1731,581901340000777810079152406642),(1732,1121530463137489065),(1733,71032730763038616022532234),(1736,5050916749743348250800121921994896),(1737,1121528813870399654),(1738,27808651550416138681237526),(1739,1121528812863561843),(1740,25840670990353),(1741,8302003217600840171634),(1742,8670987648570161209459),(1745,581898014790542441863391010931),(1747,12416589856),(1748,990912328974811250),(1749,1058473471284396146),(1753,108203325485551235583762470),(1754,16644489273),(1755,4169401056007138213937),(1756,72543814246066556087255072),(1758,517946396499173398),(1760,1842004685268148230),(1761,213308745850927),(1764,4243233054552609906714),(1765,1639371844329545772),(1766,222104838873135),(1767,1013428677307007133),(1768,121502545149984),(1771,121510598287392),(1772,32039412254177976394047494),(1773,120960977551507),(1774,9187564045425740357849),(1776,8117553800061971415155),(1777,28723388447),(1779,113259362132049),(1780,129207784546474),(1782,517963990832963606),(1791,936862532618035271),(1792,1121523865061097589),(1793,123709554925713),(1795,31737734264651877200789532),(1796,8302030246898272804978),(1799,1040450824827379878),(1800,9187564034978769084598),(1802,544988887400505376),(1804,98416425255046),(1807,1116992773615460380),(1808,57181517660198),(1810,767611684168065468537604784168),(1811,311),(1814,8523413684433464967302),(1815,1040455773166624934),(1816,1049465171377447046),(1819,46849454574777929994330126),(1822,9187564043224904753297),(1824,26296202859679909463449614),(1825,371),(1826,61479228978963046655519744161149763624),(1828,164378196393990),(1829,12618090913706902478903),(1830,1441218405239021600),(1831,1085496168627437740),(1832,8523413693231168536719),(1833,4026990640),(1839,1117012560865607769),(1840,1085495068646342832),(1841,4464621025927757226016),(1845,121510666248348),(1847,8855274856800871374880),(1848,123709286916241),(1850,1008923428546789520),(1853,13577348635934797389872),(1855,132503232192657),(1856,1121528814205984944),(1860,1085491220020134100),(1863,132505379938449),(1866,13355929156955920621615),(1868,1121523315976298665),(1871,91276150149420264703877134),(1874,1837532977048485940),(1875,1121524415823773900),(1879,1013423729169260689),(1882,837769590141607959),(1883,1117010367815032890),(1884,1117024664621293736),(1888,8597218685024632193230),(1889,8892344068353730928655),(1894,1013430323420307610),(1897,1013431426891849943),(1898,1121528814205788361),(1899,8670983144970063831185),(1902,1058466322848104590),(1907,136354877808745),(1908,8707921672960638042284),(1909,16322417233370934451429382),(1911,1080993118353195178),(1919,13872496542763753201720),(1923,12618117945200271351830),(1929,11437499272096421175318),(1930,136901614297260),(1932,8486430115490425069607),(1939,4543804506497413293108950467772560),(1945,32342123247850964247633937),(1948,9150620988537844391975),(1949,1085495067438088337),(1953,11437373169657520111647),(1954,6125438744705404038538038238920710),(1966,126454441230369),(1967,130304208887976),(1973,747805852612901954708832616486),(1974,1058470171944280203),(1975,6125540256393235927987932551790632),(1978,1058466322915647503),(1979,1040445877024596103),(1981,1058466873409659027),(1986,1751932692720738310),(1987,1121530463808970936),(1989,8744815151213861757070),(1991,5050916749138848424991060429242575),(1994,1085496717511073962),(2000,8486515704233438339277),(2001,1751930493697449994),(2002,792729752825061391),(2003,792729751214448679),(2005,1013430876934668495),(2007,1121528813467697312),(2010,1121528814205984849),(2013,1085491219214500000),(2014,11437526291494759424041),(2018,1121520016233693344),(2020,1121520016233332893),(2021,7504788693721075031186426613301288),(2023,1085491220019667089),(2024,1085491220019650705),(2027,8670987648569691291822),(2032,1639371844329496620),(2037,1010267275345448851108805279782),(2038,7261399777570449922909246547361830),(2039,86441553765684210439553055),(2040,1121520016166199441),(2041,1918682085888138297359),(2045,108202661326189092844003375),(2052,1121528812259319953),(2057,1121528813870317752),(2058,12027736552154121953286),(2064,986374640459923590),(2069,252556090431464459462022324230),(2071,1117005969499996217),(2072,111829881506892948957519927),(2073,108203104088588605979025455),(2076,7600896314764337471503),(2078,8855491099955487432747),(2079,10552519497145815138318),(2081,6862891436128740794384),(2083,1117005963795832910),(2084,1116994968679555130),(2085,16643792985),(2086,708163969013848120573620240416),(2092,119859249930267),(2100,128655343083563),(2103,8523368657783106977930),(2104,596757829619378413292138127536),(2105,8560329700476840362167),(2106,1040455771018895529),(2115,86871888756769),(2116,10604478497),(2123,1360149213027319846),(2129,1842005786659029032),(2131,1499182),(2136,1085496716705276043),(2138,1085481322938507406),(2142,9187491979034602627275),(2149,10604380193),(2171,72846304000435343800713398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dcc085882f1239 0xf3c25a8a9f0a16 0x56c03080f50ad6 0x36d416282c0879f) (w 0x136c19b907100ea 0x56c03080f5079e 0xefc0c9835f11c2 0x1b54529828e879f)) (q (w 0x247411e88ce87b7 0x8f60ad893711ee 0x24dc10b874d18f5 0xf761e783bf1206) (w 0x23841ee84db0479 0x64c1af83cf1206 0x49c4bf4193877e 0x80403a8a8e847b))) (q (q (w 0x24421afc63d0962 0x8040f641938326 0x1847178d150ad6 0xefe213833883db) (w 0x2c820c9c1cb0325 0x429a1e7c4df009a 0x235c46e84bb061e 0xa821eec8d111be)) (q (w 0x113c2ab440182b6 0xe0c3f6440b84b2 0x23c420ac3cb1176 0x1c7220cc40111da) (w 0x242c482841b9cbe 0xf7420c844f91ca 0xbe421b43dd8326 0x35c06583f90942)))) (q (q (q (w 0xcb446b88dd0af6 0x36e446888df117a 0x11767d1872a8833 0x9760c9825d1195) (w 0x56c58687eb04ed 0xf7420c815b07fa 0xb6c54642778326 0x48c54080d7010a)) (q (w 0xc0420183510762 0x23143aa891b122e 0x10640ad827711ce 0x64c22783dd0326) (w 0x68401a90a684ef 0x23741eec2a10b86 0x10660c983fd91a2 0x22ec3ff892d0561))) (q (q (w 0x1ea42f18c790796 0x2c346818a810e72 0x1004476815b0336 0xac613b81930832) (w 0x45478383190169 0xafc39c87df10d2 0x22f419688dd161a 0x9dc158832711be)) (q (w 0xef205ac9110326 0x240a13bc2dd0992 0x1d404189c1027e 0x234a09fc8bb0216) (w 0x1fb2158c56b00c2 0x23741e588bb17e6 0xf2c09f43198326 0x124c3118a8112fe))))) (q (q (q (q (w 0x9644fd413f82b6 0xd041be83b1064f 0x22ec4c98ba105a2 0x340c1e587a90ef6) (w 0xd061a484930c46 0x24da0f7c1ef0f01 0x2d418c89310682 0x9741a0c9110326)) (q (w 0xcb435188d684bb 0x15ac18a83bd91be 0x124c311823100c2 0x8c612e8341016a) (w 0x253218ac2b10779 0x20ec4c389a10586 0xb0e180872b1f96 0x2de41a8838b0581))) (q (q (w 0xec41d782c306e2 0x56c31182dd049a 0x294351424d8602 0x24144618e6306ea) (w 0x64c118890f1216 0xfca052c341016a 0x23340ad83011b6a 0x103c0e1423191be)) (q (w 0x16ec0f741c380c2 0x49c03d8d950daa 0x110c1f8890309fa 0x27475784b1066e) (w 0x22ec15f886909ba 0x8c445e832d10a6 0x2d41a080a504ba 0x240c6b488ce80f7)))) (q (q (q (w 0x2a044c38075066e 0x2d403d81ef9a06 0x242a03dc0a50682 0xfc45064231857e) (w 0x27419b89af1206 0x214c45d823110de 0x243c48588c306ea 0xd04052807b11aa)) (q (w 0x18a03dc193016a 0x6a421180150ade 0x261c3c687051bda 0x1fac1dd84731a06) (w 0x5609784fd161a 0x25fa031c1cb00f5 0x110448582a108a6 0x1ee0c988ed11ba))) (q (q (w 0x29625d83630d55 0x2d6478840111bd 0x17fc4c387cd07cd 0xa846818b0d0e3a) (w 0x6a620088d70976 0x3dbc3d7840b1001 0xdf41c083b103ee 0x1fb442b82d10106)) (q (w 0x340c40f88bb0ef6 0x2fec4738a810796 0x66c05a81a911a2 0x239205ac3490c46) (w 0x2d605a89050836 0x12842bd8325086d 0x1c7406580d707f2 0xcb446b88bd11be)))))) (q (q (q (q (q (w 0x233419982fc8197 0xbb451b805e8353 0x240c027856509ee 0x14b40d48b8719f2) (w 0x1c7440f8d310ad6 0x2a04045815b0976 0xdfc3fa897f0216 0x75a02fcb0d0fd6)) (q (w 0x10bc7d183b1075e 0x17c3aa88c507f2 0x32c540897f010a 0x64c031807b016a) (w 0x23ac226809080bf 0xccc08e8ac10fd6 0x207c58682bf0022 0x15ec4688a8112fe))) (q (q (w 0x40bc73186a30b02 0x23c447388bf0496 0x2d40cd805f17f6 0x17e0c9806300f6) (w 0x159c3f783f10b4d 0x15ec481810b0766 0xfe43e6856b0b02 0x1c7473185ff1526)) (q (w 0x1bbc1ba88d5161a 0x239448789051186 0x1ec0c980b500be 0xa840ad88e080bf) (w 0x642048c91111e6 0x1cb42508e250246 0x111c16b82db0aae 0x236c06b8e4d10a6)))) (q (q (q (w 0x1ea446f88bd065a 0x340c4c381590f22 0x32e08a88c8816b 0x1cc43ea82290a09) (w 0x28dc64985570a52 0x25fc04580cb088e 0x56405a815b1502 0x2c343f58d03130e)) (q (w 0x13404889111852 0x188c0cd807b00be 0x15d4030405f80c6 0x1d6c3df82ae80f7) (w 0x20c26084c50b7a 0xd4187864b0112 0x235c15883cb1176 0x2d6333849311be))) (q (q (w 0x1c8c40f88230e41 0xb4448d86a713f6 0x215c1d887ed0652 0xdfc4158d030ef6) (w 0x32c1c08a888197 0x42c0278903023e 0xca41d880890106 0x1fb442b8a8112fe)) (q (w 0x2d40ad83cb1176 0x19b205ac3490c46 0x1ccc34f86170502 0x1ed419585e30ebe) (w 0x1ea4422881b1442 0xe0426084c50b7a 0x340c1bf80c106fa 0x236c35185d70c96))))) (q (q (q (q (w 0x188c46f88d70562 0xec41d780008197 0x2f4c1688a7901a6 0x22ec54b85e31326) (w 0xf2c3d4877b0e76 0xd2431189291a06 0x240c08f8a888003 0xec403a810b1382)) (q (w 0x20c4bf837d0702 0x215c168871b0112 0x41e588bb0fda 0x64c49880b50196) (w 0xe72000c05f00c6 0x1d419b8903023e 0x25fc1be83810762 0x1fb442b82d10e36))) (q (q (w 0xc6449b83cb1176 0x17c0c980011262 0x4dc26740019222 0x1604e80051382) (w 0x64c05ac31511b9 0x18c026800100be 0x4de0c989308197 0x25fa0d4c0011b69)) (q (w 0x18c00088cd0666 0x287435141d78196 0x211c0a14231918a 0x8043a882f51b56) (w 0xccc4568d6916f2 0x240c0ad861b0462 0x4dc0eb807b0352 0x64c026861b0196)))) (q (q (q (w 0x1ee000805f00c6 0x155c481872d17c9 0x3abc04e8443066e 0x1e4416b82db10d2) (w 0x35c1fc82bf1176 0x237442983151a06 0x64c46f88bd065a 0x32e000805f00c6)) (q (w 0x299c08580a70d9d 0x103c2b580050262 0x245c497819b00c2 0x29e18888bb1196) (w 0x29c48188fd0d11 0x18c0c98917182e 0x56c03d800100be 0x49c14840638196))) (q (q (w 0x2a044bf80750216 0xafc43840a7919a 0x1fb435188bb000a 0x184207856b1b6a) (w 0x428c2d640058336 0x16f4262811f0f6a 0x153467c897f103e 0x1d541be83811192)) (q (w 0x8c2098c15b06ea 0x144818131047a 0x402f8063014e 0x233a002c0cb00f6) (w 0x7bc002406386ea 0x16000805f0196 0x23d4437809d1381 0x2a4c15f88bb0216))))))) (q (q (q (q (q (q (w 0x242c461837510a6 0x400288d5121e 0x60e5819300be 0x55c0a9831d0031) (w 0x1dec21c8b0d0f9a 0x2aa416382cb1a06 0x1fd44798b870866 0x1dec3d486f906fe)) (q (w 0x23c47940059a06 0x64002891c8033 0xf2c45d83a9000b 0x30441b88e1126e) (w 0x199c000859d0c46 0x35c467405f8d3a 0x29e724826080f7 0x175c4c387cd0635))) (q (q (w 0x3892065cd03161a 0x4c63b486c514fa 0x15ac6478c7f0ac9 0x1cbc01e81570f6e) (w 0x42c08e81230262 0xb64720849d1206 0x21ec180837505aa 0x24dc0008623119e)) (q (w 0x199c02f88e11716 0x4de479819b071e 0x120a1cd9910f1 0x1655480c1106e) (w 0x247409b814302ee 0x42ce862311c2 0x34b209bc69d0cce 0x30f20a1cc75060e)))) (q (q (q (w 0x50c0a482c11f4a 0x240c44985511952 0x2f9417982010216 0x1e1c3c989b11e26) (w 0xdd418083e30f3e 0x2e1c82583388287 0x1e3c3c389c9108a 0xebc16f822d13fa)) (q (w 0x2dc34e86230762 0x1cbc098417786ea 0xe6c00b822d04fe 0x1e1c3c989b11e26) (w 0x54c0bb8e4d0f3e 0xc04333862302ae 0x214053413186ea 0x1ce44ee81a5187a))) (q (q (w 0x8b44fe878f0f12 0xebc08e812305be 0x4c420183510762 0x2dc34e86670286) (w 0xdd418088bb05ca 0x199c2ce8005119e 0x17c09b88e1126e 0x23cc31180010d3a)) (q (w 0x20ac052405f923a 0x411c1c186a2814b 0x32ca05bc8f111da 0x1ed42d280e30dbe) (w 0x1cac3998f850e46 0x22404183b1106e 0xdf41c084c1098a 0xc3c01a88570182))))) (q (q (q (q (w 0x12ec18741318fda 0x22ec49b8005026f 0x9d20a1c6230796 0x233c1fc8301075e) (w 0x1e4416b82db00c6 0x12ec1878d0300f6 0x188c0a189371262 0x17c00086670b3a)) (q (w 0x18e02f80b711c2 0x9d205bc3dd122d 0x50e1d883af05b6 0xc044298e4d1506) (w 0x1e4405b88c50eaa 0x239c1bf8d030f3e 0x238403189171236 0x30e202fc62300be))) (q (q (w 0x1a0c4dd84430f9e 0x3e1447f406385a2 0x49416582c700aa 0x23c0cc8aa90e36) (w 0xf2c45d80558ae6 0x1a744708623126e 0x17c000813b1206 0x5de2b98198816f)) (q (w 0x240c05b8229126e 0x2de02f80010276 0x23c49784bb00c5 0x15cc38e805480c7) (w 0x2fda09dc90300ab 0x4ec30d851519e2 0x188c1e588bb00c6 0x238402f861b0002)))) (q (q (q (w 0xb6c5584063816e 0x4ee541843905ae 0x2963cf812b0149 0x5dc466813b125d) (w 0x18c07989030452 0x17c30d8001016e 0xd202fc91d11c2 0x17c4794063811e)) (q (w 0x5241e5836e80bf 0x117c6548d2d05a6 0x2dc6e88178816f 0x66c09c89030ae6) (w 0x247422f8ab9007e 0x2de02f8001126e 0x4ae03a84b51c6d 0x224440c8da32041))) (q (q (w 0xb4401a81df00ea 0x237c01f845f1176 0x246c49783cb02ef 0x64e05b805f0002) (w 0xd41878075127d 0x4ac6d1419991ba 0x1c6c25a8f748257 0x66449882d1061e)) (q (w 0xf2c45d819308be 0x64e000805f016e 0x20646d190211111 0xd442b80750766) (w 0x22ec0c988d7122e 0xfc22f80b70796 0x311a05bc00100be 0x49c0b087f70ea2)))))) (q (q (q (q (q (w 0xac445e81391206 0x5245bc419388be 0x233c696830106ea 0x272c467419994a6) (w 0x14c2dd81998332 0x2ae409c89031ae2 0x4ac2db41a988be 0x15cc2dd82d300a6)) (q (w 0x6a409c89030332 0x117c55c80b70326 0x247449b805f0002 0x1d427b82488257) (w 0x32a40b58ad10b72 0x240c09381c71122 0x2c02985bb063e 0x24bc18081771ae2))) (q (q (w 0x117c46f88cd1236 0x49c0b04177807e 0xc7c70a890282c3 0xc420c9c45f0b76) (w 0x12d46b888bb061e 0x117c0c982d300a6 0x2dc0958177123a 0x2a05bc00100be)) (q (w 0x186c7eb8bcd0376 0x402f803f016e 0x2bcc514906e80bf 0xa3a05bc45908ca) (w 0x159c0a5810b0706 0x3b4c204889314a6 0x4ae0008b030b9a 0x4ac2db81490751)))) (q (q (q (w 0x402f893711c2 0x2de000805f016e 0xe22095c1170c9d 0x13b443582cf0706) (w 0x22ea0bbc19b1d86 0x64e48183cb0256 0x2a4a05bc8f3016e 0x23844678db5022a)) (q (w 0x2a4a05bc0b70333 0x2fda0d4c12706ea 0x186c2e48c310506 0x143c21582fa8377) (w 0xcea0ebc61b166a 0x27b469b41ef9572 0x7bc0e4423d9606 0x3dec0e18d1b1436))) (q (q (w 0x35e44bc800d05a6 0x117c11e80530442 0xcb409387e68393 0x1d40e482c1119e) (w 0x22dc2598c851176 0x104c0a484db1ae2 0x14c2db84d509ba 0x70c481823d05a6)) (q (w 0x402f80b708be 0x23c5a5405f8396 0x1ce41e588bb11e6 0x233a05bc19b161a) (w 0x1cec70f814b156a 0x23845298d0307f2 0x24720e4c0b70387 0xdfc3fa8937172a))))) (q (q (q (q (w 0x17c3108c5d1206 0x24c4698891c83df 0x7bc1bf87f511e6 0x16ec00081c91952) (w 0x7240e9891c8393 0x16d422d8a7a8393 0x8520f7c00b02de 0x269c11680170322)) (q (w 0x193c547815702a6 0x188c00282a1011e 0x23cc681877b0692 0x1a742ce8937214e) (w 0xbca002c00111c2 0x237c46688910602 0x32e25e80ca802f 0xc720c8c30b119d))) (q (q (w 0x2aa4219815702a6 0x644047864f151e 0x1fd43cf8b870196 0x1dec2a989d306fe) (w 0x238448e807b1a06 0x188c479892b126e 0x97602f80050d3a 0x15467c84bd0321)) (q (w 0x154c4e9837f0f3e 0x23cc49b88e1123a 0x1a74002825d1206 0x257415540058c46) (w 0x2a5c04782d1014a 0x23c446f891b125e 0x4dc46e41919176 0x2a3a09bc8d111ae)))) (q (q (q (w 0x54c1688927063a 0x2e1c38d843302ae 0x188c04782a10c9e 0xdfc3fa8d030ef6) (w 0x97409888ec84bb 0x245c61680348263 0x22ec0c881370262 0x17c311819b0796)) (q (w 0x10240f74131800a 0x1ecc2b285670a2e 0x15ac08581271206 0x64460d80170276) (w 0x23c446f88cd125e 0x340c39d86210c46 0x3e145548e24802f 0x48c116872b0eca))) (q (q (w 0x2a4c4fe83b1075e 0x305c05480d71c9a 0xdfc3cf88ed1196 0x169a09bc55313a6) (w 0x1fba0c8c47b16fe 0x14b40c881c302fe 0x16745c38d310e3a 0x20ac3fa86210002)) (q (w 0x4dc58687cd06fe 0x50a0bfc62300be 0x92c4b283e30602 0x1e7c0bf902f117e) (w 0x4dc2a989d306fe 0x50c726417f8c46 0x1d5442980d70602 0x238409b817f118a)))))))) (q (q (q (q (q (q (q (w 0x154c3cf89d3002e 0x188c002813106fe 0x160e4805f0002 0x5e3aa81271b79) (w 0x160cd884b0009 0x20047a287690429 0x11b400541318112 0x293209bcd75007e)) (q (w 0x1702098c71b0262 0xe041be81312056 0x381c028413184b2 0x13e40988477109e) (w 0x32f44f881a7024a 0xf2c45d835f07e2 0x33e45ca84b51256 0x1ea42ce86230ae6))) (q (q (w 0x21143fa8d030ef6 0xd2458687df06fe 0x4dc481893711c2 0x402f8621000a) (w 0x1b845124137923a 0x39342518961050a 0x22f419685d701ae 0x50e31188d70562)) (q (w 0x5fe467837503d9 0x154c2b98161119d 0x646310817f1206 0x240c0c880171189) (w 0x1ea409b814302fe 0x188434e89371a06 0x69a00bc00500be 0x12c43f783f109f2)))) (q (q (q (w 0x15cc35684b5098a 0xdfc3fa8cf9172a 0x36dc0ef8b0d0fbe 0x33e42ce88070a4a) (w 0x27401a88ba8287 0xdf4433814300ea 0x584465823104ee 0x2761bf85530ae6)) (q (w 0x23143aa830117c9 0x4dc05a8937013a 0x317c481855313a6 0x17c3108001002e) (w 0x160cd884b000a 0xfc28a8b3f16e5 0xecc0ee8036802f 0x2761bf879f0296))) (q (q (w 0x2d664b8bad0015 0x42c2b58163131d 0x173c2e88aeb041e 0x308c05a85bb1952) (w 0xe0c1fc41378a2a 0x58649b8a530287 0x1fd42dd904704cd 0x4dc4ec837f012a)) (q (w 0x17c0b083cb1176 0x1400085151846 0x1544794137923a 0x238431183cb1176) (w 0x247449b81371206 0x4de25d893080ab 0x1e520b0c08f02ba 0x212c02a416385a2))))) (q (q (q (q (w 0x204c4b040558336 0x23cc5c3856b02ff 0x42c1d789c91662 0x2a4c4b28de3050a) (w 0x646467837500f6 0x6420e1c1230345 0x23ca0e4c69d0c46 0x15cc02a862300b2)) (q (w 0x72402cc9371206 0x24dc002800111c2 0x240a0e4c69d00aa 0x72448e41dd9a9a) (w 0x2a4c2b5806a8393 0x233c0c883750d46 0x16473188ce80d7 0x188c470806b1206))) (q (q (w 0x15449b80050002 0x1cbc30881d880b3 0x206c1d781f701e6 0xb6c091811d1206) (w 0x6a406083f905ae 0x1d5448b8a830276 0x245446b88e7118a 0x17c00081c900b2)) (q (w 0x72c02a8937000a 0x16940a48afe80ab 0x22ec098892a80b3 0x1dec1a486230796) (w 0x14c4703406b9a06 0x1ac2518961006e 0x11dc02c811f024a 0xdfc67c864b0f3e)))) (q (q (q (w 0x17c47085730b3a 0x247400080171206 0x212c002893700aa 0x42c36840178336) (w 0x14542b5837516e6 0x16201bc061119e 0xdc4818573113a 0x24dc00080050336)) (q (w 0x43da035c01700aa 0x240a098c40509ae 0x235c46280370352 0x24dc00b805500d6) (w 0x160e58001000a 0x400285cd016d 0x3a242708aac802f 0x181c5b340378c12))) (q (q (w 0x1e7c64f80370ad6 0x429a01bc37f108a 0x5dc45d40559d86 0x10e42a783cb0786) (w 0x15ac30484b500aa 0x15658687cd0336 0x18fc02a838312c1 0x5c01b89031796)) (q (w 0x1431089371942 0xd200bc00100be 0xde0cd88dd2072 0x68c375892d0ffd) (w 0x15658687390336 0x640d28b1f0df1 0x5c1e588bb006e 0x340c3cf87390ef6)))))) (q (q (q (q (q (w 0x83a00bc37f161a 0x1ae2e485cb1da6 0x149c31989b306d1 0x2d40a28b3f0626) (w 0x1ac6648095175a 0x3a22035c5151846 0x32842888b030b32 0x1c6a035c19b00d6)) (q (w 0x22ec01b8019163e 0x1402f806b0796 0x11aa00bc001002e 0x182c7668de102de) (w 0x66c84485cd0c1a 0x6fc002805f0002 0x21ea035c017004e 0x73c0df860d1ce2))) (q (q (w 0x1ac84485cd1992 0x66c0008005002e 0x15ac518401780be 0x2b1426d837f126e) (w 0x5c02f8ca11606 0x21ea035c001000a 0x2d6681877b03a2 0x294c05a84dd1815)) (q (w 0x4498800510ae 0x17c00b83cb1176 0x4ea000c1cb00d6 0x40cc4005822a) (w 0x5e1ba89368003 0x309a000c1cb0001 0x13dc33286d703f6 0x383c22b8b5d0c76)))) (q (q (q (w 0x274c17a8f430402 0x2c342a984a10fbe 0x3762035c56b024e 0x4bc6ab811f08e6) (w 0xc9c48f40b58022 0x1b6000806c816f 0xe4c3368fe10465 0x1ccc41388410a56)) (q (w 0x154c41c83af0762 0x8d411680dc823f 0x184c1fc842f023e 0x44022872e823f) (w 0xe4c2d281a50466 0x21042958305072a 0xebc1d8873303ee 0x154c41c8b0d0e72))) (q (q (w 0x1cbc03b81a4825f 0x1e4089810d1322 0x1e60fb872b05be 0x51643d856b1c05) (w 0x5be32382d912c2 0x1e46cc833510f5 0xe0c21782c502de 0x1a7452983af0762)) (q (w 0x1ce41bf879f11c2 0x44928143161a 0x11e203cc93700da 0xf4c73d86ab0512) (w 0x5be320837d0702 0x5120bbce0310f5 0x294c0b7814f057e 0x24c4492837f1056))))) (q (q (q (q (w 0x24dc03681430cce 0x132a0a1c0790002 0x10841088aa903a2 0x1f443b38f850d0e) (w 0x1d643958e7b0d56 0xdd41c083d30e66 0x340c3bd837f1056 0xebc00d892b1262)) (q (w 0x1a920a2c8e10762 0x1ed20c8c4710d0e 0x3bfc69c852f0846 0xebc0a2842f029e) (w 0x36cc470837f108a 0x24944958613177a 0x51649885531092 0xdf41c082d71dd5))) (q (q (w 0xfe45268e4d10ae 0x2ef400d8191028a 0x50c49586131b66 0x206c49289311dce) (w 0x3043cf882b1092 0x17d4000837f0aa6 0x6e03c893700da 0x12c2036c5cd00a5)) (q (w 0x166c3254079953e 0x50e2fa80950b76 0xfd41e586710999 0x13dc3e88c07034e) (w 0x49c2da8bff119e 0x2bfc2dd84770342 0x240c47b8cf9172a 0x1fd40a485f50286)))) (q (q (q (w 0x2c343ef873906fe 0x240a0a1c9250d3a 0x16d404a84f70d86 0x50c04ac91d0b9a) (w 0x1f7c0ab814b1126 0x5244708937161a 0x50e000801b20b2 0x24942fa859b10b5)) (q (w 0x50c44980951262 0x52c49b8b0d0fbe 0x6c000905911c2 0x49c0ee40958292) (w 0x28f41f741438216 0xb5c54641459306 0x52e541808505b6 0x24720a7c2ef1205))) (q (q (w 0x24c20c8c0db12d6 0x6c49b8191082a 0x2542d28be70002 0x145404c800a8323) (w 0x240a0ccccfd007e 0x6485341a7822e 0x26407c800a8353 0x69c01f85151a9a)) (q (w 0x42c0d280750352 0x458685a50e72 0x60c880950036 0x2540008be70b49) (w 0x15ac2dd8c408003 0x27a200dc8551a62 0x25626d8c811086 0x34fc0a480751db9))))))) (q (q (q (q (q (q (w 0x2bac6c340998f3a 0x72c00040f98a2a 0x64613c88ba8003 0x330c0cf8a752025) (w 0xa545b08bf10d1e 0x21ec82c87b6833f 0x69e2b5891d11e6 0x6a63298e751602)) (q (w 0x16cc6a883451e4d 0xeb452987111f0e 0x1a3c2178a4d06d6 0xa545b08bf1058a) (w 0x4329819b0352 0x7fc66180ce8393 0xa545f884350d1e 0x22ec82c8b48819f))) (q (q (w 0x65a0e8cb6105ca 0x2b6c0a48297018e 0xcfc2a285a508fe 0x15948098bcf0216) (w 0x2c3439c858b196e 0x463386bd1d1e 0x65e27e8910818f 0x31c48181171769)) (q (w 0x72600081c903a2 0x2d8480982e114e9 0x194c30187c110be 0x298415b82ea83a3) (w 0x6a40ecc29516c2 0x40e486211b26 0x23cc04780e68353 0xfc45b082e51176)))) (q (q (q (w 0x18840d486530c6a 0x312406380010392 0x40e486210352 0x2fa45df8b7a818f) (w 0x24d430d80571906 0x6a6062860481cf 0x6a20e4c6cd1b05 0x21ea0eec001034e)) (q (w 0x1d343e28901088a 0xb841f188bb0f3e 0xdac0cd85d3058a 0x27245ec41dfa026) (w 0xdac16283e30f4e 0x49c5da41eda026 0x13c4224835d119e 0x77c48181ed19c6))) (q (q (w 0x77425a81412026 0x406380e70336 0xe141e84141834e 0x2d8421a82e503fe) (w 0x4063819b052a 0xcc445d41a78282 0x369c4ca83490796 0x69c74786e70e16)) (q (w 0x194c06380e70282 0x31e31180010336 0x39e54080110295 0x171a0a0c08b0295) (w 0xf8a0d3c7f10866 0x1d3405241dd85b6 0xf2c45d82d11fde 0x24c448886230dea))))) (q (q (q (q (w 0x29648e88f311c2 0x233c82c80e70b49 0x24c447988e11222 0x2960638001014a) (w 0x772063cc4f11a1 0x22c0e140e786e2 0xc342ad83688387 0x32ec0ff870717ae)) (q (w 0x89c12f8cc302ca 0x379c1e58cc10142 0x1a32050c65f096a 0x1ae435d868f0cba) (w 0x4b609685c482cb 0x3e9a0b2ce8f02c9 0x2a0c61e834f058a 0x23cc45d83010546))) (q (q (w 0x56c03a8b49119e 0x1cec2a989d31502 0x199c47089111a06 0xb940b2415b8122) (w 0x197c065886902cb 0x1940ba41dd91a2 0x774481812709fe 0x1fac40781590386)) (q (w 0x2c343fa87390fbe 0x235446888bd06fe 0x594065887a80cb 0x266446741758cbe) (w 0x77447a810083bb 0x5d44818b0d0e72 0x40421488e48203 0x2940cd83d100ca)))) (q (q (q (w 0x1960ad80010122 0x233c052c14b1261 0x23cc4bf8a810022 0x52c2c1410191c2) (w 0x15ac3e6810b11ea 0x175c586813b0246 0x1bbc47288c31216 0x24403288e10202)) (q (w 0x6b40ac803280cb 0x1fac49588cf11e6 0x66c586897f0e72 0x244032891111c2) (w 0xce0cd80911806 0x19635e85911849 0x16dc65b84591985 0x354a048c0650b6a))) (q (q (w 0x15640ae85b1096a 0x1592080c65319ba 0x338c1d38cc3053a 0x2714032810082b3) (w 0x40632986210c6a 0x24f40ae86cb179d 0x194c5ab84b50c06 0x1b2c25a815c82b7)) (q (w 0x41ca0bacbcf0352 0x1dd44af83f10ad6 0x67a0d6c7cf0ffa 0x261c0d684b5019e) (w 0x52445d808f034a 0x33e32980910796 0x271445d808f0201 0x33e32980cf0c42)))))) (q (q (q (q (q (w 0xb141da89e31e29 0xf2c45d808f0e36 0xcc0678c490c42 0x33e479800111c2) (w 0x20ca080cc310b6d 0x23c16886ab1376 0x28e425d90a7033f 0x32ba0d6c0010c7e)) (q (w 0x108c23984510a5a 0x1dd41e0895f068e 0x2c3e787fd007a 0xb441a685171376) (w 0x24c41e588bb011e 0x16740d68133026e 0xf60198667019e 0x67a099c0cf1261))) (q (q (w 0xf2c45d81330976 0x31c43ba41338c7e 0x12ec16889bb0f9e 0x271445d808f1262) (w 0x33c01e81330c42 0x57201ec8f30326 0x1a340478d051f6a 0x14541e58c891176)) (q (w 0xfac2c8820e819f 0x26ac1a6413387d2 0x428a80cf1262 0xfbc2878932819f) (w 0x2c11086a11916 0x30bc22c84651906 0x186c5e18cfd178a 0xfbc6838174826f)))) (q (q (q (w 0x23c0ad8cc91796 0x4dc32983cb1176 0x33fc0ba8cdc82b7 0xf2c45d808f02b6) (w 0xd44984137826e 0x4dc1e588bb011e 0xcc01e80cf0002 0x162c5d4403d91e6)) (q (w 0x16446cb40cf8a12 0xb144268ab2826f 0x23c554871b0292 0x33c1f783cb1176) (w 0xf44708001026e 0x1784325415b8066 0x16ec652835682eb 0x2ffc0bac175124a))) (q (q (w 0x2aa4219814902ae 0x1ce41e588bb011e 0x23840ad8903161a 0x26420adc03d0066) (w 0x1c6c16582c70226 0x22ec0478aa90c9e 0xff41bf879f0796 0x45c21c411382b6)) (q (w 0x44e08988f2822f 0x2c2c59283f11271 0x2bb4221810b026a 0x14540cd85b91a9a) (w 0xbd483483a0826b 0x1454050861d0db6 0x6943a789dd02c2 0x4b40ae81350292))))) (q (q (q (q (w 0x286470808f0a2a 0x5240928dc102e9 0x240c554864f0866 0x22ec04788e10142) (w 0x44c01e80010796 0xf648e88f30066 0xf1c0ac836b03a9 0x32c43d82e5076a)) (q (w 0x66c1e888cf11e6 0x732050c8e10002 0x199c0938a83131e 0x312431088cf11e6) (w 0x340c39c89d30e76 0x2844818b0d0aa6 0x3b02050c00111c2 0x329a089c7110ee6))) (q (q (w 0x6cc3988ceb096e 0x15c465e8705010a 0x49c69f879d0386 0x234445e804907ee) (w 0xdfc3fa819b11b2 0x12658687df0e72 0x2f940a9822f0425 0xc04093879d0222)) (q (w 0x154c4e98b0d0e72 0x338413f8a4c810b 0x37422582070d2e 0x18fc1908ba30cd6) (w 0x330435d81ff0d0a 0xa7c1728b99043e 0x9bc40840dd9d1e 0x1ddc135864f0596)))) (q (q (q (w 0x37445d90390416 0x31dc43488db19e6 0x234445e83ef0196 0x1a7437a819b11b2) (w 0x33c30f85531092 0x47c12a875c81bb 0x21244928ba30c26 0x1a1449585531072)) (q (w 0x233c43d82e5043e 0x1a7437a83ef18ee 0x1ddc49241118c3e 0x23c467892b04b2) (w 0x37406581111176 0x4dc06783ef18ee 0x233a065c8f30c3e 0x240c02488f3010a))) (q (q (w 0x284060881b0196 0x12601e80330002 0xdfc415843b1499 0x52c6e081a48143) (w 0x32e58687390386 0x69a067ccd513f9 0x34c40a580cb0a5a 0x2741bf87f50e3a)) (q (w 0x32e58687390386 0x15045118a510015 0x14243ec85651736 0x3747538b0081bb) (w 0x44601e88ce81bb 0x167447080cb1261 0x23cc01980490222 0x21604288e08093))))))))) (q (q (q (q (q (q (q (q (w 0x34146d48e3d1b21 0x194c387807107a2 0x3cc30d81330a2a 0x179c2dd817080e3) (w 0x2bb40a489e101e2 0x18bc1ad86e7041e 0x2cc466d89390216 0x32e07985150b3a)) (q (w 0x2bb408a8149105d 0x31c065856b1986 0xd32065c8cf0a2a 0x1ce40e189310296) (w 0x32c4798515161a 0xcc0cd88cf00e2 0x1c60008049007a 0xb944778bc91329))) (q (q (w 0x1fc21c40cb8ca6 0x62a03fc8bf01de 0x404c170836b13aa 0x49c02c8d030ad6) (w 0x32c0e8807f0c36 0xcc01e819b07a2 0x1c448180010092 0x22c05288e080b3)) (q (w 0x233c47981270872 0xf4038890300b2 0x1c6274886880b3 0x1fe28a8bdd012d) (w 0x15942b385091161 0x25e04088de8117 0x1b6a052c2010abd 0x25e2006c00d1c32)))) (q (q (q (w 0x1cc35e8a1b196e 0x32e22f81391572 0x3be3068b2309e5 0xfba078c19d1d3d) (w 0x44630d81d718ee 0x49616682c9150d 0x29a096c1150b49 0x29a408e80430502)) (q (w 0xd52053c01110b2 0x2632099c64f1e32 0x23a44768399024a 0x1d40448edd0266) (w 0x55c0a184390c9e 0x1dec2a989d30292 0x692092c12d1a06 0x1ce407083250612))) (q (q (w 0x2c345098c0d0b4a 0x13dc2dd8248826b 0x117c56380750b6e 0x197468941399dba) (w 0x47429183fe8287 0x2a2a0a5c1270246 0xd54044830305f2 0x55e2a989d30872)) (q (w 0x2241aa832306a5 0x1dba0acc0410416 0x1f8c023827f0e5e 0x47409181a10eee) (w 0x6340ac81a2808f 0x240a0acc9870f22 0x3e6085822901f2 0x23420adc9cf1fa1))))) (q (q (q (q (w 0x57646c88d504da 0x21a204bc20b012d 0x58646c88d1097e 0x169460f82412085) (w 0x5c658687390336 0x12ec69883f70b51 0x2afa0bac5710ada 0x62e004817308ca)) (q (w 0x64e28b8a230ac9 0x25bc09481030e09 0xfdc7fd8cd719b2 0x340c3c886670416) (w 0x1b22081c5531092 0x392c488419f8c2a 0x57608d815c834f 0x12346c385cd1b35))) (q (q (w 0xfc85e8178835b 0x136c0398fc482f3 0x182432e8b5680e7 0x6ce26d89ef1596) (w 0x240c75b810911bd 0x70e14f82228213 0x2aa0e6c2651175 0xa7c13940ab853e)) (q (w 0x75614f82ea83a3 0x22ea0eec29f07a1 0xacc45d41df857a 0x7be14f894683db) (w 0x316a103c67f1175 0xa7c65a420f853e 0x84e14f8cc48423 0x38b210ac29f1a41)))) (q (q (q (w 0xa7c2544221853e 0x89e75788ba8447 0x3ba2114ced71175 0x361445d422f853e) (w 0x92615a88ba8463 0x22ea125c29f1fad 0xa7c45742559eda 0x97e74c88ba84bb)) (q (w 0x22ea130c7b31175 0xa7c67a426591de 0x9b654e88ba84cf 0x167a137c29f0d15) (w 0xa7c6c54273853e 0x9e614f85ec84ef 0x22ea13fc4111175 0x2f3445d428385c2))) (q (q (w 0xa3e14f84e48513 0x5f20e4c29f0391 0x35c445d417d853e 0x5960b288ba8523) (w 0x38c214bc0271205 0x4c2011c0d50046 0x40c430d40d599fe 0x90c23441318c22)) (q (w 0x292110c2150442 0x12ac1cd40a587e2 0xa7e00088aa8487 0x236446b90490e2d) (w 0xd2419688df11ba 0xa8e19e829e8543 0x1dec12882c90551 0x82c3208d030072)))))) (q (q (q (q (q (w 0x6c0ba89028073 0x5d642989308037 0x27f401c42a98546 0x7944898917140a) (w 0xd246818791067a 0xa841ba82970cce 0xe649b829f0552 0xfc440186190f31)) (q (w 0xebc258873313fa 0xb1c16587911092 0x154c1fc84df0136 0x82c43d80d71a06) (w 0xdd4470892512da 0xe414f86670546 0xa8601688d28073 0x26c44818129150d))) (q (q (w 0x335c105802d06a6 0x294c479892510f6 0xfe416382cb0f22 0xa8c4b680d71a06) (w 0xe41ba829f11c2 0x6f403a87768073 0x95e12b81490732 0xe648e81e50071)) (q (w 0x42c09482cb04ad 0x1e441a98e53069e 0xe449b42579a06 0xaa6283834e8073) (w 0x3f3a157c8530545 0x294c0f5887b139e 0x25b406b83f9058a 0xa8c157893106ea)))) (q (q (q (w 0xdea01cc29f0072 0xa5c157cd030f22 0x24dc49282a30072 0xac605381a48073) (w 0x1c443868ca31d81 0x33640948f448567 0xad61c9820b06aa 0xa0413180e11c91)) (q (w 0xd3c1a980430022 0x82c3f1898d13fa 0xebc1018fca8087 0x236418083b113fa) (w 0xade16889a30086 0x268a15ec20b1c41 0x2262021c2d10086 0x163c15942c1867a))) (q (q (w 0xd5400887228567 0x1cac10587e319b2 0x76c1cd82511f96 0xadc1ea837106da) (w 0x46180829705a2 0x18ac363863f1c01 0x159c2b283f109ee 0x340c3c883550216)) (q (w 0xac215bc5531092 0xebc091872b1f0a 0x25942178a93050a 0x39c1b98d03130e) (w 0x1e7c455891d1262 0xa16470866706fe 0x117c07f8c3100a5 0xa1619e828481ff))))) (q (q (q (q (w 0x40fc04180891519 0x2e8407383b11156 0x340c4c3837f0f3e 0x2f449842b19262) (w 0x212c142c2850587 0x217414242c9867a 0x1e7c0088930859b 0x1cec3c8877b06fe)) (q (w 0x462a988391a06 0xa5c08581210bf5 0x67a169c73b0f22 0x1cac39188030a02) (w 0x44166419f8e66 0x1bd433382850592 0x13a486542c98072 0xb560df9089059b))) (q (q (w 0xafe4348373057d 0x294c4cd42d79fe2 0x169216dc3b705b3 0x22ac81f9059014e) (w 0x3fc053cd03130e 0xb7e470861f0cce 0x22ac498800511e5 0xb62002c8e105be)) (q (w 0xcf400242df83d6 0x5ec0e78070800b 0x6e20bdc1bf1132 0xa5c4559059024e) (w 0x172473890868373 0x2bec7e2860b0b9a 0x6e401381bf18da 0xe416482e182f6)))) (q (q (q (w 0x3582002c33d000a 0xb0c00242c983d6 0x10e1b9804285cb 0xdfc3cf88d911ba) (w 0x4468187910ef6 0x1bd4333800505ca 0x26448140058072 0x126413f800a8023)) (q (w 0x2744498011007e 0x4668189871156 0x2664558acf1221 0x9fe470809d8022) (w 0x24c4479801b0e39 0x1fd4333891d124a 0x167458687cd06fe 0x6c01988aa8037))) (q (q (w 0x56200dc00504fe 0xd2446c88991d6a 0xce00d8d03000a 0xcc45581250131) (w 0x6e00283490036 0xce46e8229057d 0xb6c05981ad1205 0x167401988d101f2)) (q (w 0x237446c80050692 0x45416b847e8067 0x237401c8d03130e 0x11fc1208070824b) (w 0x49446882db022a 0x6c46e88990066 0xce01c8d03130e 0x4ec47940718022))))))) (q (q (q (q (q (q (w 0xd2403880f91262 0x22ac019801b000a 0x6c04c80328037 0xcf200dc34903ba) (w 0x23ca00dc01b0586 0x6a019c9250206 0x40c473407181d6 0x27b430540999226)) (q (w 0x40e7d08afb1f8a 0xb2408188c112f5 0x6c01381bf09ea 0x4222081c03900e2) (w 0x13a408c412589d2 0xa5c0df88dd02c2 0x6c08182d5067a 0xcf4019803900e2))) (q (q (w 0xa5c002810305aa 0x1601c80710036 0x6e3ce81490271 0x463338011014d) (w 0x82c0418fa3019d 0x249481f891112fe 0x2384008824b1156 0x340c3c889870ef6)) (q (w 0x82c31b40118c3e 0x1c66818791124a 0x4600888e1067a 0x23841a481dd0139) (w 0x2014263800a813b 0x129c661868d0c72 0xca41b882b4819f 0x1dec526842f131a)))) (q (q (q (w 0x12ba081cd030f22 0x1f1c330813b8ce6 0x21ec37384df0136 0x40c16282cf13a2) (w 0xd2449280cf1206 0xe4002833d01ca 0x1a3454f8e10819f 0x272081c4a71986)) (q (w 0x4600888e1019e 0x134422a82490d71 0x46c5a2409d8d1e 0x24740d387e106e6) (w 0x46e0c88796819f 0x46c0acc07111c1 0x37fa0b0c0050022 0x1f7c3cb8b6b09be))) (q (q (w 0x244a0d3c297161a 0x1ad431f81a7057a 0x7fc62c86110ce6 0x402404d8069095e) (w 0x7743cb810709be 0x440df811b02c2 0x4601c80050692 0x6440f8828d0af9)) (q (w 0x2bec7e28ac5067a 0xe41a4809d16d2 0x1a6002801109b6 0x340c3c881150311) (w 0x1c446c88990416 0x9c039409d80d2 0xb2416c4073837e 0x140088073013a))))) (q (q (q (q (w 0x1c5c640738072 0x177420e86e70e26 0x6d41648e6b0962 0x3f140ee8ac5165e) (w 0x1cc072810315f6 0xd2400884db00d2 0x23cc008c039000a 0x249409380b280d3)) (q (w 0x176c6a540739156 0xdfc3cf88ab06e6 0xcf4059c8e1013b 0x46e19e884b0207) (w 0x6dc576416182b2 0xfc449c85691986 0x3cc28a86110f32 0xd240ee85531092))) (q (q (w 0x21ea0c8c9250313 0x7fc4b680c51d1e 0x2fa4089869106d6 0x197c62c80571986) (w 0x126c16787e2818b 0x224c01681ab10f6 0x3143088799015e 0x1f3447989251222)) (q (w 0x154c4248b0d0fd6 0xd240c881dd11c2 0x46c0088161000a 0x2382057c91d0072) (w 0x4408d80c58066 0x2be057890302c2 0x44e46c8ffb11a1 0x31643738e7f1431)))) (q (q (q (w 0x1844434863f0cc2 0x234408981e70e52 0x212400288d711b2 0xa5c1a480390aa6) (w 0x4408d8161015e 0x87c0a186ba8227 0x79404c41439d1e 0x58405782970226)) (q (w 0x294a04cc0110236 0x2741ef8faf03d6 0xacc09b836b02da 0x20e41bf879f0b1e) (w 0x81204ec3010aa6 0x2be681873b0f22 0x1b7452981b110b1 0x2bc45582df13b6))) (q (q (w 0x2384479809d1206 0x26400880390cce 0x5c204ec159000a 0x59400f85cd01f2) (w 0x2be2c7865f08ea 0x163c23a8189003d 0xcf405788aa803f 0x16740398068815f)) (q (w 0xcf41a480af1206 0x140088099013a 0x85c45540698072 0x261c057890300d2) (w 0x2641a480111a06 0xe404e8005067a 0x7e00f892480d3 0x1a400f80331205)))))) (q (q (q (q (q (w 0x1401c809d11c2 0x57200fc0990022 0x4401c800513b6 0x7c14b81bf0132) (w 0x294c19e809e8067 0x276c58687df0066 0x1404c801f037e 0x7c0df86dd0072)) (q (w 0xce00280390132 0x1c458687df02b9 0x276c14b80110066 0x1404c801f037e) (w 0x31419e40338072 0xa5c01986dd2112 0x4404c801f037e 0x22aa002c039000a))) (q (q (w 0x4619e800500be 0x9d200fc23d00a5 0x27f41d883af045a 0x340c3c883f9085e) (w 0x10453440338602 0x28240fb82a70e5e 0xec41d789fd1f7a 0x394c3c881290242)) (q (w 0xc0468184a1052e 0x229c44c87ed05a2 0xe61a488a9152a 0x4446f885311b9) (w 0xdb41d88b0e8083 0x1fb442b855306e2 0x5d40084069925e 0x199c020830100d2)))) (q (q (q (w 0x10600880050c46 0x29a41eb82a71411 0x27f42fd81490db2 0x1e4439d810b0242) (w 0xc0414b8d030942 0x1c6013810880d3 0xe41ba80690082 0x104002805f0022)) (q (w 0x1cbc28086c880e7 0xd543af82090c2a 0x94416981f70e56 0x1b641cd81db0292) (w 0xdb43c8873b1072 0x340c2a983d506e2 0x1cc46f830100d2 0x199c01c8041052e))) (q (q (w 0x44002805f0c46 0x1441df8cf88073 0x21ec016890311ee 0xb1c52988ab123a) (w 0xdd406b8e4d1492 0x1e7c34e80110c46 0x1402f837f108a 0x21ea020c039126e)) (q (w 0x294c45582df02b6 0x35c7268a49058a 0x1e7c49b800500be 0xe4008804106fe) (w 0x4a410483548073 0x146128819e8083 0x22aa038c0710071 0x17c1b9807380d2))))) (q (q (q (q (w 0x1c401c8011000a 0x13c31282728023 0x5fa015c61b0056 0xfe447e82c7075e) (w 0xe61ba87ed01ae 0x23f467c842712c1 0x240c3f68039122e 0x2624353403986ea)) (q (w 0xe447040718762 0xd2419e802b0c46 0x1402f80111156 0xc5c23e4039926e) (w 0x195428d821103f6 0x186c0eb811117ee 0x26602f88ab067a 0x247467c8a250e91))) (q (q (w 0xfe416388e1075e 0xdfc1ba80d7108a 0xcf401589030c46 0xe434e805f1156) (w 0x24dc1a480050022 0x256c75c86088073 0xfbc645840d0436 0x8540058459199e)) (q (w 0x2fdc28d81bb140e 0x1340be81d70132 0x22ac19e802b0072 0xd24002861b00be) (w 0x1e44154402b8022 0x36aa01ccd030946 0xe44b082010c7e 0x9c1ba88f70c36)))) (q (q (q (w 0x27600880050056 0xac04e81e51235 0x8542d789c2813b 0x2fdc28d81bb140e) (w 0x27402681d70132 0xac0df8027067a 0x17c00888ab0c36 0xca008c0050692)) (q (w 0x332c5df402b8c46 0xcf4425405f8cb6 0x241472181308133 0x235c04288d0813b) (w 0xdc47e5409f9132 0xc041cd83b10066 0x143118667013e 0x20e4681873b0dea))) (q (q (w 0x220a04fc0110aa6 0x24c465483fb1276 0x2c0748b5b06d6 0x330c130808b0e1a) (w 0x95407f809f1206 0x1e7c00283ef07e2 0x4458687cd06fe 0xc841f786ed1096)) (q (w 0x110c0ff863d1916 0x19ec19e825f03be 0x3bbc34d824f045e 0x2a045c0050022) (w 0x330c04881931542 0x18d4624802f00ca 0x22c3298d930196 0x2a017c0050022)))))))) (q (q (q (q (q (w 0x376c550821304c2 0x11646ce81011862 0xbe002802f18ee 0x29a4364814914dd) (w 0x22e2a988390602 0x12646b80491131 0x234406382d10141 0xc400d409191ba)) (q (w 0xcf400dc8d71132 0x117c340824f0116 0x2472018cd03130e 0x21647988ab010a) (w 0x184412786790115 0x117c0e886808117 0x152c42a409f807e 0x247447989311276))) (q (q (w 0x2c343e6837f0fea 0x154c41c83010d92 0xdb41b882428143 0x340c39d806907aa) (w 0x330c06e40698602 0xcf44258084815f 0x240c34d86110062 0x44002802f015e)) (q (w 0x1b2428080688063 0xb8c18080a10082 0x62c0e886810886 0x20e401881dd013e) (w 0x184468185530f22 0xbc05789030d36 0xc61a480050022 0x13c2034c62f1999)))) (q (q (q (w 0x2fc47408c67044a 0x32dc61285b0810b 0x9940ec8b40813f 0x27c6f08c43127a) (w 0x32c32980850ce6 0x41c5264085815e 0x2f3c29f80c914a6 0xfbc0ff83430dda)) (q (w 0x13c416282e90d7a 0x194c5f88e8118ce 0x1400880310196 0x61c0038abe8143) (w 0x75415c85df0386 0x14ec5a0843d14c2 0x3784621893d14ca 0x2140508673013e))) (q (q (w 0xd240188653015e 0xc601780050022 0xbc340808b11c1 0x122042c03108b2) (w 0x20e43648301067a 0x9c15d84f70aa6 0x2145d38a6b1a0a 0xc40178611000a)) (q (w 0xc045d788d08093 0x20ac41c86c90152 0x13dc48e837f0aa6 0x2e9c5358d050576) (w 0xd2402480850d0a 0xc40178611000a 0x31942ac8244805f 0x27c0f6826717b6))))) (q (q (q (w 0x3e546718cbb0d7a 0xfb422c802f0ca6 0x14008803107d2 0xc633380a6805f) (w 0x244409384fd02bd 0xc447040499156 0x21604c802f067a 0x3912045c0bd11b9)) (q (w 0x1fb442b80e706da 0x1e7c41c83011262 0x199c04fc37f0aa6 0x1404586f50c46) (w 0x76c028408b8022 0xf541b683710736 0x1cec41c804100e6 0xa5c68185530f22))) (w 0x66c47080518602 0x199c045c08b1096 0x50c0050c46 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,17531416866987303042629638),(2,129208052826167),(6,8338860649461973041266),(7,284753715345052496969391587345),(8,136355213951031),(10,2454456319081853858194311482654742),(11,16643465271),(12,113252852031503),(13,47524667770230934525124797024900169783),(14,1121523315909451977),(15,71032915311551844401627270),(16,594280738806936846278479700010),(17,4726370954754116574936580775616654),(18,74962256073004386170961950),(19,1761313),(21,69819709099624956067954720),(22,1008924524702572689),(23,71032657030095070412300343),(24,4766906054936151276581405344514080),(25,34760380715454793553133600),(26,508932598563856398),(27,72543150073137538500132895),(28,68308773433751125872795686),(29,616562451916671906465533198450),(30,8265069188811980013599),(31,14698537099),(32,11437373169107428827143),(33,6491138687271034112440052677533743),(35,262474420308425731350280232983),(36,539798078008726969195730231328),(37,4462669911486872341406305186078859),(38,1058472921126355058),(39,1058472920454709362),(40,284758249333258784554415824926),(41,1058466873409659014),(42,557138005042121663762443526166),(43,1085496717980836020),(44,69823731151933641047932959),(45,10588791429714879569951),(46,9150666024530091565088),(47,9187519004480456212649),(48,127008090284239),(49,508950191756541983),(50,9187564043225978822771),(51,1121513419297931378),(52,75264155689211345883422835),(53,41210936219631158473945051550911488031),(54,8670983144970063683718),(55,136903090692231),(56,4103500470843252336947698219368853644830441512),(57,34758794281953105356791838),(60,1085484072321990798),(61,100063678693408),(63,9187519003931036016754),(64,1396182410777255974),(66,71032656881468582301982766),(67,1751943688910684175),(69,4868360204401573635663434743210031),(72,4868288392392064768499037862486048),(73,72844274430684240670031904),(74,74962293200719308578742414),(75,767597784620404591460509737007),(76,15032762401),(78,4766938253771097781627336155160631),(79,4868075445246357876077132572385312),(80,72544220155500972801974319),(81,6862891420187701469210),(82,8522940745992001486887),(85,5829819724262903169071),(86,927828394523099279),(88,1302582),(89,102265185034272),(90,470969905621178990970224987483604441554959),(91,411099983824577139094696388581190034382892),(92,1121523315238363340),(93,1121528813870309583),(94,62126098341920),(95,409845160357314579),(96,416),(101,75264524660127114852950131),(102,517972787932028935),(103,8265123192968403410994),(105,1360118426701742121),(106,8892384612848294764726),(107,66524144861216),(109,1085491219885645938),(114,1085496716705767610),(115,1441214006856851488),(117,1835041),(119,72543851202616101191286928),(120,747734222024050808454564274203),(121,8338914727845095194738),(122,8892389116448593272946),(125,102264245534753),(126,1121523314097201198),(127,1080993118353580239),(128,8855495625552529277082),(129,102258272747552),(130,50180425797706665224329715836525076522),(139,47830903545870),(140,102265050841121),(141,123157785010222),(143,7342529416892083051269769405071392),(146,9187491946595049676833),(149,391856601444909087),(150,30238717501466),(151,2434173910989617599618689995636767),(153,51512250300960634298956224269637640214),(154,282282669899700414925699801114),(155,1121528812796452979),(156,4766908537162942745316768503562271),(157,8744815161659289624718),(158,11437499269896189689875),(159,4685749180932399450771056817864735),(160,34155069255419537026965519),(161,9187564045424397779089),(162,7933054828629254611086),(163,75264118786712700137881800),(165,23576710133417695275835402),(167,10552519512540858007584),(168,50031738830877),(171,19109822793423367188100046196108943382),(177,34154368279140338688589850),(180,8486213872887242481687),(183,111225640025576760706310201),(187,123709554925584),(188,5050877130825945086790390644981916),(189,9187491960888700125217),(192,1121523315909517519),(193,75263639085743407066505238),(194,29319808788892981934784544),(198,1288047087694594070),(202,156547503022194906266844678020992598163462),(203,119854485659731),(204,8338914727846504489074),(207,503637012845616318142613956946020192567302),(209,1288047087694561294),(210,1288047087694594062),(212,9187564043225643221106),(217,75264524655622965872517327),(220,65893320069424676977696801),(224,8855274911783164182575),(227,3578934090167539179542),(228,4969752433894334578095672135663663),(230,129204227498030),(234,797231703320035375),(235,71032915284526946693070962),(237,1414163272303001611),(238,102266796490799),(240,1121514519010885746),(241,3691380768),(247,62871780463806830141816879),(249,1121520566727778418),(250,111234457600773039487164461),(251,222104838832168),(259,8670987641972487200814),(262,31131758528153741401669642),(263,75264524660127114650861615),(266,8670987639222432776239),(270,75264155639666801374576808),(272,319903810948424822068940415737287215726639),(273,69823804979453883109654575),(275,1013423729169014830),(277,465521978768795551508016021619),(279,8707921672960638025775),(280,9187537021624724111406),(281,58830449360938),(286,8523409193480704614602),(290,127006882013353),(291,8855473083357954695207),(293,8670987648569691291695),(294,2576017844170850203579769940610592928325427217),(299,26587785073867242516913535645508821030),(302,75264524655623515695136815),(303,1121523315976249390),(308,1085496717980688557),(309,355810761995714591),(310,1058470171138678830),(311,69823804979453883109933103),(312,30238717501454),(315,71032730763038616022237231),(316,8560329705972183736367),(317,136904298438801),(321,9187564043225642967086),(322,72544220155500972801974304),(323,34760565381062160053256230),(324,1040455772629164078),(325,4206132396422405898246),(327,71032952232041246001872943),(328,1040445326933155886),(329,102265050824736),(330,1121528813870252205),(331,704545),(334,134704335847539),(335,16644522142),(336,614085966194351989665848565818),(337,16644522030),(343,544992185599582255),(344,594277112177051925841963245600),(347,5050854846392788943917650935169062),(348,100067437764751),(352,102258474074142),(353,131945086705696),(356,1121520016166215837),(358,9187491946595049775137),(361,1072104134504584120671309930519),(362,136904298446881),(368,616565172257894325932903555105),(376,616566986015693764833307975794),(381,71032915243979706371031154),(392,74962256072979097403523103),(393,100617327632498),(406,1116994974383554617),(407,4243016879570600337430),(409,8671010108833265868823),(414,1302574),(428,1040445322906222615),(432,569514684466311547505743290383),(434,1121523864994152632),(435,328070587713935261378736514046296269783071),(447,413),(450,9187564043223428407410),(454,1441182670238515217),(465,1540278906820018198),(466,1085485721588998279),(476,2250764014361208225820),(487,41210956502043180383533500318537097330),(493,65893320060385040317800470),(496,981871586024316960),(497,175925618933792),(515,282276625233717865230715060255),(523,792727004046802990),(527,1121520566324584562),(535,3758489632),(536,75264672184532411711291506),(540,17594266599438),(543,15637487750),(544,8855419042361449373723),(558,16624648679265192862998538),(577,1080993118353334442),(583,16108069005),(591,175925820317725),(592,30790016974870),(594,122414291183444772564230166),(627,3758481425),(628,1121520013012082833),(634,1121520016166207521),(637,1085485721589457035),(645,118211795902578),(649,117112149532786),(650,120410953375858),(653,120410684416114),(655,972895731307430002),(656,12987052816778589241376),(661,112443752355270242096021554),(673,128657893703713),(676,1179681),(681,420),(689,424),(700,1540297598853234743),(703,1053965468711075873),(706,360331405596942367),(721,32438948806682),(722,17594266632214),(748,7969961829223347151006),(754,517972787932479526),(756,30239791300639),(759,75264524642109967363121334),(761,1053928081825472543),(763,8855491060922825105507),(764,777520040665255825968759955489),(766,6510010416),(767,53332488618016),(781,129208120270962),(783,15436898419),(784,15705333875),(787,62129386946608),(805,53332488683552),(807,355810211233259542),(808,891425031574052344718489354278),(811,131951999451169),(816,9187577556224219463794),(823,109411771653779054783848495),(838,9187446934790850691186),(841,1058458625931321514),(842,972895731307700371),(844,86446239720617418101612558),(854,15200626076826045120544),(862,9187564043225978699891),(870,134705409581170),(875,134154512908402),(878,1121528813467205789),(883,136905641074802),(888,134704402956403),(895,1693419988130136120),(898,47834259308566),(909,2176931999320511864846),(913,213856219643910),(914,8486466158039661658246),(915,216055242899462),(917,213308745809960),(920,224851335921670),(921,224853617901608),(924,3514655),(925,3547451),(926,481918149437308975),(932,13872496536165609562167),(934,3383583),(949,3186987),(955,463901001343385614),(957,3547439),(968,3547447),(970,2213875027614258954266),(971,15033565217),(972,13208332681418425950255),(974,10551929453568162258970),(977,517972787932512298),(980,3547457),(981,3318087),(984,69823472938063306794721394),(995,1085497266461343889),(996,1531950),(1003,3383639),(1007,3514711),(1009,463901001410535438),(1012,93693817303194937204064271),(1014,62126165450784),(1023,927828394320977935),(1024,1823983689688825871),(1037,3416427),(1044,3948067152569081397327),(1050,252227419736555537),(1051,3416435),(1052,3449203),(1060,3449191),(1061,15033679905),(1065,544997681010171936),(1067,62126433886240),(1070,123157785034785),(1078,117658348609675),(1102,117659959279639),(1114,6369290704535133238451958136061982),(1116,1121528812863414441),(1147,136354475982937),(1148,164380478373928),(1164,70730646958599258543751206),(1178,1121525515335147634),(1190,10551947470165694996502),(1192,1058459725644046478),(1197,1058473471284658290),(1200,66527433523256),(1209,3481959),(1215,409860003831472150),(1219,3547423),(1222,11142297321521979711530),(1225,1441214006924009504),(1226,616566985978867816384903127154),(1229,4026982432),(1230,114363101986887),(1233,1441214007192518703),(1235,11142315338119512449038),(1238,842271545871089778),(1240,1396182408629731366),(1242,175925887369248),(1245,15975096566455256473614),(1257,3449143),(1261,1121528813467689120),(1262,3416379),(1265,9187564045425672847533),(1267,11437526324480443850790),(1268,1085491219147604110),(1271,75264524637605818181296335),(1273,886437913989574825051809439842),(1274,3481903),(1278,11437499272096421175334),(1282,8486511180284925698087),(1288,1292581477405999126),(1293,1058466323519627468),(1298,33853797224876791600390188),(1300,986407080079843475),(1305,9187564043226247192749),(1306,3416411),(1312,8486322008206566809616),(1316,11806461172968749006865),(1318,4026925088),(1321,12483526717),(1322,75264524642109967967109296),(1323,8633787858466026315806),(1325,9150638968851158327395),(1327,9187577559523358728417),(1339,8486484158686758821927),(1340,26391433527334),(1344,409860003831472142),(1347,17833685210871661313736710),(1348,1918659564040838266886),(1349,32340684347767820887670790),(1352,1630414672786972770),(1359,132505379938511),(1363,127008760782983),(1379,1058466323049865370),(1380,131951059410991),(1381,616566985831266862540575596744),(1387,30239791243278),(1389,9187564043223831101620),(1403,1013424278790725789),(1405,136904298930380),(1408,1121523865061326963),(1409,123709890977992),(1410,1121520015696437393),(1414,428),(1421,132506252378321),(1422,9187460449436949430387),(1423,16106528815),(1429,119310837670039),(1435,1058466322915647686),(1437,6715263390866586460175),(1447,1121520016703504534),(1448,75264635367613152391233704),(1449,33853797224871843798065199),(1451,1085496168627806416),(1452,9187564043226246914162),(1454,12617969311018801094687),(1456,1121528813870252208),(1460,1121528812326428718),(1467,936862535235395729),(1472,113813212414094),(1474,1085494518957400233),(1477,136351656050720),(1483,1058459725509836934),(1486,9187564045425673248975),(1488,1441214007192444960),(1489,517973337956999210),(1493,8486466158589753508040),(1497,1121520017039089872),(1499,1067469673812541582),(1505,1121523315976364201),(1506,1121520564311597170),(1512,132506252353552),(1519,72544220164525770350887084),(1523,12214067223),(1528,1121528814205984976),(1536,9187564043226247241842),(1542,481918149437284378),(1547,1117024661197946937),(1548,9187564044875917402320),(1550,1121520566459342962),(1559,1058470170803470504),(1567,8486322015906839584791),(1569,1085495068377948360),(1570,30830486416546749686562822),(1572,75264524642109967228846195),(1579,4132561606655254822952),(1583,74962256293718162583183475),(1584,9187537018878160076914),(1588,972895729294139506),(1589,1121515066753458290),(1591,136350045511710),(1596,927827290380279867),(1601,1058472920589369458),(1610,1116979574979878942),(1611,990912325082046578),(1616,1085496168560730313),(1627,9187564043225643245683),(1628,1121520564580032626),(1630,12618090908207934595091),(1631,1085496717980852429),(1632,1121528812594897041),(1633,136903762043084),(1635,1121523315976560841),(1637,8560329705974532849870),(1638,1121523865396904051),(1639,71032915275520298536501362),(1642,117276946601783268303298598),(1643,3800385095994014294027),(1644,11437373171306787553299),(1649,1121528813870227632),(1650,75264524660120517112094834),(1654,1612416766616059942),(1655,108208048433055081739894822),(1657,8634112156672665083962),(1659,8634112154473641828406),(1662,1017933924591100018),(1663,1085496168560664777),(1664,91277847448039477437923375),(1665,432),(1666,130306826453197),(1674,1044962122311327951),(1677,8302021239149329752179),(1681,287),(1693,13208413748962376736809),(1695,10551929453568162258958),(1705,1085496168627699915),(1708,8338910223695174844530),(1709,1950084479322415121),(1710,9187564044874642219212),(1713,113652751966364216383176756),(1718,86441553675605619815735313),(1719,544759813907237043329574289551),(1721,136350046027809),(1726,9187564043226247209074),(1732,1121530463137489065),(1737,1121528813870399654),(1739,1121528812863561843),(1740,25840670990353),(1754,16644489273),(1761,213308745850927),(1764,4243233054552609906714),(1765,1639371844329545772),(1766,222104838873135),(1767,1013428677307007133),(1771,121510598287392),(1774,9187564045425740357849),(1780,129207784546474),(1796,8302030246898272804978),(1811,311),(1815,1040455773166624934),(1830,1441218405239021600),(1831,1085496168627437740),(1832,8523413693231168536719),(1833,4026990640),(1840,1085495068646342832),(1847,8855274856800871374880),(1850,1008923428546789520),(1856,1121528814205984944),(1860,1085491220020134100),(1866,13355929156955920621615),(1874,1837532977048485940),(1889,8892344068353730928655),(1898,1121528814205788361),(1902,1058466322848104590),(1907,136354877808745),(1911,1080993118353195178),(1929,11437499272096421175318),(1930,136901614297260),(1945,32342123247850964247633937),(1948,9150620988537844391975),(1949,1085495067438088337),(1953,11437373169657520111647),(1954,6125438744705404038538038238920710),(1966,126454441230369),(1967,130304208887976),(1973,747805852612901954708832616486),(1979,1040445877024596103),(1987,1121530463808970936),(1989,8744815151213861757070),(1991,5050916749138848424991060429242575),(2001,1751930493697449994),(2005,1013430876934668495),(2007,1121528813467697312),(2013,1085491219214500000),(2020,1121520016233332893),(2021,7504788693721075031186426613301288),(2037,1010267275345448851108805279782),(2038,7261399777570449922909246547361830),(2040,1121520016166199441),(2041,1918682085888138297359),(2052,1121528812259319953),(2057,1121528813870317752),(2058,12027736552154121953286),(2073,108203104088588605979025455),(2078,8855491099955487432747),(2079,10552519497145815138318),(2086,708163969013848120573620240416),(2092,119859249930267),(2100,128655343083563),(2106,1040455771018895529),(2116,10604478497),(2123,1360149213027319846),(2131,1499182),(2136,1085496716705276043),(2138,1085481322938507406),(2149,10604380193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2537134 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x188c333808b0109 0xc04067408b800a 0x29e05d88e11206 0x14008808b005e) (w 0x17f416381848153 0x238448e88f31222 0x2a60548085005e 0x26c13c813b17e1)) (q (w 0x212c3cb8f3b09be 0x74c02840af8ca6 0x217404e86230cce 0x9c14b80af1892) (w 0xbc04580850152 0xbe00880050692 0x224a00dcd230035 0x4e4093816b038e))) (q (q (w 0x6c180891d1156 0x2e419e800b1206 0xfc22f86930522 0xbc0e68011000a) (w 0x28419e88e10062 0x6c06580a68037 0x2d4200dc0050022 0x278c1738e750de2)) (q (w 0xd2400d8285052a 0x7e40fe80050022 0x76c0cf401b805e 0xf541b683710082) (w 0x1cc3c8873b1072 0x74c04c8d030aa6 0x247418082970cce 0xbc13e862310ba)))) (q (q (q (w 0xa4200dc0050036 0x182c02981af03ba 0x117c57d823d0b6e 0x3112017c1811a36) (w 0x1f5c0c683a302aa 0x4c03b879f0e9a 0x17a42bb8ad707c6 0x2c1443482dd001e)) (q (w 0x188c093837307b6 0x235427e801d0926 0x6c0c08903005e 0x3e1a480050022) (w 0x21ea018c8dd0582 0x1241268443044e 0x199c49889111156 0xbc0c089030dea))) (q (q (w 0xd2400280110036 0x2262018c33d0062 0x215c0078a530592 0x44018801b11ba) (w 0x6c01782b0801f 0xc41a480050022 0x215c498400f801e 0x3c164802f94a6)) (q (w 0x3e008801b0062 0xc60bd82c90231 0x13d40cd80510679 0x188c333800f0062) (w 0x2e7400280110036 0x3e00d8011000a 0x238404f83730065 0x1437a86230cce))))) (q (q (q (q (w 0x2b400540338022 0x16c420b80290096 0x3f40f886750ce6 0x3a040ff825f0476) (w 0xa6809828313c6 0x21a401482cf04d5 0xaa014c8d11132 0x13b456d802906d6)) (q (w 0xcfc58085450c12 0x32dc7d78a5f2026 0x194c00d8ddd199a 0x14008800f0066) (w 0xa4a007c34903ba 0x3ebc1b5800f03d6 0x194c6ee8ccd2026 0x4400d80050066))) (q (q (w 0x44170801a801f 0x13a407d4029801e 0xa2015c119037e 0x66c0158051067a) (w 0x1431186670052 0x3e00780110036 0x107c01d820707dd 0x9b4005800d009e)) (q (w 0x331c07f82310512 0x2384158800d8c36 0x3c008861b01fe 0x16446b401b800a) (w 0x245c0a088e68053 0xa419980590872 0x1400788ab0036 0x1ab41d780708037)))) (q (q (q (w 0x2c7c42b87ed01ce 0xdfc415879f1262 0x3448e88e10053 0x4437a86230cce) (w 0x6a015c00f000a 0xa4048401b867a 0x199c015801b123a 0x1400886f50c46)) (q (w 0x1164667821c8037 0x1fc07f805f18c2 0x186c00d804d03ae 0x3c1a480050022) (w 0x107c13b83ee8037 0x1a6c11740298012 0x14740fe83ed0057 0xa417d8d59062e))) (q (q (w 0x186c07f8cc7001a 0xcf4425801a801b 0x173427480ee8067 0xcf4630908908b2) (w 0x186c1188033009a 0x6c013800d037e 0xd240028011001e 0x11940b981008067)) (q (w 0xa3c0fc802a8077 0x85422c83ef0cb2 0xae30d81d70076 0xc5c1f681fd17bd) (w 0x186c17d8d590a3a 0x1c00482208077 0x772004c61b0076 0x3401980090056)))))) (q (q (q (q (q (w 0x14008801b004e 0x6a2004c00f0692 0x1b9c64183ef085a 0x24d4330895b00ae) (w 0x3c30d80090ca6 0x161a480050022 0x260a481670145 0x2232006c5f71241)) (q (w 0x393445a400f893e 0x340c39d837f0f3e 0xa7a008c301000a 0xb4a00dc33d09ea) (w 0x5c4558f130012 0x238468187910002 0x13a443a40098206 0x6fc45285f3039e))) (q (q (w 0x42240c18176802f 0x22ac14b81cf024e 0x46c00d8009067a 0x6e447040098206) (w 0x2619e81030012 0x82c68083d313f9 0x24ac49283010e7a 0x1dec3c8800911c2)) (q (w 0x2200dc0051a06 0x3f2408c402b8586 0x144954033837e 0x3c416988aa8077) (w 0x372439e832f0292 0x1dec015803b04b2 0x2447083011a06 0x1cec01588e10bf2)))) (q (q (q (w 0x260048d030f22 0xae2078b810171 0x1ec201dc2d10bf9 0x10605c806107da) (w 0x2b5a01dc03b0205 0x103c4558b8100ea 0x24c2020c0410172 0xee075891d0076)) (q (w 0x40a024c0a50af1 0xb32025c931017a 0xec844829f037e 0x168a01dc33d0096) (w 0x2a1c39184a101be 0x200c30b8233008a 0x4c10187330e56 0x41a468089a7212e))) (q (q (w 0x268c49583af0762 0x1e7c470800905a2 0x14681877b06fe 0x2649883730076) (w 0x3cec26f802316ed 0x21a415080928027 0x26c009402391ae 0x6f404d8e508027)) (q (w 0x11604b88d88077 0x12e12982c71319 0x20a2027c1eb0db9 0x33b46a94051896a) (w 0x2a7c03c84af07e2 0xb447b803880bf 0x2924726887b14a6 0x249449b820b06ea))))) (q (q (q (q (w 0x1e7c059801b0c3a 0xe6081800506fe 0x21c5438cd5069d 0x33644798cd7011a) (w 0x3cc0f9890300be 0x1e4400d861d0692 0x82c00485531092 0x24ac68082cb0096)) (q (w 0x1d4681877b11c2 0x1483489250eee 0x208c6e5401b8206 0x33643378829010e) (w 0xb4009890311e6 0x24440a8889303d2 0xb14167887b0036 0x3404105804b0eee))) (q (q (w 0x1a744959069124a 0x206c68187910ef6 0x40c47080050182 0x4e00480390166) (w 0x23ca01cca9f1f1d 0xbfc04a8dc3010e 0x39344d88075075e 0x24dc680820b0eee)) (q (w 0x244958259124a 0x1e443bd837f0f3e 0x40c47080051a06 0x544449404b8026) (w 0x41a400d804f1222 0x40c47080050012 0x4e02580130166 0x2174009401b8132)))) (q (q (q (w 0xf5c1ec82568097 0x6fc4928d010416 0x6c425804f852e 0x340c3bd85430096) (w 0xa7a00dc013000a 0x4c0df90890dba 0x2352025c0090036 0x2364468803300a2)) (q (w 0x12a019c29711b6 0x1e440224051867a 0x14400982971a06 0x1dec027892a808b) (w 0x4c00280451a06 0xca022c04b00a2 0x1b7400740318062 0x276c018804f037e))) (q (q (w 0x1dec1bf879f0012 0x11402580051a06 0x4c0df801b00a2 0x4e0f98038801f) (w 0x292452982c50045 0x237c1968e4d01ae 0x241bf879f0692 0xea00dc29f0546)) (q (w 0x804085802d03d2 0x29244d88f1310f6 0x294c0a4893706ea 0x18840088dc90602) (w 0x340c3c88001001e 0x141bf879f1256 0x4600d829f0546 0x240c6b18a250a41))))))) (q (q (q (q (q (q (w 0x21ec399802d1082 0xec452983af0596 0x393403d8a49123a 0x2434e834906ea) (w 0x1fd43cf800f0c46 0x4449b837f108a 0x4614f82a30036 0x294c43d84ed15ed)) (q (w 0x328449b8e4d1492 0x3c151829f0022 0x14004837f0f3e 0x258411a8a788023) (w 0x20200dc3770406 0x340c3c883790092 0x3a92011cb0d0fbe 0xb1c5a9873307ca))) (q (q (w 0xb639e8e5305ee 0x210432683e50dc5 0xec41d78733102e 0x1d2437f801b005a) (w 0xdfc422891d11ee 0x2384039825906ea 0x3c311869d06ea 0xa5c01380090002)) (q (w 0x4400285430546 0x2f447dd401b926e 0x1522016c2c5059e 0x394c5298af709da) (w 0x32840df88ab005a 0xdd400880050036 0x2400782a30002 0x265443d4011926e)))) (q (q (q (w 0x1884217838d058a 0x6e1bf879f04ba 0x24ac1d88c571d29 0x11bc67182c5149a) (w 0x3e1c67f86e707de 0xdac1b683712026 0x30440d88e10036 0x97431086110d3a)) (q (w 0xd2400780090236 0x6e07580050022 0x2954730858f0bdd 0xb140f1402d8ca6) (w 0xd24310802d0063 0x14007801b0022 0xc4727402d8012 0x194c002802d16b2))) (q (q (w 0x6c004800f0022 0x306435e8d7c805b 0x328401681bf1f5e 0x3c00280110036) (w 0xae425740058012 0x263298b611aa6 0x145c5148dd71add 0x4600288ce801f)) (q (w 0x1a541f7401ba14e 0x19a016c1371986 0x20ac0b740318a26 0x231c1bf805d0fda) (w 0x441e6829e8067 0x229c63787ec8073 0x1405840018002 0x1dec1d781048077))))) (q (q (q (q (w 0xb4468188570fda 0x1260ee801a808b 0x5142b286951639 0x2d44a889031986) (w 0x169443d836b0216 0x244403a807d0fda 0x1ce481f893120b2 0x124c0608b0d146a)) (q (w 0x92c33380390092 0x2384455801b0c3e 0x1a0412781628097 0x5ac52985df1a0a) (w 0x146c0188ac70292 0x14c498800b0626 0x1bc00d803f08be 0x147c0a2404f8072))) (q (q (w 0x25440a780519986 0x253403a887b0216 0x1ce481f89111ada 0x6c01c88ab161a) (w 0x124025804f00bb 0x1a459b404f91c2 0x192c2ff856b096a 0x92c02985bb123a)) (q (w 0xe4024806f0036 0x4fc4884053809e 0x14c0278049123a 0x30ba029c8ab11c2) (w 0x331c5e28029172e 0x13c029861b1786 0xe4024806f0036 0x21a47f88a528053)))) (q (q (q (w 0xb446818d5b149a 0xe446e8899009f 0x1b401740538036 0xe4024806f0036) (w 0x13c00d402f8052 0xa2027c8dd0072 0x12c017805d00a6 0x1bc22f801e805f)) (q (w 0x2d200fc0390092 0xd42d280c1146a 0x22ac49890591222 0x199c00d849300a6) (w 0x7c01c81811206 0x7c0268029005e 0x212c00fc029005e 0x7e01c801f09ea))) (q (q (w 0x2004001883f0a55 0x29e2001c0890106 0x3640419069041a 0x2c38d83b1016e) (w 0x1fb43bd832911c2 0xb440028d0310ae 0x24c400f88ab0036 0xfc024803900de)) (q (w 0x140c07086c88053 0x20dc1948003017e 0x23540608857006a 0x237444c8cf31cde) (w 0x7c01c86f5000a 0x10841ff40038036 0x18ac3138909032a 0x191412c83971232)))))) (q (q (q (q (q (w 0x212410681f714f2 0x200439387b90aa6 0x1692017c0830112 0x2da025c153021a) (w 0x1c6c19483b1005e 0x1416888570fda 0x340c3bd801b0926 0x34c097839e805f)) (q (w 0x249c0068441023e 0x12c0178921207a 0x340c4ee881b0ef6 0x7c01c86f50182) (w 0x22ac01480030036 0xfc67e800a8007 0x3630e803900de 0xa682c81351255))) (q (q (w 0x6c002800d11c2 0x22ac001801f0092 0xbe83480448007 0x6c31180051262) (w 0xe00f800311c2 0x96430980d3025d 0x2494022cd030ef6 0x1bd442b87ed1256)) (q (w 0x14c00d801f0072 0x14a025c0031262 0x24c40258623005e 0xc00d801f000a) (w 0xbc0068048805f 0x416409a400d803e 0x14014804e8097 0x7c001802f0036)))) (q (q (q (w 0x1b9c7d5400d801a 0x146c64b86d702f2 0x2c01c80490626 0x124037803f1606) (w 0x21ea014c039003a 0x1e547998a531fe2 0x416448890691256 0xa400f80390036)) (q (w 0x2384001802f001a 0x22ac498801b05a2 0xe427a884b0007 0xb400540038006) (w 0x2d485889511206 0x2a0451a887b00ea 0x24444bf80c11b32 0x124037849320b2))) (q (q (w 0xc00d824b0cce 0x3647080390c3e 0x7e08f80451819 0x19743428a911755) (w 0x52479d87c7001e 0x26ec0d2810b058a 0x137c4f980750872 0x33cc0058d9910d2)) (q (w 0x1bc46d88d911ae 0x340c01f80030092 0x2c3439c80c11036 0x3401c85531092) (w 0xb4392400f8036 0x1bc26f84d10156 0x110c3d189248053 0x964037800b0052))))) (q (q (q (q (w 0x1ae4162871a8053 0x2e8c4f9868500ea 0x9642a988490c26 0x3c4958029124a) (w 0x3401c80030092 0x2492007c03f0036 0x1bd400d9059003e 0x238400fc92b0072)) (q (w 0xc34e80c11036 0x26ea007c00d001e 0x354c16284af00ea 0x366443484df1e76) (w 0x3cea014c01b1a06 0x366453c887b058a 0x364c100801b20d2 0x32c01c86530c42))) (q (q (w 0xb601c8003001e 0x238424983671221 0xc007801b005a 0x286c22f82f0801f) (w 0xc024803919ca 0x1441f08902805b 0x169403a887b0216 0x6c82c903f1ab6)) (q (w 0xe458687391a06 0x31a427d800a805f 0x1240378cc30d1a 0x2382022c0390006) (w 0xc072802d005e 0x664009402d801e 0x1402540138c3a 0x4c017c92b0036)))) (q (q (q (w 0x124001800f005a 0x83a009c8e10072 0x34145f8402d81ea 0x1b5c3738d5d153e) (w 0xfc00583130a36 0xbc014404b80de 0xb4024804b0ca6 0x6c01c80030026)) (q (w 0x354c257400f801e 0x3e00788aa8027 0x136c4f78d971595 0xbe06181d48053) (w 0x354c310907513d2 0x194c5198b9d16c2 0xa626d89db0052 0x1a74060881b003d))) (q (q (w 0x124001800f0052 0x238400d800d0072 0x27a40178fae801b 0x354c5ab862120ea) (w 0x194c5198b9d16c2 0xe400d8049001a 0x36001800f09b6 0x1ae420e82e703dd)) (q (w 0x31ac0ff86911daa 0x39457d80451172 0xe400d804900de 0x36a00fc00309b6) (w 0xe4024801f0366 0x7e0068003001e 0x3624055886d0391 0x30c5c283870432)))))))) (q (q (q (q (q (q (q (w 0x12045db81ff1f5e 0x30041c28c4315f6 0x740d48bf116c2 0x7c32980bb1466) (w 0x6c024806f001a 0xc00784db0072 0x13d442580039156 0x441e680390006)) (q (w 0x404c2188f868007 0x44001803c801b 0x7601d88ab001f 0x2262000c0010035) (w 0x22aa00fc003006e 0x2b243ff801f0e36 0x400d801d04f6 0x18c43e40018006))) (q (q (w 0x7c42b8c790766 0x6c00180010382 0x212c000c011079a 0x401c81bf024a) (w 0x4486580008023 0x3b40c740018076 0xc479401181ee 0x7e32e8ccc803b)) (q (w 0xc5d981471c12 0x51a014c58f0002 0x142458d8e89003e 0x7e2c780010006) (w 0x161434c84b50051 0x2c3439c801d011e 0x154085856707e2 0x3c2c7801b0006)))) (q (q (q (w 0x7c28a401d853e 0x1540858b4f003a 0x3c001801b053e 0x45c13d87fe803b) (w 0x2c3439c8003209a 0x6c00fc12b053e 0x3e00e8903001e 0x22aa00ec01f1205)) (q (w 0xf4462400f801e 0x3c001800500b2 0x68c02d886a803f 0x158408583f1106a) (w 0x13b4761836b169e 0x2ecc8098cb7096a 0x6c00180650b1e 0x414f800f003e))) (q (q (w 0x6e00f801b003a 0x2da40ff8385119d 0x300458d8b59000a 0xda2002c29f0002) (w 0x8e412286cd1656 0xe1478a81ff1f0e 0x163c665800503ba 0x2d6458d8e610352)) (q (w 0xc00f801b1802 0x4007829f0ca6 0x1b7442540039156 0xa7c00181bf2112) (w 0xe44000c03b0002 0x164d680008007 0x98a007c3ab0001 0xf14000401b8006))))) (q (q (q (q (w 0x7e3e48000803b 0x2014c3c90001 0xc7b5402f9972 0xe600183b8806f) (w 0x101a01dc2690001 0x8ac000403d8006 0xe00180468003 0x3840718cf70d91)) (q (w 0x296c4914045823a 0x24ac7739032808f 0x1282024c8cf124a 0x154c4e9834f02d2) (w 0x3ce41ba80328097 0x158c4fa90970fda 0x91c60b8f428067 0x26341b0404d914e))) (q (q (w 0x13e16890970556 0x233c027802111d9 0x187c07f856313ea 0xcc1884021803e) (w 0x67400a4025804a 0x3ce453b88a3187e 0xb4484b82ab131a 0x233c14b856313ea)) (q (w 0xa5c467804d003e 0x842a989d3004a 0x56127801f0cce 0x22ac46788530621) (w 0x1244984021926e 0x5400f856312e6 0x10e400181a4802b 0x86010801e8007)))) (q (q (q (w 0x3a012c483001d 0x120c24780010022 0xbd400740118cfa 0x444494033875a) (w 0x1240df861f038a 0xa5c467804d1156 0x154c4b989d30042 0x4600f80150ac6)) (q (w 0xa9c00080d91e89 0x23e401b4015849e 0x3d1452640218502 0xb444c68924806f) (w 0x54024c56313ea 0xeb41b680350112 0xb4442b87ed01ce 0x158c4fa837f0f3e))) (q (q (w 0x1dac00d4015919e 0x5600a88aa8037 0xd617c836d069d 0x5600f80151261) (w 0x222a012c24f0049 0x82c5208a0504f6 0xbd4012404d803e 0x73c0268355212e)) (q (w 0x187c09381d3038a 0x158c4fa88cf052e 0x9600f855313a6 0x199c01280431145) (w 0xdfc3cf8657119e 0x154c4e9856313ea 0x5c2bf4025803e 0xdc418180891516)))))) (q (q (q (q (q (w 0xd484b8355055a 0x7140e7804d1e86 0x7c09382d103a6 0x158c4fa88cf052e) (w 0x94455855313a6 0x4600880150cae 0x11409182cb1515 0x1ce421c87e30006)) (q (w 0x274c01a8839161a 0x3e8c6e140158aa6 0xc01a83530106 0x1ce449b837501ae) (w 0x82c2a989d3161a 0x2c3439c8002802f 0x199c00b801e8007 0x233c4558925002f))) (q (q (w 0x94c22e8156804b 0x179469d828704b6 0x158c4b9892b0c26 0x154c4e9820b13ce) (w 0x96c3988fea806b 0x1ddc0228123046a 0x154c41c84390fc6 0x158c4b9820b0c52)) (q (w 0x11626f899c8087 0x1d404790b511e1 0x1e64021887907e2 0xd402389291b32) (w 0x24942b189730d3a 0x233c01ac8ab003e 0xada012c011004a 0xdac09389031986)))) (q (q (q (w 0x274c105834f06aa 0x3d0a023c01f0aa6 0x194421283ff046e 0x13610587990c52) (w 0x159c14e83f119dd 0x49c4818cc30aca 0x13e00f820b0216 0x240a028c4df10f5)) (q (w 0x18ac382863f06ca 0x12c2029c56312e6 0xda028c07500a2 0x22439183711b86) (w 0x199c00189f50106 0xd4c02382f90606 0x274c2b18973009e 0xde00f820b0aa6))) (q (q (w 0x1f4474900910e5 0x7fc1388055811e 0x15c01d801f006e 0x22ac30f8011004a) (w 0xc3098042806f 0x21d402280528077 0x1ef402686130d82 0xdac4008731102a)) (q (w 0x13c02383530606 0x1bd434e805f07da 0x154c4e9856312e6 0x23c04480750416) (w 0x23cc00f807d0106 0x1bd434e803b011e 0x1c21f4043803e 0x3d7c14d800101a2))))) (q (q (q (q (w 0xb9c00986b90532 0x23a443981ff09be 0x1d4047807d00aa 0x22ac00f804304e2) (w 0x233c0088025006e 0x3bba000c8ab0396 0x124498400783fa 0x430f8007049e)) (q (w 0x6c3954007803e 0xdc401090968023 0x6e16888571326 0x55a003c007119d) (w 0x96c32280630296 0x158c4b99033084a 0x42010c20b0bca 0x5414080210106))) (q (q (w 0x215c4c98371212e 0x158c4fa837f0f3e 0x249419089310416 0xd5407186c88023) (w 0x1f8c0668a8b0606 0x40cc32282d1212e 0x229c4528a570416 0x27d419080111146)) (q (w 0x20e44e9856312e6 0x7c00388cf0aa6 0x82c53c40078002 0x158c4fa82aa8023) (w 0x3c1d689b4802b 0x93c6f4804705ea 0xdfc3cf861f0022 0xc0c544400f803e)))) (q (q (q (w 0xc8430f8cbf008e 0xb2c04180890002 0x3c3338003058e 0x4600f8007124a) (w 0x20047d183030265 0x3c0088dcd1b86 0x154c4e980010642 0x199c49280030106)) (q (w 0x47409e4003803e 0x24940018016801f 0x266c019804a8007 0x3e2a008c01f06e6) (w 0xd5200bc7c709be 0x226c0438303021e 0x93c3bb8075002e 0xb3c6e188630022))) (q (q (w 0x419081e3058a 0x154c4e9820b000e 0x233c001801f124a 0xa9400788008007) (w 0xc840f18dcd04e2 0x7c2a989d30002 0x3fcc01d40119146 0x274c34e8321001e)) (q (w 0x3fb2007c20b0aa6 0x3c52b82cb058e 0xc8401a86f503c6 0x25cc003869d0002) (w 0x4410580030ac6 0x22aa000c8cf003e 0x4b2000c0010396 0x233c45580010292))))))) (q (q (q (q (q (w 0xe0158c5e8003 0x1e40a81f503ed 0x261c2d2879d06b1 0x2a9c111400f9a06) (w 0x3f2a001c01f0006 0x20e4140801b0696 0xdc41b6879f0ef6 0x340c42b8553002a)) (q (w 0xb4406b842f06fe 0x32f480a8b5c8023 0x1c3d588010a02 0xdc41b687df1056) (w 0x1fb442b8b0d06fe 0x1fa2003c8530112 0x340c5c580158f22 0x193c00f401786e6))) (q (q (w 0x6413888aa8037 0x4200cc8ab003e 0x199c00f89310c46 0x7d41b680388023) (w 0x214c0738ba10fda 0xdfc4158d030f52 0x24440a684a5102a 0x3c0a481a11dba)) (q (w 0x1ce4311801100ea 0x4600f8931161a 0x2c3439c80071a7d 0x188400189031262) (w 0x124c311801f0022 0x7c01580168007 0x1e03a80010032 0xe00080030031)))) (q (q (q (w 0xfc448181970745 0x6840288edd000e 0x2c3400787df0292 0x1d400080190006) (w 0x1e00f827100fa 0x38bc68a823f04dd 0x97400b8438801f 0x3c48181270006)) (q (w 0x400c80070c42 0x7446788ab003e 0x601488ab0396 0xb14167814310cd) (w 0x2f9c00d4003803e 0x7445581cb11e6 0x402040078052 0x24c4168801d119e))) (q (q (w 0xf2007c007003e 0x240c00f800106e6 0x5e00e88cf0023 0x5c44b80bd114d) (w 0x3e00f801d001e 0xf41628f3b1675 0x7400f842f0872 0x194c006836b0002)) (q (w 0x3600080bb1206 0x1d41f88a110345 0x6a4009863b0ad6 0x194c00684db0012) (w 0x7406a80bb1206 0x26000801f005a 0x10bc43182c51329 0x2444b837309ce))))) (q (q (q (q (w 0x3c01680bb113a 0x4003801d003e 0x233c05e801e8013 0x142c2ec81e0801b) (w 0x2cec4a88cc3028a 0x400e801f00ea 0x24c400e800c801f 0x224041828a801b)) (q (w 0x266c21c85a50942 0x454000801f06e6 0x307466081fe8027 0xa00bc001005e) (w 0x26ec00580050062 0x5c30e800f2162 0x366443383a52012 0x7400f80131a06))) (q (q (w 0x1c004800d0002 0x4445540039156 0xe00e8003119e 0x340c21780150871) (w 0xc6da88cf003e 0x22ac00e8be7003a 0x173464b800a8007 0x373a002c001007e)) (q (w 0x3ddc00283cf00d6 0x422414b8027037e 0x36d486584dd119e 0x1c00e884b05aa) (w 0x3d0a000c0030002 0x47ae820b1c4e 0x36d44678297003e 0x74001884b05aa)))) (q (w 0x8c1578f5c8003 0xb546b98001192a 0xc14b884b119e 0x14801d003e) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h62 h76 h95 h96 h97 h114 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3939 u62 62) u76 76) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,Z917,(R Z1769 u33 33),Z2472⟩,⟨⟨Z310,Z3945,Z310,Z310⟩,(R u18 Z1081 18),(R u98 Z1937 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,Z1248,Z2080,(R Z3096 u59 59)⟩,⟨Z680,(R u32 Z1412 32),Z2240,Z3559⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3809,(R u65 Z117 65),(R u65 Z117 65)⟩,Z963,(R u34 Z1800 34),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z342,Z3972,Z342,Z342⟩,Z1130,(R Z1983 u55 55),Z2872⟩,⟨⟨Z528,Z4154,Z528,Z528⟩,Z1288,(R Z2115 u97 97),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z735,(R (R Z1473 u31 31) u61 61),Z2285,Z3615⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3849,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1007 82),Z1850,Z2652⟩,⟨⟨Z384,Z4039,Z384,Z384⟩,(R u95 Z1172 95),Z2025,Z2932⟩,⟨(R u12 Z569 12),(R u82 Z1331 82),(R u98 Z2160 98),Z3385⟩,⟨(R u12 Z778 12),(R (R Z1549 u96 96) u126 126),Z2333,Z3668⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3896,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1046 u17 17),Z1893,(R Z2696 u114 114)⟩,⟨⟨(R u1 Z420 1),(R (R Z4064 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1212,Z2051,Z2969⟩,⟨Z645,(R u95 Z1378 95),(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨(R u32 (R u12 Z794 12) 32),(R u32 (R Z1630 u31 31) 32),(R u63 Z2385 63),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,Z934,Z1780,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z317,Z3952,Z317,Z317⟩,(R u18 Z1094 18),(R u98 Z1944 98),Z2757⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4128,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R Z1259 u17 17),Z2091,(R (R Z3118 u123 123) u128 128)⟩,⟨Z706,(R (R Z1441 u76 76) u96 96),Z2250,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z967 u81 81),(R u34 Z1813 34),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z346,Z3979,Z346,Z346⟩,(R (R Z1151 u31 31) u55 55),Z1997,(R Z2883 u55 55)⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,(R u18 Z1299 18),(R u34 Z2122 34),Z3321⟩,⟨(R Z750 u31 31),(R u95 Z1487 95),(R Z2302 u61 61),Z3619⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3861,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1011 82),Z1867,Z2664⟩,⟨⟨Z395,Z4045,Z395,Z395⟩,Z1186,Z2031,(R (R Z2938 u59 59) u61 61)⟩,⟨Z618,Z1341,Z2170,Z3445⟩,⟨(R u12 Z782 12),(R u127 (R u95 Z1595 95) 127),Z2356,Z3683⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,Z1058,(R Z1900 u97 97),Z2719⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,Z2055,Z2995⟩,⟨Z650,(R Z1391 u123 123),(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨Z805,(R u98 Z1735 98),(R u63 Z2394 63),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z938 u17 17),Z1790,Z2488⟩,⟨⟨Z323,Z3959,Z323,Z323⟩,(R u82 Z1113 82),Z1955,Z2783⟩,⟨⟨(R u12 Z516 12),(R (R Z4132 u62 62) u126 126),(R u12 Z516 12),(R u12 Z516 12)⟩,Z1271,Z2097,(R (R Z3122 u123 123) u128 128)⟩,⟨Z719,Z1447,Z2257,Z3579⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,(R u18 Z981 18),(R u98 Z1828 98),Z2630⟩,⟨⟨Z350,Z4023,Z350,Z350⟩,Z1156,(R (R Z2009 u111 111) u119 119),Z2901⟩,⟨⟨Z556,(R (R Z4164 u62 62) u126 126),Z556,Z556⟩,Z1311,(R u34 Z2134 34),Z3327⟩,⟨Z755,(R u32 Z1502 32),(R (R Z2323 u111 111) u125 125),Z3635⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1025,(R Z1877 u33 33),(R Z2673 u50 50)⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,(R u32 Z1191 32),Z2040,Z2958⟩,⟨Z628,(R (R Z1364 u31 31) u59 59),(R Z2191 u59 59),Z3463⟩,⟨Z786,(R (R u95 Z1600 95) u96 96),Z2364,Z3696⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3909,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1069,(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1233 u96 96),Z2059,(R (R Z3016 u114 114) u126 126)⟩,⟨Z657,(R u32 Z1399 32),Z2228,Z3536⟩,⟨(R (R Z824 u76 76) u96 96),Z1746,(R u63 Z2401 63),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3801,(R u1 Z103 1),(R u1 Z103 1)⟩,Z952,(R Z1794 u97 97),(R (R (R Z2513 u17 17) u33 33) u50 50)⟩,⟨⟨Z333,Z3965,Z333,Z333⟩,(R u82 Z1120 82),Z1965,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u12 Z520 12),Z4138,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1283 u81 81),Z2106,(R u63 Z3270 63)⟩,⟨Z723,Z1464,(R Z2273 u76 76),Z3596⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3837,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z997 82),(R u98 Z1838 98),(R Z2643 u119 119)⟩,⟨⟨Z377,Z4032,Z377,Z377⟩,Z1161,Z2016,(R (R Z2909 u119 119) u128 128)⟩,⟨(R Z560 u76 76),(R u82 Z1323 82),(R u98 Z2152 98),Z3337⟩,⟨(R u95 Z764 95),(R Z1525 u62 62),(R (R Z2328 u111 111) u125 125),Z3644⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1038,Z1886,Z2681⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,(R u32 Z1199 32),Z2044,(R Z2962 u123 123)⟩,⟨Z633,Z1369,Z2198,Z3488⟩,⟨(R u12 Z790 12),(R u32 Z1623 32),(R Z2378 u126 126),Z3718⟩⟩,⟨⟨⟨Z305,Z3916,Z305,Z305⟩,(R Z1074 u81 81),(R u34 Z1917 34),Z2745⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1239,Z2067,Z3091⟩,⟨Z665,(R u12 Z1404 12),(R u12 Z2233 12),Z3542⟩,⟨(R u82 Z906 82),Z1764,Z2456,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3774,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z922,Z1777,Z2474⟩,⟨⟨Z314,Z3949,Z314,Z314⟩,(R u18 Z1083 18),(R u98 Z1938 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z492,(R (R Z4123 u62 62) u126 126),Z492,Z492⟩,Z1251,Z2083,Z3111⟩,⟨Z694,(R u32 (R u12 Z1413 12) 32),(R u12 Z2241 12),Z3560⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z964 u81 81),(R u34 Z1801 34),Z2594⟩,⟨⟨Z343,Z3975,Z343,Z343⟩,Z1132,(R Z1984 u55 55),Z2878⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,(R u18 Z1290 18),(R Z2116 u97 97),Z3317⟩,⟨(R Z747 u31 31),(R u95 Z1475 95),(R Z2297 u61 61),Z3616⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1008 82),Z1852,Z2653⟩,⟨⟨Z387,Z4040,Z387,Z387⟩,(R Z1178 u119 119),Z2027,(R (R Z2933 u59 59) u61 61)⟩,⟨(R u12 Z574 12),(R u82 Z1332 82),(R u98 Z2161 98),Z3397⟩,⟨Z779,(R (R Z1550 u96 96) u126 126),Z2342,Z3670⟩⟩,⟨⟨⟨Z275,Z3897,Z275,Z275⟩,(R Z1048 u17 17),Z1894,(R Z2697 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4103,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,Z2052,(R (R Z2990 u50 50) u62 62)⟩,⟨Z646,(R u95 Z1379 95),(R Z2218 u111 111),Z3496⟩,⟨(R u12 Z795 12),(R u32 (R Z1631 u31 31) 32),(R u63 Z2388 63),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3789,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z935,Z1781,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z318,Z3955,Z318,Z318⟩,(R u82 Z1103 82),(R u98 Z1948 98),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,(R Z1260 u17 17),Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨Z713,(R (R Z1443 u76 76) u96 96),Z2252,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u34 Z1814 34),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z347,(R (R Z3980 u62 62) u126 126),Z347,Z347⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),(R Z2884 u55 55)⟩,⟨⟨Z551,(R (R Z4161 u62 62) u126 126),Z551,Z551⟩,(R u18 Z1303 18),(R u34 Z2125 34),Z3323⟩,⟨Z751,(R Z1498 u125 125),Z2307,Z3620⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1012 82),Z1868,Z2665⟩,⟨⟨Z399,Z4046,Z399,Z399⟩,(R u32 Z1187 32),Z2033,Z2946⟩,⟨Z621,Z1343,Z2172,Z3458⟩,⟨(R u32 (R u12 Z783 12) 32),(R u127 (R u95 Z1597 95) 127),Z2357,Z3684⟩⟩,⟨⟨⟨Z288,Z3906,Z288,Z288⟩,Z1059,(R Z1901 u97 97),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1229 u96 96),Z2056,Z3001⟩,⟨Z651,Z1394,Z2223,Z3517⟩,⟨Z807,(R u98 Z1736 98),(R u63 Z2396 63),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z940 u17 17),Z1791,Z2499⟩,⟨⟨Z328,(R (R Z3960 u62 62) u126 126),Z328,Z328⟩,(R u82 Z1114 82),Z1958,Z2789⟩,⟨⟨(R u12 Z517 12),Z4135,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1277,Z2100,(R u63 Z3235 63)⟩,⟨Z720,Z1452,Z2261,Z3589⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3832,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u18 Z982 18),(R u98 Z1829 98),Z2636⟩,⟨⟨Z351,Z4024,Z351,Z351⟩,(R u95 Z1157 95),(R (R Z2010 u111 111) u119 119),Z2904⟩,⟨⟨Z557,Z4165,Z557,Z557⟩,(R u82 Z1316 82),(R u98 Z2145 98),Z3328⟩,⟨(R u95 Z756 95),(R u32 Z1503 32),(R Z2324 u111 111),Z3639⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1027,Z1880,Z2678⟩,⟨⟨Z403,Z4054,Z403,Z403⟩,Z1192,Z2041,(R (R Z2959 u123 123) u125 125)⟩,⟨Z630,(R (R Z1366 u31 31) u59 59),(R Z2193 u59 59),Z3464⟩,⟨(R u32 Z787 32),(R u32 Z1617 32),Z2368,Z3697⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3912,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1070 u81 81),(R u34 Z1910 34),Z2732⟩,⟨⟨(R u65 Z446 65),(R (R Z4113 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1234 u96 96),Z2060,(R (R Z3017 u114 114) u126 126)⟩,⟨Z659,(R u32 (R u12 Z1400 12) 32),Z2229,Z3538⟩,⟨(R (R Z828 u76 76) u96 96),Z1751,(R u63 Z2402 63),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3803,(R u1 Z104 1),(R u1 Z104 1)⟩,Z953,(R Z1795 u97 97),Z2525⟩,⟨⟨Z335,Z3969,Z335,Z335⟩,(R u82 Z1121 82),Z1971,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u12 Z522 12),Z4139,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1285 u81 81),Z2109,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z724,(R (R Z1469 u31 31) u61 61),(R Z2275 u76 76),Z3602⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3841,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u82 Z998 82),(R u98 Z1839 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z378,(R (R Z4033 u62 62) u126 126),Z378,Z378⟩,(R u95 Z1163 95),Z2019,(R (R Z2910 u119 119) u128 128)⟩,⟨(R Z561 u76 76),(R u82 Z1325 82),(R u98 Z2154 98),Z3339⟩,⟨(R u95 Z767 95),Z1532,Z2329,Z3649⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1039,Z1887,Z2682⟩,⟨⟨(R u1 Z411 1),Z4060,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1200 32),Z2045,(R (R Z2964 u123 123) u125 125)⟩,⟨Z634,Z1370,Z2200,Z3489⟩,⟨(R u32 Z791 32),(R u32 (R Z1627 u31 31) 32),(R Z2379 u126 126),Z3719⟩⟩,⟨⟨⟨Z307,(R (R Z3917 u62 62) u126 126),Z307,Z307⟩,(R Z1075 u81 81),(R u34 Z1922 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4119,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1242,Z2074,(R Z3092 u59 59)⟩,⟨Z669,(R u32 (R u12 Z1406 12) 32),Z2235,Z3543⟩,⟨(R u82 Z907 82),Z1765,Z2458,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,Z924,Z1778,Z2476⟩,⟨⟨Z315,Z3950,Z315,Z315⟩,(R u18 Z1087 18),(R u98 Z1942 98),Z2753⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,Z1254,(R Z2088 u33 33),Z3113⟩,⟨Z699,Z1424,(R u12 Z2242 12),Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z965 u81 81),(R u34 Z1802 34),Z2604⟩,⟨⟨Z344,Z3976,Z344,Z344⟩,Z1135,Z1985,(R Z2880 u55 55)⟩,⟨⟨Z530,(R (R Z4157 u62 62) u126 126),Z530,Z530⟩,(R u18 Z1293 18),Z2117,Z3318⟩,⟨(R Z748 u31 31),(R u95 Z1484 95),(R Z2299 u61 61),Z3617⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3858,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1009 82),Z1854,Z2654⟩,⟨⟨Z393,Z4041,Z393,Z393⟩,Z1182,Z2028,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u12 Z588 12),(R u82 Z1334 82),(R u98 Z2163 98),Z3399⟩,⟨(R u32 Z780 32),(R u127 (R u95 Z1592 95) 127),Z2344,Z3680⟩⟩,⟨⟨⟨Z276,Z3900,Z276,Z276⟩,Z1053,Z1898,(R Z2699 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4104,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,Z2053,(R (R Z2991 u50 50) u62 62)⟩,⟨Z647,Z1381,(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨(R u32 (R u12 Z796 12) 32),(R u34 Z1720 34),(R u63 Z2390 63),Z3735⟩⟩⟩,⟨⟨⟨⟨Z88,Z3791,Z88,Z88⟩,Z936,Z1782,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z319,Z3956,Z319,Z319⟩,(R u82 Z1107 82),(R u98 Z1949 98),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R u12 Z513 12),Z4130,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1265,Z2094,(R (R Z3120 u123 123) u128 128)⟩,⟨Z717,(R (R Z1445 u76 76) u96 96),Z2254,Z3577⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z348,Z4017,Z348,Z348⟩,(R (R Z1154 u31 31) u55 55),(R Z2006 u111 111),Z2897⟩,⟨⟨Z554,Z4162,Z554,Z554⟩,(R u18 Z1305 18),(R u34 Z2128 34),Z3324⟩,⟨Z752,Z1500,Z2309,Z3632⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1021,Z1872,(R Z2670 u50 50)⟩,⟨⟨Z400,Z4048,Z400,Z400⟩,Z1189,Z2034,Z2947⟩,⟨Z622,Z1344,Z2174,Z3460⟩,⟨(R u12 Z784 12),(R u127 (R u95 Z1598 95) 127),Z2359,Z3686⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3907,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1064,(R Z1903 u97 97),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1230 u96 96),Z2057,Z3007⟩,⟨Z652,(R u32 Z1395 32),Z2224,Z3521⟩,⟨Z812,(R u98 Z1739 98),(R u63 Z2398 63),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z941 u17 17),Z1792,(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨Z330,Z3963,Z330,Z330⟩,(R u82 Z1115 82),Z1959,Z2795⟩,⟨⟨(R u12 Z518 12),Z4136,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1280,Z2102,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z721,Z1453,Z2266,Z3591⟩⟩,⟨⟨⟨Z173,Z3833,Z173,Z173⟩,(R u18 Z983 18),(R u98 Z1836 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z352,Z4025,Z352,Z352⟩,Z1158,Z2011,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z558,(R (R Z4166 u62 62) u126 126),Z558,Z558⟩,(R u82 Z1319 82),(R u98 Z2148 98),Z3333⟩,⟨(R u95 Z758 95),Z1506,(R (R Z2325 u111 111) u125 125),Z3641⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1032,Z1881,Z2679⟩,⟨⟨Z404,Z4055,Z404,Z404⟩,(R u32 Z1196 32),Z2042,(R (R Z2960 u123 123) u125 125)⟩,⟨Z631,(R (R Z1367 u31 31) u59 59),(R Z2195 u59 59),Z3465⟩,⟨(R u12 Z788 12),(R u32 Z1618 32),Z2370,Z3706⟩⟩,⟨⟨⟨Z300,Z3913,Z300,Z300⟩,(R Z1071 u81 81),(R u34 Z1911 34),Z2733⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2063,Z3071⟩,⟨Z660,(R u32 Z1401 32),(R u12 Z2230 12),Z3539⟩,⟨(R u18 Z890 18),Z1754,Z2435,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3805,(R u65 Z115 65),(R u65 Z115 65)⟩,Z961,(R Z1796 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z336,Z3970,Z336,Z336⟩,Z1126,(R Z1979 u55 55),Z2859⟩,⟨⟨Z524,(R (R Z4140 u62 62) u126 126),Z524,Z524⟩,(R Z1286 u81 81),(R Z2112 u97 97),(R u63 Z3272 63)⟩,⟨Z726,(R (R Z1470 u31 31) u61 61),Z2276,Z3613⟩⟩,⟨⟨⟨Z194,Z3847,Z194,Z194⟩,(R u82 Z999 82),(R u98 Z1840 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z382,Z4034,Z382,Z382⟩,(R u95 Z1166 95),Z2020,Z2912⟩,⟨(R Z562 u76 76),(R u82 Z1328 82),(R u98 Z2157 98),Z3341⟩,⟨(R Z772 u111 111),Z1534,Z2330,Z3651⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1043,Z1888,Z2690⟩,⟨⟨(R u1 Z414 1),Z4061,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1202 32),Z2046,Z2965⟩,⟨Z639,(R u95 Z1372 95),Z2205,Z3491⟩,⟨Z792,(R u32 (R Z1628 u31 31) 32),(R Z2380 u126 126),Z3721⟩⟩,⟨⟨⟨Z308,Z3940,Z308,Z308⟩,Z1076,(R u98 Z1932 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,Z1245,Z2076,(R Z3093 u59 59)⟩,⟨Z670,(R u32 Z1407 32),(R u12 Z2236 12),Z3546⟩,⟨(R u82 Z910 82),Z1766,Z2459,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1779,Z2479⟩,⟨⟨Z316,Z3951,Z316,Z316⟩,(R u18 Z1089 18),(R u98 Z1943 98),Z2756⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4127,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,(R Z1256 u17 17),(R Z2089 u33 33),Z3117⟩,⟨Z701,Z1429,(R u12 Z2243 12),Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z966 u81 81),(R u34 Z1811 34),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z345,Z3977,Z345,Z345⟩,Z1141,Z1991,(R Z2881 u55 55)⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,(R u18 Z1297 18),(R u34 Z2119 34),Z3319⟩,⟨(R Z749 u31 31),(R u95 Z1485 95),(R Z2300 u61 61),Z3618⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3860,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1010 82),Z1866,Z2656⟩,⟨⟨Z394,Z4044,Z394,Z394⟩,(R u32 Z1184 32),Z2030,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u12 Z590 12),Z1337,Z2166,Z3439⟩,⟨Z781,(R u127 (R u95 Z1594 95) 127),(R Z2354 u62 62),Z3682⟩⟩,⟨⟨⟨Z277,Z3901,Z277,Z277⟩,Z1057,(R Z1899 u97 97),Z2700⟩,⟨⟨(R u1 Z424 1),Z4105,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,Z2054,Z2994⟩,⟨Z648,(R u95 Z1384 95),(R (R Z2221 u111 111) u123 123),Z3500⟩,⟨(R u32 Z797 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2392 63),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3792,(R u1 Z89 1),(R u1 Z89 1)⟩,Z937,Z1789,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z320,Z3957,Z320,Z320⟩,(R u82 Z1109 82),(R u98 Z1950 98),Z2782⟩,⟨⟨(R u12 Z515 12),Z4131,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1268,Z2096,(R Z3121 u123 123)⟩,⟨Z718,(R (R Z1446 u76 76) u96 96),Z2255,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),(R u98 Z1827 98),Z2623⟩,⟨⟨Z349,Z4022,Z349,Z349⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),Z2898⟩,⟨⟨Z555,Z4163,Z555,Z555⟩,(R u18 Z1306 18),(R u34 Z2131 34),Z3325⟩,⟨(R u95 Z753 95),(R u32 Z1501 32),Z2320,Z3633⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1023,(R Z1875 u33 33),(R Z2671 u50 50)⟩,⟨⟨Z401,(R (R Z4049 u62 62) u126 126),Z401,Z401⟩,(R u32 Z1190 32),Z2039,Z2948⟩,⟨Z626,(R (R Z1363 u31 31) u59 59),Z2179,Z3462⟩,⟨(R u32 Z785 32),(R u127 (R u95 Z1599 95) 127),Z2362,Z3688⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3908,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1065,Z1905,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4111,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1232 u96 96),Z2058,(R (R Z3012 u114 114) u126 126)⟩,⟨Z653,Z1398,Z2226,Z3524⟩,⟨Z818,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2399 63),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3800,(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,(R Z1793 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨Z331,Z3964,Z331,Z331⟩,(R u82 Z1119 82),Z1962,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u12 Z519 12),Z4137,(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1282 u81 81),Z2103,(R u63 Z3269 63)⟩,⟨Z722,Z1455,(R Z2271 u76 76),Z3595⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3835,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u18 Z985 18),(R u98 Z1837 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,(R u95 Z1160 95),Z2013,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z559 u76 76),(R (R Z4167 u62 62) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u82 Z1322 82),(R u98 Z2151 98),Z3335⟩,⟨(R u95 Z762 95),(R u32 Z1512 32),(R (R Z2326 u111 111) u125 125),Z3642⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1037,Z1882,Z2680⟩,⟨⟨Z405,Z4056,Z405,Z405⟩,(R u32 Z1197 32),Z2043,(R (R Z2961 u123 123) u125 125)⟩,⟨Z632,(R u95 Z1368 95),(R Z2196 u59 59),Z3467⟩,⟨(R u32 (R u12 Z789 12) 32),(R u32 Z1620 32),(R Z2376 u126 126),Z3716⟩⟩,⟨⟨⟨Z302,Z3914,Z302,Z302⟩,(R Z1072 u81 81),(R u34 Z1916 34),Z2736⟩,⟨⟨(R u65 Z449 65),Z4115,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,Z2064,Z3085⟩,⟨Z664,Z1403,(R u12 Z2232 12),Z3540⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1763,Z2446,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3806,(R u65 Z116 65),(R u65 Z116 65)⟩,Z962,Z1799,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z341,Z3971,Z341,Z341⟩,Z1129,(R Z1982 u55 55),Z2871⟩,⟨⟨Z525,Z4153,Z525,Z525⟩,(R Z1287 u81 81),(R Z2114 u97 97),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z729,(R (R Z1471 u31 31) u61 61),Z2283,Z3614⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3848,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1000 82),(R u98 Z1841 98),Z2647⟩,⟨⟨Z383,Z4038,Z383,Z383⟩,Z1167,Z2021,Z2922⟩,⟨(R Z563 u76 76),(R u82 Z1329 82),(R u98 Z2158 98),Z3380⟩,⟨Z777,(R (R Z1548 u96 96) u126 126),Z2331,Z3661⟩⟩,⟨⟨⟨Z244,Z3886,Z244,Z244⟩,(R Z1044 u17 17),Z1892,Z2691⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1205,Z2047,Z2968⟩,⟨Z643,(R u95 Z1373 95),Z2211,Z3493⟩,⟨(R u32 Z793 32),(R u32 (R Z1629 u31 31) 32),(R Z2381 u126 126),Z3722⟩⟩,⟨⟨⟨Z309,Z3944,Z309,Z309⟩,(R u18 Z1077 18),(R u98 Z1936 98),(R Z2749 u119 119)⟩,⟨⟨(R u12 Z471 12),Z4121,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1247,Z2077,(R Z3094 u59 59)⟩,⟨Z671,(R u32 (R u12 Z1411 12) 32),(R u12 Z2239 12),Z3553⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1768 u33 33),Z2460,Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
