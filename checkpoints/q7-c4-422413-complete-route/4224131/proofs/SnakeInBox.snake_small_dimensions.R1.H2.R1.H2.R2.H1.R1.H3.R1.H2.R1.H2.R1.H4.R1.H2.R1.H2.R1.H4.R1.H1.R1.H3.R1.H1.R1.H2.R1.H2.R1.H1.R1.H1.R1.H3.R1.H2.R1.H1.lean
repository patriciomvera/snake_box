import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123159127523406) (lf 90119) (lf 90119)) (lf 864788446912544936) (lf 66526426882133) (lf 3522871)) (node (lf 10403111059) (lf 94300641405253634983526424) (lf 6376087631) (lf 3457387)) (node (lf 50029859676187) (lf 1663171) (lf 1630361895557480490) (lf 105563585773596)) (node (lf 100616656707719) (lf 5302214727) (lf 14020102025498824769596) (lf 13087653934))) (node (node (node (lf 4764917767) (lf 14362230870) (lf 4764917767) (lf 4764917767)) (lf 4094107701) (lf 136903762043081) (lf 3342661)) (node (lf 954862087250813074) (lf 136901614182553) (lf 63229100089443) (lf 3375481)) (node (lf 8117414157133615939732) (lf 47834057990151) (lf 16175169768) (lf 1335326)) (node (lf 15637749927) (lf 925793) (lf 3187075) (lf 113261912113206))) (node (node (node (lf 11476770955) (lf 131956428636256) (lf 11476770955) (lf 11476770955)) (lf 31339772796951) (lf 50033349713947) (lf 3342675)) (node (lf 47830836371463) (lf 1548349) (lf 1612345298024710182) (lf 3408255)) (node (lf 123158188531868) (lf 8486466154191170060422) (lf 68727329415253) (lf 16643981342)) (node (lf 7315234859) (lf 1744981) (lf 3244315) (lf 12885639232))) (node (node (node (lf 95667109314694) (lf 15435907174) (lf 95667109314694) (lf 95667109314694)) (lf 1515577) (lf 53332555767837) (lf 3408225)) (node (lf 3825410071) (lf 1441222253865304120) (lf 132506789404841) (lf 117657945423896)) (node (lf 1876137) (lf 112163810721930) (lf 13872528070709319761976) (lf 15033720928)) (node (lf 97318524510375) (lf 9003002018649834406036) (lf 3244331) (lf 15033983072)))) (node (node (node (node (lf 1138823) (lf 13825294414) (lf 1138823) (lf 1138823)) (lf 63225610018867) (lf 66526426882073) (lf 3375425)) (node (lf 14161436819) (lf 106115288719529) (lf 6375989279) (lf 3408241)) (node (lf 10404368996933625331722) (lf 1646787) (lf 68726792478797) (lf 117658213859356)) (node (lf 127005338427527) (lf 13893189774) (lf 8658067577) (lf 123156980039726))) (node (node (node (lf 13355835527) (lf 827482) (lf 13355835527) (lf 13355835527)) (lf 12685058227) (lf 123709622493337) (lf 3342663)) (node (lf 17044108140563) (lf 9150418326558640242840) (lf 893029) (lf 3473785)) (node (lf 157232243359766) (lf 12027736546106338197510) (lf 132506990739632) (lf 548894)) (node (lf 1044936280432255142) (lf 63227757764691) (lf 3293443) (lf 12214640694))) (node (node (node (lf 13624270987) (lf 15435874405) (lf 13624270987) (lf 13624270987)) (lf 1396146674501828630) (lf 12765570287405265141786) (lf 3473751)) (node (lf 118207768879251) (lf 68723570810909) (lf 127558852591782) (lf 3539327)) (node (lf 417827) (lf 127557845983430) (lf 136905641074869) (lf 12214255651)) (node (lf 15906218155) (lf 7852466261) (lf 3408159) (lf 126456722931776))) (node (node (node (lf 1204243) (lf 15436054630) (lf 1204243) (lf 1204243)) (lf 35737953558569) (lf 68725718556701) (lf 3539297)) (node (lf 101715631349911) (lf 106115557171361) (lf 136905372803241) (lf 15369175064)) (node (lf 1026919682631073954) (lf 6241755211) (lf 136905574121656) (lf 1335402)) (node (lf 792729753094504590) (lf 12617996333166656798742) (lf 3440943) (lf 868419)))) (node (node (node (node (lf 1204363) (lf 13825441870) (lf 1204363) (lf 1204363)) (lf 100617462112403) (lf 66526963769369) (lf 3506497)) (node (lf 86321931657363) (lf 136901614297257) (lf 123709890961569) (lf 3359091)) (node (lf 1286173) (lf 1745097) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 8486322021408760414342) (lf 7583948877) (lf 8658034801) (lf 11677810734))) (node (node (node (lf 204807) (lf 16107044954) (lf 204807) (lf 204807)) (lf 12416622741) (lf 136904298930329) (lf 3342667)) (node (lf 30238650343447) (lf 1548467) (lf 1941733) (lf 3219847)) (node (lf 157236471259158) (lf 113812943986823) (lf 1666395641519816786) (lf 737310)) (node (lf 10994466657705893576714) (lf 63227757748243) (lf 3482023) (lf 131953610063926))) (node (node (node (lf 7453250302387237781643) (lf 16107044965) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101717107957911) (lf 68725987057755) (lf 3359067)) (node (lf 118209782145171) (lf 12953559221) (lf 62129454243881) (lf 10200834072)) (node (lf 1466531) (lf 58829979639883) (lf 2039929) (lf 1597603)) (node (lf 15906349229) (lf 16443416787) (lf 3522847) (lf 136352327729216))) (node (node (node (lf 3422773267) (lf 1015914) (lf 3422773267) (lf 3422773267)) (lf 66524279136297) (lf 123160135106764) (lf 3457383)) (node (lf 828750302635278484) (lf 106115490054304) (lf 8855486620552901755048) (lf 10201481240)) (node (lf 56628540153895) (lf 7315628109) (lf 1121530463204868280) (lf 1335410)) (node (lf 96218677297294) (lf 119311441649815) (lf 3162419) (lf 933955)))) (node (node (node (node (lf 1597587) (lf 15369683030) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 119311441764505) (lf 3195205)) (node (lf 117110136283283) (lf 136901614280857) (lf 15101296800) (lf 3539315)) (node (lf 1279072873654468628) (lf 1876181) (lf 1974385) (lf 10469916700)) (node (lf 7046766631) (lf 925775) (lf 8657969217) (lf 11677958190))) (node (node (node (lf 5033385995) (lf 15033213024) (lf 5033385995) (lf 5033385995)) (lf 16443154581) (lf 9150562459341049888920) (lf 3211601)) (node (lf 47832447000599) (lf 1466539) (lf 57731273252903) (lf 3441021)) (node (lf 123708011454621) (lf 127007486173319) (lf 2007157) (lf 15435874334)) (node (lf 11745452171) (lf 117661972979906) (lf 3424531) (lf 12885450816))) (node (node (node (lf 94568470126730) (lf 16643981413) (lf 94568470126730) (lf 94568470126730)) (lf 101167352135846) (lf 68725718605901) (lf 3490139)) (node (lf 963870386017198226) (lf 12684992669) (lf 13282196222757368004648) (lf 105563317338136)) (node (lf 1417379) (lf 99740291179273090748661770) (lf 66527500640313) (lf 14362632278)) (node (lf 166029410254886) (lf 14564368533) (lf 3309861) (lf 14362894422))) (node (node (node (lf 10134659219) (lf 16643981426) (lf 10134659219) (lf 10134659219)) (lf 66524279119897) (lf 6510338139) (lf 3309929)) (node (lf 972878685320454292) (lf 614467) (lf 59930564976683) (lf 10469269532)) (node (lf 56628540137479) (lf 15906611405) (lf 68727329366077) (lf 1335420)) (node (lf 132503030849705) (lf 118761685827734) (lf 3359031) (lf 1015875))))) (node (node (node (node (node (lf 286727) (lf 13825253454) (lf 286727) (lf 286727)) (lf 1080961229026328744) (lf 48934106603545) (lf 3211577)) (node (lf 12013723795) (lf 106115288719541) (lf 6376087583) (lf 3309933)) (node (lf 50029859659795) (lf 1728707) (lf 1941613) (lf 10469531676)) (node (lf 127005875314855) (lf 1504253957890457670) (lf 14020102025498287898684) (lf 113261375242286))) (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 7852204085) (lf 119311441666201) (lf 3162439)) (node (lf 954862087519248530) (lf 7084382990303170461848) (lf 125359560868002) (lf 3408249)) (node (lf 8117414157133615939724) (lf 56630151012359) (lf 132506990739632) (lf 11677319198)) (node (lf 12416589993) (lf 1513271053890732108) (lf 3195139) (lf 117659958689846))) (node (node (node (lf 13624254603) (lf 15033319520) (lf 13624254603) (lf 13624254603)) (lf 31339772698647) (lf 12765570287955625001034) (lf 3359063)) (node (lf 47832447049751) (lf 68723839311925) (lf 128108608413863) (lf 3441023)) (node (lf 123158188531864) (lf 14564270279) (lf 68727329415221) (lf 1015838)) (node (lf 7315365933) (lf 5973385299) (lf 3375389) (lf 123158187999296))) (node (node (node (lf 113259295359110) (lf 131956831289446) (lf 113259295359110) (lf 113259295359110)) (lf 35737953558581) (lf 68725987057741) (lf 3440993)) (node (lf 48932092846103) (lf 1441222253865304120) (lf 136904835915977) (lf 10201284632)) (node (lf 1482925) (lf 113263322349706) (lf 136905641238745) (lf 15435874339)) (node (lf 97318524510351) (lf 1761367) (lf 3309867) (lf 1876163)))) (node (node (node (node (lf 1204359) (lf 131955220676686) (lf 1204359) (lf 1204359)) (lf 63225610002451) (lf 66526963769429) (lf 3408193)) (node (lf 7748434236364146507923) (lf 106115288719513) (lf 1843297) (lf 3441009)) (node (lf 10537361555) (lf 1679555) (lf 68726792478765) (lf 10469720092)) (node (lf 127005875298439) (lf 13893157006) (lf 8658067569) (lf 11677769774))) (node (node (node (lf 11208417415) (lf 1876058) (lf 11208417415) (lf 11208417415)) (lf 12148170901) (lf 136903762026649) (lf 3162443)) (node (lf 30238247673875) (lf 9150449853405433495704) (lf 958565) (lf 3506553)) (node (lf 1288081172555055126) (lf 12027736550504384708614) (lf 64329148555347) (lf 1597470)) (node (lf 1400875) (lf 63228026200147) (lf 3326211) (lf 15369420854))) (node (node (node (lf 11476885643) (lf 15436914790) (lf 11476885643) (lf 11476885643)) (lf 1396146674501730326) (lf 1810525) (lf 3490135)) (node (lf 100615582834823) (lf 68723570745373) (lf 127008761233574) (lf 3309953)) (node (lf 811043) (lf 1663051) (lf 136355885383892) (lf 12215148598)) (node (lf 12685025453) (lf 7852499029) (lf 3440927) (lf 12885770304))) (node (node (node (lf 1812127763) (lf 16107044970) (lf 1812127763) (lf 1812127763)) (lf 35737953558553) (lf 68725718491165) (lf 3359079)) (node (lf 119307817394327) (lf 106115557105825) (lf 132506789159081) (lf 126454038577176)) (node (lf 1368103) (lf 7315497035) (lf 136905573990584) (lf 16107044899)) (node (lf 96768768688294) (lf 12617996332616565440534) (lf 3457327) (lf 1597546)))) (node (node (node (node (lf 1335435) (lf 14362034262) (lf 1335435) (lf 1335435)) (lf 12148170899) (lf 12691900403601495457816) (lf 3522881)) (node (lf 99516071190675) (lf 136901614297241) (lf 15101296856) (lf 3391859)) (node (lf 33537051025429) (lf 1876169) (lf 132507057627309) (lf 126454307012636)) (node (lf 1384489) (lf 647245) (lf 8658034785) (lf 131953073193006))) (node (node (node (lf 335897) (lf 933978) (lf 335897) (lf 335897)) (lf 16443187381) (lf 136903761928345) (lf 3457359)) (node (lf 47830836387863) (lf 1548459) (lf 2007269) (lf 3375485)) (node (lf 1288081172555055126) (lf 127008023060679) (lf 1666395641519816754) (lf 15033171998)) (node (lf 11745468587) (lf 63228026183699) (lf 3514795) (lf 12214747190))) (node (node (node (lf 95118293049483) (lf 16108003440) (lf 95118293049483) (lf 95118293049483)) (lf 101717107859607) (lf 53332555816989) (lf 3391835)) (node (lf 118209782145159) (lf 12953559213) (lf 66527500754985) (lf 10939990040)) (node (lf 1859747) (lf 50033081278475) (lf 66528306077785) (lf 13825064995)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 3178789) (lf 12885917760))) (node (node (node (lf 5570256915) (lf 16107061360) (lf 5570256915) (lf 5570256915)) (lf 66524279136281) (lf 123160135106716) (lf 3506535)) (node (lf 972865490711134356) (lf 106115489988768) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 30239724199943) (lf 14832738507) (lf 70926889558125) (lf 16643981347)) (node (lf 106114751783085) (lf 118211661586583) (lf 3277107) (lf 1597554)))) (node (node (node (node (lf 873787397950750854) (lf 126458199326806) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825639475) (lf 123709622509769) (lf 3227973)) (node (lf 99516339658901) (lf 106115288604825) (lf 15101264032) (lf 3277173)) (node (lf 1279072875734867994) (lf 1026937276964864194) (lf 7584194665) (lf 136349911810076)) (node (lf 7046897705) (lf 7584096333) (lf 8657838145) (lf 105565330604086))) (node (node (node (lf 5033517067) (lf 15369764960) (lf 5033517067) (lf 5033517067)) (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3293521)) (node (lf 30238650327059) (lf 1466523) (lf 1612345848116297798) (lf 3539325)) (node (lf 123708011454617) (lf 127008023044231) (lf 68727597867123) (lf 868382)) (node (lf 783720904639398026) (lf 963886882651390098) (lf 3375385) (lf 13087801408))) (node (node (node (lf 112161729912970) (lf 16644874360) (lf 112161729912970) (lf 112161729912970)) (lf 101167352135830) (lf 51133398229021) (lf 3539291)) (node (lf 963870386017198214) (lf 106115557138589) (lf 13282196226605860028456) (lf 10201096216)) (node (lf 1482915) (lf 99740291233316286277107722) (lf 13872528070710125199448) (lf 737315)) (node (lf 20267261994) (lf 16443482325) (lf 3326245) (lf 737347))) (node (node (node (lf 10403094675) (lf 1015922) (lf 10403094675) (lf 10403094675)) (lf 35737953443865) (lf 6510338135) (lf 3342697)) (node (lf 1269787) (lf 680003) (lf 1630362445917470794) (lf 10940022812)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 68726792364093) (lf 100067235512366)) (node (lf 132504104607919) (lf 118211594469526) (lf 3408183) (lf 1597564))))) (node (node (node (node (node (lf 548871) (lf 15369617486) (lf 548871) (lf 548871)) (lf 1080969475564863656) (lf 66526963769431) (lf 3277117)) (node (lf 14161207443) (lf 101717107974297) (lf 6376054863) (lf 3285391)) (node (lf 50029859659787) (lf 1859779) (lf 68727060930667) (lf 13087506460)) (node (lf 100617059360903) (lf 13893189830) (lf 1056863) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 14362312790) (lf 10134610055) (lf 10134610055)) (lf 7852236853) (lf 136903762043033) (lf 3211591)) (node (lf 954862087519273109) (lf 9150449853405433594024) (lf 827491) (lf 3424633)) (node (lf 8117414155484147122316) (lf 56630687883271) (lf 16175169712) (lf 12214255646)) (node (lf 15637815465) (lf 1728595) (lf 3227907) (lf 12214550582))) (node (node (node (lf 10403045515) (lf 136354475212896) (lf 10403045515) (lf 10403045515)) (lf 30239992635415) (lf 12765570287955625000986) (lf 3408215)) (node (lf 47832446984199) (lf 68723839311917) (lf 127558852821190) (lf 3473791)) (node (lf 319523) (lf 15638012103) (lf 112434528969722038816768052) (lf 11677319203)) (node (lf 11879686315) (lf 6241820755) (lf 3391773) (lf 12885729344))) (node (node (node (lf 113261375774858) (lf 15435972710) (lf 113261375774858) (lf 113261375774858)) (lf 31339772813337) (lf 53332555702301) (lf 3490145)) (node (lf 10330573028832560988180) (lf 175930450911292) (lf 136904835915945) (lf 123155503644696)) (node (lf 1876141) (lf 1679437) (lf 136904835801273) (lf 15436374118)) (node (lf 97318524477583) (lf 12617996333166656897094) (lf 3326251) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 13825359950) (lf 1335431) (lf 1335431)) (lf 11289650596080848748562) (lf 53332287332377) (lf 3440961)) (node (lf 15944596496403) (lf 136902151184567) (lf 6510321753) (lf 3457393)) (node (lf 10537361547) (lf 1745091) (lf 68727060930637) (lf 123155772080156)) (node (lf 6715398561535624495238) (lf 113813011087502) (lf 8658067553) (lf 15369355310))) (node (node (node (lf 13355901063) (lf 15435874394) (lf 13355901063) (lf 13355901063)) (lf 16443154611) (lf 136904298930377) (lf 3244363)) (node (lf 47830433718291) (lf 9150449853405299277976) (lf 1876195) (lf 3539321)) (node (lf 1288081172555055126) (lf 118211393167559) (lf 64329148424243) (lf 13825064990)) (node (lf 58827026571307) (lf 63228026216531) (lf 3350935) (lf 126456051843126))) (node (node (node (lf 13624369291) (lf 868453) (lf 13624369291) (lf 13624369291)) (lf 1396146124410372118) (lf 53332555817045) (lf 3539287)) (node (lf 118207768879239) (lf 11658900736126696718380) (lf 1908841) (lf 85772107743256)) (node (lf 1368227) (lf 50033081294923) (lf 136355885383860) (lf 12885426211)) (node (lf 11879686285) (lf 14564368595) (lf 3473695) (lf 131954281152576))) (node (node (node (lf 3422740499) (lf 933994) (lf 3422740499) (lf 3422740499)) (lf 66524816023607) (lf 123709890928797) (lf 3408231)) (node (lf 119307817394325) (lf 106115288670369) (lf 136904835670185) (lf 10201415704)) (node (lf 30239724216359) (lf 761933) (lf 1121530463204868280) (lf 16107462768)) (node (lf 96768768688270) (lf 119311441748167) (lf 3506479) (lf 16107044931)))) (node (node (node (node (lf 1597579) (lf 123159664394326) (lf 1597579) (lf 1597579)) (lf 12282388627) (lf 123709622509781) (lf 3547567)) (node (lf 117108257235091) (lf 106115288703129) (lf 123709823844512) (lf 3424627)) (node (lf 51131384569883) (lf 1745101) (lf 131957302001836) (lf 10469851164)) (node (lf 3825541159) (lf 7584096335) (lf 8658034753) (lf 11677876270))) (node (node (node (lf 1138699) (lf 16643981402) (lf 1138699) (lf 1138699)) (lf 12685058197) (lf 9150593986187843240136) (lf 3490127)) (node (lf 30238247673863) (lf 1548443) (lf 1892455) (lf 3391869)) (node (lf 106113677893785) (lf 127008023109831) (lf 1666395641519685682) (lf 827422)) (node (lf 96218878664843) (lf 102157552558725185994768402) (lf 3547567) (lf 136351656640566))) (node (node (node (lf 112710479093899) (lf 933989) (lf 112710479093899) (lf 112710479093899)) (lf 100617327796375) (lf 68725718605909) (lf 3440987)) (node (lf 819738705199775878) (lf 12953559197) (lf 66528037642281) (lf 95667712540696)) (node (lf 10773348927599370633250) (lf 58829979607051) (lf 66528306077753) (lf 13825761358)) (node (lf 1433647) (lf 14832836821) (lf 3195173) (lf 13826023502))) (node (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 35737953542169) (lf 123160135041180) (lf 3178857)) (node (lf 972878684850667668) (lf 106115221553312) (lf 9150666052578913616040) (lf 10201563160)) (node (lf 56628540203047) (lf 15906480331) (lf 70926889361469) (lf 16644333688)) (node (lf 132503030849709) (lf 118761685926086) (lf 3309875) (lf 16643981379)))) (node (node (node (node (lf 1105927) (lf 14362165334) (lf 1105927) (lf 1105927)) (lf 4094074931) (lf 136904298930391) (lf 3260741)) (node (lf 117108525703317) (lf 136902151184553) (lf 123709823844512) (lf 3309941)) (node (lf 121508719730837) (lf 1630279) (lf 1657395039200706664) (lf 10469998620)) (node (lf 11879653543) (lf 794701) (lf 116061638501487749844697152) (lf 12214362166))) (node (node (node (lf 9597722763) (lf 126458870415456) (lf 9597722763) (lf 9597722763)) (lf 1499191) (lf 51133398278171) (lf 3162451)) (node (lf 47830836371475) (lf 1400987) (lf 1612345848116297766) (lf 3359103)) (node (lf 105563922071704) (lf 7896134315035445444742) (lf 66528306159701) (lf 16107044894)) (node (lf 1417261) (lf 116562394103954) (lf 3424537) (lf 113262583201856))) (node (node (node (lf 113811198697611) (lf 1015909) (lf 113811198697611) (lf 113811198697611)) (lf 101167352037526) (lf 68725718605853) (lf 3318163)) (node (lf 963870385950048390) (lf 106115557073053) (lf 136905372803303) (lf 13087473688)) (node (lf 1417385) (lf 113813212455051) (lf 13872528070710125199416) (lf 1335386)) (node (lf 20267261990) (lf 14832803989) (lf 3309863) (lf 1597530))) (node (node (node (lf 12013707411) (lf 16644014200) (lf 12013707411) (lf 12013707411)) (lf 66524816023593) (lf 6510338079) (lf 3359083)) (node (lf 17044376608787) (lf 811075) (lf 1630362445917470762) (lf 95667980976156)) (node (lf 100617059377319) (lf 1062970472097464460) (lf 14020102025498824900700) (lf 105564793733166)) (node (lf 132504104607917) (lf 1777753) (lf 3424567) (lf 117661569302606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126457662455886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466419) (lf 53332287348761) (lf 3350935)) (node (lf 14161240211) (lf 136901614297269) (lf 6376054815) (lf 3375473)) (node (lf 10404098780955983101962) (lf 1459221260487196738) (lf 62129722712109) (lf 113260167282716)) (node (lf 127005875364007) (lf 113813011087502) (lf 25636634718) (lf 11677679662))) (node (node (node (lf 11208351879) (lf 15033172058) (lf 11208351879) (lf 11208351879)) (lf 12416622771) (lf 136904298930389) (lf 3293511)) (node (lf 1237015) (lf 9150449853405433594008) (lf 860261) (lf 3449251)) (node (lf 8117414157133615890572) (lf 12027664488512300269574) (lf 16175136944) (lf 12885426206)) (node (lf 15637881001) (lf 50033618231379) (lf 3260675) (lf 123157516910646))) (node (node (node (lf 11476787339) (lf 15033401440) (lf 11476787339) (lf 11476787339)) (lf 1396146674501828646) (lf 12765570287955624935450) (lf 3424599)) (node (lf 100615582834835) (lf 68723839311901) (lf 127558852821158) (lf 3506559)) (node (lf 352291) (lf 15638143177) (lf 112434676557187076642734132) (lf 11678277678)) (node (lf 12684992683) (lf 7852433491) (lf 3359007) (lf 15369502784))) (node (node (node (lf 113261375774854) (lf 136354877866086) (lf 113261375774854) (lf 113261375774854)) (lf 66524279136309) (lf 68725987057693) (lf 3514795)) (node (lf 101715094462613) (lf 175930450911288) (lf 136905372803273) (lf 10201374744)) (node (lf 1876149) (lf 630859) (lf 136905574121688) (lf 868387)) (node (lf 96218744414351) (lf 12617996333166656897046) (lf 3408175) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 136353267253326) (lf 1597575) (lf 1597575)) (lf 12282405043) (lf 66526426865689) (lf 3473729)) (node (lf 46731190542357) (lf 101717107875993) (lf 12987084341976450695256) (lf 3482023)) (node (lf 85772310036618) (lf 1679561) (lf 68727060930605) (lf 10469810204)) (node (lf 8486285992611741450374) (lf 6510207053) (lf 8658067521) (lf 126455514972206))) (node (node (node (lf 13356032135) (lf 868442) (lf 13356032135) (lf 13356032135)) (lf 12685090997) (lf 123709622395033) (lf 3293515)) (node (lf 17044108140551) (lf 12685041835) (lf 1908965) (lf 3187075)) (node (lf 157236471259162) (lf 127007486189767) (lf 63228563054643) (lf 14362001438)) (node (lf 58827026554891) (lf 50033618214931) (lf 3449251) (lf 12214681654))) (node (node (node (lf 13624500363) (lf 1876074) (lf 13624500363) (lf 13624500363)) (lf 101717107957927) (lf 53332555817037) (lf 3211609)) (node (lf 118209782161559) (lf 11658900734476825231388) (lf 66528037642343) (lf 10200793112)) (node (lf 1400995) (lf 58829979623499) (lf 134705476960436) (lf 12886237248)) (node (lf 15906250925) (lf 14832804051) (lf 3490079) (lf 12885835840))) (node (node (node (lf 5570224147) (lf 16643981418) (lf 5570224147) (lf 5570224147)) (lf 31339772715033) (lf 123709890863261) (lf 3424615)) (node (lf 119309428072601) (lf 106115490054320) (lf 9150666052579048063176) (lf 131951596797976)) (node (lf 56628003282983) (lf 893005) (lf 136904768684216) (lf 933923)) (node (lf 96768768655502) (lf 119311441748119) (lf 3522863) (lf 16107724912)))) (node (node (node (node (lf 1335443) (lf 14362124374) (lf 1335443) (lf 1335443)) (lf 819754100241744018) (lf 136903762043093) (lf 3178821)) (node (lf 99516339626131) (lf 136902151184565) (lf 123709823844512) (lf 3506547)) (node (lf 1279055281468424212) (lf 1876173) (lf 130307430383788) (lf 131951865233436)) (node (lf 335911) (lf 794703) (lf 8657969249) (lf 136351119769646))) (node (node (node (lf 2885902347) (lf 1015898) (lf 2885902347) (lf 2885902347)) (lf 16443220149) (lf 8265118743802991411352) (lf 3178833)) (node (lf 47830433718279) (lf 12013887643) (lf 57731273482311) (lf 3416479)) (node (lf 123705863938201) (lf 118211393151111) (lf 1666395090623021106) (lf 1875998)) (node (lf 11611234443) (lf 118211795902611) (lf 3383707) (lf 12214829110))) (node (node (node (lf 112711552966797) (lf 1876082) (lf 112711552966797) (lf 112711552966797)) (lf 828762948696850582) (lf 51133398294557) (lf 3473755)) (node (lf 963853893275631750) (lf 12685058205) (lf 13282160193960349040680) (lf 100065759117336)) (node (lf 1384611) (lf 99739700883462732043010058) (lf 66528305946681) (lf 14362001443)) (node (lf 166029410254886) (lf 16443449557) (lf 3260709) (lf 14362001475))) (node (node (node (lf 82814444134824463330082835) (lf 16107143280) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 66524816023605) (lf 121510263619740) (lf 3211625)) (node (lf 972878685320454294) (lf 581699) (lf 59930565173323) (lf 10469228572)) (node (lf 56628003266567) (lf 13758980237) (lf 68727329366109) (lf 1015843)) (node (lf 106114751783081) (lf 118761685926038) (lf 3326259) (lf 16644595832)))) (node (node (node (node (lf 2617434119) (lf 131955757547606) (lf 2617434119) (lf 2617434119)) (lf 7852171315) (lf 123709622509721) (lf 3293509)) (node (lf 954848893111279762) (lf 136902151184537) (lf 1859683) (lf 3252619)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 132507057856689) (lf 286750)) (node (lf 12416524455) (lf 925773) (lf 3162371) (lf 13087719478))) (node (node (node (lf 10403029131) (lf 15033253984) (lf 10403029131) (lf 10403029131)) (lf 31339772796967) (lf 51133398212635) (lf 3293523)) (node (lf 30238650327047) (lf 103366039781530) (lf 1612345848116068390) (lf 3383707)) (node (lf 123156108116120) (lf 8486430125394151096454) (lf 66528306159669) (lf 933918)) (node (lf 4094009387) (lf 117661905731730) (lf 3522841) (lf 117660629778496))) (node (node (node (lf 113811198697607) (lf 1876092) (lf 113811198697607) (lf 113811198697607)) (lf 100617260679318) (lf 68725987057749) (lf 3375457)) (node (lf 1253401) (lf 1581121) (lf 132506789404873) (lf 113259898847256)) (node (lf 1482921) (lf 113263389532354) (lf 13872528070710125068344) (lf 15033172003)) (node (lf 166029410254886) (lf 16443416725) (lf 3162411) (lf 15033172035))) (node (node (lf 14161191059) (lf 66524816023577) (lf 6376087639) (lf 3391851)) (node (lf 17044376608779) (lf 1630403) (lf 1630362445917274154) (lf 100066027552796)) (node (lf 127005338443943) (lf 1695823) (lf 14020102025498824900668) (lf 11677491246)) (node (lf 132504104607913) (lf 53332287348821) (lf 3473719) (lf 13825163342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21d44228395101d 0x19ae35f866a90ff 0x1824440c6bf0b8d 0x1a9c2f44883825a) (w 0xe22443c66f110b 0x133c4224889808e 0x1044375488b907a 0x223e35f8608911b)) (q (w 0x21d442084110ddd 0x224e02380609123 0x172a309c5b50c25 0x20f244ac66f0d4e) (w 0x1842446c867111a 0x225e2e782e70b66 0x183444cc6a70d49 0x2276173855d1137))) (q (q (w 0x227e35286a70d15 0xc6a450c0250715 0x1a9c33144238846 0x156a352c6a50cc7) (w 0x220432f48a3899e 0x16dc35e8586914b 0x22a635f86a0914f 0x197c455c6bf0d79)) (q (w 0x19ac35048ad8b0e 0x22be26788a30976 0x19c2458c3a10e79 0x22d626088b38b62) (w 0x161c455c8ab0d41 0x1a842ae48b79146 0x22a645485f89173 0xe1245dc3f30709)))) (q (q (q (w 0x98412d48bd863a 0x230619a8384917f 0xe2a461c1a109e9 0xe8443548c58092) (w 0x1aae2d986aa918f 0x1742464c0450711 0x5d40ec48cb8b6a 0x21d41d08844919b)) (q (w 0x23461d08830919f 0x1b22469c6c70b0d 0x23562e885870b6a 0x235e2f5868f0b99) (w 0x1cc246cc31d0715 0x1cca46dc47908fa 0x236e46d88270906 0x237640983351059))) (q (q (w 0x13ca2f8c6af0be1 0xe1246fc3450986 0x227c28e48e186ba 0x162428284cf0ac2) (w 0x2396058813091c7 0x131a473c13b0931 0x10942b748e9830e 0x23b6217849a91d7)) (q (w 0x23be3ec87590035 0x19922dbc5b70d65 0x184630886658cce 0x15c2478c68f0c65) (w 0x12cc42d829f0862 0x7fc17a48f3895e 0x18d6333863491eb 0x171a2d7c5af0bf9))))) (q (q (q (q (w 0x1adc30545b78b6e 0x23de17285c78d6a 0x194247cc47f0e61 0x163c42346518d7e) (w 0x1f743ae801a91f7 0x23f6085810d0ebb 0x6a47fc6510d65 0x6a480c7790ff6)) (q (w 0x6a3a7c7bb0e9e 0x18823b0c7610fc2 0x240e2ed83070b5a 0x108a361c6c30b0d) (w 0x16c42f544198832 0x17e635f85f88847 0x1822355c6ab0abd 0x191a482c24b0bf2))) (q (q (w 0x24262e589078d4e 0x1afc321490b87d2 0x172a486c6a10c87 0x20406e490f8b5e) (w 0x1e7c3a5801a9223 0x244e34786c48e97 0x17ae0ee85870bd6 0x7742dac5b50bdd)) (q (w 0x192a48ac64d0bdf 0x7cc17946ab8d56 0x1e8c1368822922f 0x61c12f49198f7e) (w 0x1e8c20287b49237 0x1adc35a491d8f4e 0x16ce2d985ce923f 0x2112490c4250ad5)))) (q (q (q (w 0x248e3d387c304da 0x55430186b10ba9 0xb440fb8168924b 0x72c40c87590f0a) (w 0x1e640f98168924f 0x4aa494c85f0ef2 0x7dc3cc492b9216 0x1d640b449299252)) (q (w 0x185c18347599032 0x217c3bc8168925b 0x5542d685da8ef3 0x176e30882e48b5b) (w 0x18460a6815104bd 0x24be17f830307f5 0x194a498c1fb05dd 0x191632289338d6e))) (q (q (w 0x1f4249ac5890e85 0x21da49bc58f0b12 0xe2a49cc86909ba 0x232c094493b866a) (w 0x24fe47885cc927b 0x250640f84dd1035 0x250e2c685891089 0x25162c885971089)) (q (w 0x251e39f83ad0e61 0x3d24a4c8b30c91 0x1741c5494b8192 0x17f644285fc929b) (w 0x15bc11b81a502d1 0xbca442c1cb0ad6 0x54412c494f83fa 0x10c44798885029a)))))) (q (q (q (q (q (w 0x4ec17882f50aa2 0x47405148858516 0x18208ec23507ba 0x8d61c583850092) (w 0xc6a4a8c2ff0681 0x12641c2830106e6 0x242e485813092a7 0x1cba08ec0790239)) (q (w 0x120c40948f991f2 0xe2247cc8f9090e 0x61c0f8495586ba 0xe241a0804f12af) (w 0x20b24acc05d0716 0x1af24adc865075a 0x223e2c382e5111e 0xeb43e7495d858e))) (q (q (w 0xb1c3cc495f8f82 0xb1c43849618dfa 0xc1426549638e2a 0x7240f5496585fe) (w 0x20d24b3c1f50a4a 0x4c24b4c7410906 0x24941404897912e 0x6a4b5c859124b)) (q (w 0x6a3a3c7470f02 0x6a308c92f0c22 0x1cea3aac7d50eaa 0x25be39f896d8942) (w 0x28a4b8c4a1107d 0x40441340a38456 0x6e40f649738e1a 0x235c098497580ba)))) (q (q (q (w 0xedc1fb497783ba 0x63e0a6818e92f3 0x25ee0be81f703dd 0x173c363c6670d8d) (w 0x25fe46a813092fb 0x2514420859310e9 0x12bc2598568928b 0x260e1a385269303)) (q (w 0x1e5a346c5b10d19 0x209a4c2c785080a 0x261e386884708ba 0x19f21a4c4df0691) (w 0xce41c5467d8d7e 0x262e26685269313 0xa9e155815f054d 0xaae0ae81630551))) (q (q (w 0x1a4234ac6a70d29 0x140c29246918d7e 0x263e4c5855c931b 0xe2a4c8c1a70a4d) (w 0x17c1c54993866e 0xbfc1808384932b 0x16042e382e2932f 0x1e940ba882c8b8f)) (q (w 0x266e35085609333 0xe2a4cec4b10a2d 0x247c351499f805a 0x91a4d0c55d0afa) (w 0x268e0ef85fd8bfa 0x174c4d2c6af0b3d 0x6bc4d3c155000e 0x13342ae49a9835a))))) (q (q (q (q (w 0x26b629d87409357 0x1a824d7c6b70d25 0x140c29049b18d22 0x1a4c35b866c9367) (w 0x1a4e160857e8cdb 0x26d6437826d0f95 0x1a4d6c9ad0e85 0x1a222cfc5a10b3e)) (q (w 0x7ec29345a1923e 0x26e6017838a936f 0x15824ddc53b0a69 0x1602454c24b1152) (w 0x9b437948f791ee 0x119c2be49bd84d6 0x16c62d885fe937f 0xb9a2ffc3991081))) (q (q (w 0xe8440549c184da 0x271635285609387 0x1c9a4e3c3a10ddd 0x270c40049c984da) (w 0x273619683849397 0x7b2340c68f0d01 0x7b24e7c1c70396 0x16c433849d1833a)) (q (w 0x19fe35b867e8b63 0x21ca4e9c28905dd 0x5d42fe49d58742 0x18f6357863c8bfb) (w 0x18aa4ebc4cd0975 0x14ec408462b8d5e 0x6a61a281a893b3 0x1f424edc5050b05)))) (q (q (q (w 0x105418d49dd84e6 0x277e1fd83f7065a 0x278639384830f81 0x278e20d832d07f1) (w 0xf344f2c3cf0925 0x278c4ef831b13cf 0x27ae1cc87cc93d3 0x96a337c6a70cdd)) (q (w 0xfea4f6c18f033e 0xc6a4f7c02b005e 0x58c10249f187aa 0x14940d284f293e7) (w 0x106c18d49f58a42 0xcdc1fd49f7882a 0x27ee216831a93f3 0x97a4fec9b10abd))) (q (q (w 0xf3c18d49ff840e 0x15bc119854e9403 0x12843e54a038ace 0x281e204855e940b) (w 0x92a502ca050f91 0x15ba2d8c4bf0b62 0x69c2784a09899a 0x13fa505c5670ad6)) (q (w 0xbfc1c24a0d8d02 0x284621181da941f 0x6a4f6c9ed04bd 0x126a369c6dd0da6) (w 0x8bc1794a13883a 0x269430b4a1585ea 0xc430bc307000e 0x2696072808f011a))))))) (q (q (q (q (q (q (w 0xaa20abc1570035 0x285e17982f10346 0x28662b384b31405 0xc3c18a84390935) (w 0x287626685689437 0xbc2481c90302a9 0x207a50fc2f50396 0x11fc3c34a218732)) (q (w 0x6a41a04a238f0a 0x16342cd87d28353 0x289e1a1833c944b 0x11d22edc5db091d) (w 0xe32239c473062a 0xe643c94475809a 0x159c0d3856a9453 0x170e2e1811a9457))) (q (q (w 0x28b624380b30259 0x157a517c6b70b91 0x14ec455c5871156 0x28ce456848e9463) (w 0x110c51ac9330d81 0x16342288a378b0e 0xd4c30b4a3988f2 0x4042e14a3b869a)) (q (w 0x10741fb45c3858e 0x9244878130947b 0x163c16382e2921f 0x145e1bc8516947f) (w 0x13ea520c1ff0a45 0x13742934a438a0a 0x291e09a82f0948b 0x185a329ca2f0ca5)))) (q (q (q (w 0xc6a1d3c3af074e 0xb9a217c42f0852 0x109c4fd4a2f84fe 0xd44080844693f7) (w 0x14840e785169493 0x1a1c28e4a4b8a4e 0xcd41fd46bf8d7e 0x293e2288446949b)) (q (w 0x8d24e8c9d103e1 0x2322528c38b004e 0x25f40974a53809a 0xe5c3c4497d8b0e) (w 0x191c331848e94ab 0xf9c48481308c8f 0x295e1ca87928cc7 0x4ce33385cf0265))) (q (q (w 0x173e0c184e1098d 0x192a310c621060d 0x161a363c5870d8e 0x119c5194a598d82) (w 0x297652a878294b7 0x291a52fc4511465 0x1adc3604a6185aa 0x1b062c386b58d6a)) (q (w 0x244c3384a638afa 0x199c32546718b0e 0x161c35a85828c97 0x244e1ed84928d6b) (w 0x18ce34786330705 0x1854300468f8d8a 0x161c12486c90c03 0xfd401683f694cb))))) (q (q (q (q (w 0xe24014838494cf 0x29ae149856a94d3 0x1af62c386bf0d79 0xbc235fc1a705e9) (w 0xff42494a6d8276 0x1a3e347858694df 0x29c6533833f07e9 0xd02539c3fd07e9)) (q (w 0x282a1a0c38514d2 0x10742494a75883a 0x96c015818e94ef 0xe643c14a7984b2) (w 0x1e4c1d0878894f7 0x29fe061812c94fb 0x12ea540c3790925 0x241c1f34a83899e))) (q (q (w 0x2a1e0c184c6950b 0xcf230dc61b060d 0x2a2626284c7005e 0x132a545c3390995) (w 0x159a461c4c51186 0xa3412e4a8d89ba 0x2a460d084f0951f 0x174630a85d10261)) (q (w 0xfd41fd80cf0875 0x187e30f83069527 0x136a54ac27f0da9 0x66625d84c10332) (w 0x148254bc41d14e1 0x2a6e25d8a99899a 0x92232cc6670cb1 0x22dc3c946678186)))) (q (q (q (w 0x10545384a9d8f1e 0x2a861fe849a953f 0x28d62c38a350889 0x2a8e24c83d50935) (w 0x1482552c33507e9 0x4040974aa789ba 0x2aae146856a9553 0x632051c07d0145)) (q (w 0x12cc2a5418d829a 0xeee18183ba8a97 0x128a2a7c4b30a9d 0xbfc19e44a382a6) (w 0x85e0a88216867b 0x6ea1dec3030779 0xc0c1dc41bb829e 0xefe18183be8773))) (q (q (w 0x237a0c8c14d0321 0xbfc19f48df895e 0x1536259854c867f 0xd7a1b0c30106c1) (w 0xc041b1435f8602 0x13be25784ee86c7 0x13d2278c4af09e1 0x12c428a44f5895e)) (q (w 0x13ce25784f28a2b 0x228a513c2ff144d 0x129c26b48a38b22 0xcae17b832a89af) (w 0xd621adc2f906b5 0xbe41ab435985f2 0x136625384d886af 0x151a26dc4a709b5)))))) (q (q (q (q (q (w 0x12ac2a245478956 0x8360a4820c8a8b 0xed2288c4a90a21 0x51c0d843b585f6) (w 0x5ee0a2817a8363 0xc9a194c2f70651 0x11f4472432785ee 0xd26197834891cb)) (q (w 0x22ba527c479149d 0x1dcc4b548af8b22 0x6a617f81a892d7 0x2562556c46d0925) (w 0x24bc4ef4959802a 0x26a60a389a893bf 0x176a51dc2f91475 0x11e452f45db8b36))) (q (q (w 0xe9e17d83a694bf 0x25724a9c30f12a5 0x24bc4f4495d8b1e 0x16a62d4800693d3) (w 0x1a2d5c5ab000d 0x169400345a38b46 0x1e2d380068b4b 0x55203bc5b900ed)) (q (w 0x17540aa45a78ba6 0x174e2eb81548b73 0xc1a0aac5d902a9 0x187418345d58c32) (w 0x175e3648586860f 0x16722c3c6c50b0d 0x1adc2e2459d8d96 0x16f635385bc8b8b)))) (q (q (q (w 0x16fa03bc6a700ed 0x1abc31145bf8c2a 0x177e35785de8bb3 0x16e22d1c6b10b45) (w 0x1ac42ea45b98d62 0x169634f85a48bab 0x1a30ac69f0c35 0x1a142e940078d0a)) (q (w 0xc1e34283068ba7 0x18ba30cc65d0c4d 0x197431d461b8cba 0x188e32e863e8c3b) (w 0x187a2d4c65d0b51 0x181c2f2461f8cba 0x17de30385f68bcb 0x6a2d5c6070b55))) (q (q (w 0x56c00d414d829a 0x54e0a9801a82b7 0x6a0a7c14f0035 0x56400d415182a2) (w 0x181e390801a82b3 0x6a313c7650035 0x1db400d462f8ee2 0x18fe37d801a8c77)) (q (w 0x6a32ec7750035 0x340b4401b8ed2 0x4e0098168801b 0x5a200bc01702d1) (w 0x12b425141698ea2 0x1a160d088de8947 0x5a20a9c30502a5 0x1cac30341698fc6))))) (q (q (q (q (w 0x189e3f386268c0f 0x18ea317c7f30c5d 0x1c1431f463b8fde 0x19763fb865c8c7f) (w 0x29fa00dc7eb0035 0x244ac469f890e 0x1abe2c68a5e8d4f 0x124a358c31712a5)) (q (w 0x13cc29346b786e6 0x1b164ce81cf02ba 0x1a3428e46c993ea 0x4c00681508d97) (w 0x1c1623784988df7 0x2962390c44b0931 0xd4451b47519266 0x1da61bc85248ecb))) (q (q (w 0x240a3b6c0b1121d 0x229c304477189a6 0x157c48683e68eeb 0x1f9e05981308fc7) (w 0x243a46fc1010d3d 0x18cc32b490d8186 0xe0c49f812e8c67 0x4e437e81010caf)) (q (w 0x254e0248360927f 0x1e0a4acc38b070a 0x73c4ce4a37954a 0x161a52fc5210a4e) (w 0x1e443c98a430d02 0x30405e85aa94ff 0xb142d64aaf8262 0x2ace1a583889563)))) (q (q (q (w 0x292255ac96105c9 0x28bc36a4ab788ba 0x2ae609c81370efa 0x15fa55dc0b312fd) (w 0x1dd417345a18b42 0xd444608782957b 0x4cc4694abf8696 0xb9c44d85608267)) (q (w 0x1d1a44dc521099a 0x2b060098017001a 0x1bf4561c1011459 0x2b1609d81390daa) (w 0x1e443c985050d69 0x172c2048a848d6b 0x3440698746950b 0x2b2606783f6958f))) (q (q (w 0xfea565c19d04b1 0xb041794acd8676 0x2b4648f8580959f 0xb8a569c3b31475) (w 0x19141f34ad58c26 0xeb420480b3088a 0x288c2408a3695af 0x2e43f14a378f0e)) (q (w 0x110c32c86728fc7 0x19ce1a8831f0976 0x1e3414b829d1581 0x1dd63ba82e295b3) (w 0x40451686530889 0x2b6e09d87230daa 0x296256ec98d0b05 0x14145314ad195a2)))))))) (q (q (q (q (q (q (q (w 0x1e5c29d879115bf 0x1e42570c7930f2a 0x2b962be8ae38a0a 0x1c8a570c44b15c1) (w 0x1e1c5708ae78906 0x5742794ae18f32 0x2ba64fa8a5f0a2e 0x15f2575cae10f1a)) (q (w 0x247c221853109ee 0x1a8c328869109ef 0x1112576c53b0d42 0x1c8c2e181010ca2) (w 0x102436a813b0efa 0x297c2668aed0ab6 0x1e141d687910936 0x11b437e83d50896))) (q (q (w 0x1e543cb853b0f0e 0x1e043c6831b0f32 0x18cc55b45c395c2 0xc743c883510e46) (w 0x170c55283f50f06 0x1bf41e783d515d6 0xc6c3cc878708da 0x2ba22e1c7810f1a)) (q (w 0xf5457085c3146e 0x1e043c6831b079e 0x2b6c163877c8b87 0x1e64225849b0d6a) (w 0xe2a51bc3ad0dfa 0xd84024800912a2 0x19cc3c1834115c3 0x2a343c787910942)))) (q (q (q (w 0x112c3c283ad146e 0x13343ca878708da 0xf541ed85c30ace 0x28de3c0878d0636) (w 0x1e4c5058aa514f5 0x19c425d4ae98f1a 0x2a343c787910942 0x28dc1fa831d15d2)) (q (w 0x159c2668795079e 0xc6c1ea83db0b86 0x1e1c57387810f1a 0x4aa51bc4930b87) (w 0xb1c47b412b9212 0x1c8a47bc53b08ba 0x2b143914ae9825a 0x2bb605383f895d7))) (q (q (w 0x2a12577ca890f1d 0x1c8c1d68ac50166 0xf9a542c13b0daa 0x9c0a64ac58172) (w 0x2bce2e1849895e3 0x198a3f1c2730fc5 0x25f257ac4090166 0x1c8c37e897d8202)) (q (w 0x2cc1f34af7826e 0x2bee3218af98e46 0x2bf6288861f0d05 0xf9427d86810c91) (w 0xeb41a8831f0942 0x2bfe02487468c93 0x1afa580c31f1255 0x2bd439146bf834a))))) (q (q (q (q (w 0x2bd61d68af70daa 0x143e287850d1205 0xbd417881cb0405 0x2c0e16082f095ef) (w 0x14ec2af8afb0d41 0x1df43cc827f075a 0x1b545798787150a 0xff420a84290f0a)) (q (w 0x1e043c6831b146e 0x124a214c7950f2e 0x1e3418d8a23082a 0x10a621485c30f02) (w 0x7f42e1c2d305e5 0x1bf422e8ada9447 0xe941fb4a858272 0x2bee29c856a95e7))) (q (q (w 0xc6c2148427146d 0x1112214c7810f1a 0x1c8a51bc10108ba 0x2aa62eb88cb1552) (w 0x175c37e86131571 0x1e5c3c3849b1552 0x2c161458a469553 0x2b942668a4b0f25)) (q (w 0x194444c86b30ab6 0x2b96225878d0caa 0x1e445728a490e45 0x10a4225846f0dfa) (w 0x2aa41fe87870f06 0x12643cb87950a76 0x1e345604ae58f32 0x2c1e0cd84d69583)))) (q (q (q (w 0xef2584c5050af9 0xfe41fa8b0b810a 0x16040e18510961b 0x137c2624b0f8afa) (w 0x15f426689b29623 0xd1429049b38ab6 0x156c583855e9627 0x2c5616d8012960f)) (q (w 0x2ba2566c0d31599 0xda427d4ae9814e 0x16b433d436986e2 0x187c3418b0e962f) (w 0x2c660538130961f 0xf9a58dc53b1611 0x28c07a4b1d814e 0x132c1a284c68147))) (q (q (w 0x2c860618130963f 0xfe2591c467091d 0x8a410b4b258676 0x2ca606083ea964f) (w 0x1262595c1390931 0xeb43b2844b15ea 0x1e243cb87910f0e 0x2bd63ca8785072e)) (q (w 0xf92596c0c11475 0x2a545184b2f863e 0x2ae455a877c952b 0x3dc08e80f89573) (w 0x107c54a411d85e2 0x2ae424a4a9587fa 0x2bd42eb8613152a 0x1e543be83970f12)))))) (q (q (q (q (q (w 0x126a24ac7970f32 0x2c3255ccae50836 0x2aa2572c3110666 0x2bd41bf8ab90922) (w 0x125624a83970f12 0x297a598c41b0925 0x2bca26fc30f09be 0xe9429a4b33814e)) (q (w 0x247c44c89b2966b 0x40409785c90b96 0x1bf4391878708ba 0x1e5429d84990272) (w 0x2aa41fe87970f32 0x12561cb8789092a 0x2aa424a84911571 0xe5c3c48af506fe))) (q (q (w 0x26ce1038b34892b 0xbba24ac4951451 0xbc0c64aa9851a 0xb9a55cc4c7098a) (w 0x139c18d4af584c2 0x108420b831a966b 0x2cde27184c4882f 0x2a2259cc0d31649)) (q (w 0xc6a59dc4c50686 0x153a215c4330856 0xa7c17a4433845a 0x2cfe1ed8a02967b) (w 0x280a5a0c4dd151a 0x15aa5a1c31109ce 0x29c4bf4b458a9e 0x169c2ef81b0968f)))) (q (q (q (w 0x1b0c34a85308bbf 0x149a5a5c4a11693 0x85412f4b4d8346 0x2d4626684be969f) (w 0x4ca5a9c2370a9d 0x112c2494b5581f6 0xc4418a842896af 0x2d6e1b98a7696b3)) (q (w 0x2d76278815f0a9d 0xc8c01b85090c2d 0x128425d850109f6 0x293c52b84dd0f1e) (w 0xecc32c866f0cfe 0x234c3618a590756 0x1d143bf878b0eca 0x1e441a88795092a))) (q (q (w 0x295e266878708a2 0x140c28285210f25 0x1acc2b385390afa 0x11443c88495114e) (w 0x1e243cc8a570f0e 0x280c26e8a2894af 0x295c5ac84950f1a 0xc7c58687849453)) (q (w 0x140c54d8b5f863a 0x29fc337867f09f6 0x1e3c25086c314b2 0xd443ca87991452) (w 0x295c5ac87870f22 0x295e1d58ad29453 0x1b1c53fc3ad165d 0x234c3258af89537))))) (q (q (q (q (w 0x10c43c286d5075a 0x28a41fe8a55083a 0x125624a87950f0e 0xb8a514c0b10259) (w 0xb4c1774a558586 0x2be6176852895a7 0xe12597c34b1179 0x2cbc2214b618696)) (q (w 0x1946321865107ca 0x2d8e1fe8a330f11 0xd025b2c3350989 0x12ea5b3c3850686) (w 0xc743c78b698942 0x2db61c288c116d7 0xe945528b6b07e9 0x2db41a58a3916d7))) (q (q (w 0x133424a87830f22 0x2dbe3ca86c30cde 0x15aa5b8c5050a39 0x2b645608b738a92) (w 0x22841fc4b7583fa 0x2dbc3cc48a1866e 0x1484571879296df 0x229c359857d0a06)) (q (w 0x1e645b785670a72 0xd2c5b5844295c7 0x2b8c3c44b6b96da 0x18ac1ac4ae396c6) (w 0x13740c74359925a 0x1e4c2b7825d09d2 0x3143bd83a10526 0xfac053806b0b3e)))) (q (q (q (w 0x1dfc1c28a69063a 0x24b424a87830e8a 0x1dfc3c58791069e 0x101c36a864b07fe) (w 0x111401c834b1466 0xeb446986590886 0x1e2457187850f2a 0x101c562434f96c6)) (q (w 0xd3e1a787868c57 0x23044508aff0715 0x841944745866a 0xfe23bfc3e707ca) (w 0x2a9419a8745010a 0x26164c28a328e8b 0x2b162be836f161d 0x2b8e188832d1619))) (q (q (w 0x195444c88bf0ac1 0x2a4c1d280890886 0x1d1c0c68315158e 0xd1c024802706c2) (w 0x23041c58abf07fa 0x1e441a787970e8a 0xcd426581a1099a 0x1e0c3c084a316ca)) (q (w 0x22a32ac787092a 0x14ec2c04095812a 0x1e2432a89848e8b 0x1a942474655869e) (w 0x22fe1d283fa8d4b 0x1e0c3c984cf16d5 0x19bc4698659092a 0x1e1c3ca878f0d86))))))) (q (q (q (q (q (q (w 0x2ba41fb4abf87fa 0x14c427d83a50882 0x2dac4fa85530a06 0x28cc1fe8ae3157e) (w 0x12543c1878d0f0e 0x234c32c85b30942 0x19fc36186950cde 0x1e543cb878f14b2)) (q (w 0x18924c2c791130a 0x19544c24abf8baa 0x12f21a7c34f0f12 0x12ea269c4d302e2) (w 0x9c0c64655863a 0x15a4266851c930b 0x2ba614682f0958f 0x151630f869d0a89))) (q (q (w 0x1aea34ec37313e1 0xf242a245d18ba2 0xd141c243c9844a 0x160c1e4857c8a8b) (w 0x1aee1ba85208793 0x297a4f8c4dd1182 0xe2a57fc31b09ce 0x254e19a88c112a6)) (q (w 0x10d618783150869 0x1b12587c32d12b1 0x1aec52f46c586ea 0x1b1636289f48d77) (w 0x832500c3731401 0x17442be4b638be6 0xd3c22887868ba3 0x13745b2434f8f12)))) (q (q (q (w 0xd3e1a7879896d7 0x2a2a5b7ca510995 0xf341de4b778316 0xfe40428aa496f3) (w 0x2045264b7b866a 0xd1c4614b7d810e 0x192c34b4b7f898a 0x2cde1978b368d2f)) (q (w 0xf9a5c0c19d0319 0xeb41f24b83875a 0x2e1e29d8a9c970b 0x198e05983ad0cc5) (w 0x1e1420e8a950f2d 0x1e541fe834f0cc6 0x1df439186d50f0e 0x124c24c8139026e))) (q (q (w 0x256254ac799069e 0x10a424d8b898686 0x1e0c1a78a9508de 0x19141f54b8b892a) (w 0x228411a46458886 0x2aec3c24b8d865a 0x4dc39186d5171a 0x11bc2148b8b0922)) (q (w 0x12543c1834f152a 0xc3c25188c2952b 0x1e5c4fa8b869717 0x1e0c1a7841d066a) (w 0x2e1e1fe878d092a 0x2e1c3c286c71709 0xc3c3588379063a 0x126c24c83fd08ee))))) (q (q (q (q (w 0x12543c1834f16b2 0x1ac654a87990f0e 0x1e0c54e83351715 0x1e5c3c0878d092a) (w 0x1b142518b6e8d8f 0x140c5314a9d870a 0x14ec3638a9d170e 0x107420d89f70f2e)) (q (w 0x1e3424a8783069e 0x1e643c3845d0f02 0x1b1e1fe8a950dfa 0x19443be86091569) (w 0x1b1c3c283ad15b6 0x12543c1834f07fa 0x1bf43cc878708ba 0x280a328c6b1152a))) (q (q (w 0x2c6c5b68797099a 0x2964337891f0f22 0x1e1c22e87930d86 0x11dc1b986fd0f32) (w 0x2d643288493152a 0x12543c1834f0f1a 0x1e443388b6c8d8f 0x2a043638521099a)) (q (w 0x124c54a847706e6 0x12543c18b590ca2 0x258435a4671869e 0x1ac41d68adb0efa) (w 0x1bf43cc878708ba 0x2a541a786710f0a 0x2d0447b87968d6b 0xeb456d877d0d6a)))) (q (q (q (w 0xdcc33887850682 0x19442498477061e 0x2d643c3845d0d62 0x1e3424a8783069e) (w 0x1e6454a86fd0f02 0x17dc310434f8f2a 0xb441784495841a 0x19344658aeb0ca3)) (q (w 0xff420e878514fe 0x2b6426e87950f1e 0x13a4560858f0efa 0x162c3c985890f2e) (w 0xd443c84671869e 0x2dd45af8723127e 0x14940fe86710936 0x163c3be87830f0e))) (q (q (w 0x137452e878f09d2 0x162c3c985890f2e 0x144c33846b1869e 0x1e4c3c6878113f6) (w 0xd3c2c487970b16 0x1e141d68ada8ce3 0xc6c37e83cf152e 0x124c54081390896)) (q (w 0x1e5435886710936 0x1e343c084dd09ce 0x1e4c52e87830f0e 0x1df42c487970b16) (w 0x2bba338c34f0b1e 0x1e543c884a30c92 0xff4216841d0f0a 0x140c0fe8ad90ade)))))) (q (q (q (q (q (w 0x1e0433885210a4e 0x1e4c52e87830f0e 0x1df42c487970b16 0x19c63cc834f0b1e) (w 0x1482358c6010495 0x1e6235ac31b06f2 0x1df2363c34f0b1a 0x1e141d6858f150a)) (q (w 0x16243cb8795083a 0x2a9c5b34783869e 0x12641b9893f86f2 0x1e044fd841d0f06) (w 0x16243cb87870f1a 0x19c41a7858b0f26 0xafa3c0c6c70f12 0xe24449806114a6))) (q (q (w 0x15ac1b9822d14d2 0x7f417684771582 0x1e0e29282eb16ea 0x2c425d88950259) (w 0x25643bd84a1063a 0xf6c2b5828d0f22 0x1e543c18a8108ee 0x133426e84e90f1e)) (q (w 0x1b5424985890f2e 0x1e1c39181010276 0x1e0424d81390dfa 0x1df4338858b0f26) (w 0x1e241a787990b1e 0xbb42b746718d8e 0x16243cb86710a4e 0x1e0424d858f0efa)))) (q (q (q (w 0xd3c3cc858b0f26 0x2dba1a7c6c70f12 0x13742624671866a 0x1dee14e856e8d8f) (w 0x15a43c0c3d70a9d 0x57c0b182028f07 0x1e3616589028f13 0x224e1a381a509e9)) (q (w 0x53244ac9230ab9 0x1e824b0c02b010a 0x29fe3d38a5d872e 0x1e9a542c33707f1) (w 0xe643d84a958742 0xb1c23385da952f 0x2a5654a87b08bb7 0x1aba54ec27f0f69))) (q (q (w 0xb1c3db4ab58822 0x135626a850e95b3 0x160213bc27714a9 0x88e16182e30446) (w 0x295608181050b51 0x2b6e237846d0635 0x4c3a54aeb8926 0x1bfa577c7ab002e)) (q (w 0x7945c04ad995b2 0x345774b59804e 0x2d7e0fa81ec95df 0x7c25b6c05d0719) (w 0x242a5b7c9d10322 0x5fc263490b8166 0x2bbe3d58aee96eb 0xbc25c0c29b05e9))))) (q (q (q (q (w 0xbc25c3c2db052a 0x6840c84b8b85b6 0x2e3e44c88a2971b 0x2bba5c8c17f03d5) (w 0x76a5c9c2d305a2 0x120c0974b958b6a 0xe843994b978202 0x1841c44b998e7a)) (q (w 0x2e760b581dc9737 0x282a59fcb3f0acd 0x14c2501ca0316ba 0x8b410b4b5d8cda) (w 0xfd44b083f8973f 0x13340b588a892c3 0x1492454c4c50996 0x19b42994ba183ea))) (q (q (w 0x228c4d885308cdb 0x1b2e2c286ca9363 0x77a5d1ca43108d 0x24141734ba58b6a) (w 0x2e9e5bc83f8920b 0x5425d4c33713f2 0x9ac4824bab8106 0x2eb61a1833e920b)) (q (w 0x20025d7c3fb07ee 0x269a5d8c8410732 0x61c12e4bb3837e 0x53c0a681f0976b) (w 0xcd40278b6e976f 0x6325dcc38b0712 0x2eee26284cb0342 0x3da5dec3350995)))) (q (q (q (w 0xcd45dd4bbf884a 0x5dc0b789a69783 0x2f1625085309787 0x133429c85a10a39) (w 0x216a5e3c56f0ad6 0x2afc1934bc99302 0x26bc29a4abf85ee 0x12bc5b2884a9797)) (q (w 0xfb41c54bcd895a 0xbf425289a6979f 0x2f460fe8ad2934f 0x2f4e1a3834507f1) (w 0x28ac11782e90545 0xa45d64bd58ad6 0x132a5d6c3fb07ee 0x15725ebc0270052))) (q (q (w 0x153c2b44bd98a76 0x2f760ba883c97b7 0x2f7e52f83450715 0xe8a5f0c4dd098d) (w 0x20da5f1c5d50c72 0x5ac4ff4be58a76 0x2f9e1b9836093ff 0x20ba5f4c4a3098d)) (q (w 0xd144a84beb8942 0x74e0e9801297db 0x15aa5f7c5050afd 0xd0c4a84bf19226) (w 0x2fd615e81f097e7 0x1ef25fbc4a10a65 0x1e9a5fcc7c3072a 0x30c1f34bdd97ba))))))))) (q (q (q (q (q (q (q (q (w 0x2ff6163870c97f7 0x1cf439683950e65 0x2fe65fc87cc97ff 0x1cb2600c59910ed) (w 0x1bda601c73d072a 0x16a42f14c05947e 0x3431745e38362 0x32317c8570026)) (q (w 0x1bea603c1f703e6 0x7aa604c1f703e6 0x5a4009800d029e 0x5a4009800d029a) (w 0x4c006875c9817 0x1d541ca863a981b 0x7ac0228af0981f 0x85c15f4af183da))) (q (q (w 0x302e00b8c0a9823 0xef2609c3990e59 0x4c3034c15879e 0x1cdc00b8737001a) (w 0x3066609873c982f 0x3460dc0170e9d 0x30763e381b30372 0x1f1c00680131835)) (q (w 0x307e15981ea9837 0x1ef2610c1c90a49 0x157a611c7c3072e 0x2c7c19e46a58d4a) (w 0x68c0cf81ea984b 0x30a618e84ca984f 0x2042615c3a110a5 0xe5c4064c2d872e)))) (q (q (q (w 0x270e1cb89c2985f 0x30c622884530e39 0x18ea619c18503e1 0xe544184c358732) (w 0x10443664c378ffe 0x10443714c398e36 0x2f4c2794c3b906a 0x30f605a89a497a7)) (q (w 0x18ce221831d0c65 0x3261fc18504bd 0x17fa620c297053a 0x2d922ffc9cb1386) (w 0x27da4e1cb7b0aca 0x279c1de49cb86ea 0x310e15c825e93cf 0xa45d3cba707f5))) (q (q (w 0x311e1cb87fe988b 0x312620883950dbd 0x3124625c397101d 0x1c2c23388369893) (w 0x27644064c319862 0x313e1d08874989b 0x20ca628c53b10d9 0x6ec15f4c538a76)) (q (w 0xafc0418c1098ab 0x191e3238b8298af 0xe9a62cc4a10f59 0x1b7a1a6c353069a) (w 0x194460b4c5b872e 0xb4410982be98bb 0x78c0f981f7002e 0xc3c188847698bf))))) (q (q (q (q (w 0x261e618898698c3 0x1262631c3971011 0xa7417a4c6598c2 0x31a6282873a98cf) (w 0x31ae1fb8a6701a9 0x2f5c636c18903dd 0x9401581ee98df 0x7e40fa8c1698e3)) (q (w 0x15ac1a38a9098e7 0x2a442b74c758ad2 0x31d42a783d70622 0x31e62c5851c98ef) (w 0x147263dc1e104b1 0x17642d34c7d899e 0x320626e852298ff 0x149a641c4e90a4d))) (q (q (w 0x2d342b74c8583f2 0x321e1a88730969b 0x12ea644c351088d 0x2c19f4b5d96ba) (w 0x13d2645c3bd161a 0x32362b281a7068e 0x131a647c4510e61 0x2c1dd4c9189ca)) (q (w 0x10243f143bb867a 0x324e1468ad28fc7 0xd044a8837312b1 0x211c2c9887c992b) (w 0x23ec3e149439286 0xa3412c48fb944a 0x166c1358abc944b 0x128445a8586992f)))) (q (q (q (w 0x19161d68644916b 0x15ba64cc02f12c1 0x10243724c9b851a 0x101c4224c9d880a) (w 0x1b8264ecc9d0de6 0x124a64fc8150822 0x327c4114ca1967e 0x312c4224c9d993a)) (q (w 0x328e1a88870993f 0x329636f84070ff9 0x35a653c61111dd 0x101c3764ca9830a) (w 0x11c0f54cab907e 0x32be202872e995b 0x7ba5dcc05d1771 0x10bc24d4cad995a))) (q (q (w 0x7fc0fe8c169963 0xa7414b8c169967 0x32de1588258996b 0xeb45c186970a6d) (w 0x6940d081ee8d2f 0x32ee5f6838a9973 0xe225efc30f17bd 0x29b265ec30f06c2)) (q (w 0x5c00d4cbf853e 0xa5c4278c410026 0xd142b74cc1853a 0xb541784cc387ea) (w 0x1a7449f4cc5853e 0x7fc0fe8aee927f 0x49c01f805a998f 0xc5421b403f8242)))))) (q (q (q (q (q (w 0xc142514cc9861e 0x332e1ed8b528947 0x145a60ac0871829 0x12bc54845178962) (w 0x2e1e09a8b869523 0x280234ec3010d39 0x4d46624a018606 0x1bee00b86fa998b)) (q (w 0x276a3a2c5890e89 0x121c5fd49db8b16 0x2e0e23f8b8297f7 0x292261fc0d3187d) (w 0x120c51b4a498902 0x3336244812e946f 0x2b9255bc481156d 0xc4c5a14ccf8842))) (q (q (w 0x9de2c482769687 0x269a590c4871641 0x164463e49a78296 0x330e2108cc299a3) (w 0xd6256bc47f15ad 0x120454d435985f2 0x2ee60048bb89537 0x31d22f1c1470bc5)) (q (w 0x164445b4c759302 0x28c62c48a30916f 0x171a47bc58911ed 0x12a428745c78b1e) (w 0x135625384d48a1f 0x198a111c58f0445 0x5145e146638906 0x1dc625387709787)))) (q (q (q (w 0x2aba485c4871215 0x12145804aaf890e 0x19ce24286729603 0x1af2669c4890d1d) (w 0x165444d46bd8b12 0x2f1e2c58bc69137 0x19a517c595145d 0x36a032c0650012)) (q (w 0x1bea033c0d90016 0x11ec31540d982d2 0x11ee23f8b8481b7 0x2c6a315c42115c5) (w 0x12043b246fb8b22 0x191623f86448ecb 0x171a242c4850c91 0x14ec3554649858e))) (q (q (w 0x159429146ab88f6 0x2e1625084bc9637 0x335601784c31719 0xbba66bc3970e0d) (w 0x27ec5554cd98506 0x3376187899c99b7 0x2b0266fc31f097d 0x148a670c2890506)) (q (w 0x21a2291c4af0962 0xfe2671c811063e 0x9412e4ce5867e 0x337666e84f299cf) (w 0x2542674c18718e9 0x2c7c27a4ceb997a 0x133c43e44f5898e 0x11744ed4ced90d2))))) (q (q (q (q (w 0x136658b84d899df 0x131258bcce105e1 0x67465b4cf18946 0x33d626e856899e7) (w 0x181a67bc2370ad1 0x96a67cc05f00ba 0x21e267dc569045a 0x21ba67ec865099e)) (q (w 0x2eda67fc861099e 0x301c0098d01802e 0x340e0f981f702d2 0x301c00980170c4d) (w 0xa0c682c1f703e6 0x1972683c84b0f92 0x216c0068013002e 0x7cc141828d1a13))) (q (q (w 0x30942654d0b8346 0x209c5c18814984b 0xd442244d0d9086 0x344629d88249a1f) (w 0xd442804d139042 0x345e60f89309a2b 0x160268cc081021d 0x302a47fca3711fe)) (q (w 0x324a68dc2d305a2 0xf5c5a94d1d83fa 0x13a45548c9b0ad2 0x20462a4d1f83fe) (w 0x7fc4e94d218022 0x348e067825a93a7 0x14c2692c9830925 0x11bc4fb4d27875a)))) (q (q (q (w 0x34ae0d08cb69a53 0x2b5e080845d15ad 0x216c42b853b10bd 0x240429d862e9a5b) (w 0x3400980170cba 0xe644064d2d9a5a 0x54a698c8731a5f 0x12b40068013002e)) (q (w 0x34d60c384f49a67 0x53269bc20f01b1 0x5a40098d39802e 0x34f60f98ad29a77) (w 0x21ca69fc3d10a9d 0x20d26a0c8770a76 0x346a6a1c71b08ba 0x7841774d4582fa))) (q (q (w 0x35260df85de9a8f 0x18126a5c1470076 0x27c11d4d4d8ba6 0x354629d87b49a9f) (w 0x354e14e81f705dd 0x280a6aac4a11505 0x356653b8d5787b6 0x2d9a2a2c54509e1)) (q (w 0x133c2ae4a0f941e 0x3fc07e85aa96cf 0x357620e856e9ab7 0xafa6afc0af0b55) (w 0xafa6b0c2d7041e 0x359616a8d638216 0xac0c08d3704b5 0x35a61f880d69acf))))))) (q (q (q (q (q (q (w 0x1bda6b5c0450c0d 0x124c3994d6d88ba 0xe461c886209adf 0x339a6b8c4091705) (w 0x10c406b4ce7804e 0x83c2a74d73883a 0x35de65b82ee9aeb 0x35826bcc5130a49)) (q (w 0x19b425e4d7b821a 0xafc040825a8cdb 0x946b54d7d842a 0x35fe06786ce9ad7) (w 0x31e26c0c9af0a65 0x7842934c798a0a 0x337666e85269b07 0x9626c2c0d104b5))) (q (q (w 0x60c69b4d87830e 0xbba6c4c25b04ba 0x1b043a24d8b855e 0x133c25e4d8d8b12) (w 0x7fc2934d8f92de 0x1e0e3c18c9a9b23 0x2e426c9c0d304b9 0xc7c3964d9583ee)) (q (w 0x15a43c0856e9b2f 0x366e14e84e51b33 0x47609d811d092d 0x367614d813b05e9) (w 0x367e37184830d9d 0x1ba400980170da5 0x6a6d0c6e9001a 0x213c00b8013001a)))) (q (q (q (w 0x5c006814e9b47 0x4c00687549b4b 0x1e82402c805002e 0x12f26d3c80702ea) (w 0x2ae26d4c1dd110e 0x12c42904dab89ba 0x12844164dad895e 0x20041a888269b5f)) (q (w 0x36ce2918c0a9b63 0x36d606180b10dc1 0x1d822d8c1750b61 0x36de0098017001a) (w 0x3266004800f1931 0x36e624084830e59 0x36d436b80b30f45 0x5d405886ea9b77))) (q (q (w 0x36de41d8db69b7b 0x4c00b800d0c4d 0x5c3174dbf9096 0x37061f88b3a8c5f) (w 0x175a6e1c4090cc5 0x122432b4ba5974a 0x3716061824a8caf 0x53a6e3c26b05c5)) (q (w 0x1dea6e4c0c9019a 0x28442e64dcb89ca 0x37363298a369423 0x34326e7c3d70a95) (w 0x12bc2b34d0d8c96 0xf40e94dd18966 0x9b455e403d808e 0x11742c788fe808f))))) (q (q (q (q (w 0xe8440a41d3858e 0x374e22f861e91ff 0x1882558c2c31561 0x374a6eac46308be) (w 0x624545446388c6 0x374e5ce84c69517 0x375e2638cb909e9 0x23ba6eccd130ab9)) (q (w 0x4bc3974ddb8216 0x377e34084fc9bbb 0x91a314c6290655 0x10c42b54de18c02) (w 0x32460bf8c909bc7 0x1d626f2c4cd098d 0x1dd26f3c1f903ea 0xff45ab447d88fa))) (q (q (w 0xb7414d87588eeb 0x4d45c382f305ea 0x286c118803e9bd3 0x4ec390403f9716) (w 0x7dc0f987589717 0x167a6f4cde9170e 0x89c4984deb817e 0x2e3429342298452)) (q (w 0x37be3298a489bdb 0x4a26f8c0271719 0xf1c2a3412981f6 0x37ce27385268a8f) (w 0x37d646d8c9d1155 0x49a517c609145d 0xa54536412787b2 0x37e62c88b669bef)))) (q (q (q (w 0x333246ac8d51999 0x136c25e4dfb9196 0x37f65a0849289b7 0x14944c183790635) (w 0x26ae44c89aa9bff 0xbc26f5c0bb1bd5 0x380e3ac8e01852e 0x381623789fb0935)) (q (w 0x151c29b4e078932 0x5d42f545478a66 0x38266dd872e8bd7 0x378a6ffc3d51bfd) (w 0x166c23e4e0b853e 0x38365ce825c88fb 0x104a707c131014e 0x2cd2209c5d50c9e))) (q (q (w 0x193e29285270a26 0x2eaa59ac4630cf1 0x2ed412c8cad18e2 0x8b463b4e11830e) (w 0x128429b4e1398ea 0x385e06388ee9c2b 0x1402543c1a7150d 0x38662508a590cfe)) (q (w 0x29e263ec59518f9 0x386e14684dd03f6 0x387638c853b0e39 0x387e3e986af0f81) (w 0x26ea710c26d0dfd 0x114441a4e23875a 0xb645774e2590fa 0x232c5904e2785ae)))))) (q (q (q (q (q (w 0x38ae01c83589c53 0x21d2716c3a110ed 0x17040844e2f931a 0x235c0ef41098b4a) (w 0x220459048d78262 0x17c0f74e318c12 0x2bbc27487b09c67 0x31b602f8c6c9c6b)) (q (w 0xb3a71bc26905cd 0x1744e842cf9a9a 0x38e602081249a9b 0x320271dc4510b01) (w 0x1c9a640c1d10396 0x17c0f84e3d92fe 0x390668d89309c7f 0x2e5a334ce290cd1))) (q (q (w 0x119c6164e299196 0x7fc6414cd799ae 0x34742748d369c87 0x391e1d68a369c8b) (w 0x2e72724c0ed0475 0x29c2c3825d0846 0xeb45e585c89c97 0x13942644e4d972e)) (q (w 0x39461ed8d749c9f 0x2102665cccb0ad5 0x11446234e538b16 0x11445684e55891e) (w 0x395e1ca886a95a3 0x2a764de8a9d0dad 0x26f64de89dd0db1 0xf8c6dd80b90d9d)))) (q (q (q (w 0x15bc1eb8d7493bb 0x369272cc4dd19ea 0x18826d2c1690026 0x4c0874e5b9ab6) (w 0x25f438a4e5d802e 0x192c21e83e69cbf 0x39864698a330266 0x2c82731c5b3172d)) (q (w 0x215c3174e659212 0x399e12181dc8c5f 0x20c2734c14d04b1 0x1d0a735c87708a2) (w 0xb1c43b4c8f991e 0x4044184e6d8e2e 0x37bc5cb4e6f8e2e 0x39ce4be88309ce3))) (q (q (w 0x16ac23284610c41 0x119613e8ab088c3 0x25fa73ac2c71b19 0xffc3104e779c96) (w 0xa0630182809cf3 0x180e25584a70ab5 0xb9c0b5826104b9 0x13742b74e7b83ba)) (q (w 0x204c06187a49cfb 0x3a0608186169cff 0x3a0e18282ff0989 0x376a742cd3714f1) (w 0x2c0874ddb821a 0x25f43844e878012 0x5447344e899026 0x38ae1b38e2a9cd3))))) (q (q (q (q (w 0x11a745c4e10a4d 0x14ec42340478b2a 0x3a3e2cc888e9d1b 0x20fa748cd750ad5) (w 0x17040834e939b62 0x295c22241078b4a 0x5d466f45c1888e 0x275e4eb856e94af)) (q (w 0x337e16c82d7182d 0x3a5640485051015 0x1c6a74bc3951021 0x9b44074e219c42) (w 0x5c31f4e998f42 0x18ea31fc013001a 0x3a6e009800d002e 0x1dac42887ed1205))) (q (q (w 0x3a7e22686209d3b 0x11444174ea1889e 0x5ac6144ea390e2 0xea61d486169d4b) (w 0x1122753c3a707cd 0x3692754c10506aa 0x5d45c24eab838a 0x110622085369d5b)) (q (w 0x21da714ce290cb5 0x2ada2cbc5970b1a 0x28c6914e299c52 0x7f417740a3819e) (w 0x101c0598e609d5f 0x303600b8c0c9cc3 0x203a74dc8531d35 0xe5c758c6df0822)))) (q (q (q (w 0x30364158c0c9d67 0x21f2759ceb3091d 0x1d0a75ac6f50822 0x1c6a75bc6f50fce) (w 0x11446164eb988ce 0xe847354c2d891e 0x3acc2288eb49cd7 0x3ae675c887c9d67)) (q (w 0x20ca759ceb31859 0x6943c14ebb9462 0x209275ec28902be 0x2e5c38e4eb79d6e) (w 0x2094561871c9d7f 0xa2447a4ec18dea 0x3b1674a88109d87 0x28ca763c51d072a))) (q (q (w 0x28c43174ec9930e 0x204474a85829d97 0x208c68985809d9b 0xf740504ecf904a) (w 0x3621eec11f0246 0x146c2ad4ed19792 0x3b4e361889914c6 0x294274bce9710ed)) (q (w 0x152412c8437065e 0x13743c18c9b045a 0x135a197c28d19ea 0x22642ad8033166a) (w 0x49259ac1310b96 0x3b5616e82ef039a 0x30ec72a4ed7827e 0x123a72aceb3106e)))))))) (q (q (q (q (q (q (q (w 0xcd45284e6b9cd6 0x3b6e19a82349db3 0x27c464d8305082d 0x326a182c4dd16d6) (w 0x2dae26e86c707e2 0x3b2e3bc8ecb1a11 0x28ca58ac2dd1629 0x208c64e8d13166a)) (q (w 0x122c41287d7102e 0x75476d8b3581be 0x12d401580a71576 0x2ef459a4edb8a32) (w 0x1e0a59ac4a3096a 0x208276ec28d19f6 0x20944118c9d1462 0x34242088eca9dbf))) (q (q (w 0x327435788129dc3 0x21ca771c48b104a 0x230a772c8771462 0xcd45e68b7f15ca) (w 0x6846c848c3896a 0xd0c5b5843696ff 0x1b1c12d8c9b07ae 0xa3472c84dd19ea)) (q (w 0x2dac4568e5496d7 0x22b624580df0946 0x146455d8edb1669 0x122c06f84a316d6) (w 0x3abc3ac4b35814e 0x97410782b11db2 0x19c476f4bcd84b6 0x22b459a8bcd04c2)))) (q (q (q (w 0x128c5b58abb03aa 0x3a12456c48b01be 0x2cd614689811a3a 0x24017843b12c1) (w 0x1d640c783130632 0x9741078d3702d2 0xc4e59a8a7917a2 0x3b845e981fd0a4d)) (q (w 0xc4c13082831dbe 0x2aec06f848b168e 0x22b60ea88ad166a 0x3b8a5b5cee510e9) (w 0x2d125e6c4a31186 0x1e0c2788311068e 0x2f4e1468a79041e 0x364646986651cd5))) (q (q (w 0x34dc69688b71095 0x39661078e9b1a12 0x32da6c8c8ad1b21 0xa240ff82ef0306) (w 0x347e1448d1e9cd7 0x674742c2b105dd 0xa245a3825d04b6 0x128c5de4d919b22)) (q (w 0xd9c01c86169d5f 0x4bc1fc831d0706 0x25fc05380a9015e 0x327420683fd1d62) (w 0x1dcc3fa80df0916 0x3292758c41110b2 0x130c5864a219442 0x34dc0098a250a92))))) (q (q (q (q (w 0xa342b58c9b1302 0x4fc0868124994b 0x2ba40e683db07be 0x58c1698c930a9e) (w 0x2ce40688c0f194a 0xff42b5848b1442 0xf7c76b4a21851a 0xaec7288d7515ee)) (q (w 0x15ac510825b1b12 0x122c0ea828d1302 0x312443a4a2187fa 0x364420880df1442) (w 0x1742510c8ad1576 0x204c40f850508a2 0x2c322e8c825103a 0x2ce619a8aa507a2))) (q (q (w 0x9740c584c30469 0x14e459c85d1014e 0x7541468c9b0ad6 0x303e19a83f88ba3) (w 0x37c51085d11799 0x22b455d8d9107fa 0x2886250886e8ba3 0xcdc4f682070a6e)) (q (w 0x2d1c1fb83f9074a 0x16cc31a89af1d62 0x223443c88d314b2 0x22b42e88bd3193a) (w 0xff406f848b03aa 0x2b722e8cd910822 0xb0416a86b31d72 0x7fc75a82ef114e)))) (q (q (q (w 0x364420880df1a3e 0x203a456c5d10512 0x327443a83951d5e 0xff424581831b96) (w 0x3af463b8d7695bb 0xa240b08bcd82be 0x5ac45a886e9893 0x2d1c1fc825d063a)) (q (w 0x312464e888d10f2 0x174414488ad15ba 0x122c6c883fd0822 0x3469c45d181be) (w 0x266a456c01302d2 0xd0c21d499b914e 0x266a21dc3f707f6 0x6741774add899e))) (q (q (w 0xfda624c25914f2 0x1cc2652c3a5168e 0xc141974d398d5e 0xcbe0ff8e8a860b) (w 0x2304292837512b1 0x34e43a14d77866a 0x2ce43964d918ba2 0x15ac26e873d072a)) (q (w 0x104439787411936 0x17446c883fd080e 0x364668f8b34880f 0x69451282b11551) (w 0x326c6c88bd30342 0x34e41fe84110e82 0x17443a181d5080e 0x984518873e880f)))))) (q (q (q (q (q (w 0x10443a1828d0e82 0x1744203828d0e82 0x5c0a68a24880f 0xb41f88a268ba3) (w 0x326c6e08edc944f 0xc1636384dd060a 0x3b7411b80eb15d1 0x137467a8c9b0f06)) (q (w 0x372e26e8c9a9b83 0x1e263c482371551 0x2fda758cb4704b9 0x3ae6439886b1a82) (w 0x201a628c50518a1 0x397c4174ed7872a 0x128c18289c69db3 0x75424586dd0dd2))) (q (q (w 0x276c3764305880e 0xb543668467138f 0x229c55486b30582 0x36445e986ef1d7a) (w 0x75437a86f3060a 0x2d1c6c44305880e 0xa2c5e48bd11db7 0x39ce73987169dbf)) (q (w 0x2b7c38e897d106d 0xff42b585391ce6 0x33144c38ed91466 0x3b7c627828b0916) (w 0x2f345e94e73860a 0x2f360ea89811b22 0x25f441a4ed98516 0x298476c871b1dbf)))) (q (q (q (w 0xc1673983050516 0x29c1fc833518b5 0x28c46fa897f07fa 0x154424586f10a76) (w 0x1bd473b8261060a 0x12843764c5b880e 0x29c1fb83a50a62 0xff452c89af12fe)) (q (w 0x1bc429d8a311bea 0x15442458c5b0dd6 0x39dc13086f5060a 0x33c7064c5b880e) (w 0x28cc2da84051d12 0x122c4c383050bae 0xc1662d828b14c2 0x316e0c181a5098d))) (q (q (w 0xbba31fc7110c7d 0x2fdc4254df585a2 0x1cbc2028d389c1b 0x36246e080cf0e82) (w 0xa2c5e887430e6e 0xe94564872e9b83 0x34e45a483fd080a 0x36444b78741135a)) (q (w 0x1d0c0ea8dc10e72 0xc1420386cf0e7e 0x10da182c3051162 0x3b221ebc3d707e2) (w 0x335c51944078916 0x2b26655881c886f 0x32ae3c187890ad1 0x253a69cc53b116d))))) (q (q (q (q (w 0x8f44ee494f85ba 0x34164258d0493bb 0x33ea6e0c4831d51 0x20c6904cfb850e) (w 0x366e0af8d9a9a43 0x472739c48912ed 0x16344df411d8536 0x386e2748e1a937f)) (q (w 0x1362722c4af1c89 0x51c2ef44d9894e 0x35260a38d488bbf 0x243257ec4a915f9) (w 0x5943274487890e 0x24362c68ad08c9f 0x191a568c48912fd 0xa343c1464788f2))) (q (q (w 0x31de4c08c768f07 0x384a347c4810d1d 0x122446a4e139302 0x3a2623f8ea691ab) (w 0x35aa4bec47912f9 0x163471d4d6b8102 0x32262408c889c77 0x1a5a355c5890d55)) (q (w 0x148c6ff447f88fe 0x11e623c890c8d2f 0x3832240c4810b81 0x3646d1862f1a5a) (w 0x14144df45c1840e 0x3a6c3bc8d2d0c7e 0x3ae4431490d9b46 0x38361d08dff90ea)))) (q (q (q (w 0xbdc3f8847b0fad 0x207c6a08a069d4f 0x2bda503c6ef10ea 0x33ce17882f519e6) (w 0x6ea754c1c91b49 0x141441f4eb9838a 0x24cc4d784f69d93 0x156c25b853089ef)) (q (w 0x190c348889908f6 0x12de1d686b30d72 0x1b9276cc28b1c1d 0x3b642eb88cb0fce) (w 0x161c2eb84231196 0x2c6412d4ed9860a 0x175c4658533040e 0x2c6613086c30d2a))) (q (q (w 0x1cca770c6630dc9 0x3b6618288151db2 0x1bd2771c2c90419 0x3b964d6853b1576) (w 0x1f9e37787e70e79 0x15fc23584690f19 0x1bdc28286fb04f2 0x1ca439d86cf0e86)) (q (w 0x2aec366478d8e3e 0x1bec08a857e9dcf 0x2aec3764ee98a0a 0x3bac7748eb69dd7) (w 0x1f9c3c6812f1dce 0x3b94455855b0336 0x1a8435988cb0c06 0x1baa3c6c8a70bae))))))) (q (q (q (q (q (q (w 0x338c4854ee79576 0x1bc2776c7430dea 0x1e34777c73f1576 0x25fc0708a308f1b) (w 0x2094397882101c3 0x208a3c6c78d0dc2 0x2aee3a086f31576 0x2e5c371478d8f1a)) (q (w 0x1b3436785d71196 0x396c6ee4ef18812 0x25fc46580af073e 0x1cbc40f840f0bae) (w 0x1d5c40b87d70e12 0x2aec3c68ef10dc2 0x25bc4a38b488f1b 0x2dc4d44e5b8e72))) (q (q (w 0xc741f48ba5015a 0x396c26384c502d6 0x1b0c48384a30e76 0x156c0cd84cd0c06) (w 0x9e439488a70d42 0x3b9a056c6cf1156 0x128c77584a11ba6 0x2b458c85870846)) (q (w 0x1a84455855b099a 0x3bc477788a71dca 0x2de070872e815b 0x11ac29a8ee31d9d) (w 0x190431085f5076a 0x2e5c07f8d5b0b52 0x1acc34a840f1bba 0x2dc05780a90b66)))) (q (q (q (w 0x25fc46988a70d86 0x344c384872f1042 0x20943ab88170fae 0x2b611e80ad0dc2) (w 0x3b6409c813b1576 0x3866cb8738816f 0x161c211828d1c1d 0x2dc39988d30b66)) (q (w 0xa345e64279860a 0x13345b8446b816e 0x754655873d0c83 0x2c7258cc743051a) (w 0x372c6c4894707fa 0x260439d8b191a3a 0x192c2c3868d051a 0x19043f34b1991a6))) (q (q (w 0x1f9e14681d51956 0x3adc3f38d1d1db5 0x1a342d98b191dd6 0xa344c0858711a6) (w 0x11ac13c80b7110a 0x11ae5cb8812816f 0x1c2439788d30b66 0x2de13c8139016e)) (q (w 0x141466888a70d0d 0x1f9e141865084f3 0x2c667618a231b6e 0x2c7607d8207057d) (w 0x2dc624d8aa30871 0x36325e6c45d1b19 0x34344694cab8e42 0x1ccc64e86e50166))))) (q (q (q (q (w 0x8546b24d0d902a 0x266c5188cec9acb 0x26b451686f49b2f 0x28b439f4ddd9462) (w 0x22ac6898ddd0de2 0x11dc6b283dd01f6 0x126c24c8aa307fa 0xbc414182611436)) (q (w 0x20da551c8d30b66 0x125a6eec7431d82 0x2aea093c46d024e 0x80c0e681c51546) (w 0xbc4179828903aa 0x2a8e05b83051a1a 0x1e3655182d50f19 0x3632551c28b05e1))) (q (q (w 0x21144218847130e 0x1d0c75f88369a1b 0x234c2d98cab1c1f 0x20cc5cb87189cb7) (w 0x391c3a04eb78e7e 0x396c411871b106a 0x29644998e0f1d6e 0xb5468688d30b66)) (q (w 0x2dc3c68aa30582 0x10243ac478d860a 0x3422551cecb1b42 0x18ba686c2d305a2) (w 0x342272dc2d305a2 0x2a8e13082831546 0xb5416880ad1a11 0x3b0c5118aa305e2)))) (q (q (q (w 0x3422056c0b70f1a 0xb4431787791956 0x3b0c17a81cb0582 0xa2c17883051632) (w 0x2b605b878d015a 0x3b4400680130ba1 0x15441688ebd02d2 0x17460e5828d1302)) (q (w 0xbd23c6c1d515ed 0x2a8e1468ae90ba2 0x20b2056c0b7015a 0x2de1f48b83063e) (w 0x2dc2574cb9d09e9 0x240a5c4c49b1712 0x14146684903873e 0x2e2650d8b889957))) (q (q (w 0x3b0640e84090dd9 0x32da76cc1f7069d 0xbbc53e8edb82fa 0x3b8e14480ad1db2) (w 0x20c0f48ce701ad 0x5f412c825d055e 0xbbc7718d9d069e 0x3b6614480ad1db2)) (q (w 0x227e668889f1145 0x542095c1010255 0x101425b4ee3842a 0x34b43178c0d121a) (w 0x20ec0f98d050eb2 0x12de0f98d37041e 0x13402283890bfd 0x31ec6be82bf021e)))))) (q (q (q (q (q (w 0x12de17688cf096e 0x35f412c8ca904b5 0x32a672c8c7b98f6 0xbb425b8135193a) (w 0x12844d844b783e6 0x20f4413853b075a 0x20544218841107e 0x1abc75d49b1908e)) (q (w 0x20d24d8c9b11c5a 0x26c4422887d0d5e 0xbbc130828b193a 0x2b453e8ed9096e) (w 0x29f476c84a31a6a 0x102444f44b7815a 0x1e3c36a853b0a0a 0x1e5c3c887990f0a))) (q (q (w 0x2d8a44fc7950f26 0x32ac42549b1800e 0x37741038d371bfe 0xbb46548ec118f6) (w 0x26bc453868703e6 0x2d8e46985b314b2 0x31ee4cd8d9719f9 0x32a640d84090dd5)) (q (w 0x1024378853b0de9 0x32a4267855d1a26 0xbbc1308a0718f6 0x3b6445386a116c6) (w 0x12dc09d889f0272 0x12dc09d8abb015a 0x1bf456b8786913f 0x1e5c39187950f32)))) (q (q (q (w 0x128c69a87850daa 0x12dc09c813b113e 0x3b4a25bced9015a 0x1de474d8467080a) (w 0x36dc31f87591a5a 0x233c16a82d105a6 0x227e0c38cb68e47 0x1c8e25b8ed90e45)) (q (w 0x1ae444c88a31b7d 0x368428284090afe 0x1d6469687791d36 0xb0416882d31b46) (w 0x2b02503cd0d119f 0x384255dc2d105a6 0x2aec560c18712ca 0xbac391813b140e))) (q (q (w 0x2b476c84b705d2 0x1c8e66e8524896f 0xd841c286850a4d 0x144c15f804500c6) (w 0x7b42928185049e 0x336460581b303d6 0x7ec29189d31262 0x18c36283848d0b)) (q (w 0xabc12b8c710352 0x149c0f58cad09d6 0x346c44f817d12f6 0x7ec291868505d2) (w 0x15fc22e8e1c8353 0x13ae2bf8c530b06 0xd3a44fceed1049 0x6a605684b70352))))) (q (q (q (q (w 0xbc413082831d95 0x7dc50381f303ee 0xa2476544b7993a 0xbcc17a82d304c2) (w 0x12de64e84b7142a 0x341435c8405171d 0x36dc4868d091a5a 0x7dc16889271d36)) (q (w 0xa2c17a82f11a7a 0x13d225bca7d096e 0x25942518be90d7e 0x238c6d146bf830e) (w 0x341c64e89291d36 0xa0c0d18d0b03e6 0xbc41798b0504c2 0xb7c35f84b705aa))) (q (q (w 0x12de0568a7d0352 0x10a2486c28305e1 0x286c056842998ca 0x238a4bdc1a9096e) (w 0x368474d87590812 0x342c6838da31252 0xb7c17882610506 0x281c471c1f303ee)) (q (w 0x6a4056897b03ee 0x25ec35f842892f7 0x12dc0d480ad1436 0x12de056834e8853) (w 0x368c28285a119a1 0x7dc74d82c11a0a 0x34b435f81cb05a2 0x24a425b81f71a1a)))) (q (q (q (w 0xa2c17881cb05a2 0x10a60d480ad0852 0x2c141a786bf11c5 0x6a4056842905aa) (w 0x342435f88ce8853 0xb4c145828919c2 0x10a450a82f305ea 0x2daa214c1a9015a)) (q (w 0x2aec58b44b798f6 0x7ec50a8db28b43 0x288c2d0cec30b42 0x2b40d484290d7f) (w 0x211c2028824815b 0x10a616e89168353 0x21144238279107d 0x1d02467c841107a))) (q (q (w 0x39dc39e48e39cee 0x24a673b8738922f 0x39dc3a182790e75 0x9e647189171252) (w 0x245e17688e3869e 0x2a8425b492999e6 0x98418288cf122e 0x1c6c76f874092f7)) (q (w 0x24a6494897b140f 0x65401d82211a91 0x13ec27e857f0aba 0x19f448f8899097a) (w 0x1a1c344868b0cd6 0x1414250853b0a3a 0x1e3c3ca8791099e 0x1e4c3c587970f32)))))))))) (q (q (q (q (q (q (w 0x1fdc382831a8d13 0x105420d84b710b6 0xbc4130849b07fa 0xc1449488cf05aa) (w 0x1a2605689170d12 0x1c4c39c8ee9025d 0x33f4267855310c2 0x1474628855c8aa7)) (q (w 0x1acc35086870aa6 0x154e46985b3114e 0x1a2e25e8023157d 0x103c1cc839f1506) (w 0x21a437a8ced0942 0x154c43d885d10e2 0x2d22207c6c30cde 0x218c39e84a1194a))) (q (q (w 0x103c4398d4110d6 0x233c09c84b707fa 0x103e130830507c6 0x5dc6ad863106ad) (w 0x2e5c521839f035e 0x16cc0ed81dd025e 0x234c1cc867f0846 0x1c6c3a08a590b0e)) (q (w 0x219c43781390942 0x1dcc3fa887d10ea 0x9e42078879108a 0x15fa13cc305015a) (w 0x368c69685050d82 0xb4c1448e9b0ef2 0x285417982f50582 0x9e61a7868904f2)))) (q (q (q (w 0xc3617f830d1525 0x3a6a1cfcedb1a19 0x7dc6828da31956 0x1cf46c78738881f) (w 0xb445aa82be8aa7 0x29c0b581e10aa6 0x103c107825b04b2 0x1b0c33788a70d0e)) (q (w 0x34b45f745539a7a 0x32dc0be8da31d36 0x154c17782c105a2 0x154e69e88a70d66) (w 0x128425e816b1d61 0x21c44348ced0e86 0x1b0c337887b10ee 0xafc0538b548c63))) (q (q (w 0x7dc69b8d0d04b6 0xe7c177468990b6 0x141427e81ab0d12 0x219c43787410942) (w 0x18c42a9887910ea 0x296433f82791a7a 0x103e0f9840e873f 0x34b42ae84cf1b7d)) (q (w 0x21c57845539d36 0x93c49783f7057e 0x2b420781eb04a6 0xb4c25b83fd0d0e) (w 0xa0c14485530366 0x229c350839f04c2 0xc74576440f84f2 0x1d0c25084bb0262))))) (q (q (q (q (w 0x21dc438886919da 0x12dc1fe840f10f6 0x19bc2eb88cb015a 0x103e1cf82610d86) (w 0x4c403580af0b49 0xec0d885e1025e 0x14140de8a4309fa 0x21bc3a08d090942)) (q (w 0x21f443a88670de6 0x103c43c87730fea 0x19fc1cf82830512 0x7542eb8a591196) (w 0xa2c471427984f2 0x1284336439f84f2 0x34b469b884b099e 0x34246d1862f1d36))) (q (q (w 0x81c1cf8d3d02fa 0x33c12e816b041e 0x2b413c828b1a46 0xa2e01d85de84f3) (w 0x1cca1cfcc390e19 0x25fc609440f95a2 0x9e425188c31c96 0x128c4618a7b015a)) (q (w 0x2ba22a9c0ad04f2 0xa2425185d70b6a 0x154e13c8553069e 0x175c4658e6f1999) (w 0x230c2a9880b0e7a 0x154e05682790946 0x25941448c5b1c21 0x128c2a981871a6a)))) (q (q (q (w 0x2e7412c455384f2 0x1bdc5e687308b4b 0x2ec2318c7430e7e 0x19b609c8a7d060a) (w 0xef45668c350ea9 0xf740868bb1024e 0x80c0e681c51aca 0xbcc1448283160a)) (q (w 0x19b4178834f060a 0x2b425188c305aa 0x3842093c55304f2 0x34d22a9c28903ee) (w 0x61c4b285530946 0x203a093c12704f2 0x2bca13cc34b1182 0xc14399455387fa))) (q (q (w 0xc14423466d869e 0x2dfc12c46898f32 0x87431846c194f2 0x181c45a80351786) (w 0xfd453380d1063a 0x305c1fe81bd07ee 0x98414182891156 0x81c03a83a50d82)) (q (w 0x26b44b785330a62 0x1cec39a873f0e52 0xd3c52c89af0e72 0x149a318c127015a) (w 0x1b060ff89d31a56 0x1c163188e77069d 0x81c4f68c9904bd 0xff41fb83a50a6a)))))) (q (q (q (w 0x3adc3c5c53b1462 0x1c14130897f014e 0x26bc46985b30c62 0x16cc70780ad14b2) (w 0x9843c5463191a6 0x26bc4bf80a70626 0x19b4182884314b2 0x4d434489d3069e)) (q (w 0xf8c318813905aa 0x2b42189c127015a 0xb442e04631814e 0x3b2a2e0c2f114f2) (w 0x170413082831542 0xc1458c8a59135e 0xc4c7618a230b42 0x4e45034313824e))) (q (q (w 0x34222d0c305108a 0x3b0c5118d0d121a 0xc4c3cb85a10b83 0x34dc2d24313824e) (w 0x16d45e88e770e6e 0xbb44c745a18bae 0x383c29d85a104c2 0x234c35085b31d6e)) (w 0x49c1898e6b114e 0xb4b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948714),(30,584376614251204040031361687691),(31,337597496985612415992382253595610322280600),(35,66526762246199),(50,13825851535),(51,117659959230615),(59,127242468005662085500534803),(74,64383048328715367900954771),(81,65289927314005958895829145),(86,9150548936995348938846),(91,846820504349002472911067013142),(108,1026919683100868776),(109,12618009843415447429145),(112,1035941169831927838),(131,163418362162067680691423887366),(132,222849155601896803509655912454),(142,1013428676367556761),(147,9150666030585660571742),(148,157240564899862),(149,12654889822959584911382),(153,576512431430516758),(166,873790146729820294),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(172,873793445264703622),(173,873797843311214726),(180,107214464712872),(189,10847144907794660253702),(198,819750800968704134),(199,1035923583082487942),(200,1035927981128999046),(204,891425031574052344718624047174),(212,1008923972597653593),(216,1342097980676988938),(221,95669055742090),(233,37783211917454912755327005),(262,1378131176279400466),(267,100067639189650),(273,14020966716625669070901),(276,1085473625216540847),(282,113812742455430),(315,1441220608355999797),(316,9150625510279413874763),(320,118479157797546218477649944),(325,30225912736189258144243752),(339,1116998273120780440),(341,1116994424628682904),(359,307039355139001662269479469084),(386,7121267441558950232111),(387,1805998431794724930),(390,74961665925841412739850423),(393,74961887187676260299964510),(403,1468220762757849094),(404,1468229558850871302),(405,1468229559387742214),(407,132506654875817),(414,963883583378350214),(415,1035941177416278150),(416,8486466158039662133442),(420,1085494518286508233),(422,247615514129579598823825883142),(423,11677712430),(427,12175256455500821782538),(428,32040223946947669793529866),(429,12175328519691929477130),(431,13826097355),(432,13691871370),(433,13826089098),(436,1630361895557636173),(456,15053052125886106165314),(463,9150593952648576835612),(467,247615514129579597171806781446),(468,19109680895795185690650148076645335046),(474,12470404365078758055954),(476,14363033811),(477,7896161342680993431751),(478,14228807826),(479,14363025554),(484,517250467903357363642553964616033355006018),(491,74054971570132142487961751),(494,465519862336850895076083253388),(515,702631917124304984),(519,1008876691718266902),(521,297135835857889432578000699416),(523,9187505488733838868674),(524,8412692696941886718105),(529,3481903),(532,869290946961080477),(533,9187505488733100589209),(535,8412728726838417309849),(537,16443408563),(538,1117015867454570701),(539,7600761190285459570776),(541,74961665925842512922214550),(544,111829881506892948152139803),(560,2028481148842748835564244988674054),(561,14942425704640249831490),(562,1012672735531866483567863734306),(565,1288147146943750173),(569,15034196124),(570,932353984919879819),(572,563013731606028348),(573,12618090910408166268998),(574,436884902009831455),(575,34760233285634986286137366),(576,7017998479299053705295266750611462),(578,284758853980834210783664201807),(579,391843957598208031),(586,247613398103490328662056001554),(593,227),(603,614090803520804295285907587128),(617,13208413748962376736809),(618,2535600816102142132265419658395682),(619,1621357445551800360),(620,36271648864090106494255138),(621,891425031574052344718489354278),(623,16175128777),(629,114853708824070248878407740),(631,1117024664621465800),(632,1080992019110232232),(633,1117020816129196200),(634,9150666051479267508390),(635,69288605738238080202272175032671887442),(647,309519165997517728723721584674),(648,13429734148749316948012),(650,16108069036),(651,15906611372),(657,16175112368),(674,8855486620551492485288),(675,921139219441970303187357696050),(677,16645005524),(678,16645005492),(679,16443408564),(681,118207567044691),(707,28455207006),(715,16107184225),(718,122106267599560895718228032),(719,14351864145614343323654),(720,596745436395575768583548682287),(721,14499438098204019736582),(722,41209982827524545424566481323578605615),(723,14315123789751604543522),(724,14942159955973048975366),(725,15089733908562725388294),(726,15089887040847405711394),(727,3449143),(728,31435871654542306642878486),(729,3514655),(730,3547439),(731,3121439),(732,14499591230488700059682),(734,3449113),(735,3547417),(736,9150670534185288204408),(737,106114684657824),(738,3416349),(739,4612208486566060326968),(743,1085494518957400233),(744,1121502422772408497),(745,14794739135668052885538),(746,1769969634775760962),(747,28992077918),(748,3187015),(749,4612122919274195460125),(751,30225064158939170161885194),(753,19948973322278186973741062),(754,3350827),(757,576517383460937775),(759,29058523174),(760,3186995),(763,3350835),(764,3383607),(766,11179190810219624415279),(767,16107962574),(768,3547447),(769,1693423836756484184),(771,80273610948638),(776,7932924192900087103622),(777,3547457),(778,1787984033285242946),(779,247613398103490317664657686534),(780,3318087),(781,3318091),(782,3318097),(783,1824012830304206914),(784,1837523629186318402),(785,3318099),(787,1035908187906162790),(788,1837524728832122886),(789,136903627759817),(791,98967590600818),(792,83021718478879),(793,60147527928094857838059594),(794,3514703),(797,1080944184179867760),(798,3187027),(799,810742502202245148),(800,13577853047340541026411),(801,3383639),(802,34760011924705551143452694),(803,316947410253454002462005059606),(804,4612208486566060294173),(805,3514711),(807,9187564032778806100141),(808,106115221594272),(809,2842911),(810,1612398074985767010),(811,355825057190371354),(812,3514715),(814,1116972981198831736),(817,4243161012903637934105),(818,3514721),(819,11437373169657520209951),(820,194069641224223),(821,3383655),(823,3449191),(824,1040455773166624942),(825,2170475350252355925755882562535503),(830,3383659),(831,3416427),(832,3481963),(834,9150670534185623937199),(837,59485062437019639940397353020015870023),(838,3481969),(839,576510785384693830),(840,3383667),(841,14020376746725965987948),(842,3449203),(843,1085489020795371696),(846,1026942225639629000),(847,1288077325875011610),(850,316949224343182218854402818104),(851,7896138818633998917771),(853,309521584070549424160954171448),(855,68725987041368),(856,1950089428668301334),(858,72846340947973834312057026),(859,123709555318987),(861,16175136971),(862,4612231016111955312734),(863,1085473625350602798),(864,1085473625417900201),(865,28186771550),(866,9150670554529273569480),(867,1121528813870399686),(868,9150670554529273577672),(869,1914091971288039519),(873,684627416971264024),(893,114852565094406983399596124),(912,15100805213),(913,9150670554525783654568),(930,14020088512500852293692),(931,783706608773414958),(933,819735405792378934),(935,864771402066083904),(936,23287824478),(938,927821796849270862),(940,963869287847886934),(942,80273610948698),(944,1008886590141939808),(946,4722848418613416312911),(948,132505983885488),(950,3468240117676453912601),(952,2454431560583041301546289728946210),(954,15100256345),(956,98967590600828),(957,1121523865061171369),(959,846849518089057878094811643982),(960,16443449524),(961,1121523863517585588),(964,75264672256576809529155758),(966,8855306451275012636719),(1009,316949224343168704206558650393),(1011,106115154485408),(1026,927840490828922958),(1087,1117024664017289336),(1088,3383583),(1089,1445707159513022486),(1090,1121520015226888345),(1091,2941231),(1092,113813010866315),(1093,9150621011627119288416),(1094,9150621011629736509529),(1095,70375052943420),(1096,9150666047626010296409),(1097,1117024664621359281),(1098,62478746394127924395127306217507848288),(1099,4722789856972504293398),(1100,3449209),(1101,8892393559566422908984),(1102,4722911482203211309112),(1103,8486466157486550253656),(1104,118761685901447),(1105,13872496542763753201752),(1106,2892063),(1107,27717009502),(1108,4685796227187843842207020426387478),(1109,4722911482202540408888),(1110,1026919682631073959),(1111,36574286196931022469922886),(1112,16106922014),(1113,3481959),(1114,38689869460746878073749542),(1115,4464634545523806421080),(1116,15200693644017212915768),(1117,968389932254576791),(1118,13893189703),(1119,118210788769875),(1120,127008023109834),(1121,9150666051479267893455),(1122,113813078196363),(1123,16106995809),(1124,113813010735243),(1125,3547423),(1126,1360143716006092842),(1128,16106922074),(1129,28723642462),(1130,70374046031898),(1131,3468199578132176691222),(1132,13892698183),(1133,1835103),(1134,932354531118497878),(1135,10551947485560401289245),(1136,113813212414091),(1138,1288082823433150489),(1139,123709823656089),(1140,1044962122311065775),(1141,1121523864993988761),(1142,123708548317337),(1143,963850593868234838),(1144,3481935),(1145,1031448022679232632),(1146,1085473625417785504),(1147,4612231017210325770269),(1148,1753183),(1149,15033958529),(1150,86322065752154),(1151,123159664533590),(1152,80273610948732),(1153,279804675123336578405436293154),(1154,4722659247084544401430),(1155,3449175),(1156,2810143),(1157,396364600662286361),(1158,869298094457921696),(1159,3468240117676453912598),(1160,963870386218524806),(1161,134705275666645),(1162,23018725414),(1164,9150548936445525671993),(1165,1040432131183337622),(1166,9150593984536427307062),(1167,3416445),(1168,1121530462063755417),(1169,9150593972441799458873),(1170,2434136757675242939008448914014232),(1171,7896075762191498395694),(1173,28413003779752411055472662),(1174,1747451636638908482),(1175,14430003350),(1176,1085473625686343855),(1177,3416411),(1178,8658034718),(1179,136352327803005),(1180,1121524408642306150),(1181,127008023109774),(1182,238046348001302),(1183,41377109994087445669221091778103935170),(1184,9187528005075795230806),(1185,16644833409),(1186,136355549806721),(1187,5839151134),(1188,2941271),(1189,7969961814927749578899),(1190,113812742463627),(1191,1085473624679514269),(1192,1035945575462789254),(1193,127008023109836),(1194,113813211955339),(1195,1040432130981970062),(1196,13893206214),(1197,126450683011155),(1198,68725785501725),(1199,105558955417664),(1200,7969961822627082592394),(1201,85769021038653),(1203,132502896615590),(1204,16643981407),(1205,614054529363309102598229131288),(1206,63228831621150),(1207,6913024030),(1208,1008869545362612320),(1209,1008892084880662555),(1210,113811266068619),(1211,423364206046470166),(1212,972895731307430035),(1214,576514084724531229),(1215,70375052664854),(1216,16711983288),(1217,132505715417264),(1218,819750800968704143),(1219,15033663581),(1220,127007485706375),(1221,16174678121),(1222,16174678125),(1224,132503567728809),(1225,118211392684167),(1226,113812742463623),(1227,1695939),(1228,1035927975893524519),(1229,4722911475605470642232),(1230,15906472108),(1231,113809588076679),(1232,316950433453554850310979813432),(1233,2066283061725920313382),(1234,381132868086438622484051445136945460723722),(1235,29922832695026112912244742),(1236,2170465435547780508135207559380998),(1237,15533207919153485086776),(1238,136347294523422),(1239,3416435),(1240,163424407602926079720237907974),(1241,1666447872617250931),(1242,1116998267818156087),(1243,132506721984687),(1244,113810661818503),(1245,13651153631026661179442),(1246,1116998270905163831),(1247,14020088509751603503133),(1248,1441222257623441463),(1249,75264155684704447117074579),(1250,13023977843318680387640),(1251,114853561236600261303566360),(1252,864757652734271518),(1253,71637267540893617756922050),(1254,118211393175753),(1255,103915594293390),(1256,96218677321870),(1258,16107061345),(1259,108208048306936699987705926),(1260,927808051544481870),(1261,14020088508102268911676),(1262,83568722632727),(1263,68917073721256414755258518),(1264,12885680192),(1265,1013428127551529110),(1266,123709555384531),(1267,15101223058),(1268,8412728725739107090582),(1269,131954280882240),(1270,8486326530506415587462),(1271,118211594215559),(1272,9187564043225576104141),(1273,1080969475833340072),(1274,9150670557827942875336),(1275,8412728726839155589314),(1276,968389382498336903),(1277,9187505493132019597506),(1278,13688060629973029552184),(1279,100615380688935),(1280,1026942225236975816),(1281,75264487744119319828267208),(1282,1035933475129811008),(1284,136903694680169),(1285,75264635363109006095352008),(1286,1914089222441615402),(1287,1035947225669820618),(1288,19260629034),(1289,136904298913952),(1290,106115020226720),(1291,74960522106096258303393944),(1292,136904768684244),(1294,136905573728361),(1295,106115221528736),(1296,1116958686003912803),(1297,132504104575136),(1298,1121502422369714342),(1299,119310837670039),(1300,10551960978765486702617),(1301,136905573990569),(1302,1288077324264357913),(1303,226507516026905),(1304,4612231017210527285304),(1305,576514084926357592),(1306,4722789871818260496410),(1307,12765709898993713274909),(1308,563003285842837578),(1309,247615514018881117781284241414),(1310,1121520016703504534),(1311,1441220604597829661),(1312,1085497268139204777),(1313,13356005721448725102666),(1314,136905372786864),(1315,869298094524833945),(1316,104576031414278396255133725),(1317,132506722271453),(1318,1040449725517127830),(1319,12765709902292852490266),(1320,113812742455463),(1321,13892804747),(1322,122407096840658888262115334),(1323,108202698242195238399959087),(1324,27918336094),(1325,4722929486155689426973),(1326,113261912268854),(1327,16175136972),(1328,106115221397657),(1329,4722929496601989464156),(1330,4722789852024635015190),(1331,118761685926023),(1332,13893189767),(1333,1121530462130856089),(1334,1013416031648415897),(1335,15101296729),(1336,69521204589670402503540930),(1337,118211594469465),(1338,616567892894588977933727752392),(1339,136904298954967),(1340,8486331036855090659496),(1342,131956429144110),(1343,123159128227894),(1344,130307229155533),(1345,13208413754460270772294),(1346,972895730904776839),(1347,1040455771153162409),(1348,70126220951341723301773506),(1349,1040455772629491847),(1350,1121530463808970968),(1351,1121502422369616022),(1352,1080992019110232231),(1354,131956429209654),(1355,131953609793590),(1356,16175169641),(1357,38689869442725882091987023),(1358,1116992773347090489),(1359,569520428081687583222958457026),(1361,136902151168160),(1362,1040450275608510671),(1363,136905372827879),(1364,1121502422705299632),(1365,1121530462130938039),(1366,123709555384477),(1367,123623216985055448724135946),(1368,123617277192009961460531234),(1369,13892698187),(1370,563016480385097753),(1371,104576695564619044209549341),(1372,8560329705972183711912),(1374,70375052943416),(1376,1040432681274704047),(1377,10551947485558790660121),(1378,63140926257732844179407102635525439554),(1379,111230362982074064168689772),(1380,1008923974476578905),(1381,828762948696940713),(1383,106114684551229),(1384,70374046031894),(1385,106115221553325),(1386,1950129011758170168),(1388,819740898450972726),(1389,8412728729037172129949),(1390,38690090848697360352739384),(1391,38690238436166247341867100),(1392,8486466158039796375752),(1393,118761685901513),(1394,127008090284233),(1395,95663887704110),(1397,8412728726288393060509),(1399,819754099772031030),(1400,7158129430352400441490),(1401,118761685434451),(1402,175934276632641),(1403,8855306451275415355552),(1404,8892393620596365664417),(1405,136903694680181),(1406,33853944816845430664478764),(1407,9187564041576107311298),(1408,31133086873890274500886550),(1409,106115221422141),(1410,869298094457725081),(1411,931039717589282765553613455448),(1412,114852675792886373922201692),(1413,14228807831),(1414,118761685942470),(1415,118211393192137),(1416,1085494518957547718),(1417,132506990485703),(1418,8412584596254762442891),(1421,9187564045974489211056),(1422,103365501935643),(1423,127008761258150),(1424,157236001693727),(1425,106390195055573523063570461),(1426,1040450275608019079),(1427,103916064104594),(1428,103366625956794904088928263),(1429,123709823656093),(1430,16617195862012337906097594810427957266),(1431,13892149319),(1432,123709823836361),(1433,118761684885527),(1434,75264524637588223578980520),(1435,1121523315976560841),(1436,1103508916796055759),(1437,70126220951343373106135234),(1438,1121502421899804825),(1439,1121523865866707160),(1440,9187564043226448634072),(1441,136905372664009),(1442,1121515068699639988),(1443,83021718601759),(1444,4722888963654916227154),(1445,38689906390266022139248722),(1446,1121528813937426601),(1447,100616455241875),(1448,1612416766616059942),(1449,16443408573),(1451,15101263965),(1452,100067437764751),(1453,1121520016703463627),(1454,35063091988392191936053318),(1455,1085463729074946190),(1456,13893156939),(1458,1044962122311327951),(1459,113643749955257346237980728),(1460,13208386729564038815814),(1461,9150665986049466630200),(1462,932356186829086859),(1463,8486322025257252274310),(1464,9150598488137263218840),(1465,1121515068766748853),(1466,1044962122311000233),(1467,1040455772629557383),(1468,14564352146),(1469,1040450275608486035),(1470,1040449725315375251),(1472,869291496448458905),(1473,12618090910408166268950),(1474,13208386729564038815782),(1475,106115020071065),(1476,9150598488137732980888),(1477,123708011389021),(1478,1049465169229701254),(1480,1040428282691272873),(1481,869298644146520118),(1482,29058523178),(1483,157236269932573),(1484,16107962398),(1485,932356185218171014),(1486,20268245039),(1487,134702389682322),(1488,132506990272685),(1489,109416051325434550532440138),(1490,576512432504389670),(1491,118210788769938),(1492,968387729405657223),(1493,873796744135131270),(1494,8486470663288824971407),(1495,8486470663288824971398),(1497,16616688737389691836617105506075492358),(1498,1040432681274695830),(1499,7158124910807975280774),(1500,968387731553378443),(1501,8523413684433464967302),(1502,1040455773166624934),(1503,9187446923793049788566),(1504,69823804979453883109982342),(1505,2089335797133173826439968242941962),(1506,13651113095330943262802),(1507,75263602093181567148851260),(1508,15369437304),(1509,1878064824006098994),(1511,977399330801049742),(1512,132504104665261),(1513,75264487744100076159877288),(1514,75264635255000071962632344),(1515,127008760782983),(1516,113643749973274493660758072),(1517,1121523864792662196),(1518,8486511180284925698087),(1519,132505044328590),(1520,1121528813870399654),(1521,33853612730416107753144386),(1522,66528306159706),(1523,14832722058),(1524,127558852559014),(1525,63228831621210),(1526,1049465171377447046),(1528,1121520016770638008),(1529,1035947225669755014),(1530,96218408771726),(1531,13651113095330943262770),(1532,1080987069697228864),(1533,12617969311018801094687),(1534,8264843975289668640829),(1535,131956429406238),(1536,131950053392449),(1537,131955220553758),(1538,11806618837439822102558),(1539,8412584591307564245127),(1540,564559297937638673671957897362),(1541,8412526042313250930856),(1542,98967590600794),(1543,1040450275608486038),(1544,6936795525814429106322),(1546,14832787611),(1547,98967590600734),(1548,16107814942),(1549,864790096045736000),(1550,7084360468456138932288),(1551,103915661418662),(1552,132502963724459),(1553,123159128309824),(1554,8523413693231168536710),(1555,101716571013289),(1556,127008760971335),(1557,16108003425),(1558,106393072761159820635758680),(1559,13825359969),(1560,10469777501),(1561,824254950485901447),(1563,131955220553818),(1565,1116976276981891161),(1566,3122240455364105195389350213347628507411333127),(1567,968374537145409671),(1568,9187505475537685807239),(1569,100616790917270),(1570,968356393055805575),(1571,13825220698),(1572,69520355917831526730317998),(1573,136353267253345),(1574,113257818792014),(1575,136355548954721),(1576,563016481727455341),(1578,6936777508117518958730),(1579,6936795525814429106327),(1580,8486321992267675230262),(1581,1040455771018895529),(1582,7121271969352598683678),(1583,68915892958479666493153423),(1584,14832705692),(1585,13825294433),(1586,123708548317340),(1587,1121502421899878560),(1588,68727060930590),(1589,7969961829223346929810),(1590,1040445325188653191),(1591,1040455770549117063),(1593,1085466478122491934),(1594,9187577558973266985127),(1595,9187559539074112323751),(1596,1657393389933256808),(1598,13577348635934797389889),(1599,12064621012759039246370),(1600,1121528813870096557),(1601,136905372336297),(1602,132506721837225),(1603,58829174300702),(1604,12765628834750780792858),(1605,69521204589671502350762184),(1606,131957033476281),(1607,6510321694),(1608,1121523315976298665),(1609,1121502422369697965),(1610,69521389052605890301542534),(1611,436900845263970329),(1613,1121523865061171383),(1614,1117015867252736089),(1615,136354475917432),(1616,1121523865866739928),(1617,68175828475979),(1619,6752183951195412414550),(1620,8486466127797655748697),(1621,13577366654731688960103),(1622,96768768655499),(1623,963836847221055518),(1624,8412728719690920362137),(1625,1085473625149415454),(1626,1121502422503882782),(1628,128104850071694),(1629,8597218683924583137414),(1630,113812943519882),(1631,1121520015226929305),(1632,1121502422503882858),(1633,1121514518809747640),(1634,136902150955161),(1635,8892199938323725557814),(1636,1008925627905581208),(1637,1121517817747185848),(1638,157235464626202),(1639,136904701567177),(1640,1657391190910009447),(1641,576504187979350047),(1642,128106460790951),(1643,113260167438429),(1644,869298094457921712),(1645,616567892451844588970341572791),(1647,103915124400158),(1649,1035941172315086919),(1650,69521204589668203077222534),(1651,101167351849095),(1652,75264635363083714307678375),(1653,69521130766659259036942470),(1654,1117019159747502185),(1655,114852565058373786857340957),(1656,15571148998),(1658,1121530463808970936),(1659,1121523863249158325),(1660,932341339932188702),(1661,1121523862846480534),(1662,1117019159076413545),(1663,1117019159009247337),(1664,4624869764775942602002249773301894),(1665,8412584591307564245134),(1668,1116991675178483832),(1670,1116998823144915064),(1671,104576031423285595711594522),(1672,963836848563445846),(1673,117655865303126),(1674,13355924648408021327914),(1675,8892199939422968733862),(1676,85772310077578),(1677,8412584596255299461288),(1678,1121528811319910573),(1679,1121528811319910569),(1680,846772399001231507),(1681,968375087236792473),(1682,1085491220020011184),(1683,13651113095330339184727),(1684,68917073748281861346967709),(1686,1116991675178483829),(1687,13825359985),(1688,16107815026),(1689,124806650757288),(1690,74962256293718160435437736),(1691,1026921332368310440),(1692,37783396492999085888618584),(1693,8412526040113757872262),(1694,106115221545133),(1695,16443400372),(1696,131949516464240),(1697,1116978477884440669),(1698,68915893012527261544734887),(1699,7121289990348647784615),(1700,30225396227355194209665034),(1701,30225912776724953459679272),(1702,932341341543014539),(1703,4949432886693967323635782427803794),(1704,9150404784419448447030),(1705,1121502422705234089),(1706,108203325485551235583762502),(1707,616568195126043881590753001672),(1708,5050926654472551477993647613075656),(1709,123615100178952994481725446),(1710,1121523865665331384),(1711,1012654900665982928595003260938),(1712,824258249020907674),(1713,846774597890318483),(1715,8412544060559849742471),(1716,8006783227888810475654),(1717,85222285762590),(1718,702630267588403230),(1719,120960775356446),(1720,103367622207080622914215958),(1721,9187491977930661314694),(1722,134704402981043),(1723,1085494518219399344),(1724,132504909906093),(1725,824258249020907659),(1726,846777897297723539),(1727,968374535332282392),(1728,1878064824006230066),(1729,1085495065290563751),(1730,968375087236792467),(1731,1040432681274720431),(1732,8523422683936205406358),(1733,869295895166189739),(1734,4612231017210527318076),(1736,9187564042674343698606),(1737,968375087236694151),(1738,1040437628540108969),(1740,136904768422068),(1741,136904701386921),(1742,1013416030842986649),(1743,10201325592),(1744,810742502202212376),(1745,98967590600810),(1746,1026919682631098536),(1747,8486430115490425069607),(1748,468430992672415782),(1749,75264524642109965081100456),(1750,1974501),(1751,1035891143395270746),(1752,1008919573410086987),(1754,963853886832238615),(1755,1008905284121591904),(1756,13825204315),(1757,963870386016215063),(1758,69518842685763405895426071),(1759,1035926881885814886),(1760,12765628834200420605963),(1761,4464630029828476887065),(1762,11437373169657520111647),(1763,11806492703664571342873),(1764,7932973744041330139274),(1765,9187564043225643098295),(1766,10588994098295986184221),(1767,16645005529),(1768,16711983320),(1769,1360214646318710831),(1770,15053106169082507141186),(1771,74962256293718159898493070),(1772,113646922826765969847402552),(1773,963856642323038294),(1775,1914089222441812010),(1776,1950089428668399654),(1777,1121530462734844057),(1778,127008760971369),(1779,8892294512816187367510),(1780,7896075754493575372886),(1781,117570471175457090184601610),(1782,8892366571509669748870),(1783,86744375574962615928217629),(1784,1049465169229701263),(1785,136905372541104),(1786,106115221594288),(1787,1013416031648391321),(1788,13872496542763753201720),(1789,238049569267738),(1790,9187564043226448666840),(1791,13651707639209487368242),(1792,1121502422705283232),(1793,616558824216758743311718809686),(1794,75264044999739702894657693),(1795,9187505493130475733149),(1796,963870386016665623),(1797,1121530462734917785),(1798,13651707639209487245362),(1799,19194413180),(1800,8523269561548874842287),(1801,9187559539074112315559),(1802,13651108587333000773682),(1803,64684283546847403920375894),(1804,38689869460746878073782314),(1805,75264524651099022461124785),(1807,105559626547264),(1808,9150404801458388541468),(1809,111830250545370408986271794),(1810,136347495702621),(1811,851280396406726710),(1812,4612167953620597465117),(1813,3911160149773885464603),(1814,16107143265),(1815,1116989472665108589),(1816,176477455179807),(1817,932341891634348167),(1818,75264229273503114548084790),(1819,1441222253865263145),(1820,66497856824778177679360139),(1821,14020088509750865256508),(1822,864761503508070422),(1823,932341341542989959),(1824,72846193216374914296438952),(1825,136905372475561),(1826,9187564044323611140275),(1827,104576695600647841765384221),(1828,604180330333784201347477020825),(1830,35063091929836597465571357),(1831,1121523314097201318),(1832,134705006960819),(1833,1080987064529297504),(1834,106394622638973022024507486),(1835,131948509667407),(1837,106115557032050),(1838,8412526040113757782171),(1839,5755960670030108778527),(1840,38689205319406831834226713),(1841,235851351318557),(1842,188572083085343),(1843,1360118427238653975),(1844,7158165463545855164550),(1845,1085494516742807721),(1846,1080949679992610877),(1847,1080949679992332315),(1848,3948017612972643049501),(1849,355810211635912726),(1850,37783396492988639789719581),(1851,6789226048231976591391),(1852,123314123386405015691821122),(1853,96725208226832058317021231),(1854,1121528813870317752),(1855,963870381855465495),(1856,16617195854582279338946088751977283590),(1857,15571148995),(1858,106115221577904),(1859,10470252679),(1860,56826525286097205461726639515913764870),(1861,132506654736553),(1862,1008872844837150816),(1863,62128715735100),(1864,9187451442787450806451),(1865,123159127523403),(1866,1080977168656080974),(1867,131955220775009),(1868,9150512902143969075257),(1869,1080962878159519856),(1870,72539681625894415052931112),(1871,123314123386407214983512130),(1872,15052993577442286985282),(1873,7114334301),(1874,127008760193063),(1875,1540348726412509251),(1876,1067478468093370536),(1877,1026919682966642856),(1878,108203104088588605979025455),(1879,127008023109798),(1881,871584748658466996424765325403),(1882,1116976278793887833),(1883,19194413170),(1884,97318457401482),(1886,1121502422369706153),(1887,1288115263657173023),(1889,1085473625350676640),(1890,131955220652110),(1891,111230030769513164224397409),(1892,1008875043591921760),(1894,114856808228357050339016764),(1895,114857103412291026710872124),(1896,6789212565475876470904),(1898,66498041350774506225090708),(1899,1035941171577012321),(1901,851281496925135017),(1902,1121523863517585558),(1904,554643081024179251614556282911),(1905,873798945037435014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c42d586290d1d 0x4bc33881051002 0x25fc46580a9015e 0x20fc41386e50bae) (w 0x4d439987df0ebe 0xd3c18285a50272 0x12d405683e30946 0x9e422345a58626)) (q (w 0x2e5c2e48933156e 0x21bc41a8d430202 0x211409c87410e36 0x169443e8797060a) (w 0x3032056c313015a 0xa0c60b863f172e 0x288c46985a10b66 0x49c18980ad1cd6))) (q (q (w 0x5ac6f2855c84f3 0x229c2da81dd0d42 0x34b417885d704c2 0x39ac3f382d50946) (w 0x2b413c8127129e 0x170409342798626 0x2b6056834f04f2 0x1a141748edb1a35)) (q (w 0x49c05681fb0a46 0x2b40ea81270d7e 0x49e7548524815b 0x210213ccacb14f1) (w 0xc4e43a881f080a 0xbd2095c12b1ae1 0x27fc26045a183ee 0xfe41d2831d0a6e)))) (q (q (q (w 0x8546c245a587ee 0x19b60d98da48b83 0xc3618483030619 0x384410a820f1811) (w 0x1692342c18704b2 0x5f465646898942 0x1bc42678bd88d7f 0x223475a88910d42)) (q (w 0x1c1625b88a70822 0x1f343e98d390f9d 0x1abc371478b8f92 0x1e2c382827f0dea) (w 0x3444f6478b8916 0x31e4376478f842a 0x15642088eb51122 0x229c382878b0d0e))) (q (q (w 0xafa2acc0ad0916 0x24c07a47058582 0x21dc35788308f17 0x26cc4f647918742) (w 0x1efc29d80cf07ee 0x143a3ccc7d30f9e 0x329a287c7670fd2 0xff43cc47e7819e)) (q (w 0x32ac3e54799880a 0x2192425c7c90fa6 0x233e29d8c5119a2 0x133c471c5050d79) (w 0x21b248bc81b103a 0x348a471ccfd11c6 0x238c29a820715ea 0x245c06783f7074a))))) (q (q (q (q (w 0x182420283fd119e 0x29644d788a70d0e 0x1a260678688919f 0x21a443d81a910e2) (w 0x2b4245884b119e 0x26bc453868707fa 0x212e361866f14b2 0xfdc43583a51695)) (q (w 0x35044398313019e 0x1e441fe884b10c6 0x1b8a189c5590916 0x156636786cd12fa) (w 0x1ce4389897d1059 0x233e0678e169097 0x1b4a471c5ab1d41 0x2d3a48bc081119e))) (q (q (w 0x1f9c369492981a2 0x56c06f82ac8fcf 0xc343f38e6902ae 0x343c3de430d87c6) (w 0x313a4b2c7cb0f82 0x154c22243138626 0x29c46986591466 0xf7c09245538266)) (q (w 0x229c32f8c2c92f7 0x263e18f880c92fb 0x1cbc2028c8f1465 0xc441e68ce49367) (w 0x35fc2d249d3877a 0x19bc34a83fd0822 0x1cfc4b786c31466 0x26cc64789ff8e72)))) (q (q (q (w 0x2f4471848e9367 0x1efc2028b830182 0x1ee43e2874d0f9e 0x14da471c6650c96) (w 0x18842d581490296 0xeb45c180c1017a 0x1abc34a864b10f6 0x113436188990c06)) (q (w 0x234c332848f089e 0x192c3578ea7104a 0xdbc24a4a0791a6 0x13dc53185330766) (w 0x3b3c0d48d130586 0x1acc361869514b2 0x208440b87d7114e 0x12840d484511437))) (q (q (w 0x102c40d8821103a 0x234c4718a07080a 0x2b401a848b047a 0x2f423048e39366) (w 0x1c2c519897f0182 0x1d6c41487db006a 0x238c40984051366 0x2f4084812e88c3)) (q (w 0x1f6c01a897f0182 0x204c46985b30eb6 0x26cc47184610222 0x156434487188213) (w 0x154c1fe84110202 0x19bc34a8c311466 0x26cc361884b1cbe 0x13c44444618212)))))) (q (q (q (q (q (w 0x2af41308e76809f 0xd3c35787d30ab3 0x1e6436c4689815a 0x1a5434485590822) (w 0x26cc056834f0d86 0xc7445a8da28d13 0x7c41c581f502d6 0x25f402e89751a9a)) (q (w 0x35ec357887b10d2 0x7d400947998372 0xc6419f89751a9a 0xfdc1fc83bd0622) (w 0xc4c3cc83fd168e 0x35ec08489b30022 0x118623086890372 0x118405685590f81))) (q (q (w 0x261c73a46899366 0xed23ccc8370e16 0x17d46c6862308be 0x1d415f820d0582) (w 0x1a542998b49040e 0x9dc5f5853b0d86 0x8f445388370c12 0x20cc34487870372)) (q (w 0x2b43e0810907c6 0x286a084c461105a 0x206c40e84618942 0x261c51984050816) (w 0x14fc24a45f58916 0xeb40348b490a6e 0x21ec43489010942 0x11342278ea3104a)))) (q (q (q (w 0x28cc3578ea70c06 0x1a5444c88d30c96 0x1144230453f8d86 0x118640d8821103a) (w 0x1efa311c3ad1c29 0x101420581a908c2 0x2b4084848b0a7e 0x28c43e94461847a)) (q (w 0x1f2a29fcabd0f9e 0x2af43e487cf116a 0x14fc1fe83f9063a 0x9840688b4f02d6) (w 0x2b4230830d0b82 0x14ca230c1090916 0x14ec13b845f092a 0x8f45198369106e))) (q (q (w 0x128403488290fb6 0x229c30486c30d2a 0xda64168a590cfe 0x30ec40988cf0b49) (w 0x1a541b483fd080a 0x20bc25086c30cde 0x4243ae882d1066 0x42623080ad0f82)) (q (w 0x2e0c1f4898f10c9 0x117e4e98bae86d3 0x1afa230c27d05cd 0xdd44fa449583f2) (w 0x25641c2830f062e 0x22457a8d848a7f 0x5f40f54689975e 0x1abc48046bf83f2))))) (q (q (q (q (w 0x42c203484b8eba 0x2082425c84b080f 0x376c3df88130bea 0x20ca2fac84b080a) (w 0xe2421b47998f32 0x4240268045021a 0x17d4203830c886f 0x122c056823d086e)) (q (w 0x2574384430d8212 0x101424581a90f7e 0xe7c47b86d8880f 0x33c3718eb50de2) (w 0x2b4086840707ee 0x10441fe81090916 0x245c1fb439f861a 0x2b411e839f0bea))) (q (q (w 0x104420283fd0212 0x154c3e0439f861a 0x122c2a98798880f 0x30c44ff84071862) (w 0x21c1df87e7021a 0xc342028411073e 0x42608480fb015a 0x1cb2186c31d0a7d)) (q (w 0x34521cfc73b1912 0x10de3de84078942 0x1f421d4c3b10751 0x1d043cb80ad0ab2) (w 0x34dc38243b18212 0x216c4ba81f5111e 0x6e424a80ad0fa2 0xc4c1d8865d1896)))) (q (q (q (w 0x37ec32d44958212 0xc9459445539912 0x87c10685f3000e 0x196434a8dc10a6e) (w 0x234c3618b490c96 0x1dcc11e886f0942 0x219c41183ad0fea 0x21e424a80690e82)) (q (w 0x2f3a003c109106a 0xafc1fd83f903ce 0x11f445a82c1063a 0x2d3c437826102d6) (w 0x2b43e882150b82 0xec443c800701a2 0x4243a08867092a 0x334c59683ea800f))) (q (q (w 0xeb454d831f07fe 0x1a221d8c8d30c96 0x18241d8882301a2 0x21e4003880f114e) (w 0x1d0443388590ee6 0x125403480ad0fa2 0x1ffa003c109106a 0xec66dc87310912)) (q (w 0x19b223ec6cb0d51 0x12260f781f10346 0x1ce224ac4a30995 0x1d0a2acc82d0906) (w 0x20aa2fac8370906 0x2ea2336c7370906 0x2c62246898016 0x34c34483b08d53))))))) (q (q (q (q (q (q (w 0x120c3ae46cb91f2 0x120c39e47978c0e 0x2b9c3c347999062 0x1f9e1f883848f0f) (w 0x29ca425c0a10249 0x156c444c31d074a 0x1a4444c8a83178a 0x161435986b90cd6)) (q (w 0x1cea467c4cf0942 0x1bea471c82f0906 0x10746e848cf919e 0x233e29d88ce922f) (w 0x1cfa4bec41b15c5 0x29d24c7c8330906 0xfd24d9c41d1ab2 0x1e5a4e9c30305fe))) (q (q (w 0x1b2c47083fb01a2 0x1e5a4ffc3b111f2 0x238a503c0150032 0x238a50dc3a5178a) (w 0x27fc18e88af0942 0x156c35086911436 0xff44fb85f50a76 0x19b447c88db0b0a)) (q (w 0x133c3658a07131e 0x1e6446d84930ab2 0x112c46788e2915f 0x1e644c788af0bea) (w 0x25a2457c8f90ab2 0x19b44be88af1366 0x22be46d88f90762 0x1b1636284af0d75)))) (q (q (q (w 0x1b2652f84af0d91 0x14fc19689f506f2 0x27fe14486c09367 0x1c8a50dc9ed1a6e) (w 0x144c50d81fb13fe 0x106c4fa83750fce 0x22bc46d89f7083a 0x23e43658a070cda)) (q (w 0x286e092813c93ff 0x263c29d89fd17ed 0x9fc2fa8585040e 0x1c8a4f0cd9f13c2) (w 0x27b412f817d03ca 0xe243f389ff13c2 0x27d4289837511c6 0x107c20d89f712d2))) (q (q (w 0x22bc46d83fd083a 0x281c336855911f2 0x33c09e47e78d96 0xf3c1ed83f719b6) (w 0x139c575849b08ee 0x1b2c50384931496 0x28924f0c66d11b6 0xa4c05149fd9c8a)) (q (w 0x2aac2198e1a8147 0x2a0429280a3027a 0x139c57589e1062a 0x19b447c89b31496) (w 0x124c24d86cb140e 0xec446d88af0fce 0x25840a98bbc8147 0x19c2219c33516f6))))) (q (q (q (q (w 0x28c2518bbd030e 0x2d72051c3b111f2 0x2d6429246718942 0x2ef449d895306ea) (w 0x120c3d246cb9182 0x3522241c0a30e4a 0x13ec01d84a702ea 0x82425d84c10afe)) (q (w 0xc7428184d309fa 0x14fc4fa84a117ee 0x1a4448f86cb0ab2 0x1a84351866b0cfa) (w 0x106c6cf82730abe 0x161424983fd083e 0xec447c80a311b6 0x25a429d84830cda))) (q (q (w 0x161625188e3131e 0x141429d847d1145 0x263c2ac8799099e 0x236c2c288c314de) (w 0x238c4b483b111f2 0x236c53b85f50946 0x3c503447d91f2 0x19ae4ee8e088b0b)) (q (w 0x23044a9835d0865 0x216c3fb831a8cfb 0x274a348c41d0836 0xdcc4a947e7883a) (w 0x11f44d988a39182 0x22be33683b111f2 0x1e6446188cf0ab1 0x112c47184a3115e)))) (q (q (q (w 0xec42fa898f12d2 0x36a22fac47d11f2 0x1e2a241c48302ea 0x7ec09e80c90532) (w 0x145c3cb8525002e 0x126c05189671772 0x16143368aeb08fa 0x17d420e83b11142)) (q (w 0x120c3c388f911b6 0x15644c784a109d2 0x2cfc5c684cd11c6 0x228433e847d0cda) (w 0x16142fa88db083a 0x28e05188f90762 0x28c241cd571415 0x228433e847d0cda))) (q (q (w 0x16142fa88db083a 0xec457188f90762 0x23e446d85f5083a 0xec6282850e8147) (w 0x1b7a000c0011879 0x13444d4447d8812 0x5340ab84f48a1f 0x1616018859e8ab3)) (q (w 0x276a2fac3991d89 0xa8c4c0466d858e 0x2f5233ec16702c2 0x137459d478796a6) (w 0x1e5e28284fe8f17 0x320a3ccc99715fd 0x137426388af833a 0x6e45b748cf9b56)))))) (q (q (q (q (q (w 0x214c3f7831a91b7 0x23e64de879a91c7 0x254e2c8858910ed 0x21c44088c89106d) (w 0x16242c5887492d3 0x25fe051897e931f 0x1cc439687650e75 0x26f61ca88769367)) (q (w 0x38024eece97108d 0x28c3a849e185b6 0x22a613988a88ea3 0x28c6e380b11105) (w 0xc3c18884709107 0x27fe0ff8c6688e3 0x348a503c13b0935 0x37445054a6f8526))) (q (q (w 0x162c2c787cc9417 0x29e6634873c94e7 0x21f253dc1391c0d 0x3b244204a9392a6) (w 0x2aee0fb8c669543 0x1682519c0a31465 0xd4452145a18536 0x2b2e54e82e6957f)) (q (w 0x223a247c0a3091d 0x16543e9488f8146 0x1c6a49bc93710fa 0x37bc75f4acd858e) (w 0x204438e88710e86 0x2a7e1e78a9e95af 0x1d0a4c7c98f1525 0x204438e88711492)))) (q (q (q (w 0x20dc2c787c09493 0x326c2748b349527 0x1c1c51b872c95cf 0x1c5451b873a95d3) (w 0x28c2218ae906a2 0x2bd616382e495db 0x3a54405858b0af9 0x3360668b2495ff)) (q (w 0x434085814f15e1 0xfe41d28632962f 0x2042319c0a307ee 0x395a58cc8010b1a) (w 0x3a5427e4b2586a2 0x393a594c8111012 0x6242654b2d82fe 0x2c941c1433b8676))) (q (q (w 0x2afc39e4b258146 0x211a5a3c7430e76 0x42c3aa4b4b9542 0x34a424d4b53821a) (w 0x29cc60087d296ab 0x2d8e0dc814e94e7 0x1ec4023c0a3008d 0xf3c1ea8a7096ff)) (q (w 0x5d46de8738971f 0x218c0ba87b09753 0x2ee651988009763 0x2f162cb8e53108d) (w 0x282a482c0b11209 0x39c44374a0b87b6 0x225e0518896979b 0x2f563898b970e71))))) (q (q (q (q (w 0x28d25ecc40b1d39 0x321c39d4a358146 0x29c45c78c8a97d7 0x2fbe626880e971f) (w 0x300656d8d2915c9 0x53a352c0a30d49 0x304e12f8c3f01a2 0x4c2096c0a30259)) (q (w 0x28c1f241318146 0x4be051812e87cb 0x1112223c0a3088d 0x28c22144458146) (w 0xfa605183e88887 0xf9a1f5c0a307d5 0x28c22443e78146 0xe0e05183828893))) (q (q (w 0x25724bbc0a312ed 0x28c487495d8146 0x28c60518a30921f 0x229a532c0a314c9) (w 0x28c45548a78146 0x1af605186bc9157 0x1b0a2ebc0a30bad 0x28c52c46c38146)) (q (w 0x234e05188d294b3 0x1f8a2c3c0a30b0d 0x28c09947e38146 0xd3e051834e8267) (w 0x176a3bfc0a30efd 0x28c45a45db8146 0x2d260518b48916b 0x22da616c0a3192d)))) (q (q (q (w 0x28c51448b78146 0x298e0518a629453 0x386261ac0a31b19 0x28c5d24c398146) (w 0x17ae05185ea974b 0x3aca61dc0a31c79 0x28c7304c3d8146 0x1db6051876c988b)) (q (w 0xc12625c0a31d1d 0x28c25b43058146 0x2b760518adc896f 0x2b7a5b5c0a316d5) (w 0x28c46b4adf8146 0x2de05180b691af 0x3952591c0a31645 0x28c4cd4c4f8146))) (q (q (w 0x296e0518a5a9337 0x2b227bc0a309ed 0x28c08440ad8146 0x2af60518abc8213) (w 0xda24b2c0a312c9 0x28c18943698146 0x4ae051812a8627 0x1a495c0a31255)) (q (w 0x9461940078146 0x30ce73188d28147 0xe0a628ca771085 0x163443d4c5386a2) (w 0xd041ba8ae098d3 0x5d44bb4ae18a4a 0xd2c329844698e3 0x1fcc41083411586)))))))) (q (q (q (q (q (q (q (w 0x24f432d46538202 0x27a422380a7127b 0xd3a561c34b16b6 0x5d43178c7b92ce) (w 0x336c2b587b3052e 0x5ac274831b07b6 0x2e5c2e5866f097e 0xe1418e8b3f099a)) (q (w 0x4ec37886531586 0x1cfc56d87190202 0x126c43d858f0f9e 0x2d04432844b1066) (w 0x1eca643c8570fe6 0x7ec3ca817513fa 0x12fc0b58c870ed2 0xc745cb85cb0cde))) (q (q (w 0x4043298ac3070a 0x4ec26686f10e7e 0x2d0424d8b3f10ca 0x20cc56d87190896) (w 0x1fcc43d858f0f9e 0x24fc4fd44bf90ae 0x1fcc42b84bf083a 0xc74485873e897f)) (q (w 0x194a49fc375070a 0x21ec39f871908ba 0x24fc55388330272 0xff441084310de2) (w 0x215c24989fb0932 0x12fe25f8a770fe6 0x12fc3e7858f10f5 0x12fc2168b42897f)))) (q (q (q (w 0x194e059892a897f 0xc7443284dd19e1 0x12fc406890b1602 0x1cfc09d86f10166) (w 0x24ae43d858f0f9e 0x215c18f8dfd10c9 0xc41a6493f87fa 0xfac406876f10aa)) (q (w 0xe0c41989070166 0x1bc425f880d127e 0x163c3e7873f0276 0x404419434d90f6) (w 0x23c41a6892b127f 0x2cc09885cb0b9a 0x1f3c39f813b0de2 0x2e3a1a6c87b0b1e))) (q (q (w 0x107453b8b431682 0xd343f988571042 0x1594328434d897e 0x7fc0fe85210c5e) (w 0x12644fd869706f2 0x1f3c3f988570936 0xd361a6887b0b1e 0x27fc4a789e10c5d)) (q (w 0x1f3c1a687190272 0x1dea1a6c87b0b1e 0xa5c5b944bf89d2 0x1dee32583e88b9b) (w 0x19ae6dd866b0e49 0x24ae412858f0f7d 0x27862588af90cf9 0x27f636c858f0de9))))) (q (q (q (q (w 0x2b0e434858f0f91 0x1e2e36382ff0f15 0x2be642f858f0f8d 0x2c063fd858f0f75) (w 0x2e40ba891507d1 0x20442c787bc922b 0x1d0c2c78726990f 0x19344658130992f)) (q (w 0x2f9a652c3eb1933 0x2f9e64a83410012 0xfaa653c58f10e1 0x145c29449099212) (w 0x193265bc15d0346 0x1c941f581750d62 0x253a326c73901c2 0x25dc39646b18272))) (q (q (w 0x64266ecda719b7 0xc7c48a4ce1804e 0x33ce52b872499cb 0x390267ec01118d5) (w 0x9c0f68c211882 0x320c52285230322 0x302c14b8e409883 0x320c62081eb1842)) (q (w 0xa5c6054c218a46 0x9c6f64c41853a 0x7b2682c1eb03da 0x2ba2683c1eb1be2) (w 0x1ff440887ff075a 0x204c52b87a49a17 0x2adc40e4a57905a 0x2b5c57683ad0e12)))) (q (q (q (w 0x1ce2576cb5715af 0x295c576872f19e6 0x172c499866f1a16 0xeb43264aed8b92) (w 0x2bb4098872f0e62 0x274c54f464d8cd6 0xcfc3268a77161a 0x254467e83608c9b)) (q (w 0x315a54fc38b0712 0x32544ef8061008a 0x265c3cc83cf153e 0xd3c1a6864d0926) (w 0x3a1c608464d997e 0x13342b2864d0016 0x74417782610a4e 0x128c6d585250a26))) (q (q (w 0x37cc0b1815d0d62 0x124a358cc210a46 0xeb465247999996 0x305c4028759063e) (w 0x2f443358dbf181a 0x277e0ea8e43166a 0xd3c0fd8d3d1815 0x390c4c0813b13be)) (q (w 0x28044988b9a93bf 0x1e1c0058011171e 0x13741e883bd0926 0x274c09d856f0ad6) (w 0x1e1e20e8b431ba2 0x11de249876908ed 0x308423b83db1555 0x29da54fc49303f6)))))) (q (q (q (q (q (w 0x30844674aed971e 0x13742b782ed0946 0x34846354b35883a 0x1e1c5e8879907ee) (w 0x19323c3c41d0276 0xba429287691d52 0x1e1c130829705da 0x2a7c2498b3f099a)) (q (w 0x374472181391142 0x2bb459a841d1686 0x10745a189d3166a 0x2b9c70d8e408c9b) (w 0xa346e58c9b1c8a 0x10747218dd10c9a 0xb444988d208c9b 0x28946b380d7002e))) (q (q (w 0x347c4c08d3704b6 0x295a3c3c28d1a3a 0x172c499866f15ae 0x2d723ccc1310b92) (w 0x251c39c80e112de 0x112c070c7990e5e 0x14e41a7836306fa 0xe2c02c834f19ba)) (q (w 0x2544266851f0636 0x2d0c2b7856b0b9a 0x4ec3c3866b0272 0x5c00c82ef0c9a) (w 0x26045e8834d1c86 0xdf23ccc01100c2 0xd8e28f838b06c6 0x204c384845d15ad)))) (q (q (q (w 0x172c4998907016e 0x1cea1bec1310b92 0x1cbc3988739090a 0x337444f850306fa) (w 0xd8c1c5852106fb 0xff424889fb17e6 0x4ec3c3866b0f32 0x64177834f0c9a)) (q (w 0x2f4402c8981069a 0x16600880610272 0x1641b1c4a31b55 0x390c09d864d0f0e) (w 0x148411a837c80b3 0xff41a6834f0cd6 0x8d44ef437d97e6 0x27c1be85630476))) (q (q (w 0x16409c842717e6 0x19343c38e4306c6 0x337202cc34d0276 0x124c11a844b01c2) (w 0x25442668539069e 0x1645a1856f0ad6 0x1e1c335813906c6 0xd34721864d0276)) (q (w 0x247438c5480b3 0x1665e8813900b2 0x1cc439c896f08fd 0x1e8c638881a813f) (w 0x2e0c4cc40e18e5e 0x4c44bb85cb120e 0x15ac1fe80e1013e 0x81c768822d19ea))))) (q (q (q (q (w 0x1e1c335855100b2 0x2f441a7864d0276 0x373202cc34d1c86 0x18fc04fc8df075a) (w 0x1d646068779182e 0x390c02c82d11726 0xd3432687870272 0x278202ccbd10276)) (q (w 0x397415f40e1895e 0x38409386b101b2 0xa7414b82ed05d2 0x19343c3813900b2) (w 0x7ec61040598276 0x4ec326878700b2 0x3a6c2c5877880b3 0x49e14e829701c3))) (q (q (w 0x1cf43d8809f103d 0x27e2c588310e2e 0x21ea174c16b09b5 0x1dd45c143638b16) (w 0x172c4998907088a 0x20dc51683ad0b92 0x21ec37a8743104a 0x27c439437d8276)) (q (w 0x4041be409f8b16 0x27c38e8743106e 0x16409d866b0272 0xdf645288e4813f) (w 0x188223fc0250d51 0x8cc1514485881a 0x13744578be88547 0x62c19c84948c9b)))) (q (q (q (w 0x1aa605388968673 0x25e2108c2111b09 0x34c54246b181a2 0x227e504851c8f33) (w 0x96c1fb822d1a7d 0x22be1f8856e914b 0x25e643d82c70e31 0x35a4ccca110261)) (q (w 0x185a4efc0090022 0x2eca039c3c500e6 0x1ac01b801f032a 0x4c409781dd03b6) (w 0x7e11088cb0b6a 0x73e55381cf1489 0xb9226cc19b09b1 0x7e30982e7003e))) (q (q (w 0x185e30985b51cf5 0x18ba4f0cd9b10c9 0x2b2504c29b052a 0x247c52c4a119936) (w 0x295e3008dc4945b 0xf9a542c0c312ed 0x2cc0984a9f9932 0x172c2d78dc495af)) (q (w 0x2bb65c187c095cf 0x2cd671f805d02a1 0x31da5aec1e70715 0x1f425cdcc75046e) (w 0x8540a64bb38212 0x308612e825b030a 0x1f4a62ac4a317ad 0x61c2654c718a76))))))) (q (q (q (q (q (q (w 0xee4052808a9933 0x32961d68a34814b 0xfaa484c9090259 0x12843394ccb9cca) (w 0x2da64598b688ce7 0x325a66ec8b30ca9 0x24ac1fe834d0cc6 0x24dc21889fd083a)) (q (w 0x27f654988fb14e6 0x24dc4fe8af91941 0x2d045f34c9791f6 0x2c0449b8c9709ce) (w 0x29cc47d849315f2 0x329c3e54c9793fa 0x133454983ad0ce6 0x325c643892b1496))) (q (q (w 0x124c5a08ac30896 0x27f447d834d15f2 0x3402339c93714e6 0x2402495c013001a) (w 0x2e3c450874f0b1e 0x2be45a184931682 0x27f447d8a731602 0x4f22c7c673126e)) (q (w 0xf6c1fb856b01d2 0x2c04575849b079e 0x24dc3398b4315f2 0x27f447d849314e6) (w 0x2b0e14c813c9527 0x2b0c00b81f500c1 0x8e44a5813c9587 0x163c561856b0a9e)))) (q (q (q (w 0x11dc18d8b5b0712 0x228424d8aeb1526 0x13a45808b41171e 0x2d0c57c8493167e) (w 0x24dc4fe88fb0ce6 0x3a45a2458f94e6 0x4f410083f702c6 0x163c008805d077a)) (q (w 0xc6c23b8b5b0712 0x2cfc5c784e91526 0x126c2498aeb1682 0x2be44fe86731686) (w 0x23ec53989371602 0xa8414c8da48403 0x12f44a483e68543 0x32222c7c1750172))) (q (q (w 0x137474146738cb2 0x23e654e88f891f7 0xee249bc6350705 0x3a0c54449499916) (w 0x154a4fec4dd1297 0xeb42224a7396ae 0x2a4e1d683ea9513 0x1e9c37289731105)) (q (w 0x1b0a441c2010f86 0x2b0e2998a9d8d2a 0x1ef257cc68d0b0d 0x2cc1f34b019d32) (w 0x162c4084b458812 0x322e32583ea990f 0x175a64bca2d0afd 0x16cc0974ca1803e))))) (q (q (q (q (w 0x2962679c8d3194f 0x37047404bcb9796 0x24cc22c84550892 0x334c52c87650642) (w 0x12945a44cfd86a2 0x52c2804d018956 0xbdc67e4d0f828e 0x343c1d68cd31a02)) (q (w 0xbde1a88a590cfe 0x175a514c1011451 0x8041734ad595aa 0x4bc3974cd385be) (w 0x2e065c08d1a99fb 0x2092506ca0d0b0d 0x2b6c24c4d018b16 0x2e1c60848ed91da))) (q (q (w 0x34ae228848e9a1f 0x291267bc22f19ed 0xb4c3ac4d2d9bce 0xa8c2b74d3985a2) (w 0x1a042c342a38ace 0x14142c58c969aaf 0x290c14584fc992f 0x7b467081ea8517)) (q (w 0x2984235870899c3 0x175c4bf88cb0cd6 0x11ae412872f0b16 0x32826acc089042d) (w 0x1d5c3eb872f102e 0x11ac10087850f7e 0x128c0cf8ab888d7 0x2e943c2419f97d2)))) (q (q (q (w 0x1e126b2c8250b16 0x26ac0cf4d718bd6 0x35c440d8d130d86 0x162c13087a30fb2) (w 0x11ac14f8823104a 0x67c320881c9357 0x161c346846b0fb2 0x206c320c8250b16)) (q (w 0x35c63c287a302ea 0x2d42874d659aca 0x92c28e82090416 0x1a34282881b048e) (w 0x207441086410c02 0x205c6b285d70b0e 0x9843c287a30fae 0x1b84412858b08d6))) (q (q (w 0x1efa05acd711356 0x11ac13080b5157a 0x229a05ac8250b16 0x141444f446b8402) (w 0x984100881d0a1f 0x209423586871232 0x205469588128c83 0x209432083fd0862)) (q (w 0x9ac37089190402 0x11ac32f87bf0f46 0x190618e88b488d7 0x2af244fc1891c7d) (w 0x11ae10087bf08d6 0x276c41182c1197d 0x20744128b8b0df6 0x1e8c125866b11fe)))))) (q (q (q (q (q (w 0x1acc36185af08d6 0x28a440948ff914e 0x4e4370872f0e12 0x1d641788df71357) (w 0x7543d181f7124e 0x4ec4d54d659a7a 0xe8440a8d6505ea 0x234c2d988ff04c2)) (q (w 0x340423580b50f46 0xfc50b48ff9042 0x1c246f481390852 0x112c228845d102a) (w 0x207405a88230df6 0x1acc40988251042 0x380a01fcd01114e 0x205438481390852))) (q (q (w 0x26ae6a9845108ba 0x1d640d981f303d5 0x2b7c29c8ac7052e 0x141401f8d531356) (w 0x229c41288130d0e 0x23fc0b580b51a02 0x5ac60f403f903a 0x75401f892711fe)) (q (w 0x27ca01fc46b016a 0x3ec67e40b582be 0x1efc482872e88d7 0x23fe0b582970402) (w 0x1b82482cd2d1045 0x15a4482829911fe 0xa6641184dd098e 0xe2247fc2331209)))) (q (q (q (w 0x149c482c6bb16b2 0xa6447f8e7d1676 0x137426387a30fb2 0xa6601f881f1046) (w 0x23fe3df89191139 0xb041038ddb057d 0x28fc17182470e12 0x157435686130c02)) (q (w 0x15443d187bf1232 0x11ac15f42e38b12 0x7ac0b58247040e 0x157435688cb0c02) (w 0xb8c69c893104c2 0x9c41285890f46 0x207c0f5816b03da 0x207c5c8898b007e))) (q (q (w 0x11c3df42e3807e 0x1e8c17181fb08d7 0x2fa2171c03f103e 0x183444c855d099a) (w 0x7843df891905ce 0xfc40f87d903f6 0x23b2356c5890aa2 0x229c45c48ed826e)) (q (w 0x23fe2a888fe9173 0x22e248cc8a70d41 0x1624159893104c2 0x1ab429384cd11fe) (w 0xa642c48d1305c6 0xa66412803f103e 0x69c0d08c1f05dd 0x15440d987230a4e))))) (q (q (q (q (w 0x7ec68242e383f6 0xfc40f82e30d5b 0xb8e14c87a308d6 0x19ec235c23f09b5) (w 0x1a541348ab10a66 0x1b0c55e888f1166 0x205c40e84a10b0e 0x8043df881b0eae)) (q (w 0x209401f88210f46 0xbba47fc2e30532 0x6cc6418c411a72 0x1ab635681fb1032) (w 0x207c171882311fe 0x207a171c299007e 0x13f2356c03f0d5a 0x9a42bc84fb1a96))) (q (q (w 0x161c55e888f0d02 0x8043df881d0942 0x14ec2a188230d5a 0x209414c881b05c6) (w 0x75441087a3102e 0x133444e42998946 0x1e0473e42e38a42 0x3764411457999ea)) (q (w 0xbbc13082970d5b 0x1a4a40cc7591a72 0x69c41182ef1a26 0x2094266881909d2) (w 0x204a349c5030a3e 0x82c41189bb0766 0x5cc40d89a91b56 0x8640ee85eb02da)))) (q (q (q (w 0x7f40ff81db0eb2 0x207c3d187d7102e 0x16d42518821007e 0x1e1436186950bae) (w 0x250435648198532 0x204c1a884fb0942 0x140c3498ad304c2 0x20642938525099a)) (q (w 0x208401f881f104a 0x229c35986a1103a 0x1a4e3fe85870d02 0x5ac40d8941098d) (w 0x11c41181dd0bd6 0xfc3d185d70b6a 0x1efc14c87850946 0x2d645f446938d26))) (q (q (w 0x1aec18783890682 0x149c34987d914be 0xe2a349c03f103e 0x399c09846ad96b2) (w 0x16d4465855d0e5e 0x208c45385d70d42 0xa643c287a31a26 0x1a4c26e8823099a)) (q (w 0x1e8a349c03f103e 0x1a4c40d87850bd6 0x34e470142998532 0x205402c8a2313fe) (w 0x8042c4858d1046 0x207c14c88250d27 0xd44506403f807e 0x4c405f8d5a8533))))))))) (q (q (q (q (q (q (q (q (w 0x17bc2eb4785825e 0x1e8e4e28b228bdf 0x1d0240ccde10bad 0xa54498489d926a) (w 0xb6416b8c0a91ff 0x24d64af8964924f 0x1cfc1d683510891 0x250639687310e76)) (q (w 0xd5a4b2c3730709 0x2a0c3e4435786ce 0xbc40d18eaa9317 0x1dec46949ab85e6) (w 0x14ec531477b863e 0xe2c1a1869c93e7 0x10744c743438712 0x33944054a0d8936))) (q (q (w 0x2fa450bc863141e 0xbc42e887930f62 0x319c0ce81f7034a 0x207c10087ef053a) (w 0x287c10045d187fa 0xff450b881e943f 0x1fbc0f98793033e 0x170c3d88c8d0402)) (q (w 0x174474d8a1f051a 0x10c43778201141a 0x214c3f789fb06e6 0x19422e8c4990936) (w 0x17441008793852e 0x4622e8c841131e 0x3a72506c08f078a 0xb24165808f0066)))) (q (q (q (w 0x20c2019c11b0232 0x1174418411b888e 0x1c5c39e80ff0236 0x24cc43b82010272) (w 0x1cf407f812f0b92 0x8042e881390e2e 0x28341f342cb9082 0x23c08c4a178806)) (q (w 0x4e438b846988d2 0x17242e2813b0dde 0x2a0e100873d025e 0x207c53b844b0065) (w 0x4ec37781390e2e 0x21dc09785c90b8a 0x8042e8873d131e 0x15d408b40339082))) (q (q (w 0xc842cf808d0232 0x18e41d186570066 0x1dac3f685d5125a 0x1bbc09c871710a2) (w 0x17242e282cb0276 0x2a0c100873d025e 0xce42085d110ee 0x24cc019836d0235)) (q (w 0xce39e812f0b92 0xca08dc5850c6d 0x174409c873d1cde 0x1cf2019c8410402) (w 0x21042e881391cde 0x4e463042cb8402 0x10b424982010ba2 0x2e3a190c841131e))))) (q (q (q (q (w 0x6622baca77083a 0x17541ad86770942 0x194c4848403075a 0x21cc2ba881f0166) (w 0x21443f6837f0702 0x154409d86ef0fde 0x19bc0198367131e 0x1cf4165812f0b96)) (q (w 0xc8442082010ba2 0xebc51b432190c6 0xe8c30e811b0b3a 0x2f8a08dc20105be) (w 0x29dc2258445141a 0xc841ab811b103e 0x1c5c428876b0fda 0x154409d86ef0272))) (q (q (w 0x17140198367131e 0xb2c09785c91266 0x210410085d10e7a 0x230408d881e8643) (w 0x1dac3f6880b06ae 0x4ec37781390e2e 0xd9c1a5898f0aa2 0x4bc2e489330066)) (q (w 0x8042e8873d0596 0xe9a08dc3211082 0x207c428876b0062 0x207c05989091062) (w 0xc424043218e7a 0x29dc225883110e6 0x1dac08d83810642 0x263c09d86ef10a2)))) (q (q (q (w 0x1724499803306ce 0x174439e82cb025e 0x185208dc8410402 0x1c5c42887ed08d2) (w 0xd9c09d86ef0272 0x4bc2e485c50066 0x21042e8873d0596 0x154430d859d0c5a)) (q (w 0xc8610082df131e 0x112c08c808f17c5 0x1bbc42887ed14ee 0x17141b3898f0276) (w 0x1cf4165812f0b92 0x8042e881390e2e 0x2f8a047c0331082 0x23c40f80b3142e))) (q (q (w 0x4ec37788510fda 0x17242e2803306ce 0xb2c09785cb120e 0x174409c87170e7a) (w 0x20c2047c8410402 0x46c019808f06a6 0x2bcc22240338642 0x4662508b48811f)) (q (w 0x34dc74d822f04b5 0x21da08dc17d10a6 0xb643e6871712ba 0x207a08dc11b05a6) (w 0x102433786950b4a 0x2dac37786c307fa 0x9841428875131e 0x34dc74d825b050e)))))) (q (q (q (q (q (w 0x2a72165c87310a6 0x93c7098dff131e 0xb2c0d982bf040e 0x5f4439886b0942) (w 0xb2e08d818710c6 0x28d418e88bf103d 0x263a190c8b5194a 0x18ea1a9c201051a)) (q (w 0xc821abc10b021a 0xd4c418886b08ba 0x21dc431816b1afa 0xb2c1ab871701f6) (w 0x6cc0c38873030a 0x25743e6411b8236 0x6cc38b81ed03e6 0x21dc08d863b008a))) (q (q (w 0x46e0c282cb06ae 0x96c43583530641 0x218c418845d10e6 0x46c69b80fb10ee) (w 0x5f40c3816b10a6 0x61416583570e2e 0xb2e6a38d7c8237 0x3a6a190c11b04b9)) (q (w 0x8bc0f58c270396 0xd6e4c780ac86a7 0x2af208dc11b151e 0xc8413083818402) (w 0x255a08dc11b0f9a 0x25fc39e432197ae 0x29c1d3c2010747 0x3a6c14483af8236)))) (q (q (q (w 0x984354873c88d3 0xa0c3e682010236 0x11468c446988d2 0xd4c05182bf06ae) (w 0x94412988530912 0x11a40d981630236 0x46c05383a28147 0xd5e0e5820486a7)) (q (w 0x25fa1a9c98f06a5 0x30241d343a38402 0x19bc1fe89d6874f 0xc7c25086c30ef6) (w 0x1206053897e88d3 0x33a416582371d35 0x2eac31d825902fa 0xd4c69e811b0fde))) (q (q (w 0xabc0f442cb8146 0x83c69b8c091aa6 0x2c015802504b2 0x214c3f78d3d0596) (w 0xebc1a980a30236 0xb2e1008a58855f 0x214c3f783a703d5 0x46c05381b90022)) (q (w 0x28c12c820f055e 0x202c18e8b6c86a7 0x24cc3378ab70982 0x128409685c90b96) (w 0x21ac07d804d1062 0x35ec15f88730e2e 0x34f443b8e9b05a2 0x61c0be8863075e))))) (q (q (q (q (w 0x1cf41a9816b04aa 0x29c05182af0372 0x117438a40a38236 0x355c280411b90e2) (w 0xfa473f8730855f 0x2af4393435388f6 0x5ac2f743a78402 0x1ecc590873e875f)) (q (w 0x1e9c02388448913 0x74428b45858f86 0x169602387a68b3b 0x2e422eac58b11a5) (w 0x13ec3f445ef83f2 0xd3a30dc2f905fa 0x24ec410461d8bd6 0xd3443c462d8186))) (q (q (w 0x18de2c5858910e6 0x18e60fe81ff0c5d 0x243a329c62d10c9 0x30c66546a984da) (w 0x10746f180d6917f 0x283653b80d693af 0x326c12881a51d09 0x210c7268814942f)) (q (w 0xc14413870d0e66 0x35c65f8bc514fa 0x2f4c1ef8aa51daa 0x1147288d751a7e) (w 0xb4c5e8806100ca 0x14e450b80d91a7a 0x83c10a82071556 0x1961288981004a)))) (q (q (q (w 0x35c1f8849517a5 0x34f45e88af701d6 0x954107821501b2 0x1941288981004a) (w 0x94475e8e8480cb 0x25fc303406580ca 0x285e447872687bf 0x13c418883471d21)) (q (w 0x362541c20f1b32 0x1afc0f58a8f83ea 0x8041ef4a9d841e 0xf7e10a80a700ca) (w 0x1f52561c4a11585 0xbfc1008631070e 0x54430383df0602 0x1f9c06b4631842a))) (q (q (w 0x16343fd47e7910a 0x18c43f38761060a 0x18c610a81510e8e 0x95431882b903e1) (w 0x11a439d43df87be 0x80439f872f0e72 0x18c61008ad108d3 0x202440386230ff9)) (q (w 0x20f23a3c7ff101a 0x11a439647e792e2 0x1a541c5874688d3 0x128c26586310d86) (w 0x362c0f4480d8402 0x94474241e99812 0x3af424a8a8292e3 0x32c12a878712e2))))))) (q (q (q (q (q (q (w 0x9441ef802d01a6 0x1d0c53c851c8f0f 0xc7c54949718e7a 0x29c103880c9527) (w 0xb40698ce704aa 0xf7e1ef878704a2 0x2f0a3c3caed0f7d 0x14dc25e85430766)) (q (w 0x1ca44b787310a66 0x26bc459873f0e6a 0x8041a782cb0b0e 0x6f40db8bd1153a) (w 0x1334274873901b2 0x81c6cc85790e86 0xf7c01a8255041e 0x2a720dbc2511302))) (q (q (w 0x10ac06b47298372 0x29c1d1442b882e 0x83c2bc81b71b22 0xf7c12889810e52) (w 0x2fdc41741b784aa 0x2fdc38a43a39066 0x15e61d181010e32 0x15e438981011059)) (q (w 0x8041658133135e 0x39444bd8d748af3 0x203610088d28e53 0xe8e29a83ad0745) (w 0xef229ac5790e59 0x154c418457987a2 0x209a4bdc73d10d6 0xe54399883f0aa6)))) (q (q (q (w 0xff4519497b92f6 0x2ee45e2840f0ad6 0x3944207c56b07fa 0x2f1412880a70896) (w 0xf640504ad3836e 0x494091856b01da 0x48e10782150e52 0xf441fa897f08d1)) (q (w 0x154215831b0ad6 0x29c10a810d0246 0x6dc5e28981002a 0x13b4272833f15a6) (w 0x69417783df0012 0xf66128820f1b32 0x1e0429a83f50c61 0x261c20785391a7e))) (q (q (w 0xcfc17783d9178a 0x81c27281a509da 0x6dc1ef8009014e 0xf6610782511b32) (w 0x103e737839512e5 0x16dc096442b92f6 0x1c1c408810115fe 0x261c5ff842b0ffe)) (q (w 0x29c513856b0a72 0x48a215c4a30996 0x2a0c215810d00a6 0x83c56983d901b2) (w 0x26040db83df04aa 0x1e044eb405384a2 0x1f3473682e48247 0x204457a87bc87b3))))) (q (q (q (q (w 0xe641ec442b8e0e 0x4c444086090856 0x221450643d9814e 0x14c091856b1ca2) (w 0x85410783df0012 0x29e45e3442b84a2 0x1c9c37b8743058e 0x48c0db83d90e7a)) (q (w 0x83c1ef800900a6 0x10ac1008251042a 0x48c2b58d75155a 0x24128820f042a) (w 0x15aa029c05307be 0x14a091cb790af2 0x323c39940538562 0x10ae5fe87c287b3))) (q (q (w 0x2d2c4c38a63108d 0x29f42b583050a72 0x2c1444280eb178a 0x6945418eaf01ae) (w 0x366455182b105de 0x7a402981b70012 0xf7c00a898100ca 0x854107825104aa)) (q (w 0x196099873280a7 0x1ce44b78d810595 0x1a1c4b841e98e7e 0x29c1efc8a712fe) (w 0x9446cc84cd0402 0x14e0db8053041e 0x94614884e91b31 0x94412e8d891c25)))) (q (q (q (w 0x14c10780d90522 0x11a62c986a484a3 0x3832272c0b312fd 0x1d0a276c6c30d2a) (w 0x16343a145359ce6 0x18c64cb87d48b6f 0xfa2352c8fb0fdd 0x1aec1c447298172)) (q (w 0x3ac6b4838a8fdf 0x280c3158cba92f7 0x61c0f2897b1422 0x2fca4bdc0ad0056) (w 0x5f469b49d787e2 0x283612e825b1a7a 0x284617f83010719 0x15a453ec4c30715))) (q (q (w 0x2b4e4bb8732955b 0x2b4c44288c113bd 0x5ac05380610092 0x261c4ed49df8056) (w 0x1b3456b870895a7 0xebc12e4ad78dee 0x2bb6643880a875f 0x2a442a2830f06c1)) (q (w 0x2bce2c487788a8b 0x18dc43d4aff9a12 0x2c164a180ac8c6f 0x2b45b6c589101d) (w 0x312475e8a829773 0x1e0a541c28d1552 0xb446db82590342 0x2c1414682d30562)))))) (q (q (q (q (q (w 0x130c23a814c978f 0x1e0c4ef8d7d057e 0x62c1018163038a 0x2a0c146825904b6) (w 0x14720c5caa91d7a 0x14c76e84cd15f2 0x211c5508bc70316 0xc1442087e11002)) (q (w 0x62e5828bc5069e 0x1ffc282845114c5 0x1944bd88091022 0x7846be82bf01f6) (w 0x34ec1688cd90a92 0x5f467481850a72 0x283412880a704b2 0x2a8c0c580a31a7a))) (q (q (w 0x2c145e2828d1302 0x35c6618a0280cb 0x7846be8d730246 0x34ec1688cd90a92) (w 0x5f46748185030e 0x34f4506805304b2 0x62e1468981110a 0x2a4223ac06506b6)) (q (w 0x330c02982590986 0x15bc55588a507ea 0xa342e0841d0246 0x153c3c089128f07) (w 0x2cc3fe454f8f12 0x294466d872d0dbe 0x153c63a85690986 0x2214146834f02d6)))) (q (q (q (w 0x1941ad878308ea 0x11d6029825c80cb 0x1942a7c28d144a 0x3ac1eb406586b6) (w 0x33d436384df1ae6 0x9e42518d211b96 0x34ec1688cd91262 0x9446b3825b1a3e)) (q (w 0x2604551854f1a3a 0x2c14075c065051a 0xb445798d0c87af 0x5ac05389768a9f) (w 0x2bfc107825904b6 0x1e06056889d17a2 0x194075834f0d82 0x153c15986be8d83))) (q (q (w 0x1945e886c11262 0x2092360c0eb015a 0x21f437a88371b86 0xeb408089088f07) (w 0x1bcc38d88350166 0x35dc3c185890d26 0x256418e834509e6 0x4ec29385250a26)) (q (w 0x2bfc44e82ed0272 0xa0e05682890506 0x18dc1418bb91021 0x2b403283d70d82) (w 0x153c486428381d6 0x3b0c511828995fe 0x3ac03280ad0506 0x1f3c31187c080cb))))) (q (q (q (q (w 0x3ae3e587c90f7e 0x1f2c3e48ac30f9d 0x13a464242838402 0x1a4e0fc8e8a87af) (w 0x1bc2360cd250635 0x1014247478381ea 0x11d623a82588f13 0x11d2442c41f0925)) (q (w 0x6060c088a58522 0x1a42484c4b11d51 0x1641004415882a 0x1a462c68b2280b3) (w 0x8023c7c00b0f1d 0x16346954127824e 0x244e4e98960921b 0x2bd2084c5930211))) (q (q (w 0x165423049618b32 0x25ee6d68a4a88c3 0x29c24efcdad13e9 0x265c1a049f593a6) (w 0x265e7418b3a8683 0x32da506cdd1167d 0x8045d94a25834e 0x5a60b4892a9497)) (q (w 0xfda04fc09f0401 0xa24100492b8112 0x8d600482348513 0x2b7a528caed1d99) (w 0x163452d4a718b16 0x4ae059812a94b7 0xb92548c9d3171d 0xbec03945998b32)))) (q (q (q (w 0x1e8e2c987a280e7 0xea21a9c3e306a5 0x374450143a985f6 0x13ae2c484ea9407) (w 0x120a2cdc59b1579 0xc00044839ba2 0xe4a984b68003 0x13b2171c59505c5)) (q (w 0x80417244b78b26 0x220430484ed85be 0xb44eb45938262 0x49e093898e8b2b) (w 0x1932084c5510211 0x153c100464d91f6 0x254e2c88adc8a9f 0x27ca495c0831255))) (q (q (w 0x80461d49d78b12 0x6002800093e7 0x12da001c5510005 0x101423440058aa2) (w 0x27264e48724896f 0x2a865c381351355 0x2aae5e08bd71275 0x192561c139092d)) (q (w 0x22740564add872e 0x20d455b886e95bf 0x2f32579c87d0e36 0x21f438d88351a86) (w 0x1c74095882495eb 0x20da095c87d0dea 0xd3a57cc8350b12 0x21a419786850f02)))))))) (q (q (q (q (q (q (q (w 0x26942cf82610646 0x34c0688901006a 0xe941d983fb014e 0x16f418e8449125a) (w 0x116c22b83fd1266 0x29cc2e485cb0cae 0x4045cb83510aa6 0x1fec37a871d10e2)) (q (w 0x1fe43bb885d10be 0x4ec0328af50b12 0x263c56f8b050272 0x2c1431b80ad15f2) (w 0x162457a4457815a 0x19458280ad0272 0x4ac31b445b95be 0x2b457c845708b6))) (q (q (w 0x2b7c58281390276 0x115e1cc80648257 0xa2222dc12b1445 0x2b422d812b1d86) (w 0x1cc47118740815b 0x2b6056835a8257 0x2f2476888ad04b1 0xa26056828d0aa2)) (q (w 0xd6e22b8add1081 0x115e39e8e6f025d 0x1c5a22dc5970065 0x2b22a9c71d0b16) (w 0xe6422b45bd9546 0x4e40ee85ed0b66 0x11d40c3834f02d6 0x1942de80ad051a)))) (q (q (q (w 0x2aa416882888d0b 0x2a0a144c0ad1926 0x62e34280ad0316 0x1a140c582d118ed) (w 0xd6c056828d08ea 0x19473987328317 0x96c053847502d6 0x2f240c58d1d04a2)) (q (w 0xd6e056828d0aa2 0x2f240fd8d451261 0xa3423a818b0aa2 0x163429a4685815a) (w 0x1a141a7835b060a 0x5ac128825b014e 0x2f2403284751a3a 0x62c056828d0aa2))) (q (q (w 0x372c5138cf0860b 0xdfc12d82791c36 0x62c056828d00ca 0x2b2032c18b03f6) (w 0xebc032818b036e 0x16414681fb069e 0x62c18285bd015a 0x194293818a80cb)) (q (w 0x6dc2748288836f 0x19605680650316 0x256a056ccd71465 0x62e5e589af0746) (w 0x3a2a0dbc9c51219 0x2ad43a04279833a 0x1b3c39887330e86 0x1b8c05887a48513))))) (q (q (q (q (w 0xc165248836851b 0x6321adc1350851 0x9cc455418d84f2 0x2dd40d28b9084f3) (w 0xebe261856e8747 0x235a214c2731069 0x18a29ac1750162 0x20da2dec00b0022)) (q (w 0x163474946859946 0x1cca3c0cb190d0a 0x2d2c14c45b78b6e 0x2f144138801107e) (w 0x256e058897e91af 0x22524e2c6170bad 0x251442088451116 0x22564e487409117))) (q (q (w 0x1ec43e6826d10e9 0x1ce45b38740928b 0x206248cc9191493 0x1144408481982ea) (w 0x1bcc1be8c4e94e7 0x324045437d8f6a 0x29ce53987fe9507 0xf92547c1f9151d)) (q (w 0x2cd40f84aa3863e 0x2ad602f89929553 0x23b256ecb3113bd 0xf5435a4adf9b5a) (w 0x282e1ea8a0a8d6b 0x3fe07f8deb0261 0x1d0257acdd5091d 0x348c582c6cf04fe)))) (q (q (q (w 0x23144e64b1984c2 0x29bc09e48c5865a 0x2c8e66e858694df 0x126c1b98059070a) (w 0x1644694b318926 0x2f9c5c184990c96 0x10c420e866b0e5e 0x12843988b3107fa)) (q (w 0x2cc639d87390e56 0x7ec59ac95d0e4d 0x1643a185eb069e 0x2bac24d87690dee) (w 0x1ce439587370926 0xdd454c4b3b861e 0x2cec20e83411662 0x2a6639f830f0e4a))) (q (q (w 0x1ce44b78b2312b1 0x126c02c8a0d099a 0x1cdc54c89fb0926 0x19243934a998e56) (w 0x137435a8b408c93 0x166445386088d6b 0x19439382c70402 0x1cf43a18adb0dee)) (q (w 0x2c8e39b872b0d6a 0x194598c8f70e4d 0x1bdc3a087311677 0x2b6c591873f0e86) (w 0x2afa591c7370e56 0x1cc439689b30a56 0x31aa59fc73b0b16 0xeb401f841d1386)))))) (q (q (q (q (q (w 0x22f41f54b67874a 0x22f6552872f0cd6 0xff420e866b01c9 0xef45bd83b881cb) (w 0xd2c07288bd079e 0x2d9c22284430226 0x2b1c3678261167e 0x276c33687271c16)) (q (w 0x1acc499867f0c96 0x14e44d685bb0d0e 0x29c44538a5911a6 0x112c39d84a314f2) (w 0x1cfc56d86f70e62 0x1d0c39e858b1646 0xee2072c7370e56 0x44e1e78a011182))) (q (q (w 0xbd417882d11965 0x225413986cf0276 0x22f63a0872504c2 0x149426685031341) (w 0x133445c49a18a4e 0x22744d688bd12f6 0x1cfc07286b50e82 0x39639b872b1646)) (q (w 0x112c4d081fb0c39 0x1d0407287390e86 0x9cc39f89ad113a 0x187639287410d9e) (w 0x1cf245cc6490ded 0x9cc45c861d1232 0x1d0c56d844b0d9e 0x26b444e874101ca)))) (q (q (q (w 0x1c9439f87370e56 0x1c9c1308a6c8c3b 0x1a8416082c70aba 0x1cfc26788a7186a) (w 0x37dc65982f29173 0x367460b49198276 0x288c48c82d11966 0x22f432489198276)) (q (w 0x112c30e88b90e7a 0x1ce456d86f70e86 0x26b444e874101ca 0x2cec39f87370e56) (w 0x1bdc3a187310e82 0x1cfc39b872b15b6 0x14e451685808c3b 0x1c9c16382010896))) (q (q (w 0x1cac3a18adb0dee 0xa4c6f146498e6e 0x2a6c507872c9173 0xff420e869d0e5e) (w 0x39439c87370e62 0x2b5234ec61d0e7e 0x192434e856b04c2 0x1c9c16382010c3a)) (q (w 0x1d0c56d86f700ca 0x1cea324c7370e56 0x162c45386b313b6 0x2c7431148bd8e7a) (w 0x6ac53a872f194a 0x25bc53884fd0a72 0x22f4160873b14f2 0x162c52c867f135e))))) (q (q (q (q (w 0x1d0c398844b0e7a 0x39439c873f0e6e 0x2cbc4d948bd8c3a 0x19ac1d683eb0886) (w 0x2a424b7c7310e5e 0x192c48c896f1532 0x112c52c88d31266 0x192430e80e50e7e)) (q (w 0x3172072c8bd0d3a 0x1644ff8a23196a 0x2cd445e861d01ca 0x1cac56d86f70e86) (w 0x38c1f540e58e6e 0x31aa071c3ad08f6 0xa419e85bd0af2 0x21ba324c4cb03e2))) (q (q (w 0x1a763e587af1382 0x3ca39bc7511911 0x1112079c0f70462 0x10c473e40f7927a) (w 0x8043a88934888b 0x16cc66687a08ea3 0x22f609988d30186 0x2466371826b0f81)) (q (w 0x21443f68201003d 0x285a49ac7cd0ed6 0x1a0427d493d8402 0x2e5c59086fe92df) (w 0x19410086169383 0x1d0420486ce8c2f 0x28b602c8552942f 0x23041c580490865)))) (q (q (q (w 0x1a2c25d4a6d9142 0x1bfc03287008d17 0x2a66366827304fe 0x2c761b3836f09f5) (w 0x12f60cd81950979 0x1eba591c58d14c5 0xc743474b3598b2 0x1f2410085ea9677)) (q (w 0x19562668654967f 0x1c4096c0bd0259 0x87c3938dc11362 0x3ac3e083ad1692) (w 0x26bc5bb87c90942 0x203452c85b30cb2 0x80411e87cf0946 0x1d3c00e874d0f72))) (q (q (w 0x1c603287cb0f7e 0x1cfa075c50510d1 0x2e8a10fc7f1003e 0x1ee6420883f0fce) (w 0x203643482c70e25 0x2f925b3c61319a5 0x2dd629b8533075a 0xc3c19883610709)) (q (w 0x1941c043318012 0x984004800b00e2 0x6042a2847496ef 0xcc427745458012) (w 0x339c4dc43318a8a 0x212400f44ef88ea 0x205a2a2c7e50ec6 0x129441488551a4e))))))) (q (w 0x69457047e58956 0x13bc0078cbd09e6 0x2ddc00483390662 0x3c014853e801f) (w 0x2ddc19c833109de 0x1f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679322303629496983613073529184263),(1,1080990362527006776),(2,1080990362527080498),(3,74961887142624318423302241),(6,1026919682631073927),(7,1049456374814531719),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948714),(15,1072094763337013074250831249439),(25,131950053294176),(30,584376614251204040031361687691),(31,14362787926),(35,8120705079),(39,13892935819),(41,136901480046743),(44,1121528813467213953),(50,1581239),(51,117659959230615),(56,7896138809285666750528),(57,247616118444883903609112182790),(59,127242468005662085500534803),(71,104580053358461655569883162),(74,64383048328715367900954771),(79,9187491976283474370689),(81,131953677688944),(82,4340960596166344098156036932944019),(86,927827293736018008),(90,131954281717937),(91,103371643597287042329468950),(102,1040450275608043655),(108,1026919683100868776),(109,12618009843415447429145),(112,1080962878159519873),(113,103367400738063147178860569),(114,123709890822174),(117,1035890044017926246),(121,972877036053012630),(123,3394610782210705539094),(127,963203791195346234260454613019),(131,163418362162067680691423887366),(132,1035928528602734689),(137,8523422704279049855176),(140,4722888963655520280658),(141,85769021268059),(142,1013428676367556761),(145,136903359135890),(147,131953811882113),(148,157240564899862),(149,111834788462426939776712734),(150,1288077324264357907),(151,19193389082),(152,19193389078),(153,70370824765462),(166,873790146729820294),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(172,873793445264703622),(173,873797843311214726),(180,8412526041763293757582),(189,10847144907794660253702),(192,136901479964807),(197,126039002773623529552928818),(198,8892371075109162901638),(199,1035923583082487942),(200,1035927981128999046),(204,891425031574052344718624047174),(207,8560329688380199059630),(212,1008923972597653593),(216,1342097980676988938),(219,316950433453500801067264966712),(221,95669055742090),(231,136905372786861),(233,37783211917454912755327005),(244,1035933475196518430),(256,1572993),(262,1378131176279400466),(264,968375087236817043),(267,100067639189650),(271,130870942853231815271243810),(273,14020966716625669070901),(276,1085473625216540847),(282,113812742455435),(296,1121521663823208620),(315,1441220608355999797),(316,4722911482202137485337),(320,118479157797546218477649944),(321,1035933475196633138),(324,136354475474974),(325,492749638781132747009060418479361062436904),(326,819738701105192983),(332,4722852930459380867114),(336,9187505471138766872729),(337,75264192533143952200892568),(339,1116998273120780440),(341,1116994424628682904),(343,576519582752784426),(357,3408064),(359,307039355139001662269479469084),(369,8892393559568301957176),(372,891425033308082321392344514600),(379,316950433232153379682829066271),(386,1558358731237851228),(387,1805998431794724930),(390,1117025214175764551),(393,9150666050926625685601),(400,8523413676186657964167),(403,1468220762757849094),(404,1468229558850871302),(405,1468229559387742214),(407,132506654875817),(412,127007486042247),(413,1040455773166362759),(414,963883583378350214),(415,1035941177416278150),(416,1035945575932575944),(417,1026942225639661710),(420,1085494518286508233),(422,1121528813466951794),(423,1425454),(425,12618392664777339625542),(427,1080969476370210984),(428,32040223946947669793529866),(429,869290946961055897),(431,13826097355),(432,13691871370),(433,8657977457),(436,103371644007116257754800150),(446,614080525880558230102898122783),(448,12885434424),(449,183623744045126),(456,15053052125886106165314),(463,12766074691113890070554),(465,1040455770481967273),(467,12885360670),(468,284756435391235138334423597062),(471,9187518998981891260583),(472,4612194985114302054440),(474,12470404365078758055954),(476,14363033811),(477,7896161342680993431751),(478,14228807826),(479,14363025554),(484,517250467903357363642553964616033355006018),(491,136905372328105),(492,15033147422),(494,465519862336850895076083253388),(495,131949986119702),(498,1540279456911474758),(499,1540279456911474710),(500,1540279456911376406),(501,1540278906820018198),(515,109412029908202684592807978),(519,8855446047464324587547),(521,297135835857889432578000699416),(522,1013429227600052344),(523,9187505488733838868674),(524,8412692696941886718105),(529,3481903),(532,1116942189436788761),(533,8265006121920630620221),(535,8412728726838417309849),(537,69823436044572409723961478),(538,1117015867454570701),(539,7342742365850772844723108072390698),(541,74961665925842512922214550),(544,111829881506892948152139803),(545,1558296054712647754),(546,9187564043226247004313),(547,1558296054712582170),(548,1558295504352788506),(555,157246270177392),(557,16107184240),(559,8486470661086043586694),(560,175929981149225),(561,14942425704640249831490),(562,1012672735531866483567863734306),(564,4464634536726975152184),(565,59822521210098784730594229708680224808),(568,15034196169),(569,15034196124),(570,136901547188390),(571,8892344072205646561436),(572,563013731606028348),(573,12618090910408166268998),(574,7600743172038122463310),(575,14429577351),(576,10134487071),(577,9187559539076595646664),(578,123314123386405014953541657),(579,391843957598208031),(580,157242377519191),(583,1585337444088905816),(586,15503769766),(593,227),(603,4464634536726975143992),(606,1612345298024603689),(607,1121528812863496361),(617,13208413748962376736809),(618,2535600816102142132265419658395682),(619,1621357445551800360),(620,36271648864092855810228258),(621,891425031574052344718489354278),(623,16175128777),(626,70374582902809),(629,14020228126288726818876),(630,21475369020),(632,1080992019110232232),(633,1117020816129196200),(634,9150666051479267508390),(635,8458081755156015649691427482067026),(647,911199132516133065542977069163),(648,13429734148749316948012),(650,16108069036),(651,15906611372),(657,16175112368),(666,3800277003005015089177),(671,1117025214175764678),(674,130874706052074346314588191),(675,921139219441970303187357696050),(677,16645005524),(678,16645005492),(679,1116996622980808833),(681,131951865372700),(684,614090803558139176332473483398),(698,75264118786712700003614914),(700,16443400338),(706,1117015865776586848),(707,3473536),(711,2109625644049796111800782264066073),(713,35738154688534),(714,126458401448087),(715,16107184225),(716,175929444278332),(717,6510092344),(718,15906611389),(719,14351864145614343323654),(720,869290946692645017),(721,14499438098204019736582),(722,1008906380210077761),(723,14315123789751604543522),(724,14942159955973048975366),(725,15089733908562725388294),(726,15089887040847405711394),(727,3449143),(728,31435871654542306642878486),(729,3514655),(730,3547439),(731,15033442334),(732,14499591230488700059682),(734,13825630351),(735,3547417),(736,118209849516179),(737,106114684657824),(738,3416349),(739,4612208486566060326968),(742,1121515068766822581),(743,1085494518957400233),(744,1080951880157102176),(745,14794739135668052885538),(746,28723617905),(747,3539072),(748,3187015),(749,563003285641371677),(751,30225064158939170161885194),(753,19948973322278186973741062),(754,3350827),(757,70375656841263),(759,1085494515534741673),(760,3186995),(762,131955220684909),(763,3350835),(764,3383607),(766,11179190810219624415279),(767,16107962574),(768,3547447),(769,1693423836756484184),(771,80273610948638),(776,7932924192900087103622),(777,3547457),(778,1787984033285242946),(779,1950159254032228399),(780,3318087),(781,24294293571),(782,1117016417478705182),(783,1824012830304206914),(784,1837523629186318402),(785,111829881547431942942285874),(787,1035908187906162790),(788,1837524728832122886),(789,136903627759817),(790,69823103674365173534285847),(791,98967590600818),(792,1597518),(793,65289927034732198289334346),(794,3514703),(795,15100551282),(796,1085473625149415538),(797,1080944184179867760),(798,3187027),(799,810742502202245148),(800,7342380665317805056038),(801,3383639),(802,34760011924705551143452694),(803,316947410253454002462005059606),(804,333515105625257406429245240337070831222936),(805,3514711),(806,136905372786857),(807,9187564032778806100141),(808,106115221594272),(809,62567150553840429608198167),(810,1612416773058781282),(811,355825057190371354),(812,3514715),(814,1116972981198831736),(817,4243161012903637934105),(818,3514721),(819,11437373169657520209951),(820,194069641224223),(821,117659959230487),(822,114852565058373786924490781),(823,3449191),(824,35063092001903540909523014),(825,15827788350986566361114),(830,1121522214183026840),(831,3416427),(832,3481963),(834,8322146379),(836,118211392749703),(837,7261360160768999016161786257326156),(838,3481969),(839,576510785384693830),(840,1585335794821431325),(841,132506654728361),(842,3449203),(843,1085489020795371696),(846,11807033205447032045674),(847,1288077325875011610),(850,136904701403248),(851,7896138818633998917771),(852,4464404830053416034326),(853,309521584070549424160954171448),(854,932353986732105895),(855,68725987041368),(856,972895731307700371),(858,75264524642111067210186946),(859,123709555318987),(861,16175136971),(862,563016481458978920),(863,1085468127255675049),(864,596756016009297068013580206256),(865,3440768),(866,1117025214175731912),(867,1121528813870399686),(868,1117025214175740104),(869,8892371099301170503862),(873,684627416971264024),(893,114852565094406983399596124),(898,97867944640573),(912,15100805213),(913,9150670554525783654568),(916,12617969311017995788313),(923,4722848418613416288282),(930,14020088512500852293692),(931,13651626560120932646962),(933,819735405792378934),(935,864771402066083904),(936,927847082193584154),(938,927821796849270862),(940,963869287847886934),(942,80273610948698),(944,1008886590141939808),(946,4722848418613416312911),(948,132505983885488),(950,252231819058208793),(952,2454431560583041301546289728946210),(954,15100256345),(956,98967590600828),(957,4722830402015615115286),(959,103375185313602399407587406),(960,123159127793739),(961,7969822184647267598360),(962,123623216890473809235402781),(963,103371053648268698405306390),(964,12987084355170791555159),(965,75264524642109967430238414),(966,8855306451275012636719),(967,1035946124077547667),(968,16106922072),(969,136902151151776),(971,13356005721448724906026),(972,972895730905047175),(977,37783396443450692887576605),(988,109416642148230388211515466),(1009,38690090862199362336251929),(1010,24832032869),(1011,1035951067315855456),(1015,132506722099342),(1026,927840490828922958),(1030,1035913683047817277),(1036,4722830384421281349679),(1061,4462655056206179551408873255616652),(1087,1117024664017289336),(1088,3383583),(1089,554655172754509353296666787871),(1090,123709823836313),(1091,2941231),(1092,118203473354823),(1093,7626800101776549316084055187292256),(1094,9150621011629736509529),(1095,8590467132),(1096,9150666047626010296409),(1097,1117024664621359281),(1098,1116998272918429726),(1099,576496490189676566),(1100,3449209),(1101,8892393559566422908984),(1102,16644055070),(1103,1040445325121503367),(1104,118761685901447),(1105,127008425828559),(1106,136901479964838),(1107,3383424),(1108,4685796227187843842207020359032854),(1109,576527280542253112),(1110,1026919682631073959),(1111,9187523502031762817175),(1112,16106922014),(1113,3481959),(1114,4722884455657577693222),(1115,544999334170386520),(1116,1121530462734835865),(1117,968389932254576791),(1118,7600878283875099598874),(1119,391858252256043039),(1120,127008023109834),(1121,9150666051479267893455),(1122,118211393167499),(1123,16106995809),(1124,113813010735243),(1125,3547423),(1126,1360143716006092842),(1127,9187564043226314096814),(1128,16106922074),(1129,3506304),(1130,70374046031898),(1131,1080987069696442410),(1132,13892698183),(1133,8486322025255373201542),(1134,932354531118497878),(1135,10551947485560401289245),(1136,113813212414091),(1137,1080980472493310064),(1138,1288082823433150489),(1139,123709823656089),(1140,1044962122311065775),(1141,1121523864993988761),(1142,1026944423119003801),(1143,963850593868234838),(1144,3481935),(1145,1031448022679232632),(1146,1085473625417785504),(1147,4612231017210325770269),(1148,1116998272919207993),(1149,136905372786883),(1150,86322065752154),(1151,8892199941622327533721),(1152,80273610948732),(1153,279804675123336578405436293154),(1154,8892375592453222572199),(1155,3449175),(1156,130304208887976),(1157,396364600662286361),(1158,1585335794821455960),(1159,252231819058208790),(1160,963870386218524806),(1161,972895730300936330),(1162,31133086873885328309346329),(1163,136904567431383),(1164,864774697379110967),(1165,1040432131183337622),(1166,9150593984536427307062),(1167,3416445),(1168,1121530462063755417),(1169,9150593972441799458873),(1170,2434136757675242939008448914014232),(1171,8412566574709897232541),(1172,118209782268051),(1173,118761685672083),(1174,1747451636638908482),(1175,14430003350),(1176,1085473625686343855),(1177,3416411),(1178,15975961337303673462815),(1179,235850546364486),(1180,1121524408642306150),(1181,127008023109774),(1182,12885393438),(1183,62674243395611),(1184,1558358726606569498),(1185,16644833409),(1186,9150666030035837517881),(1187,5839151134),(1188,8486475167988299972808),(1189,8560329705974331457736),(1190,113812742463627),(1191,1085473624679514269),(1192,1035945575462789254),(1193,544997684231733304),(1194,113813211955339),(1195,1040432130981970062),(1196,13893206214),(1197,70372435419161),(1198,8389140509),(1199,105558955417664),(1200,1441220607819128861),(1201,85769021038653),(1202,121509928083654),(1203,132502896615590),(1204,1558358729090105370),(1205,614054529363309102598229131288),(1206,63228831621150),(1207,1914089222441812042),(1208,1657456612858462238),(1209,1008892084880662555),(1210,113811266068619),(1211,25841073643542),(1212,85769557909565),(1213,16175136989),(1214,123709488226505),(1215,8590188566),(1216,16711983288),(1217,132505715417264),(1218,819750800968704143),(1219,15033663581),(1220,127007485706375),(1221,886434588447054839993682411584),(1222,16174678125),(1223,16644964481),(1224,132503567728809),(1225,118211392684167),(1226,113812742463623),(1227,8560329705974532849870),(1228,25841342078998),(1229,576527279736946744),(1230,15906472108),(1231,113809588076679),(1232,596740296394545835536370335800),(1233,2066283061725920313382),(1234,381132868086438622484051445136945460723722),(1235,29922832695026112912244742),(1236,2170465435547780508135207559380998),(1237,8412584595705812050080),(1238,136347294523422),(1239,3416435),(1240,163424407602926079720237907974),(1241,927811898157187102),(1242,1116998267818156087),(1243,132506721984687),(1244,113810661818503),(1245,13651153631026661179442),(1246,131949717626959),(1247,14020088509751603503133),(1248,10552357351062059540511),(1249,75264155684704447117074579),(1250,824241203771351087),(1251,114853561236600261303566360),(1252,864791192133902366),(1253,71637267540893617756922050),(1254,118211393175753),(1255,103915594293390),(1256,96218677321870),(1257,14497276099),(1258,16107061345),(1259,563016481593196636),(1260,927808051544481870),(1261,14020088508102268911676),(1262,131956429406332),(1263,1117025214578606280),(1264,1121502421429665894),(1265,1013428127551529110),(1266,123709555384531),(1267,15101223058),(1268,8412728725739107090582),(1269,131954280882240),(1270,8486326530506415587462),(1271,118211594215559),(1272,9187564043225576104141),(1273,12885426198),(1274,8486475169637500305608),(1275,8412728726839155589314),(1276,968389382498336903),(1277,9187505493132019597506),(1278,75264524642109967228846280),(1279,1121528811319795872),(1280,1026942225236975816),(1281,9187559539076260069576),(1282,1035933475129811008),(1283,123709555220633),(1284,869296444452053106),(1285,9187559539076595622088),(1286,136904768725208),(1287,1035947225669820618),(1288,13893132430),(1289,136904298913952),(1290,106115020226720),(1291,1116976276444995614),(1292,136904768684244),(1293,544751652661609759083395711116),(1294,136905573728361),(1295,101166680899713),(1296,1116958686003912803),(1297,132504104575136),(1298,132505983721641),(1299,119310837670039),(1300,10551947467966604615705),(1301,136905573990569),(1302,9187491947144671141916),(1303,226507516026905),(1304,563016481593032760),(1305,70375254491224),(1306,576511335945879578),(1307,12765709898993713274909),(1308,563003285842837578),(1309,247615514018881117781284241414),(1310,1121520016703504534),(1311,1441220604597829661),(1312,1085497268139204777),(1313,13356005721448725102666),(1314,136905372786864),(1315,869298094524833945),(1316,931005871429500872170928537630),(1317,74961887183172657987985472),(1318,1040449725517127830),(1319,12765709902292852490266),(1320,14020606473185700462652),(1321,13892804747),(1322,122407096840658888262115334),(1323,15975272211790069809183),(1324,3408000),(1325,68725987016733),(1326,113261912268854),(1327,16175136972),(1328,106115221397657),(1329,576529479565672540),(1330,576491542320398358),(1331,118761685926023),(1332,13893189767),(1333,1121530462130856089),(1334,8523368657784718016706),(1335,75263565235754106948427932),(1336,563013732679901276),(1337,113256207982670),(1338,616567892894588977933727752392),(1339,136904298954967),(1340,131949784834078),(1341,9187505493130476003485),(1342,1049465720663236750),(1343,123159128227894),(1344,130307229155533),(1345,64987511238522682488291475),(1346,391843407305424927),(1347,1040455771153162409),(1348,12765664863547799822362),(1349,1040455772629491847),(1350,1121530463808970968),(1351,8892357563211104788655),(1352,8486497688185728516296),(1353,103367400792108542871592982),(1354,131956429209654),(1355,131953609793590),(1356,702645112874147868),(1357,38689869442725882091987023),(1358,72846193171336169176514726),(1359,396364601467592726),(1360,8412584595705207955609),(1361,12618036865563303231567),(1362,1040450275608510671),(1363,136905372827879),(1364,62569069307998211073687698),(1365,8523413693780991590574),(1366,75264635322563962112106638),(1367,123623216985055448724135946),(1368,123617277192009961460531234),(1369,13892698187),(1370,118211392954503),(1371,104576695564619044209549341),(1372,8560329705972183711912),(1373,1121502421832769696),(1374,8590467128),(1375,109412398870107956041179215),(1376,1040432681274704047),(1377,1013430876934512797),(1378,63140926257732844179407102635525439554),(1379,111230362982074064168689772),(1380,1008923974476578905),(1381,11807033199947460640833),(1382,9150287690829337731133),(1383,106114684551229),(1384,70374046031894),(1385,114856217707365062406922300),(1386,70373106745400),(1387,1288147151642361884),(1388,819740898450972726),(1389,8412728729037172129949),(1390,74962293209726507833589975),(1391,1085491218274820249),(1392,72846267097939447303913648),(1393,118761685901513),(1394,127008090284233),(1395,10588822942266880737311),(1396,104579684157854059401461838),(1397,8412728726288393060509),(1398,131955220815950),(1399,819754099772031030),(1400,7158129430352400441490),(1401,12766263877484558278687),(1402,1010265462251925879490217705538),(1403,8855306451275415355552),(1404,16644055130),(1405,136903694680181),(1406,33853944816845430664478764),(1407,1116991675178483841),(1408,9150512907648506642489),(1409,106115221422141),(1410,1116976274834137118),(1411,931039717589282765553613455448),(1412,114852675792886373922201692),(1413,14228807831),(1414,118761685942470),(1415,118211393192137),(1416,1085494518957547718),(1417,132506990485703),(1418,8412584596254762442891),(1419,7158129430351528026246),(1420,74961333740315296645193758),(1421,9187564045974489211056),(1422,199018786078797),(1423,127008761258150),(1424,157236001693727),(1425,563013732344275036),(1426,12323505958480970899526),(1427,103916064104594),(1428,13356523686532559257642),(1429,123709823656093),(1430,1121523314097250473),(1431,13892149319),(1432,58033051572519410711379997),(1433,118761684885527),(1434,1035927977571672118),(1435,1121523315976560841),(1436,1103508916796055759),(1437,896286700698460234),(1438,1121502421899804825),(1439,1035933471706898479),(1440,9187564043226448634072),(1441,136905372664009),(1442,12618117929806504124441),(1443,13356523627158461603870),(1444,576524531696156754),(1445,131956428611680),(1446,1121528813937426601),(1447,100616455241875),(1448,1612416766616059942),(1449,927827845304074318),(1450,68917073748280760425775261),(1451,15101263965),(1452,100067437764751),(1453,1121520016703463627),(1454,932353986262294695),(1455,1085463729074946190),(1456,13893156939),(1457,873794546454118534),(1458,1044962122311327951),(1459,29058670648),(1460,15680250435441118732358),(1461,1117024656500129848),(1462,1117005965943611470),(1463,8486322025257252274310),(1464,9150598488137263218840),(1465,1121515068766748853),(1466,13651135613328476004402),(1467,963884132127400071),(1468,14564352146),(1469,1040450275608486035),(1470,1040449725315375251),(1471,1080963974248136769),(1472,68915893012523413186805913),(1473,12618090910408166268950),(1474,13208386729564038815782),(1476,9150598488137732980888),(1477,123708011389021),(1478,1049465169229701254),(1480,1040428282691272873),(1481,869298644146520118),(1482,29058523178),(1483,157236269932573),(1484,16107962398),(1485,9187559539074447900839),(1486,20268245039),(1487,134702389682322),(1488,132506990272685),(1490,70371898638374),(1491,118210788769938),(1492,8486186851289478258711),(1493,873796744135131270),(1494,8486470663288824971407),(1495,8486470663288824971398),(1496,8855473083357954695207),(1498,1040432681274695830),(1499,7158124910807975280774),(1501,8523413684433464967302),(1502,1040455773166624934),(1503,9187446923793049788566),(1504,69823804979453883109982342),(1505,2089335797133173826439968242941962),(1506,16107962497),(1508,15369437304),(1509,576524531696025650),(1511,977399330801049742),(1512,132504104665261),(1514,1288155947734974555),(1515,127008760782983),(1516,4868077920219409982195934209343528),(1517,1121523864792662196),(1518,8486511180284925698087),(1519,132505044328590),(1520,1121528813870399654),(1521,33853612730416107753144386),(1524,127558852559014),(1525,5302214686),(1526,1049465171377447046),(1527,136353267228750),(1528,1121520016770638008),(1529,1035947225669755014),(1530,96218408771726),(1531,13651113095330943262770),(1532,1080987069697228864),(1533,12617969311018801094687),(1535,131956429406238),(1536,69823878811473873018044573),(1537,131955220553758),(1538,11806618837439822102558),(1539,8412584591307564245127),(1541,8412526042313250930856),(1542,98967590600794),(1543,1040450275608486038),(1544,6936795525814429106322),(1545,532372856547274895651708911754),(1546,14832787611),(1547,98967590600734),(1548,16107814942),(1549,864790096045736000),(1550,7084360468456138932288),(1552,7158165463547801419914),(1553,123159128309824),(1554,8523413693231168536710),(1555,101716571013289),(1556,127008760971335),(1557,16108003425),(1558,53330676473881),(1559,13825359969),(1560,10469777501),(1561,70374851338269),(1562,563016481593065532),(1563,131955220553818),(1564,4722884455657577725994),(1566,106394622638973022024507483),(1567,968374537145409671),(1568,75264044855604722401665196),(1569,100616790917270),(1570,4722803382067117940761),(1571,13825220698),(1573,7583834172),(1574,113257818792014),(1575,12987624833859011477601),(1576,1121517267923648608),(1577,1504261105521385542),(1578,15503319175),(1579,6936795525814429106327),(1581,1040455771018895529),(1583,68915892958479666493153423),(1584,14832705692),(1585,13825294433),(1586,123708548317340),(1588,8657977441),(1589,7969961829223346929810),(1590,1040445325188653191),(1591,1040455770549117063),(1592,864757656761294912),(1593,1085466478122491934),(1594,9187577558973266985127),(1596,1657393389933256808),(1597,132502762340398),(1598,13577348635934797389889),(1599,12064621012759039246370),(1600,1121528813870096557),(1601,136905372336297),(1604,12765628834750780792858),(1605,1932092074401251350),(1606,131957033476281),(1607,6510321694),(1608,1121523315976298665),(1610,69521389052605890301542534),(1611,563013732679901244),(1612,1040455772025577647),(1614,1117015867252736089),(1615,136354475917432),(1616,38689315873756188189671455),(1618,4722884447410435317786),(1619,28789956634),(1620,8486466127797655748697),(1621,13577366654731688960103),(1622,96768768655499),(1623,963836847221055518),(1624,8412728719690920362137),(1628,128104850071694),(1631,1121520015226929305),(1632,1121502422503882858),(1634,136902150955161),(1635,8892199938323725557814),(1636,1008925627905581208),(1638,157235464626202),(1639,136904701567177),(1640,1657391190910009447),(1641,21475369016),(1642,128106460790951),(1647,103915124400158),(1648,8486322025807343861928),(1649,1035941172315086919),(1653,69521130766659259036942470),(1654,1117019159747502185),(1655,114852565058373786857340957),(1657,8590188570),(1658,1121530463808970936),(1659,136904768463029),(1660,932341339932188702),(1661,1121523862846480534),(1663,1117019159009247337),(1665,8412584591307564245134),(1666,8892366571509669814442),(1667,8597218666330316988586),(1668,1116991675178483832),(1669,12766110782587434590286),(1670,1116998823144915064),(1671,477901681393059214771201712274),(1672,963836848563445846),(1674,13355924648408021327914),(1675,8892199939422968733862),(1676,85772310077578),(1677,8412584596255299461288),(1681,968375087236792473),(1684,68917073748281861346967709),(1687,13825359985),(1688,16107815026),(1689,124806650757288),(1690,74962256293718160435437736),(1691,1026921332368310440),(1694,106115221545133),(1695,16443400372),(1696,131949516464240),(1700,30225396227355194209665034),(1702,932341341543014539),(1703,4949432886693967323635782427803794),(1704,9150404784419448447030),(1705,1121502422705234089),(1706,108203325485551235583762502),(1708,116010692018355),(1710,1121523865665331384),(1711,1012654900665982928595003260938),(1712,824258249020907674),(1713,846774597890318483),(1715,8412544060559849742471),(1717,85222285762590),(1718,702630267588403230),(1719,120960775356446),(1723,1085494518219399344),(1724,132504909906093),(1725,824258249020907659),(1726,846777897297723539),(1729,1085495065290563751),(1731,1040432681274720431),(1732,8523422683936205406358),(1737,968375087236694151),(1738,1040437628540108969),(1740,136904768422068),(1741,136904701386921),(1744,810742502202212376),(1745,98967590600810),(1746,1026919682631098536),(1750,1974501),(1751,1035891143395270746),(1752,1008919573410086987),(1754,963853886832238615),(1755,1008905284121591904),(1757,963870386016215063),(1759,1035926881885814886),(1760,12765628834200420605963),(1762,11437373169657520111647),(1764,7932973744041330139274),(1767,16645005529),(1768,16711983320),(1769,1360214646318710831),(1771,74962256293718159898493070),(1775,1914089222441812010),(1777,1121530462734844057),(1781,117570471175457090184601610),(1785,136905372541104),(1786,106115221594288),(1787,1013416031648391321),(1788,13872496542763753201720),(1791,13651707639209487368242),(1792,1121502422705283232),(1794,75264044999739702894657693),(1795,9187505493130475733149),(1799,19194413180),(1801,9187559539074112315559),(1807,105559626547264),(1808,9150404801458388541468),(1810,136347495702621),(1811,851280396406726710),(1812,4612167953620597465117),(1813,3911160149773885464603),(1814,16107143265),(1815,1116989472665108589),(1816,176477455179807),(1817,932341891634348167),(1818,75264229273503114548084790),(1819,1441222253865263145),(1820,66497856824778177679360139),(1821,14020088509750865256508),(1823,932341341542989959),(1825,136905372475561),(1827,104576695600647841765384221),(1828,604180330333784201347477020825),(1837,106115557032050),(1844,7158165463545855164550),(1847,1080949679992332315),(1852,123314123386405015691821122),(1854,1121528813870317752),(1855,963870381855465495),(1858,106115221577904),(1860,56826525286097205461726639515913764870),(1861,132506654736553),(1862,1008872844837150816),(1869,1080962878159519856),(1871,123314123386407214983512130),(1873,7114334301),(1874,127008760193063),(1877,1026919682966642856),(1878,108203104088588605979025455),(1882,1116976278793887833),(1883,19194413170),(1884,97318457401482),(1890,131955220652110),(1891,111230030769513164224397409),(1898,66498041350774506225090708),(1899,1035941171577012321),(1904,554643081024179251614556282911),(1905,873798945037435014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2962014c9ad1491 0x32ac436418b8316 0xcc6432887910f6 0xb1441a80e312d5) (w 0x11ea071c2210a76 0x38c43e88370aae 0x192c11e888f0316 0x38e032820111a6)) (q (w 0x206c4118d551039 0x81c55e833101c6 0x64c34388b304ae 0x229c2c3831d005a) (w 0x11d40d9838b040a 0x61471f80a303de 0x1c4032820100be 0x2ddc19c80090016))) (q (q (w 0x1d5c00f872e81c7 0x2400580710fae 0x26bc3f285d7069e 0x19410080e314b2) (w 0x1cc4311873a89df 0x1d9c00f45578e72 0x15162a286230fd2 0x15143ad87db003d)) (q (w 0xd3c27782010aae 0x175c004800b00e2 0x38c52c89af0fca 0xce619c80650402) (w 0xd3c19c876f043d 0x175c004800b00e2 0x38c52c89af0fca 0x962038c0650402)))) (q (q (q (w 0x1c4103825b0056 0x944cf407196ee 0x14841ba836081c7 0x1c4007800914d2) (w 0x97c0d38d36801f 0x1cca038c4af04ba 0x209c42188151dc2 0xce61b98a68843f)) (q (w 0x27e2277c64b07cd 0x3c3cc80d316f2 0x163443845218016 0x2402e88da8a8b) (w 0xfdc1e983bc8faf 0xf4e06785c101ea 0x1c3240bc18512cd 0x33c5da48db8742))) (q (q (w 0x2f5c0c48dd692cf 0x131c0d384f492d7 0x14ec5388714933f 0x128c47449f98e36) (w 0x1af463e84cd0e26 0x223c023857b0dfe 0x1bdc380801f0dfa 0x1c0c37c870f0276)) (q (w 0x164445386870bae 0x1c6c46d89f90e42 0xff45ab89f88af7 0x1c6c2bd8a991462) (w 0x34cc5f0457b91b6 0x1ab45de46bd915a 0x26144c946ad866a 0x2d3237ccbbd1782))))) (q (q (q (q (w 0xb462146fd89d2 0x12562518495184a 0x177a381ca270545 0xbac68d470f8a16) (w 0x52c68a87668e43 0x11460848db828e 0x2d7c01380630b7a 0x58c0d982d303d6)) (q (w 0x23fc605404580ca 0x24c247fc5230e42 0xcbc0d38d070566 0x149c032898591fe) (w 0x2e041794045808a 0x11629180451327 0x320c14f8bd111fd 0x1d0247fc5231326))) (q (q (w 0x27044d68733096e 0x13da4fcc9870912 0x1cec4a3873f135a 0x24743d187b49493) (w 0x29246e287a70dfe 0x27e42e485cb0b5e 0x3bc0b58c0f007e 0x7ac683826101d2)) (q (w 0x133403281b31a7a 0x264c09a89870a4e 0x261447f89430a46 0x148c0328993008a) (w 0x104445440458a4e 0x1b743fb87e10162 0x2bc414482ff0f3e 0x128c4a1810b057a)))) (q (q (q (w 0x6de20881b681d3 0xa2632e8c6d06f9 0x1b4c1cb8c6d0dbd 0x1b92144c289036e) (w 0xdf64a187a712b6 0x1e8e61e88a70cbd 0x11a401f83fd16f5 0x6dc378853b096e)) (q (w 0xcd45ae44b788a2 0x327432347e1977a 0x21e405887e1007e 0x1e8c25b86f30f6a) (w 0x250c1be84510512 0x6dc36742898946 0x6e414487330e82 0x1c8c11480e9057e))) (q (q (w 0x9840d382ab0552 0x19409f82d51262 0x250c0228527099a 0x24c40d98c40808b) (w 0x320c26e872119c2 0x149c2918065008a 0x288c0d38c0a808b 0x3a629182f5142a)) (q (w 0x2002022c527008a 0x2e220dbc83f0e6e 0x12641688df71146 0x1fcc42b8e068513) (w 0x25fc2f5865286fb 0x191e0588998896f 0x1943d98363096d 0x1cfc3ca8d2f06c7)))))) (q (q (q (q (q (w 0x12de005801100c2 0x21e42d9834d11a5 0x2c43b682730262 0x30bc421813b0de2) (w 0x1cfc10380650f66 0x2f44274862e8ca7 0x1db4139826110f2 0x1ecc09d85270de2)) (q (w 0x3a1239bc63900ca 0x1e8e109863904c2 0x243c316881910c9 0x1cdc4218c690f46) (w 0x1ecc25b88730ca6 0x184109820700ca 0x1e5439f800b0022 0x28243b686f0896f))) (q (q (w 0x18e451182f504c2 0x1943d9836310e6 0x396c0ba89e086c7 0x172c2d782f1049a) (w 0x9cc098826110f2 0x1943d980b10eda 0x28245118d308c5b 0xd8c31686f101e2)) (q (w 0x81c3ca8061096e 0x20c008800b0e7e 0x80a078c07d0426 0x9340ba886519ea) (w 0x1ecc3ca85cb0b5e 0x1db43d9420380ca 0x80c098436380ca 0x2c40b1815f173e)))) (q (q (q (w 0xd8c139887905de 0x2c9c3d982070e7e 0x1940788217044e 0xd8e20286908407) (w 0x31a42eb88cb1d6d 0x37dc42182f1026a 0x89c59382030de2 0x3c603280f1042e)) (q (w 0x16cc43d858911a5 0xafa101c12f10f2 0x1c6225bc2d51542 0x215c25b862d927e) (w 0x1cfc078820301f6 0x5d4542882081e3 0x366c0d2886511d6 0x1ecc59e82f11cb6))) (q (q (w 0x3c439f829f00ca 0x17ac3d942038f2a 0x128c467463980ca 0x19431c88650ca7) (w 0x80c09d884318d2 0x210c4ea80f10f2a 0x1eca078c2030276 0x1cfc378806512b6)) (q (w 0x38044d540f181e2 0x18e64ad873e8407 0x1cde63486371085 0x10c408e40f181e2) (w 0x206650482f48f47 0x63e73e818f08e9 0xe3c2428e9f1465 0x4cc037844890cb))))) (q (q (q (q (w 0x112646986590206 0x21543f8876f1941 0x3c43e782010f2a 0x17c4c440f18e7e) (w 0xb9617287ce8edf 0x2f82022c1fb0089 0x1cfa3cac4dd1b06 0x228e63484818902)) (q (w 0x1202454c97f0e7d 0x120645188430c6e 0xdf2451ca290de1 0x9cc125437d826e) (w 0x243e56087b291ff 0x1ca2172c1fb05c9 0x4bc39f47298812 0xd0e1a1849a927f))) (q (q (w 0x3c24adc1fb13a9 0xa4c12d42e585ca 0x3c44ad87ce930b 0x2ac41368ad492b7) (w 0x168609a85a09313 0x2ed412e802f0211 0x30b43c149ab87f2 0x8b411c825b0f66)) (q (w 0x7d40fc862f0ad6 0x120455e826101e2 0x21b2317c3fd18d2 0x21cc1cd83c90a0a) (w 0x21ec35988550fe2 0xf262468c69114e 0x149429c85031645 0x2af4130862f0ad6)))) (q (q (q (w 0xf2424683fd18d2 0x1eca1e4c87b0aa2 0x101402388211356 0x3c41fe83c910f2) (w 0x31a42408abd04c2 0xf2435788328793 0x61c5a743c990f6 0x18be47286f0891b)) (q (w 0x1e0e0f78cd50715 0xe1421983750831 0x18b2219ccd5171a 0x7ac0e48819026a) (w 0x14943f988570866 0x1e0c02f805d127e 0x18bc07880650a4e 0x21cc39f84891042))) (q (q (w 0x1943d98c2f0742 0x16cc1e487cf12b6 0x1bc21e4cc6911a6 0x9b413f87b312ce) (w 0x39f2219c26101e2 0x9842198879083a 0x1f3c55e83c91086 0x208407881fb0402)) (q (w 0x1322316cd310867 0x303c0f2841d1126 0x120431683351276 0x208407883c91086) (w 0x9cc48744338866 0x21e4266899b04c2 0x107c20e86f10a4e 0x210c39b843307fa))))))) (q (q (q (q (q (q (w 0x124c07888210792 0xfda316c3c91086 0x2b9418d83cf0902 0x215c31687690d2e) (w 0x18b621988210fe6 0x1cfc2488101011d 0x1f3c24082f31066 0xb046008719058e)) (q (w 0x296432c891f13b6 0x215c225886d11a6 0x20841e488430fe6 0x21cc39b887b0866) (w 0xf24628408f8c5a 0x10cc4618d2e8867 0x18b443988210946 0x232c244808f811e))) (q (q (w 0x10ce16f82010bae 0x23c061873712fd 0x23e39f80650f66 0x98407884811769) (w 0x23c10087cf157a 0x23e04787cf0866 0x1fcc42b8adb12f1 0x2632219c3c91086)) (q (w 0xb9643d858305ca 0xb7c100844b0866 0x208420f86f08923 0x22a4244873f0162) (w 0x232c11e83c91086 0x10c437844898bae 0x2af4023826b10f2 0xb7c10083c91086)))) (q (q (q (w 0x182435984910926 0x210c16f8201114e 0x18dc4bf462d8792 0x4ec39f86f10162) (w 0x210c3f986970932 0x18b43e781fb0792 0x145c249462f81e2 0x341c0e4862f0c6f)) (q (w 0x1f3c0fd85270a4a 0xf2442180f10c5a 0x1cfa316c23d011e 0x19b43e7813b1146) (w 0x175445385b30d66 0x1c6443d87371066 0x126c2498aeb0896 0xf2442187f310ae))) (q (q (w 0x18b6316887310da 0x122631687370911 0x210c163837d0e31 0x21e4378887b0792) (w 0x223c55e804704d6 0x18b609d8cb086fb 0x1f3c31686390de1 0x210c244830f06fa)) (q (w 0xdf642b87f30792 0x122645386870661 0x223a1bec73706f9 0x28bc378462d8866) (w 0x210c3f98857085e 0x1ecc03287cf0792 0x1224439462f86fa 0x1ecc0328201011e))))) (q (q (q (q (w 0x33ec6cc448986fa 0x98428e84cd0902 0x19410088a70d0e 0x21ec282837d0f66) (w 0x1824436848905ce 0x1f3c1008873114e 0xb9e1be87b300ca 0x1ecc03283810f9d)) (q (w 0x83c425438186fa 0x96c008810d00aa 0xb1c2408c210e32 0xe04130888f0582) (w 0x215c4fd84270862 0x1f3c10080f10fe6 0x21ec1be87b300ca 0x13aa078c3c91086))) (q (q (w 0x4dc2818719058e 0x28bc18786f113be 0x1f3c04786b30c5e 0x21ec1be87b300ca) (w 0xf24421849905ce 0x80445380f110f2 0x3c61be87b300ca 0x223c317830f0865)) (q (w 0x1f3c1008879114e 0x3c41be87b300ca 0xb9c216862c85cf 0x1ecc03287cf0402) (w 0xf2442180f106fa 0x1acc30482e481e3 0x1ecc0328201114e 0x3c4249844b06fa)))) (q (q (q (w 0x2832172c3c91086 0x1bc4517887909ce 0xb94163871911da 0x182435984930922) (w 0x8043f98857114e 0xdf43d980650f9e 0xf2442180f110f6 0x21b4287833085cb)) (q (w 0x21ec3e78abd04c2 0x21cc453868701e2 0x194100808f05ca 0x1f02047c37d0f66) (w 0x1b6420487d30d56 0xa1c14287bf0fa2 0x1eec0dc8c1d1826 0x361c543826100ca))) (q (q (w 0xc7404781870572 0x1943be84a31932 0x19405389f281e3 0x1c9c27287be85cb) (w 0x1b641cc87bd177a 0x2a3c3e6899f0526 0xb945da891b044e 0x80425180f103d6)) (q (w 0x1943be81870f8e 0xb9609c82f481e3 0x161c29e88b30d15 0x1b9c2c884cf116e) (w 0x27dc1b283fd07c6 0x107437986e90dba 0x6fc3b842e7811e 0x156c2bf84fd0442)))))) (q (q (q (q (q (w 0xf1435086b30d02 0x275c5a488a70b0e 0x140c29d85891462 0x1b6c36889df0dea) (w 0x1bac25086f306ca 0xcc417386ee8663 0xff4375808f0942 0x1b744fb841d0836)) (q (w 0x1b62173c6ed0dd2 0x1941a78201138a 0x35dc5ac81e501a2 0x11fc4618bbd0da6) (w 0x24ec1ae841d0946 0x27dc36f82e71182 0xe64173c6e90dba 0x133459d84c48663))) (q (q (w 0xd4445386a10ab6 0x1bd4371853b0b12 0x1bcc1fe808f0946 0xdf617386ed083a) (w 0x325a198c3310ddd 0xd444b743818a76 0x1b8c2c385030942 0x1bb437589df011e)) (q (w 0x106c37986f50b12 0x1074198837d05ce 0xcc629d808e85cf 0x17ac36b437d8de6) (w 0x162436a83c580ca 0xf2637986eb0dea 0x1b3c2d380ff025d 0xb542bf86cd0a16)))) (q (q (q (w 0x99c1e489310582 0x1b6c368826104e2 0x175c465837d0dce 0x19436b88a70d66) (w 0x1bcc37686f50b12 0xfe4320808e81ff 0x1b540ba824b014e 0x3fc2ae84cd136e)) (q (w 0x175c45386010d42 0x162417380650dae 0xdf437586ed0de6 0x2c4c58640ff8dea) (w 0xb1c3668adb08da 0x112c2be85810a06 0x162417386dd0dd2 0x229c35984930dea))) (q (q (w 0xdf407f86d905ce 0x3fe37a86f30b12 0x3fa1bec2e70925 0x2d0c54843c994ee) (w 0xf2607f82e70792 0x17436a83c50279 0x36842d88c7a878b 0x1942e686d70322)) (q (w 0xc74130895d0db2 0x28f41fa856b014e 0x228437583cf07b6 0xf6e17386fd0926) (w 0xf1403081fb0279 0xc6c23b8b5b0712 0x1b3450684cd07b6 0x228402c8b4315b6))))) (q (q (q (q (w 0x3fc1e484930936 0xb9c36e86e90dd6 0xf3c58640ff8dea 0x1b3a1e2c49307ea) (w 0x2d0437985891866 0xccc56d86cd0dc6 0x1bd43748493078a 0x3fe36e82e701fe)) (q (w 0x271a089c1131549 0x1bbc2cc860b123e 0x1b6407f86f50896 0xf162508abe8667) (w 0x1b7c165867f0dda 0x23c6008ae30dd6 0xb1c3668adb0dc6 0x1b7437486f50666))) (q (q (w 0x1b6407f86ef05ce 0x275c047433386fa 0x1bd41be844b0a0a 0x1bcc07f86ef0dda) (w 0x235408986de86fb 0x1b8c63081010906 0x162c1be82e70dd2 0x1b3407f86ef0dea)) (q (w 0x126c19986cf0272 0x3fe173849305ce 0x44e226844f1259 0xcce37780b90f61) (w 0xeb437184091069 0x19421bec3e907d6 0x288c1e4cda31982 0x1624437805913fe)))) (q (q (q (w 0x20fc100886b10e2 0x162c43843db8a8a 0x16243fb43db87b6 0x58457f43e98ff6) (w 0x2ac4d4443382ce 0x7744d2800102da 0x1c7432d85b50b7e 0x21743fc87b712d2)) (q (w 0x6bc0a3820100ca 0x38a430e400187b6 0x42c4871b101e 0xafc4ef80fb0512) (w 0x8641788261044e 0x14940ff8aff0a9e 0x11bc1bc844b15f2 0x10cc4fb849906ca))) (q (q (w 0x106c4c78a2307d2 0x80420e841f05ce 0x61fe83db0356 0x37dc21c834712f5) (w 0x2ae1ea820105a2 0x2bfc0ff8a2505e9 0x8044c78a230156 0x13341d6858e8157)) (q (w 0x36fc250897b181a 0x27fc6638aa71b42 0xa261008065069a 0xb9e245858b0ba1) (w 0xc942f489071d11 0x5d405c891503ba 0x1edc01f885d10d2 0x2fa4192c20100ca)))))))) (q (q (q (q (q (q (q (w 0x1bd44fd8365106e 0x6740d282e70ff6 0x145c14480e102c2 0x6bc0a382f5143e) (w 0x19401f83fd07b6 0x405584310402 0x1943fd819e833b 0x67a173c2010aca)) (q (w 0x754173858b0d4a 0x4055856500ca 0x16ea0cfc201033a 0x154c4d2824b0bf2) (w 0x1ec437783331762 0x80403288510fda 0xb9c511828885cf 0x51c1b2846f06f2))) (q (q (w 0xfc1fe83db035e 0x4055843100ca 0xa26100819d04c2 0xf541448a5f11c5) (w 0x2ac0ce8565085a 0xd9419242898002 0x1fec37a883713f6 0x67c144858b10be)) (q (w 0xff41ed81af028e 0x67e00080ab0862 0xb4c2ce8529024d 0x6742b2819f05e6) (w 0x1e4c00080ab0402 0x126400082010156 0x2ae5b688108003 0x26a2000c0010935)))) (q (q (q (w 0x5b40b9820b0412 0x1ec20cec24b0492 0x80403287b70b16 0x36dc2c68778833f) (w 0x288c4ff87930513 0x45e289430402 0xb9e0ce808e8003 0xc9609885cb0b5e)) (q (w 0xcce245858b0065 0x23407e82cd022d 0x9942e989a90c0a 0x51c10082df064a) (w 0x17140b9816d035a 0x25dc05881310b92 0x1fe43a186f50162 0x45e0cf833310ba))) (q (q (w 0xb363a1858b0e79 0x19ac192c0b101fd 0xf6c08b8a2c8667 0x8045e281390276) (w 0xf6a08bc98f0002 0x4c42e585af05ce 0x1dc1d98af8868f 0x8fc4d4808d01fa)) (q (w 0x1c6c047897702e6 0x4c42e589430272 0x99410082730002 0x1de1a3826f07b6) (w 0x23641e858d10d1 0x23426e88fb17d1 0x1644bb816b02ea 0x1de08b800100ee))))) (q (q (q (q (w 0x1643fc858d0fbd 0x1fd42c487f881fb 0x3f608b800101fa 0x20e20b9c58910b9) (w 0x164132c85d0b1a 0x45c03b817310b2 0x16e203bc00101fa 0x9340b9c6770436)) (q (w 0x1f9c5ee84bd09b6 0x23c25188cf107a 0x51c0ea806505ce 0x16bc28c83db035a) (w 0x16413285510cde 0x86e10081170002 0x9340cd817309b5 0x21a40ba8ead0942))) (q (q (w 0x23c251819d119e 0x6b40a381d500ca 0x9942a8851907b6 0x80408b800100b2) (w 0x19bc2d7821b0b1a 0x1bd42c486f282e7 0x8044a1813b0337 0x86e09d80fe833b)) (q (w 0x3f403b81730339 0x1de00081310b96 0x250c07ec0650ca5 0xb4414441738402) (w 0x1ed42c487b684cb 0x804032805904df 0x1e9c2c687b685cf 0x80403282e7068f)))) (q (q (q (w 0xc74338808e85cf 0xfe429c83d5874a 0x2484266893907ee 0x1bd414f88eb084a) (w 0x106e4a185190402 0xfe429c83d50119 0x24840b984cd07ee 0x1b9414f88eb084a)) (q (w 0x8044a1841b0b1a 0xfc05880a70436 0x45c17380770186 0x1940ea83db0002) (w 0x16444e40778402 0x603b8001022e 0x99208bc5650a4d 0x16da0b9c20105a6))) (q (q (w 0x20fa000c00100ee 0x221c75640778a8a 0x1941a34265919a 0x287413242e78402) (w 0x33d404682e7011e 0x250c1448297045a 0x1dc10081fd03fe 0x17f446642658002)) (q (w 0x34cc57f88cf1b7e 0x1941308227198e 0x7fc103800103aa 0x9ba1a3c20103fa) (w 0x67444e89990162 0xf56100806500b2 0x804132834705e2 0x2c8401f42658002)))))) (q (q (q (q (q (w 0x924192803e868f 0x76c2f485af0cce 0xf6e166820100ca 0xb34199c3331331) (w 0x2f144c7819f197e 0x994000820100ca 0x6743b6826e84cb 0x106e1008065113a)) (q (w 0x106c02c83db033d 0x2321edc2010276 0xa244d18175039e 0x2f144a182e7053a) (w 0xbbc130822707b6 0x81c000820105e6 0x4ec199426584ca 0xb340cf820100ca))) (q (q (w 0x99615882648667 0x9be100806504dd 0x5cc1008e431285 0xc741c2878082e7) (w 0x5d42f4866f0982 0x23c25085010696 0x23342f3867f00ee 0x250c0ea80fd011a)) (q (w 0x1de00082e70402 0x67413785351139 0xe9451e408d80b2 0x29c05c8531007e) (w 0x16bc27e824b0ae6 0x179c2f4867f135e 0x5d40ef820100ca 0x2e4c3bc8da10942)))) (q (q (q (w 0xd3414f829d1982 0x98416882d300ca 0x403b808d05ea 0x26442a740fd8402) (w 0x23416982f501fa 0x23603b80010402 0x3f6434858910cd 0x804169854f065e)) (q (w 0x36fc69988ce833b 0xb440ce805913fe 0x676100806505a6 0x2360ea8077011a) (w 0x410083d505e5 0x36fa046c08d00ee 0xf540fe81ff0f26 0x1dc25188cf0002))) (q (q (w 0x80404681d500ca 0x5d43c98cc683bf 0x404683d503be 0x77e100806500ee) (w 0x3032173c3c90401 0x8043c988051a2a 0x13041a5831d070a 0x19fc1a684a10a02)) (q (w 0x7642f4866f0bce 0xa5c0ce82f083b3 0x77c17381d91b7e 0x75403284a3119e) (w 0x1dc1ea81fd03fe 0x6760008201011a 0xc7475c80091775 0xd4407d8383057e))))) (q (q (q (q (w 0x76610080651912 0x77e438858910dd 0x17b4499863503b1 0x1be405581db0bce) (w 0x137c24c8b710896 0x41ea81df00ca 0x128c57f80771bee 0x7f40ff854f15f2)) (q (w 0x9940ea8201011a 0xc340554077833a 0x19fc3378d150982 0x233425085e70bd2) (w 0x2be403b80fd02ea 0x77c1378001011e 0xd1429f4077833a 0x4ec154408d89e6))) (q (q (w 0x80403282f305de 0x165c1cc803281fb 0x67603b845a8067 0xcca0ecc0e50925) (w 0x7fe03b8bc50002 0x10c414f811d15ed 0x6742c586470dea 0x263c00081d50402)) (q (w 0x7fc03b8bc5033e 0x382000c077059a 0x1de0b3816102ca 0xc2408ec41d13e9) (w 0x89c177419d8606 0x9966fa820083ff 0xa22173c1650865 0xc26100829d052e)))) (q (q (q (w 0xfa186c3251b69 0xc961fe841d1706 0x263a074c0e90a4d 0x804000834f136e) (w 0x69c0d08d168667 0x263c10081fb0666 0x2302199c001069e 0xca4485803f1396)) (q (w 0x12d40bd85dd0c32 0x260c27981970062 0xb9c1f4806507fa 0x1494293819b0666) (w 0xd3c4c781fb0156 0x172c2d7824b0002 0x250c18682010262 0x250c292863704de))) (q (q (w 0x41a7898f03f6 0x98413240318402 0x263c0fd81630062 0xc61008001069e) (w 0x2ae57f81d101f9 0x263c0fd85250062 0x8041998001069e 0x2ac4a140319286)) (q (w 0x41a7898f03f6 0x802055c3330402 0x127c5eb40fd85a2 0x18c39181df09fa) (w 0x7ac0f78cad0356 0x24c4130824b02d6 0x140c055816301fa 0x41a7898f03f6))))))) (q (q (q (q (q (q (w 0x16bc2e4867f0666 0xc3410081310b96 0xc41bf826f1286 0xd3c4c781fb0a4a) (w 0x2e82018c2010002 0x4ec50a8aff0156 0x8040fd89430062 0xccc000834f131e)) (q (w 0x7ec0194031913a 0x2bb41008001069e 0xd3c0fd82cc8067 0xc2055c2010002) (w 0x2ac1668d05148a 0x804000834f00ca 0x7ec0328d048157 0x29141008001069e))) (q (q (w 0x41a781fb0062 0xb4c09340fd8402 0x3f410082f505e6 0x19414e8ce082f7) (w 0x8040188001069e 0x2e346ae809e832f 0x65c0f581ed004e 0xc4000834f00ca)) (q (w 0x3f45e2820102f6 0x98439082ee804f 0x4c42e585af0496 0x9c5c881eb02d6) (w 0xd3c0bd813b061a 0x2f1405582010002 0x9e07e8077033e 0x15bc178841d013d)))) (q (q (q (w 0x2f14018806519ee 0x3f40f980e1024e 0xd3c100802703ee 0xe2c01940ab8002) (w 0x41a781e501fa 0x8040328cd5004e 0x2ce4324417b8156 0x15ac2b784a309c6)) (q (w 0x32fc178809f083a 0x49c5e2806505a2 0x7dc07e81f301c2 0x41a78201004e) (w 0x3820bdc17b0062 0x9c0fb81f305a2 0x3f4000834f0402 0x38404f82f081c3))) (q (q (w 0x2f140188065083a 0x80401381f3024e 0x38607e8001069e 0x1941788b0d013d) (w 0x7cc0938bc50062 0x13c41a2831101c2 0xd3c100802703ee 0x2ac07e817b0002)) (q (w 0x2ac175849a8157 0x3f45e2802701c2 0x2ae15980278402 0x2c3427883350065) (w 0x27c2e6856f18c2 0x354c1778eab00ca 0x2ac1018bc50272 0xd3c013803100ee))))) (q (q (q (q (w 0x2f1424982010002 0x2ae0d981268067 0x9c000834f0066 0xbcc0e38c408067) (w 0x148c013803105ea 0x41a7820103f6 0x12fc11b828881c3 0x16418482ef0ad6)) (q (w 0xcc0fd803101c2 0x71c1008001069e 0x242429240fd804e 0x3f44988d53052e) (w 0xd3c100803303f6 0xce01380310002 0x71c0e48b1b1261 0xc4000834f0402))) (q (q (w 0xbd207ec033004e 0x2f141008065013e 0xbba055c0ab0062 0x3f402c830902e6) (w 0x166018820101c2 0x1645e2841d0155 0x9c0188001069e 0x27c10140598066)) (q (w 0x1dc6d2841d05a2 0x7ec0fb81f3178a 0xc4013803300b2 0x8040328001069e) (w 0x1d04013ccf30003 0xbc4ca403181f6 0xb0444740339c7e 0x1660008d0d0fa2)))) (q (q (q (w 0x1d0403bc00112fd 0x12842ef84fc813f 0x1a041108505058a 0x21f441a886f020a) (w 0x2af40138587111e 0x23c0c981d510b2 0x216c0188c5f0fa2 0x1d046a6805f0cba)) (q (w 0x7e443a886713a2 0x6945f4800103d6 0x290a055c7f703d6 0x161c18e868116c2) (w 0x21bc43a84a1116a 0x684433887d0a4e 0x2ac0b5817f03ca 0x2ae00089d1011e))) (q (q (w 0x150c0de8e371205 0x34243e888750a82 0x84c62f8a8f0a66 0x1ed46708b6f040e) (w 0x21643fa8d7d057e 0x2c055885b0ee6 0x23c25084b510fa 0x1a542eb86130062)) (q (w 0x164000886f0d86 0x30c04f40e18156 0x2ac02c409f9046 0x224526809e81fb) (w 0x35f415f87b51756 0x1fdc070886701fa 0x27e01880110016 0x338452684871045)))))) (q (q (q (q (q (w 0x1ed468482a503e6 0x8545d580890426 0x4400587f7040e 0x16415f40e184c2) (w 0xc4055809f01c2 0xcc32e40318e82 0x219c46c88b48067 0x211202cc00100ba)) (q (w 0x28e41f284430eea 0xd2c469864b0cb2 0xcd441183ad0712 0x5ac02c838b063a) (w 0x21bc019805d03e2 0xc443e8835011e 0x444740318002 0x1d942bb8b488067))) (q (q (w 0xd442c3868109f6 0x18542f040598002 0x41a882af0362 0x112c56e8844813f) (w 0x27c01b8c89149e 0x1641d683ab1046 0x21d428185090a16 0x196434083c509f6)) (q (w 0xd444698587055e 0x21bc250887d106a 0x21643fa8867011e 0x4018880f03aa) (w 0xa641cc8e2e8157 0x203c000886f106a 0x216c476830c81c3 0xf2c08c40fd8fee)))) (q (q (q (w 0xeac64c876510ce 0x3f43da808f0946 0x1c6c082859f125a 0x2e5c666831d0042) (w 0x23c42d988450706 0x25fc22483970726 0x21643fa858711a6 0x21bc41a83510ee6)) (q (w 0x3f640787410002 0x95c14782851b49 0x2cc3da86f3042a 0x466053885b0186) (w 0x24431087850e35 0x14cc1d283c70116 0xc7426082450a6e 0x19743b988590fea))) (q (q (w 0x1bcc053805d00be 0x1ed415e83850162 0x1b0c34a866f1252 0xdac1a588d30b66) (w 0xabc2c3868109fa 0x2ef4433808f0942 0x17c32e81191046 0x79c3a081b300ba)) (q (w 0xc40d5886f0946 0xc415c800101fa 0x43a0897f01fa 0x1f2c1c087cc81fb) (w 0x22541d341198fa6 0x3bc6e7823a824f 0x5ee0008c3282e7 0x20c20c9c00105c1))))) (q (q (q (q (w 0x1cf4435887705ee 0x7ec07441978002 0x66e1d681d281d3 0x2d220cfccff10d5) (w 0x71e00083ad0a76 0x422c850d14c5 0x4b6081812c83a3 0x15ba0e9c98b0f99)) (q (w 0x424741df96a2 0x80e000855e8403 0x156a12bc0010ac1 0x42ae42658002) (w 0xa26000857c84df 0x1472147c0010b05 0x42bf42a58002 0xb860008580859b))) (q (q (w 0x28ca173c001112d 0x453242eb8002 0xcce00088a68613 0x2c1a1a6c0011155) (w 0x42eb436b8002 0xf1e00086c28727 0x234a1e4c00114b1 0x42c343cb8002)) (q (w 0xf6e000876487ab 0x4ca1f2c0010fc5 0x454d41338002 0x106e00088b487d3) (w 0x298a219c0011691 0x4347444d8002 0x116e0008c38889f 0x180a236c0011749)))) (q (q (q (w 0x42f544778002 0x121e0008ac48903 0x38da244c00115a1 0x4622448f8002) (w 0x127e0008c4e8923 0x13da25fc0011335 0x455e44c18002 0xc4e000831289cb)) (q (w 0x2b2a003c001000d 0x451a44eb8002 0x13de00089b289e7 0x329200fc001003d) (w 0x43bd45018002 0xbde00082f68a1b 0xa62157c001055d 0x456342998002))) (q (q (w 0x147600087888a1f 0x25c21efc00107bd 0x405645238002 0x14a60008bca815b) (w 0x2b5229ac0011179 0x44d0453d8002 0x153e0008b088a8b 0x2bd213cc00104f1)) (q (w 0x476345538002 0x1576000869c8ab7 0x6da2afc0011941 0x40c541b78002) (w 0x158600088648317 0x2922014c0010051 0x422445738002 0x600089888893))))))))) (q (q (q (q (q (q (q (q (w 0x1f022bec26d19a5 0x334a21bc7c9086e 0x3ad4423457f8c12 0x160e6d887b88b03) (w 0x161e22e86730795 0x9ba2c4c2c10065 0x12c71c458b8a76 0x12560c384948b1b)) (q (w 0x163e1ea84a11bbd 0x13f22c8c8071012 0xf5434082991b5e 0x209c202883489fb) (w 0x6ac28184fc8b2f 0x166628181ab0b22 0xff42cec94913e9 0x16c62ba883f0d5e))) (q (q (w 0x9ba2dbc82f0fd6 0x2b7c3b880ff04fe 0x115416282c3107e 0x275c16684510236) (w 0x1f2c2db886f0a76 0x1d9c3f4850300ca 0x20bc43887eb10c2 0xccc35983c71132)) (q (w 0x124c1fe82788b6f 0x46c41f8adf01fe 0x1fac29d89d708a2 0x21ba2ddc82f10e2) (w 0x16dc3d785bb0b62 0x145428b87eb0a06 0xc3c2cc882f10e2 0x7244ce8365062a)))) (q (q (q (w 0x14e4150856a8b63 0x3a8c2028b2310de 0xff45408ac9107e 0x20bc2d8881d07d2) (w 0x724258899d10e2 0x218428181ab0b22 0x16ec61245998b32 0x1ebc467818d10de)) (q (w 0x122439d45b18946 0x16de404825f014e 0x16dc236c16b08d9 0xae40dc834f0b62) (w 0x140c00485170a2a 0x16c62cc81c90356 0x12560c38c130929 0x7ba2dbc0970249))) (q (q (w 0x131c28f8c6f00c6 0x7240dd85150946 0x1f2a2ddc5990b62 0x9bc130826d1262) (w 0x46c14486b91132 0x21bc266853b0b6e 0x53452285271212 0x16ec0f0817f0312)) (q (w 0x21c41bd84950f5e 0xae428b899d0a2a 0x16c40dd82bd0566 0x16640e48503105e) (w 0x360c263411b8fd6 0x16c61fe82ea892b 0x27cc4eb8acd051d 0x1acc1e58659060a))))) (q (q (q (q (w 0x29c147c9870666 0x36c42d883f70b77 0xa9c6a745b1930e 0x152c1de85b1110a) (w 0xff425f80e08b63 0x23e424f8db10926 0x19942d881250136 0xf5434084ff0796)) (q (w 0x203c57987408137 0x36c424983fd097e 0xa54118858d093e 0x13fc04d82ef04c2) (w 0xf5432c86650d02 0x138428f89090796 0x6342638c25099a 0x128c0d58503119e))) (q (q (w 0x44004811b0b32 0xae415980410096 0x267418a85170372 0x4f204dc1c90a2a) (w 0x26c28b849900ca 0x3b40b940e18392 0x12640708285088a 0x145c15c82b30926)) (q (w 0x128c04d85cf1212 0x3860e485150b32 0x348c05389fd051d 0x140c25882851b12) (w 0x1944ce830f0572 0x128c04d85cf1212 0x3840e485150b32 0x3274056821e81db)))) (q (q (q (w 0x6342dd843a831b 0x33ea0c6c0650a06 0x1b1c143818f144e 0x6320c7c5cf09ba) (w 0xc541de80e101da 0x173c484818f0022 0x72428a899d0136 0x128c2cc80090372)) (q (w 0x964236834e81c3 0x242407081250462 0x145c28a809b0b9e 0x10415982b90372) (w 0x128c0e481ab0096 0x12646d840418b32 0xacc2db849f027a 0x2bcc4d6404b857a))) (q (q (w 0xc1459189d717de 0xf2c32c89871b62 0x124c0b984988137 0x12c049809b01c3) (w 0xf54332868109fe 0x46c0d585030796 0x53c2db82b90f2a 0x2424185851f18de)) (q (w 0x128c0dd849509c2 0x26741bd85150b32 0x10415e82b30a2e 0x11742a2404b8392) (w 0x313429d86848137 0xa6441a40ed84de 0x1a0427f80ed101e 0x9841e383d51132)))))) (q (q (q (q (q (w 0x6ac281804b05de 0x147c26687950236 0x166425181bb092a 0x72402082b30a2a) (w 0x2da41ea4041811e 0x12e18e882f11ba 0x12844b6817b0e29 0x232c4598bd50976)) (q (w 0x16dc076c39307aa 0xdec28b83d71212 0xacc15e814f063a 0x29a44a883e30096) (w 0x78c29384cd061e 0x13c04781bb0712 0x26741858375070a 0x12fa08dc0410392))) (q (q (w 0x2441fb88f907fa 0x3b4092807f00f2 0x23407e81a705de 0xf8c609804b0236) (w 0xdec187851712a2 0x53c0f38385063a 0x23c15e830b14d2 0x149c26682b90566)) (q (w 0x6ec1ba838903c6 0x724020899d009e 0x29c48d89c08097 0x1e65cb81310e12) (w 0x101448d84930f4d 0x11ec45f80a707fa 0xa22076c3ad07d6 0x1c244128d1108ba)))) (q (q (q (w 0x172c48f890701da 0x35ba03cc0790b92 0x1984132836307fa 0x1cbc22e85730d46) (w 0x1e43a189ad0dee 0x246c73f4079811e 0x24c07040ed814e 0x241c144837d130e)) (q (w 0x4c42e485cb123e 0x2374398853b01da 0x24242db8079106e 0x1f843ca8e8b01fa) (w 0x128c266804b096a 0x23c15982b90a4e 0xc740f1814f057a 0xe141c48a690376))) (q (q (w 0xc2c1ba837b009e 0x7242818517133a 0x1060e485150082 0x2e12025c13b0619) (w 0x1364152404f899e 0x1f2c756879a80f3 0x5ec3d240e18f92 0x23b208dc6ff0e4a)) (q (w 0x5ce08d879f0f56 0xbd4663851b0f61 0xbc416082db059a 0x9940b988f90272) (w 0xccc13086a10d66 0xff42a8853b1462 0x36ec03b411b8236 0x1ed420e843102e7))))) (q (q (q (q (w 0x46e3db87250236 0x2e0c0c6c907078d 0x69e082812e831f 0x30417581130b3e) (w 0xf2c2d9818f017a 0x4e45aa8b2a817b 0x72608d849a8377 0x1ebc59a85050515)) (q (w 0x9ec13a84ed058a 0x1e6c36b855f19a6 0x1a040e48139026e 0x1edc19983d50c12) (w 0x1c943ce87490f52 0x2c3c1af41c98f62 0xd2c22183ad007e 0x142c04f421f8f4a))) (q (q (w 0x273458e84fb0f42 0xeac01f87af166a 0x111c2218105075a 0xf2c32c879d0f52) (w 0x1eba13ac3d50d02 0x198a13dc7a106a2 0x27345f1803f0806 0x9d41b3827b06fe)) (q (w 0xf2c2af8659043e 0x122c3ce87490f52 0x1e9436b85190e4a 0x124c2258adb08de) (w 0x4e409b879b0f6e 0x72408d879f0f56 0x124a0e4c11b0936 0x4c4476866b1802)))) (q (q (q (w 0x46c392879f0f56 0x7261e585b30392 0x23a10fc8810afd 0x2c4c58841c98392) (w 0x9ee1d6852884eb 0x151a142cb950725 0x16b434d867b08d6 0xa2e13182690ba6)) (q (w 0x5760ae81b319c1 0xa3e14a829b0025 0x1dfa16dc67906d5 0x354416d4305875a) (w 0x1ed43ce87a908c6 0x1e9c35787b685b7 0x1e941fe811b0617 0xc3e1e683b88237))) (q (q (w 0x185a1afc53b07c9 0x8cc35e4367814e 0x7e40fa8e7d151a 0xdae71288448467) (w 0xf2a1e6c26d0325 0xc542a543e59916 0x1c0422e8c348807 0x1eda21dc7d30f82)) (q (w 0x4643e84445879a 0x118e1a88834888f 0x11ae4fe878b1685 0xf22236c45d1511) (w 0x30aa24ac9db123e 0x14142c744b19b5a 0x216c20a8a1889b3 0xc5e2578319062e))))))) (q (q (q (q (q (q (w 0x15fc3218b83011d 0xff413087590166 0x37444c089170dd2 0x20ac60d84b31172) (w 0x59c0b28161182e 0x1de425081c68633 0x5940b08167109e 0xc6442d882b011e)) (q (w 0x59c0b287591b7e 0x107c1e9441582c2 0x334c130827f0dd2 0x216c20a83930c26) (w 0x59c0b08c1b0632 0x108c6e9431982ca 0xc64474834f07aa 0x374218cc4af095a))) (q (q (w 0x306a1e9c67d0862 0x5940b38161008e 0xc641e9885b0f56 0x5961fe826482c3) (w 0x20ea069c0d30d11 0x1c420b0c1610962 0x275c374845d14c2 0x1eac1308bc904e6)) (q (w 0x1c420b3c16100ca 0x112c22e83fd1586 0x12c441d89d71462 0x19ac192431982c2) (w 0x216c18b88f31ba2 0x241c04781670632 0x14144158065078e 0x20ec0b08dad10a6)))) (q (q (q (w 0x58642f884f0962 0x4a605381291ad5 0x21430380491175 0x5bc4924167804a) (w 0x6fc211822103ba 0x37c1ea84e50066 0x4240b380d7050a 0x1c7c39a823d0e72)) (q (w 0x21467c834f004a 0x31fa06bc0650e4e 0x8c19481bf032a 0x8841f581db03ba) (w 0x139401989070846 0x1cd41d283c707aa 0x12d403287270e3e 0x23041a780a70e5e))) (q (q (w 0xdfc303804901ae 0x8e042802519f2 0x2c2a024c085077d 0x35e02483ef13ca) (w 0x1ccc1f980230715 0x1da011c04901ae 0x8e0118049814e 0x8c04280e301b9)) (q (w 0x37e098873a81af 0xb9a071c1a910f9 0x29c43a1416784d6 0x15b43a0416f991e) (w 0x28e43a1419584c2 0x13342aa81948353 0xd3c0ba8ead0496 0x6a41a5838d19f2))))) (q (q (q (q (w 0xe942bc896d0866 0xe4c30087310e76 0x1ce404783c70cde 0xfcc1f78085014e) (w 0x1ccc011872501ae 0xfcc1f7830314da 0x33e2011c04901ae 0xe2c04280a700ee)) (q (w 0xd82042c0d707e6 0x6a61c381958d6e 0x2140d4802500c1 0x8c06b83f307de) (w 0x8c1f982348047 0xfcc011894d01ae 0x98412c402381ae 0xb545508d0e804b))) (q (q (w 0x8c1fa406182c2 0x734464811e810b 0x291c17980e7051e 0x35416a8161026a) (w 0x3e206bc0650012 0x27408f82dd051e 0xd7402188c50636 0x4d400a80d7009a)) (q (w 0x19400480dd01aa 0x238420c404382c2 0x37400a804307e2 0x584032800901aa) (w 0x37420f85fe802b 0x54032800901aa 0x1360b08b148087 0x10c09a849b0bfd)))) (q (q (q (w 0x19400480d5002a 0x10e0268a46802b 0x23d2026c4e911d5 0xa3a04ec1350536) (w 0x5404e8043129e 0x19400480d5026a 0xd6c605401582c2 0x14ec071404382c2)) (q (w 0x35e204ec26f04ae 0x144c39140d783fa 0x58418d40dd8a4a 0x39e0b089e881c7) (w 0x27ea07cc16114e9 0x58421741a982c2 0x5e0b0801683b7 0x32009c1610025))) (q (q (w 0x58420b400d82c2 0x8d60b08aea83fb 0x301a06cc16101b1 0x584500425782c2) (w 0xb760b08c5e851f 0x34da181c1611a05 0x5846b3431782c2 0xc6e0b08d1a8633)) (q (w 0x381201ec1610079 0x5846d2432982c2 0xe1e0b08d2886b7 0xa821c6c16115b5) (w 0x5840b442a182c2 0xefe0b08c4082d3 0x23b21e9c161124d 0x58453d43eb82c2)))))) (q (q (q (q (q (w 0xfc60b08eaa87df 0x22b2128c16104a1 0x58454e43f382c2 0x105e0b08a8e882b) (w 0x1ad21a1c1610685 0x5844c9441982c2 0x12b60b084b6885f 0x1c82257c1610d79)) (q (w 0x58436044b182c2 0x6ee0b081ba8967 0x23fa0b0c1610465 0x11441342338172) (w 0x36dc0f985c2896f 0x36da270c297053a 0xbc40fb81f305a2 0x1da270c4e105ea))) (q (q (w 0xa54274c6e50162 0x13fe03287330f4e 0x211c4218acf0701 0x210427f8db703e6) (w 0x13fe2708845107e 0x1ccc27f829b09d1 0xe02274c0650f4e 0x13a442388431606)) (q (w 0x20fc42084e1108a 0x12dc42344e181d2 0x13a64c88722896f 0xf1c44c83311bf1) (w 0x21041df8845108e 0xbb4130883d096e 0x194176815d09c2 0x261c24a42ed89c2)))) (q (q (q (w 0xbbc16082d5108e 0xbb441f84b71082 0x138629c850e8663 0x136401d8d49192e) (w 0x2114268808f0f72 0x211c5a58cd1054a 0x1a1c10c883d1072 0x21041e4867f0666)) (q (w 0xcc40fb8db7107e 0x12dc0ea82ed1a7a 0x128c5b283468077 0x1a1c15285ff099a) (w 0x1e9c1e583330b66 0xec420873300ca 0x1da01dc4b71696 0x248c33342ed8186))) (q (q (w 0x12de71883cc8663 0x12e426684c90e71 0x1ca425f816b063a 0x180436782730466) (w 0x285c1e5864b0726 0x22c2119c5510e5e 0x1ccc3a18731008a 0xa1c18c84748973)) (q (w 0x90c272431982c6 0x2a940118c0e8993 0x145649b83ca89ff 0x145e4f881fd09fd) (w 0x186a28dc41d09fd 0x24cc33f84430aee 0xbf417c83c90866 0x23c3fc87db05f6))))) (q (q (q (q (w 0xc640c0835a85f3 0xbf61f683ba85f7 0x2a617c80a91abd 0x1b642b081a700ee) (w 0x1c9c3e1874d0f8a 0xeee17c83931196 0x322a2ca05055d 0x1d443df41818302)) (q (w 0x87e10f812e8a8f 0x2522aac2730e81 0x1abc7164095876e 0x15b658084e48ac3) (w 0x51426487a9003d 0x108c1c9848903ba 0x9ea2b9c2f907aa 0x6022bbc21d044a))) (q (q (w 0x23c462941818632 0x28ec227431987aa 0x120443144018802 0x13fc21288c28aff) (w 0x16664a28b6a8b1b 0x21aa2d8c285069d 0x107c1fb45bb8942 0xd0e1a184988b7f)) (q (w 0x4e43e681670ddd 0x1dac2af4167861a 0x1943e682f910a2 0x170e39e80a3069e) (w 0x350416a89450405 0x190c350810b0242 0x21d423783ad17f6 0x107c21881db103e)))) (q (q (q (w 0x1cf4418801907fa 0x24404785c30f62 0x4de09b849b026e 0x6424d83870931) (w 0xd7c194887483b7 0x170c3d8801910ee 0x207c1d681370dde 0xca6418808f03b6)) (q (w 0xca424e83fd0cc5 0x23c41881db103e 0x76e39e81370dde 0x170c3d8813702cd) (w 0x20c209bc73d03b6 0x1cf409b871702f6 0x59e0618132826f 0x16a20edc2f91351))) (q (q (w 0xbe42d5432985f2 0xe1e17c8aae86bf 0x187a183c2f9060d 0xbe4310446f85f2) (w 0x167e17c859e893b 0x13522d1c2f90b45 0xbe452a44d585f2 0x16ae17c85e28b53)) (q (w 0x1dc22e1c2f91785 0xbe457e45c585f2 0x174617c8dea8b9b 0x41a243c2f9090d) (w 0xbe400f410785f2 0x121617c8484803f 0x104a2e9c2f90f09 0xbe473c441385f2)))))))) (q (q (q (q (q (q (w 0xe4617c83908baf 0x157a2a9c2f90aa5 0xbe44d8455f85f2 0x27e17c809e8bbb) (w 0x2f2089c2f90225 0x19a448640bd85f2 0x178655a834e85f3 0x522f1c065198d)) (q (w 0x6742ba40158022 0x10e2d08042833b 0x15d627f8b791499 0x168667d8287115d) (w 0x1460da81cd00a1 0x16cc5cc8b211529 0x3ec01341b58796 0x13ec0e085aa8bcf))) (q (q (w 0xf522f4c3511a2a 0x19e22f5cb851166 0x14b4277446f88de 0x2e413c83090796) (w 0x14b412440b984e6 0x2912101c26d0406 0x9f42d3424982c2 0x9dc01984e5058a)) (q (w 0xe4a277c3330c12 0x14b624480a70c2e 0x22a2fec26109c9 0x141414c4603861e) (w 0xbfc64c85b08c0b 0x16c60a781ab02a6 0x14bc49780a70499 0xf1c15788ef0b5e)))) (q (q (q (w 0xd4404782f707b6 0x5ac0f38a110eaa 0x6ac5dd84cb0036 0x1d2c0a782ff02a6) (w 0x1d743b084510b62 0x107c06a452f9202 0xbdc477892f13a6 0x6c0f3838b0eaa)) (q (w 0x240417f8bbb0996 0x53c2d8808f0eba 0x53c395852f02a6 0x16c60d582848a5f) (w 0x106a0a7c631029d 0x3ec097460b82d6 0x145618f85148c2b 0x6ac00d8407011d))) (q (q (w 0x53c1ea86810eba 0x30fc00c852f0c4e 0x33c582414f9826 0x2bc05486288a5f) (w 0x2be560834e8153 0x30da30bc3230705 0x11444eb4619964a 0x1876300824c8c37)) (q (w 0x15ea07fc0ff0dc9 0x187e2a88c3508ba 0xe4a310c5390599 0x168c312461d8c3a) (w 0x1c742bd87168b47 0xb261648c348af7 0xfc2312c16b0499 0x68e0f781f10346))))) (q (q (q (q (w 0x2164f1832d0109 0x992196c5ad0939 0x3a8c17543f18a76 0x4cc59984f28c53) (w 0x18be022834e8c5b 0x1c5408084530c59 0x109439d882f198a 0x32400a801a8c63)) (q (w 0xd6200ac3f714ce 0x70c2e68039072a 0x28e4316840b06de 0x14ec35784790512) (w 0xe9441788711d46 0x21bc39d884d002a 0x5619986b30c62 0xec426a827104dd))) (q (q (w 0x26fc233840b090e 0x21343b3853b14b6 0xb2419986b30d42 0x5438a887108ce) (w 0x18c443780650f5e 0x21c4022882e802b 0x541fe8628808b 0x3260208524802b)) (q (w 0x21c200ac015011d 0x5440e882f05f2 0xb2639d80650f5e 0x16cc48f85d5090d) (w 0x14e438a88df0b92 0x21bc14f856b198a 0x3a8c1fe83ff080a 0x207442682c910e2)))) (q (q (q (w 0x1cec03287af002a 0x1144634015905e 0x128c55540458916 0x77a164c04500ca) (w 0x92c1fa8261063a 0x28e2011c0a70046 0xfdc1d284f31c56 0x1abc1fe840d0046)) (q (w 0x180433788711d46 0x21344178393078e 0x5d41bf80150dda 0x1141a782c910c2) (w 0x18a2011c0650f5e 0x122c00a80231592 0x14ec234402398c6 0x9cc4388ea3011e))) (q (q (w 0x21bc20880650f5e 0x5600a86ed0046 0x11601b8039055d 0x209a0efc0c30499) (w 0x1c2c3e088370bb6 0xbe60fa834e8593 0xd3a0d9c1b3069d 0x1a4c1a74359902e)) (q (w 0xec6596834e86df 0xd3a1facb831069 0xbdc407440d92d6 0x20d4437874110fa) (w 0x241c10183e68823 0x4ba101c8990b5e 0x176408943e7808a 0xf2c175864b060a)))))) (q (q (q (q (w 0x1cb41f48730860b 0x20fa233c72f0e72 0x2d7c1a740238046 0xf5e1eb834e88d3) (w 0xea409780390a29 0x232c483836d1546 0xe4c1e382eb0182 0x9841d340398a1a)) (q (w 0x3de08080f686db 0x1e1c483820307e9 0x22542cd4203920e 0x3041af43a98e4e) (w 0x1c9c023872487eb 0x5760fa815c89ab 0x24d20fac3670261 0xd9e1c9834f0732))) (q (q (w 0x1ef4279c7530abd 0x1cec1d680588a1b 0x1cbc4b687310e86 0x65e1cc81968a2b) (w 0x166e3d782f70f49 0x1bfa2e6c2c709d9 0x17560e487a51c8e 0x5160a3814503ad)) (q (w 0x203a0a3ce7f00ed 0xfa2ecc3950a3a 0x2b9c59042ed85da 0xe461af83908bb7) (w 0xe320f6c1ed069d 0x11dc42c44e789ce 0x1b641f5870088ef 0x18c625186ca8c53)))) (q (q (q (w 0x226a31bc96512b1 0x2564249837507fa 0x169a1bac637070a 0x12a415246378ba2) (w 0x32641a74639894e 0x14742ec88748c83 0x191e1ca8b7e8bb3 0x18243238b0119a5)) (q (w 0x169643f85a50666 0xe3c24e840b0aa5 0x13ce40184f28aa7 0x1da323c0bf0261) (w 0x6dc4134649861a 0x13f627e85908ca3 0x13ba329c26d043d 0x2c742e244ef8be2))) (q (w 0x171613782c50816 0xe220b2c4cd02c9 0x18b22f8cbdf0d8a 0x18b622886af07fa) (w 0x4b454980c10801 0x192c2d983e9063e 0x3e98796 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1012672735531866483567460941858),(1,1080990362527006776),(2,1080990362527080498),(3,9150620989089882620001),(6,98967590600839),(7,117661637206151),(9,98967590600843),(10,12952879201),(11,98967590600851),(13,80273610948714),(15,15975330763532491046943),(17,136904231624810),(18,100617260679225),(19,253978),(20,113648177664726846157553694),(24,1117006518786801784),(25,532540),(28,2332732150294759442171193404440607),(29,123158255755360),(30,71333560143779537324466315),(31,14362787926),(32,1941675),(33,7121253957153582194841),(34,58830448975883),(35,8120705079),(36,1237023),(37,8301904116411758010391),(38,9187564034427402395801),(39,108203325485551235583762470),(40,61057284826165919385501835),(41,136901480046743),(44,37783175096033157212422223),(48,7121262953906067153042),(50,1581239),(51,117659959230615),(56,1049439330035351702),(57,247616118444883903609112182790),(59,253974),(60,7464223873909382567510261274869794),(66,1013428677844263113),(70,9150670556178675261608),(71,114),(74,64987621918987124745617555),(77,596740296283847353945146458141),(78,931005871208527255603281461304),(79,17780452927247368828870411388627288074),(81,131953677688944),(82,4340960596166344098156036932944019),(84,252565762538930088504872591370),(85,1117019163170521208),(86,113260167438424),(87,1040432681274703918),(90,131954281717937),(91,103371643597287042329468950),(92,4464630028179209642009),(94,284756435760206055206260326431),(100,16174678187),(102,1040450275608043655),(105,118211393020039),(107,132504910045357),(108,98968060395688),(109,12618009843415447429145),(110,9150670554527729844392),(111,19194003478),(112,886434588447329560670866243631),(113,116561924391106),(114,123709890822174),(115,1013428127551553686),(116,132504104591520),(117,1035890044017926246),(118,69823362090945329506803735),(120,127005874454574),(121,972877036053012630),(123,3394610782210705563670),(124,75264635363109005894017224),(126,136351187067000),(127,118207701319704),(131,10276976397484404739489798),(132,1035928528602734689),(137,1747451637511463003),(139,1121528812930539696),(140,8855301913037211435068),(141,119309226369078),(142,75264118786712700272099528),(145,136903359135890),(147,136352328237086),(148,157240565883023),(149,111834788462426939776712734),(150,1288079527045750803),(151,19193389082),(152,19193389078),(153,2080587798),(155,131956496031856),(162,20267261987),(163,117659958722591),(166,873790146729820294),(167,64986515114354248252702858),(168,873796743799586950),(169,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(172,873793445264703622),(173,873797843311214726),(174,1085493966248730797),(176,9187564043225642967215),(178,1693481567559557236),(179,47832447049754),(180,810744151738220686),(183,522479686363389982),(185,117659959230495),(189,6107160605),(192,136901479989383),(197,1035891693687857202),(198,343),(199,517963990832963606),(200,1035927981128999046),(201,175926223011896),(202,123709555302538),(203,131949113565263),(204,891425031574052344718624047174),(205,309520072913274905323253260317),(206,9187514500331140137160),(207,1117024664419123305),(209,833264898855452814),(211,157236269932555),(212,1121520016837673154),(216,1342097980676988938),(217,11611234350),(218,131956429209687),(219,8265069139327850340378),(221,1013428126679048349),(227,4612231017210795745367),(228,123707273224246),(231,136905372786861),(232,563013732679770189),(233,886437612163876186140134916160),(236,123709555277854),(237,264949393471234821048244518918),(239,11437373169107428753439),(244,1035933475196518430),(246,96768432914478),(250,15976168497935576064031),(254,1121515618656944322),(255,869298094323687600),(256,193520556802136),(257,8539508526081454214167449569779734),(262,1378131176279400466),(264,968375087236817043),(267,100067639189650),(269,1013428126611677208),(271,35737886253082),(273,14020966716625669070901),(276,1085473625216540847),(281,963853891261620254),(282,1013428676837523613),(292,1121528813870317743),(296,136901480046764),(299,869293696008708231),(306,1693419988130267224),(311,1693419988130267192),(314,1085497268072366281),(315,1441220608355999797),(316,544999332492271641),(317,522480784801194034),(320,118479157797546218477649944),(321,1035933475196633138),(322,385066),(324,1711436585663037532),(325,276899572657911084732245871725231149004965029429477410),(326,819738701105192983),(327,121510196502728),(332,486447589735653418),(336,1121498023584948377),(337,75264192533143952200892568),(338,202317723697256),(339,1116998273120780440),(341,1116994424628682904),(343,58830449360938),(356,1008911880116977752),(357,3408064),(358,1711436585663037500),(359,307039355139001662269479469084),(365,511825889608668849076150633836966855770166),(366,7121240445803534901391),(368,1711436585662906428),(369,8892393559568301957176),(370,1013416031379914909),(371,35737886253078),(372,891425033308082321392344514600),(373,6510313560),(374,117659958435871),(379,37783175096029308653264927),(380,132503030833198),(381,1121496924073320583),(382,8006841807123250741447),(385,869293696008708238),(386,284757040333823350210204196942),(387,220458792943692),(388,30790016974870),(389,1008906378196746294),(390,1013393482733314071),(391,14564376787),(393,1117024664419754081),(395,100617327837352),(396,58829979639878),(397,869298643743924392),(400,8523413676186657964167),(402,846826250805483333048840445974),(403,1468220762757849094),(404,1823976541990764550),(405,1468229559387742214),(406,30226244885672274507923490),(407,132506654875817),(408,51512615428902368443526764086327394335),(409,413),(412,121509928083591),(413,1040455773166362759),(414,963883583378350214),(415,1035941177416278150),(416,1035945575932575944),(417,123708950970510),(419,1288147153386397727),(420,1085494518286508233),(422,66528238829624),(423,1425454),(425,12618392664777339625542),(427,1080969476370210984),(428,1085468127121170478),(429,98967590625448),(431,1841990940500246534),(432,13691871370),(433,12987070844371909402653),(435,1080969475362775071),(436,103371644007116257754800150),(437,136354475212893),(438,12886417438),(439,132506654679086),(442,72846082598968559711821880),(446,103372307846721725492936726),(448,4612231017211802509372),(449,183623744045126),(451,15090724729618878947338),(454,1013431425616593053),(456,279804675123395115303242383366),(457,432),(463,12766074691113890070554),(465,1040455770481967273),(467,12885360670),(468,1116998272918757406),(471,9187518998981891260583),(472,1121523314097201198),(474,12470404365078758055954),(476,14363033811),(477,8265006119719325524032),(478,14228807826),(479,9187347845152077373612),(482,896306371617738378730550288463),(483,420),(484,416),(485,428),(486,1441218405574606903),(489,851277098341695645),(490,424),(491,136905372278830),(492,15033147422),(493,481935743771099215),(494,465519862336850895076083253388),(495,16106979350),(498,47834259308566),(499,1288088323876970507),(500,2454456319384417372527687511588895),(501,123708078530713),(503,1121520015294079133),(504,13872514559911175979096),(505,98967590600871),(506,123615874942204089880166410),(513,16645005517),(515,109412029908202684592807978),(518,9150666051479267237934),(519,8855446047464324587547),(520,1117005965339549783),(521,36271464338121268625244184),(522,8892154900677848809638),(523,1085466478256726191),(524,9187564043225978699970),(525,517972787932479526),(529,3481903),(532,1116942189436788761),(533,8265006121920630620221),(535,869291496851112089),(537,63779392733266),(538,1117015867454570701),(539,896338109278166472930401714218),(541,7084252352374509142076),(544,111829881506892948152139803),(545,1558296054712647754),(546,11806735930484136091708),(547,9150666030031340830780),(548,50032745373715),(550,68727262249052),(551,50033081270342),(555,157246270177392),(557,517972787932512298),(559,8486470661086043586694),(560,175929981149225),(561,1116958685466845259),(562,1012672735531866483567863734306),(563,8486466157484066930718),(564,1085462629361762350),(565,9187564043226314358990),(566,104576695600647841765367834),(567,198468560388172),(568,15034196169),(569,15034196124),(570,136901547188390),(571,206724829847640),(572,563013731606028348),(573,12618090910408166268998),(574,7600743172038122463310),(575,14429577351),(576,6912663599),(577,9187559539076595646664),(578,15052993577442018426905),(579,940872213068901052624753360980),(580,5301854230),(582,1040432130981806227),(583,175926222970921),(584,436899197472727065),(586,563012083009683516),(590,224307083640908),(591,1585403422101930081),(593,227),(598,869292595154731161),(599,9187564043223227007144),(600,869298643676758177),(601,72846082657523057020125360),(603,4464503914743447609375),(604,123158255755294),(606,1612345298024603689),(607,66527433523256),(608,1032479775976032704315389599826),(612,35737819209751),(617,13208413748962376736809),(618,105565331071006),(619,1621357445551800360),(620,4612203994514123972650),(621,891425031574052344718489354278),(623,16175128777),(624,13577925135720367661164),(626,532536),(627,75264524651116617197437085),(628,9150670554526387667116),(629,1441288232415461441),(630,21475369020),(631,11326863877738250903586),(632,1080992019110232232),(633,927784408554266655),(634,9150666051479267508390),(635,113255872348190),(638,8486430078658799296554),(639,127008090284239),(640,517964540790104090),(646,7600923304477606666271),(647,13577925168710212788332),(648,13429734148749316948012),(650,963833549088743454),(651,9187564043225576104130),(653,1121523315909517519),(654,1585333595798208599),(656,13893034119),(657,202326246490142),(660,63779392602162),(662,824202166880559135),(663,74961333740300453238218782),(666,927841584635174938),(670,4362567736),(671,1117025214175764678),(674,69520318695538267999698986),(675,963883582840373274),(677,16645005524),(678,16645005492),(679,14020088509751939129436),(681,123323420671536547930841167),(682,1116924047360507929),(683,13651626505687120887838),(684,614090803558139176332473483398),(685,13577884615418080723041),(686,1441288233086795882),(687,450395700019347487),(688,131947905638488),(694,9150512907648506642497),(697,819698567253188639),(698,1040449725315334290),(699,517963990765641781),(700,16443400338),(701,1117024659453141020),(702,175929981149239),(703,1080990361922756655),(704,1117015863091757145),(705,896341132478303390257789100128),(706,1117015865776586848),(707,4612167953620597448730),(708,1548353),(709,13872514559911175979064),(710,8855477611153751400601),(711,517973337956999210),(712,8486430078658799058986),(713,35738154688534),(714,126458401448087),(715,1117015858930720855),(716,9150666030035837517912),(717,55010736996445846042492959),(718,8486475169637634523336),(719,1751918947952836614),(720,9187523502031762809013),(721,1472695771055865862),(722,74962256262181968531603521),(723,14315123789751604543522),(724,14942272545964605792262),(725,1697298636805591089158),(726,15089887040847405711394),(727,3449143),(728,1400879),(729,3514655),(730,3547439),(731,66497856869814173953056908),(732,14499591230488700059682),(733,1080927140004552803),(734,13825630351),(735,1013428127752462486),(736,118209849516179),(737,255045873156951779398740230154),(738,2305144185441097196482414388851975685836868401469707419682),(739,4612208486566060326968),(742,175930249584669),(743,1085494518957400233),(744,14351814606019314769930),(745,15090724712026692902941),(746,856722515978014329132726796319),(747,15052993577442018517068),(748,106394622792125094088638551),(749,391843957598109727),(750,16322417255883433553510406),(751,30225064158939170161885194),(752,118211392626734),(753,1085473625149415478),(754,3350827),(755,1269791),(756,7342497225312352008637223834566662),(757,517972787999858726),(759,1085494515534741673),(760,1117025214175764622),(762,131955220684909),(763,3350835),(764,3383607),(766,1515585),(767,16107962574),(768,3547447),(769,65592121722282586550730899),(770,4612194984015260409898),(771,80273610948638),(773,752164366870962246),(776,7932924192900087103622),(777,3547457),(778,19194404895),(779,1504258905692782599),(780,12323506018404757266502),(781,4612231017211466883163),(782,30239925518358),(783,47152719195987749615919164),(784,1711502556964683836),(785,111829881547431942942285874),(786,1396207697397170198),(787,1035908187906162790),(788,8301908637054419566616),(789,136903627759817),(790,7932662954980949614618),(791,8892339555955796303918),(792,1085494518219399350),(793,65289927034732198289334346),(794,3514703),(795,2028377149487147582856308617043978),(796,24696987749),(797,1080944184179867760),(798,3187027),(799,810742502202245148),(800,1040455772025577518),(801,3383639),(802,34760011924705551143452694),(803,157233854013447),(804,123705259122719),(805,3514711),(806,136905372786857),(807,9187564032778806100141),(808,1008919572671856666),(809,544971292730974234),(810,1612416773058781282),(811,355825057190371354),(812,3514715),(818,3514721),(821,117659959230487),(823,3449191),(831,3416427),(832,3481963),(834,8322146379),(837,7261360160768999016161786257326156),(838,3481969),(840,1585335794821431325),(842,3449203),(847,1288077325875011610),(851,7896138818633998917771),(852,4464404830053416034326),(854,8523413693780991590577),(855,68725987041368),(856,972895731307700371),(861,16175136971),(863,1085468127255675049),(867,1121528813870399686),(868,1117025214175740104),(869,8892371099301170503862),(893,114852565094406983399596124),(897,5050894457754516731096352951566487),(898,97867944640573),(903,2535571103727478273611879030259722),(913,9150670554525783654568),(930,14020088512500852293692),(931,13651626560120932646962),(933,819735405792378934),(935,864771402066083904),(942,80273610948698),(944,1008886590141939808),(951,127007485976711),(956,98967590600828),(966,8855306451275012636719),(967,1035946124077547667),(968,16106922072),(969,136902151151776),(970,9187564043226314039467),(971,13356005721448724906026),(972,972895730905047175),(977,1121520015226773657),(988,109416642148230388211515466),(1003,1035941725963935883),(1010,24832032869),(1011,1035951067315855456),(1015,132506722099342),(1030,1035913683047817277),(1088,3383583),(1089,554655172754509353296666787871),(1092,118203473354823),(1093,7626800101776549316084055187292256),(1094,9150621011629736509529),(1096,9150666047626010296409),(1098,1116998272918429726),(1100,3449209),(1103,1040445325121503367),(1106,136901479964838),(1112,16106922014),(1113,3481959),(1119,391858252256043039),(1121,9150666051479267893455),(1125,3547423),(1127,9187564043226314096814),(1128,16106922074),(1131,1080987069696442410),(1133,199017712181283),(1135,10551947485560401289245),(1139,123709823656089),(1140,1044962122311065775),(1143,963850593868234838),(1147,4612231017210325770269),(1148,1116998272919207993),(1149,136905372786883),(1150,86322065752154),(1152,80273610948732),(1154,8892375592453222572199),(1158,1585335794821455960),(1160,963870386218524806),(1161,972895730300936330),(1164,864774697379110967),(1165,1040432131183337622),(1166,9150593984536427307062),(1168,1121530462063755417),(1169,9150593972441799458873),(1173,118761685672083),(1176,1085473625686343855),(1177,3416411),(1178,15975961337303673462815),(1181,127008023109774),(1182,12885393438),(1184,1558358726606569498),(1186,9150666030035837517881),(1187,5839151134),(1189,8560329705974331457736),(1193,544997684231733304),(1194,113813211955339),(1195,1040432130981970062),(1198,8389140509),(1199,105558955417664),(1200,1441220607819128861),(1201,85769021038653),(1206,63228831621150),(1209,1008892084880662555),(1210,113811266068619),(1213,16175136989),(1214,123709488226505),(1218,1121496924475826326),(1219,15033663581),(1227,8560329705974532849870),(1231,9150666051479267647654),(1235,29922832695026112912244742),(1238,136347294523422),(1239,3416435),(1242,1116998267818156087),(1244,113810661818503),(1245,13651153631026661179442),(1246,131949717626959),(1247,14020088509751603503133),(1249,75264155684704447117074579),(1252,864791192133902366),(1255,103915594293390),(1256,96218677321870),(1259,563016481593196636),(1260,927808051544481870),(1261,14020088508102268911676),(1262,131956429406332),(1263,1117025214578606280),(1267,15101223058),(1269,131954280882240),(1270,8486326530506415587462),(1271,118211594215559),(1273,12885426198),(1274,8486475169637500305608),(1281,9187559539076260069576),(1282,1035933475129811008),(1283,123709555220633),(1285,9187559539076595622088),(1286,136904768725208),(1287,1035947225669820618),(1289,136904298913952),(1292,136904768684244),(1293,544751652661609759083395711116),(1296,1116958686003912803),(1300,10551947467966604615705),(1301,136905573990569),(1303,226507516026905),(1304,563016481593032760),(1307,12765709898993713274909),(1308,563003285842837578),(1310,1121520016703504534),(1311,1441220604597829661),(1312,1085497268139204777),(1313,13356005721448725102666),(1314,136905372786864),(1317,74961887183172657987985472),(1318,1040449725517127830),(1320,14020606473185700462652),(1321,13892804747),(1323,15975272211790069809183),(1326,113261912268854),(1328,106115221397657),(1332,13893189767),(1333,1121530462130856089),(1335,75263565235754106948427932),(1336,563013732679901276),(1337,113256207982670),(1339,136904298954967),(1340,131949784834078),(1342,1049465720663236750),(1343,123159128227894),(1344,130307229155533),(1345,64987511238522682488291475),(1348,12765664863547799822362),(1349,1040455772629491847),(1350,1121530463808970968),(1353,103367400792108542871592982),(1354,131956429209654),(1355,131953609793590),(1359,396364601467592726),(1364,62569069307998211073687698),(1365,8523413693780991590574),(1366,75264635322563962112106638),(1368,123617277192009961460531234),(1369,13892698187),(1371,104576695564619044209549341),(1372,8560329705972183711912),(1373,1121502421832769696),(1380,1008923974476578905),(1385,114856217707365062406922300),(1387,1288147151642361884),(1388,819740898450972726),(1390,74962293209726507833589975),(1392,72846267097939447303913648),(1396,104579684157854059401461838),(1399,819754099772031030),(1400,7158129430352400441490),(1405,136903694680181),(1408,9150512907648506642489),(1410,1116976274834137118),(1414,118761685942470),(1419,7158129430351528026246),(1420,74961333740315296645193758),(1422,199018786078797),(1423,127008761258150),(1424,157236001693727),(1425,563013732344275036),(1427,103916064104594),(1428,13356523686532559257642),(1431,13892149319),(1432,58033051572519410711379997),(1434,1035927977571672118),(1435,1121523315976560841),(1439,1035933471706898479),(1441,136905372664009),(1442,12618117929806504124441),(1443,13356523627158461603870),(1445,131956428611680),(1447,100616455241875),(1449,927827845304074318),(1457,873794546454118534),(1458,1044962122311327951),(1459,29058670648),(1463,8486322025257252274310),(1465,1121515068766748853),(1466,13651135613328476004402),(1468,14564352146),(1470,1040449725315375251),(1477,123708011389021),(1483,157236269932573),(1484,16107962398),(1485,9187559539074447900839),(1486,20268245039),(1487,134702389682322),(1491,118210788769938),(1492,8486186851289478258711),(1494,8486470663288824971407),(1495,8486470663288824971398),(1499,7158124910807975280774),(1501,8523413684433464967302),(1502,1040455773166624934),(1503,9187446923793049788566),(1511,977399330801049742),(1516,4868077920219409982195934209343528),(1517,1121523864792662196),(1519,132505044328590),(1520,1121528813870399654),(1524,127558852559014),(1525,5302214686),(1526,1049465171377447046),(1527,136353267228750),(1528,1121520016770638008),(1529,1035947225669755014),(1530,96218408771726),(1531,13651113095330943262770),(1532,1080987069697228864),(1535,131956429406238),(1537,131955220553758),(1538,11806618837439822102558),(1542,98967590600794),(1544,6936795525814429106322),(1546,14832787611),(1547,98967590600734),(1548,16107814942),(1549,864790096045736000),(1552,7158165463547801419914),(1553,123159128309824),(1554,8523413693231168536710),(1555,101716571013289),(1556,127008760971335),(1560,10469777501),(1562,563016481593065532),(1563,131955220553818),(1567,968374537145409671),(1571,13825220698),(1573,7583834172),(1578,15503319175),(1579,6936795525814429106327),(1581,1040455771018895529),(1585,13825294433),(1586,123708548317340),(1589,7969961829223346929810),(1592,864757656761294912),(1593,1085466478122491934),(1594,9187577558973266985127),(1596,1657393389933256808),(1600,1121528813870096557),(1601,136905372336297),(1606,131957033476281),(1607,6510321694),(1608,1121523315976298665),(1610,69521389052605890301542534),(1611,563013732679901244),(1614,1117015867252736089),(1615,136354475917432),(1619,28789956634),(1620,8486466127797655748697),(1621,13577366654731688960103),(1623,963836847221055518),(1628,128104850071694),(1631,1121520015226929305),(1634,136902150955161),(1636,1008925627905581208),(1639,136904701567177),(1641,21475369016),(1647,103915124400158),(1648,8486322025807343861928),(1649,1035941172315086919),(1653,69521130766659259036942470),(1654,1117019159747502185),(1655,114852565058373786857340957),(1658,1121530463808970936),(1659,136904768463029),(1660,932341339932188702),(1667,8597218666330316988586),(1669,12766110782587434590286),(1676,85772310077578),(1681,968375087236792473),(1690,74962256293718160435437736),(1694,106115221545133),(1695,16443400372),(1696,131949516464240),(1700,30225396227355194209665034),(1704,9150404784419448447030),(1705,1121502422705234089),(1708,116010692018355),(1712,824258249020907674),(1713,846774597890318483),(1718,702630267588403230),(1725,824258249020907659),(1726,846777897297723539),(1731,1040432681274720431),(1737,968375087236694151),(1738,1040437628540108969),(1740,136904768422068),(1741,136904701386921),(1744,810742502202212376),(1745,98967590600810),(1752,1008919573410086987),(1755,1008905284121591904),(1760,12765628834200420605963),(1764,7932973744041330139274),(1771,74962256293718159898493070),(1777,1121530462734844057),(1785,136905372541104),(1787,1013416031648391321),(1791,13651707639209487368242),(1799,19194413180),(1801,9187559539074112315559),(1807,105559626547264),(1808,9150404801458388541468),(1810,136347495702621),(1811,851280396406726710),(1812,4612167953620597465117),(1817,932341891634348167),(1818,75264229273503114548084790),(1821,14020088509750865256508),(1823,932341341542989959),(1828,604180330333784201347477020825),(1844,7158165463545855164550),(1847,1080949679992332315),(1862,1008872844837150816),(1869,1080962878159519856),(1873,7114334301),(1874,127008760193063),(1878,108203104088588605979025455),(1890,131955220652110),(1898,66498041350774506225090708),(1899,1035941171577012321),(1905,873798945037435014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a200ca0503a5 0x84232dc5b5028a 0x13342f54211850e 0x10862108b428bd7) (w 0xa0232ec5d70071 0x4c2140c5b9090a 0x12c24d4485861a 0x19864868c368937)) (q (w 0x175a01dc03b069d 0x11f440746638736 0x126c20f830c88fb 0x145e47d85168937) (w 0x2efa00ac015107d 0x168c1934667853e 0xc9e06180bf0176 0x2eba334c931069d))) (q (q (w 0x19844de466d810e 0x1764539836b080a 0x203c4ec8bf68bb3 0x37fc330c395100e) (w 0xff427f888c8ce3 0x5d60ba81dc8ce7 0x12ba339c6731939 0x102405c467d839e)) (q (w 0x107404281d88173 0x76607d8500810b 0x1562204c3eb0af5 0x5f41a7415382a6) (w 0x6160c2834e82fb 0xd3a02fc05f069d 0x7ac1a741898312 0x7be0f7834e83d7)))) (q (q (q (w 0xd3a0fcc1f9069d 0x7c41a741fb83f6 0x6e60dc834e83e3 0xd3a0c3c187069d) (w 0x79c1a741f783ee 0x7960f2834e83cf 0xd3a02ec05d069d 0x5fc1a741e383c6)) (q (w 0x7860f0834e82ff 0xd3a0f9c1f3069d 0x1a9c1a7455992ea 0x1a3e4e7834e8d13) (w 0x2ae2349c9d1069d 0x2dbc1a7469783aa 0x1a760ea89ec8d37 0x2eea351cbb7069d))) (q (q (w 0x95c1a746a583aa 0x1a9e5fa834e84af 0xd3a355cc73069d 0x309c1a746b595e2) (w 0x1ae661f834e8d6f 0xd3a16ec2dd069d 0xc0c1a746bd9aa6 0x1b0669e834e8607)) (q (w 0xd3a361ccf9069d 0x32e41a746c592ae 0xc6e18d834e8d9b 0xd3a368c8e9069d) (w 0x38fc1a742298452 0x1b5669a834e8da7 0xd3a36bc1d50f1d 0x75446746bf8d7e))))) (q (q (q (q (w 0x1b7658b834e8db7 0xd3a373cc91069d 0x53c1a7433b8676 0x1ba6683834e829f) (w 0xd3a378cc21069d 0xefc1a7416982d2 0xf4e1e9834e877f 0xd3a379c91b069d)) (q (w 0x33841a743218642 0x17be2f7834e8df3 0xd3a37ec89f069d 0x10541a747099b0e) (w 0x1c460ea8aaa882b 0xd3a38bcaa9069d 0xe8c1a74417882e 0x10be217834e8747))) (q (q (w 0xd3a258c4b1069d 0x1f5c1a747198ede 0x1ca6719834e8e43 0xd3a246c48d069d) (w 0x3f41a740ab8156 0xc6018834e81fb 0xd3a39bcb63069d 0x3b41a740438086)) (q (w 0x1cfe6eb834e81db 0xd3a0b0c161069d 0x5741a747519516 0x1d563ca834e82bb) (w 0xd3a074c0e9069d 0x9241a744b98972 0x146028834e8493 0xd3a0eac1d506cd)))) (q (q (q (w 0x28c1a741a38346 0xd9e6ca834e8147 0x12521a7cabb069d 0x9b429e475988ba) (w 0x12ac25285328ecb 0x1dac2af873c894b 0x18ac2418a768ed3 0xf445014483883a)) (q (w 0x149a1e8ca3d01f2 0x139c151476d83c6 0x10840ce44e7827a 0x1dc61f586ce8edf) (w 0xc121d4c3a90e65 0x1f0c3e08305880a 0xc7435247758fa2 0x1dee1d688be8d4b))) (q (q (w 0x218a3bec2c31a91 0xf143e545bb8b76 0x1f4c3e687bd0f82 0xb1403c43c58f92) (w 0x1a1c03c477f8a0a 0x312c1998263058a 0x125a03cc04709ca 0x109427f44979416)) (q (w 0x1f4463882828f03 0xe4c46583e68f07 0x1744105830887cf 0x19ec26d81790652) (w 0xb1455881550b4e 0xccc30481930586 0xd1a0aac3c70cde 0x8f429985391242)))))) (q (q (q (q (q (w 0xf1c34a83931196 0x193a0bcc0770482 0x32437c432985f2 0xdc4039434787ae) (w 0x13744828a4480e7 0x11ac20e824886e3 0x281452142498946 0x136e3e687cb0fa6)) (q (w 0x107431586b11405 0x193e01984468b4f 0x38a33dcceb0715 0x1e1621081fd16e6) (w 0x10840fe86b101c5 0x1ea43a4855e8f0f 0x128c36d47898f36 0x1dfe110877e8f17))) (q (q (w 0x1e3e31c81450abd 0x1e5627f83fd1c3d 0xda63ff847d06d1 0x9720eac1d50f79) (w 0x32a2065c0cb030a 0xda41be80b7063e 0x9601284e4816f 0x8443588329002d)) (q (w 0x21c4671841a86d3 0xe54491447d90d2 0x151459781d28d63 0x22cc3e587d1140a) (w 0x136443e41d387aa 0x142c5ec454590ce 0x162a3cfc5090f3b 0x21bc438819f136a)))) (q (q (q (w 0x67e19986a10f5e 0x1a0425083951651 0x154a2c5ced707aa 0x202c39e88770ba6) (w 0x162c3d8876b10a2 0xe4c46583330cbe 0x15162a288748b17 0x174e41e8b4b0b1d)) (q (w 0xccc34384cf0ab5 0x1e744df47ab9dae 0xe3c34884d30412 0x21dc2dd8dff1a82) (w 0x1eac3d8880b10c6 0x22cc19986b30cbe 0x1a461e3869507aa 0x4661c084450231))) (q (q (w 0x20fa222c4d90e85 0x1a4c0b445d38ba6 0x1a4e019879a82d3 0x1b40378b350a6d) (w 0x1e5c43e406d8176 0x1784007406f90de 0x232c09783a68a6f 0x5f423a43a78726)) (q (w 0x354429847978522 0x1c8a3cecb350f6e 0x288443347ab83f6 0x306c3298aee8f67) (w 0x1aae0fc81fb0d56 0x1ca602f89b90e51 0xbc4898b7913dd 0x1eee005847f03de))))) (q (q (q (q (w 0x160633984d90b01 0x46608c83cd0f61 0xa6e14a829b06b5 0xc14d85811121) (w 0xe0d5854504c2 0x106c2b081710f3d 0x20c43d888770b1e 0x86418e83a110c6)) (q (w 0x7dc0f1835b0716 0x542a2800305de 0xe0d585d30366 0x16ec43b82090b89) (w 0x35044a28dff0b32 0x1a843b588630f62 0x1a541ea86810666 0x184c0cf8119078e))) (q (q (w 0x13643db41718726 0xe840b8429b8f5a 0x67c0e985450ac3 0x6ac2e982b30006) (w 0xf1c34a86708007 0x81c256849e8b03 0x197c2c5857b0b02 0x174c00a85450666)) (q (w 0x1edc24782ce893f 0x8740a485050a0e 0x162c08c81710b02 0x1a041e283930c26) (w 0x13f4254854507aa 0x174c001849f033e 0x81c38240038356 0x35046ff88771c76)))) (q (q (q (w 0x2ac01d83a11062 0x127e2b080aa859f 0x136c3e984f90c35 0x1a0424f81d30f82) (w 0x1a54167819f0156 0xccc35983d5078e 0x74c746888a83a7 0xccc35986a1059e)) (q (w 0x74e05583c70d2a 0xb5415f82070009 0xec05586910af6 0x1982002c1d3002a) (w 0x5c416082bf040e 0x1a541c986130232 0x1a041e280ab078e 0x74c002819f07aa))) (q (q (w 0x74c002819f0b06 0x23c1ea86810006 0x1601d85848007 0x21ba0b8c3951005) (w 0x1be037880f08c6 0x5ba0e9c1ab11ad 0x9c45842cf935a 0x1e82231c00301f6)) (q (w 0x127e3d687a5080e 0x218c41884071015 0x1ccc2f3800289f3 0x30c349400388c6) (w 0x19d40cc446380ee 0xc9e03b85d1064e 0x214443187b10b76 0x154408283a10ed6))))))) (q (q (q (q (q (q (w 0x23441ea88b306fe 0x22c41c988cb025e 0x17a2001c08f0006 0x3b142c845078892) (w 0x177c268868a8ac3 0x12840df82250a82 0x3b144048a51089a 0x5c41ca839b100e)) (q (w 0xf5445983330d66 0x17fa0b8c10508a2 0x10fc09740038006 0x1ee41aa877d13b6) (w 0x20fc41c88410ba6 0x23c423803b0f86 0x1acc46588270e66 0x123c1ea86810666))) (q (q (w 0xe4c309803b0f86 0x149a001c0030f4e 0x10fe0fd82258dd2 0x1f02268c0470fa5) (w 0x3ec3164581808e 0xabe55982ae8b07 0x1d1441b817b0e39 0xb0416a80fd1862)) (q (w 0x13a429386690d9a 0xccc35981fb0f56 0x16062c0883489d3 0x102c28585090659) (w 0x387c2c784d30412 0x1f2c50287830fa6 0x22cc3e2874d0f92 0xf9c387432d87aa)))) (q (q (q (w 0xcb426982090c36 0x1f2c50287830fa6 0xf5445987c50f92 0xaba196c0470b02) (w 0xc43d9886f0356 0x574274832d01fa 0x60008726855f 0x18bc269840b093a)) (q (w 0x25b448682890a12 0x1cc46478743135a 0x1cd439c87410e76 0x197c35988b30e3e) (w 0xc19983d5055e 0x9dc23085ac8513 0x142c205849d0c26 0x1abc1ce83930f36))) (q (q (w 0x1e943db84e90c36 0x1ea439287af0f6a 0xc0ae82890e92 0xc6c3344289811e) (w 0xabe0fd8c83077e 0x1f2c50283e7064d 0x1c9c3e2874d0f92 0xf54459837f0a32)) (q (w 0x9840bc89188637 0x20b441784a109ca 0x1544157831b0e62 0x70c019432782ba) (w 0x14642c784e50516 0x1a541ea88b30aa2 0x128442e8777078e 0x98c6a441c390e2))))) (q (q (q (q (w 0xf9c0e1803309ca 0x21a443884a1091e 0x70e1c9861310ba 0x98e25584a91645) (w 0xa2e1d683ab0825 0xd2c1b08a3906ca 0x269c57d8532865b 0x1b405f8241020a)) (q (w 0x9841348077025e 0x88c01984e5058a 0x70c357845107fa 0x1acc1c988cb0c26) (w 0x70e1e386950666 0x84c37b82c11ac5 0x56c4ae803303c6 0xcb460b8a690712))) (q (q (w 0xbac13583d7068e 0x1cd4647874309ca 0x1c8418d83270386 0x57414482af0aa2) (w 0x2ac414041c38006 0x12f41118033058a 0x13943578451073a 0x1e9459a87b70f36)) (q (w 0x70c3a487a90f5a 0xf5430986b31166 0xabc2a883930666 0x23c001815d0512) (w 0x9ac0bc86e48387 0x1f9c1f3815504c2 0x123c0028551011e 0xec1c987c30c26)))) (q (q (q (w 0x20e43af8847107e 0x70c3d38733107a 0xd7a0aac0030a32 0x154c32381a70416) (w 0x1f143e0874d0f06 0x1f4c3e8879b0f7a 0xccc32f83931196 0x154c2698ab082f3)) (q (w 0x20bc41b83cd0942 0x20d43ad8829105a 0xe4c30987a50ffe 0xf5445983330cbe) (w 0x82e1d985e88387 0x1ecc1ed8647034e 0x11c712880f10de 0xf5434083931196))) (q (q (w 0x17940d842698386 0x69c2a98479037e 0x1e843db8d51093e 0x9a43d487af0f6a) (w 0x57427481790386 0xccc32f83931196 0x20bcc3d50d02 0x25b4317855309a6)) (q (w 0x1d0439887430e5a 0x1c9438f87350e72 0xccc32f800302f2 0x23c0aa83d51166) (w 0x15246064001800a 0x109402689210b3a 0x139413089190842 0xabc3d287c1028e)))))) (q (q (q (q (q (w 0x82c02c400582ba 0x28143e581a70c8e 0xe4c46587d30f7a 0x1672026c3d50d02) (w 0xfc20984210782 0x2c841fe88030aa2 0x1abc2728b1d04d6 0x201c40888090942)) (q (w 0xf5434083931196 0x5741578005009a 0x12842834059811e 0x1a0443488710d0a) (w 0xe4c46581a707aa 0x11341ed8510828f 0x13b42a083ab058a 0x16a41af8683093a))) (q (q (w 0x114413180270206 0x69c1c78647028e 0x1464026805911b6 0x1a041c988cb0c26) (w 0x574157808f07aa 0x88c3874059800a 0x69c22884bd09f6 0x1e6c24f84e506a2)) (q (w 0x1ebc59a87a10f6e 0x1402c87a90f5a 0x1acc1c988cb0c26 0xf5434088b30666) (w 0x160ae82af011e 0xbac1c7826b0515 0x1cb439384e509ee 0x1c9439a8731191e)))) (q (q (q (w 0xabc0478551000a 0x36c4283400582ba 0x20fc3f381a70c8e 0x1e9c39988271002) (w 0xf544658681000a 0xc000808f0726 0x424018400182aa 0xc7430540038a6e)) (q (w 0xadc1c5867b029e 0x6e407e886710de 0x14dc0018109000e 0x116428489d68007) (w 0xecc10685f3060e 0x9dc21985330756 0x184c11e88470a76 0x20e41e386950726))) (q (q (w 0x1f0c3f3883f104e 0x4001884500ca 0x1620280bc8007 0xf6a02cc7530ffa) (w 0x167c24e81130756 0xe3c0d3844906be 0x311c02c835111b6 0xe4c46587e518c6)) (q (w 0xf1c34a83d50d02 0x1eec0fc831680b3 0x261ac80090d72 0x2402c8caf08cd) (w 0x56a02cc109003a 0x2aa05ec10d0216 0x203c43784070356 0xf543408867106a))))) (q (q (q (q (w 0xc000831300b2 0x17a4191844e80b3 0x36c44008449034e 0x20f4413883f0fce) (w 0x232c34080590e66 0x23c001839307aa 0x1661d080a28007 0x6ac16080fb057d)) (q (w 0xeac29584868207 0xd2c18e84430976 0x1fbc1c4838b099a 0x1acc438884d0a32) (w 0x22cc1e586590666 0x1e5c1b4411387aa 0x5544c28ac882ab 0x1dc00d8ee3014e))) (q (q (w 0xbac1fe811300ba 0xc5419441138a42 0xa1c4aa878482f3 0x1e5c0f8846907e6) (w 0x6fe39b81b180ba 0x79c1ad828708e9 0x44a0e1c7970366 0x1cec430882f1d46)) (q (w 0x44e000800300b2 0x82e3f786550715 0x98e29081bf0eb9 0x8443c381791819) (w 0x45a131c79704c6 0x97c12d815503ca 0x3b8c03b80a70c22 0xbac1fe8154822f)))) (q (q (q (w 0x17408b8c8f0d86 0x128410541178a42 0x1cdc0d886268417 0x21a435783fd02aa) (w 0xf5445981170416 0x45e02c82630a42 0x29c05989850dc5 0x82c02e80771dc6)) (q (w 0x22cc29087311026 0x12446d0426387aa 0x23bc0ad81590526 0x9a63cb86071cd2) (w 0x5ac0f285eb0a4d 0x9ae03b80a704be 0x188c2eb85f70419 0x1d0c39782eb0446))) (q (q (w 0x1a41358727191e 0x82c02e8ee304d2 0x8f42508263163a 0x184c02c852100ca) (w 0x22cc19986b30726 0x1a543f283d50d02 0xe1a02cc117078e 0xeb4105c5d71b82)) (q (w 0x21a440d86af073a 0x16439c8763105a 0x232c32c86950fca 0x45c1c983cb078e) (w 0x16600080030226 0x139401984bd0ef9 0x211c2e983d51166 0xf9c03287c31072)))))))) (q (q (q (q (q (q (q (w 0x44e41e883f0fce 0x45e29081bf0ec1 0x8443c381791b6d 0x36da08bc797022e) (w 0x1cdc2ac8d7b05f2 0x9ac33d41798ec2 0x28dc38681790022 0x205431183ad040e)) (q (w 0x196434a8113022e 0x209c41f83cb078e 0x1644238733107a 0x400187970a42) (w 0x6cc17d873680b3 0x15840b8862c8227 0x30dc1ca83e31022 0x40c54441179806))) (q (q (w 0x29cc2b0820714a2 0x1a541ca87fd0e8e 0x45c61b86b30cb2 0x28c19983cb078e) (w 0x68a081c00100b2 0x48c6b0826b04a6 0xfe44fa811300a6 0x4041fe870702aa)) (q (w 0x204431686af01f6 0x108419f88071012 0x17a208bcc470012 0x5561a884a10c2e) (w 0x27a08bc397022d 0xf6c0e080370756 0x101c1c784fb073e 0x1cb44b68beb191e)))) (q (q (q (w 0x1cd439c873b0e62 0xf5434083cb0cb2 0xffc2378198813f 0x12841c7831f0072) (w 0x1d6c416882f1026 0x1f941ea88b30ffe 0x29aa01cc3c70d2a 0x1b7c21983fd0a72)) (q (w 0x128424883ad0d5e 0x201c40487fd1022 0x4b41fa865c82e3 0x69c430881d1526) (w 0x21a417b881a825b 0x4b41a8844902aa 0x5c446d81a7071e 0x27c08b87e50072))) (q (q (w 0x18d432586810d2a 0xf2c1ea83c71196 0x40c28c85510726 0x602c80010006) (w 0x1a04001c1a702a9 0x11241ea85b30c6a 0x20fc6d888010796 0x4399883d104e)) (q (w 0x1402000c08f00b2 0x37dc242403988a6 0x1661e585b305a2 0x10ba04fc119088d) (w 0x10dc3e541038276 0x28a4214824a822f 0x5ec14641198096 0x4b61e585b30262))))) (q (q (q (q (w 0x5c639c84450e75 0x2f3c249828f0711 0x20dc26c882e82f3 0x5ec2bd4199905a) (w 0x2c843ce41bb8376 0xf2c2d9803f075a 0xc320dfc3c70d2a 0xa6c098817b0812)) (q (w 0xf2c2d981bb033e 0x6ac00081370332 0x4dc0b88199037e 0x6ee00081ab0e6e) (w 0x6fe01f866b06f9 0x95c0e0c2d11bed 0x95e2ea87b68447 0x49c2a28401008e))) (q (q (w 0xfc0df8223033e 0x1ca41c5831d066e 0x196445981bb00be 0x41e583d50c96) (w 0x78c06442638356 0x2a5a131c2630be2 0x1bfa02cc30300b2 0x101c0754269861a)) (q (w 0x149c03186cc81d7 0x7ba135c1fb0f56 0x68629387230342 0x84c11d80950a95) (w 0x372404982610582 0x13ac669803306b6 0x18240dc81b303f2 0x16f40d040958666)))) (q (q (q (w 0x2254590849e8503 0x254669855d007e 0x6ec13581170502 0x6e40d981ab0e6e) (w 0xf2c2d983330c12 0x6ee13183d50d02 0x85a0ccc1991061 0x1eea0ffcb2703fe)) (q (w 0x6ac2b080590372 0xc3454b40599832 0x9ae0f181310206 0xbdc43783e910c1) (w 0x9ac02c803f0fca 0xf2c2d98c19028e 0x236c00e83c70d2a 0x1a040d585610332))) (q (q (w 0x3ac27c401d87aa 0x66400e819f09fa 0xf5434081ab0ac2 0x4c40968268803b) (w 0x1cc202cc3cb0b66 0x1ce439d872d080e 0x4ec09c805881d7 0x20da0a3c0e9025b)) (q (w 0x3884406895d080e 0xcc2ae83eb1602 0xccc30484eb19a6 0x51c1ea8681022e) (w 0x1a040dd801d01d6 0x40d5826307aa 0x1ce4027873a803b 0x4dc17a813900b2)))))) (q (q (q (q (q (w 0x40c0ab86b702d6 0xf5445986f903d6 0x24020a3c7210002 0x189c00d863b1956) (w 0x1a1c34d814705ba 0x1b4a0a3c7210666 0x51c02f81579372 0x7dc0c881f0828f)) (q (w 0xb9402c419183da 0x6ee37c81030d6e 0x2eb400981c10cd5 0x7cc0fb89e700c6) (w 0x4c405381bb05ba 0x6461e585b30322 0x2e9c01f866b016d 0x7b4015802f0446))) (q (q (w 0x19aa015c00b03e2 0x11fc09881bb0446 0x51c60c81910056 0x192c2d9801d0156) (w 0x1eda015c0010796 0x11c1f58e2112ba 0x81c3c184eb19a6 0x67c04f82c1057e)) (q (w 0xccc30480ab0002 0x1342015c02b003a 0x283c20f88f91462 0x1aec24983fd0236) (w 0x1f02017c08d12f6 0x1bfa026c047009a 0x1343d281c902f6 0x8940fc802f09aa)))) (q (q (q (w 0x74055802b087e 0x17343db401d8002 0xae3cd81c90dfe 0x1cb43988a790531) (w 0x1bfa026c73b0e86 0x2c843d281c9172e 0x27e01f83cb0b66 0x1bfc3db8ab70f41)) (q (w 0x2de3d281c90f5e 0x1ec200ec01d011d 0x1cf20a3c7af0536 0xaf400e417182e2) (w 0x1edc1c087b0833f 0x1a6a0ddc7b50f5e 0x1154345415782ae 0x133c37d81d1038e))) (q (q (w 0x26b439e873112da 0x1cd439c873b0e86 0x1acc2d988b3025e 0xdfc19983cb07aa) (w 0x7e401741c18062 0xc40e0822503f6 0x67c00e80fb0002 0x67e4f383f6805f)) (q (w 0xf2c2d986150039 0x14520e0c02f1832 0x13ec225850315ba 0x1cc45f5839f12da) (w 0x179c39c873b0e5a 0xf5432c86810382 0x3ec000802f0796 0xfa00ec08f003a))))) (q (q (q (q (w 0x16f435a402f8a6a 0x1c9c60287428383 0x21a20fcc7411392 0xd3c1ad422385ee) (w 0x1c52112c1b30f26 0x40438e871309b2 0x51c02581331cde 0x4e4157819902e2)) (q (w 0x40d581b3044a 0x27c3034147803a 0x55c37c805f05ba 0xb4c608405f8e42) (w 0x1cb2005c00b001a 0x644006c7390a2a 0x1e4c1a7805f0016 0xb0435e400b9426))) (q (q (w 0xb7422e86f9092a 0x1b0c3a1873d0dee 0x55c02c873b0e62 0x2c09c813b087e) (w 0x1cc44b68b4680b3 0x4b402fc7390e5a 0xf54340800b00b2 0x400e8147087e)) (q (w 0x196432480b68017 0x2c04740598796 0x4b60ae82ae8017 0x1d0c37b846d007d) (w 0x21c0978a3d0e62 0x1c841f7810f1a32 0x19642d980fb0002 0x51e00e800b0796)))) (q (q (q (w 0x29c186804b0ccd 0x196405b8133005e 0x1a040a3805f0796 0x2c07d800107aa) (w 0x23c00e812d003a 0x1d0c4ae86f68017 0x155a025c727005f 0x29c1e8405f813e)) (q (w 0x27c03b841d0c56 0x1df41aa8a42825b 0x1d0c49e896d091e 0x1cc40b887270e7a) (w 0x1cd439c87250e76 0x19fc00e8001025a 0x2c1c986130596 0x28341a28b0c825b))) (q (q (w 0x10740ce8a770622 0x2a4c1118860828f 0x27a0abc1990ac2 0x400e812d028e) (w 0x40968147001a 0x5e4541412d803a 0xd6c39b82b90126 0x8bc07a419183c6)) (q (w 0x24ac00b807f057e 0x1241fb83cf077a 0x28f2024c0010322 0xd1c0248c151a32) (w 0x2142f084e7046a 0x10743158a771426 0xf5c390815d0016 0x2e096801d0002))))))) (q (q (q (q (q (q (w 0x32541a0833906c1 0x1cc2024cb430926 0x10c404f866b031e 0x74390804907fa) (w 0x2c01f812d0002 0x1dbc04f800c8017 0x2c000801d025a 0x1c742a787148017)) (q (w 0x2c047401d9cde 0x81c1cc87468017 0x4b63828032810b 0x20dc3858919147d) (w 0x1c042c387d282bb 0x63e3e587bd0f82 0x193a0c8c0630d45 0x23c032819d8582))) (q (q (w 0x5e404b808a8447 0x25f40be81e7055a 0x1940a785c101a2 0x1cdc0dc800107d6) (w 0x2d3a068c00b0a6e 0x19ec0f38131014e 0xae439b817101a2 0xf2c2d981ab0372)) (q (w 0x3460058537011e 0x1b8c37586230dd9 0x334c13f80ff0dc2 0xc415f82070f06) (w 0x122c11183eb01a2 0xe4c30980650002 0x2c04783c70d2a 0x6640bd817081a3)))) (q (q (q (w 0x23c068857b0356 0x9fc69180fe82f3 0xb04223853d04c2 0x39a111c065057e) (w 0x9540b4805106ba 0x3b8c38b855900ba 0x122c111820f042a 0x2c04785370002)) (q (w 0x67415f40518062 0x116a073c08f00ca 0x258c406827d0bbe 0x334c0de834b0442) (w 0x1740b483890066 0x83c7718783006a 0x1443f280e7040e 0x1a5406881790062))) (q (q (w 0x1941c983c70c26 0xd6005808f0a6e 0x1cdc0e185a70cf5 0x2c29b80010372) (w 0xf4c16c820480a3 0x294213849681a3 0x4f40a6828718ca 0x29c4c2825f0de2)) (q (w 0xf2c2d985370262 0xafc06882c1127a 0x1e5c000848300a2 0x2960058065006a) (w 0xafc05283570ab1 0xd4028879700ca 0x93c70940a58016 0x14405282150e2e))))) (q (q (q (q (w 0x17c201ac00b006a 0x6e4771814f03ce 0x1db2028c00b0a6e 0x6e4028867b17da) (w 0x14629f800b0a6e 0x124c0f2859504bd 0xbe418b897b0be2 0x14435f808d0a4e)) (q (w 0x146000800b0a7e 0x70c1ad82110cf5 0x14dc0d981b90e6e 0x29ba046c00b0f2e) (w 0x6c450982351dc6 0x14dc032841d0c56 0x2360058001011a 0x1aec0f2856508e9))) (q (q (w 0x1242168a0f15c2 0x2c00085370cf6 0x1745ef86888093 0xd4028808d0092) (w 0x9845b340358016 0xe642b0405184b2 0x28c01a81ab011e 0x33c22f40a58016)) (q (w 0x98413f80ff0196 0x2ac111821509ca 0x23c1ea8681078a 0x4b41e240cb80ca) (w 0x19404783d50d02 0x4b623e882481cf 0x1a54065808501cd 0x424580a5078e)))) (q (q (q (w 0x21600580a3006a 0x66440e80031035 0x18d4325868102ae 0xf2c1ea80a70b66) (w 0x84412d81710ac2 0xc5c034808f050e 0x6ac0d9811306b6 0x2e6a001c00b0f2e)) (q (w 0xe4c29e805104c2 0x11d2028c2bf0582 0x1442fe80a59c26 0x23c1ea8681078a) (w 0x2c03280850006 0x7843914003806a 0x2072028c1b302fa 0x1d9c430882f07d2))) (q (q (w 0x1d1c292850309fa 0x12940d0800901fa 0x81c10784171dc6 0x45c0758051004a) (w 0x1940d581b30372 0xf1c34a83d50d02 0xd40058003011e 0x69c22481548013)) (q (w 0x1f2c3de87c106a2 0xf2c31a85b30f92 0x9639383d50d02 0x12cc22589d70259) (w 0x117c28186c90622 0x61412a852501ba 0x85420a841702d6 0x942c482bf041e)))))) (q (q (q (q (q (w 0xd400480ab0d7e 0x4001808f00ca 0x78429240098016 0xd6c020828708ea) (w 0x14600587970366 0xafc16080330049 0x2c0478065006a 0x96001800900a2)) (q (w 0x144c0d48bf101c5 0x37cc0f68159007a 0xc5c1588185049e 0x83c10a8415082e) (w 0x243cb8051004a 0xe00580010006 0x4a43534009857a 0x294c0a6402584be))) (q (q (w 0xa201ac00b0a6e 0xd46be8261025e 0x19432782c1004a 0x16cc051800301f6) (w 0x2c19986a10796 0x4cc58240298012 0x117c05380cf09ca 0xd600180fb0016)) (q (w 0xc01a80810cd9 0x36097800c806b 0x3ec0128185006a 0xf141e585b30006) (w 0x1941ea86810052 0x26b40f440298016 0xf42f38002807b 0x2c0328029040e)))) (q (q (q (w 0x2c641ba4029811e 0x106c397831d006a 0x1d0c39d896d038e 0x1ce439387310e82) (w 0x940b58185004e 0xc07d83cb0b66 0x2c0328029011e 0x105c35a40358002)) (q (w 0xa401a820f042a 0xa6001800b0012 0x5346be812f06d9 0x14dc15a8a53004a) (w 0x2400180fb00ca 0x2600583cb0b66 0x16cc00481470019 0xa400180fb0796))) (q (q (w 0xe9a004c08f0002 0xc07d803580ca 0x2c01480a504c2 0x294c02440098012) (w 0x240148003011a 0x48c1298ba68093 0x108408e833f010e 0x16cc0128185001a)) (q (w 0xaec04780fb0796 0xc01480090092 0xbba000c00b0002 0x7841f981bf052a) (w 0xe2c39f831d02fe 0xe25188c30366 0x79c0f1899f05dd 0x192c15980038006))))) (q (q (q (q (w 0x2472004c3cb0946 0xfc1a985970ef6 0x132a005c3cb0c96 0x2c18e838b03ce) (w 0x128c46180090752 0xe043a140098002 0x7bc07e809f0e76 0xb441ad817f03ee)) (q (w 0x192c00181b30582 0x425188c30796 0x20d2001c009026e 0x6ec22388df079a) (w 0x1e6c46f87c08017 0x1edc46f8836801b 0x7e4005800d058e 0x3a94125400b8af6))) (q (q (w 0xfac33588f9037e 0x184c300800b0392 0xf2c1c985b30c96 0x128c00088c3007e) (w 0x1cda001c0090006 0x23c00080030e32 0x128c20687368007 0xc2ff40098002)) (q (w 0x30c24d803e801b 0x3402680b700ee 0xc1e586590356 0x1f4c30287c0804b) (w 0x1bc02387cb0f7a 0x3409b804d016e 0x1a041e586590356 0x94004800307aa)))) (q (q (q (w 0xb4416983f28007 0xb6416b83f28013 0x13d4004864e801b 0x128c04782c10746) (w 0xe0008003057e 0x18c0f740258572 0x12619887a68053 0x6fa028c4050f21)) (q (w 0x37dc1c5831d031a 0x85c02e80510076 0x103400182b102a6 0x128c461803f0062) (w 0xea037c0250002 0xaac02882f30276 0x84c00b86c103e6 0xc4461803f00de))) (q (q (w 0xac400083670946 0x1552037c003004a 0x31ac08d82470232 0x65c68540818436) (w 0x279c2bd8081007e 0xbc42ff8df70272 0x16cc1038217044e 0xe4c30083cb0cb2)) (q (w 0xbcc09d85fe8103 0x5c36081f30556 0xac403780810426 0x128c27a816b0006) (w 0x1be012800106ce 0x1e92040c1010f81 0x2163cd87b711ee 0xfc09380c30c39))))))))) (q (q (q (q (q (q (q (q (w 0x1bfa043c4a31186 0x161404381c9010a 0xe8c27a816b00a2 0x401888c3007e) (w 0x1bc0128003040e 0x16945fc40518946 0x16405385be810b 0x214093807713ce)) (q (w 0x2c0420f86b080b3 0x46c2cc824711f2 0x22404183f707fa 0xe4c300820700b2) (w 0x128c00084f502d6 0xea42ec804880b3 0x93406188948093 0x2c02481c9048e))) (q (q (w 0x13d40b58059007e 0x1bc00182070002 0xf2c33285b30946 0x1441c986010c26) (w 0x85c2de81f08017 0x144005815f02fe 0x23c01280030002 0xc0fd80c88007)) (q (w 0x2ef40f3838a8017 0x29f40f74025866a 0x1462cb82c88093 0x191405380f30cd5) (w 0x10d40a0898700a2 0x3bc7244051807e 0x1441a184930872 0xc541b9854b0b6e)))) (q (q (q (w 0xe241a5836106ee 0x14940f1838b063a 0x1041598275004a 0xdbc1ad800b0372) (w 0x128c38c87370366 0x1cdc10980010006 0x41b7835b0e32 0x1e82028c1b30006)) (q (w 0x1be3db80598b36 0x16a041c7650875 0xa9c2db823b0806 0x16e04b83eb071a) (w 0xeec51c83a51505 0x1f0c3e087bd06a2 0x1492042c7cb0fa6 0xcec39b8087812a))) (q (q (w 0x16c04284a30002 0xd6c00581b9012e 0xacc0d9805106de 0x1cdc001804104ea) (w 0x16e25180010676 0x1c9c3808081031d 0x1cdc02080868103 0x128c02d80810676)) (q (w 0x2c02880010006 0x1e9471486fe80b7 0x1c943d787b70f42 0x20d4714871a810b) (w 0x1d0443e886f101e 0x20dc0028846810f 0x1ddc42e8743011b 0x1f0417b87bc812b))))) (q (q (q (q (w 0x1a82051c7270f96 0x28c136809d0666 0x1dc3a140a5812a 0x14ec17180a28157) (w 0xfac47c866b0156 0x16439240ab807e 0xfc0558095014a 0x204023808480b3)) (q (w 0x252c266841100b2 0x10413a805b007e 0x2c25180030002 0x2005c2b900a2) (w 0x12c407440518c62 0x4c03181f080b3 0x3616c800d05ae 0xb0400680830109))) (q (q (w 0x3625180010676 0x14400680330fa1 0x42f780590582 0x30c2c98c1a801b) (w 0x389c16c8cdf05ae 0x117407b40518582 0x1f4c38087c112be 0x18e06184b700b7)) (q (w 0x1e9437f8d510335 0x18e031879b0f6e 0x26b437b845d0b8d 0x1c9c44a87310e86) (w 0x18c01884108107 0x3401f80510106 0x17bc15f82c100b2 0x3600580010006)))) (q (q (q (w 0xf841a480d701c5 0x10c07784730b7a 0x3642a682a90276 0x7b4177808900fa) (w 0x7ec0ff80590452 0x400185ef01d2 0x1b2c00040438016 0x308c0238a7e80b3)) (q (w 0x23e418683088113 0x327a04ac3eb0392 0xc62044c0950112 0x1cb42948a311112) (w 0x1cec3988743135a 0x81c04488950e82 0x128c006804300b2 0x11c04340898006))) (q (q (w 0x1640448081010a 0xc00680430946 0x30c2028a9e80b3 0x21e3cd87c312be) (w 0x1e9a044c26d0bb5 0x1ea43d28005800a 0xfc04380890e92 0x72447c85da810f)) (q (w 0x7ac0b5808707d6 0x21e018803f082e 0x15f43e9895f1375 0x17ec2fc89af0c12) (w 0xfa044c0c3049a 0x163d48749000a 0x5ac04487a50392 0x81c04382130e2e)))))) (q (q (q (q (q (w 0x1a62043c031007e 0x22543a1812b16ce 0xfc10380870e4e 0x1e6c061805a810f) (w 0x22606186a880b7 0x18e031805b15b2 0x1d0c37b82c70105 0x21c03180838e4e)) (q (w 0x21e01f82070062 0x1ba04ac0a30fa5 0x26b413d40898112 0x104404a80890e62) (w 0x10c02c803f010e 0x2c001800d040e 0x11742804003811e 0x11b2005c7310e86))) (q (q (w 0xaf4001400d9266 0x1bfc01c87a68087 0xfc09980c301da 0x24cc54485968073) (w 0x30c2e485cb0406 0x143d240598d3e 0xfc4c380590f6a 0x181c0b3803e800b)) (q (w 0x128c37e88c30e96 0x16607d810b021a 0x1e94282845d13ad 0x59c3d887af0f6e) (w 0xfc02c857b0016 0x3ec00080311186 0x16625180430006 0x4085810d02a5)))) (q (q (q (w 0x16cc30a8002810f 0x21c37b40898796 0x1d0c01f85870676 0x1cec398872d1282) (w 0x1641e586590112 0xc07d80010946 0x1e9400686fe80b3 0x4bc2ed85c90f6e)) (q (w 0x26b404d86f6801b 0x98400687310e86 0x182401540878cd2 0x1402d888104da) (w 0xfc018812f001a 0xad40438083000b 0x1b740b58b7d007e 0x1bf407d81eb0d6a))) (q (q (w 0x10c02c80310002 0x46c07a400d8006 0x87c13088f9047e 0xc4031805b000a) (w 0x2cc437b4005807e 0x1ec00287310e86 0x244405e8a53021e 0x7ec17c86ab0d5a)) (q (w 0x3ec37e8031001a 0x402180590006 0x7040f640058946 0x3600280430006) (w 0x20d440785870e35 0x63c023887d10de 0x194c037402b810a 0x7c401f854701fa))))) (q (q (q (q (w 0x4340c881890676 0x7ec093802b0216 0x1642518005001a 0x10c00180fb0002) (w 0x316c0574003811e 0x128c0c386d5133e 0x208a002c0010006 0xdf421c8493013a)) (q (w 0x190c44c831506e6 0xe24304860d06c2 0x10429281e319a6 0x29c61280c704c2) (w 0xb40ad8709029e 0xc5c2668071063a 0x131c3208b1f06b6 0x6cc0dc84a30b9e))) (q (q (w 0xc002818701e2 0x147c171400d8002 0x128c17384c7135a 0x1bcc38480a704c2) (w 0x1b140f5841501fa 0x140c380f1001a 0xe04780010006 0xd4a002c29705dd)) (q (w 0x15bc006c3fd031a 0x180c151402b807e 0xac150823100ce 0x84c024838b063a) (w 0x1b9c1ad82b3000a 0x400180250366 0x15241dc402b8946 0xb6109823b0116)))) (q (q (q (w 0x29c33582a10126 0x79c26384cd07be 0xd6c15980250056 0x6cc00084a30dce) (w 0x1fc11d40258006 0x84c1fc83fb0ac6 0x3324192815c8057 0x19ac2b5864b0c26)) (q (w 0xf2c1c980e3010a 0x26404b80930472 0xac01f802d012a 0x1b9c1ad84c509c6) (w 0xc15981b30946 0xfb4045402b8002 0x15a42b78239132e 0xd6c109802b0986))) (q (q (w 0x400184a30dce 0x1dc026402b8366 0xac05380250356 0x1b9c1ad82b3000a) (w 0xc0d980010946 0x295c037402b804a 0xfe2018c04d0726 0x2862020c4c5191a)) (q (w 0xedc02084c305fa 0x244a020cccf0116 0x1c0a021c4c5191a 0xfc02080430986) (w 0x98415082310062 0x6e40d5816b0056 0xd6c15980050426 0x6cc00084a30dce))))))) (q (q (q (q (q (q (w 0x9401480250006 0xfa002c7370372 0x331405a400d801a 0x9604b802d00ce) (w 0xacc01282970169 0x20bc5388836804b 0x15ac29c801d0202 0x1acc737835307fa)) (q (w 0xf2c19980390c96 0x12a00ec987007e 0x139402d40298972 0xa400e8261052e) (w 0x6cc25186e706b6 0x6541c4401d807e 0xf2c325835307fa 0x84c0dc8025003a))) (q (q (w 0x6cc373835b0e6e 0x128c0f084cb063a 0x78c001893b007e 0x202a00ec001000a) (w 0x18d4343855b0c32 0x961e5833303a6 0xccc34385f50549 0xc7400e8025026e)) (q (w 0x78426384cb099a 0x42518737000a 0x20dc63c8830800b 0x30c1f283ad105e) (w 0xccc026868700de 0x132c01f84cd063a 0x6243a8833b098e 0x1425181ab0002)))) (q (q (q (w 0xfc01c800a800b 0x1615e8004803b 0x962ba858d01a9 0x562014c2d500a1) (w 0x18fa015c68f00ba 0x368c3bc8c0d0eb2 0xb04014802b1d36 0x9401f83a31822)) (q (w 0xae00080050946 0xa5c15f8b9f1559 0x17410281f105a2 0xac0b1815b0ab2) (w 0x400184a30746 0x3564526402b800a 0x5c16c82bf18ae 0xfa016c3350762))) (q (q (w 0x5ac30e4031836a 0x19ac09281cd03d6 0xc41f581c9071a 0xa415f820700fa) (w 0x128c1d18b37002e 0x4001802d007e 0x220a014c02b000a 0x2e6417588470856)) (q (w 0x270c4c383fd0d82 0xc28d84ff0f02 0x24f2016c4a30002 0x26160800908c6) (w 0xe8c00b802d0061 0xc600080050946 0x19ac04f83090e49 0x106360810304c2))))) (q (q (q (q (w 0x81c020809f0095 0xfc0f58009057e 0x10e02d87268083 0x7cc021809f005d) (w 0xb401f80310082 0xa425183a3002e 0xa601580050002 0x261c49e82eb1105)) (q (w 0x4001851b0f02 0xc7400484ca805b 0xff4016803f001a 0xb4411782370ad6) (w 0x128c15f82c105ae 0xac014815f0426 0x2600280010006 0xb5400980330e9d))) (q (q (w 0x3660882c105b2 0x112c175803b0285 0xff402b811f024a 0xfdc21281fd083a) (w 0x1ba014c2d90006 0x314083402b83be 0x1344a0824d006e 0x1804015871f0e4a)) (q (w 0x5ac1e583930cb2 0x1f4014803f184a 0xafc62b82071ab2 0x34034801705b2) (w 0x408884a30746 0x642006c009000a 0x4ba009c2d30026 0x16cc1608a51081e)))) (q (q (q (w 0x261c19986b30796 0x25cc328402997fe 0xfdc1fe8201005b 0xa415f8c571ab2) (w 0x14006898717fe 0xbe00483cb0cca 0x4c018c0330101 0x9841d740138582)) (q (w 0x2040f581931226 0x4400b82d30396 0x128c1d182c10026 0x10741c986130002) (w 0x356451e40118006 0xbc00882bf18ae 0x3400480050006 0xa40e580408023))) (q (q (w 0x4461283f3057e 0x128c1d18009001a 0x16aa009c0050002 0x3140268941006e) (w 0x85c126802b00d2 0xfcc0de8013040e 0x180401f8c2502d6 0xf2c1c980110cb2)) (q (w 0x3425183a3010a 0x3600480050002 0x7ac175803b0409 0x2e9c09284c30896) (w 0x7f420e80d500aa 0x15a415f81511242 0x4001856b07fa 0x19ac2188bfe8023)))))) (q (q (q (q (q (w 0x30940b5824d0056 0xe4c3008011007e 0x8b4113856b0236 0xafc10382130456) (w 0x57c000800305ae 0x1400684a302c6 0xb4401840118012 0xbac01640138582)) (q (w 0x189200bc98717fe 0x10746f18c250cd6 0x89c2b583fd002e 0x4c15f8207045a) (w 0x128c04283930c02 0xc004800d0022 0x181a004c0050002 0x434012874b05da))) (q (q (w 0x2425180010216 0x465be8024801b 0x4e00e80390ded 0x1bda00bc69f04ad) (w 0x196400980170016 0xfc15d83cb0b66 0x4251800d0022 0x195a005c00901f6)) (q (w 0x181c00d83511852 0x43447e8b53029a 0x3607d80010216 0x1cc437b845d073d) (w 0xf2c32c80270e86 0x2c07d84a3001a 0x31540f840098012 0x400280090312)))) (q (q (q (w 0x193433e4005811e 0x89c67a40098002 0x2b40db400b845a 0xdc412482c9130e) (w 0x2c15f80fb017a 0x149c157816107fa 0x624004816319ee 0x13742518be90eaa)) (q (w 0x160008003000a 0xf7419e819f0285 0x1c41588717039a 0xa4c032848d04be) (w 0x159458f86410642 0x70c0f584a30da2 0x61c23a82870346 0x2600280010006))) (q (q (w 0x2402980d1057d 0x68c0e1879700ca 0xc0c38475050e 0x17fa004c0050002) (w 0x1c5c09e833d1426 0xb9c053848d04be 0x334c307868d0a46 0x1b4458f84cd0012)) (q (w 0x19425183210c82 0x70c149826101e2 0xc23a82870346 0x260028001030e) (w 0x2407d82610069 0x140c3800308ea 0xbe425740098002 0x68c0e181eb0012))))) (q (q (q (q (w 0x61c3cb8475050e 0x60008003000a 0x2b4c00a40038b62 0xe0430f882e800b) (w 0x2e24088668013 0x21a44388ced1d59 0x1eda004c009001b 0x24005400d801a)) (q (w 0x1cf45cb88308013 0xb540dd857b0012 0x22cc1e585b30582 0x2c6a8400987aa) (w 0x107c07f400b8a76 0xff41d082790fce 0x2cd43d9803f07ee 0x3400585330316))) (q (q (w 0x315c1038d591bfe 0x22cc0018009057e 0x41e3869507aa 0x28f402f803e8013) (w 0x3034677863e8017 0xc22006cda30ef2 0xf1c2d782471752 0x28ac20e830e8023)) (q (w 0x14e407c40139a7e 0x37c0a3862b192e 0xf2c2d980a700ce 0x20b424087a4802f) (w 0x2b5c06f849508ba 0x4c00b8a3d0cd6 0x1acc00680050f46 0x383c16982c10666)))) (q (q (q (w 0x115c1e585b305aa 0x361e585b305aa 0xa7417781a51b31 0x282c2788bda8027) (w 0x1e3476a813908e2 0x440e48a94802f 0x5e662801704c2 0x261c28284e10a9d)) (q (w 0x6e14f8cbf0046 0x2a5417882610021 0xf1c34a800b027e 0x6c2bf87b08017) (w 0x36400b8e0f0016 0x81c6ac807d0026 0x3415f8c1118ae 0xccc2d986870d66))) (q (q (w 0x400180090796 0x2631c855e8007 0x2e39c81750e49 0x2619986870011) (w 0xccc343878f167d 0x2c3c483d50846 0x1da2005c3d50846 0x400587cd10a2)) (q (w 0x120400040038006 0x82413382468017 0x18f42d483b4801b 0xf0c26b86750cf2) (w 0x914518826f0a52 0xccc350816d0486 0x774008c0bf0a76 0x2c84097806d0027)))))))) (q (q (q (q (q (w 0x108c1e585b300ee 0x1d8c1e3869507aa 0x4005886710d2 0x120439c40178a32) (w 0x5e0008017003b 0x87461a80730599 0x106a011c0750bba 0x11401181770042)) (q (w 0xf2c2d98077025e 0xf1c34a85330d66 0x35443d780218666 0x1e743db8b350f6a) (w 0x1d243d487ad0e4a 0x41e38695002e 0x157c07040178006 0x159c2b584cd053e))) (q (q (w 0x1bac21283f71a7e 0x2c8405380b1007e 0x22cc1e585b300ee 0x21243b1800107aa) (w 0x5c000801d0016 0x140c16086208017 0xa7452082ef0ae2 0x10f43d240238bc6)) (q (w 0x14cc219821d05c2 0x1ea40de85c30a86 0xf1c34a83330d66 0x8c00f879a804b) (w 0x1d2428c8aef1c6a 0x77401287b70f52 0x1dc097806d008a 0x16cc1c9811b0f6e)))) (q (q (q (w 0x108c19986b30796 0x1eb41e3869507aa 0x2c39287af166a 0xe0018001002e) (w 0x6b40d7816d0c6d 0x108c14281dd00ee 0x1d8c10c800107aa 0x218439c80031092)) (q (w 0x170a005c0010902 0x1dc0d781ad00da 0xf54211828503ba 0x1ea410c83c70d2a) (w 0x2c3d787250f5a 0x1854001c0030002 0x400e83cb0b66 0x2c09787248017))) (q (q (w 0xc07d83931196 0x2e38880008007 0x16d400bc4c903b9 0x3fa00ec39300ee) (w 0x15cc2b6401f872a 0x74000402385be 0x34fc0498578803b 0xfdc14f856b01ea)) (q (w 0x1bd42af84250fa6 0xb04002402590ba 0x1a1c00f8cc50036 0x1bba002c3330d66) (w 0x126c0028e6f198a 0x94097801713d6 0xf2c2d98b21007e 0x51403b80a70162))))) (q (q (q (q (w 0x1600083930b6a 0x33141d28ae90ffd 0x157c21287bd07ee 0x9400288030dbe) (w 0x51405380b1007e 0x19642d980771642 0x41c985b50796 0x1f4c24d89dc800b)) (q (w 0x6bc22a8390802f 0x235c41c88270df6 0xe5424d8015108a 0x16d40a283330d66) (w 0x1dc05f80bb0726 0x4c43a401b8002 0x8c00b89eb0036 0xe4c2da8145096a))) (q (q (w 0x2c8401f80770176 0x41e585b3025e 0x4840488060802f 0x4541608707026a) (w 0x1b7c4eb82cd0896 0x3b145f7880f0f7a 0x2c407d80171022 0xf2c2d98077025e)) (q (w 0x401183330d66 0xcaa002c003000a 0x20dc1c181a70b46 0x2c8431a84b50d0a) (w 0xe4c2da8001028a 0x16cc03b80bf0176 0x4c3e840178796 0x2ec1c985b5028a)))) (q (q (w 0x7e1fe86328037 0xdac422835105d6 0x12940ed4023906a 0x75c00682710482) (w 0x8c29d801104de 0x1a5c266849b002a 0x5c00e801b065e 0xccc3508601096a)) (q (w 0x1b6c28c83c70d2a 0x16d40008145025e 0x2fc05d80a70726 0x16cc590803f00ee) (w 0x6c4a30796 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,126456857804915),(2,72543150109234509803610143),(3,9150620989089882620001),(4,508942495175163935),(5,8523413693780991688886),(6,596756921559792456294925262879),(7,117661637206151),(9,225994648501546813514522321328488161695746717615579154),(15,64985297241889630476427338),(16,11419330894642318225394079344813216123385651937311),(19,253978),(25,532540),(30,9150620994035067011102),(31,14362787926),(34,58830448975883),(39,108203325485551235583762470),(50,1581239),(59,253974),(60,37783101313562659279790114),(64,113262583840832),(70,554634618764888451435502780447),(71,114),(74,927847084072820800),(84,252565762538930088504872591370),(91,12766160322185079996447),(92,544998782669348889),(102,1040450275608043655),(105,118211393020039),(108,98968060395688),(109,12618009843415447429145),(114,123709890822174),(132,1035928528602734689),(141,119309226369078),(147,136352328237086),(149,111834788462426939776712734),(151,19193389082),(162,20267261987),(178,1693481567559557236),(183,522479686363389982),(185,117659959230495),(189,6107160605),(192,136901479989383),(227,4612231017210795745367),(228,123707273224246),(231,136905372786861),(232,563013732679770189),(234,8855365002461234716703),(236,698121170335785047),(250,15976168497935576064031),(261,3858418220154008281859370296522192156860104735),(262,1378131176279400466),(281,963853891261620254),(296,136901480046764),(306,1693419988130267224),(311,1693419988130267192),(315,1441220608355999797),(321,1035933475196633138),(338,202317723697256),(359,9150103036646673621022),(365,511825889608668849076150633836966855770166),(372,891425033308082321392344514600),(374,117659958435871),(379,37783175096029308653264927),(386,299616249887962151446268010574),(389,1008906378196746294),(407,132506654875817),(409,413),(422,66528238829624),(433,12987070844371909402653),(437,136354475212893),(449,183623744045126),(451,15090724729618878947338),(457,432),(483,420),(484,416),(485,428),(492,15033147422),(501,123708078530713),(504,13872514559911175979096),(524,9187564043225978699970),(537,63779392733266),(544,111829881506892948152139803),(547,9150666030031340830780),(551,50033081270342),(562,1012672735531866483567863734306),(565,9187564043226314358990),(570,136901547188390),(571,206724829847640),(573,12618090910408166268998),(580,5301854230),(590,224307083640908),(593,227),(598,869292595154731161),(599,9187564043223227007144),(606,1612345298024603689),(607,66527433523256),(608,1032479775976032704315389599826),(621,109416642148212796025290816),(623,16175128777),(626,532536),(631,11326863877738250903586),(633,927784408554266655),(635,113255872348190),(639,127008090284239),(646,7600923304477606666271),(647,13577925168710212788332),(651,1121528813870309583),(653,1121523315909517519),(654,1585333595798208599),(656,13893034119),(657,202326246490142),(662,824202166880559135),(663,74961333740300453238218782),(671,1117025214175764678),(681,123323420671536547930841167),(687,450395700019347487),(698,1040449725315334290),(699,517963990765641781),(705,7932798078363336663071),(714,126458401448087),(720,9187523502031762809013),(729,3514655),(730,3547439),(732,14499591230488700059682),(736,118209849516179),(737,255045873156951779398740230154),(746,856722515978014329132726796319),(750,16322417255883433553510406),(777,3547457),(788,8301908637054419566616),(794,3514703),(805,3514711),(812,3514715),(813,1950113618595274783),(817,15053052125886978662487),(818,3514721),(823,3449191),(831,3416427),(842,3449203),(843,8560329705972183662639),(846,8486326530504804843567),(850,8523413675634149875759),(867,1121528813870399686),(868,1117025214175740104),(875,1035946124077326383),(877,9187564043226314096687),(893,114852565094406983399596124),(904,8523413693780991590447),(952,1013416579322593304),(954,5030592236875896667563370121642048),(959,61147023404446352143336132103339712546),(965,1121528813870039087),(970,8523364149786036674624),(972,972895730905047175),(1010,24832032869),(1011,1035951067315855456),(1106,136901479964838),(1121,9150666051479267893455),(1125,3547423),(1139,123709823656089),(1166,9150593984536427307062),(1178,15975961337303673462815),(1184,1558358726606569498),(1187,5839151134),(1193,544997684231733304),(1200,1441220607819128861),(1206,63228831621150),(1213,16175136989),(1214,123709488226505),(1238,136347294523422),(1245,13651153631026661179442),(1263,1117025214578606280),(1273,12885426198),(1282,1035933475129811008),(1283,123709555220633),(1293,544751652661609759083395711116),(1303,226507516026905),(1307,12765709898993713274909),(1314,136905372786864),(1317,74961887183172657987985472),(1326,113261912268854),(1328,106115221397657),(1336,563013732679901276),(1340,131949784834078),(1344,130307229155533),(1350,1121530463808970968),(1368,123617277192009961460531234),(1420,74961333740315296645193758),(1424,157236001693727),(1435,1121523315976560841),(1442,12618117929806504124441),(1458,1044962122311327951),(1466,13651135613328476004402),(1477,123708011389021),(1486,20268245039),(1491,118210788769938),(1520,1121528813870399654),(1525,5302214686),(1526,1049465171377447046),(1529,1035947225669755014),(1547,98967590600734),(1548,16107814942),(1573,7583834172),(1594,9187577558973266985127),(1600,1121528813870096557),(1619,28789956634),(1718,702630267588403230),(1737,968375087236694151),(1740,136904768422068),(1741,136904701386921),(1807,105559626547264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577747 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x344088013101d 0x2c8409781450176 0xf2c2d984b500ee 0x1b6c28c83930b6a) (w 0xc00280010946 0x1a92006cc19000b 0xff41c186cf019a 0x9bc1328beb04e6)) (q (w 0x35b2008c697099a 0x3ec10384f7095a 0x1cc44a0812b075a 0x4439780b90d9e) (w 0x49c4d68741065e 0x128c001800d0db6 0x1a841e586590c6a 0x41e386950666))) (q (q (w 0x16002872d0e86 0x14251800b05d9 0x394473400b8006 0x1b3c14f850e801b) (w 0xb3c0b780db0a72 0xeb41e5864b0e66 0x133429140118e62 0x4e2518d9b0d2e)) (q (w 0x1d045388b8b0465 0x1c9c0088013135a 0x12d439e8a7900f2 0x128c388872f0e3e) (w 0xccc3438003000a 0x400587430e76 0x1bdc1308a608023 0x4e2028363069a)))) (q (q (q (w 0x4c39984df0019 0x1d0409380b90d9e 0x197c00886db135a 0x128c38883330e5e) (w 0x4002800b0e86 0x2dc3d340058006 0x1c941e5865914ba 0xe6c105400b800a)) (q (w 0x1e9c3d2830b075a 0x16cc3d487490e4a 0xfc3d883cb0cb2 0x363d7811b09fe) (w 0x25843cd8a0702e5 0x184c00681c90dfe 0x1edc39287b10726 0x46c001800b09fe))) (q (q (w 0xb6c28e400d800a 0x1ed401f87a7123a 0x197c35086590baa 0x14643c583330796) (w 0x2c27f803f001a 0x1408d87250f6e 0xe0008003096a 0x16148818308e9)) (q (w 0x4001806503a9 0x2c00489348017 0x1941c985b5028a 0x7d2004c0010006) (w 0x1a1c3bf400b9196 0x3619984e51896 0x3062008c0210865 0x329c2f640098012))))) (q (q (q (q (w 0x71415f81dd01f6 0x3664640824f148a 0x11ac0b585a1095e 0x13745f080050d8e) (w 0x400480030946 0x3640b588a48027 0x29c34e81dd041e 0x6041c984890b6a)) (q (w 0x11d433b82e8802b 0xb0c13084bd0b72 0x154401984e5058a 0xa0a00bc3c70cde) (w 0x170c12f8543040e 0x11403581dd02d6 0x122401385b5014e 0x1f4c00a81bd0726))) (q (q (w 0x1f143e587c9140a 0x56000852d00ca 0x4c00a88030a19 0x4e00180650002) (w 0x387c1a88451003d 0x122405387d30f82 0x1efa00ac0650f96 0x1943e18015012a)) (q (w 0x5600080030a5a 0x18d41c180a90db1 0x9c1a8810507d6 0x25404089f30796) (w 0x1943a687cb0f82 0x560018015096a 0xc00dc52d0001 0x157c0004015802a)))) (q (q (q (w 0x1943de87531006 0x1f4a00ac003002a 0x2814008401d80ca 0x1f4400e853b0f96) (w 0x8f43a687c50f92 0x54000800300ca 0x6c27940118026 0x196c1c940138002)) (q (w 0xc0098010802b 0x16840e78c168023 0x1425186c708d6 0xc004801109ba) (w 0xcc23284e4800b 0x4e1e586650aa6 0xc7424981650989 0x3943988beb089e))) (q (q (w 0x4c39984df0946 0x1d044d683330d42 0x1c7c0048743000a 0xc03287270e6a) (w 0x1d0a002c0110e5a 0x14644b68013802e 0x1c9c39a871f0012 0x1439c800300ca)) (q (w 0x443a140098022 0x1d4277820c8037 0x14ec13b803d0866 0xe4c4b686130036) (w 0x1439c80090e82 0x4438f87350e4e 0x160018065047a 0x129c25482a510a1)))))) (q (q (q (q (q (w 0x146c3ca87c28013 0x1f0c3318e1e8023 0x414380838707d6 0x1f143a687c102f6) (w 0x1b641e585b3025e 0x1efc03280770166 0x1f02008c0650022 0x29c34e82070882)) (q (w 0x16cc0328077025e 0x28141e386950796 0x1f34008801b89b6 0xf2433f85210002) (w 0x2e745f0401180ca 0x761c985b50002 0xa0c0de85430b85 0x1a740ee820704a2))) (q (q (w 0x4bc053806b020a 0x16d41e585b300ee 0x1f243e987c50726 0x443e0801d00ca) (w 0x128c29080650002 0x157a008c003000a 0x2c00040098012 0x2e00880030726)) (q (w 0x111c4dd85770bb9 0x3041d681050fa6 0x5143e887bf0f82 0x1ac00083930b6a) (w 0x1dc1e585b3025e 0x1f942af83c70d2a 0x5141e38695047a 0x403283930b6a)))) (q (q (q (w 0xc00284a31186 0x19400d40118016 0x1a1c00483c90cfe 0x16d400081450666) (w 0x2600180110726 0x254c0b582611b25 0x1f2c3e487cd009e 0x11dc2af80650fa2)) (q (w 0x24007879907fa 0x16d4350866f028a 0x441c98333078e 0x2c00180050002) (w 0x21f43bb808c8013 0x1f441f887d28023 0x1bd406785748037 0x14ec130827f0b82))) (q (q (w 0xccc3508265097e 0x157a00ec4ff07fa 0x6c00e801f8ee6 0x2d941fe84cd08ee) (w 0x128c032800109fe 0x18a200dc3330d42 0x1f041d68a37168a 0x1f443e987bf0eea)) (q (w 0x12d41bf80650f8a 0x6c1e586590c96 0x1f9400f80008043 0x209200fc3c70d2a) (w 0x2dd43ab40118022 0x7c2af81490296 0x1a5400d80210fca 0x2c0018001078e))))) (q (q (q (q (w 0x292c3e1401b800a 0x160c003401f80ca 0x8643e8845106a 0x8408488390029) (w 0x28450d4015803e 0x3ec34e820f0562 0x4bc24c8595083e 0xc541bc837b1502)) (q (w 0x25f4364853f13be 0x436b80d3002a 0xf2c2d9800900ca 0xc002800b0036) (w 0x20d40ec8006802b 0x1e411884506d6 0x1f9c41381c71029 0x3c00880070212))) (q (q (w 0x1e1e386950fca 0x2fb45f9897b0925 0x5400780070a7e 0x1400180090036) (w 0x343a140078016 0x194393871f0aa2 0x74422a849c8013 0x1d0c4d686fb1562)) (q (w 0x1cc4004874104fa 0xccc2728c4b0d66 0x1c9c39a871f0e7a 0x12d4003873b00ca) (w 0x133400e40098006 0x1428b8b650e82 0x1c25180650e4e 0x1302005c0030012)))) (q (q (q (w 0x2a34249853907b2 0x1cc418e847b07fa 0x2cdc36389470832 0x1cbc00487430946) (w 0x2c1e5864b0792 0x2600280070e76 0x117437b8a2f0ee1 0xeb418284c10e66)) (q (w 0x243a089ad0e62 0x2c39783330792 0x141bf84b50e86 0xc03287270e6a) (w 0x972002c0070e76 0x7740b584750a5e 0x2613080650e4e 0x14e44d68c7508e9))) (q (q (w 0x1cbc39883ad0a62 0x1c9c27282610012 0xe4c2da896d00ca 0x1439c83c70d2a) (w 0x60018001000e 0x1c9c39a871f002d 0x1d0c28c873900ca 0x81c58c84e48013)) (q (w 0x1943938009007a 0x4a004c73912da 0x19439387350e3e 0x1cc41d68531135a) (w 0x428c80090e5e 0x1ce44b683c70d2a 0x23c0018007000a 0x2001c2ff0003))))))) (q (q (w 0xc0400040058032 0x1dc0538ba6800f 0xc00287d90e56 0xbdc3fd40058002) (w 0x43f587d5011e 0x439580050fba 0x400183848003 0xe)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h79 h93 h95 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4105,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1229 u72 72),Z2226,Z3579⟩,⟨(R u65 Z443 65),Z1418,(R u63 Z2396 63),Z3806⟩,⟨Z622,(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u55 55) u61 61),Z3946⟩,⟨Z951,(R u40 Z1959 40),(R Z3200 u61 61),Z4021⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4121 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1299 18),Z2257,Z3641⟩,⟨(R Z509 u66 66),Z1440,Z2499,Z3858⟩,⟨Z720,Z1764,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3962 u79 79)⟩,⟨(R u82 Z1000 82),(R u40 (R u8 Z2031 8) 40),Z3318,Z4038⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4137,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1344,Z2294,Z3706⟩,⟨Z530,Z1500,(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨(R (R Z827 u72 72) u79 79),Z1796,Z2971,(R Z3979 u79 79)⟩,⟨(R u18 Z1083 18),Z2117,Z3445,(R Z4069 u109 109)⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),(R Z4153 u117 117),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1394,Z2342,Z3759⟩,⟨(R u4 Z573 4),(R (R Z1628 u24 24) u31 31),Z2680,Z3929⟩,⟨(R u82 Z909 82),(R (R Z1903 u109 109) u117 117),(R Z3096 u59 59),Z4000⟩,⟨Z1156,Z2166,Z3521,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4109 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1239,Z2233,Z3614⟩,⟨(R u65 Z452 65),Z1425,(R u63 Z2402 63),Z3827⟩,⟨(R Z643 u29 29),(R u98 Z1730 98),Z2761,Z3950⟩,⟨Z962,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 Z3265 63),Z4025⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4125 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1319 82),Z2262,Z3651⟩,⟨Z513,Z1444,(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R Z1769 u36 36),(R (R Z2911 u104 104) u128 128),(R Z3967 u79 79)⟩,⟨(R Z1021 u68 68),Z2067,Z3325,Z4042⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4141,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1364 u31 31) u59 59),(R Z2302 u61 61),Z3721⟩,⟨Z542,Z1519,(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1850 u68 68) u104 104),Z3007,Z3983⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3462,Z4073⟩⟩,⟨⟨⟨Z406,(R Z4157 u126 126),Z406,Z406⟩,Z1399,Z2348,Z3764⟩,⟨Z597,Z1644,Z2691,Z3933⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128),(R Z4008 u117 117)⟩,⟨(R Z1176 u95 95),(R Z2195 u59 59),Z3539,(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4113 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1264,Z2242,Z3618⟩,⟨Z486,Z1429,Z2474,Z3833⟩,⟨Z671,(R u98 Z1736 98),Z2776,Z3954⟩,⟨Z967,(R u40 Z2014 40),(R u63 Z3269 63),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),(R Z4129 u109 109),(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,(R u82 Z1328 82),Z2268,Z3670⟩,⟨Z518,(R u125 (R u93 Z1480 93) 125),(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1779,(R (R Z2933 u59 59) u61 61),(R (R Z3971 u79 79) u109 109)⟩,⟨(R Z1044 u29 29),Z2080,Z3335,Z4046⟩⟩,⟨⟨⟨Z244,Z4145,Z244,Z244⟩,Z1370,Z2332,Z3733⟩,⟨Z554,(R u93 Z1527 93),Z2654,Z3920⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,Z3071,Z3992⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3467,Z4077⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R Z4161 u117 117) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1403,(R (R Z2376 u109 109) u126 126),Z3789⟩,⟨(R Z612 u68 68),(R (R Z1655 u95 95) u128 128),Z2696,(R Z3937 u121 121)⟩,⟨Z926,(R u34 Z1922 34),(R Z3123 u128 128),(R Z4012 u121 121)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2205,Z3553,(R Z4097 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1288,Z2253,Z3633⟩,⟨Z495,Z1436,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3841⟩,⟨(R (R Z693 u6 6) u16 16),(R u98 Z1742 98),Z2859,(R Z3958 u121 121)⟩,⟨(R u18 Z974 18),(R u40 (R u8 Z2021 8) 40),(R u63 Z3273 63),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4133,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1334 82),Z2273,Z3690⟩,⟨Z522,(R u125 (R u93 Z1491 93) 125),Z2604,Z3876⟩,⟨Z819,Z1791,Z2965,(R Z3975 u79 79)⟩,⟨(R u93 Z1063 93),(R (R Z2111 u109 109) u121 121),Z3405,Z4065⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4149,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R (R Z1389 u95 95) u123 123),Z2337,Z3739⟩,⟨(R Z561 u79 79),(R u93 Z1534 93),(R Z2671 u36 36),Z3925⟩,⟨(R u82 Z902 82),Z1875,Z3091,Z3996⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2158 98),Z3495,Z4082⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4165 u121 121),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1410,(R u63 Z2385 63),Z3799⟩,⟨(R Z617 u68 68),(R u34 (R u1 Z1666 1) 34),Z2710,Z3941⟩,⟨Z937,(R u98 Z1948 98),Z3195,(R Z4016 u126 126)⟩,⟨Z1215,(R (R Z2221 u111 111) u123 123),Z3572,(R Z4101 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4106,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1231 u72 72),Z2227,Z3582⟩,⟨(R u65 Z446 65),Z1421,(R u63 Z2398 63),Z3816⟩,⟨Z631,(R u98 (R u65 Z1694 65) 98),Z2753,Z3947⟩,⟨Z952,(R (R Z1984 u7 7) u55 55),(R Z3201 u61 61),Z4022⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1303 18),Z2258,Z3642⟩,⟨(R Z510 u66 66),Z1441,(R (R Z2539 u117 117) u121 121),Z3859⟩,⟨Z721,Z1765,(R (R Z2907 u119 119) u128 128),(R Z3963 u79 79)⟩,⟨(R u82 Z1007 82),(R u40 (R Z2032 u36 36) 40),Z3319,Z4039⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4138 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1349,(R Z2297 u61 61),Z3716⟩,⟨Z531,Z1513,Z2630,Z3883⟩,⟨(R (R Z828 u72 72) u79 79),(R u98 Z1827 98),Z2972,(R (R Z3980 u79 79) u126 126)⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),Z3451,Z4070⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u79 79),Z4154,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,Z1395,Z2343,Z3760⟩,⟨Z575,(R (R Z1629 u16 16) u31 31),Z2681,(R Z3930 u109 109)⟩,⟨(R u82 Z910 82),(R (R Z1904 u109 109) u117 117),Z3111,Z4005⟩,⟨Z1158,Z2170,Z3524,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1251,Z2235,Z3615⟩,⟨Z455,Z1426,Z2435,Z3828⟩,⟨(R u93 Z650 93),(R u98 Z1731 98),Z2762,(R Z3951 u109 109)⟩,⟨Z963,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 Z3266 63),Z4026⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1322 82),Z2265,Z3661⟩,⟨Z515,Z1445,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R (R Z746 u7 7) u16 16),(R Z1770 u36 36),Z2920,(R Z3968 u79 79)⟩,⟨Z1023,Z2070,Z3327,Z4043⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4142,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3722⟩,⟨Z546,Z1520,(R (R Z2646 u119 119) u123 123),Z3891⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R (R Z3012 u121 121) u126 126),Z3984⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3463,(R Z4074 u117 117)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4158 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1400,Z2349,Z3784⟩,⟨Z598,Z1646,Z2692,Z3934⟩,⟨Z917,(R u34 Z1911 34),(R (R Z3120 u123 123) u128 128),Z4009⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2196 u59 59),Z3540,(R Z4094 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4114 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1267 93),(R Z2247 u36 36),Z3619⟩,⟨Z488,Z1430,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3835⟩,⟨Z677,(R u98 Z1737 98),Z2795,Z3955⟩,⟨Z970,(R u40 (R u8 Z2015 8) 40),(R u63 Z3270 63),Z4030⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R (R Z4130 u109 109) u121 121),(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,(R u82 Z1329 82),Z2269,Z3684⟩,⟨Z519,(R u125 (R u93 Z1482 93) 125),(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R (R Z750 u7 7) u31 31),Z1780,(R (R Z2934 u59 59) u61 61),(R Z3972 u79 79)⟩,⟨(R u93 Z1051 93),Z2083,Z3337,(R Z4047 u121 121)⟩⟩,⟨⟨⟨Z281,Z4146,Z281,Z281⟩,Z1375,Z2333,Z3735⟩,⟨Z558,(R u93 Z1528 93),Z2656,Z3921⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,Z3085,Z3993⟩,⟨Z1126,(R u98 Z2152 98),Z3488,(R Z4078 u126 126)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z4162 u121 121),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1404,(R (R Z2378 u109 109) u126 126),Z3791⟩,⟨(R Z613 u68 68),(R (R Z1656 u95 95) u128 128),Z2697,Z3938⟩,⟨Z934,(R u98 Z1936 98),Z3188,Z4013⟩,⟨Z1210,Z2211,Z3559,(R Z4098 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4118,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1290 18),Z2254,Z3635⟩,⟨Z497,Z1437,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3847⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 (R Z1745 u66 66) 98),(R u40 Z2871 40),Z3959⟩,⟨(R u18 Z985 18),(R u40 Z2025 40),(R u63 Z3274 63),Z4035⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4134,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1337,Z2275,Z3694⟩,⟨Z524,(R u125 (R u93 Z1492 93) 125),(R (R Z2615 u55 55) u59 59),Z3879⟩,⟨Z822,Z1792,Z2966,(R (R Z3976 u79 79) u117 117)⟩,⟨(R Z1072 u117 117),(R Z2112 u109 109),Z3432,Z4066⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4150,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R (R Z1390 u95 95) u123 123),Z2338,Z3741⟩,⟨(R Z563 u79 79),Z1538,(R Z2673 u36 36),Z3926⟩,⟨(R u82 Z903 82),Z1877,(R Z3092 u59 59),(R Z3997 u109 109)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u98 Z2160 98),Z3496,(R Z4083 u109 109)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z4166 u121 121) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1411,(R u63 Z2388 63),Z3800⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3942⟩,⟨Z940,(R u98 Z1950 98),Z3197,Z4017⟩,⟨Z1217,(R (R Z2222 u111 111) u123 123),Z3574,(R Z4102 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4107,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1234 u72 72),Z2229,Z3602⟩,⟨(R u65 Z447 65),Z1423,(R u63 Z2399 63),Z3823⟩,⟨Z633,(R u98 (R u65 Z1695 65) 98),Z2755,Z3948⟩,⟨Z960,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 Z3235 63),Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4123 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1306 18),Z2259,Z3644⟩,⟨(R Z511 u66 66),Z1442,(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨Z722,Z1766,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3964 u79 79)⟩,⟨(R u82 Z1009 82),Z2064,Z3321,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4139,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1355,(R Z2299 u61 61),Z3718⟩,⟨Z532,Z1515,(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2989,Z3981⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3452,Z4071⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u79 79),(R Z4155 u121 121),(R (R Z350 u72 72) u79 79),(R (R Z350 u72 72) u79 79)⟩,Z1397,Z2344,Z3762⟩,⟨(R Z588 u16 16),(R (R (R Z1630 u16 16) u24 24) u31 31),Z2682,Z3931⟩,⟨(R u82 Z912 82),Z1905,Z3117,Z4006⟩,⟨Z1161,(R Z2191 u59 59),Z3525,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4111 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1256 u29 29),Z2236,Z3616⟩,⟨Z460,Z1427,(R u40 Z2446 40),Z3829⟩,⟨(R u93 Z652 93),(R u98 Z1732 98),Z2767,Z3952⟩,⟨Z964,(R (R Z2010 u111 111) u119 119),(R u63 Z3267 63),Z4027⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4127 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1323 82),Z2266,Z3665⟩,⟨Z516,Z1446,(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R (R Z747 u16 16) u31 31),Z1777,Z2922,(R Z3969 u79 79)⟩,⟨Z1027,Z2076,Z3328,Z4044⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4143 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3724⟩,⟨Z547,(R Z1522 u29 29),Z2647,Z3918⟩,⟨(R u82 (R u65 Z859 65) 82),Z1854,(R (R Z3013 u121 121) u126 126),Z3987⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),Z3464,Z4075⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R Z4159 u117 117) u121 121),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1401,Z2368,Z3786⟩,⟨Z604,Z1649,Z2693,(R Z3935 u117 117)⟩,⟨Z922,(R u40 (R u34 Z1916 34) 40),(R Z3121 u123 123),Z4010⟩,⟨(R (R Z1179 u95 95) u119 119),Z2198,Z3542,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4115,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1273 93),Z2250,Z3620⟩,⟨Z489,Z1432,(R (R Z2483 u104 104) u111 111),Z3837⟩,⟨Z681,(R u98 Z1739 98),(R (R Z2801 u117 117) u126 126),(R Z3956 u117 117)⟩,⟨(R u18 Z972 18),(R u40 Z2019 40),(R u63 Z3271 63),(R Z4031 u121 121)⟩⟩,⟨⟨⟨Z194,(R Z4131 u109 109),Z194,Z194⟩,(R u82 Z1331 82),Z2270,Z3686⟩,⟨Z520,(R u125 (R u93 Z1483 93) 125),Z2594,Z3874⟩,⟨Z815,Z1789,(R (R Z2935 u59 59) u61 61),(R Z3973 u79 79)⟩,⟨Z1052,Z2086,Z3339,Z4048⟩⟩,⟨⟨⟨Z282,(R Z4147 u121 121),Z282,Z282⟩,Z1381,Z2335,Z3737⟩,⟨(R Z559 u79 79),(R u93 Z1529 93),Z2665,Z3922⟩,⟨(R u18 (R Z900 u2 2) 18),Z1872,Z3086,Z3994⟩,⟨Z1129,(R u98 Z2154 98),Z3489,Z4080⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1406,(R (R Z2379 u109 109) u126 126),Z3793⟩,⟨(R Z615 u68 68),(R (R Z1657 u95 95) u128 128),Z2699,(R Z3939 u126 126)⟩,⟨Z935,(R u98 Z1937 98),Z3193,Z4014⟩,⟨Z1212,(R (R Z2217 u111 111) u123 123),Z3560,Z4099⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4119 u117 117),Z88,Z88⟩,(R u18 Z1293 18),Z2255,Z3637⟩,⟨Z498,Z1438,(R (R Z2487 u104 104) u128 128),Z3848⟩,⟨Z716,Z1746,(R (R Z2881 u24 24) u55 55),(R Z3960 u126 126)⟩,⟨(R u82 Z997 82),(R u40 (R u8 Z2026 8) 40),Z3290,Z4036⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4135,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1341,Z2283,Z3697⟩,⟨Z525,(R u125 (R u93 Z1493 93) 125),(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨(R (R Z824 u72 72) u79 79),Z1794,Z2968,(R Z3977 u79 79)⟩,⟨Z1076,(R (R Z2115 u109 109) u121 121),Z3434,Z4067⟩⟩,⟨⟨⟨Z342,(R Z4151 u126 126),Z342,Z342⟩,(R (R Z1392 u95 95) u123 123),Z2339,Z3756⟩,⟨(R Z564 u79 79),Z1540,Z2678,Z3927⟩,⟨(R u82 Z906 82),Z1882,(R Z3093 u59 59),(R Z3998 u109 109)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u98 Z2161 98),Z3505,(R Z4084 u109 109)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4167 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1412,(R u63 Z2392 63),Z3801⟩,⟨Z619,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3943⟩,⟨Z948,(R Z1955 u104 104),(R Z3198 u61 61),Z4019⟩,⟨Z1223,Z2223,Z3575,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4108,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1235,Z2230,Z3613⟩,⟨(R u65 Z450 65),Z1424,(R u63 Z2401 63),Z3826⟩,⟨(R Z639 u29 29),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2757,Z3949⟩,⟨Z961,(R (R Z2006 u104 104) u111 111),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4124 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1316 82),Z2261,Z3649⟩,⟨Z512,Z1443,(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z723,(R Z1768 u36 36),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3966 u79 79)⟩,⟨(R u82 Z1011 82),Z2065,Z3323,Z4041⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4140 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1363 u31 31) u59 59),(R Z2300 u61 61),Z3719⟩,⟨Z541,Z1516,(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2991,Z3982⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3460,Z4072⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u79 79),Z4156,(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,Z1398,Z2345,Z3763⟩,⟨Z594,(R (R (R Z1631 u16 16) u24 24) u31 31),Z2690,Z3932⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1906 34) 40),(R (R Z3118 u123 123) u128 128),(R Z4007 u117 117)⟩,⟨Z1167,(R Z2193 u59 59),Z3538,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1262 93),Z2239,Z3617⟩,⟨Z472,Z1428,(R Z2458 u16 16),Z3830⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1735 98),Z2768,Z3953⟩,⟨Z966,(R u40 Z2013 40),(R u63 Z3268 63),Z4028⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4128 u109 109) u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1325 82),Z2267,Z3668⟩,⟨Z517,(R u93 Z1478 93),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),Z1778,Z2932,(R Z3970 u79 79)⟩,⟨Z1039,Z2077,Z3333,(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4144 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1369,Z2331,Z3726⟩,⟨Z548,(R Z1525 u29 29),Z2652,(R Z3919 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1860,(R (R Z3016 u121 121) u126 126),Z3988⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3465,(R Z4076 u121 121)⟩⟩,⟨⟨⟨(R u1 Z421 1),(R Z4160 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1402,Z2370,Z3787⟩,⟨Z610,(R (R Z1654 u95 95) u128 128),Z2694,Z3936⟩,⟨Z924,(R u40 (R u34 Z1917 34) 40),(R (R Z3122 u123 123) u128 128),(R Z4011 u121 121)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2200,Z3543,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1285 u121 121),Z2252,Z3632⟩,⟨Z491,Z1433,(R (R Z2484 u111 111) u128 128),Z3840⟩,⟨(R (R Z692 u6 6) u16 16),(R u98 Z1740 98),(R (R Z2804 u117 117) u126 126),Z3957⟩,⟨(R u18 (R u4 Z973 4) 18),(R u40 (R u8 Z2020 8) 40),(R u63 Z3272 63),Z4032⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4132 u109 109) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1332 82),Z2271,Z3689⟩,⟨Z521,(R u93 Z1490 93),Z2597,Z3875⟩,⟨Z816,Z1790,(R (R Z2938 u59 59) u61 61),(R Z3974 u79 79)⟩,⟨(R u93 Z1057 93),Z2094,Z3341,(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z293,(R Z4148 u121 121),Z293,Z293⟩,(R Z1388 u95 95),Z2336,Z3738⟩,⟨(R Z560 u79 79),(R u93 Z1532 93),(R Z2670 u36 36),Z3923⟩,⟨(R u82 Z901 82),Z1874,Z3087,Z3995⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R u98 Z2157 98),Z3493,Z4081⟩⟩,⟨⟨⟨Z429,(R Z4164 u126 126),Z429,Z429⟩,Z1407,(R (R Z2380 u109 109) u126 126),Z3794⟩,⟨(R Z616 u68 68),(R u34 (R u1 Z1663 1) 34),Z2706,(R Z3940 u79 79)⟩,⟨Z936,(R u98 Z1938 98),Z3194,(R Z4015 u126 126)⟩,⟨Z1213,(R (R Z2219 u111 111) u123 123),Z3561,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1297 18),Z2256,Z3639⟩,⟨(R Z507 u66 66),Z1439,Z2488,Z3854⟩,⟨Z718,Z1763,Z2898,(R Z3961 u79 79)⟩,⟨(R u82 Z998 82),(R u40 (R u8 Z2027 8) 40),Z3317,Z4037⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4136 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1343,Z2285,Z3704⟩,⟨Z529,(R (R u93 Z1494 93) u95 95),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨(R (R Z825 u72 72) u79 79),Z1795,Z2969,(R (R Z3978 u79 79) u121 121)⟩,⟨(R u18 Z1081 18),(R (R Z2116 u109 109) u121 121),Z3439,Z4068⟩⟩,⟨⟨⟨Z345,(R Z4152 u126 126),Z345,Z345⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3758⟩,⟨Z565,Z1606,Z2679,Z3928⟩,⟨(R u82 Z907 82),(R (R Z1899 u109 109) u117 117),(R Z3094 u59 59),Z3999⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2163 98),Z3517,Z4085⟩⟩,⟨⟨(R u65 Z441 65),Z1413,(R u63 Z2394 63),Z3803⟩,⟨Z620,(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u55 55) u61 61),Z3944⟩,⟨Z950,Z1958,(R Z3199 u61 61),Z4020⟩,⟨Z1226,Z2224,Z3577,(R Z4104 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
