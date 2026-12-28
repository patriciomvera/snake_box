import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133605361361107) (lf 3211631) (lf 9518817198302440800262)) (node (lf 368681) (lf 68725987057741) (lf 12215148598) (lf 368681)) (node (lf 1089973376486105250) (lf 876623) (lf 126456722931776) (lf 1089973376486105250)) (node (lf 1597507) (lf 3359007) (lf 136355548954736) (lf 1597507))) (node (node (lf 30238247673863) (lf 1761367) (lf 3219847) (lf 30238247673863)) (node (lf 127005875364007) (lf 8634112179769926238370) (lf 15435874339) (lf 127005875364007)) (node (lf 101167352037526) (lf 1666395641519816754) (lf 16913031292) (lf 101167352037526)) (node (lf 1630279) (lf 3506487) (lf 1630279) (lf 1630279))) (node (node (lf 32437673631771) (lf 53332287348761) (lf 138548666662936) (lf 32437673631771)) (node (lf 129205167055019) (lf 127558852821190) (lf 136351119769646) (lf 129205167055019)) (node (lf 33539064422427) (lf 1693419988130267192) (lf 138552827412566) (lf 33539064422427)) (node (lf 981897982156300482) (lf 3227973) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 19193389078) (lf 1558296054712582170) (lf 100066161770526) (lf 19193389078)) (node (lf 96218744414351) (lf 129758144512202) (lf 117660227125306) (lf 96218744414351)) (node (lf 68723570860077) (lf 2040049) (lf 15704342629) (lf 68723570860077)) (node (lf 113813011087502) (lf 3244381) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 4765048839) (lf 1089990970819895490) (lf 3424627) (lf 4765048839)) (node (lf 1417379) (lf 123709890977997) (lf 12886237248) (lf 1417379)) (node (lf 16443154611) (lf 647215) (lf 138551351017536) (lf 16443154611)) (node (lf 811075) (lf 3522847) (lf 811075) (lf 811075))) (node (node (lf 47830836371463) (lf 1540279456911474710) (lf 3539325) (lf 47830836371463)) (node (lf 7046897705) (lf 860261) (lf 16107462768) (lf 7046897705)) (node (lf 66524279136309) (lf 134156727894194) (lf 128656685744206) (lf 66524279136309)) (node (lf 127008023060679) (lf 3440955) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 50029859659787) (lf 123709622509781) (lf 102265050841116) (lf 50029859659787)) (node (lf 1053944579064422562) (lf 127008761233574) (lf 113261912113206) (lf 1053944579064422562)) (node (lf 1414163272302936090) (lf 2072701) (lf 128657491050586) (lf 1414163272302936090)) (node (lf 6241755211) (lf 3211591) (lf 6241755211) (lf 6241755211))) (node (node (lf 87421510402190) (lf 120960977617050) (lf 113260301500446) (lf 87421510402190)) (node (lf 96218677297294) (lf 1941613) (lf 126456320278586) (lf 96218677297294)) (node (lf 68723839311901) (lf 1974465) (lf 16912449637) (lf 68723839311901)) (node (lf 6510207053) (lf 3440993) (lf 6510207053) (lf 6510207053)))) (node (node (node (lf 113811198828687) (lf 6241853525) (lf 3252619) (lf 113811198828687)) (node (lf 1482925) (lf 139103053766861) (lf 13825064995) (lf 1482925)) (node (lf 30239992635415) (lf 925801) (lf 15033983072) (lf 30239992635415)) (node (lf 1859779) (lf 3309863) (lf 1859779) (lf 1859779))) (node (node (lf 118208171548823) (lf 118761685926086) (lf 113259898847256) (lf 118208171548823)) (node (lf 15637881001) (lf 1908965) (lf 16912769148) (lf 15637881001)) (node (lf 66524279136281) (lf 68727597867123) (lf 138552290541646) (lf 66524279136281)) (node (lf 15638012103) (lf 3375425) (lf 15638012103) (lf 15638012103))) (node (node (lf 120409073885339) (lf 123709622509721) (lf 119857237147676) (lf 120409073885339)) (node (lf 11879686315) (lf 136905372803303) (lf 126456051843126) (lf 11879686315)) (node (lf 103366643826858) (lf 1711436585662906428) (lf 15033213024) (lf 103366643826858)) (node (lf 7315628109) (lf 3162451) (lf 7315628109) (lf 7315628109))) (node (node (lf 1335331) (lf 53332555817045) (lf 10604027934) (lf 1335331)) (node (lf 1466419) (lf 139104127639757) (lf 136351925076026) (lf 1466419)) (node (lf 1581121) (lf 3187075) (lf 133056342933606) (lf 1581121)) (node (lf 794701) (lf 3162467) (lf 794701) (lf 794701)))) (node (node (node (lf 5570224147) (lf 14832804051) (lf 3449251) (lf 5570224147)) (node (lf 30239724199943) (lf 193520556802136) (lf 14631067738) (lf 30239724199943)) (node (lf 1396146124410372118) (lf 132506990739632) (lf 15705071722) (lf 1396146124410372118)) (node (lf 1745091) (lf 3359023) (lf 1745091) (lf 1745091))) (node (node (lf 117659959230615) (lf 118211594469526) (lf 126454038577176) (lf 117659959230615)) (node (lf 90068884532266470469812234) (lf 7047274595) (lf 123156980039726) (lf 90068884532266470469812234)) (node (lf 136902151184567) (lf 9298276040562678857908) (lf 126458199326806) (lf 136902151184567)) (node (lf 120410416455883) (lf 3522881) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 157232243359766) (lf 9150593986187708924056) (lf 136349911810076) (lf 157232243359766)) (node (lf 15906250925) (lf 1925227) (lf 138550679928886) (lf 15906250925)) (node (lf 1548349) (lf 2072825) (lf 136354475212896) (lf 1548349)) (node (lf 647243) (lf 3359067) (lf 647243) (lf 647243))) (node (node (lf 1368227) (lf 68725718605909) (lf 136350046027806) (lf 1368227)) (node (lf 133603213615283) (lf 925799) (lf 117660629778496) (lf 133603213615283)) (node (lf 21475369020) (lf 3350935) (lf 133056611369066) (lf 21475369020)) (node (lf 63228026216531) (lf 3342697) (lf 63228026216531) (lf 63228026216531))))) (node (node (node (node (lf 1589410) (lf 133605361377491) (lf 3309935) (lf 1589410)) (node (lf 434217) (lf 68725987057693) (lf 12482723875) (lf 434217)) (node (lf 7852171315) (lf 876591) (lf 128655746220096) (lf 7852171315)) (node (lf 581699) (lf 3408159) (lf 138554572243056) (lf 581699))) (node (node (lf 47832447000599) (lf 48934106587159) (lf 3375485) (lf 47832447000599)) (node (lf 819750800968704162) (lf 8929260084949279064226) (lf 15436374118) (lf 819750800968704162)) (node (lf 100617260679318) (lf 1666395641519685682) (lf 119860592590926) (lf 100617260679318)) (node (lf 12027736546106338197510) (lf 3522871) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 32437673615379) (lf 66526426882073) (lf 86871887822876) (lf 32437673615379)) (node (lf 837765199746654370) (lf 127558852821158) (lf 102266795671606) (lf 837765199746654370)) (node (lf 32439015923739) (lf 1693419988130136120) (lf 123159932829786) (lf 32439015923739)) (node (lf 1053955576194228418) (lf 3293509) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 87971601793174) (lf 1558295504352788506) (lf 102265185058846) (lf 87971601793174)) (node (lf 96768768688294) (lf 129758144512170) (lf 119859250413626) (lf 96768768688294)) (node (lf 68723570860061) (lf 2040033) (lf 16107044965) (lf 68723570860061)) (node (lf 13893189774) (lf 3318163) (lf 13893189774) (lf 13893189774)))) (node (node (node (lf 2885902347) (lf 1089990970954113218) (lf 3506547) (lf 2885902347)) (node (lf 1482915) (lf 123709890977949) (lf 1597475) (lf 1482915)) (node (lf 16443187381) (lf 13503521123394619293742) (lf 13826023502) (lf 16443187381)) (node (lf 1630403) (lf 3178789) (lf 1630403) (lf 1630403))) (node (node (lf 47832447049751) (lf 1540279456911376406) (lf 3383707) (lf 47832447049751)) (node (lf 11879653543) (lf 893029) (lf 16241680498) (lf 11879653543)) (node (lf 35737953558553) (lf 134156727763122) (lf 131955220676686) (lf 35737953558553)) (node (lf 127008023109831) (lf 3506491) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 50031738740763) (lf 136903762043093) (lf 105563585773596) (lf 50031738740763)) (node (lf 4094009387) (lf 1908841) (lf 117659958689846) (lf 4094009387)) (node (lf 1414162721943142426) (lf 68727329235005) (lf 131956025983066) (lf 1414162721943142426)) (node (lf 7315497035) (lf 3342663) (lf 7315497035) (lf 7315497035))) (node (node (lf 88521357631641) (lf 120960977551514) (lf 117658348077086) (lf 88521357631641)) (node (lf 132503030849709) (lf 110016382146554406048989228) (lf 128655343566906) (lf 132503030849709)) (node (lf 68723570745373) (lf 1843393) (lf 16913309820) (lf 68723570745373)) (node (lf 7584096335) (lf 3490145) (lf 7584096335) (lf 7584096335)))) (node (node (node (lf 11678236815) (lf 7852466261) (lf 3375481) (lf 11678236815)) (node (lf 1026919682631073954) (lf 121510733389981) (lf 13825761358) (lf 1026919682631073954)) (node (lf 1396146674501828646) (lf 16175177961) (lf 1876163) (lf 1396146674501828646)) (node (lf 1459221260487196738) (lf 3244331) (lf 1459221260487196738) (lf 1459221260487196738))) (node (node (lf 118209782161559) (lf 118761685926038) (lf 117657945423896) (lf 118209782161559)) (node (lf 1400875) (lf 1941733) (lf 105564793733166) (lf 1400875)) (node (lf 66524816023577) (lf 112434676543674628493180980) (lf 119861129461846) (lf 66524816023577)) (node (lf 15638143177) (lf 3408193) (lf 15638143177) (lf 15638143177))) (node (node (lf 120409073901723) (lf 136903762043081) (lf 123155772080156) (lf 120409073901723)) (node (lf 12684992683) (lf 132506789404841) (lf 128655075131446) (lf 12684992683)) (node (lf 103366643826842) (lf 1711436585126035516) (lf 126458870415456) (lf 103366643826842)) (node (lf 14832738507) (lf 3359063) (lf 14832738507) (lf 14832738507))) (node (node (lf 319523) (lf 53332555817037) (lf 126454441230366) (lf 319523)) (node (lf 63225610018867) (lf 132507057627309) (lf 138550948364346) (lf 63225610018867)) (node (lf 175926223011896) (lf 3195139) (lf 136354877866086) (lf 175926223011896)) (node (lf 925793) (lf 3309923) (lf 925793) (lf 925793)))) (node (node (node (lf 5570256915) (lf 16443416787) (lf 3506553) (lf 5570256915)) (node (lf 88859811084653856798556166) (lf 1859683) (lf 15033172003) (lf 88859811084653856798556166)) (node (lf 101717107957911) (lf 1990771) (lf 16107724912) (lf 101717107957911)) (node (lf 1679561) (lf 3359031) (lf 1679561) (lf 1679561))) (node (node (lf 117659959279767) (lf 1777753) (lf 128653061865496) (lf 117659959279767)) (node (lf 102816082665643) (lf 57731273482279) (lf 126455514972206) (lf 102816082665643)) (node (lf 9150449853405299277976) (lf 2039929) (lf 128657222615126) (lf 9150449853405299277976)) (node (lf 129206509478091) (lf 3547567) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 157232243359766) (lf 1794139) (lf 138548935098396) (lf 157232243359766)) (node (lf 1433647) (lf 7315742795) (lf 105565599039546) (lf 1433647)) (node (lf 35738222026781) (lf 2072817) (lf 138553498501216) (lf 35738222026781)) (node (lf 647239) (lf 3391835) (lf 647239) (lf 647239))) (node (node (lf 1400995) (lf 68725718605901) (lf 138549069316126) (lf 1400995)) (node (lf 133603213631667) (lf 925775) (lf 119859653066816) (lf 133603213631667)) (node (lf 21475369016) (lf 3449251) (lf 136355146301546) (lf 21475369016)) (node (lf 102158438020455122562727954) (lf 3309933) (lf 102158438020455122562727954) (lf 102158438020455122562727954))))) (node (node (node (node (lf 2617434119) (lf 981902380739748034) (lf 3359091) (lf 2617434119)) (node (lf 10773348927599370633250) (lf 105180088500219139439820828) (lf 12483584058) (lf 10773348927599370633250)) (node (lf 12416622771) (lf 843855) (lf 131954281152576) (lf 12416622771)) (node (lf 614467) (lf 3440927) (lf 138555109113976) (lf 614467))) (node (node (lf 30238650327059) (lf 1540279456911474758) (lf 3391869) (lf 30238650327059)) (node (lf 1035927981128999074) (lf 8929278099347788546210) (lf 15704342563) (lf 1035927981128999074)) (node (lf 1515577) (lf 1666395090623021106) (lf 123159127523406) (lf 1515577)) (node (lf 118211393167559) (lf 3359035) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 50029859659795) (lf 66526963769429) (lf 10940022812) (lf 50029859659795)) (node (lf 1053937981860438178) (lf 1044962122311188646) (lf 105565330604086) (lf 1053937981860438178)) (node (lf 1414163272303001642) (lf 1693419987324829752) (lf 14630559834) (lf 1414163272303001642)) (node (lf 1053962173263995074) (lf 3342661) (lf 1053962173263995074) (lf 1053962173263995074))) (node (node (lf 87971601793166) (lf 120410684874907) (lf 105563719991326) (lf 87971601793166)) (node (lf 96768768688270) (lf 129758144315562) (lf 123157785346106) (lf 96768768688270)) (node (lf 68723839311925) (lf 2040001) (lf 16241279077) (lf 68723839311925)) (node (lf 13893157006) (lf 3375457) (lf 13893157006) (lf 13893157006)))) (node (node (node (lf 5033385995) (lf 1744981) (lf 3539315) (lf 5033385995)) (node (lf 1417385) (lf 139103053766869) (lf 1335363) (lf 1417385)) (node (lf 16443220149) (lf 1974385) (lf 14362894422) (lf 16443220149)) (node (lf 1663171) (lf 3227941) (lf 1663171) (lf 1663171))) (node (node (lf 47832446984199) (lf 1540278906820018198) (lf 10939990040) (lf 47832446984199)) (node (lf 15637749927) (lf 958565) (lf 16644333688) (lf 15637749927)) (node (lf 66524816023607) (lf 133605831098546) (lf 133054732320846) (lf 66524816023607)) (node (lf 963883583378350274) (lf 3522875) (lf 963883583378350274) (lf 963883583378350274))) (node (node (lf 102815008792731) (lf 119311441764505) (lf 13087506460) (lf 102815008792731)) (node (lf 7315234859) (lf 66527500754985) (lf 119858981978166) (lf 7315234859)) (node (lf 103916399648923) (lf 1711436585663037532) (lf 136354072559706) (lf 103916399648923)) (node (lf 761933) (lf 3162443) (lf 761933) (lf 761933))) (node (node (lf 123705863954585) (lf 120410617757850) (lf 119857371365406) (lf 123705863954585)) (node (lf 132503030849705) (lf 139104396091627) (lf 131953878499386) (lf 132503030849705)) (node (lf 103916399599773) (lf 1135043461647171776) (lf 128658296356966) (lf 103916399599773)) (node (lf 794703) (lf 3514795) (lf 794703) (lf 794703)))) (node (node (node (lf 13825720463) (lf 7852499029) (lf 3408249) (lf 13825720463)) (node (lf 1368103) (lf 139103053766813) (lf 14362632278) (lf 1368103)) (node (lf 1396146674501828630) (lf 16175177905) (lf 15435874371) (lf 1396146674501828630)) (node (lf 1646787) (lf 3309867) (lf 1646787) (lf 1646787))) (node (node (lf 118209782210711) (lf 972895731106496662) (lf 119856968712216) (lf 118209782210711)) (node (lf 58827831894059) (lf 2007269) (lf 13087653934) (lf 58827831894059)) (node (lf 106115288719541) (lf 139104933028083) (lf 123159664394326) (lf 106115288719541)) (node (lf 1663051) (lf 3440961) (lf 1663051) (lf 1663051))) (node (node (lf 102265185861787) (lf 119311441666201) (lf 126454307012636) (lf 102265185861787)) (node (lf 15906218155) (lf 9150634525732254580904) (lf 131953610063926) (lf 15906218155)) (node (lf 103366643761306) (lf 16980549869) (lf 128657893703776) (lf 103366643761306)) (node (lf 15906480331) (lf 3424599) (lf 15906480331) (lf 15906480331))) (node (node (lf 352291) (lf 68725987057755) (lf 128653464518686) (lf 352291)) (node (lf 63225878470707) (lf 9298240007367613317292) (lf 13087801408) (lf 63225878470707)) (node (lf 175926223011896) (lf 3293443) (lf 138553901154406) (lf 175926223011896)) (node (lf 1728595) (lf 3211625) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1237015) (lf 14832836821) (lf 3539321) (lf 1237015)) (node (lf 100617059377319) (lf 106993846205060452603936802) (lf 15033720928) (lf 100617059377319)) (node (lf 101167352135846) (lf 64329148424243) (lf 16241942642) (lf 101167352135846)) (node (lf 1745101) (lf 3408183) (lf 1745101) (lf 1745101))) (node (node (lf 1253401) (lf 53332287348821) (lf 131951596797976) (lf 1253401)) (node (lf 129204361732267) (lf 7047274535) (lf 128654538260526) (lf 129204361732267)) (node (lf 1531963) (lf 66528305946681) (lf 131955757547606) (lf 1531963)) (node (lf 129207314784459) (lf 3178821) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 157232243359766) (lf 1558296054712647754) (lf 10603487262) (lf 157232243359766)) (node (lf 3154468903) (lf 7315742763) (lf 13087752250) (lf 3154468903)) (node (lf 68723839311931) (lf 2072801) (lf 15435874405) (lf 68723839311931)) (node (lf 113813078204559) (lf 3490139) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 1466531) (lf 68725718605853) (lf 11678277678) (lf 1466531)) (node (lf 837769598330101922) (lf 925743) (lf 123158187999296) (lf 837769598330101922)) (node (lf 175926223011896) (lf 3514795) (lf 138554169589866) (lf 175926223011896)) (node (lf 120410953392339) (lf 3342701) (lf 120410953392339) (lf 120410953392339))))) (node (node (node (node (lf 4764917767) (lf 1089988771796639938) (lf 3391859) (lf 4764917767)) (node (lf 1384611) (lf 123709890978005) (lf 12885426211) (lf 1384611)) (node (lf 12685058227) (lf 843823) (lf 136352327729216) (lf 12685058227)) (node (lf 680003) (lf 3490079) (lf 680003) (lf 680003))) (node (node (lf 30238650327047) (lf 12617969311018801217558) (lf 3416479) (lf 30238650327047)) (node (lf 3825541159) (lf 827491) (lf 15704809578) (lf 3825541159)) (node (lf 35737953558581) (lf 134156727894226) (lf 126457662455886) (lf 35737953558581)) (node (lf 127007486189767) (lf 3391803) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 32437673615371) (lf 66526963769369) (lf 100066027552796) (lf 32437673615371)) (node (lf 1053944578930204834) (lf 127558852591782) (lf 13087719478) (lf 1053944578930204834)) (node (lf 1414163272303001626) (lf 16712114361) (lf 126458467762266) (lf 1414163272303001626)) (node (lf 630859) (lf 3162439) (lf 630859) (lf 630859))) (node (node (lf 87971601760398) (lf 120960977617098) (lf 13087522846) (lf 87971601760398)) (node (lf 96768768655502) (lf 129207784521898) (lf 12483076154) (lf 96768768655502)) (node (lf 68723839311917) (lf 1974497) (lf 16643981413) (lf 68723839311917)) (node (lf 113813011087502) (lf 3408225) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 5033517067) (lf 6241820755) (lf 3309941) (lf 5033517067)) (node (lf 1482921) (lf 121510733455517) (lf 1597603) (lf 1482921)) (node (lf 1499191) (lf 7584194665) (lf 14631329882) (lf 1499191)) (node (lf 1728707) (lf 3326245) (lf 1728707) (lf 1728707))) (node (node (lf 100615985504407) (lf 118211661586583) (lf 13087473688) (lf 100615985504407)) (node (lf 12416589993) (lf 1876195) (lf 16912449571) (lf 12416589993)) (node (lf 66524279136297) (lf 2007157) (lf 136353267253326) (lf 66524279136297)) (node (lf 14564270279) (lf 3350935) (lf 14564270279) (lf 14564270279))) (node (node (lf 120407194837147) (lf 123709622509769) (lf 113260167282716) (lf 120407194837147)) (node (lf 7315365933) (lf 13282160193960349040680) (lf 123157516910646) (lf 7315365933)) (node (lf 103916399583387) (lf 1711436585663037500) (lf 138553095848026) (lf 103916399583387)) (node (lf 893005) (lf 3342667) (lf 893005) (lf 893005))) (node (node (lf 123708011454623) (lf 1810525) (lf 123155906297886) (lf 123708011454623)) (node (lf 132504104607919) (lf 132507057873101) (lf 133053390143546) (lf 132504104607919)) (node (lf 9298023808193998979228) (lf 3162371) (lf 131956831289446) (lf 9298023808193998979228)) (node (lf 925775) (lf 3539297) (lf 925775) (lf 925775)))) (node (node (node (lf 1812127763) (lf 14564368595) (lf 3424633) (lf 1812127763)) (node (lf 30239724216359) (lf 1843297) (lf 14630469667) (lf 30239724216359)) (node (lf 1396146674501730326) (lf 16175145137) (lf 15436636262) (lf 1396146674501730326)) (node (lf 1679555) (lf 3326251) (lf 1679555) (lf 1679555))) (node (node (lf 117658348617879) (lf 118761685827734) (lf 123155503644696) (lf 117658348617879)) (node (lf 90068884478223274941366282) (lf 1892455) (lf 119858445107246) (lf 90068884478223274941366282)) (node (lf 106115288719529) (lf 139104664576213) (lf 14362124374) (lf 106115288719529)) (node (lf 99740291179273090748661770) (lf 3506497) (lf 99740291179273090748661770) (lf 99740291179273090748661770))) (node (node (lf 1302559) (lf 136903762043033) (lf 131951865233436) (lf 1302559)) (node (lf 12685025453) (lf 9150666052578913616040) (lf 136351656640566) (lf 12685025453)) (node (lf 102816283967642) (lf 16980549821) (lf 131956428636256) (lf 102816283967642)) (node (lf 1695823) (lf 3539287) (lf 1695823) (lf 1695823))) (node (node (lf 811043) (lf 53332555816989) (lf 131951999451166) (lf 811043)) (node (lf 102816619602099) (lf 925803) (lf 113262583201856) (lf 102816619602099)) (node (lf 175926223011896) (lf 3326211) (lf 131957099724906) (lf 175926223011896)) (node (lf 63227757764691) (lf 3309929) (lf 63227757764691) (lf 63227757764691)))) (node (node (node (lf 30238650343447) (lf 16443449557) (lf 3187075) (lf 30238650343447)) (node (lf 127005875314855) (lf 133606435250403) (lf 1876131) (lf 127005875314855)) (node (lf 101167352135830) (lf 1666395641519816786) (lf 16644595832) (lf 101167352135830)) (node (lf 1026937276964864194) (lf 3424567) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 1269787) (lf 66526963769431) (lf 136349643374616) (lf 1269787)) (node (lf 129205167038635) (lf 6913024071) (lf 131953073193006) (lf 129205167038635)) (node (lf 33539064487963) (lf 1693419988130267224) (lf 136353804124246) (lf 33539064487963)) (node (lf 129207314800843) (lf 3195205) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 19193389082) (lf 1558296054712647706) (lf 10940039198) (lf 19193389082)) (node (lf 166029410254886) (lf 59930565173323) (lf 113262180548666) (lf 166029410254886)) (node (lf 68723570860085) (lf 2072769) (lf 15436914790) (lf 68723570860085)) (node (lf 13893189830) (lf 3539291) (lf 13893189830) (lf 13893189830))) (node (node (lf 1859747) (lf 68725987057749) (lf 12214255651) (lf 1859747)) (node (lf 1089971177462849698) (lf 876647) (lf 12885729344) (lf 1089971177462849698)) (node (lf 12953526449) (lf 3547567) (lf 133057014022256) (lf 12953526449)) (node (lf 133605092925651) (lf 3162479) (lf 133605092925651) (lf 133605092925651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x149a2c3c2030461 0x12ea2c4c2f905f6 0x12fa25dc56f05fa 0x12ee25d82f9060e) (w 0xec41c0c42b0701 0x10e22c6c05d0b17 0x10ac1d8458f848e 0x164e2c581788b23)) (q (w 0xee22cac04b00b9 0x165e0bd83b986fe 0x163e2b9858f0aa5 0xe1c0bd837d076d) (w 0x166e20c84168b33 0x12c272459d876a 0x168614f82c08b3f 0x67a2d1c2f90aa5))) (q (q (w 0x10ac1cc425584aa 0x105c20c83e88733 0x169e1c083e48b4b 0x10ac20945a980c2) (w 0xe9621583a48b57 0x105c1bd83b502f5 0xed22d7c3430b5b 0x168c2ab45b18832)) (q (w 0x1ec03f82e28b47 0xe6a2d9c3550006 0x6fc13345ab8b56 0x6340c882e08b6b) (w 0x77a2d9c3550b66 0x2b416b45b78356 0xd740f985548b73 0x16ce1ad85b30aee)))) (q (q (q (w 0xe222ddc1f30aed 0x16f602f838986fe 0x15622dfc0c101d1 0x7cc2a545c183e6) (w 0x171601585948b87 0x13942e3c1f309d9 0x47e00e811e8b93 0x15ba2e5c04b00bd)) (q (w 0xa2e6c2f705fe 0x4b408945cf80fa 0x174e0ae81748ba3 0x3f22eac10b0671) (w 0xe941d845d7820a 0x5740bb81450bb3 0xf8420883c08bb7 0xb0a142c2850326))) (q (q (w 0xbb417043c18142 0x5e42c5806087c3 0x109421383e68bbb 0x19600880648bbf) (w 0x125628684950005 0xedc1f5c3ed07d5 0xdee1bd839e8a1b 0xe7e21284270765)) (q (w 0xf941ecc42b07b1 0xe9e21383a68bc3 0x121400145e38706 0x1264001448589ba) (w 0x148400144998a1e 0x122400145e58962 0x1444001448989ea 0xde41e2449d893a))))) (q (q (q (q (w 0x9522f3c38f0326 0x127c0014255849a 0x6340c78266893f 0xe6e215839a8bd3) (w 0xec22f5c59d0685 0x3c40a345ed8736 0x45c1be83a08bdf 0x10641ea45f1870e)) (q (w 0x8ac2f9c38507ab 0x17de21583d28beb 0xa2fcc37b0709 0x48a240c4c70902) (w 0xa440cf45fb8142 0x132c11f84d68523 0x109c21244cb899e 0xdf61be83868bfb))) (q (q (w 0x15621c3c59107a5 0xf4e26784fd025a 0x64a2c8c01101c9 0x12c404945ff877a) (w 0xbec23444b18ad6 0xbec27b456b88ee 0x2141bc838e8c03 0xe3e286817886f3)) (q (w 0x180e03c807d0245 0x18160c5818f0471 0xca2303c01100d1 0x109c1ed4335866a) (w 0x182e2fc80588c13 0x162306c1ab03c9 0x4c0f240598712 0x145c17c851a8c1f)))) (q (q (q (w 0x11dc17b84748c23 0x185605082c68c27 0x11a230bc0a101d1 0x11d230cc473060a) (w 0x116a30dc4690602 0x13da30ec15d02b6 0x12ce259861f8612 0x18860c581910591)) (q (w 0xa311c59900c1 0xa23ec47d096a 0xa25ac6050c06 0xc9a249c50b0926) (w 0xc62301c2af056a 0xbe42bb42f385e6 0xc0c25f431985fe 0xbdc25e46258aee))) (q (q (w 0x155225ec62505fa 0x189e25c86258606 0x114c2ad827d0a85 0xea420c840884fb) (w 0x101621584048753 0x1ac03144098762 0x6340ef40638062 0xe7c0bb44198316)) (q (w 0x1052314c3510857 0x17640a3462b8bfa 0x107c1b7462d82ee 0x18c616583408c5f) (w 0x101a319c33108f1 0x10142094407884e 0x15ec09685028c6b 0x18ce319847a8c6f)))))) (q (q (q (q (q (w 0xdbe1b8836f0001 0x31a1b8c3310645 0x5740bc40c781a2 0x13c405a84c08c73) (w 0xdfe1bf83ac816b 0xa8e03f82af0545 0x155a1d6c3a50845 0x4b40bd44c183de)) (q (w 0x18f60f9852a8c77 0x1192176c2ed05c5 0xa34148463f825a 0x1492148c267051b) (w 0x6940ef46418c7a 0x182e30581148c87 0x392322c131003e 0x51a06bc0d301ae))) (q (q (w 0x16c40bb464781ea 0x6340c7826c8b63 0xf4620f83d08c93 0x14c21e6c41f0799) (w 0x147c001464b8662 0x193e008847c8c9b 0xb12328c1bf04d9 0x25408b42c58596)) (q (w 0x19560d282368ca7 0x79a32bc20304d9 0xa240cf46598356 0x19760b1844a8cb7) (w 0x78a32fc21d033d 0x6bc11946618022 0x924127819e8cc7 0x1996143865a8493)))) (q (q (q (w 0x79a333c32f0681 0x10b400141e78022 0x18bc1de442d885e 0xa1dec1930002) (w 0x179c0424087810e 0xa8615782a08bcf 0x77a1c7c38f0531 0x198c11c462f837e)) (q (w 0x9b40e982688cc7 0x19a607d832c83a7 0x99a335c4270705 0x17e403041c38386) (w 0x17ac0bb466d822a 0x19ae33583da8bd7 0x8e2337c04100b9 0x9d413046718356))) (q (q (w 0x97c2f082988ce7 0x19d607d83288bc3 0x1822fcc5f90229 0x17233bc2290be6) (w 0x19e601585f58bea 0xb4e04f82d30585 0xa621e2c3c50325 0x1096212842707ce)) (q (w 0x19f613a867b869a 0xd321cfc39f06a5 0xeec1d1467f8846 0xeee2d884168747) (w 0x12e220bc5a700bd 0x17225cc4bf03e6 0xf8c20744bf8056 0xcce0c983330786))))) (q (q (q (q (w 0x103e1f483d50451 0xb222d8c09f0585 0x54a2dcc2c10b72 0x12c130410d821a) (w 0x8e401982588d03 0xf0c0c942598462 0xcb408483388787 0xfb41ee4683864e)) (q (w 0xfb6015811487bb 0xd42342c1ab0461 0xe0c02f4687875a 0xa8a1edc3db084e) (w 0x1fc15042a38322 0x40603e81008543 0x812051c0790145 0x1fc1524205831e))) (q (q (w 0x6b60c581ac854b 0x82207fc07d01fd 0x1ec0614209831e 0x31603d80c48187) (w 0x81a0e0c18d0381 0x63c1054207831e 0x29603c80a48417 0x175207ec07d01f9)) (q (w 0xad419c4427856a 0x32603d80c8856b 0xb5a0e2c18d0389 0xacc17a42d78562) (w 0xb5615882d48567 0x31a03ec07d0bad 0x1d405b40c780f6 0xb3e15482ce816f)))) (q (q (q (w 0x2e20dbc185036d 0xaac17540b980ea 0x7ee0c381fa85d7 0x68a04dc0730135) (w 0x1dc14e41838306 0x68e256864c80ef 0xa03dc07b0005 0xdd400040898112)) (q (w 0xbd61bb8000853b 0x212000c3730001 0xe3404243398716 0x64e1df8192810b) (w 0xc2a1b9c4010615 0xffc18543758806 0xdde20f83f08617 0xc2a1c5c41f078d))) (q (q (w 0x1084000430b883e 0x64e21081928003 0xa72042c4110109 0xf8c1e1429d87c6) (w 0xe5e1d78396871b 0xa17ac3af05e9 0x22c001407980f2 0x1fe03f80028117)) (q (w 0xa038c0710005 0x117c00143af891a 0xf0e2518002877f 0xa1e3c4ab0005) (w 0x111400143e38952 0xe253800287e3 0x1da049c48f0125 0x127a03bc2a70312))))))) (q (q (q (q (q (q (w 0x64415041898a26 0xa9615782a48543 0x1c203fc19100fd 0x6041d740718916) (w 0x24e28980928303 0xf0a1d7c467077d 0x14741e343bf8a2e 0xf1e28d83e28787)) (q (w 0xa1f1c44d07e1 0x46c03e40038a32 0x46e1d6834e80fb 0x179a1f8c15b02ed) (w 0x34c06242cd859a 0xcb2069c15702a6 0x19b20a9c3290436 0x19ac131421b8056))) (q (q (w 0x10060b3837887ff 0x5e2201c1ab0c1d 0x16741a244118762 0x7d4195441f82f6) (w 0xb2c04a82c68843 0xf6c13042c78342 0xc7c16f834c87b7 0x5ea16fc5fd04ba)) (q (w 0x3541594387870e 0x3c408f444585ce 0xbac1c683fa823f 0xb3a226c0cf07f7) (w 0xafc18f43f587ea 0xbd41e5818288bf 0x123601f826a8917 0x8ca247c03f097d)))) (q (q (q (w 0x2a4167449f83ea 0x128e01882328153 0xb82253c29f0d05 0x640fd44a9853e) (w 0xd0a00cc2250456 0xd42054c33f0152 0xe4404d41fb884a 0xb240d882c28957)) (q (w 0x12b601580608363 0xe3a207c40f0531 0xa0c14c451382b6 0x55408380fe8a3b) (w 0xfc2f740ff82ae 0x8922cec2690656 0x2fc15945d583ea 0x4722ebc2e705c2))) (q (q (w 0xa3c0cf45e781f6 0xe4c05b464d8526 0x4140804085810a 0x67a1c9c1230242) (w 0xfba125c2530496 0x9bc24642538b2e 0x19ae0dd81de891b 0x6ac16046898356)) (q (w 0x1a360dc85b68d17 0x1c00680170915 0x8a4112825d04be 0x1a3e06a80c28917) (w 0x1a462ff83cd036d 0x60a349c64d04d5 0x1e1148225000e 0x77a245c1f90915))))) (q (q (q (q (w 0x6fc2db4695834e 0x177e2ef83508d2f 0xa6234cc33106a1 0xfc02f45a58b4a) (w 0x7160e285b68d37 0xf942fb83d90915 0x85c104448b8532 0xb040d985b88413)) (q (w 0xe2e1c580068d3b 0x89234fc1f90451 0xcc42f546a183f2 0x1a960d285868d47) (w 0xaca353c0f10239 0x2461aa82b50122 0xd5626983010991 0x133c1b381ef09a9))) (q (q (w 0x55a354c4c903da 0x56c0bc46ab8182 0x1abe14f82e68d5b 0x18e2358c16306a5) (w 0xbdc26a439f873e 0x10c02382f48d67 0x114024829c8d6b 0x55408381568d6f)) (q (w 0x87c10b8326820f 0xb741a74217853e 0x87610e865a843f 0x31e07380c701d1) (w 0x7922efc3310bbd 0x7540e0465b8022 0x11120e0c2e705c6 0xc7a222c4a9053e)))) (q (q (q (w 0x42407e46358c6a 0x149235cc32d064e 0xcb235dc55703de 0x42610183270212) (w 0x80c08480fd0659 0x426050812081fb 0x1af603d807901d1 0x79e0c5818d03cd)) (q (w 0xb0416480ad0145 0xb9c34782e08147 0x1afe0d582c88d1f 0x1b060c5818d03c1) (w 0x28a361c1a9033d 0xea419146c58356 0x1b1e07a83228753 0x157a364c0f50225))) (q (q (w 0xabe15782b10d16 0xf1a158c1a9046d 0x173c08e455f83e6 0x18ae315834e8d97) (w 0xb0a103c219040d 0x754173421985a2 0x7bc26f41d585c6 0x1b3e01582288d9b)) (q (w 0x1414368c1f309f9 0x1b5603c80e28da7 0x1b6604986d780f6 0xd0236dc1ed09bd) (w 0x54c213462b8c56 0xd9c27e44278652 0x16962d283428dbb 0xb0a36fc29f0591)))))) (q (q (q (q (q (w 0x1b6c27246e1853e 0x1b960f685308dc7 0x1392373c1ef0b01 0x35c0aa46e983da) (w 0x7b431e40d78176 0x9d413b845a8c7b 0x1b6036806684ef 0x13b2375c1ef078d)) (q (w 0xdac27246cd8d9a 0x1bbe372855a8ddb 0x1302378c1ed0a21 0x1782320c6410c7a) (w 0x7b429746f384ea 0x1144141854e8deb 0x192c296427784ee 0x192e0f9858088a3))) (q (q (w 0x70237bc1f30939 0x30417341c18182 0x108619784208df3 0x1bee2a581ef0a45) (w 0x9f237ec1ed0a15 0xd7c26c427784ee 0x1bfe13a846c84fb 0x6ce0d981af0b41)) (q (w 0x10da380c36708dd 0x1562381c23f0486 0x10fe381843f0482 0x14fc29a82470865) (w 0x12d424a443f887e 0x406080811c896b 0xf3a29ac1eb0a15 0x93c10e43cf872e)))) (q (q (q (w 0x93e0c882a4843b 0x1252152c18f00f1 0x17a40e1453f806a 0x180e30186828387) (w 0xb320c2c1850d21 0x24c2e742cd8552 0x54c15a83288d07 0x1a461378268856b)) (q (w 0x113a381c1bf03c5 0x4d436c470583da 0x6c416b4707826e 0x1e436547098586) (w 0xb8c0ea82b28e17 0x1c3604986bc8567 0x155a387c35b0a11 0x3ec213471186d6))) (q (q (w 0x1c560fc831e8e27 0x1a0a38bc3310785 0xcc42bf471981ee 0x65c2eb457f8b06) (w 0x1c620cbc191031a 0x5560ab815502da 0x197a0b6c0fb02a1 0x8cc11c8605035e)) (q (w 0xb160d082c48473 0x175e15980d905c5 0x1a4232fc0a10239 0x10841a8471b83ea) (w 0x177c14c442184be 0x1c7617c84728bbf 0x19d238fc0f50229 0xea40a5410d821a))))) (q (q (q (q (w 0x9ac133803f03ea 0x4e403f82b48753 0xc1c181856c8e43 0xac00f84328e47) (w 0x74c11c82688867 0xac08b41d38406 0x1c4c1a386748473 0xb8c18a85d6868f)) (q (w 0x51c00580b68ceb 0x7e43634725828a 0xc2418185288d8f 0x63c0cc86028e4f) (w 0x9fc1c647298322 0x1cb603d82e68e57 0x594200472f837e 0xa0413f83c48803))) (q (q (w 0x1cce05086ca8e63 0x1caa2f3c2a50bcd 0x1404d472b8502 0x4bc09483788137) (w 0x1c2405886ca8253 0xd3a1bcc3c10142 0xbfc29c442b8856 0x49435345398a76)) (q (w 0x6ec17246a78142 0x172a177c2ef0d97 0x1cd60ae84110702 0x1cde1d5837d0b95) (w 0x54e19681530409 0x8162fe86090841 0x5ca1b7c02706dd 0xe9432341738b1a)))) (q (q (q (w 0x6fc34744218762 0x4bc04b81128b1b 0xdbe012836e812f 0xce41bbc37700ed) (w 0x99613282e68e73 0x17bc13a804b0409 0x36417245ef8096 0x47c0a340d981a2)) (q (w 0xec41c083a50b2a 0x16c208fc04b02f2 0xee431c45b18162 0x173418c856c8e77) (w 0x111e09684468633 0x15322e6c23f0de9 0xd0a39ec58504ea 0x5de20981770696))) (q (q (w 0xd2e1df82ff0005 0x12b22e6c5cd0531 0x12fa39fc3b10702 0xd422fcc02b0bf2) (w 0x5a4227474184ea 0x1d0e17b854a889f 0x1d1618082f70a55 0x173438282830dc9)) (q (w 0xc2418385268b9b 0x1c16180843a8dcb 0x1b2a049c09300f5 0xf240c142f185e2) (w 0xf260d086a08307 0x14aa365c5f30959 0x16023a3c30905fa 0x1bfc23d474983d6)))))))) (q (q (q (q (q (q (q (w 0x115c0b485828dff 0x27e04f810088af 0x40615682a9067d 0x14ce299802b0999) (w 0xd341a881cf0899 0x6440c582c0889b 0x1d2e13a85e48583 0x15ea3a6c04b0985)) (q (w 0x62c05140b5816a 0x7ac276474f8322 0x4b411f83448ea3 0x111e22384588ea7) (w 0x1d56264812d0a5d 0x1d5e07a81f90649 0x1d662be82750a91 0x54a068c0d10125))) (q (q (w 0x7bc2c141538d06 0x1d6e17e83c683df 0x14ba0a9c07f02a5 0x12a23aec431048e) (w 0x1d6a254c6af01aa 0xbf42c1475f86d2 0xcd634183348ec3 0x17ce34f85f30b29)) (q (w 0x1c8609a86830e41 0x1d8e279804b0a9d 0x1a123b2c0db0979 0x6ac157869d054a) (w 0x12ea157c709056e 0x23c04f468581b6 0x27e0d58236811f 0x1a7614181630bbd)))) (q (q (q (w 0x4e439480890e41 0x441d74139826e 0x1d9e017842c8e43 0xfea07bc0f70219) (w 0x1924349410d8556 0x35606a809287f7 0xb7a349c0cd0289 0xc9a16fc609080e)) (q (w 0x90c21d4327831e 0x284384453b8a76 0x138411f84e48ed3 0x15bc182852a89c3) (w 0x65c36a452b8b12 0x188439941978182 0xbfc2ba456f8142 0xbfc2b845898afa))) (q (q (w 0xc1429245798af2 0xc14298476b8aa6 0x1c5e38b834e8edb 0x150236cc1370db1) (w 0xa622a0c55b047e 0xbfc274476f84ea 0xbfc2a4477189d6 0x66412c47738a8e)) (q (w 0x9d42a341998316 0x1afc05682ae8eeb 0x80c13342af8d16 0x1dde020814684cf) (w 0x1bac249477982c6 0x1dee17e847c8dd7 0x15d224fc23b093d 0x1c7423b476d8eda))))) (q (q (q (q (w 0x7d413785b48e3b 0x14f411f85568efb 0x1384278453d8b02 0xda43af84b889c3) (w 0x63c0cc44b986d6 0xbe41e34199832a 0x1dfe1b4875f877e 0x1e062c082f90ae5)) (q (w 0x1dfe3bf856f0971 0xda436c86110111 0x1dfc0bf81350972 0x4e61af8138826b) (w 0x93a159c07b0565 0x38c38380bd0272 0x4d43b4817f0142 0xda43bf81370972))) (q (q (w 0x4d617b857a817b 0x3dc15a41378b02 0x4e601984b481ef 0x1ca403f87130e15) (w 0x9d4212874082ff 0x12e60f386bc896b 0xeba36cc0330929 0x9bc2074707805e)) (q (w 0x103e136826b03ea 0x8ec11f82330929 0x1e0e36c842c8eff 0x10b23c2c1ff0655) (w 0xc4420f41398272 0x22c01e813a8623 0x66409c870b010e 0xc1c25b403d8442)))) (q (q (q (w 0x88617f84748273 0x107e28082ff0a05 0xefa25bc23f0929 0x1e2623e8787860e) (w 0x55c173818d0b9d 0xafc2b6478b8182 0x101416f86a1063e 0xa641f283e70bee)) (q (w 0x15e413a833103f2 0x14e215fc5390b12 0x1e2c1ad82bf047e 0xf42af87890546) (w 0x3da15fc297017a 0x55c06082a106b6 0xc1c2ba40f781f6 0xafc1ad817e85bf))) (q (q (w 0x4e42a3417f8abe 0x1e2c3b942bf82fe 0xafe0bf82a3057e 0x151c15f80f70271) (w 0x13ca07bc55f02fe 0x13a209cc27506b6 0x57425a417f860e 0xbb415a42bf8662)) (q (w 0x1fc03d808b0b9e 0xf0c15f85e48a73 0x125411f8489090a 0x157c1ad80bd01ee) (w 0x3de14b80bd007a 0xafe1a587290a71 0xafa1ffc3ff0b95 0x3dc15fc55f06b6)))))) (q (q (q (q (q (w 0x3b404e80e281ef 0x3de07b8498813b 0xa8c1a5878b0f11 0xba4137867a8adb) (w 0x137a2bcc2e104d6 0x124a274c4e9060a 0x18d4054467b860a 0x1cac1f983f700ee)) (q (w 0x7d433d85150aba 0x5742ef8331061a 0x5742ef869109d2 0xcc42bc81bf09d2) (w 0x109438b40a985b2 0xb8413582e904de 0x574182852d037e 0xa8c05484ef0ae2))) (q (q (w 0x15b42f284890696 0x2a605e855f01ee 0x2a411f803d0929 0x157c1ad8297017a) (w 0x157c29c834a8153 0x2a607b80a90c92 0x179424a81f90de5 0x12dc01f84990786)) (q (w 0x2a414b80bd007a 0xa0c11f85de81ef 0x1794244849502d2 0x1441f1803d0786) (w 0x2a414b80bd01ee 0xf8e2f4872c807b 0x7ec249826f037e 0xefc0ae8331060a)))) (q (q (q (w 0x12141e185e50912 0x1ec13241fb8546 0x12543c181990efe 0x3dc0fd823f048e) (w 0xa5c05e834b007a 0x11ca01ec2a30152 0xd6c01e40a98442 0x68c01ec2bf0abe)) (q (w 0x66617f857a81ef 0x1e120fdc0110971 0x62c1184221866e 0xbc09d4265831e) (w 0x1e42e7870b0246 0x16e2017c08b010e 0x62401781950316 0x1fc35f413b80fe))) (q (q (w 0x23a19bc079057f 0x102418f408f8b62 0x6340dc824887ef 0x67410081c28373) (w 0x80604482b28387 0x1fc03c80870e11 0x80603f82008493 0xace2c382650d85)) (q (w 0x10260c8818f0d71 0x10963a282fb0aed 0x140a25bc04b04bd 0x148a25cc4f70602) (w 0x1402277c5490602 0x156a28ac4f7060a 0x1094294452d83da 0x4b42e944258e8a))))) (q (q (q (q (w 0x15c61d385ee8adb 0x15de29283010aa9 0x13b22bcc5f100b9 0x14c22c3c4eb05ee) (w 0xc04275444f889e 0x173c06945b189be 0x173c03d815081a7 0x17c6184847c8bdf)) (q (w 0x18d61f783b90c75 0x11a219ac07f0669 0x1144297467b8c46 0x14bc180857a88a3) (w 0x14c4180857c8d23 0x51c1d686988d87 0xf6e0ec83da875b 0x48c09280f10c59))) (q (q (w 0xf7a091c0a10212 0x644193405980b2 0xf7e02a8648864f 0x18b62e5858b0ba5) (w 0x1ab4379c58b00bd 0x1c5e09286228d5b 0x552396c04100bd 0x6c1de415580a2)) (q (w 0x6bc317401b841e 0x83e34f84fa835f 0x9721dec03d0a0d 0x28416447458c12) (w 0x1b2e365822c8eff 0xb023c1c0f50435 0x3340a442d185a2 0xf0423e40cf819e)))) (q (q (q (w 0xffe02583fe8f0b 0x13da3c5c2ff0aa9 0xf3c05b478d8eaa 0x32c00781c9036e) (w 0x52c0a384b704c6 0x1034205837f07ba 0x38a065c04b064a 0xb6c13040a5814a)) (q (w 0xbe428041c986a6 0xba405982e484c7 0x58e0b186b10292 0x2f2172c1f10bfd) (w 0x4b426d40bd86ca 0x12c276437f89e2 0x87c0a243cf8a96 0x174a10fc3a70bfa))) (q (q (w 0x5e21eec71f0bda 0x2ac2df440b8de6 0x1b2a055c0c101ca 0x3ac34140e58056) (w 0x7860f0850a8b7f 0x5e2107c20f09f1 0x1bfc237445788ae 0x1a0e06082e289f3)) (q (w 0x146a358c4190a15 0x8c11546cb85a2 0x12dc18e87408de7 0xe9c30485fd028e) (w 0x9d42e5804b0706 0x1bfe181847c896f 0xd1a2eac1a10ba9 0x3ee07d832906ae))))))) (q (q (q (q (q (q (w 0x1ec03f818f0cd1 0x3ec2f3416d82da 0x3ee0b6807f0cd2 0x17720a7c14f0da9) (w 0x8fc14c416d8056 0xd5e0158622868f 0x2122f3c265066d 0x61c00d408580ea)) (q (w 0xf619d803c8037 0x11820c3c36b0aa9 0x14341a344618c7e 0x10d400f84cc8c7f) (w 0x148c02584de886b 0x118423c466988d2 0xdfe1bf84c28f1f 0x1354282812d0b01))) (q (q (w 0x1e4e13a85308f23 0x1874224816909e5 0x1e4e3c985228893 0x15ca076c0ed0b7d) (w 0x9b22dfc52f060a 0xe7a103c26b040e 0x71c0c2426d82ba 0xb8406a82e6830b)) (q (w 0x71e07885fa81ab 0x11ca131c2630a09 0xcb21cfc4d10056 0x1e5610185cf00fe) (w 0xa123cbc7310531 0x18ec2bd428583a2 0x97a3ccc50309a6 0x1d34266405980b2)))) (q (q (q (w 0xf540ed822a8e9b 0x934119479b870a 0x1a1c0a4424d83fe 0x1aae2e786aa8d0f) (w 0x67a3cec3310d8d 0x140a0d9c2170366 0xbf428242178606 0x1e8605e84888f3f)) (q (w 0x15142b287150a6d 0x165229bc2ad054e 0x1ea2a2c5d30b16 0x1fc17345658d62) (w 0xc5e18b82c28b17 0x1c22129c2530edd 0x1b3a058c2c30162 0x5da367c59707ae))) (q (q (w 0x5de1eb85f70772 0xec4111840506e1 0x14c07e422387ba 0x174a0e9c1d300fe) (w 0x4430643d78a1a 0x2cc2c886908a1b 0x164437a4709816a 0x1bc2ac80b50166)) (q (w 0x1644077864a8b23 0x1be05a806f0ab2 0x19429780ef0dcd 0x2d40378709007e) (w 0x17b408c406588f2 0x181c04a801d02f2 0x1a42037c69101d2 0x185c2b945918022))))) (q (q (q (q (w 0x164403782ff09ae 0x11e403285070af6 0x50c01f80b50166 0x65a032c4f10282) (w 0x1472037c0c10bae 0x4c38140b5847e 0x45e09881168027 0x4c63bc85e30e59)) (q (w 0x2dc175839707f9 0x50612186f2816f 0x17ea0cbc79b00c1 0x28401e4243820a) (w 0x3c0e580b685d7 0xf641368261019a 0x141205bc6390762 0xbdc28141cb85ee))) (q (q (w 0xf0c101859c872f 0x10e419b843087fb 0x10f421782f905f6 0x1b7c1e1443986ce) (w 0x9c413985fe8a3b 0x15c62b883c28b23 0x1be2285c6f10a15 0x10e22ebc191031a)) (q (w 0xcb41e14439803e 0x17b60158494865b 0x140a219c4390865 0x17f40e444398396) (w 0x1cd426f41c98c12 0x17ee18485310a46 0x181e025815d028d 0x169230bc15d096d)))) (q (q (q (w 0xf0a325c4510f26 0x3e41e142038406 0xca619483c281f3 0xf0a195c32b0785) (w 0xc6c127429f853e 0x7fe0ff83c2849f 0xf0a105c31b0415 0xc6c15146578cae)) (q (w 0x180e30183c28547 0xf0a253c4a70785 0x16741e145a18b42 0x1a9635283c28b3b) (w 0xe4a07ec0fd0785 0x11141e143938636 0x109e21383c2888b 0xf0a36fc7130785))) (q (q (w 0xc6c2bf42b5856a 0x1b9e39483c28aff 0xf0a35cc6b90785 0x1abc1e14205840a) (w 0x12a625483c28d5f 0xf0a110c2210785 0xc6c04745398a72 0x70e0e183c2811f)) (q (w 0xf0a133c2670785 0x10241e142b38566 0x114618d84508813 0xf0a0a9c1530785) (w 0x1b841e14327864e 0x3ee07d83c28dc3 0x82207fc31b01fd 0xc6c10342098636)))))) (q (q (q (q (q (w 0xcd619a83c2840f 0xf0a378c7950785 0x6cc1e141d383a6 0x14de18d85368367) (w 0x192a126c24d0785 0xc04249431b8636 0x7ec0e080030787 0xf0a325c07f00a6)) (q (w 0x175c35546f383f6 0x175e32586f30006 0x192e2a1823f0a99 0x152208dc11b0289) (w 0x1acc26945498e86 0x1a64142834e8d57 0x12402f42858662 0x134417c84d48d67))) (q (q (w 0x11160da84448de7 0x1bd620e83450d21 0x1c0e04680bb0149 0x13dc1ddc3bb0681) (w 0xeea384c78d0a5e 0x26c0894713825a 0xc14268409b822a 0x15dc11f86908e2b)) (q (w 0x1cf639e85588e53 0x5d23a1c07f06f1 0xcc43184175825a 0x112432e85088c63) (w 0x18fe31f81748cbb 0x1b22341c68308f9 0x8fc18847798736 0xa2c2f44795825a)))) (q (q (q (w 0xc1c239428b80aa 0xde38380368f37 0x1c1e24487170e15 0x1c1a38bc78b0aa5) (w 0xebc05e818f003a 0x161201dc03b0e0f 0x112426d478b8a82 0xbe42a344498cba)) (q (w 0x244194465d8a96 0x173c29c82e303aa 0x7fc0c7807b00fe 0x9d43a240918076) (w 0x1842f281b50706 0x127424c833505ce 0x1ec043807f0112 0x74048860f0e42))) (q (q (w 0xec11781f5031e 0x8bc0f2818f0116 0x21c05240918076 0xcdc03d82a30cea) (w 0x1d7a052c18f0c1e 0x63c052835b066e 0xec11780910e0e 0x24601d822f0c5e)) (q (w 0xcda052c35b08f5 0x2441a54335831e 0xd2a048c03b066a 0xee01d818f066e) (w 0xcd61ae83670401 0xee0c780910076 0xcd401d81fb0979 0xea048c18f06ce))))) (q (q (q (q (w 0x49408e453f8a7e 0x6841c38226823b 0x14fc12081f5003a 0x1e840c785cf023a) (w 0x47601d82a50ece 0x1fc08e82c90f0d 0xec15281fb08fa 0x1e22048c091093a)) (q (w 0x63c117865b066e 0xe604880390076 0x224043808b02a5 0xc40c781bf0416) (w 0xa01cc03b0072 0xe40fd811d8dfe 0x54e0f180398076 0x22c03f80d50239))) (q (q (w 0x63c0a98011010e 0x8c401cc0390076 0xd14198878a8077 0x6240cf40d58682) (w 0x63e0c4825482a7 0x16e20cfc1890519 0x62425341e38312 0x89e0c4824a8417)) (q (w 0xa42118c1890c99 0x6241fd42418312 0x6e60c481b88497 0x199212ac1890565) (w 0x6240e9428d8312 0x6ce0c481b283a7 0x109a0c4c1890439 0x8c08b421d820a)))) (q (q (q (w 0x155417b8556822f 0x1cfc0ba429186d2 0x89e11385e6854b 0x8c209fc13f07d9) (w 0x80c0df85b50c86 0xe1e16586668567 0x6fc12081af0d49 0xd6403741af8406)) (q (w 0xde614f83788483 0x1dda008c0110d79 0x1a54125415b82b6 0x17401f865087db) (w 0x19c2048c01d0122 0xafa104c5e70412 0x740e342bf8142 0xb5c0ca8078838f))) (q (q (w 0xd9c28e85a1015a 0x6ec0a940ad86c6 0xcd20d3c18b034e 0x1dba056c0ad0316) (w 0x166402f42d78b4e 0x15602a826a87f7 0x2ac06b81070e19 0x6fc32b40ab8182)) (q (w 0x9cc138833281af 0xe1c19441078302 0x54c0d982b08667 0x7fc11942b18c0a) (w 0x6ce30281b30562 0x6cc0ea860500f5 0x19ac0c741b3853e 0x125404f81ab03ab))))))))) (q (q (q (q (q (q (q (q (w 0x7400f802b087a 0x12f431184d50a36 0x1a140b8879101b6 0x5c62c9872c813f) (w 0xb3a0ffc5a7068d 0x4a409782b187f2 0x5742ee4129867e 0x160a1c3c02b059f)) (q (w 0x178c0ad43f986ba 0x8141d9415b8cde 0x14ac0568424840b 0x14fe20386c6894f) (w 0x41a2c9c1c90705 0xd0c14c876f0206 0xe141c0859b07ca 0x168625f85f90207))) (q (q (w 0x17602e81030c15 0xbd2081c1810539 0x6041c6429d8302 0xe360c085fe85eb) (w 0x64a1e2c1810789 0x60400041938302 0x16d60c086b68003 0x1ad2245c1810915)) (q (w 0x60416645b98302 0x4360c0810c859b 0x1cc22f1c1810e55 0x6041b745ff8302) (w 0x11360c0844c86df 0x1e5a172c18105c9 0x6042c8460f8302 0x6060c082848b23)))) (q (q (q (w 0xa62142c0f10229 0x2f401745a98b52 0x4ee05e813a805f 0x134a16ac2d505e5) (w 0xd8423c42f38606 0x195e18184748c9b 0xffa1f1c07f07c5 0x36416a466583ea)) (q (w 0x16dc0618361011a 0x2360dd819b05de 0x4b41a1831d0229 0x4563b1805e81b3) (w 0x51e0a2800b028d 0xa620ddc42102f1 0x17dc1f582290e36 0xf8a16ac3b1076e))) (q (q (w 0xa7c35c431d837e 0x199e06080a28843 0x119a335c40900f5 0x1a600e802b00d2) (w 0xb24070830103c1 0x1ec0c6818b00fe 0x143a0f0c0c90006 0x147c2f2879d0c92)) (q (w 0x1bac01f86cb06b6 0xe9c203814b05f6 0xe7624980f5073a 0x1b2c1f083eb0b99) (w 0xeac035849d0a32 0x1b418082fb0dd6 0x119c217814b00ce 0x1a40158023007e))))) (q (q (q (q (w 0x2541ce8119003a 0x3d40c6807f0166 0x8e03d86c10926 0x1fc011818b0591) (w 0x1214240866b00f6 0x8c07086208047 0x322011c10f00f6 0x16ac19f40678d1e)) (q (w 0x99400e823b0232 0x147c2f283310c0a 0x196437582d107c2 0x784165809501c2) (w 0x8c24a82c10592 0x62c03f80f500ce 0x8e03d8485031a 0x8c263877f00cd))) (q (q (w 0x1ec0c6818b00fe 0x32425480c28047 0x1fc011866b0efe 0x8e03d818d0316) (w 0x1fc0c5877f0239 0x19e03d8023017e 0x11f43ad83130581 0x1dfc062818d05c2)) (q (w 0x19c03d807f0316 0x1a607c832c80cf 0xc07086c10785 0x1fc33380a30592) (w 0x19c011807b0316 0x19e14586488047 0x8c1df83050ac9 0x17a414a83de8047)))) (q (q (q (w 0x28e15d832080d7 0x1e4c3b683050ee9 0x9d40f78792817f 0x90c08440c38df6) (w 0x32609684d8818b 0x1912070c79107f5 0x17640ba41e181ea 0xdbc2c841ef8c8e)) (q (w 0x12bc2b4837d0d66 0xdbc030424384ea 0x9961be81e9071a 0xfea145c3b702f5) (w 0x15bc23e40c98192 0x13ec02584da852b 0x42c082832a8577 0x42e117851c820b))) (q (q (w 0x25e04b87390641 0xad20d4c1a902a5 0x11f2117c07f0b9e 0x2bc06840c7818e) (w 0x179a057c0e701d2 0xcc419f40d18476 0x3a6045822e81cf 0xcaa15ac3690b75)) (q (w 0xec43cc4285850a 0xcec087871f0736 0xd6c2be42c1856a 0xc4e07a81188593) (w 0x11f2195c0eb08f9 0x1a7c2a640bb8176 0xcee0ae86a2865b 0x4021cec3d70edd)))))) (q (q (q (q (q (w 0x12c1c2805d0b36 0x2ac23e43ab8b2a 0xdf61be80608157 0xcc4245845f0d41) (w 0x10142fb827503f2 0x8a21e1c76f07ca 0x166c1bd83d501b2 0x11f42fd84b281b3)) (q (w 0x641e8838c8453 0xf4637c847c8033 0x137a1ebc59f0a85 0xf8601584e1032e) (w 0x188a217c3b10c75 0xcb222fc4fd07a6 0xf5410783d501b2 0x14f411f8134841f))) (q (q (w 0x23e0478768865b 0x12c2b3859100b1 0x192c11f802b03f2 0x1b22254c4950996) (w 0x12be16583450b56 0x121a189c02b0625 0xcc41e184b502ba 0x8c17344b3847e)) (q (w 0x17ca28ec18d098f 0x6642b945918056 0x167e17f84d28333 0x2a6054839f0056) (w 0x60a075c0eb0e05 0x8fc1e140018002 0x2be05781088307 0x7fe13a81ff0b89)))) (q (q (q (w 0x10ba1cfc12d0b41 0xbdc2be442f8702 0xac35445a18b06 0x40608085668b57) (w 0x2be05080c5015d 0xa7c0d9807d084d 0x15bc3bf81b1035a 0x191a03ec29f0142)) (q (w 0x141c26b858502ba 0x48e00e8122818b 0x7400ac015015d 0x6b639e83da815f) (w 0x181a019c0330725 0xe0c1d385450d4e 0x1e8429681b18b2a 0xc2423e86e906b6))) (q (q (w 0x11f40eb8057015e 0x1d641ed40af8612 0x91413244278aee 0xe041f582990d66) (w 0x18ec1d883b70272 0x13c4261848309ce 0xa2a09cc4e509b6 0x3d4096860b0486)) (q (w 0x12c1ed827509b2 0x9960ae81ee8487 0x12c121855b099e 0xa2e13a83da8487) (w 0x90c273c4fd0a12 0x4e4025835b035a 0x48c0d840af815e 0x2ba091c04b02ba))))) (q (q (q (q (w 0x1cdc06240af86ce 0x48c36140c58096 0x1e841ad807d0b62 0xf8424a413988fa) (w 0x133c14584d88363 0x6cc08586b88487 0x1742bc8541012a 0x1762b4855b053e)) (q (w 0x7401581b30929 0x42c2a2805c8217 0x109a02ec12d0096 0x139a145c30103ae) (w 0x6b4121828b00ba 0x4e4374804b06b6 0xd9c0eb8309015e 0x34424a40af8932))) (q (q (w 0x13242b6853081a3 0x4e627b84df0a5e 0x77a019c0330eb9 0xe140da83d50792) (w 0x6b60fc85cb07fe 0x8fc2c84243847e 0x48c0f784c88517 0x14bc298822902ba)) (q (w 0x15c27b84df0cd2 0xf2626e83368453 0x139427082750915 0xf241b384950906) (w 0xd6c11484f3056e 0x1cd42c243c9815e 0x1ac419b43e18a0e 0x109e1b3855a87ff)))) (q (q (q (w 0x125412186dd0e6a 0x1cd42be424387fe 0x90c1f043ff8a06 0x2bc1ad82290792) (w 0x90e03c86be8453 0x134c2aa823f0cf1 0x1cd429843c98af6 0xd6c05784df09ee)) (q (w 0xf863738538815f 0x1dba245c36709c9 0xfbc1b384e509c2 0x1fc3bf44e78b2e) (w 0x6d4332825889ef 0x7142db819b033a 0x2bc1f083670356 0x716242822906b6))) (q (q (w 0x41c0c9808307e9 0xd1414c827104e6 0x16143c5855b0686 0xfbc20e83670ad2) (w 0x1e8409281230b2e 0x20e18682b70ade 0x20c23e830307fd 0xd6c1f08485038a)) (q (w 0x8ec12940838452 0x136c279837f0916 0x12743a58680820f 0x6d42e583830c12) (w 0x179c08383670b6e 0x41e04180af06b6 0x136c279837f09cd 0x1362091c08306b6))))))) (q (q (q (q (q (q (w 0x136202ec58500ba 0x15a43c5855b073e 0x18b433983d2838b 0x1824340873d038a) (w 0x77c0da85cb0706 0x7142c242538096 0x1cf42c985c4838b 0xf9a12cc04b09ae)) (q (w 0x133c13a876f0392 0x15120e4c04b0996 0x9640e4812d0056 0x6841e481c502ba) (w 0x13f20e4c04b04a6 0x1314284850703fe 0x7261b381c903ff 0x2b40ff873500b9))) (q (q (w 0x41c24a81230392 0x20c057835b0452 0x254257405d8932 0x179c35f868b0476) (w 0x2be02e86408107 0xfe2083c05d0d99 0x14c2091c73505f6 0x41c091873506ba)) (q (w 0x17437d80af00ba 0x8ec2f384e0820f 0x137409287328247 0xafc0fc84948393) (w 0x5ec1d88405063e 0xa6c27983310392 0xbf423e808f06ba 0x138c27884ed0b92)))) (q (q (q (w 0xfea0e4c10700ba 0x1fc04741ff8096 0x125429e81ac8453 0x6b602b82290806) (w 0x8ec11f85e70929 0x15ba12cc31104a7 0xbf423e81ff024a 0x41c02e81ad03ff)) (q (w 0x8340d341ad8392 0x150c02e85c2834f 0x1cd41fc41ad835a 0x1740d681c903fe) (w 0x197c092834083ff 0xc841a780f1061e 0xed420285fd0b36 0xcc431c83b10766))) (q (q (w 0xd7414d854f02ba 0x152c17e847d011e 0x7240d681ff0a9a 0xf3c07041ad80ba) (w 0xc42070c1ad00ba 0x72609184f106fe 0x164406583770951 0x3d42ac849503f2)) (q (w 0x7cc1e940cb89ae 0x346068831083ff 0x72402581ff07f5 0x3860d6810701c2) (w 0x13343ca812d01a1 0x3842a6854b0a86 0x3460d6810700ba 0x312070c4330c15))))) (q (q (q (q (w 0x2062c4f106ba 0x124022822d0012 0x7e425f802b0472 0xe6c2fb8337092a) (w 0xadc0bd83b10702 0xdfc24184dd03ae 0x608381ad0986 0x314022c12d0901)) (q (w 0x94407a80e0818b 0x17e2070c5e70902 0x38424a848101ea 0x41c000804b018a) (w 0x1c7a000c0d1035a 0xec419b839b0a66 0x4b4266850f02f6 0x4271854d099a))) (q (q (w 0x14fa000c107035a 0x17142fc8383067a 0x3d419b84950b22 0x13d430087a1098a) (w 0x141426d82bb09f6 0x602e80010a0e 0x129a062c37908f9 0x2be00080af00ba)) (q (w 0x346050862106f1 0x6842fa40e18ef6 0x494084801d09ee 0x12542aa832d0622) (w 0x4d425e82bf05ee 0xf1c07085870096 0x386057800100ba 0x407080ad0b0d)))) (q (q (q (w 0xd742d0410780ba 0x38405681070e6a 0x170c070c00100ba 0x2b42a4410780ba) (w 0x17407081070a86 0x72427640e18002 0x2b407080af00ba 0x6cc29e41078002)) (q (w 0x1ae408580390756 0x16042ab84d50f22 0x2b407080af00ba 0x6b60838001053e) (w 0x40d680ad0b81 0x38405681fe8367 0xc420e4c001035a 0x166c19941ff8996))) (q (q (w 0x2541c280f10dc2 0x42c2bc85c50bf2 0x1254025829f03fe 0x6b40d982af0392) (w 0x174056829f020e 0x41e07080af0002 0x42e083805d0b0d 0xf1a0d6c12d0d55)) (q (w 0x6b41fd41b380ba 0x42c0d981350096 0x41e070805d020e 0x150c15787950929) (w 0x15342a580ad053e 0x38408384cd0a92 0x2be000805d015e 0x141400080ad0da1)))))) (q (q (q (q (q (w 0x14141cb80af00ba 0x1612000c05d015e 0xb3c377405d859e 0x15c1ad8015003a) (w 0xfcc0028102802b 0xc7c0a1807701be 0x2b613481f50646 0x10142fe869904de)) (q (w 0xfc02380430732 0x102c2ee83b10766 0x1144298815d0c72 0xc24248852f06b6) (w 0xb6415b801508fa 0x51200ac6e30002 0xe041d28061038e 0x2b2057c17d0762))) (q (q (w 0x177401f80470086 0xe641c082d900be 0x9bc0bc83b1080a 0x5e41d985fd06a2) (w 0x9c08140ad82ba 0xdd41d281470086 0x3d413283dd02ba 0x13243c685310762)) (q (w 0x7b4248852f0272 0x40c1ca40e1856e 0xc3416c80e0820f 0x3861ad86e3002a) (w 0xecc10885fd0301 0x15b409886a30c52 0xf4c0ae833101ea 0x15442ac855b099e)))) (q (q (q (w 0x114405685308217 0x42c07083090922 0x96c15b86e306b6 0xfca00ac0150002) (w 0x7d419280770bc6 0x2b616c826f04d2 0x9b410980cd0219 0x7a4056838f06a2)) (q (w 0xe9420285fd028a 0x6ec1d883b3007e 0x57407a82d90c72 0x33614e85fe815b) (w 0x10c03a80270552 0xf743898629008e 0x57419882650bb6 0x7ac00a83c680eb))) (q (q (w 0x42e092870a81c3 0x14bc11f80330929 0x1aec07084928067 0x1f42f84015802a) (w 0x3840d884c281c3 0x5400086f106b6 0x4c6272875109ba 0x38600a835b01c1)) (q (w 0x16ac02e823f032d 0x1b9c378849501c2 0x4c400a800106b6 0x5406885f080bb) (w 0x7d436740d180ba 0x8fc26a87910842 0x414f80fd092a 0x174068874903d6))))) (q (q (q (q (w 0xa94267405d802a 0x574184847d00fa 0xd6c378855b092a 0x144409880150002) (w 0x174260805d0ab2 0x15c00940158926 0x17628f87330027 0x4c03ec0a10725)) (q (w 0x174c1d883810122 0xd6c2c2805d024a 0x11242ef401389e2 0x17618e826f0462) (w 0x144a068c2310639 0x34422d805504de 0x125411f805d09e6 0x1a5402b869706b6))) (q (q (w 0x5c42294055837e 0x156c06884e502ba 0x1a5420c835b00aa 0x5400081bf0026) (w 0x1563ad847c8027 0x1162009c0130452 0x1254015815b01a2 0x13c426b869701ea)) (q (w 0x6fc34a80130a3e 0x123a02ec0150002 0xac06c840f070a 0x48c2618697092a) (w 0x67c18e40e1837e 0x4b401f85f88263 0x112426c824b01ea 0x18fc26c414382ba)))) (q (q (q (w 0x50e0a1823f0bbe 0x50c0adc26f0639 0x106434b8131092a 0x6fc34a801301c2) (w 0x17602e80150002 0x3862ad802b07b9 0xf4c34b8131092a 0x1742728511099e)) (q (w 0x400a81bf0d2a 0x159435740138026 0x75c0df801300bb 0x4e2448001002a) (w 0x19c100401586ce 0xd7402b80010026 0xa32009c0150026 0x1cec20e40158d2a))) (q (q (w 0x42436c843a8263 0xcfc0928133047e 0xb2c18081310682 0x426198824f0782) (w 0x105432f80f1043d 0xcc19d833f024a 0x57419881090a52 0x2841ad82cb0d86)) (q (w 0x16c4348824f0782 0xce393847d084a 0x3362b084a50199 0x4b41ad80750d85) (w 0x16c4019835501ea 0x4c21286910aee 0xf14122860e8067 0x4c25c407583d2)))))))) (q (q (q (q (q (q (q (w 0x4b404140338066 0x106408540838902 0xb2c2d680d481e3 0x106412183c106b6) (w 0x1bfc16440d5849e 0x1214078833b01aa 0x10641218495047e 0x2ba06ac1a3049e)) (q (w 0x574198862b05ba 0x1c2c165855b024a 0x155431383c106b6 0x106424281a301aa) (w 0x23c25e40af849e 0x2be12780af011f 0x135a06ac51f0485 0xd6c2c2815d02da))) (q (q (w 0x93c27880d5092a 0x3560098033015e 0xd6c27983310b5d 0xcc057812306fe) (w 0xb02078c0d50026 0x4262aa84d30056 0xcc06a80af0089 0x1e0c26c40458026)) (q (w 0x133a085c23f0676 0xd6c022810b01c2 0x3540788083092a 0x4c01980af049e) (w 0x20e17b83c6808b 0x125409b812d0212 0x11435582af0b0e 0xcc009824f015e)))) (q (q (q (w 0x1fc30140338912 0x8ec2d440458386 0xa4c3318255003a 0x1141378231051e) (w 0x116101835b0dce 0x15bc1ad8105045d 0x15c1ef872708fa 0xcc00082030026)) (q (w 0xcc0008013008a 0x1672022c0130aee 0xb2c13786150baa 0x17dc1f586f5068e) (w 0xedc1dc832f074a 0x5742e985eb0762 0x15bc1ad81250d86 0x411f872708fa))) (q (q (w 0x125437180330026 0x4c2bb81a3008a 0x182022c013084a 0x1d402f85b9004e) (w 0xe041808561094a 0x15b41db83eb0762 0x12041ad86c30926 0x1140d180130db6)) (q (w 0x4c21280130aee 0x1fc10e822e808b 0x4c1ad811d0ade 0x11602280330832) (w 0x12f203ac06b0dcd 0x15c03a80130e86 0x11602280010066 0x1252057c07f01f9))))) (q (q (q (q (w 0x120409680af06ae 0x401981a3008a 0x7419782848067 0x80c11d86710686) (w 0xcc24440458bce 0x109206ac3670067 0xd7401940e186ce 0xa240c4825481e3)) (q (w 0x4c0704105850e 0x35404740e18066 0x3a2047c013049e 0x15c000808f00ea) (w 0xfc132408f81e2 0x42e0dc82668213 0x35404780130d55 0x4c06a8586823b))) (q (q (w 0x1e4409681348263 0x4cc1ee85a08267 0x125408e802b0262 0x23c12780d5055e) (w 0x23e00980f101c2 0x3562f381050215 0x4dc2d0815d0549 0x47406a84950b0e)) (q (w 0x3c4047807506ce 0xcc009800100ae 0xd9c0e5400181c2 0x400985030066) (w 0xce09683fa8003 0x167c26840758096 0x356000875e811f 0x91422640e186b6)))) (q (q (q (w 0xf438a813881e3 0x18a4214812d0772 0x5742df83310d32 0x1daa082c4e90eda) (w 0x2b4268410b807a 0x1742056c3050aba 0xec407a82bd0736 0x4e429384c90e12)) (q (w 0x41405f810b015a 0x16fc3b5833102ba 0x38400084e90eda 0x12dc2a640ad861a) (w 0x2fe278858502ba 0x17f40a4848d06a5 0x18e41d883b3074a 0xb8417382e90166))) (q (q (w 0x57405f810b837e 0x415184f10b0a 0x1d8c01e80c8817f 0x38405680bf0002) (w 0xec415e87788193 0x1334096856d0e26 0x185c0ae83310a8e 0x2fc00080c9007a)) (q (w 0x2fe24280e1015a 0xa8c05f81bf098d 0x1a1a05fc0ad0002 0x2de0ae8331016e) (w 0x133c092815d023d 0x156c2a183d704ca 0x38405f84e50ab2 0xd3c067810c8193)))))) (q (q (q (q (q (w 0xec41d983a50bfa 0x9ec13c80c90ba6 0xb642a183d7016e 0x5742ac8331061a) (w 0xc1c27280e10ab6 0x42c00080bf0aa6 0x2fc272855b02ba 0x38400082a3015a)) (q (w 0x3842c480ad81aa 0x2b40cc40b78002 0x87c06640bf8002 0xecc0238043004e) (w 0x15b413283dd0c52 0xf404780f5025a 0x2dc0ae80bf0662 0x1c5c00080ad0ee2))) (q (q (w 0x1d7c1b38001015a 0x98c38780438002 0xb32023c0010086 0x39424a40ad84fe) (w 0x77c32184c50342 0x112c0fa824b077a 0xaec0208651037e 0x107c28a84db007e)) (q (w 0x1032020c0430002 0x4bc04240b78b7a 0x52c3398341001e 0xe141d386090b36) (w 0xc8415c805f0706 0xeb40af8161016e 0x9d401e84c501ea 0xbfc19884db09fe)))) (q (q (q (w 0x19fa007c501060e 0xea40a5826f074a 0xba401e84c501ea 0x6fc17382e10166) (w 0xa8c020800f09f6 0x141c023833109b6 0x4021841f0a2a 0x10c00082630dba)) (q (w 0x1061b38552801f 0xd1a021c2eb0241 0xaac1a7404782b6 0x127c3b74085855a) (w 0xe0430483e504be 0x2de02f82750706 0x2fe2c2835b0f01 0xd741ad803d0b45))) (q (q (w 0x2fc03a86f28193 0xd6c32e84850002 0x1d600080bf0192 0x3261b3803d0ab5) (w 0x32426c842f0229 0x2fc2ba82f90b06 0xb5203ac00100ea 0x24402140c9807e)) (q (w 0x1e5418886f3024a 0x8fc1f78389078e 0x12541ae85a3008e 0x14ac25d8319035e) (w 0x2fc02b806b06b6 0x10e00780750002 0x35c22d803f0d59 0x12fa035c5210566))))) (q (q (q (q (w 0x13640968175027e 0xee41c483a3007a 0x1254213804707de 0x162417c858300d6) (w 0x1d402185750eda 0x12140078001017e 0x63c32a81528087 0x10c1a483e080d7)) (q (w 0x15c41d94075801e 0x1c5c01e808f0ada 0x403a81990ee6 0x1214021815d001e) (w 0x1cd432e409186ce 0x10c24280010122 0x2fe06481728123 0x16e02d803f081d))) (q (q (w 0x125411f80a9017d 0x23c07e856d025a 0x1d41508717007a 0x57400080570346) (w 0x3c04884850086 0x80418c400f86ce 0x10c1a4800f0c22 0x6a2000c4890002)) (q (w 0x3e119823703fa 0x1a021c5a700b5 0x1aaa003c3cb03ea 0x194202dc0bd06d2) (w 0xa401f85b9000e 0xe242fb806100be 0x16c02383ef07ca 0x11fc24a81d7056e)))) (q (q (q (w 0xa5c05e84cb09ae 0x73417a84aa800f 0x8ac14c81f70012 0xcb2004c6770202) (w 0xad4181800906d2 0xa62014c297092a 0x194202dc6770efa 0x52c192803f03ea)) (q (w 0x11f42c680dd0536 0x7cc18582e480eb 0x16c11e807501b6 0xa416c80470ace) (w 0xf541f28313014e 0xe9c203859b06f6 0x86c1c183850702 0xac0eb82b7095a))) (q (q (w 0x1e00380f5092a 0xa6003836b0521 0xf8c24e80670029 0x1c01481bf00ae) (w 0xbdc1b483c6800f 0x5415a8186802b 0xa40df805c8053 0x10a003c1d7000e)) (q (w 0xa60df8047047e 0xac00a84eb0dda 0x125400384f10986 0x181419b4007817a) (w 0x13c407384f2802b 0x106c1d0811901ea 0xd7c00a801d06fa 0x1afc34580950596))))))) (q (q (q (q (q (q (w 0x179c240823b049e 0x6ac31780bd000e 0x2f400380af000e 0xc4c0538008800f) (w 0x166c1bd83d507ca 0x12b433683850702 0x1baa004c0f50056 0x3a003c00706d2)) (q (w 0xf0c13e400f831e 0x11fc26b84cb099a 0x160200ac297017a 0x32a021c54b0516) (w 0xbf4004864b047e 0x125400a804305ee 0x260eb8297017a 0x16040f081d50879))) (q (q (w 0x6440d585e7079e 0x12040f982af049e 0x1c15b80bd0012 0x67422240098b8e) (w 0x7d41ec820b0ce6 0x9d43b785e107ca 0x13343a6835f09b2 0x1c05e86ab0996)) (q (w 0xb5c2e24015852e 0xa5c2a485a1065a 0x10c20482008087 0x125400a80bd06be) (w 0xad200ac009000e 0x54157829f0106 0x261b484850012 0xd7c06183db0925)))) (q (q (q (w 0x1c00486fb0096 0x12741b480090d9a 0x6540c581e2800f 0xdac00340098322) (w 0xad42aa400786ca 0x1c2af85a2802b 0xec035400786d2 0xee0a981a5031e)) (q (w 0x1e1d7836b000d 0x68c24c80710305 0x1c00880548087 0x1e1b4864106d2) (w 0x146c28884190a69 0x163a003c369000e 0x11f2008c23b0bce 0x4421f404b8cc2))) (q (q (w 0x1b2405183408023 0x10ea02ac0f50662 0x11f202bc57b0282 0x38c23e405b8182) (w 0x19e077847c80bb 0x11f2035c0a108f9 0x36c36240718cb6 0x2460f3847c80eb)) (q (w 0x11f2050c6d508f9 0x1c8423e40a38382 0x2a606d858c814f 0x11f204ec09d08f9) (w 0x36c06940af8dae 0x3060a7847c817f 0x11f2061c1fb08f9 0x3b423e40c98e66))))) (q (q (q (q (w 0x1be037847c8197 0x11f2066c50d08f9 0x175c23e40cf81d6 0x356120847c81a7) (w 0x1d3a046c0db0119 0x1f423e40db81b6 0x386114847c80fb 0xa7a071c1910a39)) (q (w 0x45a072c29b0eae 0xdac00340e7858e 0x3ae1f58046800f 0xd6c00380010e39) (w 0x2cc174811a81db 0x2ce0df82e705c2 0x11ec0ae84f90c51 0x3bc059861881df))) (q (q (w 0x57407a82a30c66 0x3b4232846308f6 0x1c000810f0f1e 0x11dc233853881db) (w 0xbe407680070002 0x3b6003800108e6 0x1d7a077c0070da5 0x1c1b640fd86b6)) (q (w 0x93401d410181fa 0x45618380c28217 0x9da08bc0070911 0xfc431f83b701d6) (w 0x3ae096845b0c3a 0x151a08cc0c301d9 0xcc402a80b30e82 0x58a059c2a301ea)))) (q (q (q (w 0x99c22a803f04de 0x145c0df82b301ae 0x163c018810a81af 0x23406b85470ede) (w 0x151a046c517092a 0x23411f8047073a 0x166c1f583070166 0xe6c1d284050bfa)) (q (w 0xec41d983b5076e 0xb7c0bf856d02ba 0x40407e80ed0232 0x1db4046c117025a) (w 0x1400d40b381fa 0x51c1b882810942 0x9941ee80550d92 0x4b400380f5020a))) (q (q (w 0xec420283a50736 0x17f404283b50b36 0x1560ae856d0766 0x15406bc0e30a71) (w 0x23427481010166 0x6202ac0fd022e 0x17ac1d882150bee 0x6609681750c7e)) (q (w 0x1542a981150ed5 0x1d7a02ac1a301da 0xc8202ac05506ce 0x612046c2ad054e) (w 0x42c22040b38092 0x4341d2869281db 0x1541b0875e81fb 0x154004824880ab)))))) (q (q (q (q (q (w 0x94c19d80a48013 0x118c087847908c2 0x1c02a801308ca 0x8440e880fc814b) (w 0xcec21586290762 0x11ec319856d02ba 0x11e418682d906b6 0x20439240fd81ea)) (q (w 0x40c1c883950136 0x118c07e84648137 0x4c087847908c2 0x3f6004800700aa) (w 0x18e03181090bc9 0x179419d82470859 0xdc2080c063025a 0x10140e881470036))) (q (q (w 0x10ac3148021074a 0x57413283dd0762 0x15442ad856d0662 0x18c08084370936) (w 0x1792010c12d01ea 0x4b411f80638676 0x15b4111833a8203 0x1254080855b0207)) (q (w 0x4b407a835b0042 0x1400b809a8043 0x1b2438f814700e6 0x7bc1d8839b074a) (w 0x841ad844902ea 0x15415b82d9025a 0x121407a8009000e 0x64a002c11701fa)))) (q (q (q (w 0xdcc0258071034e 0x15640f881ed0a5e 0xadc16c80050ace 0x3f4004830d00aa) (w 0x152002c00906ce 0x25416240098492 0x174411280e50ea6 0xe6c2fb84050b36)) (q (w 0x7e40bd83b1076a 0x81a00bc12d01ea 0x101404b4021837e 0x5841f783e50746) (w 0xcc425a876f02be 0xd6c34b850909f6 0x13fc24382b705b2 0x13c1f6404b81ea))) (q (q (w 0x13ec225804f837e 0xd6c28484b30d3a 0x187c129804b092a 0x2400284fd0612) (w 0x4c232850709b6 0x22025c00700aa 0x138a025c04b06ce 0x16941378275063a)) (q (w 0x48c1ad84f30662 0x13c41bf84e509be 0xd6c0044071800e 0x11bc0528468812f) (w 0x4e00380550026 0xe940a280dd0ba1 0x14c41d8815d0736 0xc2408780070272))))) (q (q (q (q (w 0x179c11d80628137 0x13c2a74063825a 0x156c3c580eb002e 0x18c24a8103092a) (w 0x3d402a812d0136 0x68c00283090026 0x1540878071012e 0x14184804b0012)) (q (w 0x18a2002c00906ce 0x38c002400984de 0x102429c8248800b 0x1602a8005021e) (w 0xd84071820106b2 0xd641004005800a 0x1c00086328027 0x12e0028318802f))) (q (q (w 0x13e00380010c25 0x15600280070871 0x1092031c3870929 0x143b240718186) (w 0x26e0028586812f 0x31a052c07f00e9 0x155206ec01d0ca6 0x4dc17b812d04b2)) (q (w 0x12c0028055084a 0x11dc002807081c7 0x38c3b280070002 0x95c2f34071800a) (w 0x3961ac807081c7 0x39607280050b41 0x4ac00f85450a91 0x33421d868d08ea)))) (q (q (q (w 0x146421280e3044e 0x12c07282f700c6 0x1404d807101de 0x18c06183ae80c7) (w 0x1d941e38005084a 0x1c61ae8063800a 0x193c00280dd00d9 0x15c073834480db)) (q (w 0x20c24a853b0876 0xe6c2fb859b00da 0x15b430683b1076a 0x10942d081370c9e) (w 0x402581330c26 0x18c04d810f000e 0xd8c002807100aa 0x31a025c09700c6))) (q (q (w 0xd6c02540558c9e 0x18e002834a80af 0x30a036c4010561 0x12e423280718606) (w 0x1c00080050a06 0x16c40388462812f 0x14003800109d6 0x1b0c061847a80e3)) (q (w 0x19431882c28137 0x1b243238145012a 0xed41cd83a50b36 0x403185d30762) (w 0x3d4002824f000e 0x334348409582ba 0x43c04a878f025a 0x14003800100c6)))))))))) (q (q (q (q (w 0x10ac0e8801a812b 0x194198869906e2 0x5140a3808d00e6 0x10142fe86c90c8e) (w 0xecc016839b074a 0x142e983dd0762 0x57407a80070002 0x4b406186908037)) (q (w 0x25424a801b0f1e 0x1402b810f0136 0x1c404b80070002 0x18dc129833a8037) (w 0x1c9c312857d0af6 0x25c038801b0606 0x18c02b8005000e 0x12e406184648037))) (q (q (w 0xb60038001000a 0x142d880c308c5 0x1b0a032c0070002 0x11ec00280570186) (w 0x1c6003800100ae 0x640d080a703c9 0x11414c8495039a 0xe6c2cd83eb08da)) (q (w 0xec41da83b7073a 0x11bc30d85d304a6 0x43c3c7847908e2 0x1c0008063000a) (w 0x194038815d0036 0x7640db4019805a 0x97c12e800d05b6 0x128c1c681f5079a)))) (q (q (q (w 0xd4c11d8245039e 0x74c27782750ede 0x360ae80850062 0x1a4412387050eb9) (w 0xcbc13783fc8063 0xe742f5829909de 0x17f41f5800d0062 0xecc1db83a507b2)) (q (w 0x1a44096856d0762 0x57408780cd0aee 0x1403c8054801b 0xe2a018c0190122) (w 0x7d4112838d03b6 0xab419783a50b3a 0x5dc13f828109de 0xe742f583b104de))) (q (w 0x1ca4096856d0c7e 0x125401885770d22 0x1c40ae8019001a 0xadc002802d00ca) (w 0x2c0630036 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136352328269855),(1,1917034),(2,1117015865372893230),(3,1581242),(4,8154023894309080105016),(7,69823546725035202713952406),(8,9150593980686123450457),(9,136905305710786),(10,128657894416490),(11,9298276008122387439731),(13,1117015865373384759),(16,8670956120623520366707),(17,171),(20,581898014790249665552722419734),(23,136352462463135),(25,544971292730974234),(27,963870936175665182),(28,14161666199),(29,7933054828629255012505),(30,126456119107681),(32,132506587021408),(33,74961444159536328046469198),(35,106394143082204136831983703),(37,16107651127),(39,1117024664688214174),(42,8634008573884658606126),(43,16980066359),(44,3394610782210705539094),(45,129205167022126),(46,96768433111086),(49,15436562487),(51,132504104607790),(52,1017928977057489010),(53,127005875298350),(54,2535578530763325079245737358065698),(55,9298240006267967332398),(58,8523413693780991590447),(59,194620672491619),(60,1589415),(61,1589419),(62,8523233532199884972078),(63,227),(65,1966187),(67,1589417),(68,1589421),(69,1589429),(71,128658296979510),(72,113812541005870),(73,98967590625448),(78,1085468126920122414),(79,614090802672497257325397401631),(80,106664440447022),(81,8670987648019868377134),(82,1040449725315596335),(84,8670987648569691291695),(85,1058448727105191982),(86,20771641865699894035115444214281109538),(87,13020561454),(88,9150666051479267647654),(89,262473514831676750677806407707),(90,12987070844371909402653),(91,64985297390511716848361498),(92,10994736881380184383498),(93,102815948431406),(94,1581239),(95,1053948977983209519),(96,7158187983745028677678),(97,13892837422),(98,614090803705735646922769580078),(99,1053944578527313966),(100,1040438178900009006),(101,1085466478256726062),(103,8892366574258851520558),(104,8670956116774760235165),(105,12550660142),(106,9187559541825710022702),(107,136355617005682),(108,1042382087327481035551121268758),(109,127006680727599),(112,74962256293696170202390574),(116,138555109687410),(118,5111699596906551970772846639988760),(120,63140865400600512910112788594914197593),(123,136354878382177),(124,102816485367922),(125,12550856818),(127,842273197286178931),(131,1346594981489491974),(133,64987400675173820775186546),(148,511804786775564539325184919354517529919522),(157,1117024664486863007),(170,8080516178031825715357),(186,1441218405574606903),(193,309521584070576447407985901602),(204,136355147202680),(209,2031736),(226,2810231492345568855069737275295586036127883290),(256,138554573152450),(258,794811307032386466852062593050),(260,8523377664983972364403),(263,69955653855569445169670854628402978838),(267,128655745876015),(268,1121528813870399654),(272,1139528917520367730),(275,9187518998432672481474),(279,1135043458559803506),(289,1040455773166624962),(292,136355549864130),(293,986399382491603098),(295,15705333875),(305,131956831944768),(330,127005942538286),(337,15436898419),(358,299613227610234533879222730786),(360,136905372786883),(361,1085494518957400233),(374,1139543212648317098),(375,1085496716705767594),(376,1139539912234213546),(377,128655074705455),(392,544997683224911928),(395,1085494518957351078),(396,16108044518),(397,41875712444610676883501047702744580152),(403,16376160370),(404,134155586650226),(405,132503030833198),(410,15772426434),(411,127008023109826),(412,14315123789751604543522),(419,1585333595798208599),(421,1917158),(427,391848905467682847),(439,14351814606019314769930),(440,13651153631026661179442),(448,3383583),(452,3547423),(460,3383599),(461,3383607),(471,1294366),(477,4464634540573453680696),(479,1884262),(483,1966192),(488,1058470170803527726),(489,9150593972441799458873),(490,3449175),(492,3383643),(507,1445719259778662482),(509,35737886253082),(514,3383667),(515,3416435),(520,27649384508),(523,23689682970),(527,128658297061440),(533,4612208495362153349176),(538,8043600154838469697559),(547,9150404801458388541468),(551,9298086840439994327101),(552,9298276019114752237646),(555,11807051246232075632705),(559,74961665822243221166874646),(576,1490998),(580,1572928),(585,1687630),(586,1753174),(590,1835104),(598,157236001693727),(600,1135006073687965820),(636,9298167939323516395550),(645,15034073283),(661,16108011726),(667,1666451723256750181),(668,1117025214511202418),(687,1966177),(693,131955221053470),(703,9298239943588489093232),(708,138554170458236),(709,15772237994),(716,19260776504),(717,3449209),(721,131956832206944),(722,4464634536726975152184),(729,16980549738),(730,14942272545964605792262),(743,1589427),(751,37783396492990289057349692),(754,2064508),(758,117651435413527),(759,13020659899),(766,3416445),(772,3416411),(783,113262583087151),(784,15503745190),(785,35737886253078),(786,128657893621807),(788,4612208486566060326968),(793,9298275992726473170974),(794,194071923007543),(795,9150639008432972570679),(797,175929981149239),(798,16107815009),(800,16107962574),(805,9150593986729276547159),(806,132501755330590),(807,113810124955694),(808,1058466323049865370),(811,128653464035358),(829,7600770169994775822358),(830,4612208495364301086808),(833,1062978719843835950),(834,16108011567),(836,1058472920455176397),(842,127007486197961),(843,1058472920723677391),(845,19194404895),(847,12618090910408166268950),(863,1040455773166624934),(879,76171477238698530483658866),(882,15436726319),(885,1966286),(889,131956831862838),(891,1835121),(894,13826023521),(896,132501755133982),(901,13020627127),(904,131954348261472),(907,128658297323616),(908,842273747646120104),(910,131956831666206),(913,15705358383),(915,15705161775),(919,1058470171944542402),(931,16107814959),(938,9150512902143969075257),(940,9298212975316300472413),(941,1966127),(943,1966310),(944,138554572242991),(946,16108044335),(951,1585335794821455960),(953,128658297274458),(962,1044962122311065646),(965,9298276029016866521177),(973,126454440779806),(975,131954280759343),(976,1499200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x43c00280db01d1 0xd9c031801b00ae 0x1e410c40058096 0xd84002400d80fe) (w 0x322002c4810096 0x1bdc1e34019824a 0x188407080c48037 0xd8c3af800500d6)) (q (w 0xd8c027802d8036 0x1ac01680550036 0x1200dc75f000a 0x1c0008479007a) (w 0x6c00380010e02 0xb6061801b06c2 0x1f2018c0910a71 0x140168697006e))) (q (q (w 0x18a41b384f8806f 0xdc00c847b02ba 0x18843d08463002e 0xd6c003800100d6) (w 0x30c002802d0036 0x57409283ba8033 0xd6c23d80170e16 0xb2c31087a10036)) (q (w 0x1ac00c824f0f0a 0x118c23c802d000a 0x31c32780070002 0x14016806b0032) (w 0xeba00bc01b06c2 0x41d740198062 0x6402a8031800e 0x5c03580070002)))) (q (q (q (w 0xd84002801b005a 0x6634280178036 0xc1c2b9803d0081 0x660028019002e) (w 0x82200dc75b002d 0x644017402d806a 0xd601880170152 0xd4018802d0031)) (q (w 0x1401780308033 0xb40218520805b 0x125401a835b03ae 0x127400d80050032) (w 0xa00cc01b01ae 0x5e00c80170606 0x5e00b83670035 0xca200cc689044d))) (q (q (w 0xc6193807f0b9e 0x5e00b83610035 0x1902006c2d10019 0x5c2b5401b802e) (w 0x14aa000c0070002 0x4ec0024007802e 0x6c1b180070002 0x1272002c3610003)) (q (w 0x6e0d18007807a 0x1422002c0050059 0xb628384fd016a 0x1428880170df9) (w 0x4f4000c00106ce 0x5e31d8572800b 0x40df807f07a1 0x201ac3190c82))))) (q (q (q (q (w 0x3e4000403781fe 0x12e02d8000808b 0x2027c0510001 0x534000405180a6) (w 0x136026800080a7 0x202ac1510001 0x1405c405782ae 0x16e05d8000800b)) (q (w 0x2031c0a30001 0x1c6400040658dbe 0x1ce2f7800080e3 0x203ec0bf0001) (w 0x1a0c000408582aa 0x24607d8000811b 0x204ac0c10001 0x33c000406f80de))) (q (q (w 0x26e0698000812f 0x2051c0d50001 0x1a400040a78156 0x23418a80a08003) (w 0x1a601180350546 0x5ba046c07f05d9 0x19c046c08d0116 0x15402b804f012a)) (q (w 0x11406580a0812b 0xd404b8069012a 0xcc24040458046 0x19e03383af0912) (w 0x152022c0450695 0x2841958071011a 0x2f4025809d010a 0x66401e871680d3)))) (q (q (q (w 0xd4022806906c2 0xf60258318806b 0xf4022c5cf00ad 0x1bcc019826280d3) (w 0xfc037835f0e3a 0x1a418c82a30346 0x1a61af82008067 0x882037c5cf00a9)) (q (w 0x1254008803b0b9e 0xf1c1ab831105f2 0x1c743798263025a 0xcc03481a305e2) (w 0xc64034836d007a 0x28a008c5a30c7a 0x4618c801100fe 0xd341a082810159))) (q (q (w 0x59c0b285fd0b36 0x5ec21583b3076a 0x153c27d8331025a 0xce26684970a8e) (w 0xfc11a81dd014d 0x6d412e826103ea 0x1a6c02580368077 0x4b40bd83b10702)) (q (w 0x7401d403d8a12 0x12541c483d900c2 0x8ec11f84290846 0xcc413a867d069a) (w 0xec01e84d88077 0xb9c17483690066 0x68c1ad82a305c6 0x42c21a40338096)))))) (q (q (q (q (q (w 0x12541c08061003a 0x4b40bd83570762 0xbbc266836909f6 0x7c076403b8096) (w 0xec41c08061003a 0xf6284812d02f6 0xe403f8001045d 0x68c01e8001816e)) (q (w 0xe60258045007e 0xf943b781c50a11 0x125411f84ad0702 0xd6c17783690072) (w 0xcc01d8045007e 0xd4008804b0346 0x11401f80008073 0x105c1a340018096))) (q (q (w 0x136413a8001092a 0x11401f803b0072 0xd4008835b0066 0xd841d7804b0346) (w 0x9e416640018022 0x166c1a6834104f6 0xed40b381650bfa 0x13f40bd842b0766)) (q (w 0xcc4174836907a6 0x126c2a982a305c6 0x68c2a1835b0ab6 0x42c21b40338096) (w 0xe04030801d003e 0x5ec1ab83b1092a 0xcc1b483d309fa 0xd84267804b05de)))) (q (q (q (w 0xd4008800108de 0x403f80628003 0xd6c0084001806a 0x18a40ac80728067) (w 0xcc413a841f025a 0x6643b9858906d2 0xd400080330022 0x81201cc001011e)) (q (w 0x5ec0ac803f00a6 0x4b403d806f008a 0x16241b48275083e 0x4401a81990ee6) (w 0x23c01c80330002 0x1c5c00883610002 0x156400380018002 0x157a000c00101ee))) (q (q (w 0x26c24e800106c2 0x1e03d80448003 0xd9c100835d0001 0x41b383190002) (w 0xa008c2490003 0x19c05740338106 0x4400381a3007e 0x1ac0588294800f)) (q (w 0x46000800700fe 0x93c169808b0125 0x1c008804b00b6 0x1fc18b40358002) (w 0x44035803500ba 0x19201ac001000e 0xd6c01a829500fe 0x600080070022))))) (q (q (q (q (w 0x2003c07b006d 0x41b080330026 0x4634280018136 0x4e07981270225) (w 0xd02019c3690021 0x16d42a3403580da 0x7d403b865107e6 0x44420283710642)) (q (w 0x5ec31183fb0762 0x128437282d90132 0xde0968331060e 0xec4209803502e9) (w 0x59c3144035825a 0x1041b782750672 0x17c03080130092 0x1b9401b872f0a8e))) (q (q (w 0xe6c1c0812d0546 0x15742ba8331006a 0xc3400083070942 0xd618384d08027) (w 0x37a01cc3610021 0x5ec1d88399006e 0x41c0024037825a 0x20401280270016)) (q (w 0x4c03083fb006e 0x40bd83b10702 0x11cc25082d90022 0x140401c8573025a) (w 0x441ad85750066 0x2002c001060e 0x1600284d1060e 0x1600287230001)))) (q (q (q (w 0x17f413a80f10edd 0x2e1c083e50706 0xe041d88361002d 0xfc019850100be) (w 0x160008307000a 0xd4002879b0001 0x1600086850002 0x4e23b82fd0001)) (q (w 0x1d1c000401786b6 0x27a019c35b004b 0xd7c3cf403585fa 0x201bc35b0002) (w 0x5c1ac8033006a 0x187a00bc35b006e 0xce012800106d2 0x92c135844f0011))) (q (q (w 0x14c4007819b037a 0x7d41fb817a8013 0x149418d823b0466 0x16d41f9836700ee) (w 0xb6415b80090a46 0xfc29784510922 0x10c42cc85ed00be 0x19ec00e801f004e)) (q (w 0xd8401983090eaa 0x9400b80050002 0x2418484688013 0x1c9c00040098002) (w 0x2004c009001f 0x13c22b401d8ec2 0x2cc12e401f8042 0x8613a823d00b2))))))) (q (q (q (q (q (w 0x1a7c01083630aad 0xec400f854b03f2 0xe141c0860907aa 0x125401584ad0706) (w 0x158c282809f0032 0x75c00082d905fa 0x240008765003a 0x1c4200cc005002e)) (q (w 0x7e1b285810052 0x7c2a5800b0e21 0xcdc24a802b095a 0xbf42b185810afe) (w 0x7400082d906ca 0x5c00c80010eca 0x22005c0050012 0x161200cc005066e))) (q (q (w 0x76284878b01b2 0x104200fc02d0895 0x7c311844702d2 0xd9c34a80d1003a) (w 0xf941c2802b037e 0x12541b084ad0702 0x7e4010845e803f 0x14dc304801d0c96)) (q (w 0xac1078383080e 0xd9c24a84ad070a 0x75c00c8361003e 0x5c004800b05b2) (w 0xda4005401d800a 0x18dc311401d803a 0xd8400fc3030a06 0x1d424a802b0016)))) (q (q (q (w 0x14004801d049e 0xc0c00a40218002 0x84000801d06ce 0x4e009800b8016) (w 0x177c2d2816b0251 0x110c1f482830b36 0x11e4068823f008e 0x1a54235846f0c66)) (q (w 0x6fc34b836706c2 0x11c422e8009056e 0x2c002801708f6 0x1932002c013061a) (w 0x240eb846f0306 0x4c00b847b08ba 0x14236801908d6 0x195c00983670016))) (q (q (w 0x1624080010016 0x2624983090001 0xd84005c75b0001 0x5619a801a8027) (w 0x5400bc3370011 0x1c8a002c013000a 0x24002824f0486 0x8c2c540058002)) (q (w 0xd6c2f24015837e 0x64021849c8033 0x75c00a8367092a 0x24002800b0026) (w 0x1600083030006 0x2c0028361005d 0x10c24a4007800e 0xbb425886bf001a))))) (q (q (q (q (w 0x22403c83bf0006 0x1fc03d80870116 0x1c0028051093a 0x418383030612) (w 0x2a001c00b0012 0x14e4001c00306ce 0x1e10b8000800b 0x2a004c00301d1)) (q (w 0x16cc018400d86d2 0x5616c80030402 0xc00a83610a71 0x1254015801e802b) (w 0x540098001002e 0x1c8c00a800105e6 0x2441d780150002 0x1412440138006))) (q (q (w 0x2c1b08007000b 0x4052800e800f 0x4028807c801f 0x1d6431a8346802b) (w 0x5418186250af6 0x14003800f092a 0x2c1ad848106c2 0x600880130002)) (q (w 0xd84004400586b6 0x61ae80050002 0x15c02a804d02dd 0x173c03d80890116) (w 0xc04880130002 0xe0c58001801a 0x2002c18d0001 0x637583670a16)))) (w 0x14000800303bd 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h61 h67 h69 h73 h95 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2096,Z3820,(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 Z890 18),Z2343,Z3984,(R u18 Z890 18)⟩,⟨(R Z1286 u73 73),(R u63 (R u55 Z2820 55) 63),Z4073,(R Z1286 u73 73)⟩,⟨Z1659,Z3460,Z4163,Z1659⟩⟩,⟨⟨Z520,Z2170,Z3868,Z520⟩,⟨Z961,Z2537,Z4005,Z961⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),Z4102,(R (R Z1392 u95 95) u123 123)⟩,⟨Z1746,Z3578,Z1746,Z1746⟩⟩,⟨⟨Z621,Z2230,Z3939,Z621⟩,⟨Z1064,(R (R Z2641 u119 119) u123 123),Z4032,Z1064⟩,⟨Z1455,(R (R Z3093 u59 59) u64 64),Z4123,Z1455⟩,⟨(R Z1900 u69 69),Z3635,(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩,⟨⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R (R Z2300 u47 47) u61 61),Z3964,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨Z1167,(R (R Z2747 u119 119) u125 125),Z4054,Z1167⟩,⟨Z1509,(R u128 (R u127 Z3295 127) 128),Z4143,Z1509⟩,⟨(R (R Z2006 u104 104) u111 111),Z3745,(R (R Z2006 u104 104) u111 111),(R (R Z2006 u104 104) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2115 u73 73),Z3837,(R u1 Z104 1)⟩,⟨(R u82 Z902 82),Z2357,Z3988,(R u82 Z902 82)⟩,⟨(R u82 Z1323 82),(R u63 (R u55 Z2826 55) 63),Z4078,(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3467,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z530,(R (R Z2193 u47 47) u59 59),Z3879,Z530⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2557 18) 34),Z4010,(R u18 Z985 18)⟩,⟨Z1398,(R (R Z2960 u123 123) u125 125),Z4109,Z1398⟩,⟨Z1780,Z3593,Z1780,Z1780⟩⟩,⟨⟨Z633,Z2250,Z3945,Z633⟩,⟨(R Z1075 u69 69),(R (R Z2646 u119 119) u123 123),Z4038,(R Z1075 u69 69)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3177,Z4128,(R (R Z1471 u31 31) u61 61)⟩,⟨(R u34 Z1910 34),Z3644,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R (R Z2325 u111 111) u125 125),Z3969,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2753,Z4059,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1516,(R u128 (R u127 Z3299 127) 128),Z4151,Z1516⟩,⟨(R u40 Z2013 40),Z3760,(R u40 Z2013 40),(R u40 Z2013 40)⟩⟩⟩,⟨⟨⟨Z346,(R u34 Z2128 34),Z3854,Z346⟩,⟨(R u82 Z910 82),Z2363,Z3993,(R u82 Z910 82)⟩,⟨Z1355,(R u55 (R u40 Z2865 40) 55),Z4086,Z1355⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3505,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z545,(R (R Z2217 u111 111) u123 123),Z3928,Z545⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2583 82) 98),Z4016,(R u82 Z1011 82)⟩,⟨Z1404,Z2966,Z4113,Z1404⟩,⟨(R u98 Z1828 98),Z3614,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z654,Z2256,Z3951,Z654⟩,⟨(R u82 Z1103 82),Z2678,Z4044,(R u82 Z1103 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),Z4133,(R (R Z1495 u95 95) u125 125)⟩,⟨(R u34 Z1922 34),Z3697,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z830,Z2330,Z3973,Z830⟩,⟨Z1235,Z2787,Z4063,Z1235⟩,⟨Z1606,Z3318,Z4155,Z1606⟩,⟨(R u40 (R u8 Z2026 8) 40),Z3765,(R u40 (R u8 Z2026 8) 40),(R u40 (R u8 Z2026 8) 40)⟩⟩⟩,⟨⟨⟨(R u1 Z421 1),(R u98 Z2148 98),Z3861,(R u1 Z421 1)⟩,⟨Z934,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3998,Z934⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2908 u104 104) u119 119),Z4094,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1732 98),Z3536,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z2222 u111 111) u123 123),Z3934,(R (R Z562 u67 67) u73 73)⟩,⟨Z1048,(R u55 Z2595 55),Z4025,Z1048⟩,⟨Z1427,Z3017,Z4118,Z1427⟩,⟨Z1880,Z3619,Z1880,Z1880⟩⟩,⟨⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z2275,Z3959,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨(R u82 Z1115 82),Z2700,Z4049,(R u82 Z1115 82)⟩,⟨Z1500,(R u128 (R u127 Z3291 127) 128),Z4139,Z1500⟩,⟨(R u55 (R u40 Z1961 40) 55),Z3733,(R u55 (R u40 Z1961 40) 55),(R u55 (R u40 Z1961 40) 55)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z2335,Z3979,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1268,(R u63 (R u55 Z2811 55) 63),Z4068,Z1268⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3328,Z4159,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2076,Z3800,Z2076,Z2076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z2102,Z3824,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u18 Z891 18),Z2345,Z3985,(R u18 Z891 18)⟩,⟨(R u18 Z1297 18),(R u63 (R u55 Z2821 55) 63),Z4074,(R u18 Z1297 18)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3462,Z4164,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z522,Z2174,Z3873,Z522⟩,⟨(R Z964 u67 67),Z2538,Z4006,(R Z964 u67 67)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),Z4104,(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z1769 u36 36),Z3579,(R Z1769 u36 36),(R Z1769 u36 36)⟩⟩,⟨⟨Z630,Z2233,Z3940,Z630⟩,⟨(R Z1070 u69 69),(R (R Z2642 u119 119) u123 123),Z4034,(R Z1070 u69 69)⟩,⟨Z1464,(R (R Z3094 u59 59) u64 64),Z4124,Z1464⟩,⟨(R Z1901 u69 69),Z3639,(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R (R Z2302 u47 47) u61 61),Z3965,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),Z4055,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1510,(R u128 (R u127 Z3296 127) 128),Z4145,Z1510⟩,⟨(R (R (R Z2008 u104 104) u111 111) u119 119),Z3756,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2008 u104 104) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z2116 u73 73),Z3840,(R u1 Z211 1)⟩,⟨(R u82 Z903 82),Z2359,Z3990,(R u82 Z903 82)⟩,⟨(R u82 Z1329 82),(R u55 Z2829 55),Z4080,(R u82 Z1329 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3488,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z531,(R (R Z2195 u47 47) u59 59),Z3881,Z531⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2560 18) 34),Z4012,(R u82 Z997 82)⟩,⟨Z1400,(R (R Z2961 u123 123) u125 125),Z4110,Z1400⟩,⟨Z1789,Z3595,Z1789,Z1789⟩⟩,⟨⟨Z634,Z2252,Z3946,Z634⟩,⟨(R u18 Z1081 18),Z2647,Z4039,(R u18 Z1081 18)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3196,Z4129,(R (R Z1473 u31 31) u61 61)⟩,⟨(R u34 Z1911 34),Z3651,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z804,(R (R Z2326 u111 111) u125 125),Z3970,Z804⟩,⟨Z1212,Z2776,Z4060,Z1212⟩,⟨Z1520,(R u128 (R u127 Z3300 127) 128),Z4152,Z1520⟩,⟨(R u40 Z2019 40),Z3762,(R u40 Z2019 40),(R u40 Z2019 40)⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R u34 Z2131 34),Z3858,(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2364,Z3994,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u128 Z2896 128),Z4090,(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3521,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩⟩,⟨⟨Z548,(R (R Z2219 u111 111) u123 123),Z3929,Z548⟩,⟨Z1023,(R u98 (R u82 Z2586 82) 98),Z4019,Z1023⟩,⟨Z1413,Z2990,Z4114,Z1413⟩,⟨(R u98 Z1839 98),Z3615,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z660,Z2257,Z3952,Z660⟩,⟨(R u82 Z1107 82),Z2680,Z4045,(R u82 Z1107 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3201 u61 61) u64 64),Z4135,(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1936 98),Z3716,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z2331,Z3975,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1239,Z2795,Z4064,Z1239⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z3319,Z4156,(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u40 (R u8 Z2031 8) 40),Z3773,(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),(R u98 Z2151 98),Z3863,(R u1 Z424 1)⟩,⟨Z940,Z2488,Z3999,Z940⟩,⟨Z1370,Z2912,Z4096,Z1370⟩,⟨(R u98 Z1735 98),Z3572,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2223,Z3935,(R (R Z564 u67 67) u73 73)⟩,⟨Z1051,Z2598,Z4028,Z1051⟩,⟨Z1446,Z3071,Z4119,Z1446⟩,⟨Z1881,Z3620,Z1881,Z1881⟩⟩,⟨⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z2276,Z3960,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨Z1129,(R u55 Z2703 55),Z4050,Z1129⟩,⟨Z1503,(R u128 (R u127 Z3292 127) 128),Z4140,Z1503⟩,⟨(R u55 (R u40 Z1964 40) 55),Z3735,(R u55 (R u40 Z1964 40) 55),(R u55 (R u40 Z1964 40) 55)⟩⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z2337,Z3980,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1274,(R u63 (R u55 Z2814 55) 63),Z4069,Z1274⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3333,Z4160,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2089,Z3816,Z2089,Z2089⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z2112 u73 73),Z3833,(R u1 Z102 1)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2351,Z3986,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1316 82),(R u63 (R u55 Z2823 55) 63),Z4075,(R u82 Z1316 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3463,Z4167,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z524,(R (R Z2191 u47 47) u59 59),Z3874,Z524⟩,⟨(R Z967 u67 67),Z2539,Z4007,(R Z967 u67 67)⟩,⟨Z1394,(R (R Z2938 u59 59) u61 61),Z4105,Z1394⟩,⟨Z1777,Z3589,Z1777,Z1777⟩⟩,⟨⟨Z631,Z2235,Z3942,Z631⟩,⟨(R Z1072 u69 69),(R Z2643 u119 119),Z4035,(R Z1072 u69 69)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3096 u59 59) u64 64),Z4125,(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z1903 u69 69),Z3641,(R Z1903 u69 69),(R Z1903 u69 69)⟩⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z2320,Z3966,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),Z4056,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1513,(R u128 (R u127 Z3297 127) 128),Z4147,Z1513⟩,⟨(R (R (R Z2009 u104 104) u111 111) u119 119),Z3758,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z2009 u104 104) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2117,Z3841,(R u1 Z212 1)⟩,⟨(R u82 Z906 82),Z2361,Z3991,(R u82 Z906 82)⟩,⟨(R u82 Z1332 82),Z2859,Z4082,(R u82 Z1332 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3491,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z532,(R (R Z2196 u47 47) u59 59),Z3921,Z532⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2561 18) 34),Z4014,(R u82 Z1000 82)⟩,⟨Z1401,(R (R Z2964 u123 123) u125 125),Z4111,Z1401⟩,⟨(R Z1794 u67 67),Z3596,(R Z1794 u67 67),(R Z1794 u67 67)⟩⟩,⟨⟨Z647,Z2253,Z3948,Z647⟩,⟨(R u18 Z1083 18),Z2656,Z4040,(R u18 Z1083 18)⟩,⟨Z1479,(R (R Z3198 u61 61) u64 64),Z4131,Z1479⟩,⟨(R u40 (R u34 Z1916 34) 40),Z3661,(R u40 (R u34 Z1916 34) 40),(R u40 (R u34 Z1916 34) 40)⟩⟩,⟨⟨Z810,(R (R Z2328 u111 111) u125 125),Z3971,Z810⟩,⟨Z1215,Z2781,Z4061,Z1215⟩,⟨Z1534,(R u128 Z3316 128),Z4153,Z1534⟩,⟨(R u40 (R u8 Z2020 8) 40),Z3763,(R u40 (R u8 Z2020 8) 40),(R u40 (R u8 Z2020 8) 40)⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R u34 Z2134 34),Z3859,(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z917,Z2365,Z3996,Z917⟩,⟨(R (R Z1364 u31 31) u59 59),(R u128 Z2900 128),Z4091,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1730 98),Z3524,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z557,(R Z2220 u123 123),Z3930,Z557⟩,⟨Z1038,(R u98 (R u82 Z2587 82) 98),Z4021,Z1038⟩,⟨Z1421,Z2992,Z4115,Z1421⟩,⟨Z1852,Z3616,Z1852,Z1852⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2258,Z3955,(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z1109 82),Z2697,Z4046,(R u82 Z1109 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u128 Z3214 128),Z4136,(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z1937 98),Z3719,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z2332,Z3976,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1248,Z2805,Z4066,Z1248⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z3325,Z4157,(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨Z2064,Z3794,Z2064,Z2064⟩⟩⟩,⟨⟨⟨Z512,(R u98 Z2154 98),Z3864,Z512⟩,⟨Z948,Z2511,Z4000,Z948⟩,⟨(R (R Z1389 u95 95) u123 123),Z2922,Z4098,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z3574,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z565,Z2224,Z3936,Z565⟩,⟨Z1053,(R u55 Z2601 55),Z4029,Z1053⟩,⟨Z1447,Z3087,Z4120,Z1447⟩,⟨Z1886,Z3632,Z1886,Z1886⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z2297 u47 47) u61 61),Z3961,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u55 Z1142 55),(R u55 Z2704 55),Z4052,(R u55 Z1142 55)⟩,⟨Z1504,(R u128 (R u127 Z3293 127) 128),Z4141,Z1504⟩,⟨Z1997,Z3739,Z1997,Z1997⟩⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z2339,Z3982,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1282 u73 73),(R u63 (R u55 Z2815 55) 63),Z4070,(R Z1282 u73 73)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z3337,Z4161,(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2091,Z3817,Z2091,Z2091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z2114 u73 73),Z3835,(R u1 Z103 1)⟩,⟨(R u82 Z901 82),Z2356,Z3987,(R u82 Z901 82)⟩,⟨(R u82 Z1319 82),(R u63 (R u55 Z2824 55) 63),Z4077,(R u82 Z1319 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3465,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z529,(R Z2192 u47 47),Z3875,Z529⟩,⟨(R u18 Z972 18),(R u34 (R u18 Z2551 18) 34),Z4008,(R u18 Z972 18)⟩,⟨Z1395,(R (R Z2959 u123 123) u125 125),Z4108,Z1395⟩,⟨Z1778,Z3591,Z1778,Z1778⟩⟩,⟨⟨Z632,Z2242,Z3944,Z632⟩,⟨(R Z1074 u69 69),(R (R Z2645 u119 119) u123 123),Z4037,(R Z1074 u69 69)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u128 Z3110 128),Z4127,(R (R Z1470 u31 31) u61 61)⟩,⟨(R u40 (R u34 Z1906 34) 40),Z3642,(R u40 (R u34 Z1906 34) 40),(R u40 (R u34 Z1906 34) 40)⟩⟩,⟨⟨(R (R Z775 u95 95) u111 111),(R (R Z2323 u111 111) u125 125),Z3968,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),Z4057,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1515,(R u128 (R u127 Z3298 127) 128),Z4149,Z1515⟩,⟨(R (R Z2010 u111 111) u119 119),Z3759,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u34 Z2122 34),Z3848,(R u1 Z213 1)⟩,⟨(R u82 Z907 82),Z2362,Z3992,(R u82 Z907 82)⟩,⟨Z1341,(R u55 Z2860 55),Z4084,Z1341⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3496,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z544,Z2211,Z3927,Z544⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2577 82) 98),Z4015,(R u82 Z1007 82)⟩,⟨Z1403,Z2965,Z4112,Z1403⟩,⟨(R u98 Z1827 98),Z3613,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z648,Z2254,Z3949,Z648⟩,⟨(R u18 Z1094 18),(R Z2670 u36 36),Z4041,(R u18 Z1094 18)⟩,⟨Z1481,(R (R Z3199 u61 61) u64 64),Z4132,Z1481⟩,⟨(R u40 (R u34 Z1917 34) 40),Z3670,(R u40 (R u34 Z1917 34) 40),(R u40 (R u34 Z1917 34) 40)⟩⟩,⟨⟨Z813,Z2329,Z3972,Z813⟩,⟨Z1217,Z2782,Z4062,Z1217⟩,⟨Z1552,Z3317,Z4154,Z1552⟩,⟨(R u40 (R u8 Z2021 8) 40),Z3764,(R u40 (R u8 Z2021 8) 40),(R u40 (R u8 Z2021 8) 40)⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),(R u98 Z2145 98),Z3860,(R u1 Z417 1)⟩,⟨Z922,Z2435,Z3997,Z922⟩,⟨(R (R Z1366 u31 31) u59 59),(R u128 Z2903 128),Z4092,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1731 98),Z3525,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z2221 u111 111) u123 123),Z3931,(R (R Z560 u67 67) u73 73)⟩,⟨Z1046,Z2594,Z4024,Z1046⟩,⟨Z1425,Z2997,Z4116,Z1425⟩,⟨Z1875,Z3618,Z1875,Z1875⟩⟩,⟨⟨Z724,Z2259,Z3957,Z724⟩,⟨(R u82 Z1113 82),Z2699,Z4048,(R u82 Z1113 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u128 Z3216 128),Z4137,(R (R Z1499 u95 95) u125 125)⟩,⟨Z1958,Z3724,Z1958,Z1958⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z2333,Z3977,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1262,(R u63 (R u55 Z2808 55) 63),Z4067,Z1262⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3327,Z4158,(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨Z2067,Z3799,Z2067,Z2067⟩⟩⟩,⟨⟨⟨Z518,(R u98 Z2157 98),Z3866,Z518⟩,⟨Z952,Z2525,Z4004,Z952⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),Z4100,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3575,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z618,Z2229,Z3938,Z618⟩,⟨Z1058,(R u55 Z2606 55),Z4030,Z1058⟩,⟨Z1453,(R (R Z3092 u59 59) u64 64),Z4122,Z1453⟩,⟨Z1892,Z3633,Z1892,Z1892⟩⟩,⟨⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R (R Z2299 u47 47) u61 61),Z3962,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2706,Z4053,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩,⟨Z1507,(R u128 (R u127 Z3294 127) 128),Z4142,Z1507⟩,⟨(R (R (R Z2005 u104 104) u111 111) u119 119),Z3741,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z2005 u104 104) u111 111) u119 119)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z2341,Z3983,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1285 u73 73),(R u63 (R u55 Z2817 55) 63),Z4071,(R Z1285 u73 73)⟩,⟨(R u128 Z1650 128),Z3339,Z4162,(R u128 Z1650 128)⟩,⟨Z2093,Z3818,Z2093,Z2093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
