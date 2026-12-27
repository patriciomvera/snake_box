import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (lf 286739) (lf 1369155863667154960) (lf 136903762026649) (lf 3359079)) (node (lf 936845489248256136) (lf 1531963) (lf 127558852591782) (lf 10939990040)) (node (lf 6107389971) (lf 15638077641) (lf 2040021) (lf 15435874339)) (node (lf 1482921) (lf 132506252353741) (lf 3440943) (lf 16643981379))) (node (node (lf 10134560903) (lf 63225610002451) (lf 14698561738) (lf 3441009)) (node (lf 945853788350218387) (lf 1499295) (lf 132506789159081) (lf 1277987)) (node (lf 10671546511) (lf 120410282221707) (lf 25636634718) (lf 123156980039726)) (node (lf 127005338427527) (lf 16309199059) (lf 3309885) (lf 15033213024))) (node (node (lf 900812294652502150) (lf 31339772698647) (lf 106390194929471084095471648) (lf 3187075)) (node (lf 10268893331) (lf 827477) (lf 16175161549) (lf 10603487262)) (node (lf 123705863954589) (lf 1695823) (lf 3350935) (lf 131953610063926)) (node (lf 8560118009301034123400) (lf 1777877) (lf 3211591) (lf 133056611369066))) (node (node (lf 113809185431691) (lf 66524816023577) (lf 133056612294818) (lf 100065222246416)) (node (lf 88520954929301) (lf 13893165191) (lf 132506722107568) (lf 11677319203)) (node (lf 7084274890716363292816) (lf 62128917192783) (lf 3473695) (lf 119859653066816)) (node (lf 1360113478899417126) (lf 66526963769417) (lf 3391835) (lf 1360113478899417126)))) (node (node (node (lf 1335431) (lf 132503030833297) (lf 136903761928345) (lf 3178857)) (node (lf 1204243) (lf 3959840811) (lf 62129454243913) (lf 105563317338136)) (node (lf 10738704532) (lf 15638012041) (lf 2039929) (lf 16107044899)) (node (lf 30239724199943) (lf 123709085524113) (lf 3178801) (lf 126457662455886))) (node (node (lf 11208351879) (lf 133602945163411) (lf 6510338139) (lf 3539313)) (node (lf 954862087250813074) (lf 4362543153) (lf 1080992019110232232) (lf 12483526714)) (node (lf 35736342749209) (lf 129207314768011) (lf 8657969249) (lf 131953073193006)) (node (lf 8486322021408760414342) (lf 16309248211) (lf 3440961) (lf 133055940280416))) (node (node (lf 1171471) (lf 1396146674501730326) (lf 15101264032) (lf 3383707)) (node (lf 12282175639) (lf 1745101) (lf 1974445) (lf 102265185058846)) (node (lf 123705863954577) (lf 12322848423588720590862) (lf 3547567) (lf 12482797626)) (node (lf 1342130966965346338) (lf 14564352151) (lf 3342667) (lf 136355683172466))) (node (node (lf 113811198713999) (lf 136901614297257) (lf 57731273482311) (lf 113259361976336)) (node (lf 101715094462601) (lf 1646665) (lf 203417369329714) (lf 12482723875)) (node (lf 352291) (lf 62128917192777) (lf 3195173) (lf 128655746220096)) (node (lf 11879702695) (lf 12691900403601361141784) (lf 3244381) (lf 11879702695)))) (node (node (node (lf 89070240874630) (lf 132504104607889) (lf 6241869907) (lf 3391851)) (node (lf 5570224147) (lf 1581243) (lf 13282196226605860028488) (lf 123155503644696)) (node (lf 1302559) (lf 58829174317131) (lf 1693423836756377656) (lf 16643981347)) (node (lf 10846928735012479320070) (lf 8855378520966094717072) (lf 3309875) (lf 136353267253326))) (node (node (lf 13356032135) (lf 8929043885775664726162) (lf 6376087583) (lf 3473779)) (node (lf 30238247673875) (lf 12953526449) (lf 199018786078762) (lf 14631010394)) (node (lf 53330676293663) (lf 1679437) (lf 3187075) (lf 105565330604086)) (node (lf 11342766217) (lf 1089990970819895442) (lf 3547567) (lf 16107044965))) (node (node (lf 43433863553039) (lf 101717107859607) (lf 1859683) (lf 3506559)) (node (lf 12282224791) (lf 12027628456416746422278) (lf 62129454063665) (lf 119857371365406)) (node (lf 123705863938201) (lf 114363102478534) (lf 3162391) (lf 12483076154)) (node (lf 8633913990596238000266) (lf 118761350283414) (lf 3539279) (lf 8633913990596238000266))) (node (node (lf 113811198697607) (lf 136901614280857) (lf 1612345848116297766) (lf 126453501706256)) (node (lf 7969714099905612644488) (lf 7047094345) (lf 16309182643) (lf 548899)) (node (lf 1400995) (lf 132505178595533) (lf 3326245) (lf 13825065027)) (node (lf 11745419407) (lf 15101272265) (lf 3375457) (lf 11745419407)))) (node (node (node (lf 4764852231) (lf 8855301943827363070096) (lf 14698561738) (lf 3539307)) (node (lf 14161191059) (lf 1532087) (lf 136904835915977) (lf 131951596797976)) (node (lf 2080563215) (lf 120410416455883) (lf 16711884985) (lf 105564793733166)) (node (lf 100616656707719) (lf 63228026183699) (lf 3473719) (lf 128657491050586))) (node (node (lf 92919001391241) (lf 1515701) (lf 53332555800657) (lf 3408249)) (node (lf 30238650327059) (lf 581699) (lf 15772442795) (lf 15704752234)) (node (lf 53330676293649) (lf 761933) (lf 3260675) (lf 123157516910646)) (node (lf 15637815465) (lf 6241820693) (lf 3260741) (lf 131956831289446))) (node (node (lf 43433863667727) (lf 1515577) (lf 106994141370980030466244642) (lf 86871082516496)) (node (lf 48930482233367) (lf 113812943986823) (lf 13577380161131920359472) (lf 128653464518686)) (node (lf 106113677861009) (lf 113813011087502) (lf 3277083) (lf 133053390143546)) (node (lf 26941189349415) (lf 14094483606) (lf 3342675) (lf 26941189349415))) (node (node (lf 44532435656719) (lf 136901614182553) (lf 127558852821190) (lf 136349106503696)) (node (lf 7969822190145161560200) (lf 14564270279) (lf 16712098005) (lf 14630469667)) (node (lf 1384611) (lf 114912858284177) (lf 3162411) (lf 15435874371)) (node (lf 62126769446959) (lf 14564270233) (lf 3514795) (lf 62126769446959))))) (node (node (node (node (lf 1161964990027153414) (lf 132503030849681) (lf 136904298930377) (lf 3424615)) (node (lf 936845490254913678) (lf 3959840811) (lf 127008761233574) (lf 95667712540696)) (node (lf 155037179789330) (lf 14027399305) (lf 2039989) (lf 15436374118)) (node (lf 1482925) (lf 123709085556881) (lf 3457327) (lf 119860592590926))) (node (node (lf 11208302727) (lf 63225878437907) (lf 53332555817045) (lf 3457393)) (node (lf 86321931657363) (lf 1433759) (lf 136904835670185) (lf 1335452)) (node (lf 87971601760398) (lf 129207314800843) (lf 8658034801) (lf 11677769774)) (node (lf 127005875298439) (lf 14295916691) (lf 3350935) (lf 126458870415456))) (node (node (lf 11476787339) (lf 30239992635415) (lf 106390194929471083827036192) (lf 3219847)) (node (lf 10671562903) (lf 11953940565911115726914) (lf 1925325) (lf 10940039198)) (node (lf 88521357598865) (lf 12322848423588720623686) (lf 3449251) (lf 133053121708086)) (node (lf 1400875) (lf 14564368533) (lf 3293511) (lf 136355146301546))) (node (node (lf 87420906365063) (lf 101717107974297) (lf 827491) (lf 102264245534736)) (node (lf 84122774184073) (lf 127007486173319) (lf 1990771) (lf 11678277678)) (node (lf 8265006124671624773776) (lf 53331750412305) (lf 3490079) (lf 123158187999296)) (node (lf 1360113478899417102) (lf 53332287234073) (lf 3473755) (lf 1360113478899417102)))) (node (node (node (lf 1204363) (lf 106114751733905) (lf 9150593986187708924056) (lf 3211625)) (node (lf 172051) (lf 12550815914) (lf 66527500755017) (lf 10201096216)) (node (lf 1310877) (lf 8560262142083443769480) (lf 66527500640313) (lf 16107462768)) (node (lf 56628540203047) (lf 132505178546321) (lf 3211569) (lf 128656685744206))) (node (node (lf 13355835527) (lf 133603213598867) (lf 6510338127) (lf 3359091)) (node (lf 954862087519248530) (lf 4362477601) (lf 1117024664621220008) (lf 12886179904)) (node (lf 53328528793625) (lf 981897982156300426) (lf 8657969217) (lf 133052584837166)) (node (lf 8486322024707295297670) (lf 14698569875) (lf 3473729) (lf 136354475212896))) (node (node (lf 17043571204103) (lf 1396146124410372118) (lf 15101198496) (lf 3408255)) (node (lf 10671546515) (lf 14228750536) (lf 1679533) (lf 105563719991326)) (node (lf 123708011454623) (lf 12322848423038629232654) (lf 3383707) (lf 113262180548666)) (node (lf 129205167038635) (lf 14564253847) (lf 3359055) (lf 129205167038635))) (node (node (lf 113810124955787) (lf 136901614297241) (lf 57731273482279) (lf 119856431841296)) (node (lf 119307817394325) (lf 5436416071) (lf 1666395090623021106) (lf 12483584058)) (node (lf 417827) (lf 53331750363153) (lf 3227941) (lf 131954281152576)) (node (lf 97318524477583) (lf 15101272277) (lf 3293533) (lf 97318524477583)))) (node (node (node (lf 1105927) (lf 7084346957107568115856) (lf 6241869899) (lf 3441003)) (node (lf 417811) (lf 1581239) (lf 136905372803303) (lf 10201374744)) (node (lf 2214846487) (lf 58829979623499) (lf 13872528070709319761976) (lf 16644333688)) (node (lf 10847144907794593103878) (lf 8855446076609772716176) (lf 3359031) (lf 123159932829786))) (node (node (lf 7305658333200028598407) (lf 8929061900174174208146) (lf 6375989279) (lf 3539315)) (node (lf 17044108140551) (lf 12953526433) (lf 199018785882154) (lf 15033663584)) (node (lf 35736342700049) (lf 5436448843) (lf 3195139) (lf 12214362166)) (node (lf 15637749927) (lf 1744981) (lf 3178821) (lf 16241279077))) (node (node (lf 25840603750407) (lf 12282388631) (lf 63229100089443) (lf 3539327)) (node (lf 12282159239) (lf 12027736542807803314182) (lf 1657395039200673872) (lf 123155906297886)) (node (lf 106113677893777) (lf 936862535504150670) (lf 3211543) (lf 126456320278586)) (node (lf 1417387) (lf 14497235094) (lf 3162451) (lf 1417387))) (node (node (lf 113811198828687) (lf 106115288604825) (lf 1612345848116068390) (lf 128652524994576)) (node (lf 7969822190145161576596) (lf 5436416009) (lf 133605898215603) (lf 1335363)) (node (lf 1466531) (lf 114912858316945) (lf 3162407) (lf 14630469699)) (node (lf 792729753094504590) (lf 16711950553) (lf 3440993) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 14698561738) (lf 3285391)) (node (lf 12013723795) (lf 1532079) (lf 136904835915945) (lf 133051108442136)) (node (lf 10551960966121102950414) (lf 129206509478091) (lf 136904835801273) (lf 11677491246)) (node (lf 127005875314855) (lf 12470404363979179180050) (lf 3506487) (lf 131956025983066))) (node (node (lf 110511187435657) (lf 1482901) (lf 53332287299617) (lf 3424633)) (node (lf 30238650327047) (lf 614467) (lf 15772246187) (lf 16107405424)) (node (lf 88521357631641) (lf 14027432139) (lf 3285391) (lf 12214640694)) (node (lf 12416524425) (lf 14564368595) (lf 3293509) (lf 133056342933606))) (node (node (lf 9961593097067841052678) (lf 35737953558553) (lf 133606435250403) (lf 9663963152)) (node (lf 48932092846103) (lf 15503794375) (lf 16175145169) (lf 131951999451166)) (node (lf 123705863905425) (lf 1712209) (lf 3359007) (lf 136351925076026)) (node (lf 26941189349391) (lf 1777753) (lf 3178841) (lf 26941189349391))) (node (node (lf 114910844690577) (lf 7084382990303170461848) (lf 127558852821158) (lf 10470227992)) (node (lf 3959676947) (lf 15638012103) (lf 16712097973) (lf 14631067738)) (node (lf 1417379) (lf 132506252353743) (lf 3309867) (lf 15704342595)) (node (lf 62125695688721) (lf 16711884953) (lf 3539297) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 106114751766673) (lf 123709622395033) (lf 3457383)) (node (lf 7674638256168252850312) (lf 483379) (lf 1908841) (lf 100065759117336)) (node (lf 10738704532) (lf 15638143177) (lf 1745077) (lf 15704342563)) (node (lf 98967590600866) (lf 132505178579089) (lf 3506479) (lf 123159127523406))) (node (node (lf 13355786375) (lf 11289668611578869858322) (lf 53332555817037) (lf 3482023)) (node (lf 99516339658901) (lf 864793395251757214) (lf 1117024664621465800) (lf 11678220334)) (node (lf 1318945) (lf 120410416439435) (lf 8658034785) (lf 126455514972206)) (node (lf 6715398561535624495238) (lf 133605361361107) (lf 3375425) (lf 128657893703776))) (node (node (lf 13624270987) (lf 1396146674501828646) (lf 123709622460577) (lf 3416479)) (node (lf 100615582834823) (lf 1679561) (lf 1925293) (lf 95668115193886)) (node (lf 106113677910169) (lf 100948774286038799349235726) (lf 3482023) (lf 136351656640566)) (node (lf 58827831894059) (lf 1745045) (lf 3342663) (lf 133057014022256))) (node (node (lf 113809185431687) (lf 136902151184567) (lf 860261) (lf 105562780467216)) (node (lf 101715094462613) (lf 15503777927) (lf 203417369460818) (lf 12214255651)) (node (lf 8265006124671624741008) (lf 62127843434513) (lf 3522847) (lf 12885729344)) (node (lf 1360113478899384334) (lf 66526963769369) (lf 3490139) (lf 1360113478899384334)))) (node (node (node (lf 1335435) (lf 132504104607913) (lf 1794139) (lf 3309929)) (node (lf 188435) (lf 2588730) (lf 13282160193960349040712) (lf 113259898847256)) (node (lf 1286292) (lf 1663051) (lf 1693423836756508760) (lf 16241279011)) (node (lf 56628003266567) (lf 132506252353681) (lf 3162419) (lf 131955220676686))) (node (node (lf 11208417415) (lf 6863008549520194945170) (lf 6510338079) (lf 3391859)) (node (lf 1237015) (lf 35737953509409) (lf 1925227) (lf 1278019)) (node (lf 35736342749201) (lf 1053955576194228362) (lf 8657838145) (lf 136351119769646)) (node (lf 11879653543) (lf 16309182611) (lf 3506497) (lf 15435874405))) (node (node (lf 25840603766799) (lf 12416639143) (lf 123709555343520) (lf 3441023)) (node (lf 12282159251) (lf 1630279) (lf 131957100478636) (lf 10603749406)) (node (lf 88521223381137) (lf 114912858300559) (lf 3162383) (lf 119859250413626)) (node (lf 129205167022219) (lf 14161600663) (lf 3457359) (lf 129205167022219))) (node (node (lf 113811198697611) (lf 106115288703129) (lf 56631493189671) (lf 123154966773776)) (node (lf 119309428007049) (lf 5973286983) (lf 16309313747) (lf 12885426211)) (node (lf 811043) (lf 62128917192721) (lf 3260709) (lf 133053792796736)) (node (lf 11745452199) (lf 16711885013) (lf 3342685) (lf 11745452199)))) (node (node (node (lf 1543626759) (lf 8855301943827497320592) (lf 6107586635) (lf 3457387)) (node (lf 679955) (lf 1581231) (lf 132506789404873) (lf 126454038577176)) (node (lf 2214846479) (lf 58829979639883) (lf 16712016089) (lf 100067235512366)) (node (lf 10847144912192639614982) (lf 1728595) (lf 3408183) (lf 14630559834))) (node (node (lf 40133852274697) (lf 12148170901) (lf 1843297) (lf 3252619)) (node (lf 30238650343447) (lf 12953460897) (lf 1630361895557480490) (lf 1278053)) (node (lf 53328528744465) (lf 6241755211) (lf 3219847) (lf 113261912113206)) (node (lf 12416589993) (lf 6241820755) (lf 3195205) (lf 16643981413))) (node (node (lf 43432789794823) (lf 12282290327) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 6715326495144419672198) (lf 13893181639) (lf 1657395039200673840) (lf 10604027934)) (node (lf 123705863938193) (lf 114363102478478) (lf 3375385) (lf 128655343566906)) (node (lf 1450157) (lf 118761350283414) (lf 3277139) (lf 1450157))) (node (node (lf 6420178585566483398790) (lf 136902151184553) (lf 1612345298024710182) (lf 131951059927056)) (node (lf 7969822186296669536392) (lf 7047159881) (lf 133605831098546) (lf 13825064995)) (node (lf 1859747) (lf 123709085573321) (lf 3211559) (lf 15033172035)) (node (lf 1450033) (lf 15101272217) (lf 3473761) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 32439284424723) (lf 1794258) (lf 3375473)) (node (lf 14161207443) (lf 1532063) (lf 136905372803273) (lf 136349643374616)) (node (lf 10805829783) (lf 113813212455051) (lf 136904768684216) (lf 113261375242286)) (node (lf 127004935774343) (lf 12470512450370236071954) (lf 3522871) (lf 133055537627226))) (node (node (lf 900803498022609030) (lf 1499191) (lf 106390194929471084095537232) (lf 3449251)) (node (lf 10256524826167014998022) (lf 680003) (lf 129207784521898) (lf 16241623154)) (node (lf 88521357631633) (lf 1679563) (lf 3293443) (lf 126456051843126)) (node (lf 15637881001) (lf 1745107) (lf 3342661) (lf 136354877866086))) (node (node (lf 9961593105863934074886) (lf 66524816023607) (lf 128658297348258) (lf 10939924496)) (node (lf 84628054252200188107210772) (lf 13490512007) (lf 16175145137) (lf 133051511095326)) (node (lf 123708011454617) (lf 53331750412365) (lf 3408159) (lf 12885450816)) (node (lf 26941189316623) (lf 66526963769429) (lf 3211609) (lf 26941189316623))) (node (node (lf 792721505079378056) (lf 9150449853405433594008) (lf 1044962122311188646) (lf 86871619387416)) (node (lf 6107160595) (lf 13490512009) (lf 1990869) (lf 15033172003)) (node (lf 1482915) (lf 123709085573265) (lf 3359023) (lf 16107044931)) (node (lf 62126769446929) (lf 136904298930389) (lf 3162467) (lf 62126769446929))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 136904298930329) (lf 3539303)) (node (lf 936845490254913672) (lf 483371) (lf 66528037642343) (lf 102264782405656)) (node (lf 10738704532) (lf 14564270217) (lf 136355683926196) (lf 15704809578)) (node (lf 1368103) (lf 132506252353737) (lf 3522863) (lf 13825253454))) (node (node (lf 10134610055) (lf 11289920815357025861650) (lf 1567303803656110156) (lf 3506545)) (node (lf 117108525703317) (lf 1581121) (lf 1117024664621465768) (lf 12215091254)) (node (lf 18144022437905) (lf 129206509461643) (lf 8658034753) (lf 128654538260526)) (node (lf 8486285992611741450374) (lf 120410819158163) (lf 3408193) (lf 131956428636256))) (node (node (lf 13624500363) (lf 1396146674501828630) (lf 15101264080) (lf 3359103)) (node (lf 10268893319) (lf 1745097) (lf 1974477) (lf 100066161770526)) (node (lf 123705863954585) (lf 12322848423588720623630) (lf 3514795) (lf 105565599039546)) (node (lf 1342104577880973346) (lf 14564352199) (lf 3293515) (lf 136355548954736))) (node (node (lf 113810124972175) (lf 101717107875993) (lf 1892455) (lf 9664225296)) (node (lf 101715631349911) (lf 1035941177416278150) (lf 203417369460786) (lf 12215148598)) (node (lf 319523) (lf 62128917192781) (lf 3178789) (lf 126456722931776)) (node (lf 1360112928808026126) (lf 66526426767385) (lf 3178845) (lf 1360112928808026126)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 51133398278219) (lf 3342697)) (node (lf 3422740499) (lf 2588736) (lf 13282196222757368004680) (lf 119856968712216)) (node (lf 10738704532) (lf 50033081294923) (lf 1693423836756508728) (lf 16241680498)) (node (lf 56628540137479) (lf 8265082710607389065360) (lf 3277107) (lf 133054732320846))) (node (node (lf 13355901063) (lf 8929061901273753084066) (lf 6376087631) (lf 3424627)) (node (lf 17044108140563) (lf 11806492703664302850080) (lf 199018786078794) (lf 13825704014)) (node (lf 53328528793617) (lf 1053962173263995018) (lf 3162371) (lf 102266795671606)) (node (lf 12416524455) (lf 133605361344659) (lf 3522881) (lf 15704342629))) (node (node (lf 43432789811215) (lf 12416639127) (lf 123709555343520) (lf 3473791)) (node (lf 10671546503) (lf 56630151012359) (lf 1974385) (lf 113260301500446)) (node (lf 106113677893785) (lf 113813078204559) (lf 3326223) (lf 123157785346106)) (node (lf 6862972516324592599178) (lf 14497235142) (lf 3490127) (lf 6862972516324592599178))) (node (node (lf 113810124955783) (lf 136902151184565) (lf 1612345848116297798) (lf 9664503824)) (node (lf 6789122479188201341064) (lf 7047028807) (lf 16309313715) (lf 12886237248)) (node (lf 1368227) (lf 123709085573325) (lf 3309861) (lf 136352327729216)) (node (lf 11745452175) (lf 14564368537) (lf 3318163) (lf 11745452175)))) (node (node (node (lf 2617368583) (lf 8855301943827497287824) (lf 12765570287955625001034) (lf 3506539)) (node (lf 5570453523) (lf 1581215) (lf 132506789404841) (lf 128653061865496)) (node (lf 18144022421519) (lf 12175328519691929477186) (lf 16712016057) (lf 102266258800686)) (node (lf 127005338443943) (lf 63228026200147) (lf 3424567) (lf 126458467762266))) (node (node (lf 84122371432583) (lf 1482931) (lf 53332689952801) (lf 3375481)) (node (lf 30238247673863) (lf 106115221553312) (lf 15772442827) (lf 15436316774)) (node (lf 53330676293657) (lf 6241787981) (lf 3252619) (lf 119858981978166)) (node (lf 11879653513) (lf 6241853525) (lf 3227973) (lf 128658296356966))) (node (node (lf 43433863536647) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 10470162448)) (node (lf 1253401) (lf 127007486189767) (lf 1657395039200477232) (lf 126454441230366)) (node (lf 123708011454621) (lf 114363102445710) (lf 3522841) (lf 131953878499386)) (node (lf 1433647) (lf 14497136790) (lf 3293523) (lf 1433647))) (node (node (lf 1187857) (lf 136902151184537) (lf 128108608413863) (lf 133050571571216)) (node (lf 7969822190145161576584) (lf 14027399367) (lf 2040051) (lf 13825761358)) (node (lf 19596607522) (lf 132505178595529) (lf 3309863) (lf 827459)) (node (lf 35737416622097) (lf 16711885001) (lf 3490145) (lf 35737416622097)))) (node (node (node (lf 4765048839) (lf 63225878470707) (lf 1794250) (lf 3408241)) (node (lf 14161436819) (lf 1499311) (lf 136905372803241) (lf 10604478494)) (node (lf 10805829775) (lf 129207314784459) (lf 1056863) (lf 119858445107246)) (node (lf 127005875364007) (lf 14698586323) (lf 3244349) (lf 136354072559706))) (node (node (lf 900812294115631238) (lf 31339772796967) (lf 106390194929471084095537184) (lf 3539321)) (node (lf 10256632912558071889926) (lf 811075) (lf 1974507) (lf 16644276344)) (node (lf 106113677910173) (lf 1712333) (lf 3326211) (lf 128655075131446)) (node (lf 15637749897) (lf 14295916693) (lf 3162439) (lf 131957099724906))) (node (node (lf 87420906365067) (lf 66524279136281) (lf 133056343859362) (lf 95667175669776)) (node (lf 84628054252200188107210760) (lf 15503843527) (lf 16174948529) (lf 136350046027806)) (node (lf 123708011454609) (lf 53331750412361) (lf 3440927) (lf 113262583201856)) (node (lf 25841409253391) (lf 53332287332377) (lf 3359067) (lf 25841409253391))) (node (node (lf 936836693155233928) (lf 9150449853405433495704) (lf 1044962122311188646) (lf 10200834072)) (node (lf 6107389983) (lf 14564335817) (lf 1990837) (lf 15033720928)) (node (lf 1417385) (lf 132505178595473) (lf 3408175) (lf 16241279043)) (node (lf 1369155862660497424) (lf 123709622493337) (lf 3342691) (lf 1369155862660497424))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c823e5c3a9079d 0x1c623e6c66d03f6 0x19923e7c1fb03fa 0x1f3e3e7865f03f2) (w 0x1f461b0842b0685 0x1f4e0b3816d08e1 0xd523eac2ff0595 0xf3a3ebc35905ee)) (q (w 0x1f3c26c47d9859a 0x1f7632486008fb7 0x1d4a2adc6490ab5 0x1e5c36b87df81fe) (w 0x1f8e31e85808fc3 0x1f963d184870f55 0x1d6a3f3c3e50d29 0x1fa63cf86df01fe))) (q (q (w 0x16ba3f5c37306a9 0x1f9c3d145af8a92 0x151c2d647e78f7a 0x18ea3f6c563055e) (w 0x1fc62d487ef8c7a 0x1fce31d863d0c41 0x11e23fac1fd055d 0xfe416547f788b6)) (q (w 0x1fee324857c8ff3 0x110c31d863d0be5 0x4c421684428be7 0x1ff6243850c8c77) (w 0x17c23efc7df0f2d 0x14823ffc11b0ab6 0x18da400c54b0c8e 0x19242f848038c92)))) (q (q (q (w 0x201e3248646900b 0x110c404c5210be2 0x20363ee86369017 0x203e24387fd08de) (w 0x20463dc836d0ce1 0x204e36d836d0cb1 0x5dc2dd85ef0add 0x151430248158586)) (q (w 0x1b6a40cc475102f 0x201c31b481b81fe 0x1ff440ec521100f 0x200e4018592903f) (w 0x12aa410c3230831 0x9c1ab48238366 0x1f5619d87d4904b 0xc74008482786ae))) (q (q (w 0x20a616a82e10596 0xb2a415c6490c39 0x5da416c37306f2 0x28c087456f8ade) (w 0x20c618e82ca905f 0x1592419c325083d 0x167c14648358a92 0xa360bb856b0a6e)) (q (w 0xaba29bc18b03c1 0x1944290456b83f2 0x14842a486528b3f 0x18942b045658aca) (w 0x3fc36946518b06 0x3fc36b48378f26 0x20ee07f86de9073 0xd6241ec0c707ad))))) (q (q (q (q (w 0x121c3ed4827904e 0x10a421686d08fb7 0x1e4c21886d2907f 0x7140f14841907e) (w 0x211636286c91087 0x211e098812d0cd9 0x110c285c50b09b1 0x16942f8861d055e)) (q (w 0x5cc11580109093 0x1636320858c9097 0xf5a426c25d0489 0x1802427c2f705fe) (w 0xdc416546019056 0x214617b82e71057 0x214e09580b50235 0x112c42ac3bb0fa9))) (q (q (w 0x215e20f841d0892 0x1b1242cc3fb0a39 0x17da42dc297052a 0x16b62d6885d8bf2) (w 0x1b2a42fc6250b99 0x1a42430c6d30a5a 0x173a431c6890a5a 0x16162c285cf8bf2)) (q (w 0x177a2a1c5430b2d 0x14b43a745df8c92 0x14b43b048658e8e 0x1bec00848678f26) (w 0x21a637780108df7 0x42435c6ff0021 0xb7c1a846eb8dd6 0x1936326852090db)))) (q (q (q (w 0xb2c437c36f0895 0x21c6224840507fe 0x107a439c3250ebd 0xfbc3fc48758632) (w 0x1c7c03987828ff3 0x1bec035878290ef 0x21ee2a2858290f3 0x1e1243ec5ab03ca)) (q (w 0xb2a43fc86b00d6 0x220e3af888186de 0x16942c9c6490b25 0x152431448858492) (w 0x1b9c008488789b2 0x160c312864e8dcf 0x22260f285838a42 0x158a2a4c5490b0d))) (q (q (w 0x9743d545638a8e 0x1102445c7390ec6 0x163a2a3c5470bee 0x14ee2b682270a76) (w 0x15c22b6c5b30585 0x10722a0c1770a82 0xf341ac4571813a 0x22361d583d28b1f)) (q (w 0x223e3af806b10d1 0x17c42e5c6490b95 0x178632285e09123 0x224e36585270dbd) (w 0x12741658381088d 0xd5a44ac51d0a02 0x14ac3b7489785aa 0x217c2b048998a46)))))) (q (q (q (q (q (w 0x1b4c29286de9137 0x148c29487aa913b 0x1d8c292876e913f 0x14b429387aa9143) (w 0x14943a248a19142 0x1f8c2cb48a38e72 0xd4402280748b2f 0x10cc36247e386ae)) (q (w 0xdbc1aa48a58e3a 0x44165806d063a 0x1e7a453c39f0756 0x11ca454c6df0862) (w 0x10cc3c848ab890e 0x1fb408d48ad8dbe 0x22be30084d88fdb 0x42458c6e30021))) (q (q (w 0x10b436b46f78dee 0x114c36c48b38f46 0x1e9245bc6dd116b 0x10b43d488b988a6) (w 0x10b436148bb916e 0x14943de46ff8dfe 0x194408d48bd8f46 0x214427048bf83ca)) (q (w 0xfbc1d183d29183 0x69e0b781a69187 0x23160d681b309c1 0x1f1a463c5650235) (w 0x227e44f87a70a4a 0x232617f830509c1 0xd6417f833b0725 0x151431148cb86ae)))) (q (q (q (w 0xc2a467c4d9119b 0xe4a468c377092a 0xd5a469c2c70592 0x60413e48d585c6) (w 0x7dc157427d84fe 0x7dc43e82ae84ff 0x18f4317487d8a3e 0x18ae324862a91af)) (q (w 0x84a46cc2e106ad 0xb840194213836a 0x62c43e866a8067 0x1e0c3b0887700ce) (w 0x21de024842b0852 0x236e39b818b0f2d 0x165246ec18b10f9 0x4246fc62d0c8a))) (q (q (w 0xd5a470c0cf0196 0x4e443e48e386b6 0x79c2cb824491cb 0x23a62cb81e691cf) (w 0x239e10f81c511cd 0x23ae3c2842f0f25 0x159c476c6410a5d 0xa477c1770006)) (q (w 0x1442299c5350a66 0x1914316453587ca 0x23ce315863691e3 0x23d627388df048d) (w 0x1a3247bc1c503cd 0x1da247cc75f028a 0xa47dc7c304ba 0xd5a297c5310a5e))))) (q (q (q (q (w 0x19142bf4531805e 0x96c12e869c91fb 0x1d6c0e2872c91ff 0x1c5412e87189203) (w 0x1ea4215878e9207 0x1ce42158734920b 0x1eac2158790920f 0x10a421587829213)) (q (w 0xddc16548eb91d6 0x14d612f85349217 0x117a486c18b08e9 0x15142cc445f82ea) (w 0x97c0a28690921f 0x5163d5823d1116 0x13a2488c32306b1 0x11425e491391be))) (q (q (w 0x97415749158086 0x239612e88e4922f 0x16aa48cc4870a25 0x10b436745458a8a) (w 0x10cc369491b8856 0xc8c48dc91b0f0a 0x1514311491d9082 0x135c48fc2af0a8b)) (q (w 0x19f421686909243 0x249612e86ca9247 0x249e39c842d0d8d 0x42494c21f09d5) (w 0xf0428346ff8dfe 0x24b60c588e69257 0x23ba316c8fd0c59 0x10b4362492f8172)))) (q (q (q (w 0x10b436c49318e42 0x189430a49338f4a 0x181648786048c2b 0x1842487c1c50965) (w 0x24d62ca86458c8a 0x10ac37b4937896a 0xddc1ab493990d6 0x137e26f84cc9277)) (q (w 0x18be317863d0c25 0x23ba49ec4e5095e 0x23f4308493f8312 0x23f625a81e30c23) (w 0x1bc43f842910f1 0x1e5a43cc8eb0682 0x1e224a0c7a30852 0x23e24a1c7a30856))) (q (q (w 0x51412e825f0856 0x19042e941459212 0x111a47cc5b30ba7 0x1cc458490986f6) (w 0x147c3fa494580de 0x1ca40fb86748feb 0x25260eb81f9128f 0x24624a3c7cf128d)) (q (w 0xc8c20f49198a3e 0x253620f87609297 0x135a4a7c25f0edd 0x152e2be854b0c3a) (w 0xf4c16a83eb0595 0x441d5857d87b2 0x10c43b083250632 0xc943b049518d96))))))) (q (q (q (q (q (q (w 0x33436588690862 0xa844a8495381a2 0x1b2a4a8c6ef12a6 0x255621989538542) (w 0x254a4a8c9510ebe 0xb541eb4953885a 0x1d8a4acc3f112af 0x1d7a4a8c95312a2)) (q (w 0xeec3ea895506ae 0xb401883d707b2 0x1aaa4a8c9510052 0x18f430149538282) (w 0x18f616f83588c07 0x220e3af83751105 0x220c1a883c7088d 0x10844adc75f073e))) (q (q (w 0x10b421887630ec2 0x25444aa82a10d96 0x255615181aa92a3 0x1bbc1e7895d85be) (w 0x25441a0888307d6 0x106c3b084310d96 0xb401883d08837 0xd0444183eb0836)) (q (w 0xb401883d88837 0x2586210876092bf 0x106e20d87630852 0x25824b1c07306a9) (w 0x6ac4b186cb0862 0x106c43689510dde 0xa4018835292cb 0x106e20d896512cf)))) (q (q (q (w 0x106c3af842f12c1 0x258616a83508837 0x223e3af806f111d 0xf5a4aec95d06b1) (w 0x223c4ae802d0062 0x10bc218875f0d96 0xe7c1d183eb0ec2 0x257620d89510dde)) (q (w 0x1d844b184310d95 0x21b44b3895b0356 0x2544377875f1106 0x253220dc95d0836) (w 0x106e20d895b885e 0x25763b184291299 0x229c20e441b8836 0x10b421887630ec2))) (q (q (w 0xb540d582a30d96 0xc44a886ef05be 0x21a419082ca914f 0xb6c20e83ab073e) (w 0x1bbc01882a30356 0x25961e6841c92c7 0x10bc36589630ec1 0x2544453875f0866)) (q (w 0xbe41e948a78836 0x10724b3c2e712c7 0xc6416549698756 0x10cc3b1875f07d6) (w 0xf3c06586cb085a 0x229c20d83ab07b2 0xc6c230847892d7 0x6cc1d683a30596))))) (q (q (q (q (w 0x1cc47081a507b2 0x10bc218875f0d96 0x229c4a8896b0ec2 0x1bbc20d80450022) (w 0x1b2c470895892db 0x10a4218832b0ec6 0xb1420d86ef081a 0x1b2c216876292df)) (q (w 0xf641e780cb07e2 0x25b44b787610756 0x106c0228011114e 0x7c40d5496d8dde) (w 0x25b64a886ef12da 0x220c1d183eb07a1 0x10a43af876306ae 0x23844b58761085e))) (q (q (w 0x1bbc008896d114e 0x10c44b5876092df 0x1bbc008896f0d96 0x1d7c441835692d7) (w 0x229c21684330ec6 0x213c1ab496f92da 0x1d8c1f883d092e3 0x1d7c195842b0756)) (q (w 0x25bc36588e112e2 0x444b582c5058e 0x25b4453841b0dde 0x25c6180844692d7) (w 0xea4230895508f2 0xb1c4b786cb079e 0x1d8c1f888a712a2 0x1d8419486ef0856)))) (q (q (q (w 0x25be4b5841b085e 0xdd43b084290ec5 0x25bc3af8357064a 0x25ac4b688a70836) (w 0x10ac439876092df 0xa8c0d248738852 0xe8423084790366 0x10c43658955079e)) (q (w 0xc94441876107d6 0x1bbc1a08357064e 0x1d8c4b688a712a2 0x255620d896b10e6) (w 0xb2c1cf83eb079d 0x229c21787610642 0x25ac439876312de 0x25543af496b8836))) (q (q (w 0x21541eb495592d6 0x229c20d895f10ab 0x229c1ab8955005a 0x239a4b5c9550052) (w 0x1d1c38c876900a2 0xa8c12f831f0cca 0xb2c3b78149053a 0xfcc091876d0d12)) (q (w 0xe7c1d483f507e2 0x1cc40c3895f07ae 0xa4453841b12a2 0x10cc3658955005a) (w 0x10bc3b0842b0ec6 0xb2a20dc96b0ebe 0x10bc3b048a78782 0x239e18d831f0ebe)))))) (q (q (q (q (q (w 0x25461f583f10595 0x112a4aac2e107b1 0xbdc165495f8282 0x25ae22383d70676) (w 0x118449684830ecd 0xb2c12f88e70ed2 0xfcc1f883c70ede 0xe7c028876d12d6)) (q (w 0x1d1c38c87310752 0xa843328689083a 0x5240a3829d0546 0x1b2c3b187610246) (w 0x1bbc219842b085e 0xc1c01948e78836 0x20a4165886907ae 0xc94377839f0756))) (q (q (w 0x1d7c20d841d0632 0x165c0f0403391ce 0x100c16543078492 0x165e17c82ca8837) (w 0x1d8c36589530245 0xcc3b084290862 0x1b2c08f886e8067 0x1132414c0330862)) (q (w 0x1b2c414895112a6 0xcc1a687610862 0x239e4a884469053 0xcc1a688290632) (w 0x1b2c1d5888e9053 0xf64214842d0ec2 0xd041a788290ec6 0x47c22548298066)))) (q (q (q (w 0xf641eb83bb0faa 0x1d8c21986cb0066 0x1f56414875f0856 0xcec496c9530895) (w 0x441d583d312a2 0x11437787d50056 0x1d8c21986cb0066 0x1d7c21787610856)) (q (w 0x1f564a680339052 0x1f54218892d0d95 0x85c0bf82148fab 0x85e1de857c842b) (w 0x1f543af836f1106 0xcc4ae803312b6 0x21cc035858e8067 0x10b436586ef11c2))) (q (q (w 0xcc3b1842b0ebe 0x1b2c47088730842 0xcc3778763085a 0x1d9c22987688b1f) (w 0x20a61d4841c8fab 0x1b2c439c11d0891 0xcc3af8433125b 0xf242c7841f064a)) (q (w 0x111a4a6c41d0066 0x238436584331106 0x10741e4839f129a 0x163e01986ef0b1e) (w 0x253621484470ec5 0x14724a9c6050491 0x257612c895b890a 0x25362c7894d0ec1))))) (q (q (q (q (w 0xf2c4a8831d06a5 0x10a43b1875f129a 0x10bc44786ef11c2 0x1d8421886cb0196) (w 0x24b2377c0330b1e 0x220c1f580330862 0x10a43b1842f0dde 0x11ca019c58f0ec2)) (q (w 0x163e28f84d90c02 0x2202300c6150965 0x221c2c346ef86ea 0x1a0634080108b0f) (w 0x2206357842f0d61 0xb0c00188ed0b65 0x87610e88ee8b67 0x92412388878312))) (q (q (w 0x62c457847091db 0x42457c51f090e 0xe1c165417982f2 0x112c17f8448925b) (w 0x1e2c21587a4929b 0x1c74215872092db 0x25ce1b6844292df 0xf4a313c5f90c4d)) (q (w 0xc7c20f49758752 0x20f63fc883c92ef 0xd424bcc3a50839 0x258c1ec497b8646) (w 0x25f6026866092c7 0x14ec0bb497f8e2a 0x57c1c1844a8a77 0x148440385109303)))) (q (q (q (w 0x260e404843e900f 0x148420b85e10c95 0xc0417b84808bc3 0x261e1f983d2930b) (w 0x111c22481550721 0x13aa4c4c2c9058e 0x1024c5c4b50512 0x6ec012c02505fa)) (q (w 0x263624984e08377 0x263e20283ff0595 0x7d44c8c48509c1 0x264e13082af0a26) (w 0x24b220dc3fd0835 0x17cc289492d8702 0xcaa2f9c48707ca 0xf624cac2cb073e))) (q (q (w 0x189c2fb499785be 0x12241b484d28bef 0x189e0a686a48913 0x134a4ccc4bf0e51) (w 0xd7c221499b86c2 0x267e0d681a6933b 0x14824d0c12b0d05 0x16f4161464b8c96)) (q (w 0x268e06486828b7b 0x14824d2c2910e2d 0x188c31289a78c9e 0x1ca424384d30c47) (w 0x191c402843c9353 0x16762d8859c900b 0x26ae29082470ca6 0xf4a4d6c9930e31)))))))) (q (q (q (q (q (q (q (w 0x260a017c3cf005e 0xac1a849af826e 0x9c1ac49b186aa 0xf3a4d9c95505c2) (w 0x1b124dac02f05ce 0x135a4dbc65f00ce 0xfcc22349b986c2 0x26f626182ca9377)) (q (w 0x4bc36249bf89fa 0x270e19f84469383 0x11ba4e2c3bd0595 0xcf420f49c7890e) (w 0x11ec0d7851c9393 0x66c23d49cb8936 0x16dc16149cd8936 0xb8e17184828b6f))) (q (q (w 0x208e23c88230905 0xd5a4e7c48509a5 0x268436249d18052 0x4447080c11343) (w 0xb341ea46e38dc6 0x238642d871887ab 0x197c4e9c139025e 0x113c0aa865e93ab)) (q (w 0x102a227c35b06ca 0x275e1e783d90192 0x26da2ddc5bb0585 0x1a0a4dbc1310272) (w 0xf6c1f283d30182 0x2016402852093b3 0x197a47cc8f90585 0x4c409787190422)))) (q (q (q (w 0x17962fc85e493b7 0x17e6392881f0e51 0x2386095813711c1 0x1c6448182611345) (w 0x268e16f83ce9207 0x1f6c4eec1570d49 0x148432386490c3a 0x111c224835b0706)) (q (w 0xb341a44647885e 0x2b431283d70b9a 0x173629088c70c9e 0x1732312c25b055d) (w 0xdf43ed45cd809e 0x5d422e464986b6 0x8ce0b9823288bb 0x6aa0d2c16f0349))) (q (q (w 0x5d423041ab82de 0x8c60b9823088c3 0x7420e7c171039d 0x5bc0d441d182e2) (w 0x8be0b9822e8353 0x251a116c1730459 0x21e4420464f854e 0x2516035894490f3)) (q (w 0x12323fec5230ff9 0x14b431d448d88ca 0xb4e15c82d28c77 0x72218bc2bb062d) (w 0x119424741c982d2 0x12462328490891f 0x892113c16b044d 0x59c0c8422582d6))))) (q (q (q (q (w 0xe6e15e839a8323 0x71a1cec2bd0739 0x59c0ca41c782d2 0x64e0b38192832b) (w 0x115a168c2b905a1 0x5b422a445782da 0x11660b6845888ab 0x230a429c42d10a5)) (q (w 0xb5c46848c38182 0x14d6292853491a3 0x246a407c523101d 0x14a44b94145828a) (w 0x20fe43b883e928f 0x17ca43bc16911dd 0x149c42445f38a4a 0x14f629e80029093))) (q (q (w 0xa29fc53f0005 0x159c0bb40038a72 0x5de2b481768a73 0xb0a2b3c5b50585) (w 0x194c29042c38b72 0x155e2d885568a43 0x16fa2b4c6410bf9 0x19042a645b18c82)) (q (w 0x154632085508a9b 0x15e22b9c6410ae5 0x190c0bb45798c82 0x159e321856682ef) (w 0xa2dac6350b6d 0x186c16140038c36 0x16de2f785c28587 0x175a2dcc5ef0b8d)))) (q (q (q (w 0x17bc2f545bf8bde 0x14f62f7853c8b87 0x153a2ddc5ef0b75 0x168c29f454f8b46) (w 0x5be0b780108a7f 0x420bec17d0021 0x5c4008417582ea 0x5ce0b9801082e3)) (q (w 0x420bdc17b0021 0x1b0c00845a38de6 0x175e38180108b8f 0x422f5c70f0021) (w 0x1a8c00845ef8e16 0x186e38980108bfb 0x4231ac7070021 0x240c240118cba))) (q (q (w 0x3600681848013 0x115a007c00f0309 0xafc22a4185857e 0x115e15f845888ab) (w 0x11520c2c4630309 0x118c22b445588c6 0x116619f84de88af 0xd4226fc5230fb5)) (q (w 0x5443524641859a 0x194e27e82ca8c87 0x5ca32ec2a90a1d 0x112a351c00d0012) (w 0x191c38e46c3867e 0x111c1c0836f0e52 0x191e32987250e5a 0xdbc2fc842f0e39)))))) (q (q (q (q (q (w 0x98415746f38702 0x52438c87cf0e07 0x1b142d786830296 0x1ff4218863f07ea) (w 0x1c7c39287290bf2 0x112c263812507b6 0xf6c39686530de6 0x2052323c71f0c8e)) (q (w 0x13dc323448b8916 0x1bce40085a48c8f 0x1c1e29184c70e51 0x1c2e27b86530e5a) (w 0x191a2c8c53d0b21 0xc8420f46478e16 0x1c3e19d841e8e17 0x13d2323c8290c8d))) (q (q (w 0x1141974713877a 0x25ce1ab83510fb7 0x268a4efc9890d49 0x233426b49e18742) (w 0x9841b2892093c7 0x554341865f0f9e 0x2486092871902a2 0x112a4f2c53f0bfd)) (q (w 0x27a61c189e782aa 0x144a4f5c6f3055d 0x17623f8c2af0fe2 0x2445849ed8a7e) (w 0x194a4f7c00d001e 0x277422549f1867e 0x1c7449086a493e7 0x27cc225833d10da)))) (q (q (q (w 0x194c4f8872d0c8e 0x191e32984c70e52 0x194c323833f1375 0x33406988b08c8f) (w 0x27c61ca841c9243 0x194a4fac2e507b1 0x1cb2323c6470e0e 0x191e323870789ee)) (q (w 0x27de137827513dd 0x4224fcc85f0695 0xb2a4fdc6a5078a 0x9844f549df93be) (w 0x54438c87cf0d06 0x277c1be86a502ae 0x1cb42238449024a 0x277438c49df8e52))) (q (q (w 0x27fe05683d693fb 0x13924efc8a713bd 0x16ec3064a0188a2 0x27ee4fd82ca9407) (w 0xd14246830f1405 0x15843f7885f0a1e 0x1b14027811b0abe 0xb34056846710e6)) (q (w 0x1c8c1e783d3136a 0x133c16583b30e36 0x197c1ad89090e3a 0x9840928447071a) (w 0x190c34189dd0e32 0x1b14027811a861f 0x37c2aa88730ab6 0x242438e83d3015a))))) (q (q (q (q (w 0xd16223838d0cbe 0x15560bb860b0919 0xc3e16583bd061d 0xd41f383bd0689) (w 0x190c3418261061e 0xe3432f89dd0e32 0xf0409282cb088e 0x1cb416589df13f6)) (q (w 0xc3e02288b0806b 0xb2c1a2c3bd0839 0x190e1dd841c87cf 0xd601a83e70e3d) (w 0x247a4efc30d083d 0x1c6432487cf04c2 0x51c0a581490d06 0x1b142248447024a))) (q (q (w 0x1c7448487290862 0x21cc1eb4649885e 0x1c74324872505be 0x1c7c21886c5085e) (w 0xd41f583bd083a 0xb2a01ac72d0596 0xd601a86498a02 0x13624fdc30d0831)) (q (w 0x1a0a2a2c2af0a8a 0x54438c87cf0e06 0x1c0e0aa812502ae 0xd2502c02b07b1) (w 0x17041694a078d86 0x282e08586a49413 0xe72506c4c70ca5 0xc542f048f991f2)))) (q (q (q (w 0x283e00c82d28bc3 0x28461b083470fa2 0x1432402c3611009 0x1fbc2298a13891a) (w 0x159c30584af0c9a 0x191418a85e1072e 0x12fc393460b8c96 0xd7c1ae860b142b)) (q (w 0x87c38a460b887a 0x12ba50bc2a10e2e 0x1c9c18a8a1988a6 0xf4a50ec4bf1437) (w 0x4543624a1f8186 0xd1c2208115943e 0x17842e7885d072a 0x1c9c510c3150b3e))) (q (q (w 0xd841f28683137e 0x1f4423484d29447 0x173c30e84af1422 0x192c2cf88010c8a) (w 0xf844df8727062a 0x289626382ca9423 0xd1c1a185c1141d 0x289e1f084390ace)) (q (w 0x1a0a514c3bf0211 0x1f3c4244a2b826e 0x1a0c0a7814d0e32 0x49422183e50d4a) (w 0x167c400885d1416 0x28be3968a2d86c2 0xf5c1e7809d0761 0x197a519c2db1463))))))) (q (q (q (q (q (q (w 0x49422083630c4e 0xb6c24a84788c4f 0x28de50c8724946b 0xf9434186271415) (w 0x182c396859f10ba 0x1c6c391859f10ba 0x182e51787290e5a 0x692313c2c71465)) (q (w 0x289a519c02d0192 0x12fc50e8727062a 0x108c212871b0e46 0x167c32585cf0c8a) (w 0x28bc394860b0e5a 0x54c4d686828c17 0xd6c1b1865f029a 0x217450581250886))) (q (q (w 0x16bc3f7872d0b3e 0x1ca435285210c9a 0x182e30589ad945e 0x116c50ec2db08f1) (w 0x134c24284870e4a 0x269c51088cd0e4e 0x1a0c1ed8a2306c2 0x182c395872907ca)) (q (w 0xb6c1eb4a238e5a 0x3f42ea839c945f 0xd7450f82c30d8a 0x1c8c2f08a21072a) (w 0x116c51a42c38e36 0x1a0c1618a14873b 0xf6c1f083dd07ca 0xb0e396860b1446)))) (q (q (q (w 0x26fa50ac0c307ad 0x283c1a1439d873a 0xb0c4024a0f868e 0x288610884e0900b) (w 0x452511c3b31449 0x11a4341834b07f2 0x143451a872511c2 0xd7c1ae88f91446)) (q (w 0x12bc21e809508a2 0x1fbc32285cf10ba 0x192c2cf8983072a 0x1c9c18a85e10c9a) (w 0x1cb438d8723097e 0x201439482c30c16 0xc543fb8726822b 0x121c3928a2705b6))) (q (q (w 0x173c46684d3090a 0x10e4508859f134e 0x1c8c1f085670b82 0xb0e21184250e36) (w 0x4ec402c0c30245 0x12429f80fd0d8a 0x289c1a18347059e 0x1c9c18a859f0b9e)) (q (w 0x1b841618729097e 0xf842de84390d4a 0x108c212871b0e46 0x182c39583e50d06) (w 0x1ca208ac1150e5a 0x2832161c72d145a 0xc542578451146a 0x192c322839d0e4e))))) (q (q (q (q (w 0xe76161860b0e56 0xfe40a6803b01ed 0x1c6448182610d06 0x84415b48f984b2) (w 0x201c12c88f902a6 0x11a41a183630cbe 0x12bc27e82cb0a1a 0x12fc2638727062a)) (q (w 0x19343f786a50e56 0x167c2e7864b0c8a 0x1cb4161839d0e4a 0xd0a08ac1150c16) (w 0x109a161c337066a 0xcb21cec5b50bd2 0x25c1cd45b5867a 0x12ba2f4c4e709ca))) (q (q (w 0x23e6229860b93be 0x1b8c06780c71341 0x240e06989f48dc7 0x131c4d0ca350595) (w 0x289a4fac4bf08c2 0xf7438d872313be 0x15ba508c59f0b9e 0xcd450785b78b6e)) (q (w 0xf8437087231422 0x26b42cf85cf0872 0x284608a871f0e5a 0x2664511c48709a5) (w 0xb341eb4a278e5a 0x28e619a84ae945b 0x289c3938453102a 0x269c32288cd1422)))) (q (q (q (w 0x1b8438d87230c96 0x26b421c83dd07c2 0x1c7c414872b0e5a 0x15043074a11822a) (w 0x27d61a289f4944f 0x114c51dc9f109c9 0x27b251fc727147b 0x139427385e9012e)) (q (w 0xb3438a8475031e 0x1c6c1e983cf0192 0x1a0c1ee83db0dc2 0xe54272409787ca) (w 0x114c04bc09713db 0x180c46b89f50e4a 0x1cac25f87270c9a 0x45438f872d135a))) (q (q (w 0x45608a871f1052 0x134c16584851439 0x27ec3e849ad8986 0x282a4fac3cf059a) (w 0x21742208a0b824a 0x45439483610b3e 0xca420f41159422 0x290601c81c09423)) (q (w 0x40e00185590205 0x156624182fb08f5 0xb2a521c2e507ad 0x16941574a4585ba) (w 0x31c06088b0948f 0x28605180a09493 0x1122525c92d0895 0x293e5258a4d87d6)))))) (q (q (q (q (q (w 0x111c1c383810069 0xb1c17b8a3094a3 0x29561ca84e894a7 0x454390894d140d) (w 0x1c0e38186a4940f 0x131c39485210b5e 0x1cb408a8721006a 0xcb420f4a57940e)) (q (w 0x296e130880694b3 0x29763e7862309ad 0x52c2e6c5cd0d89 0xd6c503812514ba) (w 0xe2432f8a510e52 0x1c8452b83f1088e 0x296c38c4115822a 0x33c5214a0793ba))) (q (q (w 0x295e06783d694a3 0xca44ca88b105ba 0x107420f89770756 0x151e2a3859e94b7) (w 0x692501ca03091d 0x27c42754a5d8062 0x285e14e8a1694bf 0x11e2530c30d095d)) (q (w 0x205252ec47b14ba 0x19143054a6385ea 0x299e229864b14cb 0x295420e4a698e4a) (w 0x235c3628a1714d7 0x29b638f872b0c9a 0x29be16d83f707ad 0x2972538c0cb1161)))) (q (q (q (w 0x11ec4e5851d049a 0x29ce24e82ca849b 0x29d61fb83ed0595 0x287253bc49908f1) (w 0x34c5214a1d8932 0x102420082ca94f3 0xe5450089ac94f7 0xd84280872b13ea)) (q (w 0x217c46684bf0e52 0x45432689a711ae 0x102420089bc935b 0x110c09586830803) (w 0x4541b0859f10ba 0x12fc394840987b6 0x11a427249ad935a 0xb341e7839509a6))) (q (q (w 0x107c1b0830d0686 0x233442f864d11ae 0x1c7c25f8729134e 0x280613b851c93eb) (w 0x12fc394840913e9 0x1c8439589ad0e4a 0x1a0a204c71f14da 0x26b608a812b07f6)) (q (w 0x29a44fac4930499 0x9440d24a7d822a 0xf5c23f802d035e 0xb344ef87d084a3) (w 0x18744e7851d04a2 0xd842cf85cf1002 0x1c9c2308a7d0e52 0x1c84395871f0812))))) (q (q (q (q (w 0x1c9c3958a69022a 0x29d2204c71f0812 0x26b4221447f898e 0x1ca4404836107b6) (w 0x1c84204811508fe 0x94428e440994da 0x15d40c949ad85b6 0x29a60248080939f)) (q (w 0x71a536c2990e29 0x1c7a53ec5390af2 0x296c2e64a7f92ee 0x29fc01a83890cbe) (w 0xd6c22481250682 0x1736204871f088e 0x139252dc9c30811 0x2a063268a7f91ae))) (q (q (w 0x1474128872508a6 0x107418082f7072a 0x1c9c2308a5b006a 0x45439584470b9a) (w 0x1fb2128c71f0812 0x121423c45cd809e 0x9444e4841a94b7 0x94608a871f0812)) (q (w 0x1922204c9cb13dd 0x10343138a838986 0x1472542c11504a2 0x2a1e24d826984d2) (w 0x1c6c39184891029 0x108c25f87290dc2 0x200430e8721084a 0x1226542872504a2)))) (q (q (q (w 0x28aa542c50313dd 0x27dc4f7871904f2 0x134c242851d0a06 0x1ca41b08441098a) (w 0x17c430e8489097e 0x122608a87211002 0x28ae16382c90069 0xd2544c33b1375)) (q (w 0x294c4dd4a8b8986 0x454128840d1516 0x132420444898912 0x134c1778a028813) (w 0x102439483610fa2 0x119c284871b0e46 0x108c21285030813 0x18742e78645146e))) (q (q (w 0x1cac400859f0c96 0x1224393831508c2 0x280e08a872104a2 0x189c16583310811) (w 0x178430e85cf072e 0x1cac20688010b3e 0x1224393831508c2 0x1404501872104a2)) (q (w 0x1c5a204c1150a06 0x139c10d82890516 0x235c32284b50386 0x1c94229864d0c96) (w 0xc5439584091407 0x102612884890e4e 0x1f3a227c44f0d49 0x112422389dd0706))))))))) (q (q (q (q (q (q (q (q (w 0x102401a844f09b2 0x126439488010c3a 0x93408a84850926 0x280c08a848908c2) (w 0x9442448727062a 0x49408544098e56 0x45428a8408889f 0x14561b089988913)) (q (w 0xfec34188e11015 0x145408a840907b6 0x273426589ee8a2b 0x102408a8a750a06) (w 0x1ca41ad84e09333 0xb340d687d10686 0x266423c847b14ba 0x1454230859f0b9e))) (q (q (w 0x145439344898912 0x1c841288489062a 0x1456470843e8913 0x4544ccc4c314e9) (w 0x14543904a038812 0x286a28ac8010be2 0x1c9432586451406 0xfcc39582510912)) (q (w 0x2972128c1150812 0xebc27a44099396 0x280e19e84188913 0x45608a84f704a1) (w 0x115c128c5690a71 0x190618686409437 0x145251bc2df08f1 0x14561fd868307b6)))) (q (q (q (w 0xb2a545c8750595 0x74c0e74a8d8636 0x12f41488043039f 0x21b44db845f0e32) (w 0x114c2374a8f86aa 0x21b4548c2cd0e4a 0x2a441e74a9386a2 0x1b12548c3951346)) (q (w 0x5dc2c54a7194e2 0x20941eb41ff83fe 0xb54541458b85c2 0xb54324482586a2) (w 0x105c1ca8a95879e 0x2a5e412830d0636 0x2a4c1868a91082d 0x4c453189829523))) (q (q (w 0x87c38b82910e32 0x285c12786c50e2a 0xe541cb833107a6 0xb5427284e70596) (w 0x14043928a3108a6 0x2a44242851d146e 0x1c8c54b872708c2 0x45438e86e10e36)) (q (w 0x180c2cf85e5081a 0x298e395864d11ae 0xecc2d885db07d1 0xb341768a3105a2) (w 0x176e238846f003e 0x2a4616f85011461 0x1404549ca531379 0xf5c5198482952f))))) (q (q (q (q (w 0x28ce16f8a370936 0x139c0988a170d89 0x176c2428a010e32 0x1184519872508a6) (w 0x14243958a970e4e 0x110438e88e10d06 0x17c430188d7087a 0x298c1ad88010c9a)) (q (w 0x1c8428a8115081a 0x19403088b08bb7 0x28ce22984e4942f 0x298e1b883770c91) (w 0x1c7254bc14d0209 0x1c7c54cc1151296 0x9ac2044a9b8bb6 0x21d432444098a3a))) (q (q (w 0x11841268499153b 0x145408a871d1536 0x1caa28ac5db0e3e 0x88429f4a3f947e) (w 0x3242e284eb0e2a 0xf3c1eb82d1072a 0x11c416682ed003e 0x1b86370871b08de)) (q (w 0x28fa54dc6e31305 0x1c744a5864d11ae 0xd4251fc71f022a 0x2a7e23782cd14c2) (w 0x176c28a8a3f0e49 0x162c18783568a2b 0x1b12187c2df10da 0x46c53845db8236)))) (q (q (q (w 0xe541ec80ad004e 0x17c441a85df082e 0x1a0c470843f0bf6 0xc6c19380490ff2) (w 0xb7c4368357061a 0x1c841ed81150e3a 0xc3c04e83d68bbf 0x177c187c9a305be)) (q (w 0x176a2efc1150e3a 0x176e02480ad0242 0xf6425b88e106b2 0xb7c41183ef0d06) (w 0x17ec41a89bd0776 0x1c741ed82ff087a 0xd6251fc35b022a 0x234c1d18a17096e))) (q (q (w 0xb7c3138a311046 0x1c742ef8a3f1346 0x1c7c28a8721022a 0x1fe418d8a8e8bbf) (w 0x260c1ad88e10d06 0x45438e83db087a 0x26f251fc59f10ba 0x176c45883d30746)) (q (w 0x12f454782d50086 0x1c742c5835106aa 0x276454d4a71822a 0x105c458839507a6) (w 0x162c538830d064e 0x17942b181150e3a 0x1b8c1eb49d98b3e 0x27641ad84d294e3)))))) (q (q (q (q (q (w 0x121c51f89a7119a 0x1ca42ef872508be 0x1c7c28a872d0e42 0x27661de8a308bbf) (w 0xb545184a3f9346 0x10c1aa4a8f858e 0x2a8619384bd1537 0x1c744a584bf0bbd)) (q (w 0x285c46945df822a 0xb7c4d18a310746 0x265c056811a9547 0x19c16583a30d8a) (w 0x2a960248373142e 0xf941eb8a490d05 0xcf41974a4987b6 0x2a9e4368357008a))) (q (q (w 0x1c742ef8aa985be 0x136c4114aab822a 0xc0428a82df155b 0x177c2308a371556) (w 0x265a555c1150e3a 0x22c40d2839f019a 0xc6419280290596 0xc3c4368357060a)) (q (w 0x2ab2557c1b305be 0x120c5558aaf0602 0x118428a82df146e 0x2aae08a871d0bbe) (w 0x105c371839507b1 0xd441ab830d008a 0xd5403389d48dc7 0x12bc4ed830d0d8a)))) (q (q (q (w 0xb34237848509c2 0x139420a84ae93b7 0x193446b84530e3e 0x1cac392864b0c8a) (w 0xc943fc8a70882b 0x238434183510632 0x260c2fc89db14e3 0x180c22981150e3a)) (q (w 0x1c9432586450c9a 0x105420680970e5a 0x193446b860308a6 0x25e395872d0e4a) (w 0xe5432f8a1f1381 0x121c39484e506fe 0xf6c1f286830dc2 0x25c1ad843d0882))) (q (q (w 0x17c422981150e3a 0x193446b86031002 0x1c9c395872d0e4a 0x10562b385c0812f) (w 0x1c842ef8aab012d 0xd9c40a40978a2a 0x7c2db82d08a2b 0x177e18683548b6f)) (q (w 0x692370c2d7137d 0x7d426a49c18052 0x176c41349db890a 0xb7c4d1899707da) (w 0x1c1e38380969557 0x179421e835b0dc5 0xd6c21e46e38be2 0x1b8c4c1443d94e2))))) (q (q (q (q (w 0xb7c39088010b3e 0x10fa371c1150e3a 0x1b8c38f8809087a 0x45438e872105be) (w 0xebe1d7841c887b 0x10f42fc46e3942e 0xc9c1aa443d8e0e 0xf4a404ca171162)) (q (w 0x1c62538c3ad019a 0x110409880ff134a 0x30c36288010be2 0x1f2c1eb835b0e3e) (w 0xf9434182df061e 0x269608a871d07b6 0x1c923f5c31b0fd5 0x200430e87291446))) (q (q (w 0x46c0c7805c955b 0xb34362871508e6 0xf3c50f80ad0192 0x285c2ef405d87a6) (w 0x1741ca83ad082e 0xd9c32f85bd0a9e 0x2ab41ad843b06da 0x1c94243871b0e46)) (q (w 0x158c39483e107ba 0x1934301859f0bca 0x1c741ed83e50d06 0x20a438f89a5022a) (w 0x25c390843d0e0e 0x63e19e886c80bb 0xc6c1a8443b86e2 0x153e1b8890a887b)))) (q (q (q (w 0x1382485c37712c1 0x1f6c1ab4961836a 0x27523edc2df10da 0xd5c4db87191442) (w 0x25ca4d2c2f9060a 0x275616289b785aa 0x25ca38bca6d0e2d 0x176c4b184bf0752)) (q (w 0x292421f85fb106a 0xb541ab8351008a 0x1c745068377058a 0x13fc4f745db822a) (w 0x29b625f89729443 0xddc16283570dc6 0x13241078a208dc7 0x1b8c17d82d91182))) (q (q (w 0x1a0c32f803b11a2 0x176c47089a513a6 0x1c1c50682c706ee 0x1c8408a871d00ba) (w 0x17dc221405d812e 0x176e2498a36812f 0x1072371c2cd11c5 0x68c17143a7874e)) (q (w 0x23461dd83b08e0f 0x1144588027132e 0xb7c436830f06ae 0x2aac1f683b091c3) (w 0x3ac20549a59522 0xbfc469810d0216 0xc9c1ac8aa3142e 0x209a075c8e105be))))))) (q (q (q (q (q (q (w 0xba4e9c2df0782 0x1c7416f89d313b2 0xec44d949d9822a 0x276450b834d11a6) (w 0x269447080eb1162 0x1c7435285fb106a 0x214c38b40eb822a 0x12dc51b471781fe)) (q (w 0x265c1dd82cb060a 0x1a0c38b86c50196 0xd5c18d87f90092 0xb7c390886d061e) (w 0x268a25bc1150e3a 0x269616f83d7013a 0x274c55288d31379 0x3ac25b89a505fe))) (q (q (w 0x45438e85fb106a 0x159438b40eb8e3e 0x12436287f90d06 0xc3c1ab80670636) (w 0x251c1ad865f10da 0xb7c39480eb0886 0x1c8438f81150e3a 0x110c1ad8aa881d7)) (q (w 0x1c8407588010be2 0x275a075c1150e3a 0xb2408681a50132 0xd5c3ed88e10052) (w 0x118423c84830366 0x176c51a84db05be 0x3ac25f846108f2 0x45438e82df0d4a)))) (q (q (q (w 0x202450b88d881d7 0x1a0c0518a96896f 0x12403386c50e2e 0x17e62fc872c8acb) (w 0xc6c16a82cb0a02 0x12dc2b2835506ae 0x158c08a871d0d4a 0x197c221835b0b3e)) (q (w 0x1ca440085f1128e 0x103c25744b78e42 0x1914392845309ca 0x103e02e864b11e2) (w 0x103e20784b70e4d 0x12ba25bc4c712e5 0x192c32287178826 0x103c25f872708a6))) (q (q (w 0x1c7c39580eb0e4a 0xc9c52440eb80ba 0x2a8c28083590e5a 0xb7c1878a31097e) (w 0x288a207c3db0e42 0xc6c41248098872 0x140454782cb1526 0x200430e88090e5a)) (q (w 0x103c39284bf0e52 0x45438e805d0e42 0xb7c51f440f87b6 0x1c7a412c3db1013) (w 0x191439384530e2e 0x103c41287250c96 0x1cac08a871d01d6 0xc1441140eb80ba))))) (q (q (q (q (w 0xf0c083440f88f2 0x15962b28a168787 0x1c5e24d82790a39 0xc0420e839f1515) (w 0x118451b8483155e 0x1c7407582df1532 0xb5c53b4825822a 0x6b60d681a491a7)) (q (w 0x3ac4a58a670e4d 0x209439281150e3a 0xcfc16540eb8e56 0x15943708356904b) (w 0x110c4a3835b0cbe 0x20042cf85f10ac6 0x3ac25f87290d4a 0x1c7c08a871d0e42))) (q (q (w 0x3ac27b85f88dc3 0x1b8637084bf0bf3 0x15a41aa818514c1 0xda432f856d0aca) (w 0x1914221894706b6 0x167c325856310ba 0x1c7438d87230e52 0x109407584e3022a)) (q (w 0x1c8402e86a50846 0xb5c32941858e4e 0x131c08a871d12e6 0x3ac3708467030a) (w 0xddc32945658e3e 0x119c0c284c70aca 0x1c7c07581150e3a 0xcf41a841858dc2)))) (q (q (q (w 0x13f44ea8a248acb 0x110c1ad85f90ca7 0x1c740c2859f10ba 0x1b8439080eb022a) (w 0xc042768a36830b 0x17e61d0833b0596 0x12409088c70d89 0xf5c05685f906b2)) (q (w 0xf6c16f830f1346 0x45438e80eb030a 0x1c9421c89a8861f 0x194a02ec05d0e42) (w 0x13f402e84bf0a9e 0x1c7427b872d061e 0x1760c280eb022a 0xaba0c2c2c90999))) (q (q (w 0x1694221851309a2 0x1934400885d0fde 0x20a4075430f8b3e 0x17dc26c405d80ba) (w 0x17de3fc8a1481d7 0x43a02eca0b00b9 0xc9445845f9824a 0x197e16a83ce8ca7)) (q (w 0x112a352c3f300b9 0x1c7451586ef0e06 0x16bc394805d022a 0x1a96352872d0a42) (w 0x174370c4c70835 0x17426380348e07 0xb1417c8a6c806b 0x28ac37786a5006a)))))) (q (q (q (q (q (w 0x111c08a871d00ba 0x45438e8a2b0dde 0x2074289403580ba 0x16362c682268d4b) (w 0x106c26681830a0d 0xd44a5844710ea 0x1c7402e8a2b0dde 0x281c3414723822a)) (q (w 0x1c0c43a872d131e 0x112c22383db0e46 0x17451586ef006a 0x191a01ac1150e3a) (w 0x1bbc223803507e2 0x17408a871d1456 0x13241068a84806b 0x131c324405d89c2))) (q (q (w 0x174381c49d022b 0x1494396852d0e32 0x229a02ec5290e52 0x14a439482ff098e) (w 0x27dc28e472380ba 0x17439184db0992 0x1494396852d0e32 0x17639085290e52)) (q (w 0x1c8e01a852b13f9 0x112a392c2b30a39 0x1c8e01a805d0e46 0x1122393c33f0835) (w 0x1c64391872713ba 0x1ca4291852b0e5a 0x111a391c03500ba 0x1c9e02e86e18dc2)))) (q (q (q (w 0xd429389f30e31 0xd402e87270e5a 0xf0449647278e46 0x185e2e78616903b) (w 0x27f246cc5011259 0x112446c872d0a4e 0x1743918727103a 0xdbc20d4035806a)) (q (w 0x1c8e13a851c80bb 0xdd61b783750c91 0x143a393c45b1045 0x2740b7481d9116) (w 0xb841eb48e1805a 0x14e42bc81c89353 0x274e1fa83d69367 0xeac1ec834f0841))) (q (q (w 0x27561308744869f 0xf944ebc0c30d09 0x116c25e49d98e8a 0xf5c1dd882693bb) (w 0x27de4aa82e113e7 0x14fa4fec3150e6d 0x3f429e4a0781f6 0x6ec0df851c9417)) (q (w 0x3437341bb804a 0x7ac0d64a0d801e 0x3fc39741ad8052 0x28360048a0c83d7) (w 0x1b1a50bc06d06b1 0x3fc39b41eb83d6 0xd5a515c72f1443 0xcec1974a3f80e6))))) (q (q (q (q (w 0x298644883469493 0x92533c37d0895 0x9603f8083036e 0x6de0fc84870fe1) (w 0x1fc6289880d08e5 0x1b9a406c1b30351 0x12ca536c06500c2 0xfec3484a778622)) (q (w 0x2092542c25b1116 0x1082548c97b109e 0x2a4e1658421873e 0xdcc1bc83e71081) (w 0x10644204a979236 0x2a2e16a8a8a9533 0x2a5c48d806106a6 0x2a8e4208a99073e))) (q (q (w 0x2a96170806506a5 0x2a6642083ab1531 0x2a9454c8aa30dfd 0xd5a54cca971236) (w 0x2102551c2e100ca 0x34c37f4aab883a 0x2a8c37f4aad819a 0xc9454b8aab0756)) (q (w 0x2a5e54c891b1082 0x2a6603680710dfd 0x1bfc165833f1541 0x2abe48d82e105aa) (w 0xd6401380430dfd 0x117c25e8aaf1522 0x20841d583a9073e 0x2a46420891b123a)))) (q (q (q (w 0x922557c41f1081 0x147412c84e511be 0xcc12d87f491bf 0x249c53282950b4e) (w 0xddc42786db155a 0x22ec499807106ae 0x4d42338a910752 0xc9437f883d1246)) (q (w 0xe7c16582d50756 0x210448d8aaf0632 0x2ac63698a970cb2 0x147c1b681fb09ad) (w 0x2ad614880329567 0x1b7c0fa8993108a 0x1241ed83f71192 0x1b6c1bb83570b16))) (q (q (w 0x15fc31c861f1566 0x2ac44988a650b4e 0xb5441e8923026a 0xc6419282cb0dfe) (w 0xea41cf88bb155e 0x1b4c48d851f0756 0x24cc4208a970cb2 0xdde55584671522)) (q (w 0x29d41658a35081d 0xb7c48e831908c2 0xea448d83770dae 0x210420f8841073e) (w 0x23842ac45a79556 0xc6419284610596 0x169c1eb8aaf123a 0x210455583a9073e)))))))) (q (q (q (q (q (q (q (w 0x246c1bb86d705be 0xf3c47083d686ef 0x92430284748b4f 0x18e618c84188c0b) (w 0x23ce3fe88f309c9 0x2a46420891d083d 0x147c2c3c58703c9 0x24c254bc1d70f9a)) (q (w 0xdcc1ad8a9700da 0x29d437f831906a2 0x103c24281870052 0x209c02484790906) (w 0xeac1bb842d1236 0x2aac1e38841073e 0x2a644134a97899e 0x21041cf83ab1236))) (q (q (w 0x246a54ccaab078e 0xe4a558c8411066 0x133c48d82ff10ea 0xa6449343939082) (w 0x7143d5874f115e 0xc3418c88fd14ea 0xf1c48d839306a2 0x22cc45d89331262)) (q (w 0x2aac1d48461152e 0x2a643e68a911082 0x1eaa1c9c377085a 0xd4418c8a7511e6) (w 0x1bfc032839306b6 0xeac1ca891b1562 0x22ec1e383db0f52 0x10b42308a971166)))) (q (q (q (w 0x210455583a906ee 0x246c41380491522 0x2aac1e38841073e 0xe5453f86128727) (w 0x28d445988bb0f52 0xe7c48d83190596 0x10b423083930f4e 0x210455583a906ee)) (q (w 0x22cc45d84af123a 0x24cc23082cb146a 0xea4186891d0632 0x21041cf83930f4e) (w 0x2aac1bb842d1236 0xd44485882a8c27 0xe4c3d386131057 0xddc216891b078e))) (q (q (w 0xe4e4208aab073e 0xcc026825b11b9 0x249c14d82911262 0x261445983d7155a) (w 0x19b409383930b4e 0x1bfc41e892306f2 0xb2c16a83ab064a 0xc642168aab073e)) (q (w 0xddc420891b155e 0x97c28e87aa8c27 0x18cc2ce824704b2 0x184c3a7821f09d6) (w 0x20f449187a9072a 0x249c05683ab0dfe 0x22ec18083d7155a 0xb542d389851166))))) (q (q (q (q (w 0xc941cf83190596 0xddc21683931236 0x24744208aab0752 0xc9437f858b155e) (w 0xeac48d8393155e 0xaba1bbc8411556 0x33c4354393910a 0x184e04d8172885b)) (q (w 0x13d437fc2370459 0x221652483569083 0xf62457c85506ad 0xea427a48b392ce) (w 0xea411b84f49177 0x23cc11684f491e7 0x4f435748f38752 0xe4e12d839291fb))) (q (q (w 0x1bea48dc2a306ed 0x69248ec0cf0196 0x248e23c84830366 0x249e2a4893f03c9) (w 0x248c22884eb0c66 0x19ac3ce81f7043e 0x19c0378089075a 0xeec413804910f2)) (q (w 0xddc4cb83d7072a 0x1be43ca891b0e3e 0x1cdc47582df0ee6 0x18642ce88ec9263) (w 0xc9c3cc81c5096a 0xd64228825b061a 0x247409089230d1e 0x24c405680cf0186)))) (q (q (q (w 0xa7439b80330e9a 0xddc16f82a1052e 0x1e5448d871f11d6 0x19aa476c7730df2) (w 0x7e40fb879b06fe 0x24c64f983d8923b 0x16942c98249015a 0x1a3c09b825b055e)) (q (w 0xd5c19d891d0bee 0xfec347493386b2 0x2374472825b0f3e 0x19c1eb866b0272) (w 0x147c49980490242 0x1cdc0c582970066 0x239433549338542 0xd52472c04900ce))) (q (q (w 0x163a49fc851067a 0x121c0fc81b7086e 0x974472893f0f36 0x1fe41f783fb0f3e) (w 0xb84166818b0a3e 0x94335443787b6 0x1e72472c1f7123a 0x86c10f845109ea)) (q (w 0x164c3ee824508ea 0x20fc47282af0b4a 0x10dc347813704b6 0xa5c019851f078e) (w 0x1cdc0c5829d0e9a 0x239649982cd0542 0x23c10f89e508ad 0x91423a81c5002a)))))) (q (q (q (q (q (w 0x1f740f081e50492 0xabc2d287fb0b26 0x19aa4b3c18b0a3e 0x7d40fb891d0106) (w 0x1dcc37c883f12ce 0x48a41fc2cd0066 0x287c079809910f2 0x96412d868f0186)) (q (w 0xa5c01982a10e6e 0x1c7c476894111ca 0xddc47587931236 0x1a3c033880491cb) (w 0x247609c81370cd6 0x24cc48e88e5107d 0xa7439b80330e9a 0x23ac1bb82a1052e))) (q (q (w 0x250448d871f0f26 0x7143d2483f91da 0x23b614b837691cb 0x1a441fd80a301e5) (w 0x1ce412c888b04b6 0x1a441d680a0923b 0x86c10f81330f52 0x1acc48e824510fa)) (q (w 0x1ce40f285810a86 0x32c14e874f0542 0x19c33681f70092 0x23b4019837711d6) (w 0x246c41f84290e42 0x1e9c46786308143 0x10f41b884eb06b6 0x1ea423082cb043e)))) (q (q (q (w 0xe541d68485060a 0x265c24083bb08a2 0x1e8c16f89a51246 0x7dc05081870316) (w 0x23ac28f80670cda 0x23b4019891b0e42 0xa743a782a10e72 0x32c003883f0852)) (q (w 0x2a1439c40a186ee 0x32c050812286e3 0xeec1eb40a186ee 0xdda43ec2e112aa) (w 0x28443c88cf8246 0x19b409987f4923b 0xd5442883730f4e 0x1f921b9c2cb063a))) (q (q (w 0x259a4f2c7a70a02 0x27ce12d81f70266 0x27cc336837f0049 0x1694239837313ca) (w 0x9242cc8593102e 0xb7c16a89410316 0x1bf43ba88eb059a 0xa743a7891b0e42)) (q (w 0x33c43580ad10f2 0x30c348825b0142 0x1ce44768033123a 0x20fc21483770542) (w 0xdce1bf866c804b 0x27960fc81f70f4e 0xabc3d3813306e5 0x191430f85af09b2))))) (q (q (q (q (w 0x114424284b50c32 0x62c3d189230902 0x7144f28307030e 0xd6c18683270f4a) (w 0x96c012835706b2 0x33c061886b0d22 0x28443c891d015a 0xa8414e87390e9e)) (q (w 0x10a439088ed0066 0xddc28f88eb107e 0x23943a740259236 0xc1e22884b48143) (w 0x120a1b9c10b0d65 0x62c3d1861985ca 0x73c25e461f830e 0x20fe30884b2839f))) (q (q (w 0x250a43cc3050901 0xc1447f848111ba 0xc7c2fb899514ea 0xddc0e2896d083e) (w 0x23b647884e891cb 0x23940f1891d8afe 0xe541d48905043e 0xf641eb813903ee)) (q (w 0x18c014802b0cd2 0x1c740248025000a 0xcc15089071236 0xddc14e874b052e) (w 0x107a38ec3730856 0x941d586f7008a 0x107438e83730856 0x1c761bb8121004a)))) (q (q (q (w 0x1a02472c21f0dd5 0xb7c24149e58196 0x5bc46e85d713e7 0x1244a281750022) (w 0xddc037806700d6 0x2516090837691bb 0xf5c07b82d5007d 0x96412e861b07f6)) (q (w 0x441b9813911ba 0x1ac037817900ce 0xa5c0194a4986ee 0x1bc03586e71492) (w 0xa844a283770e3a 0x1c74037806b0d02 0x1c74012834f06ee 0xd3c0124a49928a))) (q (q (w 0x23721a7c9450e3a 0xa5c373803304b6 0xddc037806b0542 0x29241a78011026a) (w 0x1c74035806700de 0x233c1a7c37306ee 0x92422989368e3b 0x23cc12d81c50bd6)) (q (w 0xa5c14e80330dd6 0x18d4373818b02ea 0x120c18683230bae 0x20cc0b7817506b2) (w 0x30c4f280ad12ca 0x233e067883301a2 0x22c246ec5430495 0x22c60678833119e))))))) (q (q (q (q (q (w 0xb2a467c10b0d5d 0x22c446748f385b6 0x9448d83770e3a 0xdce1a783730856) (w 0xd3c1b985710245 0x248a012c02506ee 0xc8c25e434f85be 0x1c760c688ee86e7)) (q (w 0x198a458c2370465 0xb344b348cf83f6 0x27dc4198680926f 0x2516347841d0756) (w 0xc6416582d50bed 0x17de20e839f083e 0xb424b2c5790a71 0xe4a20ac2b9082a))) (q (q (w 0xc94373439383f2 0x10744fb841f0756 0x10a439b811d0542 0xddc15080250e72) (w 0x29262a481e092cf 0x29fe33684290cd5 0x2a1634884290d1d 0xddc548c11d0049)) (q (w 0x10741d586ea952f 0xea42f54a9993ee 0x87c4b489f7083a 0xabc2d28593048a) (w 0x2a6654c812504b6 0x2a62555c21f0489 0x10342fb89451066 0x24dc49945f7853a)))) (q (q (q (w 0xa743c987730e9a 0x16943fd81e102d2 0x94092851f055e 0x62c1bb82970066) (w 0x1dd43d088ee926f 0x7840b489370852 0x2c405b85a50ff6 0x147c12d8393055e)) (q (w 0x7e40c58025024a 0x2c61bb82970066 0x163a05bc4290d65 0xb3421b879f12b6) (w 0x24cc1b6825904ba 0x29fc05b8793126e 0x2c4542813b0286 0x147c0c581f90bee))) (q (q (w 0xcc4b38467004a 0x2c61bb8a97052e 0x107420f83ab0ca5 0x1c8421489f70e3e) (w 0x2c648d8a970162 0xb2c2eb816f0ab1 0xc8c18c832508c2 0x107c1d4839f0756)) (q (w 0x2de08e89f7083a 0x96412f851d0f79 0xddc05b8024886f 0x7e431240b78162) (w 0x2a5c42a89968b1f 0x250416f863d06ae 0x265a058c0b1016e 0x2de16f863d115e))))) (q (q (q (w 0x17de1dd83c7104d 0x10a63d384290f35 0x10a4312c93f0595 0xf6405b89f70162) (w 0x194e1e085f712c6 0xf5c16a83bd0c49 0x27dc05b865307a6 0x23ba058c0b10852)) (q (w 0x2c2214c2bf08c6 0xb2a058c3771522 0xe7c2fb862592ae 0x2c454b8875083a) (w 0xc1417d83d68163 0x5141b8851c8bef 0xa84483802504b2 0x5161bb82970066))) (q (q (w 0x62c228847b1285 0x23aa329c4eb030e 0x912390c0b1083e 0x16942c9862b0ca6) (w 0x49428f8145055e 0xcc48d896f004a 0xa743a7821f052e 0x5161bb82a1120e)) (q (w 0x187c0e2891d03c1 0xc7c49c846112da 0x5142fb82cb0642 0xe7c1ca891b12de) (w 0x241414e874f043e 0x241c475841d0752 0xa2c3770542 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(18,15033696351),(23,14497235079),(25,12885680192),(26,11677712430),(46,1121520016837714127),(75,111528129662833257819537440),(80,8634085135073625366571),(88,123159195009119),(91,127007485771918),(117,13023977838920633810992),(129,3320711202731244797958),(138,16712081608),(162,554659404769614230698280607792),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,26374602786),(188,92918531571846),(189,95117554827398),(190,99515601338502),(194,131957100552364),(199,127007553347789),(200,1324087980348203014),(201,1324114368627269638),(202,1324114369164140550),(210,819750800968704134),(211,1035923583082487942),(212,1035927981128999046),(213,1035927981531652230),(214,100067437764751),(219,2596448044912875706036737200742432),(221,1121515067826962569),(227,163831125229611),(228,163834346553387),(231,8670987639222433071242),(232,1053944578930204810),(245,837769596852985910),(255,4132521059414798778384),(265,7084382987553988771984),(266,1080969475564880016),(267,1013427028039925910),(270,30225580726326077035921414),(274,1378133375436873746),(275,1378164162030886930),(278,837769598330101906),(279,1089973376620331187),(280,1089971177462849682),(281,1089973376486105234),(294,9187523510829668040878),(296,23824465954),(308,1121523865061089449),(318,1116998273120780440),(319,96718788228417968880746513),(326,6711361570),(353,12322848430735546228806),(360,1468216364308684806),(361,1468229558448218118),(369,1040455772629418119),(387,1630427866859126826),(391,2596448044912654372142095438118944),(395,1486246157188956235),(418,1794261),(423,8523413689381267292294),(440,67707852650138414185193529),(441,1058470171944542378),(442,136904298864847),(443,15033679967),(457,2596428223363366232483282861367318),(461,1522266157712302098),(462,30226576990133590396829762),(467,14698586259),(471,16309248147),(481,119311307112605),(490,118761349890119),(499,14698512584),(512,136904970018969),(516,75264192600716640590872729),(519,9150666051479267909830),(522,30226244894692669781499910),(525,136904298930380),(528,14698586314),(532,54428107423750),(534,8264857500385557954656),(539,70126184012755996957401113),(541,132506654990541),(542,1058460275534569670),(551,1286177),(554,194620672491619),(555,194621209395299),(556,128656887652524),(558,15705358563),(559,16242229475),(560,16242262243),(575,16712081625),(580,1094498968963268755),(581,299613227610306595872917962786),(582,1621357445551800392),(583,1621361843598311496),(584,1621361844068098120),(603,8892384605701536342214),(623,911181903773496907051444265040),(645,911162559004888571988586995760),(650,279804675603033005059975168034),(656,28992077918),(663,1751936541212688390),(664,936862532081139847),(665,1769950939722170374),(666,1693419986854797337),(667,11142297321521979711530),(668,26039058466),(669,4206308040657774854162),(670,1823994135250616326),(671,1842008533760098310),(672,27448344610),(673,3449143),(674,316946806048744554688024018976),(675,4722803383716721328160),(676,3547439),(677,1364661063421394992),(678,3186959),(679,132505379938511),(680,3186967),(682,4132543606553617956898),(683,3547417),(684,127008761258150),(685,3383583),(689,3514655),(690,114363102503110),(691,14499591248083033849922),(692,3187043),(693,96718788444595699400957984),(694,14315123807345938333762),(695,27112800290),(696,14698078355),(697,3186983),(700,3186987),(702,1013425378772484246),(705,20335034462),(706,2744623),(707,316946806048744545341571121166),(709,118761216139399),(710,1751962931102638098),(711,792320314938127968942891991065),(712,1382641371768307718),(713,3383607),(715,119311240364231),(718,3547447),(719,28723642462),(721,80273610948675),(723,118760544723082),(726,2892097),(727,3547457),(728,3187015),(729,247613398103517356855681761286),(730,128656686538890),(731,3689700135100028870690),(732,3318091),(733,14942313105852063088706),(734,15052993570294320398402),(735,3318099),(737,3318109),(739,711649014735487006),(741,3383631),(742,21269554674675570541391111796107165713),(743,3514703),(745,3187027),(747,1035908187906162790),(749,1121528813870399695),(751,114363101986891),(752,38689574254288856049926223),(754,3514715),(756,13652112894447615426644),(757,1089951383434608754),(759,1080944184179867760),(761,2454451367624149564049094705676313),(763,15638012054),(764,10537304097),(766,85771705991302),(768,233653402157098),(769,3449191),(770,31133455732197912253612054),(773,199026302345314),(776,2973999),(777,98416425255046),(778,3481963),(779,2974031),(780,127008760971399),(781,1116972981198831736),(785,24764219486),(786,972894081637777558),(787,1089998118048170185),(789,3383667),(790,3039535),(791,3039595),(794,1053922586415644778),(796,120410617798861),(797,12986944725439260139551),(798,127007486197902),(800,114363101438023),(801,14698619093),(802,3416427),(803,1094498417932353582),(804,16711778504),(805,27918336094),(806,28186771550),(807,1080959577744744497),(808,2482463),(814,13872528070709319573553),(815,118761350357193),(832,684627416971264024),(849,810746350761476242),(850,4722911475605470642232),(865,15101173920),(880,136905372737744),(881,113808983597127),(883,819735405792378934),(885,837749804301860922),(887,123709286916303),(889,21542994014),(891,927821796849270862),(893,981864992377716826),(895,102266796662930),(897,16712081641),(899,1040455772629557383),(901,14698520715),(903,14698553549),(905,133605831123122),(907,1121523315305160857),(910,31133529501154859706236946),(912,123158859464799),(913,1121523865061171369),(914,1121523865061171361),(915,74962367014719950362837190),(997,133605361385670),(998,8264925050529462878257),(999,864786795631353905),(1000,12322934001327489499206),(1001,196819561537571),(1002,8634112159971199967296),(1003,113813011112078),(1004,14497235015),(1005,8634116677870720508108),(1006,3383655),(1007,1035947773545725983),(1008,1035947773546184806),(1009,62871780463815627174445190),(1010,9150621011627119288416),(1011,9150621011629736509529),(1012,1117012566838853752),(1013,1058459725644046478),(1014,2596381181641910286021285139103758),(1015,3449209),(1016,316949223900487379383126261798),(1017,3088753),(1018,96718234961208694821617681),(1019,1094503917638443206),(1020,14564294809),(1021,3383599),(1022,1693419987928932440),(1023,13023824671998182866958),(1024,27717009502),(1025,3088695),(1026,87971601784974),(1027,576527279065858104),(1028,1089998118048170191),(1029,4722803383716452892704),(1030,1049465169229701254),(1031,4464621029227030577222),(1032,8855473062466563088465),(1033,8855148803293056737310),(1034,3689727158896883679266),(1035,3481959),(1036,1914086473058533414),(1037,1080950779504451643),(1038,7626800096939443895889563747156064),(1039,4722911480553876996184),(1040,129207314825423),(1041,9150666051479267770566),(1042,14228791496),(1043,977397681265098894),(1044,1990875),(1045,1085484072322023622),(1046,116562259992721),(1047,87971467567251),(1048,954876934080757899),(1049,14698537099),(1050,3547423),(1051,1008926173902405691),(1052,1035914782559658043),(1053,1116979577060286523),(1054,112163474841735),(1055,166583192862762),(1056,8966135548799832473746),(1057,11142315338119512449038),(1058,747772005199160331514836926478),(1059,1008885485730537503),(1060,8356652372349728772538716756770848),(1061,1094477525801844870),(1062,11437526296992653131814),(1063,14027399318),(1064,8892366588004559020166),(1065,10551974489564368805902),(1067,15101288608),(1068,136904768422041),(1069,12952387614),(1070,3514721),(1071,3481935),(1072,1008911880251514910),(1073,1008911879848861720),(1074,1008911882130563130),(1075,1008926176184377434),(1076,864771402066083904),(1077,1008886590141939808),(1078,127007553347786),(1079,123708951339168),(1080,123708950970521),(1081,123709554942103),(1082,14698537165),(1083,450396249506594822),(1084,1040450824424702118),(1085,3481903),(1086,117111881121927),(1087,67705712620638843091812430),(1088,119860593131615),(1089,8301989711202151415872),(1090,70730204160228680669446282),(1091,247607957310063223079140909090),(1092,4722789847626051534862),(1093,9150593972441799458873),(1094,120411019985043),(1095,7084265876919165763648),(1096,2892111),(1097,1116998271308406814),(1098,1121528813467664568),(1099,114363102470286),(1100,136352327802993),(1101,2744607),(1102,1117015863494451230),(1103,136355549806721),(1104,136354475802753),(1105,1117015865105063990),(1106,927837191353917486),(1107,14564294856),(1108,1117012564959494239),(1109,13208413754460270542886),(1110,1117005967889727583),(1112,133053390676114),(1113,1035943376841785478),(1114,8633787858466026315806),(1115,8929278060856559296542),(1116,8634085096041432768608),(1117,133605831172274),(1118,1117019166458519654),(1119,232747236229651964539936358414),(1120,72846340956976084891861126),(1121,14295441555),(1122,132505111175335),(1123,4722789838828884639758),(1124,132505715417264),(1125,72543814295617704243101838),(1126,3481969),(1127,6862837375892594237487),(1128,1089990971155439762),(1129,1121523315976560841),(1130,1040445877024571527),(1131,3449203),(1132,136905372737745),(1133,8486484158686758821927),(1134,1896045683048497174),(1135,5050894460773731803735194545209366),(1136,116009685147786),(1137,113812742193233),(1138,56220437682920203387068467),(1139,15101198540),(1140,1400645325454360590),(1141,123159933730911),(1142,229255892582450),(1143,450396248902615046),(1144,3416435),(1145,127007821758663),(1146,4243192520506696155158),(1147,11142315338119445266446),(1148,1630423469349757031),(1149,9150639008432972570679),(1150,927830044595855438),(1151,1116976274834137143),(1152,9150422825756194070571),(1153,127007687368839),(1154,1089994268951330911),(1155,1008919578443243574),(1156,132506252411087),(1157,132505044336841),(1158,13208332681418425950255),(1159,1630361893946744879),(1160,1058466322848465038),(1161,170981776310322),(1162,129207784038539),(1163,96718788480624496352821280),(1164,113643491664804369251631160),(1165,15033819231),(1167,13614273622887838908448),(1168,824254399454986286),(1169,8523413684433464967302),(1170,7084261359569871495198),(1171,8782530966338335751312251983904782),(1172,13651108582383788974135),(1173,136355683967156),(1174,132506252378321),(1175,30225580708300132312080390),(1176,113812742258830),(1178,2974007),(1181,1085481323140268174),(1182,517972787597033546),(1187,106389641527148872540094481),(1188,1080943079768596527),(1189,15772377295),(1190,15101141152),(1191,9150449786876590481433),(1192,15101272268),(1193,1616823056242884630),(1194,115462613680263),(1196,123708951306390),(1197,136903694680169),(1198,136903694032953),(1199,123709018071197),(1200,1085495067505270953),(1201,14094508182),(1202,20066369570),(1204,1794195),(1205,1013428677642903702),(1207,1008919577906372654),(1208,128108205899977),(1209,8634058125577939419334),(1210,133605361385622),(1211,15772377293),(1212,16309248213),(1213,1058466322915647686),(1214,6715263390866586460175),(1215,6715398548333900587023),(1216,123708817023121),(1217,4722803383716721393696),(1218,127007620407462),(1219,136904298872982),(1220,8855450584058294812829),(1221,916185041101089603360561643579),(1222,1121528813870252208),(1223,123709622419609),(1224,132505111232617),(1225,62480206769714182362099314979481321497),(1226,7785453852792479875210),(1227,127007687565462),(1228,16712032473),(1229,13577380161131920498767),(1230,871548476862227118711013711904),(1231,1035925232752582790),(1232,1085494518957637836),(1233,127008090243279),(1234,127008090218643),(1235,28455207006),(1236,118761148563591),(1237,4722789852024635015190),(1238,75264192600716640591093934),(1239,38689205319407381657427993),(1240,114363102478471),(1241,477436539975327778),(1242,1035946675645563080),(1243,8634058125577939419337),(1244,13577380161131450589232),(1245,16711950544),(1246,15772319944),(1247,16309379272),(1248,819750800968704143),(1249,15101264077),(1250,14161641672),(1251,13208413754460270772294),(1252,1794253),(1253,1121523315976634537),(1254,1121523315976364201),(1255,1765467132109578246),(1256,936862535235461255),(1257,123708346933398),(1258,9150404751430072582169),(1259,819742553489719320),(1260,74960116147105199498666038),(1261,1657452767856296049),(1262,1094503917571096746),(1263,1794123),(1264,1094501717541298383),(1265,1914100217960595504),(1266,5866749245605387747352),(1267,123709018054801),(1268,123708816728209),(1269,4722789856972504432672),(1270,203423812051042),(1271,810743601982406702),(1272,1794131),(1273,127008761307302),(1274,9187564043226314375342),(1275,113809520967815),(1276,15680155844453767626766),(1277,14698561611),(1278,8043600130098720235574),(1279,14497136663),(1280,1121523865061171353),(1281,14698561741),(1282,115458788417671),(1283,15089733922307694649350),(1284,1765467133854670854),(1285,14942272563556993196038),(1286,819754099772031030),(1287,827042477460491789297842208840),(1288,15772377227),(1289,931039717589282763353918996552),(1290,118760544657561),(1291,932356186829086859),(1292,1630366294208208970),(1293,513468638348206114),(1294,136904701657289),(1295,118761349963929),(1296,981884778284761119),(1297,13577380165530571038800),(1298,16174973128),(1299,24227119138),(1300,117112149639325),(1301,981886985562406943),(1302,14496743495),(1303,127008090169494),(1304,1089990971088339142),(1305,1666395091227172946),(1306,132506655146185),(1307,127558852821199),(1308,1630361895557636173),(1309,203424348921954),(1310,1666452266368720999),(1311,936862535235526815),(1312,70124486732194071539032209),(1313,127008089751687),(1314,116561924382855),(1315,15200693613226860347424),(1316,1950085030084952102),(1317,132506252378272),(1318,15101239456),(1319,16175079584),(1320,127008089825415),(1321,1089990971088314569),(1322,203423812050994),(1323,118760544657543),(1324,1053962723154034826),(1325,127008761233513),(1326,8560329705972183711912),(1327,1666452266368647218),(1328,13023824698389683585038),(1329,136905372606671),(1330,229262872109154),(1331,123708950970513),(1332,936845489248206863),(1333,203424348921906),(1334,7637771781922016583734),(1335,136904701452438),(1336,133605159788691),(1337,1121528814004502732),(1338,16711885004),(1339,1630361894282436650),(1340,127008090022023),(1341,136903761952921),(1342,450391851661615138),(1344,576523980799459410),(1345,16712032456),(1347,1121523315305275561),(1348,136904298832075),(1349,120410752016583),(1350,1058462474557808840),(1351,1089990971088298185),(1352,123155973857375),(1353,120410215104712),(1354,1121515068565610700),(1357,936862535503929483),(1358,136903896195272),(1359,896376794978248666954993557602),(1360,1058470171206344843),(1361,114363102011527),(1362,936862535503716487),(1363,8634116677870720508102),(1364,1053969321029140687),(1365,11437499272096421175334),(1370,12550135872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc336813d0d65 0xcc48d896f028a 0x5161bb8025052e 0x187e0fb88fd0cd1) (w 0x1aba315c62b09d1 0xabc12d868d0276 0x87c30f862b0b4a 0x1c840a2842b0e96)) (q (w 0x246c4b781250a3e 0xcc1508907053a 0xea44828395052e 0x23ac1bb8025083a) (w 0x2c447589690162 0x28b2058c3771522 0x47c1bb414587b6 0x120a012c0b1004a))) (q (q (w 0x26da058c0290056 0x13aa08fc2c5109e 0x4fc359437791e2 0x18ae0c587a28c3f) (w 0x11ea16cc2d91275 0xd6c4c846538926 0x2156377844c8e43 0x112a457c06f11a9)) (q (w 0x139a02ec44900ba 0xcf425e48eb88a6 0x14402c865891fb 0x1b3c0268668920b) (w 0xfcc0124905920a 0x246e1b284d8920f 0x1ce248ec059118d 0x2984221462b8c56)))) (q (q (q (w 0x1992499c52906c2 0x24de3b186cb025e 0x266a49cc361068d 0x164365493b8a52) (w 0x14f42bd493f8ebe 0x242f541c7838e 0x243754941801a 0x171a4a1c00f001a)) (q (w 0x25160078009001a 0x24006800f10d1 0x259e18a876092af 0x11ea4b6c45b0905) (w 0x4ec085496f88b6 0x1afc1f2867a9323 0x1e7c1f2868e9337 0x28b649684e0936f))) (q (q (w 0x298609a836d0be5 0xd0a53fc13f0d4d 0xc541a34a85862a 0x2a5e166834a9523) (w 0x105c16689f90bc5 0x27e61d182ca8bc7 0x41254cc4530e79 0xf6c2244aad814a)) (q (w 0x2ac62038448955f 0xe0e1c183890595 0xe2603080650b8d 0x1352559c3610881) (w 0x2ae60fc8ab7890e 0x2aee104820f1289 0xc542cf85cf068d 0x235c2754abd885e))))) (q (q (q (q (w 0x9429689ae957f 0x127c4b049af886a 0x2b06496844692c3 0x2a04561c395079d) (w 0x1b5c16588b705ee 0x14b4270847b098e 0x1b2c56080250da6 0x9d40da86dd08c2)) (q (w 0x147427b8501035e 0x251424f847f097e 0x14045604ac58a06 0x2b2632284b0958f) (w 0x1b42565c2d712e5 0xe2c1654acd862a 0x6f418284aa959f 0x714258451b8a36))) (q (q (w 0xc1417c87f695a3 0x2b4e24d847a860b 0x26fa56ac4ff1289 0x131456a49bf85b6) (w 0x26fc3fb84830366 0x9541eb49bf88b6 0xdf4034835495ab 0x2b6628e86de95af)) (q (w 0x4dc296825b13d5 0x114c40c89a695b7 0x2b7618084aa9033 0x19f256fc2650a39) (w 0x27c1194ae187ca 0xe42278c23709e2 0x1a7a571c2c70592 0xbec4da4ae582ae)))) (q (q (q (w 0xd6c2234ae7879e 0x834103894495d3 0xdec1c6890495d7 0x26c12986fe95db) (w 0x1c4c1e083a107a6 0x1bfe4df86dc84a7 0x2bbe1e782fb0a39 0x2bc614c82a10d91)) (q (w 0x211c32c81390da5 0x1d041b08734908f 0x112c1f586ee95e7 0x2bde4a8844c95eb) (w 0x42a57cc0590e69 0xb2a57dc6a7056a 0xcfc4534afd8a0a 0x5242254aff85fe))) (q (q (w 0x11660ea84589603 0x24da57dc29315f5 0x19c1c44847908e 0x1a8e00786a28713) (w 0x189a49bc2ff14a5 0xa9c1b84a5387ee 0x10a60b6842886e3 0x2ae2559c5291565)) (q (w 0xfdc5774ab98a46 0x71e0b481c695df 0x1c7240fc523103d 0x1194245471d82ce) (w 0x264e29389928917 0x24e2547c3f7151d 0x10ac55949398856 0x24ce21589329567)))))) (q (q (q (q (q (w 0x42a2c7c52b0b1d 0x10bc2f04b0382a6 0xe4e29583928bc3 0x288a0dbc52b036d) (w 0x16441124a238a46 0x28160138a04844b 0x742582c45308e1 0x2c1e25d804703a6)) (q (w 0x12aa584c2e707ad 0xd22585c47b0ab2 0x57c32c4b0d86c2 0x54c34f4b0f8da6) (w 0x2c4e2ba81909623 0x171a247ca27091d 0x1f0a513c07100da 0x186a58ac7b7090e))) (q (q (w 0x2c5e004800d001e 0x15d258cc3150969 0x2c760c88b1b82ee 0x10258fc3bd07a5) (w 0x3c0ba40418612 0x5ba590c009001a 0xd943c74b23801e 0x121c2874b258cee)) (q (w 0x6160c28506964f 0x1b22594c2e50901 0xbfc28e4b2b8522 0x32433e4b2d8602) (w 0x2cc647884e6965f 0x2c72599c1fb0cb1 0x26fc36c4b1d803e 0x91a59ac6dd137f)))) (q (q (q (w 0x173c1a54b37843e 0x33c4f24b398b3e 0x34004863493cb 0x240b84b3b801e) (w 0x2437b4b3d801e 0x1cd259fc00f001a 0x13825a0c7890316 0x127c5a1c51d15fe)) (q (w 0x1c0c5a14b45841a 0x2d0e07f86b08e07 0x20fe0e2883f1085 0x114c568862f09cd) (w 0x124c52e462f843e 0x139c31681e0968f 0x2d1c2eb84530316 0x7d457d823d043e))) (q (q (w 0x81c4f781c51642 0x12fc59d82910dd6 0x3c00680091282 0x2d1414a84f70a06) (w 0x1e5a316c703040e 0x24d4122470388a6 0x18b249ac18b15a2 0xa544f74b458a2e)) (q (w 0x18b413a826f0992 0x87c22989349693 0x24d41488942926b 0x2d240eb8a5d0bae) (w 0x2cec27b85eb168a 0x2c84006800f0012 0x96425f84c9141a 0x18b413a826504de))))) (q (q (q (q (w 0x9be07f879c84cb 0x18b639781c50e7d 0x17f249ac5250a8d 0x2d16006800f0012) (w 0x34007800910d5 0x2d2e292880a9693 0x1b3a5a6c0ff0d3d 0x1aa25a7c42f0862)) (q (w 0x2a4439a4b51969a 0x4ac3364a918e7e 0x340084b53824e 0x3c00485d696ab) (w 0x3c4a04b57801a 0x2d6602686569283 0x2d4026818b117d 0x1a1c33187530d92))) (q (q (w 0x78c2c2834696b7 0x2d7618684b28b0b 0x14825afc1570d51 0x62c3de4a499492) (w 0x3fc36c4b618e8a 0x2d9607f86dc96c7 0x1f2a5b3c37f09c1 0x2ae23e5c2f705fe)) (q (w 0x143a48fc1f9123e 0x126c3914b698fde 0x2dae28188a08e47 0x1e125b6c0ff0f25) (w 0x16445f4b6f80b2 0x25243e7876a96e3 0x1cfc0c587b696e7 0x1f1a5bac1e51086)))) (q (q (q (w 0x27aa5bbc52b0a4e 0x75404149eb84ba 0x2dee0e481e096f3 0xb8a4cec3e11339) (w 0x5c0ca42e38342 0x64a5bec1e103c6 0x94422a41938036 0x14e42b98b7c84a3)) (q (w 0x2dfe024835696fb 0x177a46ac06511a9 0x185425845df8092 0x2e0e19288e09703) (w 0x2e16030832506a9 0x11ea0cbc19715a5 0xe342704ad3890a 0x27a44c78448970f))) (q (q (w 0x246e0fe891a9713 0x14ba5c5c15710ad 0xf6c5744b8d8176 0x24be05d892e971f) (w 0x112a5c8c6ef088d 0x21c25c9c44915fe 0x12745164b9582a2 0x292c1fe8448972f)) (q (w 0x112c1e1838287fb 0xffc1c143c38892 0x2c9a5ccc4490896 0xbbc2484b9b8a46) (w 0x1472248c47108ea 0x2d9a5cec2cb0932 0x4641254b9f8422 0x3ec2974ba183ce))))))) (q (q (q (q (q (q (w 0x2e325d2c5391747 0x115c2384b8d8172 0x2e9e22a84e688af 0x14f25d4c5390ad2) (w 0x286c2384bab80a6 0x2e9e2ff8ba69437 0x2eb60a4838d0895 0x299a5d7c38d13cd)) (q (w 0x2eac2b7415f82be 0x2ece0a0810a9763 0xfa25dac65103c5 0x2b3a1f4c5670bba) (w 0x114c5684567870a 0x2b3e2a48b7c8bbb 0xe2e24a838b09c1 0xd4a5dbc14d0215))) (q (q (w 0x12643244bb9861a 0x88e11184e69777 0x79c463801b1745 0x2ef64d3887b00b2) (w 0x1222250c4a10595 0x5445c944898452 0x7145ae841e977f 0x2f0e59684469783)) (q (w 0x149c243865d156d 0x2f1618a890e8cbb 0x2e422efc5df0965 0x2f2620d8bc78a02) (w 0x2e625e5c41b0891 0x1440f14b9982b6 0x2f3e12e86a6979b 0x245a113c591044d)))) (q (q (q (w 0x1ffc221459183ee 0x2f4624b8b668fff 0x194608d865103cd 0x89e0b58093044d) (w 0x14725e9c0550205 0x231a251c2cb0946 0x2f563658035127e 0x1d025ebc91d0d5d)) (q (w 0x282a5ecc73d0926 0x13c4634bdb80a6 0x127c10784e097bb 0x2be43634bdf86fe) (w 0x23fc4ea868495f3 0x23fc4a7868893ab 0x2f8602c811a929f 0x136259ec00d1679))) (q (q (w 0x62c44446238c46 0x19e412e86609113 0x11c25d85b497c7 0x26e60fc89b88b6b) (w 0x2f963af80510cc9 0x1aa25f3c7950739 0x3fc3654be99686 0x3fc3354beb8ec2)) (q (w 0x1d44374828c97db 0x2fc65b6874e97df 0x1d1a5f9c28703c5 0x124c28e4beb97d6) (w 0x2fde140828c97eb 0x2d525fcc2090105 0x1a8a5aac009001e 0xdfc5fc4bfb846e))))) (q (q (q (q (w 0x2ff607f86ea97f3 0x1e7a052c0a501dd 0x24043e140ef81fe 0x115e2b484569203) (w 0x2fda5ffc49709c1 0xa325fbc6e50e76 0x300614087b10e12 0x2e9205fc553017d)) (q (w 0xa1c5de45538176 0x2ef6098852d0a72 0x27aa601c0ff17dd 0x2f42602c52703f2) (w 0x23a41254bd1841e 0x301e09c865691d3 0x1e425e7cbcf0d7d 0x17ba604c73504ba))) (q (q (w 0x302e0068009001e 0x1e5437c87731029 0x303e01d807e981b 0x24ea608c1010a79) (w 0x3da52dc2cd14b6 0x14042514c138362 0x305607f87468947 0x1b2a07bc2fd01ed)) (q (w 0x62c5824c17982a 0x1efc13287c29833 0x2d8e5b187549837 0x1d6a60ec0ff0d9d) (w 0x307e3a98757164e 0x30863ad81c50f85 0x1b6a611c12f0cad 0x4bc3314b339666)))) (q (q (q (w 0x1d5c0e287be984b 0x308e611869e984f 0x30a63a580590d91 0x1e62467c8cf0ead) (w 0x177435b4b6396c6 0x30b6077875a9857 0x1a22617c8370e9d 0x1a1a618c1310256)) (q (w 0x4dc33e4c3381fe 0x3fc33e4c358262 0x1a3c61cc687186f 0x3400486fa9877) (w 0x4ac33d4c3d801e 0x3fc3ab4c3f8d3e 0x1a341f287909883 0x2fb65f686629887))) (q (q (w 0x1d5c622c0ff0f35 0x31261f2875a988f 0x1d2c625c0ff0f05 0x305660a8760989b) (w 0x1a1a627c04d0cc5 0x4d433e4c499892 0x4ac32a4c51825e 0xada095cc510cb2)) (q (w 0x73a628c153040a 0x3fc3aa4c538646 0x315e1b0880a98ab 0x120a62cc1f5056d) (w 0x1345f64c5b879a 0x103c1eb4c5d8236 0x102e164840a98bf 0x318606680d302e9)))))) (q (q (q (q (q (w 0x30763a58c1d0f05 0x317a499c0591265 0x2e0c4364c5f85be 0x208c56e89a30c4e) (w 0x2c2c16f8a37081e 0x318e0a981089707 0xf5a3ffc3610ffd 0x73425e4c6585be)) (q (w 0x31a607f879698cf 0x2c8e00680091645 0x46c02c8c4b1851 0x31ae24386a49897) (w 0x141a636c2df104d 0xc2c1654c6f868a 0x24ac58f850698e3 0x2c7e10582b69257))) (q (q (w 0x121c1b681fb09b1 0x31d601881a698e7 0x1aba311c4870c45 0x31de35886b9178a) (w 0x289a020c1bf0081 0x75c5b9407380e6 0x279606189e4944f 0x246a542c42f1509)) (q (w 0x10cc5b8491b8a56 0x15ae295856a96e3 0x2ada215c42b1339 0x148c639499d8a46) (w 0x123e232848e956f 0x2e5a53ec16914f9 0x5ac4434b73858e 0x2e260a68b88910f)))) (q (q (q (w 0x247a5cbc77317cd 0x5ac10e491f8a56 0x2476219891c843b 0x10aa217c42f1671) (w 0x14ac4dc442b8a4a 0x164629385909373 0x2cf24f5c52713d5 0x30ac35c4b3983a6)) (q (w 0x2bf2615c6bd17cf 0x7ec3394c73898e 0x292a63cc1c5184e 0x1ff263dc44907fe) (w 0x1aca3f9c99d0fe6 0xb344ff47fd9846 0x317c0d98b8293ff 0x19da5c1ca3713e6))) (q (q (w 0x211436c4c2383f6 0x31f6057853e908b 0x2d343684c7f8166 0x32060288842969b) (w 0x2232641c33f12a1 0x9840db4c85819a 0x21a42f78681190f 0x30d43654c898bae)) (q (w 0x6c40d34c359862 0x4d609a86648363 0x164424855b0235 0x1d7a645c1f906c2) (w 0x24fc3ff4c8d9066 0x3fc3b088330ebe 0x1d1c34486cb07ca 0x30dc4db47ff815a))))) (q (q (q (q (w 0x207c1f28c8f9892 0x322c3464c918fc2 0x6dc130867d1066 0x20cc62141b7815a) (w 0x2b41f2867d1916 0x20cc64587889927 0x324464981b70dae 0xd414982a10ffe)) (q (w 0x6de06480ad0532 0x2ae204bc09709b1 0x21223ffc8010c3a 0x1f82645c1f91002) (w 0xd41498beb0ffe 0x3232648c2990542 0x173c5864c8d98ae 0x2a2c2cf893f0ebe))) (q (q (w 0xf4c1eb839f059a 0xd2586cc8d07b6 0x24cc3c447ff8ffe 0x24ce20f830d064a) (w 0x2a2c3c483611915 0xf6c1e983d7073e 0x2c343ff86d71266 0xa4c0db82a11922)) (q (w 0x42c34f41b7806a 0x2c3609882a11267 0x1aaa09ac1350d11 0x49458681250216) (w 0x22320dbc293036e 0xf94344888d8192 0x3fc3b0881f07b6 0x21a43a382a10d96)))) (q (q (q (w 0xa6414987670526 0xa8441c4b0d836e 0x322e3cb88398ea6 0x424130814d0d29) (w 0x169435b88110ad6 0x107404c88011696 0xf6c44687e69023 0x175c21a8c8b1022)) (q (w 0x2c340db82990ffe 0xa842e347ff806a 0x30d4417869e9023 0x4c409288110542) (w 0xa4c0db8b0d0ffe 0x267c0d88080836f 0x1ffe1ed83d28363 0x1640f3846d0695))) (q (q (w 0x1efc613878d096a 0x107c1868329064a 0x191415086db188e 0x148432585cf0a92) (w 0x1ee414c80350b3e 0xa8440d4811836e 0x17bc4b487570f36 0x6de0db82991022)) (q (w 0x323a408c2a10db5 0x4c434f481b8192 0xa84082888d8d56 0x4161198235024a) (w 0x8d63af81310d9d 0x1b5a173c84f05cd 0x171a586c7670262 0x1a92645c8690262)))))))) (q (q (q (q (q (q (q (w 0x6da245c2610916 0xa843f441b7853e 0x12d42368a488fd3 0x1e443e189010fa2) (w 0x107c18683250652 0x192c2e786450fd2 0x1f1c39681f90b3e 0x20ea236c2930ede)) (q (w 0x11b43de472d8542 0x1d6a236c1b70532 0x25a43cf472d8e5a 0xa64236861b0e5a) (w 0x9fa0dbc29f036e 0xeec584446d8de6 0x13aa379c3b1058e 0x2a6a396c16b02da))) (q (q (w 0xe404047e9808e 0x1db440c87689077 0x264c61c4a9b8ece 0x1fbc06880c9182e) (w 0xd6c40085a50c9a 0x22dc5684b099696 0xec261cc6d90d92 0x1fe41e98c8d877a)) (q (w 0x30e407f800b0d0e 0x131c1508c171326 0x169432687ef1612 0xd6c32586451002) (w 0x6dc14980351696 0x1f8606887e09613 0x20e25b2c2a116c9 0x34440d48399612)))) (q (q (q (w 0x2c2464687fe9613 0xa64005883907ca 0x1bce37988b29073 0x20e60db84bf1071) (w 0x1b04366848b0cf9 0x3fc4c986868917 0x3243f08c170916 0x20042d2864d0fde)) (q (w 0xd6c4c184250846 0xa7c41c448b9696 0xc54614834a8fc3 0x71420984b29073) (w 0xf5c18a8a969873 0x47c1fc874b1852 0x1d544c98687144a 0x30e45b143f98e8e))) (q (q (w 0x2d2c245835b07f2 0x167c2e781b71306 0x20042d2864d0fde 0xa4c01a864b0c8a) (w 0x47c41c874a952f 0x167c2e78755144a 0x47c5124839859a 0x178407f86cf1873)) (q (w 0x289408f8c1c991f 0x173c6478439150a 0xf6c1eb82cd0b3e 0xf5c1ca883916c6) (w 0xf6c1f28b090ffe 0x11741508253152e 0x6dc14c87e1006a 0x12fc0db47e1853e))))) (q (q (q (q (w 0x230c1fc47e18fc2 0xd6c4c98687019a 0x18dc2f885a50886 0xd42cf85cf1002) (w 0xf5a1fcc2930e8e 0x312440d88c31072 0xa841fc83db07ca 0xfe601a81b70dd6)) (q (w 0x206e33e88c31449 0x1d44c980ff0712 0x20e608f8355182e 0x95c12c82af182d) (w 0x17dc27081f5133e 0x22cc04f83a3144a 0xcbc24588390de6 0x110c1ad82a1098e))) (q (q (w 0x18dc2f885a5036e 0x1f841fc82931002 0x206c2e343a38532 0x534109481b81fe) (w 0x26461580f101ea 0xec461d84c909c2 0xb1c49b85f705fa 0x1ffc150881b07ae)) (q (w 0xe8c1ed83e51612 0x6dc325864507f2 0xa6401a82930fc2 0x8a41d684f481e3) (w 0x171a1d1c45d0dd6 0x258c1d683f981fe 0xa84129848b144a 0x11743f081b70746)))) (q (q (q (w 0xe8e149829901e2 0xa8453883f90dd5 0xa643f083a307b6 0x3c60db84bf01e2) (w 0x28921d1c56512e5 0xa7c07843f98592 0x122e22984b081e3 0x192c3cc86450bb9)) (q (w 0x1e743a68797097e 0x159414f80348acb 0x159614c80f1036e 0x1b4408f8bbd0f05) (w 0x1a3c06482a1144a 0x12fc27e880704c2 0x1e543b982930ec2 0x16442147e18df2))) (q (q (w 0x13843c1879903ea 0x1b442fb82d5097e 0xe8442882a1144a 0xf9458487ff07ae) (w 0x14842a487e107b6 0xa7c0db874d006a 0x3c614c80f10aca 0x12fc32288f90ed1)) (q (w 0x15963b3876d0c96 0x1f8633b883b0d35 0x1a5434d88f90d2d 0x206e46281a68fff) (w 0x206c12b809f1161 0x96413087ff0192 0x202c1ad841d100e 0x192c32280f10aca)))))) (q (q (q (q (q (w 0xa4c14c81b7097e 0x1db42ee87689037 0x192c32287670e8e 0xa4c01a81b7097e) (w 0x8ec49548398532 0x7d4157825901ea 0x17dc1eb88c105fa 0x131c3ff82cb0192)) (q (w 0xf9441c841d073e 0x1694322881b07b6 0x6dc25f88010c96 0x3c4414829f01e2) (w 0x4e409b865481e3 0x2aec09889568477 0x95a17ec435108e 0xbf414c8263020a))) (q (q (w 0x1fc04181b10072 0x1bcc1bf806117f2 0x10d442381251916 0xe61508c350192) (w 0xe405185f91119 0xa4c1508c35111a 0x1b3a01cc0f1036e 0x191436c8c39178a)) (q (w 0x13f425f86d10c96 0x3245f581310d92 0x3c41508c35036e 0xe401a82990526) (w 0xa4c0db85650073 0x12fc47c86d8820b 0x4c432586450dba 0xa8458681b7020a)))) (q (q (q (w 0x20a414980f10072 0x3c614f80398072 0xd5a082cc070d55 0xdfc5c241b186fe) (w 0x15965e3802485fb 0x94379c9c30595 0xb2c544841e8fff 0xf4c1eb839f05ba)) (q (w 0x206e01280d307e6 0x2d3c36884330f05 0xb8441dc2a11073 0x206c06983f307ae) (w 0x13f4377481b804a 0xb2c18c89b090a3 0x34c4ac887d0dde 0xe0c1c848b1804a))) (q (q (w 0xf5c223839f05ba 0x27240128951083a 0x2912458c0d31162 0x254401783d7073e) (w 0x321c33e48c1804a 0x10cc3c448f98db6 0x4a434649738dae 0x1b6c219878c933f)) (q (w 0x2c260e287c0952f 0x2d3e33e84330d19 0x22c406984c71181 0x2a408681609163) (w 0xf5c1d08a448153 0xbe0128951005e 0x29163cb84310dad 0x10c43cd8c870d1d))))) (q (q (q (q (w 0xcc323812511f2 0xb2c149829f10de 0x2564522881b1152 0x25541d8802513a6) (w 0xf5c1ed887d000e 0x34c458883905c2 0xec44aa481b8542 0x20ec437c00710fa)) (q (w 0x20ec17083a291f3 0x94069802f0702 0x22c447c881b1162 0x10f44a8402f81a6) (w 0x20e4170837b0b16 0xbc01288b10542 0x146c12b402f9036 0x20ec4f984f30902))) (q (q (w 0xec417281a301a6 0x22c40128a7907d6 0x146e0178903000e 0x116c012892d1551) (w 0x146c24182a11072 0x29e417283eb0762 0x22c401781a31206 0x1bda017c025000e)) (q (w 0x1bea28dc5c70866 0x1b6a40dc5c70862 0x702458c79b0862 0x132c3f9800d03ea) (w 0xc741a98061007a 0xfc41e58951094a 0x94377844707b6 0x1b1201ec4f709fa)))) (q (q (q (w 0x22a2252c71f0862 0x32427f84f7007a 0x33440d8839148a 0x20a406888b1005e) (w 0xd5a01ec255049e 0x10c433e424f808a 0x9842a242558d1e 0x22a2362c51f090e)) (q (w 0xfcc22882cd101e 0x29c427a83d907b6 0xf660128229075a 0xb2c18e83c706a1) (w 0x206c01289590742 0xf452288b107b2 0x921ecc02f1052 0x12921ecc3d9088e))) (q (q (w 0xa4c14f8033190e 0x22a412a844b024a 0xf4c1ed83f307ea 0x2914458802507b2) (w 0x15f21ecc829007a 0x1c7e1b786ef0742 0xa84012803d07b2 0x1b1201ec8291076)) (q (w 0x24840fc8c89171e 0x3243408129053e 0x186c2f785d7004a 0xa4c4958033005e) (w 0xbc0be85c7007a 0x140437789ba87b3 0xbc28d83d90fe7 0xc642be43d9804a))))))) (q (q (q (q (q (q (w 0x3341d5841f1166 0xf66012802f07b2 0x15f64ac89f90af9 0xa7c2528261123d) (w 0x291445482930066 0x95422581251162 0x15f41b7844707ea 0x26ec0128839019a)) (q (w 0x206c066857d06de 0xbc01283d91072 0x1e6421886d887b3 0x203e218866a8afb) (w 0x941e48a0312a1 0x13340c18c6e9037 0x22ce223833f099b 0x2a240dc0251036))) (q (q (w 0x2a60058adf0a06 0x2a4180870b0c91 0x14044dd84490706 0x94064881b120e) (w 0x133240dc03d07b2 0xf601e83d90e16 0x241c4dd82e707ad 0x94419881b007a)) (q (w 0x1e3a01ec3d9005e 0x10cc3c542e78866 0xb9c36e44cd8db2 0x206e1cf89b485cf) (w 0xf61ec8a110079 0x57c0ab829302c1 0x112c0928c870066 0xfd41f582550dde)))) (q (q (q (w 0x12944588a4507b6 0x22a40128839053e 0x32410b43d9807a 0xcc3e786c504aa) (w 0xdf41b786ef0526 0x1124223812506b6 0xa7c4588a4507b2 0xf445480251072)) (q (w 0x1e7421886dc87b3 0xf641f985648d8b 0xf601e80251072 0x22c40fd880f1665) (w 0xf6150803c87b3 0x1f3e1f583f11449 0xf4012880f9212 0x240e3e7844691f3))) (q (q (w 0x2202483c025007a 0x254440d48818282 0xe1c47c8839125a 0x9401e89070702) (w 0x5d44f9403d8542 0x206e16f89a50b4e 0x254418c843d1551 0xb7c1ab80451036)) (q (w 0xf4017802510da 0xf1c230882291f3 0x10cc36448238752 0x208c50149078e96) (w 0x111c4a883f1007a 0x111c4a88977004a 0x208e01289bb004a 0x20ea48fc7711029))))) (q (q (q (q (w 0x9448188f91046 0x20ee56a84809047 0x23e633484330cb1 0xe1c1c083e71071) (w 0xe06411802506f6 0x210a1c3cc830891 0xe7c1c189050a96 0x9428f84cd083a)) (q (w 0x28440fc883906b6 0x942228c850a36 0x2a5c01788391046 0x241c14980330702) (w 0xe1c14f88a50532 0x1bba017c823004a 0xe7c4d14381873e 0x208c1b786ef12a2))) (q (q (w 0x1116017803d004a 0xf422289511011 0x94411802f06de 0x1bbc4a889e0888b) (w 0x208c017836f007a 0xbe1508445004a 0xbc36384330e69 0x10ce4e48950807b)) (q (w 0x92222c025088e 0x22cc01248239906 0x287438782ca9167 0x1ffe16287fe9207) (w 0x2cb40568259166d 0x16743ff82cb109e 0x25cc22984eb0c66 0x87c41188b31206)))) (q (q (q (w 0x1184266803d05ce 0x10741cf892d072a 0x1ffa411c445004a 0x1ffe01284451906) (w 0x18cc2d787f51569 0xb2c59682591466 0x49448189730ffe 0x241c64184491166)) (q (w 0x118426682e71046 0x23e44968a97072a 0x111420e839f0706 0xd1449644cd804a) (w 0x57401947ff804a 0x97c12e8b4f1047 0x942459c03d004a 0x13ac232848702da))) (q (q (w 0x165446688f109a6 0x213c0568b370b32 0x147c45689bd1166 0x320c22484ad06b6) (w 0xb9c01e821f004a 0x9644898b3684a3 0xb2c4278b2d015a 0xb9c10f82510e1e)) (q (w 0xe543ff8a97007a 0x1334222841d073e 0x62c2a581e484a3 0x22944b9890503f6) (w 0xbdc470829b0902 0x146c16588c10602 0x9444838a1112ee 0xeac1cf838311f2)))))) (q (q (q (q (q (w 0x13343ff841d152e 0x9428f844506b6 0x2da4310403d807a 0xc644a8425189a6) (w 0xf4012841f05cf 0x1bba222c025088e 0x7f42a244cd868a 0x1334222451b8066)) (q (w 0x1cda01ec03d004a 0x111601786c70862 0x2542266c31b12a1 0x92260c9090982) (w 0x208c12a454b92a2 0x1114012825f04ba 0x19ac21886588e1f 0x9244f185988863))) (q (q (w 0x111428f818b07b2 0x921ecca451162 0xb341d147ff8f9e 0x246431b87dd138e) (w 0x291422987ff1162 0x112c1ed870f1552 0x9441c86c5088e 0x26ec01e88a90afa)) (q (w 0x1f644e34823804a 0xef428786370fba 0x112438786ef0a3e 0x15f4229836f12a2) (w 0x2e0c52284870d8a 0xdec45888a908c2 0xf441c80251046 0x208c1b789510aca)))) (q (q (q (w 0x15f601e80251072 0x1b161f583f11379 0x20223ecc025088e 0x942be87d91906) (w 0x942411c03d1072 0x1124387835b0a3e 0x208c52284871906 0x1f641bd88b11152)) (q (w 0xf441c80250afa 0x15f43ec8c830aca 0xf6012803d1072 0x63c41c42519052) (w 0x1596128802512a2 0x2d401987f50cb1 0x191c123829515ae 0x22ac27a818b0436))) (q (q (w 0x20e41a882cd078e 0x16742d783f1007a 0x246431b87dd0c7e 0x22a41fa825504be) (w 0x94422280251376 0x4944a8833d07b6 0x117452288b10896 0x94401287ff0aca)) (q (w 0x11221f8c025088e 0x21441f845658e1e 0xf41288839004a 0x11440f784bc87e3) (w 0x1f740c589c7094a 0x246424386370fe2 0xd4412f8a45059a 0x133412a886d06aa))))) (q (q (q (q (w 0x111428f83db07ea 0xfc426088b11152 0x94401288391376 0x22a212ac025088e) (w 0xdbc2a584f90aca 0xf441c82550dde 0x10c21f8c251004a 0x20e4012825506fa)) (q (w 0x49428d443184a2 0x9428f8449052a 0xfc41ec84a50862 0x291427c88a9090e) (w 0x152c1d080ad1346 0xdbc377871f1162 0x9541ad837b06fa 0x9401e82511072))) (q (q (w 0x9460c5884c807b 0x95632b81330cf5 0x9463a082510f71 0x1afa1ecc2a30079) (w 0xabc2d487ef0a22 0x27543ff83d90c9e 0x5040a4814b0066 0x112c1ed83f5024a)) (q (w 0xbc012851f088e 0x4cc34c402f807a 0x5e458540338cea 0x220401e43d982de) (w 0x94439443f1804a 0x10c61708a5684a3 0x1cd4330891b0e81 0x944dd802e888b)))) (q (q (q (w 0xbc1f88386805f 0x51c22443f1804a 0x1306151834e894b 0x107a266c2f7079d) (w 0xe1c017451b92d6 0xe7c4b5451f804a 0x320c08e841d083e 0x94017803d0a3e)) (q (w 0x21cc10b411d87e2 0xdbc01e8c830dde 0x960178025023a 0xf5a017c94f0e61) (w 0x195a01ec02b004e 0x13c335411d825a 0x313401280ff118e 0x2d412d85cc842f))) (q (q (w 0x1d1c343866303fa 0x4940ab815102aa 0x2d4c36943f1804a 0x1e12095c12b0d22) (w 0x4c43b44235846a 0x4c43b0451f8f4a 0x147c36c454b8da2 0x1596094867a8a3f)) (q (w 0x8ec34881330cd9 0x62c2c181e68477 0x152c3c9457d804a 0x160e24f82688a97) (w 0x17363c183610f35 0x1e42323c15b0899 0x1afa387c75f0a4e 0x1ca6355871f8a4e))))))))) (q (q (q (q (q (q (q (q (w 0x1f663cf85270ec1 0x1fc644c8b770ed5 0x1cc216ec2dd1079 0x1fd6012802f1356) (w 0x224a3ffc88d0d65 0xd8436d482381fe 0x14b43b548398d9e 0x4d43b148818a52)) (q (w 0x148c3df41358476 0x14943c8423b8f86 0x149458b488d8f0a 0x14943d248999692) (w 0xa0401a81c51202 0x14943c948a5804a 0x71418348a98f3e 0x22b64ea82ae860f))) (q (q (w 0x159635585650d3d 0x22c6338818b0cc1 0x24fc3b3857d0e61 0x23060638a429167) (w 0x23e6104820f1285 0x178a1eac39507a9 0x941e983d7072a 0xb940d084828bc7)) (q (w 0x240e12e8b688343 0x1d02483c90503c5 0x1932489c7b90316 0x1442c3464d804a) (w 0x1dac3328a2706ca 0x246e56686d89233 0x7ca08ec11d0d3d 0x9240fa8049030e)))) (q (q (q (w 0x20d42ce82af0236 0x46a490c0250b5e 0x94221411b804a 0x10fe012843e8887) (w 0x110220bc025082d 0x944244441804a 0xd1e01283469093 0xd0a1a4c0250691)) (q (w 0x941a54343804a 0x231e01288c68697 0x1fb245fc025117d 0x944c147ed804a) (w 0x251e0128946925b 0x26aa2f9c0250be5 0x94400494f804a 0x201e01288069003))) (q (q (w 0x192a290c0250a41 0x942cf464b804a 0x255601289a68b3f 0xb0a4b9c025141d) (w 0x9401a42c3804a 0x202e012880a806b 0x2a0240cc0251031 0x945304983804a)) (q (w 0x269e0128ada934b 0x207a2a3c0250a8d 0x94548481f804a 0x161601285849357) (w 0x27aa4f0c02516b5 0x945a549e3804a 0x24d6012893493d7 0x22224fcc0251491))))) (q (q (q (q (w 0x945ea4889804a 0x28ce0128bdc941f 0x31aa522c0251809 0x943284a49804a) (w 0x29860128c5c8ca3 0x2f5a352c0250d49 0x946254a71804a 0x25e012809694f3)) (q (w 0x3c201cc0250071 0x9423640f1804a 0x2a060128a9a88db 0x315a0dbc025036d) (w 0x941874a91804a 0x188e0128622861f 0x1f12012c02517c1 0x1b8254bc52904ca))) (q (q (w 0x278439746e191b2 0x2a6e151803493c3 0x1e6255ac1270cc9 0x13c08d4acd838a) (w 0x2b6e026811a95af 0x1af256fc31910d9 0xf440d4b1782a6 0x2d3e14a80349697)) (q (w 0xd225a9c83515ad 0xf8c2de49ff93fe 0x8e413d4b5b87be 0xc540e285848473) (w 0x16b62d684428b0b 0x1af25b1c29f0069 0x2e1c3e24b698282 0xd5a5bbc1f503f2)))) (q (q (q (w 0xcf41654b8580c2 0x107420f839f170f 0x2d8a5c7c0ff0f3a 0x34c4d44bbd80b2) (w 0x147424e89c49353 0x2f1e02c8348938b 0x13c612b829909e1 0x2f561ae84250881)) (q (w 0x12a25ebc89b0691 0x2ed408d44a98bee 0x2f7620f826e976b 0x2561da80950b65) (w 0x22e1dc808b0b65 0x794046801b11dd 0xee641a85490236 0x25025f0c3ab132d))) (q (q (w 0x12742704bf98992 0x125c1338a40980b 0x7544c6419b8336 0x99e2d6827e83ab) (w 0x147427881b30951 0xc64137427f87a6 0xfec135827e8953 0x16b6155892684ff)) (q (w 0x249e139826d1281 0x1af2520cb1f1281 0x42a58fc1250216 0x131c3e24c07827a) (w 0x1af4603867706da 0x22441a44c1794ea 0x2052448c3610886 0xbe44bd481586d2)))))) (q (q (q (q (q (w 0x1f2217fc8a705fe 0x1992453c525152e 0x22141ac4a9786ca 0x33c0658868910b) (w 0x30e656286de9857 0x2b5a61dc4530f85 0x2d225ebc04f17ae 0x1472625c9570a5a)) (q (w 0x242445044dd89ba 0x2dae5b58c4a98af 0x137448481b50992 0x127451241b598ae) (w 0x315c2a781b509c2 0x1e9c2958762836b 0x6d45c8849d9102 0x137628087f0836b))) (q (q (w 0x6d426e850118ad 0x137623f849c836b 0x1fc2440c1b507e6 0x6d444088a10f9e) (w 0x1d6c2938746836b 0x1f2450c87bc9103 0x14b43b34a198f86 0x14ac35d4c578f46)) (q (w 0x1e94296876898bb 0x1ce4296873098d7 0x317662e86aa98df 0x1db2643c21f0ead) (w 0x1da2644c7a90a5a 0x1a22647c7c30a4e 0x1182648c69d0a4e 0xcf420d4c9389ee)))) (q (q (q (w 0x325e263832e992b 0x3fc44981410e51 0x1d84295879a9933 0x1b6c29586ca9937) (w 0x1d7c2968784993b 0x13744504c9f836a 0x328627b8c8889bb 0xba651c9e30cf1)) (q (w 0x254426e402f93aa 0x1d142938730994b 0x32962638ca4994f 0x112a654c14118b9) (w 0xa843a04cab8706 0x32941f987f0995b 0x14ac3c644dd89ba 0x1122652c1b50ebe))) (q (q (w 0x137462e8caf82aa 0x4942244cb1893a 0x13dc49b86f29967 0x10342238c5d1312) (w 0x12743f884dd036a 0x2b5c44d83468de7 0x25ac33280ad009e 0x111c1ad839f0706)) (q (w 0x107426e8449024a 0x326c24e841f061a 0x87c12546f38de6 0x13746548448926f) (w 0x1bce3798c9d093a 0xe420a4c1490891 0x213e42789899386 0x137424e8447036a))))) (q (q (q (q (w 0x2f5c4398c9c98bb 0xd6c33a8c5d015a 0x13742248125088e 0x3176379852b093a) (w 0x317416684f71461 0x1fc40da8cb115c6 0x2b8e24e84dd088e 0x34c2f785170151)) (q (w 0x111c1c187f101a2 0x127426e844901ce 0x14ac26e8c850a36 0x2a6571849d0de6) (w 0x2a413d80e70a35 0x2b8c28184dd0892 0x2622054c7f1093a 0x6d405480e7965a))) (q (q (w 0x137422383830fe2 0x9e407340a9893a 0x137424e8447036a 0x21cc4b540e78fe2) (w 0x39c2248161083e 0x127426e84470706 0x2b45a985d081cf 0x13c186896b068e)) (q (w 0x39c0a08c9d083e 0x2b8c224812506b6 0x127422383830cea 0x137405486f30a56) (w 0xa8c0c580348153 0x1fc428080a881cf 0x114c0c586048153 0x31bc6358c5704b6)))) (q (q (q (w 0x11220b0c52d0d22 0x9644a9427b8282 0x62c2298aef08ea 0x11844fa8767136a) (w 0xd427181b50ed2 0xf4c05683cf059a 0xa74440449d89ba 0x137445084491932)) (q (w 0x140426e8ac08a2f 0x189c0b0849c8a37 0xf3c16684e3097e 0x146c63783d3015a) (w 0xa8c512803509ba 0x287c1e9850101a2 0xe5405484dd0a2e 0x1b846504161881a))) (q (q (w 0x2a40b08517093b 0x9ec20e86b082c3 0x145e1ca816109ba 0x58428b841d10cd) (w 0x114c49e4161872a 0x31ac51a8c570a2f 0x228427b84611912 0x131c1f384bf061a)) (q (w 0x140c62543e7883e 0x5841f380a88a37 0x322418a851687cf 0x27d228bc8a109ee) (w 0x181625f84610546 0x228424e84e309ba 0x145c635449d8152 0x219c24e8c57097e))))))) (q (q (q (q (q (q (w 0x5860b080a907ce 0x58426e8ac10151 0x9ec39443e78a02 0x58626e816107ce) (w 0x28641f3c3150fb1 0x136c23e8645083a 0x2b5c166855d077a 0xd6c1c6867917ae)) (q (w 0x58444984471582 0x228426e8449024a 0x61c2308c8f0152 0x324405a802f0492) (w 0x12fc0b08893194e 0x13f4560449d8152 0x323c1f383468a2f 0xef425f885f083a))) (q (q (w 0x19940278ad70ac2 0x111c560835b071a 0x49428b849d0a4e 0x137405488a10892) (w 0x224c6538c91016a 0xe3422343e782c2 0x228405484dd0cca 0x19e465786be893b)) (q (w 0x2284224812515ae 0x329c64880b509ba 0x12722aec1611126 0x158c56b855d0a4e) (w 0x324405a83e70b36 0x112409281611126 0xf9e65384dd1142 0x112424ec1510d55)))) (q (q (q (w 0x54438f88a109ba 0x157626e88a10892 0x58414c88231101 0x1f621f3c55d07ce) (w 0x228456083e7068a 0x1b841f3c4dd0152 0x14b4332455d8152 0x132428d459b8cda)) (q (w 0x2a4270849f0c4f 0x14042b346e187ce 0x166c10186e10de7 0x218402c804f006a) (w 0xf9c0b080a90aba 0xf9c2c186268abb 0xd2a2cdc0a909ba 0xf5c20f82cd061a))) (q (q (w 0x20d442f811b015a 0x31aa313c6330c62 0x27d462b8453097e 0x114410f88650536) (w 0x2a426e84e509d2 0x322420e839507ce 0x166c637862709ee 0x21842ae83e709ba)) (q (w 0x4a43b1459b82c2 0x189e4308863186a 0x18c624f827910b1 0x166c264862716d6) (w 0x2b1c1f381610152 0x166e1f380a909ba 0x13dc4e584bf08c1 0x46c44d834a8c67))))) (q (q (q (q (w 0x31bc63580b5062a 0x2b0443182cd10ce 0x147428082791462 0x160c2cd855d097e) (w 0x13dc0b0817f158a 0xf9c26e80a9093e 0x2a4318862682ff 0x11240bf83e702c2)) (q (w 0x58626e817f024a 0xf9c28d84c90151 0x14041f3416182c2 0x137405481611582) (w 0x6d4563870e8153 0x13740548ca5193e 0x5862648b3e8153 0xb2a0bfc5030c66))) (q (q (w 0x75459084c711a6 0x18cc281817f0a9e 0xa7447c417f8a02 0x19141578ad11916) (w 0x84c400864b0b4a 0x9640fa80a913de 0x200452341b592ae 0x80c00881390427)) (q (w 0x2d5c5a48453036a 0x2cec4ab89411212 0x140c007800d0012 0x7d4264825912c2) (w 0x13dc27084bf0a3a 0x191454f400f8152 0x114c326864b0c06 0x2cec5ab84f71282)))) (q (q (q (w 0x121405484c9097e 0x1cba007c00f093e 0x6d65ba87531112 0x298c0bf8503001d) (w 0xf9e099846c801f 0x3c2c1850302c1 0x139c46b864c82c3 0x146e10f84e689bb)) (q (w 0x1e3c05489f11305 0xba448f455d801e 0x131c25782cb0626 0x1e1c2ae8783072e) (w 0x140432586450dea 0x3c3c780a91306 0x1e2427b878f08a6 0x1e2a0bfc17f001e))) (q (q (w 0x5fe007817f097e 0x2552189c1f90a89 0x30243af455d919a 0x189e0fe84d68b37) (w 0x255410988cd0a15 0x1b862658b3e8a17 0x12d2387c8ed0c95 0xd238fc16902da)) (q (w 0x18044aa47298536 0x1f661dc85208c03 0x14721c2c385010d 0x18544aa42398472) (w 0x208e0ee82488fe3 0x8c2430c14710e1 0xd842214863813e 0x219e0a88c7a90cb)))))) (q (q (q (q (q (w 0x167a439c23f0921 0xaa412248818b9e 0x11f40d683569127 0x11f60338356835b) (w 0x1cc244dc3150c01 0x31e44674445888a 0x14f2450c1e503ce 0x23b63e889390032)) (q (w 0x23e62d286371325 0x12d248fc0a90c95 0x9743a347f18fe2 0x84c365493d8eb6) (w 0x30c43b149538152 0x26260fc81e092c3 0xaec15f84af0ef5 0x1ecc3bf85149327))) (q (q (w 0x1f241ee83e10e1a 0x17ac4618b869397 0xd541ab87e905aa 0x17ac0238bdc93df) (w 0x7cc4f7882d1186 0x15142f981f50d36 0xa6c3ac8069163e 0x1db412e82a30dba)) (q (w 0x2a40c387c9090e 0x286614f8743052a 0x97458f89cb061d 0xa7c50c87430f92) (w 0x272e14a876d0152 0xd6c06385f30d35 0x286658f8aa313ee 0x17ac07f88330f39)))) (q (q (q (w 0xa6c3ac882d1186 0x6a250fc2a30dba 0x287c4f781f30fc2 0x1a403b85f30d36) (w 0x9742a281f508ce 0x2a458f829f0e86 0xa543b687c9090e 0x1a941ed844680ef)) (q (w 0x1d0c12e80a906fa 0x6a614a876d053e 0xb3432686031155 0x272c03b835b06ae) (w 0x1ea414a80a900d2 0x28643e484870352 0x1a424381a90f52 0xa7c3a187c904ba))) (q (q (w 0x9ba03bc2950eda 0x2e0c31e84610646 0x1d6403480770f76 0x133c15186dd0536) (w 0x6a6280882c80ef 0x3fc3ce83190c91 0x6a41ab82d506aa 0xa6c3ac806900ee)) (q (w 0x74203bc2a30dba 0x7cc3f481d30976 0xd5c27082df101a 0x80c0d4caa306aa) (w 0xa6c03b87c506fe 0xa9203bc069053e 0x20c020814302b2 0x27e2020cb670102))))) (q (q (q (q (w 0x1040fa82110152 0x2d9401a87430316 0x1d6417082fd0f3a 0xd5c16f87bb00ee) (w 0x1f04629826e8103 0x1b7448f8645121e 0xd5418682a10526 0xb7c01a875908be)) (q (w 0x140c3e4414386ae 0x83c10489e31282 0x11cc24284e103ea 0x2a43b6864d0c06) (w 0x744108804083a3 0x2c7c0a187430316 0x1dc01a82e1059a 0x1061ab82df0f76))) (q (q (w 0x1045508b090101 0x1d641ab82df08be 0x27e2020c077006a 0x20c3d481f50a52) (w 0x1d0c0c58b170896 0x2a430040818526 0x2a843e081c50102 0x1d6422f8355061a)) (q (w 0xb7c3dd8077006a 0x20602087c506ae 0x197416585010f91 0x25543f788cd067a) (w 0x20e054876d0c9a 0x1c940dd82b10109 0xb2c53a88c30a3a 0x11cc3e484850952)))) (q (q (q (w 0xb3432686031156 0xb8404085eb0eb2 0x1d0c0c582970dba 0x1043e280830526) (w 0x1dc01a835505aa 0x2061ab82df0f76 0x14a43e489bb0f51 0x1043e280810a46)) (q (w 0x1340fd88888083 0xa5c3a180350dba 0x2060418293052a 0xd544dd87a90a52) (w 0x1eec020867705aa 0x202041c35705be 0x1eec04187c90a46 0x10416f82d50cee))) (q (q (w 0x1122040c35706aa 0x29143e2408382ba 0x1d0c1518035163e 0x50e14b876d0542) (w 0xc4421341bb897e 0x12cc22083b31136 0x2d9c1ad85670f1e 0x170c287848509c2)) (q (w 0x1fbc33b85f10ade 0x11b40fa88010c8a 0x278c0e2864b0c9a 0x1c343d981bb0f82) (w 0x1d641518035163e 0x1d0c12e80a9053a 0x50c14b876d0542 0x1ea45b484488377)))))))) (q (q (q (q (q (q (q (w 0x27ac3d441bb8376 0x19dc2708b7706b6 0x1a940fa81f7090a 0xa8c01a8b1f13c6) (w 0xa843a1825d0152 0xf6c0a182970eda 0x23643e441438376 0x2da422541bb8286)) (q (w 0x305c40541bb8376 0x6ec3d480a9163e 0x50c3e4829707b6 0x15c10e88928377) (w 0x14844fc857d0b3a 0x1ecc3bf87c1038a 0x1eec25f818b0eb2 0x2a41508743053a))) (q (q (w 0x5fc15180350eda 0x50c3e482970376 0x50c3e481bb0c0a 0x6ee2808b9c8287) (w 0x1a6a0e8c2590986 0x84c35e825b1322 0x7e405482a10e86 0xd458f81430f8a)) (q (w 0x50e14b876d0546 0x82615380a90fb1 0xd8459289e70f51 0x187435e84d706b6) (w 0xa9c054878f1002 0xa7c5c6874284df 0x12410488c70e56 0x135c1ad80810a72)))) (q (q (q (w 0x1ecc3bf88010c3a 0x50c36e8b1f0e1a 0x20613782a70152 0x1ea2104c0551749) (w 0x1a6c2b78b8911da 0x1c343d9877f04b6 0x14e45c6894e84df 0x1af4186826f050a)) (q (w 0x1ecc3bf80fb083e 0x173c0a186dd0e1a 0x1e7415380a90b3e 0x1b7403b878f01fe) (w 0x1de14f87430286 0x1b7407f894b0f39 0x1dc33b426f8286 0x2040fc81fd0e56))) (q (q (w 0x1a40d440778eb2 0x2061bf829f0406 0x231c0f3801b1749 0x2a42908549038a) (w 0x19142ef81a9854e 0x12fc3e081c50c96 0x1dfc1bf8081006a 0x1b7458f870d0f66)) (q (w 0xa9c05487590286 0x6a2040c0770f8a 0x231a158c035009a 0xbf615380a90aa6) (w 0x2c7c38687b30efe 0x2e92188c1430dba 0x1ecc3bf83110096 0x1d0c0a186dd0e1a))))) (q (q (q (q (w 0x1dfc3e082b1053e 0x1b7458f870d0f66 0x20433b87590286 0x1f12040c75904de) (w 0x1640d4426f897e 0x82610482fc8353 0x6a4395829f0e86 0x1c3458f81430dba)) (q (w 0x9bc3e0877f0f66 0x1d64040878f00ee 0x61c2ac8b8e80ef 0x15f42a487bb03ce) (w 0x50c36e80590a42 0x2062568461038a 0x1af40d4c1571725 0x20445387a904df))) (q (q (w 0xa4c3a18295006a 0x100c1598bc28103 0x249c07b42b1929a 0x13140a783d70596) (w 0x107435e87f9073e 0x1a6c07f879d12ee 0x229c48e80ad016a 0x1d0c58f826f0f52)) (q (w 0xd40a186dd0526 0x20604087c1052a 0x3de03b826f0ed9 0x135a137c33f0c91) (w 0xd6c13783791846 0x200430e80810f1e 0x9be4538295006a 0x96442980b51045)))) (q (q (q (w 0x1214500851d0d36 0x50c36e84d309ae 0xd445382930e86 0x1245bc42b3852a) (w 0x9d434d894110a6 0x276c28e42fd84ee 0xdb433b82fd056e 0x1d0c0a186dd0566)) (q (w 0x29d217ec8a70526 0x2c5c33b4311858a 0x140c15982fd06da 0x14642658a408567) (w 0x54c28082cb0a06 0xc444a386770d7a 0x17c458f82b307b6 0x167441a88010c3a))) (q (q (w 0x9be13788a70a42 0x1a6c159c14f0215 0x1f2440086370a6a 0x229c3e2826f0d7a) (w 0xa4c3a180f70f52 0x9be3ac80770eda 0x13433b837f0081 0xd40a186dd0092)) (q (w 0x1d64040878f052a 0x10613780770eda 0xc943fc858b0bd5 0xeac2a7841f0632) (w 0x2d434d841d073e 0x2c7c07f879d118e 0x9bc02081430dba 0x1e3c07b87a9114e)))))) (q (q (q (q (q (w 0x1db414987430102 0x1fa020c75900ee 0xc8c3eb40778676 0x3de62488648103) (w 0x722137c1510895 0x10144de42fd8af6 0x1ec087431187fe 0x14042cb851c80f7)) (q (w 0xffe02c834a86f3 0xf5a201c04d117d 0x4b456d440587f6 0x14664ef89388953) (w 0x1b4a26ec45309b9 0x241a29ac6db0a52 0x4a44b04545944e 0x30d434886d30aa7))) (q (q (w 0x165e45c87a28af7 0x170e4f481551795 0x167a2efc8eb0f31 0x16436b45eb8152) (w 0x18f419384608be7 0x2cc448f460193e6 0x181636e86d7116e 0x19b43e6812b0805)) (q (w 0x14943a747258222 0x22323cec901114a 0xbc424747bb84ca 0x1f5e0aa8a668f83) (w 0xcee1ac833b06ad 0x1aba30fc61f0da5 0x31d44e847d982ae 0x149433c41a7834e)))) (q (q (q (w 0xdec22547e18cda 0x203607f87988fd3 0x1aea446c06906ad 0x55c449c6bf0a46) (w 0x229e4cf86ce914b 0x1da43b384dd0ed9 0x128451644dd8152 0xb2c4648ac08943)) (q (w 0xb8418c8358916f 0x89c12548b980e2 0x23261a283829187 0x309a46ccb850fc5) (w 0x23b60f381e503f2 0x241e1058273056d 0x10208ec11d0d55 0x9940bf490f8522))) (q (q (w 0x249e13280a882ff 0x2a22a9c0d70aa5 0x56448347bb8f76 0x66e107819a920f) (w 0x3c2432c52910c9 0xb1416e40f18a4a 0x25860ad887085bb 0x25a4c8c11114f1)) (q (w 0x149401c40978a52 0x155623285548073 0x188a46cc00511b1 0xaf404a46238a46) (w 0xc3e296830e812b 0xc4a296c0a90fe9 0x149c48143138a56 0x149e29388068a57))))) (q (q (q (q (w 0x2922078c50901e1 0x142401c47f58a46 0x240e0548a808073 0x2a42448c5291121) (w 0x2a4507499f8a52 0x22ce05488b29397 0x2a6a13fc0c904fd 0x249436349d18ad6)) (q (w 0x2944172840e924b 0x276e4168aa2881f 0xb7c0028c6d0b4d 0x27be1a789f30162) (w 0x283e259861103cd 0x292a50cc1570891 0x148c3ad46438c86 0x14433a45238eae))) (q (q (w 0x290661f86b2943f 0x291e34780b50e6d 0x292634382610eb5 0x3d40798159007d) (w 0x3ce12f8806807f 0x8ae1d6822b09e9 0x1ffa134ca7504d1 0x2072525c1250216)) (q (w 0x227c3d387ab0fca 0x294649286de903b 0x1f1a49ec93d0e5d 0x299e3a0876b04ba) (w 0x29e636b8b270dbd 0x1b6c32c825f1349 0x1b5c36386df0cfa 0xbdc1c749a58da6)))) (q (q (q (w 0xe3e27084c70ace 0x167a540c99f0f8d 0x185c1a34a9190ba 0x2c6254fc4af0c2f) (w 0x1b4436489bf038a 0x7f432c49bf8d9e 0x2dbc3694aa18db6 0x2b6e51586c6958f)) (q (w 0x2b8e36d80590f19 0x214a548c0a91521 0x7dc3354aef8092 0x2c5e59c84bc9613) (w 0x1aca592c2a1108d 0xd843af4105820a 0xd843ab4b318ed6 0x19f413086de9673))) (q (q (w 0x2cbe0688b2e96a7 0xb542a7824f1215 0xf4c23b84f0849f 0x11de064826b07ae) (w 0x1da439f89170f85 0x1d9c593876e922f 0x200431b82130ed6 0xc541a34b278152)) (q (w 0x2d0c5a8874c96cb 0x2d9e1068bfe9687 0x19aa5b4c2cd178d 0x19c25b5c761025a) (w 0xee25b7c679090e 0x1df45138675025a 0x2dd63b587090f62 0x135a313c3650c4d))))))) (q (q (q (q (q (q (w 0x11440d4b7783f2 0x2de62c5886d06ae 0x1eaa453c8a70ebd 0x12ba540c7911502) (w 0xcfc4c643338666 0xe841f783d2931b 0xc142d38558970f 0x2c822d3c45b05b6)) (q (w 0x132424088c509fe 0xb2c16d8495146a 0x1aaa462caff098e 0x2e3e33d86b3026e) (w 0x2e763aa84530ea5 0x14da54cca990e7d 0x2a42904bc3838a 0x5c179808a9797))) (q (q (w 0x214c06f80dd0492 0x2f2c41a85570b3a 0x2a4221843f066e 0xf94376875d0eca) (w 0x2a4405a84350aa6 0xbc398876f0d12 0x30406388688117 0x37e017824881bb)) (q (w 0x16ca179c2a10e61 0xbac1cc8397059e 0x1784229834b0666 0x185442f831516ca) (w 0x205c50d42eb92aa 0x121c60c433392aa 0x19d409686da872f 0xc9c50b43998ed6)))) (q (q (q (w 0xb2a21fc81b05be 0x27aa182c3c1060a 0x1dbc061868907ca 0x155e2ae84d88aa7) (w 0xee22aec0930449 0x1b7433b85b3809a 0x7dc2d945e18efe 0x286e5b586d08b67)) (q (w 0x2a4633a804d0db5 0x8ca327c64f0425 0x1e003850309ee 0x95a119c5b30a41) (w 0x9ac0628299000e 0x2cb41e282ca800f 0x69c19d8a7b01ea 0xa414f826b018a))) (q (q (w 0x8c01881990346 0xa842bd4007800e 0x325422340238526 0x14c2014c3751362) (w 0xcf453a4031804e 0x298c07ac9a91362 0x202c1ad80f48333 0x26a41ed82930152)) (q (w 0x69e06989f681eb 0x21f4416833d1549 0x95e4d48a7501a6 0x26a417081991195) (w 0x2f2a1bac2570052 0x1bc36985b30526 0x1dd412b866d06ea 0xa407a86fd0f42))))) (q (q (q (q (w 0x202a07ac29f006a 0xf6c4ed866506da 0x1d8c4d480d310fa 0xa4c05480f50ed6) (w 0x8a07ac1990052 0x1e01480f5000e 0x292014c2931649 0x29c03d40a584c6)) (q (w 0x1ffc03e807f105a 0xa403280370542 0xe8a014c293024a 0x251c3b5407b8a9e) (w 0x25a03ec7630cca 0xa4011409783f2 0x2a42928c1a8047 0xef418e882a8053))) (q (q (w 0xf5a053c3cf138a 0x2e642b240f598ea 0x84a0ccc11d0ffe 0x142c4f5425783f2) (w 0x6fc255426383f2 0x17c09143098612 0x248c1e6884080bf 0x19cc0fe876886eb)) (q (w 0x2c8c59086528747 0x270401689f6878b 0xb2a255c9f3069e 0x13344da450b8676) (w 0xeb40658996899b 0x31b4037806b02ea 0x142e16f850a80df 0x1102298c9a30742)))) (q (q (q (w 0x12c5d140eb81d6 0x5541e1404b8236 0x110614d80408787 0x247228ac3690a29) (w 0x2a44034841816a 0xf94487876d04c2 0x2d4012487d8d36 0x270614080409197)) (q (w 0x1b724e2cbdf17f1 0x9a43a1829d1082 0x13244a0849f098e 0x1f2428189c50f1e) (w 0x4dc05489c10eb2 0x1a6c395890f0eda 0xa64020426990fa 0x1f140fc89a70e86))) (q (q (w 0x1db434d872b04d2 0x50c36e4041921e 0x108c212881484d3 0x108c1af85bc8e87) (w 0x2f545ad892d1016 0x2d6a3acc59f10ba 0xce62a3880b0672 0x1c3429081430bc1)) (q (w 0x7dc09b80a90f66 0x1cac487876d0cee 0x9841f282668bc3 0x178434d4137826e) (w 0xf0c35e40418082 0x50c36e85b30cee 0x1484386877f0f66 0x1043d48b1f0152)))))) (q (q (q (q (w 0x106395890f0eda 0x1060208bb70d79 0x1ecc3bf870d0465 0x243c3b68b1f0152) (w 0x9a439580410cee 0xa1412340418882 0x50e290859d016a 0x99e1ac80471109)) (q (w 0x1552134cc7d16b5 0xdbc21e444185e2 0x2a4142894e8aab 0xa7c38c45e1854e) (w 0xc344c546778526 0x1a6e20e8395083e 0x1f3c34c83db103d 0x63c34a83f30d3a))) (q (q (w 0xfac34686ef12a2 0x1b7601785268d7b 0x1a7414886890532 0x1612386c3db07e6) (w 0x131c34c836503f6 0x1af414a868300a2 0x1c3434386c50d2e 0x260432a84330d1e)) (q (w 0x55c33d458592a2 0xbc1508c368d07 0xf6c344869d0a4e 0x1a3c386868707e6) (w 0x1952219c5850866 0xe8426645858786 0x133648484471582 0x2de2127c2c7049d)))) (q (q (q (w 0x1af61bd82c785be 0x145a386c8811509 0x10cc56047198866 0x114c18a8a9e8e57) (w 0x10434784bf0d2e 0x13c34a835b0e32 0x111c1c686550cfa 0xd1421989090d1a)) (q (w 0x9ec33d472b8e56 0x1cae219872b0edb 0x3440c380df0d09 0x16741eb8483015a) (w 0x1c342308521059a 0x1a5a068c0a9095a 0x34606880df897e 0x19f40278abd01bd))) (q (w 0x1c64560850101a2 0x10cc39586bd0d1a 0xd1456040d18152 0xa445a840df8866) (w 0x1a3c2248a190296 0x1a3c068843301be 0x111c1c6865506b6 0x68c0df0866))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134342),(3,136903090692231),(4,98967590600839),(6,98967590600843),(7,9187564034978701901902),(8,657604719695413264),(17,1008920128266493985),(18,10551893420373096783894),(20,1053913238821748833),(23,1116998272919207993),(24,114363102060679),(25,8855121781696299016225),(26,1425454),(28,8486326528304707739745),(30,14496686215),(31,4381495708741934918596408827347078),(32,1982578),(37,7890565457472423925014783756255249),(46,136904298848416),(47,720663361621205131),(55,73450766959787202829738143),(57,932341339932188702),(59,7564079388915934544008),(61,8892384605701804777670),(62,871582331471090706600543387680),(64,1058466322848489614),(65,123709555220633),(69,74960485185570014874828831),(74,30226576958603994689978374),(75,279805884528870633537433624608),(80,8634085135073625366571),(82,55315034689386229911437448),(83,75264524574545526383902859),(84,1572993),(88,127008760782983),(91,127007485771918),(95,14462490561363849658374),(104,132506251886616),(110,864775251229229120),(115,87418087071783),(117,316946806048821130726706905120),(119,1117012562408857631),(120,1035928528602734689),(121,576527278662934553),(122,8486475147094693044374),(123,58491062312677642540214910700921241632),(129,3320711202731244797958),(130,1008911880117420065),(138,16712081608),(141,1288047087694561294),(142,864778000343892001),(143,1053962173465305238),(149,1008893188151312417),(154,1008911879848984609),(155,316949223642129366913835540497),(161,4722632226037676892185),(162,10067058759),(164,123709554942097),(175,123708951240849),(176,9187564034977695195214),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,26374602786),(188,92918531571846),(189,95117554827398),(190,99515601338502),(191,136905372663886),(194,9150675063626861543596),(199,127007553347789),(200,1324087980348203014),(201,1324114368627269655),(202,1324114369164140550),(203,1121523315976298665),(204,105563720744993),(205,8892371075658583056529),(208,127008761045127),(210,819750800968704134),(211,113811735560327),(212,15101075613),(213,1035927981531652230),(214,574474002033364376239985836209),(216,1085481322938507406),(218,6125867125761287662362824324538382),(219,74962256289190918019350625),(221,1121523315305447608),(227,2435231451799701569542),(228,163834346553387),(231,8670987639222433071242),(232,1121525515335434297),(234,1121528813870252205),(245,837769596852985910),(255,4132521059414798778384),(260,2028436574841048498591739681177631),(265,576496490189815840),(266,1080969475564880016),(267,4422075381112613579960434238414870),(270,3689646084756601200646),(273,1666395090622832659),(274,19949416089176351397003270),(275,513446645296685062),(277,133605830910099),(278,837769598330101906),(279,1089973376620331187),(280,1089971177462849682),(281,2596396037224945202379067945639953),(282,8265069192108837552161),(284,75264192533143952200892568),(285,1117024664687747178),(294,9187523510829668040878),(295,132505044328587),(296,6288141257870824840332470433357874),(297,133605831123130),(298,702645114417717281),(299,4722875425365424463904),(305,316949224232501746713751838752),(306,16712081601),(307,8634058125027579355278),(308,16617317561419301641822435184342130694),(311,123709018054809),(317,123709554942109),(318,1116998273120780440),(319,1121528264047124633),(326,6711361570),(344,136904298799297),(345,12953297049),(353,1504253408134668358),(355,127008090226895),(360,1468216364308684806),(361,1468229558448218118),(364,1085481323139809415),(366,13490135175),(369,1040455772629491847),(371,1013430327245922507),(373,174243681686432774924282416076835116040206),(377,105563787100214),(382,222108462825515),(383,1058466323519627468),(386,1094503917571219660),(387,13356465085309967097903),(388,136355549880457),(391,36574175444400737622622240),(392,129207717535897),(393,34155991687204313848209440),(395,1486246157188956235),(409,316947108354094541924886429730),(412,1010197761372883680341935783961),(413,113813212414094),(417,1504246261309063238),(418,1794261),(419,1504246261309063182),(420,1504246261309030414),(421,1504245711217672206),(423,8523413689381267292294),(440,8265118726203019632697),(441,1058470171944542378),(442,4929197530296677575478953609674886),(443,1878064273109434418),(444,1121523864255914168),(448,1013430326843285711),(449,123709286916241),(450,8892253978219376681096),(451,15101206688),(452,932325396946477086),(453,1085494517279621265),(455,72846340929954487597588656),(457,279794095952418218034696757270),(459,886401642377635721902182293551),(460,8855301933380123099169),(461,1522266157712302098),(462,30226576990133590396829762),(465,8633940996796946661425),(467,14698586259),(471,16309248147),(476,8782530966338077492384473463119886),(481,15100780689),(482,9187564043223227007144),(490,118757322809415),(492,74962256293718157952106630),(499,4722659247634904195089),(500,297135835857880420980431011864),(504,37388310308301185847306183533889249311),(508,16174915784),(510,136905372737696),(511,12322780866295170981919),(512,136904970018969),(513,14508844000472858901004305),(514,136902486466710),(516,75264192600716640590872729),(517,9150593986187239162008),(519,9150666051479267434631),(522,30226244894692669781499910),(523,1558296054712647754),(525,136904298930380),(528,14698586314),(532,6643924998),(533,12987052816778052313120),(534,8264857500385557954656),(535,4722776353871411855374),(536,118761148637319),(537,123709621993496),(539,70126184012755996957401113),(541,132506654990541),(542,1058460275534569670),(543,8671010164918560612486),(544,504460889471721506),(545,12987084341976047943712),(546,911196412064140109638250856502),(551,1286177),(554,194620672491619),(555,117581244339748101895807014),(556,15705186481),(558,15705358563),(559,16242229475),(560,16242262243),(566,4722659247634904252433),(571,9187528014428624052377),(574,936862535235395729),(575,16712081625),(580,1094498968963309715),(581,1630366294208208938),(582,1621357445551800392),(583,540489686490611746),(584,108816532174566936611143718),(590,1013415480080408640),(592,8892344070006086434985),(593,1121515068162769065),(594,123709554942105),(596,10551830369978246414353),(597,8523413689381267292328),(603,8892384605701536342214),(608,8523413689381267169414),(614,1094507216039059672),(622,8929278100444950298674),(623,911181903773496907051444265040),(632,950360688727212182),(645,1040448076048302222),(650,34155844189823364875436066),(651,133606837854424),(652,12323411391685291794446),(653,1666395090622832695),(655,8634085138376321482785),(656,3539072),(657,1117024661466521658),(659,66526359593016),(661,1896081970556313655),(662,74960485185570012660121622),(663,1751936541212688390),(664,8966158070097913643150),(665,1769950939722170374),(666,1080987066475487262),(667,11142297321521979711530),(668,26039058466),(669,4206308040657774854162),(670,1823994135250616326),(671,1842008533760098310),(672,27448344610),(673,3449143),(674,747788326878469900157426458666),(675,576514084792041504),(676,3547439),(677,8265123235304366096417),(678,3186959),(679,132505379938511),(680,3186967),(681,614076293791634830865405050912),(682,1058469621383405766),(683,576522881690370096),(684,127008761258150),(685,3383583),(686,2435231456198285082630),(689,3514655),(690,864778000343957537),(691,132505379938449),(692,3187043),(693,11806425149669892284448),(694,14315123807345938333762),(695,27112800290),(696,14698078355),(697,3186983),(700,3186987),(701,1008911880251703329),(702,4722830383870988599310),(705,1121528812863414441),(706,1013396238021885968),(707,316946806048744545341571121166),(709,118761216139399),(710,1751962931102638098),(711,96718234826095207838384153),(712,96718529974000387191210001),(713,3383607),(715,8634112177563386011744),(717,9150512907648506642489),(718,3547447),(719,3506304),(721,80273610948675),(723,1094503917571088522),(726,71946493676246669047553421858025127950),(727,3547457),(728,3187015),(729,8782530966338704681682979587874833),(730,13826089131),(731,3689700135100028870690),(732,3318091),(733,14942313105852063088706),(734,15052993570294320398402),(735,3318099),(737,136904298438801),(739,711649014735487006),(741,3383631),(742,8855419053355559501905),(743,3514703),(745,3187027),(747,1035908187906162790),(749,1121528813870399695),(750,13355960682153647759407),(751,111834272372427642328793138),(752,292766415130648598),(753,65287528696793287098974222),(754,3514715),(756,13652112894447615426644),(757,3506368),(759,1080944184179867760),(761,8486213898727913283599),(763,15638012054),(764,10537304097),(766,85771705991302),(768,8929264576999940276363),(769,3449191),(770,73148646198845039154970654),(773,199026302345314),(776,2973999),(777,98416425255046),(778,3481963),(779,1634850650502807566),(780,127008760971399),(781,1116972981198831736),(783,1008912430208385054),(785,544997684231667760),(786,972894081637777558),(787,13577380161130242514961),(789,8486511180284925698087),(790,8633913996085943459883),(791,4243233078742134218799),(792,136905372278937),(793,1121528813870317737),(794,1053922586415644778),(796,120410617798861),(797,12986944725439260139551),(798,127007486197902),(800,114363101438023),(801,1085491219953033376),(802,3416427),(803,1013428677374058641),(804,16711778504),(805,3408000),(806,3440768),(807,72541969292404120854396960),(808,14206428078128464511811598),(809,1121528813870399654),(814,13873608934620492783681),(815,118761350357193),(827,12281446446),(832,684627416971264024),(833,1013416029836214296),(845,111838994743414111869878331),(849,98968060395688),(850,576527279736946744),(865,15101173920),(866,15772426457),(878,74960485185570016485638209),(880,927854235261141070),(881,113808983597127),(883,819735405792378934),(885,837749804301860922),(887,123709286916303),(889,136905372606609),(891,927821796849270862),(893,981864992377716826),(895,1058472916629209118),(897,8486484121854260568154),(899,1040455772629557383),(901,14698520715),(902,4722848418062922276934),(903,70376462368818),(905,133605831123122),(907,1121523315305160857),(910,3800479675433942835218),(911,199018785882147),(912,132502963167313),(913,1121523315305357481),(914,37221913397625977273618626792856477718),(915,74962367014719950362837190),(916,1531950),(918,203417369329699),(929,279804675603073542954783621154),(940,8275540061166663158907882950623257),(950,1013428674085715992),(974,74962034901242087692312619),(989,1085490669324083278),(992,540489686490685474),(997,133605361328329),(998,8264925050529462878257),(999,16175079641),(1000,12322934001327489499206),(1001,196819561537571),(1002,8634112159971199967296),(1003,123708950945937),(1004,1013423178809352270),(1005,8634116677870720508108),(1006,3383655),(1007,1035947773545725983),(1008,1117015862554927120),(1009,62871780463815627174445190),(1010,9150621011627119288416),(1011,9150621011629736509529),(1012,132506252337312),(1013,1058459725644046478),(1014,316932297167877614730114940942),(1015,3449209),(1016,576519582752784426),(1017,16711950543),(1018,544997684231733304),(1019,1094503917638443206),(1020,14564294809),(1021,3383599),(1022,1008893188419747873),(1023,1008911880251736097),(1024,3383424),(1025,3088695),(1026,87971601784974),(1027,70376865071160),(1028,1089998118048170191),(1029,576514084523606048),(1030,1053962166686146591),(1031,16175079631),(1032,131953677172766),(1033,8855148803293056737310),(1035,3481959),(1036,4722884455657577693222),(1037,1040450275071049862),(1038,931005871798895180186041892960),(1039,66528037625944),(1040,129207314825423),(1041,93693817303194937204064271),(1042,14228791496),(1043,977397681265098894),(1044,1990875),(1045,1085484072322023622),(1046,116562259992721),(1047,87971467567251),(1048,954876934080757899),(1049,14698537099),(1050,3547423),(1051,1008926173902405691),(1052,8855364983771751915550),(1053,1044962121640100023),(1054,112163474841735),(1055,3947936530585084092430),(1057,11142315338119512449038),(1058,747786512751789650465547075598),(1059,1008911880251637793),(1060,1020099166546597742856454406176),(1061,1094477525801844870),(1062,11437526296992653131814),(1063,72543851184603352083382416),(1064,133605763981519),(1065,10551974489564368805902),(1066,1013428677642936480),(1067,15101288608),(1068,136904768422041),(1069,12952387614),(1070,3514721),(1071,3481935),(1072,123708950962329),(1073,1089987120515678387),(1074,12987016787981637378080),(1075,132506251927705),(1076,864771402066083904),(1077,1008886590141939808),(1078,127007553347786),(1079,1089990970483851399),(1080,123708950970521),(1081,7302553858654636807933865931235379),(1082,14698537165),(1083,450396249506594822),(1084,1040450824424702118),(1085,3481903),(1087,67705712620638843091812430),(1089,8301989711202151415872),(1090,8634058125027579117706),(1091,30225580726326077036027943),(1092,4722830383871055749134),(1093,9150593972441799458873),(1094,936862535235526801),(1095,7084265876919165763648),(1096,34155733468823776454246414),(1097,136355549249665),(1098,1121528813467664568),(1099,114363102470286),(1100,9150593965844059193473),(1101,576519582283063338),(1102,1117015863494451230),(1103,136355549806721),(1104,747788327911460538984306098190),(1105,1117015865105063990),(1106,9150666048178517975169),(1107,7600923336368410181665),(1108,1117015867520983130),(1109,13208413754460270542886),(1110,792356585258758943291015036960),(1111,1040445877024710791),(1112,8486322008206566809616),(1113,569514684835354546158457708586),(1114,8633787858466026315806),(1115,1085491219483164848),(1116,986402131606364295),(1117,133605831172274),(1118,1117019166458519654),(1119,14508844000472858901004302),(1120,127008089776263),(1121,767557281178026244116104527878),(1122,1094507216106102996),(1123,576478346570022926),(1124,123709756678289),(1125,86441110935733452277014553),(1126,3481969),(1127,8855274904080005603375),(1128,1089990971155439762),(1129,1121523315976560841),(1130,1040445877024596103),(1131,3449203),(1132,7674777888649368551563),(1133,8486484158686758821927),(1134,1896045683048497174),(1135,5050894460773731803735194545209366),(1136,116009685147786),(1137,113812742193233),(1138,56220437682920203387068467),(1139,15101198540),(1140,16624574905800796888285198),(1141,1666395091227172914),(1142,747788327911460495553596801038),(1143,450396248902615046),(1144,3416435),(1145,127007821758663),(1146,4243192520506696155158),(1147,11142315338119445266446),(1148,1020135437826175646525613670425),(1149,9150639008432972570679),(1150,129207784546474),(1151,1116976274834137143),(1152,9150639005139001606187),(1153,73148646198845033249505318),(1154,927828394320977935),(1155,106114214731921),(1156,132506252411087),(1157,132505044336841),(1158,13208332681418425950255),(1160,1058466322848465038),(1161,8855473083357954695207),(1162,129207784038539),(1163,6490985162157264901185089604812832),(1164,4868253717377538828800217758162982),(1165,8634058098081557733406),(1166,4722722293080878473238),(1167,3408064),(1168,71948015114477512044828670906033496086),(1169,8523413684433464967302),(1170,7084369466306188484638),(1171,16712081537),(1172,13651108582383788974135),(1173,136355683664022),(1174,576514084792107040),(1175,3689646082556168495127),(1176,113812742258830),(1177,10738712606),(1178,544988887400448032),(1179,11437499272096353927190),(1180,12322934001327489499150),(1181,1657386792259428431),(1182,9150449853955188408377),(1183,7600923336362504347663),(1185,837768498281513018),(1186,810742502202261534),(1187,12987016787981636993041),(1188,1080943079768596527),(1189,15772377295),(1190,15101141152),(1191,576491542320398358),(1192,15101272268),(1193,7084261323835139424286),(1194,3473536),(1195,864790096045736000),(1196,123708951306390),(1197,136903694680169),(1198,136903694032953),(1199,123709018071197),(1200,123708950913169),(1201,14094508182),(1202,20066369570),(1203,8043645166094993940544),(1204,1794195),(1205,1013428677642903702),(1206,1094503917571063974),(1207,1094503917638443174),(1208,128108205899977),(1209,100957333674368742474727496),(1210,133605361385622),(1211,15772377293),(1212,16309248213),(1213,1058466322915647686),(1214,6715263390866586460175),(1215,6715398548333900587023),(1216,123708817023121),(1217,70376462499922),(1218,127007620407462),(1219,136904298872982),(1220,11142342363015744405542),(1221,916185041101089603360561643579),(1222,1121528813870227632),(1223,123709622419609),(1224,708167596529302768272017711126),(1225,24295325763),(1226,7785453852792479875210),(1227,127007687565462),(1228,16712032473),(1229,1116978479696191577),(1230,1657391190909968432),(1231,508960090113040416),(1232,1085494518957637836),(1233,127008090243279),(1234,5030631862445970836599073125040158),(1236,118761148833927),(1237,827014676003959742973000204302),(1238,75264192600716640591093934),(1239,436899747295928345),(1240,114363102478471),(1241,477436539975327778),(1242,1035946675645563080),(1243,9150566928848098377817),(1244,13577312598339738935343),(1245,16711950544),(1246,15772319944),(1247,60152496006795322812721287720186798110),(1249,15101264077),(1251,13208413754460270772294),(1252,1794253),(1253,62266764043590907841478678),(1254,1121523315976364201),(1255,1765467132109578246),(1256,11806632341641634447392),(1257,123708346933398),(1258,1116992773347090489),(1259,819742553489719320),(1260,74960116147105199498666038),(1261,116562125267079),(1262,1094503917571096746),(1263,1794123),(1264,38219077857660543034895253730585075744),(1265,544971292731113504),(1266,87421308977176),(1267,123709018054801),(1268,123708816728209),(1269,544988887132012576),(1270,203423812051042),(1271,8523413692131724148910),(1272,1794131),(1273,127008761307302),(1274,9187564043226314375342),(1275,113809520967815),(1276,576487143736950822),(1277,14698561611),(1278,8043600130098720235574),(1279,12323397862743259406350),(1280,1121523865061171353),(1281,14698561741),(1282,14094033031),(1283,15089733922307694649350),(1284,1765467133854670854),(1285,14942272563556993196038),(1286,819754099772031030),(1287,3947936523987611598862),(1288,15772377227),(1289,931039717589282763353918996552),(1290,118760544657561),(1291,932356186829086859),(1292,123709555220637),(1293,8043645194136902647841),(1294,136904701657289),(1295,8855085735304879267855),(1296,981884778284761119),(1297,1657391190909968464),(1298,16174973128),(1299,1080969473349263407),(1300,117112149639325),(1301,981886985562406943),(1302,1085495068646342832),(1303,127008090169494),(1304,1089990971088339142),(1305,4722722284834474082321),(1306,132506655146185),(1307,127558852821199),(1308,1630361895557636173),(1309,203424348921954),(1310,1666452266368720999),(1311,936862535235526815),(1312,1008893188419813409),(1313,127008089751687),(1314,4464621008333423632416),(1315,8043600154838469697559),(1316,9150422813657874776121),(1317,123158188507169),(1318,15101239456),(1319,16175079584),(1320,9150449851754554531870),(1321,1121529363626148041),(1322,203423812050994),(1323,118760544657543),(1324,1053962723154034826),(1325,111229698818183582588723271),(1326,8560329705972183711912),(1327,1666452266368647218),(1328,708167595791243854139286085654),(1330,229262872109154),(1331,9150666030035837517881),(1332,936845489248206863),(1333,203424348921906),(1334,7637771781922016583734),(1335,136904701452438),(1336,62265435670790992851886102),(1337,1121528814004502732),(1338,16711885004),(1339,1630361894282436650),(1340,931005871429635986756819419166),(1341,136903761952921),(1342,54979474079787),(1343,869294794446463030),(1344,74962256262181963698995232),(1345,16712032456),(1347,1121523315305275561),(1348,136904298832075),(1349,120410752016583),(1350,1058462474557808840),(1351,1121529362753642697),(1352,8855148803294063091727),(1353,120410215104712),(1354,1121515068565610700),(1355,7084198304778652606528),(1356,8634112154473641828406),(1357,1302574),(1358,136903896195272),(1360,8855148803290908991518),(1361,114363102011527),(1363,8634116677870720508102),(1364,1053969321029140687),(1365,11437499272096421175334),(1366,99516541018265),(1367,15100805209),(1368,136904298463385),(1369,12987016787981905813536),(1370,7084198277837396107289),(1371,111225640025575111036100625),(1372,13577348635934461534255),(1373,8892141388778314014750),(1374,4722848418062922276878),(1375,1896078671618916402),(1376,132506252411092),(1377,14497136723),(1378,1121528809910419486),(1379,8265069173412978876431),(1380,229255355842602),(1381,70730683825116942402420937),(1382,8634058060696819982379),(1383,1072086905319131526619818442786),(1384,1630361895557357615),(1385,127008760971369),(1386,118760544854183),(1387,10551893412126692392977),(1388,8560262128886417915934),(1389,981886985563258934),(1390,1117024664621293736),(1391,1040451924406165709),(1392,5829855740962542395422),(1393,8855364983772758269967),(1394,1013416029836263454),(1395,1049465171511754958),(1396,15101263953),(1397,8892199937224012447774),(1398,8892344068353730928655),(1399,10552181678238582693913),(1400,12281397278),(1401,8855364996965891448886),(1402,123709622444192),(1403,123709018439840),(1404,7600878300365559554063),(1405,12953460790),(1406,13691846837),(1407,1777873),(1408,123709018071185),(1409,12953297041),(1410,13208386729564038815782),(1411,13624623275),(1412,8043428983966091583535),(1413,9150666051479267508390),(1414,8486367051903113371681),(1415,7121168378859754864656),(1416,869283249372930078),(1417,1765440743830511622),(1418,9150639029324163661929),(1419,1058470170803470504),(1420,13355924648408021327914),(1421,19797934114),(1422,3689668600005354905634),(1424,124806650757288),(1427,74962256289195860586528800),(1428,127558852329607),(1429,106113475756062),(1431,100615447625752),(1432,8855365002463449587776),(1433,8855148803289835233310),(1434,1040418382992457758),(1435,11437499272096421175318),(1436,8855274878243026100282),(1437,1053941280395296874),(1438,98967590625448),(1439,927840490828922958),(1440,8486430115490425069607),(1441,981886983952629791),(1442,98967590600860),(1443,75264524642109965081100456),(1444,1008905284121591904),(1445,1040450275071090826),(1446,981871590654828574),(1447,1581102),(1449,9150296712868308394014),(1450,810742502202146832),(1451,1035926881885814886),(1452,702640709861367823),(1454,199025228603434),(1455,1013416031514009658),(1456,9150620988537844391975),(1457,1499182),(1458,12322906976431257542670),(1459,1085494517749522601),(1460,12323321301549594304543),(1462,1008926169741352991),(1463,9150620967646654177296),(1464,23878056036510077672480790),(1465,1121528813467541680),(1466,1072128616654514500039738646542),(1467,13577380161130309623855),(1468,1040450275138724038),(1469,91284894117785883143168038),(1470,747746615026361894596247896098),(1471,114363102445583),(1472,233653402353706),(1473,9150675063626660593871),(1474,936862535235281035),(1475,133604958216342),(1476,123705595469969),(1477,123709756547229),(1478,14351864157160289329175),(1479,1008911880117485601),(1480,123709555376335),(1481,1843360),(1482,123708950945945),(1483,8043199300386370977864),(1484,15100747921),(1485,1693419987928932408),(1486,8634112156672665083962),(1487,1085495067438227601),(1488,767614100285683728870908674079),(1489,14351864159359312584710),(1490,3689646084755191750662),(1491,15054209559238154174514),(1492,111829881542927794162778146),(1493,122406174417886809864421391),(1494,132506251944081),(1495,132506251927697),(1496,30225580672271335293075471),(1497,15100797085),(1498,14508844018487257410486286),(1499,10537345169),(1500,936862535235256395),(1501,136904835915980),(1502,100610615795727),(1503,15100780697),(1504,1630423468812492847),(1505,91277847448039477437923375),(1506,13355924644558925160495),(1507,12322785372643577421855),(1508,136904298848460),(1510,11142189231282564972561),(1511,1116992773615525945),(1512,1085494517682217105),(1513,222853085791537283609869303823),(1514,106390194929469433955590176),(1516,9187527987483609186358),(1517,122407096840666035289055247),(1519,1121528812259319953),(1520,1040451924338589843),(1521,9150404794861318774800),(1522,7600923328665922953231),(1523,109416420787264120301248559),(1524,119859250954271),(1525,981890284366577728),(1526,981886983012081680),(1527,1523770),(1528,1008926175781453855),(1529,1360119526280519694),(1530,1121528813870317752),(1531,12550848566),(1533,12013895848),(1534,6862846396840844943391),(1535,1085494517749383337),(1536,16107659376),(1537,12482994207),(1538,1121528812326690992),(1539,10671595665),(1541,1080962878159519856),(1542,981834202427785288),(1543,7674750846159474008206),(1544,14942272563558670942214),(1545,65288783422209257534333078),(1546,981890284365807647),(1548,108203104088588605979025455),(1549,1053948423730757738),(1550,981897980947972174),(1551,931005871798895159291024982072),(1552,9150639005135377129515),(1554,6862837367096501084191),(1555,8855491099955487432747),(1556,7600896314764337471503),(1557,864778549764112448),(1558,1117012566838542367),(1559,1008926175781961824),(1561,837753099681783832),(1564,1085462078800461854),(1565,9150638968851158327395),(1566,981883686357368922),(1568,1080966172667240479),(1569,9150512885652569923662),(1570,1080983764853022751),(1571,1080983769819512863),(1574,981897980947316767),(1575,6862837345655286128655),(1576,869295894763380881),(1578,1053944574500364319),(1580,106115221422129),(1581,1040455772897853591),(1583,9150666051479267827862),(1584,124806851911818),(1585,106113409384593),(1586,127008090218646),(1587,1058470170803527819),(1588,1035947767908229151),(1592,70125667485965818562920584),(1593,16174874805),(1595,109416420733248415314960431),(1599,15089733908563597926423),(1600,91277847339953085911261201),(1601,15101272273),(1602,120411020255379),(1603,8855274888140710928435),(1605,58034269170230913495998497),(1606,133055538421906),(1609,16712024291),(1611,1085496167688134794),(1617,74958713771164452752982032),(1621,123709286514833),(1622,131952066560054),(1623,123709554925713),(1625,15101263905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136206fc4330ed9 0x1a6421982a915d2 0x121434480a901a2 0x187421982590a3a) (w 0x16120a5c0a91002 0x1a64109867b03fa 0x34634480a901a2 0xf0c32a85b316c5)) (q (w 0x3440a5802f0cf6 0x1a24349868b0cfe 0x2a429080df0cfa 0x2b5a068c4331966) (w 0x1122027c04f13fe 0x37e06886830866 0x15b20a5c96d0081 0x1021c6c423084a))) (q (q (w 0xb5423e443389ee 0x1022c2c82d0596 0x99434c467f9176 0x1a0e29285290d3a) (w 0x1af610f89f10e1d 0x1c6636f89eb0da5 0x14a431587250da5 0x244c4744725806a)) (q (w 0xd43928a910e82 0x1d0429487388e4b 0x1a0e34186908e57 0x2823b6cb59118d) (w 0x1e741328c270a52 0x215c3cc40a1806a 0x1dfe08d80ff024a 0x1343c5815f0ce5)))) (q (q (q (w 0x5a45d2478f80b2 0x7143bd87af0312 0xa4c01a82810c5a 0x14a4014479d8152) (w 0x2a40ab86b88053 0x11223d4c0290f4a 0xa5c36c46438c86 0x190c3cc80ff0f67)) (q (w 0xa43d280a90f52 0x2a23e2c7bf0eaa 0x1f163e287c98522 0x10445084fd0705) (w 0xa4c39f821f110e 0xa443aa877b0f5e 0x133c3d4844b0152 0x205601487a50f8a))) (q (q (w 0x21ec40a879d0495 0x1dfc2af85610a86 0x1cfc0eb878f016a 0x1e9414887550526) (w 0x1a5c3d980a90052 0x8ec3d48ab10152 0xa43d287c5099e 0x75c05080a88477)) (q (w 0x2841f984488143 0x148a2afc0a90522 0xa44050855f149e 0x148e11d81c50152) (w 0x2a43e48b5f0141 0x286291823b038a 0x2a211dc6090921 0xa43d245238d06))))) (q (q (q (q (w 0x157e14b889c8053 0x2a4103820d17f5 0x1dfe05a80de8d07 0x227a3c7c8a50151) (w 0x8bc27b879d9726 0x1a0c14882b5046e 0x2e4a15ac0a90526 0x12845fd46838f1e)) (q (w 0x13f434184c9098e 0xa4415a8293045e 0x8ba15ac2370152 0xad4341c50309ee) (w 0xad605482910526 0xa441498683113d 0x258c16546838152 0x8b404f809b09fa))) (q (q (w 0x8dc05482930522 0x26e15a8683098e 0xa4404d8237045d 0x1d6a04dc0a90526) (w 0x2a204fc74f0a4a 0x13d4020422d852e 0x190c1488c1c845f 0x2a43ec822d0152)) (q (w 0x2bf444c4237901e 0x2a413284c9098e 0x138423081ac856b 0x226424a82d709fe) (w 0xa4c5b384c9056a 0x1020d6c0a904ca 0x13fc27ac4b108a6 0x99410682071132)))) (q (q (q (w 0x190450745258152 0x1494270848508e6 0x15fc2c086450c06 0x6b445e818b03ce) (w 0x99445180290142 0x8dc3dd80a90526 0x191427e84f48a4b 0x22f40c581e70afe)) (q (w 0xa4c45180290142 0x99444e87e1009a 0x28da27ac2370152 0x153c27a846109b6) (w 0x22743f0804d0a4a 0x8dc3dd80a904ca 0x134292854f09fa 0x2a4132889d0fc2))) (q (q (w 0x22f227ac2370f76 0x13fc020862f035a 0xdfc14988a30052 0x8dc3dd8291013e) (w 0x27e27a80a904ca 0x22640df8a690a49 0x2e7c1bf84c9013e 0x2a413284f50422)) (q (w 0x10204fc2370f76 0xa5c04f41ad89fa 0x1642af409f8152 0x22ec45441bf8152) (w 0x2840df8a0f062a 0x62c014809f0136 0x2a414982651146 0x12ca11bc46708ba)))))) (q (q (q (q (q (w 0x1f2c16544f58c2e 0x13d418a88a909fa 0xa404f80a1037e 0x22f45ff835b098e) (w 0x2a41068265046e 0xd04210838e846f 0x12c2210c0a9041a 0x62c22981e70c22)) (q (w 0xc5421088a889fb 0x2a413284f5061a 0x125c5ff847906b6 0x11840df84fd117a) (w 0x28410682370082 0x9944518029013e 0x22a211bc0a90526 0xd6c27a831513be))) (q (q (w 0x994014809f0142 0x13fc44c44218152 0x22f427e80410992 0xa4c45180290142) (w 0x14960548265046e 0x1914258845114b9 0x13840fa81e30afe 0xa405081d7092a)) (q (w 0x108405482370526 0x8dc15a40298a4a 0x2a413281bf0052 0x107c61e4029813e) (w 0xcb4028883f062a 0x2cec0068b551286 0x8443e484ff0682 0x131c26480a903ea)))) (q (q (q (w 0x1c4c45b41bf813e 0x131c0df84ff1642 0x26e014809b0992 0x2d5c52e84db11cd) (w 0xa5c4a2805909fa 0x75c1498a0d1676 0xa404f80a90142 0x132404d84610082)) (q (w 0x141445b409b898e 0x26e04d84c70052 0x131c04d845911cd 0x2c3c225409b8052) (w 0x2a402c805115da 0xe1c27041bf886a 0x2a410682b7037a 0xef420e8b42837b))) (q (q (w 0x8b414884c70942 0x6f40548157041a 0x246a0dec0290136 0xd6c27a83bd083a) (w 0x1b6424b8bff145a 0x8de054820d045a 0x1b4415ac9790081 0x1b242508bc509fa)) (q (w 0x191436c8291098e 0x1b5c0c581e70afe 0x6f4363809f046e 0xa404d820d045a) (w 0x6fc05080a90526 0xa6014822d013e 0x1d3a04dc5290d65 0x1aea04fc7570a52))))) (q (q (q (q (w 0x14a45a4409b8136 0x14a454841bd9816 0x6fe29a804d0cda 0x8b63d185290f71) (w 0x126c16584cb0379 0x19440c3847b0ab2 0x14040a981bf0e4a 0x140c05081d70526)) (q (w 0xa405482970a6a 0x35c05a809b024a 0x87c23082970a6a 0x2a4148809f0082) (w 0x53c04d40a18052 0xa405480a10a46 0x284085809a8143 0x1922050c4f70052))) (q (q (w 0x28415883f31386 0x6a435340a18152 0x2a414980290e56 0xa43ce80a18142) (w 0xa4050889f114a 0x235c5d440298152 0x35e15882ca8143 0x35a0dfc8cf13c1)) (q (w 0x2a401485010986 0x8de25f802881af 0x2a411b81a91125 0x6e415b40d781ae) (w 0xa405484c5037a 0x2804493850301ae 0xa211bc0a904ee 0x26a11bc2370802)))) (q (q (q (w 0x8dc0a780d7124e 0x114447a409b8152 0xa4c28e8a5d04b2 0xa211bc0a90e46) (w 0x87c11b8bbb0986 0x27c0eb84f70082 0xa5c29a80b50522 0x2a414989270e56)) (q (w 0x8de06b809b0a46 0x13dc0208ac309d1 0x205c4788473059a 0x2d412585990b2a) (w 0x26c29182970a6a 0x1cac11b822d0316 0x35c49380a90526 0x13140de409b890a))) (q (q (w 0x87c04d851d04ea 0x27c28184f70082 0xa414989270e56 0x266406b80a90522) (w 0x29d4251409b8052 0x26c25f889e813f 0x2a45a7802901ae 0x1f0c55e879e8053)) (q (w 0x2a844a9409b8052 0x35e52880a98d96 0x155a0dec1390021 0x4a432a422d8052) (w 0x4b433e42378cb2 0x1efa099c2370266 0x271c3a94237962a 0x287c3c642b18eae))))))) (q (q (q (q (q (q (w 0xa41f280f2870f 0x108657086de8803 0x1021d4c3a90081 0x13fc020449589f6) (w 0x116e22d80408943 0x102251c4e30a0d 0x138c23044db9096 0x13a6277804088c3)) (q (w 0x102277c4f30081 0xa415744ed89da 0x8c62718230855f 0x110a1d8c4e30761) (w 0xa428844438052 0x13d6014851289e7 0x143a27bc0290a19 0xe8402044fb8052))) (q (q (w 0xe961d280408743 0x135a1d6c3ad0081 0xa426944d78052 0x135601484d489a7) (w 0x10227cc4f90081 0xa426c42298452 0x13f601488c689b3 0x117a27fc0290fd9)) (q (w 0xa4496445f89c6 0x1436014894e8a0f 0x102287c4e31461 0xa440045118fee) (w 0x148e01488068a27 0x1482292c0291425 0xa432645218052 0x14d6014864a8a53)))) (q (q (q (w 0x25522abc0290b3d 0x1c4c020455f8052 0x16662718a528aff 0x2a3a2cfc7270081) (w 0xebc020461189c6 0x185e014880a875f 0x260a317c0291031 0xa42a346418052)) (q (w 0x94e12980408a8f 0x1020c2c4e30309 0xa421746439052 0x192e4ee8040885f) (w 0x2222326c02913f1 0xa448e46518052 0x1c4e0148a328d07 0x2e0a392c029183d))) (q (q (w 0x138c495472789c6 0x1e3e27188088e57 0x29c2352c0290d49 0xa4236479d8052) (w 0x1ea6271890288db 0x1020dbc029036d 0x138c43744898912 0x15f6014857c8f77)) (q (w 0x24623e2c0291159 0xa449047c98052 0x85e01482168f97 0xfc22c3c0290b0d) (w 0xa45ea43f18052 0x84e01482128fb3 0xf9a0dac0290369 0x25bc02043e78052))))) (q (q (q (q (w 0x3de01480f68fc3 0x226a3f6c0290fe1 0x138c64647f18052 0x137627184dc8fef) (w 0x1812400c4e311a1 0xa4387460589c6 0x180627186008e1f 0x189a403c9bf0081)) (q (w 0xa453c46278052 0x3ce01480f29013 0x245a115c22b0081 0x2314020480b8052) (w 0x8ce0148232902b 0x1022d3c5a70081 0x1bc0204305860a 0x4de014813680df))) (q (q (w 0x193a12bc02904ad 0xa4175464f8052 0x3ae01480ea85d7 0x1d62131c02904c5) (w 0xdd402047598052 0x14c6298804086eb 0x10240cc9750081 0xa45bb4829970e)) (q (w 0x138e2718862907f 0xce2420c8510081 0xa40a143398052 0xcce01483328287) (w 0x1c32266c4cd0081 0x145c020470d8052 0x145e01486bc8083 0x20fa014c0290ed9)))) (q (q (q (w 0x11dc42c46bd919a 0x9ac13f83fb08ef 0x212e2298b188edb 0x2e02428c9d50425) (w 0x1e2c431c55f08a6 0x1c0c258486f8f12 0x1c0e2af86150fe2 0x21f63a587f10e99)) (q (w 0x22063aa862f0ea5 0x1b5c36c88b515a1 0x222646684d6910f 0x2c120aec15d0efd) (w 0x1f0426a4893890e 0x12447147c189ae 0x1d4c60c872e9133 0x1d0c283489b8eaa))) (q (q (w 0x87c26e47438c2e 0x1d3c4cf874a89bb 0x87c286489d8eae 0xb940ce8480913f) (w 0xb7c5368356833b 0x267c1b687350cc2 0xb1420548a186b6 0x228e4cf87408817)) (q (w 0x1cc2452cafb056d 0x320c22581570dba 0x1a9c1f9874507b6 0xe3236ec6a7177e) (w 0x42c35348a98a5e 0x229412c8522915b 0x113c35348a587b6 0x80e1018c049177)))))) (q (q (q (q (q (w 0x13f245ec6dd195d 0x24243a048c58092 0x149c10983db03fa 0x2bd450c48c79176) (w 0x231c33048cf82ae 0x1cc40178745117a 0x256c26c48c7919e 0xd6c02748d184b2)) (q (w 0x22ec45e8661088e 0x158c39a86dd0d8e 0x22f65d985570b9e 0x84a471c6dd088d) (w 0x5440fe88c711a2 0x187450c84490e62 0xdec33087410a26 0x1b7445d835b06fa))) (q (q (w 0x288245ec8e3117a 0x1b1c463c72f0c86 0x238e19f826e91a3 0x1ef2474c5130b49) (w 0x194247ac75b1786 0x205c2af4903809a 0x183c43984e69213 0x64c12248738a82)) (q (w 0x9cc0064193848e 0x4bc008426d84da 0x156436b490f90d6 0x201a48bc1870316) (w 0x1b5c22889851596 0x61c0c589170c2a 0xadc0fa864d0abe 0x1b64364885b038a)))) (q (q (q (w 0xcce2438332900f 0x22ea17cc2f910f1 0x32c216485b8542 0x14f42d0828e885b) (w 0x87c12580fb0312 0x44e08985210b3a 0x1a8435686a9169e 0xa4414988bb054e)) (q (w 0x168645e86a6851f 0x217c2af46ad8e72 0x245e25f874090f3 0xf6c45d835b0c2d) (w 0x1cd248cc6dd0e72 0x1d0248ec35b031e 0x2474490c361098e 0xf6c36e87390c2e))) (q (q (w 0x7c4255491d9176 0x28dc4f983570366 0x12fc230891905be 0x2cc45441f18e6a) (w 0x1b1c17f84fd0e6e 0x1a1423080890092 0x1c9c450835708fa 0xda433082df0ff2)) (q (w 0x185c48c8a7506da 0x1b9439d83db0a0e 0x1b7439c88bb0e66 0x2832450c7410e6a) (w 0x7c445048a998e6 0x29d43fc802e83e3 0xf6c53a87450a46 0x228409f88a49143))))) (q (q (q (q (w 0x4fe53a87450d4e 0x4fe09f829115b5 0x1fe4450c02f0a45 0xf6c53a8745027e) (w 0x1d141ed88a0827f 0xe741da86409143 0x1cd40f882ff1532 0x54c330836306d6)) (q (w 0x1cec3fc88ad1142 0x4fc20686a70e66 0x141c30b833714ea 0x22ec1ed86dd0e72) (w 0x1b744908738827f 0x2a643f641f1827e 0xc6c39f862d123a 0xbfe38a813f061a))) (q (q (w 0x130c39f862d10c5 0x1cd417f886d0e7a 0x4fc38a835b03e2 0x1ce445d83db0c2e) (w 0xa6c0f8cbf70dba 0x272439b41eb83d6 0x7c4151813f03d6 0x1cd44518738827f)) (q (w 0x235c29441eb9176 0x8e6319823883e3 0x1eea17fc5150a8d 0x7f426b40d381a6) (w 0x7ec481431b86da 0x184645886a86d7 0x150419c43b5908e 0x1b541cf882b1026)))) (q (q (q (w 0x4e402286c10d9a 0xce614986cb0cb2 0xec41df81070d3d 0x2cbc0b283390866) (w 0x10d42e383cd0192 0x1cc01c86df0526 0x1e3a01cc027013a 0x59601c83c91296)) (q (w 0x61c36d84850b0d 0xce64f985db146e 0x1b7c19c816508c1 0x21b41ad8b2f026e) (w 0xe401385c7008a 0x196414986cb03ee 0x12404e8073006a 0xd6c09b86df0866))) (q (q (w 0x1b2c01c886d165e 0x171c02286590526 0x2740138073006a 0x4de0a884488073) (w 0x2e420b2c7f70865 0x20aa19cc3bd0792 0x6da127c24f1062 0x26a441682c70866)) (q (w 0x98c36f41b7849e 0xa7c01a85db8866 0xc941d881b71026 0xce42bd86d30d96) (w 0x93c36d80c90526 0xf244d485c7077a 0xd620dbc3cd013a 0x6dc19c86d30072)))))))) (q (q (q (q (q (q (q (w 0x20b41a94039879a 0x6dc01c86dd80c2 0x26a41e685c7077a 0x13f201cc09d0792) (w 0x18443486810252 0x27405683590092 0x3241e489a90526 0x49442a8846836f)) (q (w 0xf2414980ad09fa 0x1c560248039036e 0x12401c80ad09f9 0x494083811c8f1f) (w 0xe40db82930f1e 0x41e1ac8715077e 0x44192829917d9 0x1c5602684fc836f))) (q (q (w 0x2ad406f41b7836e 0x14c23c7c8470266 0x6da300c601130a 0x32408382930f1e) (w 0x27401c83c91352 0x15ea083cb63015a 0xef441641b7889a 0x1e3e083806106ae)) (q (w 0x20b4418cb7f09f9 0x1bac07f86fb073e 0x21a434081290532 0x26a406481070f1e) (w 0xa4c04e80ad0792 0xdf432340398072 0xe61e68038820f 0x100a1bec3bd0ddd)))) (q (q (q (w 0xcbc1ac440383f6 0x12fc21984a68c8f 0x5e4165803b0616 0xb1c5c2843d01aa) (w 0xe404e882d13b6 0xee1d083cd0792 0x23f4253834d18e1 0x5e40ba84bf097a)) (q (w 0x4bc20142c782e2 0x1b44335879b11b6 0x158444489128617 0x19c2201c11b117e) (w 0x100c45d812f0ca2 0x121c2c344038092 0x1b5c36d86df0316 0x100e02484030d8e))) (q (q (w 0x7d4513826d0381 0xc04262800d0806 0x6ac1ad833f0596 0x93c0368351006a) (w 0x6ae1d082c7064e 0x9b621f845b1245 0xb1e3f183031049 0x1b437d829b17f9)) (q (w 0x161a1a8c09d00e6 0x1e9c3f2862b0f9a 0xb1c127835b0356 0xd4401a80750fc6) (w 0xec1d0809d015a 0xf241e680c704da 0x6ae21980490072 0x6ac0be84ed1229))))) (q (q (q (q (w 0x1baa0bec0c7013a 0x184c37d80ff0516 0xd6419385c702e2 0xf3404e80c702fa) (w 0x30bc07f830a82fb 0x6ae4d2812b037e 0x9f40e084c50011 0x6ac14884a1042a)) (q (w 0xec05680350866 0x153c016814b0042 0x9c19d82cb0602 0x3542c583a1079a) (w 0xf2404e803902fa 0x7cc0fa8b268357 0x10cc14a8b07005e 0x4ac1d0858b0a9e))) (q (q (w 0xd64016814b0076 0xa6c1e483cd004e 0xe40be80d50356 0x243c2e3402d813a) (w 0x22e04586ca8077 0x252c04e87f70059 0x13ac14888e4805b 0x175c08d84531916)) (q (w 0x18d42e386e710d6 0xe540568049004e 0xdac008417d813a 0x171c37385ef0bae) (w 0x6fe24288de8357 0x158c46b817d06b1 0x23844f985570a52 0xb41d484610072)))) (q (q (q (w 0x6fc36f41c1879a 0x2adc11684530316 0x1b6c4098b330dae 0x1b1c36c86590da6) (w 0x19cc2298640837f 0x4bc08d421586d6 0x9b633a87a71522 0x19c43d1812f0e29)) (q (w 0xb1e4bf84fc84fb 0x9b413e82151176 0x155c30e8563037e 0x285c01a834f0a26) (w 0x20ac0e080050dba 0xf2401c8395015a 0xea4230839f079a 0x4ac16341bf805a))) (q (q (w 0x9f413680c7042a 0xe5405680350356 0x6ae2ab8563013a 0x4c275898b0ab9) (w 0x1ccc373873f1532 0x191429488d70dca 0xa6c3a441c18a6a 0x71e0eb84b5038e)) (q (w 0x87c0e3877b0205 0x235c275816b0442 0x71e29a86450a52 0x1da43aa82590bc1) (w 0x1f0c14a829b0a3a 0x2cda10ac69707ca 0x1a5414d8b9d086e 0x165c221821508a6)))))) (q (q (q (q (q (w 0x4c063812b038e 0x167428985f1015a 0x71e23089f30a42 0x5ec14a821903e5) (w 0x7040e3817102f2 0x6ac1ab835b0602 0x14a42b188d702fa 0xf2404e83950aae)) (q (w 0xb2c186840d079a 0x23844f9839f0632 0xb423081bf064a 0x23120bcc3a90072) (w 0x153c0188357121e 0xf3404e80ad02f2 0xc60df8325073e 0x158c46b817d06ad))) (q (q (w 0xc441685570a52 0x23844f9839f079a 0xb423081bf064a 0x1902018c3a90072) (w 0x27cc01886d7116a 0x11840df832511c2 0xc601683950752 0x2742e380271109)) (q (w 0x5e60168031079a 0xa4434f814f100d 0x9641ac831d0596 0x10cc36f8809124a) (w 0x1b1c36d85130c6e 0x3540168031079a 0x27401c8179000a 0x2ccc328417d8742)))) (q (q (q (w 0x1240368389006a 0x6ac3fb817c8357 0x1b1c36b809d02f2 0x171a0bcc0310072) (w 0xe84127854f0b16 0xf2404e81790fee 0x142a0bcc031079a 0x2de44708b4b130a)) (q (w 0x16320bec3cd0792 0x92c049838d0512 0x1fb42f2859d082e 0x28dc22885570a42) (w 0x61c18682e90602 0xe54300863d0a16 0x1b4436986cd0daa 0x21ec2af41ab8742))) (q (q (w 0xd40c381e5037f 0x1204242822c8383 0x1cc01a8b330382 0x1b6c0be81ab0092) (w 0x2b41d0854f105a 0xe43638031013a 0x2de41ad802d0db2 0x1fdc0bc83cd0792)) (q (w 0x17820bcc031013a 0x3fc3cf876104ba 0x1d1c3e585208357 0x6ae51581ab127a) (w 0x114c294821f157d 0x70631a85d70dd6 0x71e018809d0fed 0x14c33388b11185))))) (q (q (q (q (w 0xa6c01a897f009a 0x148427e859d0502 0x8564168b8483e7 0x3e40d7829b0349) (w 0x1429886010606 0x13bc14540f996f2 0x3e40368043069e 0x7cc148800502c6)) (q (w 0xf24056810d042a 0xf340e383a102f2 0x27401c800501aa 0x69456e84808087) (w 0x7cc5bc829b092a 0x1405582150302 0x38408583a1049e 0xf341e480ad0086))) (q (q (w 0x1406a81c702f2 0x20c2021c09d0072 0x10cc0d540ab815a 0x298401a8267052a) (w 0x155c27e85630092 0x10c05583a1105a 0x5e40168031015a 0x10e01c83cd038e)) (q (w 0x4240728459056d 0xb441688470ffa 0x1406a81c70742 0xe40218125013a) (w 0x211c14a88d881c3 0xc7460782ca81cb 0x38407280610dba 0x3541e681c70742)))) (q (q (q (w 0x10c092809d000a 0x31c09540438072 0x12444240e1921e 0x27405680e109fa) (w 0x5e40168031079a 0xf3405540e18086 0xe84070882d02f2 0x38c08740ab838e)) (q (w 0x1dc01080d50bfa 0xe404e8353065e 0xb40218031079a 0x71c1d080e1105a) (w 0x1baa010c0ab024a 0x175c2be81c50522 0x12401383b50c6a 0xb404e80350042))) (q (q (w 0x71c1d0804302fa 0x8601c80ab1176 0x38401080691109 0xf3401680310086) (w 0x21a446785fc8043 0x1cc00884fd025a 0x2b4024802700d2 0xd5a016c021013a)) (q (w 0xf3401688850702 0xe7c5c8402d8042 0x111c1b786468063 0x41c03a40318062) (w 0xb4018802701aa 0xf341e48039013a 0xa6c375402d8042 0x2bdc0ad80ff00ea))))))) (q (q (q (q (q (q (w 0xf344bd843d0df6 0x9c2e3803901aa 0xc604e8021005a 0x5d4018834d0979) (w 0xb404e802702e2 0xb61be8356804f 0x9e01083cd004e 0x1b6c3658a5104ad)) (q (w 0x9c1e688d88063 0xe7c3fb83a08073 0x27401080390dde 0xe4036802c8073) (w 0x861e68021004e 0x23a44e840278542 0x14341418a7c805b 0x1e842cb846d0fda))) (q (q (w 0x1ce43d2869104b6 0xe415189228073 0xe841bf84610cda 0xb43d3824f06ae) (w 0xf34216887f064e 0x1d8c348825b019e 0x27405683410e72 0xc3401383390042)) (q (w 0x110c086899a805b 0x153c1df85130be2 0x11b4008403986b6 0xd5c23e8035008a) (w 0x33c04e8039147e 0x5fa01cc021079a 0xb401c83410792 0x1b9c12d86808073)))) (q (q (q (w 0x33c1e483cd014e 0x27401c8259005e 0x154a01cc0270042 0xf341ab835b02fe) (w 0xd04447802d0792 0xb601c8021013a 0x175c01a818b0725 0x206c4f282a30dce)) (q (w 0x27405685ef1856 0xf2401080cf004e 0xbc04e81648073 0x1b605682490087) (w 0x244c34a858f0ecd 0x95a036c06d0316 0x1b439887410086 0x144c2d285290a86))) (q (q (w 0x10e01080271536 0x10c260846109d9 0xc9c01080cf004e 0xa5c0168039064a) (w 0xb601080c30042 0xb41e6812106b1 0x87c46e402d8042 0x2b414e86eb0a52)) (q (w 0x9c01688bb0316 0x8404e82a3006a 0x21a441681bc8073 0xb401082970afe) (w 0x27443581750c26 0xd5a01cc0390672 0xe40108121079a 0xe41a785d68073))))) (q (q (q (q (w 0x5d401082a3004e 0x9e01080cf013a 0x4d45c78a290b09 0xce41e6833b052e) (w 0x9c035802d024a 0x8601080c30042 0x9e1e583ef104d 0xf3a016c0210cbd)) (q (w 0x30943a740398042 0x22ec0c5824b043e 0x155c2b1827d14c2 0x24da021c5290a86) (w 0x1b5c36386c90316 0x10e29485430086 0xa4c00282b301a9 0x1ce24f885880db))) (q (q (w 0x1cca03bc2410425 0x7143f6409d8532 0x29e15f82bb006a 0x3fc3b940ab8e92) (w 0x268c0108c6481ab 0x14d4322899281c3 0x1b32072c4ad01c7 0x29d407040f9853a)) (q (w 0x1b32084c43b020f 0x10cc3c0410d8546 0x39425f877a821f 0xaf415f89288243) (w 0xae443c83fe82b7 0x7c40ad41638576 0x5961d4882082b7 0x1d220b8c0ff0d99)))) (q (q (q (w 0x242423a415b82b6 0x5e615c82bf0316 0x5f615f82b91219 0x794124811701f1) (w 0x974090877d03f2 0x6060708770822f 0x69615e82bf0c81 0xaec15c83ff0301)) (q (w 0x1f740be87790b96 0x1a2c2bd858e8303 0x1de407083fb07e6 0x58c301877102fa) (w 0x1b3428985a50a52 0x1d74090877d0e36 0x26cc29b417d853a 0x167408b856a8357))) (q (q (w 0x271c30385af0a92 0x1df415f82b90316 0x14e208bc25d0242 0x7242bc86f10eee) (w 0x6bc60941bd8502 0x3643f08a5d0d16 0x13ec279848507b6 0x116c11e8249015a)) (q (w 0x3662a187ef024a 0x1f840d7c48509a9 0x1fec30e80d9030e 0x366090877d0b02) (w 0x199a0e3c7ef09f5 0x13641ad8079010a 0xc240dc81c70c42 0x1243f08b0b090a)))))) (q (q (q (q (q (w 0x3640f081e3030e 0x4843be81f9037a 0x45c3bc845b04ba 0x4943bd871b0f02) (w 0x36627d878080f3 0x23f4182818101f1 0x1f840c389890386 0x1fec3f780d9090a)) (q (w 0x1e415785a50b52 0x97408b877908b6 0x1d740fc817d0f02 0x3943bd81210efa) (w 0x1dd203cc1a50e36 0x3661ad86671602 0x36203cc29100f1 0xd2c3e8834300a2))) (q (q (w 0x157c0b1885f0d9a 0x1df438d82bb0572 0x1e40ad40d98242 0x3e61f980e081cb) (w 0x10ca08bc1790ef1 0x103c1a7416381ca 0x1dec0b1811708b6 0x1c6c11e80ab01ca)) (q (w 0x3643b880790242 0x3841e089ee822f 0x5943b9412188b6 0x2ac072877b01fe) (w 0x3643b881170d9a 0xa6c03cc0790e92 0x1d2432180d48157 0x1c44fb40d58156)))) (q (q (q (w 0x1e406a810c81b3 0x1e4055815a80f3 0x2ae2aa895080f3 0xa64165831f039d) (w 0x12242d181a30ab2 0x284403c873308b6 0x1d2206ac41d074a 0x1e439980a70532)) (q (w 0x272053c0d50ef6 0xa7c053409d80f2 0x271a053c0790e66 0x1de415f82b91212) (w 0x1df2053c0a7021e 0x29e07180a7097e 0x1e439982a102e1 0x2743a480a70ee6))) (q (q (w 0x29e1bb8534813b 0xa1404e82bd057e 0x1e439982990e92 0x3841f5882680f3) (w 0x219c1c8409d85be 0x2e6443888e30896 0x12fc2cf40d5929a 0x14071c4330b4e)) (q (w 0xc144b882ca81cb 0xa6c0f6825311fa 0x116c49185110296 0xc1456a410d81ca) (w 0x4340a5845b11fa 0x11c2508b16821f 0x14440d9845b021e 0x12ec0e740478296))))) (q (q (q (q (w 0x4340cf845b0532 0x5ba087c0470296 0x2e4208bc57f0452 0x192c47e832b060a) (w 0x4340238117021e 0x11e22d814b01ca 0x111c17b81ad0595 0x11e02384c3060a)) (q (w 0x31fa072c2d71519 0x7143f8410d80f2 0x7f40968212821f 0x11bc1ea84ea822f) (w 0x56e1cf82ca8297 0x111a0b1c5f31681 0xdfc55141658706 0x199409386ca82e3))) (q (q (w 0x278a093c1330d12 0x1dac3a086750272 0xaac17f41398f8e 0x3345f0417980f2) (w 0x5f64ef87ec819b 0x28ba0c0c98112a1 0x38a0cfc2cb060a 0x67a071c00505ca)) (q (w 0x95a0cfc1ad0986 0xee20d2c78d0b36 0x7940b380770e76 0x21ec290868300b2) (w 0x18aa0d9c0790abe 0x121c1b084451732 0x2d844f1873d0c46 0x157c43d88cd03ca)))) (q (q (q (w 0x95c01781a503f2 0x2e6401741b9854e 0x1af20e3c2a7037b 0x2f8c0e3888b06c2) (w 0x157c12b81b900a2 0x14ba0dcc2a7034a 0x2e3202bc07900ae 0xa7436d41c780f2)) (q (w 0x79c1418757038e 0x914047853900ae 0x1d044898a670492 0x6940dc87b10e12) (w 0x157c43d85290a86 0xa743ab41b9854e 0x5429741c98506 0x23c3dc81c90afa))) (q (q (w 0x14e44898a670492 0xa9c294854304a2 0x1f1c3a081d70f62 0xc20e4c0790e12) (w 0x92429c81c9171a 0x1ec448985290a86 0xa9c53387410e12 0x11841d641c980f2)) (q (w 0x19441685ef087a 0xb7c1dd87f900c2 0x317c34c8c65016e 0x13f405680b5132e) (w 0x24bc12440618e82 0x150c4a4806103ba 0x1c243d8852913c6 0xa9c53387c70e82))))))))) (q (q (q (q (q (q (q (q (w 0x46a030c0790392 0x13d20e4c07917b6 0xcc416541cf890e 0xd7c5c6838c83c3) (w 0x7b603c86170a0e 0x10e41c682ed0e19 0xd7c50441f180f2 0x2ec1a3834b0a66)) (q (w 0x1e42ab84fd0b9e 0x3841fd872683e7 0x2f1c2e785ea842b 0x67624d819c8433) (w 0x210a114c3950e1d 0x9063df81bf837e 0x157c43d8bb111ed 0x1314605424f80f2))) (q (q (w 0x1242d6803484a3 0x1e409281230546 0x1e345b287be84a7 0x32e065819e84cf) (w 0xf4a136c315095d 0x1e443b427d8182 0xe03c80028513 0x14fa14dc0790a79)) (q (w 0x1e41ce42ab80f2 0xae603c85ba855f 0x16f215dc0790ad9 0x1e429742bd80f2) (w 0xb1e03c8532857f 0x281a172c0791415 0x1e438e42ff80f2 0xc0e03c88ee8603)))) (q (q (q (w 0x872182c0791755 0x1e45d1421d80f2 0x40e03c81028613 0x2f4a113c079044d) (w 0x1e4608430b80f2 0xc9603c83b8863b 0x822195c0791749 0x1e41f4420980f2)) (q (w 0xd2e03c85148673 0xbaa119c0790465 0x1e43ac42eb80f2 0xd4603c85b2869b) (w 0x12a112c0790449 0x1e41c6404b80f2 0x9a603c826886a7 0x1d0a089c0790225))) (q (q (w 0x3f415f407980f2 0x1b6005806c86df 0x85a0b0c29302c1 0x20044cb42178502) (w 0x15245f9437781c2 0x7dc422437d8a42 0xe0601a86cb0cb2 0xaea1c4c2210495)) (q (w 0x150415e438d857e 0xe760fb8bcc8727 0x7921d0c9091609 0xa8c36d43a58602) (w 0x1c243d88539038e 0x1e9c5c486988547 0x1aec1cc81310252 0xd4a1ccc76b0db6))))) (q (q (q (q (w 0x4bc36d43b5857e 0x4c436443b98cea 0x321c3a043bb8e8e 0xf6c2428ad8877f) (w 0x267c116884904b2 0x123a1e0c5130426 0xf262f8886505ea 0x15ba1e5c4010cf9)) (q (w 0xaac1a643cd85ca 0x2cc05786e50e76 0x155c2b186831196 0x15407e82aa815f) (w 0x1cec1a6810d09fa 0xcd42a343d58dca 0x155c2e7835d068e 0x83e1078bfe866b))) (q (q (w 0xd4a1aec3c909b1 0x2f6411c435386de 0x18a44dc436f8e82 0xf2602c81f9064a) (w 0xed21f4c3dd0725 0xd0c1a3801905da 0x2fa1a1c0fd0826 0xf7428340bf858e)) (q (w 0x7b41ee82ba868f 0xd1c15e43eb838e 0xd1e07e82ab076a 0x1a0a1dac1a30c31) (w 0x316432843ef816a 0x82c13a82b68807 0x37e06f86908417 0x112213ac3050add)))) (q (q (q (w 0x113c52081250302 0xb1c2e04181852e 0x6045c9812a881f 0x1122095c125052e) (w 0x494095818187ea 0x3b457f80868827 0xbdc26582ca81db 0xf4c1e780e9010e)) (q (w 0x3a61d48be8810f 0xa3c07481ad010d 0xa4410282b701da 0x4ac4838b45024a) (w 0x21e227869f089e 0x113c043828f0941 0x382043c44f0d3e 0x1ff2013c0b7004e))) (q (q (w 0x4ac2098087155a 0x1b401d40e9824a 0x21c3fe812b0182 0x17e43fe406d8826) (w 0x2d22076c413010e 0x81c5758b55025e 0x3401d4205841a 0x132415b82730012)) (q (w 0x28c0748205024a 0x21c3fe812b01da 0x31c03640098826 0x44c3a7403b8256) (w 0x22ec153819f0522 0x1b4c37e803b0526 0x1b62098295006a 0x1343d281bf0e9d)))))) (q (q (q (q (q (w 0x19b414a80350f9a 0x1e8c1b5866c81d3 0xa4436980e900da 0x1e9c04382931176) (w 0x1b65a784130012 0x135c074c5130c39 0x241dc88131666 0x21c0368295006a)) (q (w 0xea450187f88013 0xec5f680ed9032 0x196c14886630226 0x22ec1538009025e) (w 0x1b414a80350526 0x2614b812b010e 0xac4e9810b0209 0x494067800900c6))) (q (q (w 0xee06781250246 0x4d44a881250d85 0x18c0158a570012 0x33c09281230076) (w 0xdc01e807e8077 0x1134423403d824a 0xec0048125007a 0xec0048125036e)) (q (w 0x18e58687a2807b 0xec01e83f51495 0xeec3a7403d8012 0xf4085856480db) (w 0xf601d8009024a 0x4940938a4d0705 0x60401e803b0012 0x24525403d824a)))) (q (q (q (w 0x47201dc03b007a 0x49442b403d9732 0x1a8435a825280ff 0x17f404485210d56) (w 0x30c01d82a11176 0xd5201dc009171e 0x17c01d4087905a 0x4945c781050186)) (q (w 0x38201dc44f0012 0x4945c9405f87b6 0x292a01dc03b019f 0x2401d80cf819e) (w 0x144c30e84d28013 0xb44ac403b890e 0x4160348034805b 0xa2a089c26b08ed))) (q (q (w 0x35401e411d8462 0x1a344cf8698807b 0x147442c83db06e2 0xd2206ac2590012) (w 0x1d7c598899f028a 0x155c2e780090ec6 0x4be180864c8257 0x4d60fc83250a41)) (q (w 0xd0a0dbc44f0d71 0xa4462a41bf8b9e 0x8163cc82970db2 0xbfa103c2b30d71) (w 0x1c84352420d80aa 0xd6c0c742318c2e 0x46c2ad85f10886 0x118403786d9016a))))) (q (q (q (q (w 0xfb419d89ef0092 0x38416f810707b6 0x1a5c149873f036e 0x92a037c295040e) (w 0x190c36c821f016a 0x167414882970eaa 0x1edc0c582050a42 0x1a5c149873f00de)) (q (w 0x1be14a8035040e 0x92c06d899f1835 0x190c0c5821f1556 0xa4c39f81b70f6e) (w 0x1e2c28482070d2e 0x14842ce82910eaa 0x36e14a803500de 0x119c321821f1751))) (q (q (w 0x1c1429a88f101b6 0x1d54149873f0f5e 0x2bc3d940db8522 0x1bc3c580db0f32) (w 0x81c34b8293036e 0x1f0a037c295006a 0x81c34b806f0802 0x1232037c2930e7e)) (q (w 0xe4a057c2b90c1a 0x11ac22a40db884a 0x109414685e91556 0x15042df82b90bfe) (w 0x1c1427d81b78ade 0x23c428986370f5e 0xf84290859d0a6a 0x13843df420587ba)))) (q (q (q (w 0x7d427d848509a2 0x202c102854706b6 0x18dc2d2823d00de 0x18ba102c5090a26) (w 0x192200cc0170032 0x22c3b142078996 0x94e21183928117 0x92c139c2c7139d)) (q (w 0xa3e14d8576851b 0xa32159c2a9166d 0xa36290859d043e 0x2aaa15bcad70cc5) (w 0xae624284f51006 0x1b2163c0ff0a95 0x25a42f742f781fe 0xd2610487388677))) (q (q (w 0x1bf43d087850e9e 0x294418786da8773 0x185a1ddc6cb0dbe 0xafc304440186d2) (w 0x105e11986688827 0x148401a8a270649 0x5a40b381e6884b 0x1cf440f8744885b)) (q (w 0xb1e163806c886f 0xe3221dcb1b0325 0x8c427e83dd00aa 0x84c21581f507d6) (w 0x1d44374893d0eb6 0x3fc07e8a2b0fb2 0x155c42e8bf1182a 0x10f621583ea871b))))))) (q (q (q (q (q (q (w 0x1f643a8875b0e5e 0xe3221fc55710ba 0x82439b438d853e 0x1e543a687610887) (w 0xb1c14f838d0df2 0x7421742c78222 0x1d5443e83150512 0x3f43a88341097e)) (q (w 0xd044c880ff071b 0xd402c85570ac6 0xbde08882f7058e 0xffa217c01b0605) (w 0x16e414d8317003a 0x3ec21788f70ade 0x152c3a683351322 0x10b417b87950f26))) (q (q (w 0x1524163803500b2 0x155c29085630b9e 0x1d3a163c3410222 0x6b451242f7887e) (w 0x1c4c1e18662888b 0x1cbc5f488670efe 0xe34341444d853e 0xb1c226803500b2)) (q (w 0x11365cc877e871b 0xe3600480ff0719 0x7d426381ad116d 0x1ac44338a46889f) (w 0x11ae5d7866a88b3 0x1ac409488670d1d 0x11ac5f444778ec2 0x11ae3ca86f90466)))) (q (q (q (w 0x1cdc12e84590bc1 0x11dc2358035053e 0xe343a687610f3e 0x2b441442c7858e) (w 0x1166056819e871b 0x11ae3438b990cc5 0x11de1ad861717e1 0x122607083db1552)) (q (w 0x12241bd82df096d 0x122616384bf189a 0x27ca246cc730e55 0x12447b448f82de) (w 0x120e2418357030e 0x28dc1ed81870571 0x1aba15cc0e113e6 0x444453823510ce))) (q (q (w 0x4943f48bf0846b 0x122409882c7046a 0x6fc2a34131982a 0xd844cf81bf8aae) (w 0xb1e1318b62846b 0x71c29c448986c2 0x20bc51483b0892b 0x19aa1d8c14d07a6)) (q (w 0x1e6c5f486270786 0x300c3c185130c3a 0x7f41b68848893f 0x129e09a8b628943) (w 0x198c25bc23316c5 0x2922260c6e90ea2 0xa7c01a825712c2 0xecc07244c18982))))) (q (q (q (q (w 0xd413083e681cb 0xf0c14f868f0cd6 0xf9e3cf86b1172a 0x1d3a265c131188d) (w 0x13463ad893d061e 0xb7c05544ef80be 0x1a404e40ab81c2 0x286c5cc868e89eb)) (q (w 0x145602480268a23 0x1d2c3ad84890e9d 0x14c61b0835c8a5f 0x1d4437482350e9d) (w 0x8d60888c1d01fe 0x1e4c2e682c70f3d 0xb341614235846a 0xf7405683d7172e))) (q (q (w 0x17842e783db07c2 0x1d342ab899f0a8e 0x1e4c39b85cd04ba 0x8d460187830f3e) (w 0x127a11ac4cb0262 0xd4a11ac2350262 0x98c283805306d2 0x17c14f8035026a)) (q (w 0x1d44374875b0e9e 0x8d40988c4701fe 0xb1c2608c40858f 0x1352163c131046a) (w 0x3fc163435388ca 0xd540728c0c858f 0xd6c1b3836906ae 0x7e41be82630092)))) (q (q (q (w 0x1e6c3cf829f006a 0xda60e28b7c81cb 0x152414f803503f2 0x119c07287990a42) (w 0x1e5437c8235047a 0x4c4163879b0e9a 0x3941f3879281cb 0x198a072c235058e)) (q (w 0x13bc08b803509ea 0x1cbc49e8757148a 0x39411a81310eb6 0x1a405b42c781fe) (w 0x45c01a80ad0cd6 0x1cdc12e8a450bc2 0xb1c3a6879f0f36 0x3054098823501ca))) (q (q (w 0x444235806c80d3 0x3fc0348129025a 0x394288854a81cb 0x1a603481290222) (w 0x3052072c1ad1955 0xf6c027406980d2 0x155c30b88350b9e 0x284437341298a42)) (q (w 0x4b652183d30756 0x24ea098c52f0ead 0x18742ce88f1036e 0x247c49a83e107ba) (w 0x1d4426885130a42 0x1d3c1b0875b0dd2 0x12b4098893d0e5e 0x6de25f87570e96)))))) (q (q (q (q (q (w 0x144c11ac61d0a61 0xb1e3e3871108ce 0x1f1c16381f916c5 0x17bc0098302858f) (w 0x1ec438480fb1422 0x6dc25f806912d2 0xb1e25f82c70912 0x1c441f3c2090e89)) (q (w 0x1154053446b8f6a 0x17bc00982ff0bfe 0x12b420e8a11072a 0x1a41df89690e12) (w 0x1b940bb40a788ce 0x15416985c10a2e 0x119415783350586 0xf7430e85cf1276))) (q (q (w 0x151c289855707c2 0x11ac0538361133e 0x1a42068467058e 0xcaa053c1b7097e) (w 0x297a163c13500a6 0x11540c9859511e2 0x87c29c85690ae6 0xd414f87350b36)) (q (w 0x1e343c386f5058e 0x1a42568467014e 0x98a053c1b7097e 0x2ef4253419386c2) (w 0x1e9c3d086fd08ab 0x1bf43d087850692 0x29e25f81b7014e 0x29c0dbc64300d1)))) (q (q (q (w 0xd26216832a814f 0x1a2244c0590269 0x21a2053c0a71296 0x3741e98a430756) (w 0xf6c1f286891422 0x1d8c3b78069133e 0x29c3af84bf0ed6 0x1d6a053c0691296)) (q (w 0x261206ec79108d6 0x25ac4de832911c2 0x111c1a2841f083a 0x29e03480a70d8a) (w 0x29a194c2210615 0xd8449a40a78012 0x1d2c3ad874f0eae 0x10741de89a088d7))) (q (q (w 0x29c2308069098e 0x1074385815a877b 0x6c147819482b7 0x4a61b18128832b) (w 0x7e411a87fb03c5 0x1eac3e3890100b2 0xa3e01a87110f22 0x1d2c3a781930ead)) (q (w 0x1efc21788f6893f 0x10b407d81f90f62 0x152402c868306fa 0xb1c3c6442f8a42) (w 0x10be21787870dea 0x127a253cac70269 0xa7c01a828f085e 0xa3e1de80a708ce))))) (q (q (q (q (w 0x12843318bb70d51 0x1d2c3a7875701ee 0xcaa07bc5130be2 0x299c217c5e10176) (w 0x127e38487b10e82 0x24ea260ca5b0585 0x130415784cb88ca 0x10ac559899f076e)) (q (w 0x17c42308069081a 0x155c2e785130c3a 0x10ea277c0a7093e 0x1cd40d284f5843e) (w 0x13bc3c386f50b36 0x13be23385290a86 0x1ce44458a4509e9 0x127c27786fd0f42))) (q (q (w 0x14a42a180dd01ee 0x2423383bd051e 0x3ec0ca88f681bb 0x8f433b893f0d06) (w 0x1d7c37684670222 0xaba07bc5210a92 0x267c55983dd0982 0x103421583bd0ed6)) (q (w 0x1dbc3b2846100d2 0x18742f8875f0ec6 0x3742ab85cf0a26 0xb2a06ec009014e) (w 0xdfc24182d7074e 0x21d401a83510cf2 0x1d6c38887b5053e 0x186c29085490f86)))) (q (q (q (w 0x1a441984610e0e 0x2f8430d4195814e 0x12ac12582e3015a 0x28dc4f98497030e) (w 0xcaa147c7451066 0x150c14742e3802e 0x6543a28529043e 0x29c23080690eb6)) (q (w 0x13dc17880ae832b 0x27cc066816e815f 0x374066c7071066 0x5be03480a708c2) (w 0x24f430b84410d49 0x119c374874f00be 0x4fc12e82b8851f 0x6540b7828f01c2))) (q (q (w 0x3740538461099e 0x37405384610e4e 0x1184066416f8012 0x1fe41ad8ade832b) (w 0xae41ed802f0c2e 0x29c230806901c2 0x1d8c3b7874701ba 0x3740ca816f0e62)) (q (w 0x17e2147c0a700d2 0xdfc46a8c8b0146 0xa3c2bd87ff108e 0x1a406e88330222) (w 0x374393816f0ec6 0xaba051c0a708c2 0x31844cb40dd9472 0x33641983a9019a)))))))) (q (q (q (q (q (q (w 0x5be3da87110411 0x28e03480a30c85 0x1e8437e8111094d 0xae605d811a851f) (w 0xbc60b389890e11 0x1fb21d3c3af0dcd 0x83427e448393f6 0x2ec05c82aa841b)) (q (w 0xf7406e449f841a 0x1e4424487c681bb 0x4d2253c7b50e22 0x1d4437487571852) (w 0xf0c48244ab8222 0x158c088811b0f3a 0x1e1c20b44ef8aae 0xe7c10c872d0706))) (q (q (w 0xf5c1e982cd072a 0x14a446b844706b6 0x149c13080d0882f 0x2b420b83db07ea) (w 0xa7c01a84a709de 0x105e03480a3077a 0x105c3a380f70ed1 0x3de0348643014e)) (q (w 0x1fe051807f00d1 0x44406740f781ee 0x1a40538194819f 0x33407b419581ee) (w 0x1d2a066c069032a 0x143427e86e90652 0x232422340f7913e 0x189c293866307b6)))) (q (q (q (w 0x144c30e874b127a 0xef435d80cd0d7e 0x195a0cac0690146 0x1ad41044329889a) (w 0x65435786a70d42 0x1dfc07b4195819a 0x65445e8151005e 0x28c034840d10ae)) (q (w 0x7a417c40f7819a 0x131c56088b70596 0x33405182a5056a 0x656088806901ee) (w 0x149c33183db02c9 0x1d6c49e8757022e 0x17820b2c0a3019a 0x2f3c35d81170652))) (q (q (w 0x9740b742b58d4e 0x3b43bf416f8b36 0x22f40b785e1015a 0x28c0d68165056a) (w 0x65403480f7019a 0x1cc43bf852c81db 0x3dc24e885681ef 0x1d1c0518069043e)) (q (w 0x33607680cd0e62 0x190a072c15501c9 0x203c034c069019a 0x1a423087270146) (w 0x1aaa034c1b7014e 0x1fc03440a3972a 0x1d545ce826c80d3 0x21ba03fc74d0e96))))) (q (q (q (q (w 0xa7c01a81c50e06 0x28ac03484bf101a 0x12fc48f864500fe 0x1452c407f80d2) (w 0x1d6c3a7872f01e2 0xafc3da8538819b 0xffc002801d01e2 0x3ec20f830d065a)) (q (w 0x1cb42ab85cf0d06 0x218a076c52911ae 0x1e2c3c480f7838a 0x3b620e839501da) (w 0x2b1c47b818d0691 0x3b43d287a10f46 0x1524088829f006a 0x131c25f80cd0a42))) (q (q (w 0x28ea066c06900fe 0x14a446b80cd1532 0x1fe034807f097e 0x235c07f85df0f2d) (w 0x2fbc066c21f0a52 0x145c5f740ed80d2 0x1fe03f84bf01da 0xd62076c90b1525)) (q (w 0xb641fc832f05c2 0x2c241be4005800a 0x14024806501fe 0x3bc078829f006a) (w 0x2fbc25f807f00d2 0x5965f78b6d1456 0x59425f80690199 0x299448f40cd97de)))) (q (q (q (w 0x1a43de87c308a6 0x8cc0b8867282cb 0x1c14078829f006a 0x23e20b7c73f0f5e) (w 0x4c4d480bf07b6 0xe544c5417181e2 0x5c409f8a9907a2 0xd5c024811b015a)) (q (w 0x3ec1a2854f1516 0x235c2ab85630a26 0x3c20b8c71f0a52 0x5c40b74195834e) (w 0x10a4257416f93be 0x81405c80ed061a 0x213429385e10036 0x19140b7821f04ba))) (q (q (w 0x1a4294891f0a86 0x2fbc0668165098e 0x1a6a03fc07f097e 0x14a448f88d70c8a) (w 0x33403f85970f4a 0x1fe03484bf17de 0x44460e8193188d 0x3b61b08a22819b)) (q (w 0xa7c39e87350e82 0x1fc61680cd006a 0x33603485130c3a 0x311c18484cb0a71) (w 0x59c00d8111183a 0x3bc12e884d0bc2 0x187403f80cd043e 0x2fc429485430a26)))))) (q (q (q (q (q (w 0x34e06980f0819b 0x3fc18487950a71 0x17840b3801b01df 0x28ac10f825d109a) (w 0x14a42a18c2d01a6 0x2fbc0668bf100d2 0xd414f83e6819b 0x1c443da8791094e)) (q (w 0xea069c94b0eb6 0x34c3ab874b06c2 0x1a43a9807f019a 0xd220b2c0cd1296) (w 0x4c14f803515c6 0x14842a4811101e2 0xa8c2f0416f8f62 0x6e43a08a67006a))) (q (q (w 0x64e034816f02e3 0xd843c386f5058d 0x82439e41a784c6 0x6de3c487ad0e02) (w 0xc3c1ee834b1445 0x1f4c07687870b36 0xd414f81b7090e 0x3340698193034e)) (q (w 0x180c289861d00fe 0x252c03481650a52 0xa7c40e40d3819a 0x1fc3d3828f006a) (w 0x1a406985130c6e 0x3ba069c0cd1296 0x129c5b140ef8176 0x5940b7813082cb)))) (q (q (q (w 0x5bc0d38b6282df 0x1fc034813102ca 0x227421580dc8263 0x1d545ce874b08d6) (w 0x144c2f887510eb6 0x109c24f85ec81bb 0x114c55983b71472 0x1f1c3c88a810e8a)) (q (w 0x17c438887bd0f86 0x1a40b841658a26 0x224c58e89c682df 0x1f4c39f873b1532) (w 0x5c62948603090e 0xf6c10284530295 0x91c0c9c30f015a 0x121c0b8821f04ba))) (q (q (w 0x3740b2816f036e 0x180c2a181310372 0x247c322852911ae 0x1034034807f01a6) (w 0x2ae43a940dd819a 0x144c30e875b0eae 0x2404245413180d2 0x5f20b2c7bd0f86)) (q (w 0x1ee43df8c2708a6 0x1eb4380836882df 0x7e455c81718f6e 0xd4098816502de) (w 0x144c30e823d053e 0x247c32285210a92 0xf842db413180d2 0x2e7426882b11126))))) (q (q (q (q (w 0x1d6c3aa87570ea6 0x14a430187510dd2 0x114c10f8a5e82cb 0x235c3de87c30e8a) (w 0x291421d416f8a52 0x1c0439e821f04ba 0x14a42a187b90f5a 0x1c405689f682fb)) (q (w 0x1d042f780350bc2 0x20cc4b4806114ce 0xf8451c841480e3 0x20b430b89350766) (w 0xd20d3c34106b6 0x7c0d3888d1572 0x2a6444989c7059a 0x187439f873b0cc2))) (q (q (w 0x144c250891f0c8a 0x1a4294860302fa 0x9740c985e0834f 0x1c424381a7043e) (w 0x4c40b2816f02fa 0x235c30180dd0682 0x1a403f80d30a52 0x1a6c3a74071819a)) (q (w 0x33403885970f4a 0x14a448f88d70c8a 0xd22038c06901a6 0x93a03fc03500b2) (w 0xa0c25840cd8602 0x34e29488d709ce 0x247c32280dd88a6 0x1a43de84bf0f86)))) (q (q (q (w 0xd6c47341318eb6 0x187415484c309ae 0xf0c35f41658a26 0x5960b281170cf2) (w 0x14a446b828509cd 0x1f0c0c9c45302df 0x1d6c09887c702ca 0x4c603880690f7a)) (q (w 0x12c0b2c0b30655 0x2cda025c53903fe 0x263c56041a78efe 0x219c5f484c7068a) (w 0x6dc14f8684836f 0x19540aa87e883ff 0x195a123c67b0d1a 0x91c137824f9732))) (w 0xdf402c8aed009a 0x98415481ff006a 0x7fe038811104ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220454363217926),(2,8892384605701468700807),(3,136903090692231),(4,33),(6,98967590600843),(7,9187564034978701901902),(8,657604719695413264),(12,517972787932028935),(16,14161666199),(17,1008920128266493985),(18,10551893420373096783894),(19,127007485796494),(20,5756032695184392445974),(22,123709555335369),(23,1116998272919207993),(24,614090802119094960401670209566),(25,8855121781696299016225),(26,1425454),(28,118761148956823),(29,66528037625936),(30,8301899612269288038433),(31,4381495708741934918596408827347078),(32,132506252410994),(33,38219848678365628214523788023946403862),(35,1058472921126355058),(37,47522172726792192764302058757558624281),(39,827030392408090240864179445777),(43,14351922699557398528015),(46,136904298848416),(47,15503843417),(48,5030631855493097532009655514169375),(49,8486511185786645037089),(52,1117019714067316767),(54,8265006138415519318049),(55,128655813328993),(56,614085966415834492645188829215),(57,1121528810715816089),(59,2398324453952643661847),(60,34155844189827213635633184),(61,8892384605701804777670),(62,871582331471090706600543387680),(63,91280319298245551020302342),(64,1058466322848489614),(65,123709555220633),(67,954876934013198478),(69,74961665822243225328615488),(74,30226576958603994689978374),(75,279805884528870633537433624608),(77,74962034874184199735730190),(78,127008694198414),(79,136902889373865),(80,127243685743014316140281890),(81,1013423728497991744),(82,55315034689386229911437448),(83,9150643533478849101855),(84,72542633438249964670287902),(85,129208120254671),(87,7626485626316221676839692598386764),(88,127008760782983),(91,127007485771918),(95,1992401495543645356038),(101,1058472916696588402),(102,264950301936541008490391658514),(103,12885172255),(104,123707944271896),(105,1630366294208167995),(106,5050914272654085524929914320920600),(107,614090802119094960408179769374),(108,113811198754951),(109,30226724577600827782922274),(110,1630366294208208955),(111,10201333784),(112,15503917263),(113,129208119517298),(114,123705595404402),(115,87418087071783),(116,369),(117,34155991763780352531103776),(118,13577348635934461796431),(119,8043046158754231083031),(120,1035928528602734689),(121,66526359511065),(122,8486475147094693044374),(123,517972787932389423),(124,136904701649103),(129,405355854582398982),(130,113809185431598),(131,136904701501644),(132,136905372786895),(134,1841990941372784663),(135,481935193209790511),(137,1121523315305275545),(138,16712081608),(139,508942495779119121),(141,1288047087694561294),(142,6899902037667009937523),(143,1053962173465305238),(144,8671010159969080557682),(147,864778000075456545),(148,436892596711972881),(149,594278926303804283153109483534),(150,71032915284528595691814966),(151,3800479665538338209810),(152,614076294787619409151870107679),(153,711652313672458273),(154,279804674422274725315143262222),(155,123709554925721),(156,614090802119094952709451423792),(159,119309226369078),(161,265743168031678489),(162,10067058759),(164,123709554942097),(165,7505377983706775189520537713655858),(173,14698479755),(174,8301904116411758010391),(175,123708951240849),(176,1121528812863414350),(177,569514684466311547505743290383),(178,3689614545813703434263),(183,7718322235),(184,747786514374778815353394167855),(185,98416089710726),(186,124804368777350),(187,26374602786),(188,279804675603069035505791672354),(189,95117554827398),(190,4868347812305061599175295669592096),(191,136905372663886),(192,15100805273),(194,9150666053125447975027),(199,127007553347789),(200,1324087980348203014),(201,63229100089403),(202,8486434619644103827553),(203,1121523315976298665),(204,105563720744993),(205,8892371075658583056529),(206,136904701190279),(207,129208119640178),(208,127008761045127),(210,5030631855191235327246594361122848),(211,767590832042617238132737105951),(212,15101075613),(213,6125550174724662433780809840582690),(214,1745010),(215,202325776801840),(216,1085481322938507406),(217,55009039670789640770813983),(218,747786514375157185341655736334),(219,1085491217737916447),(220,614090803521155609590000640032),(221,1121523315305447608),(222,9150598476041427230777),(223,2028481148239134683177392764354591),(224,4746653355892999837050313785360439),(227,1751930493898842135),(228,1002817873374779577945752330262),(231,13872496541113814548536),(232,1121525515335434297),(234,1121528813870252205),(240,14228717645),(245,8855446074959027961910),(246,16617317566374689056132723329823137815),(248,960673812940915499691307376719),(249,16949624535606124955602605065390669838),(255,337600154873627170516322807866040661573663),(257,9187564030580252598417),(258,4746383463504526401792493467656224),(259,16711745709),(260,247611886540355916105133588511),(261,1121502421430042769),(262,123615579906890551083130902),(263,1085494517749325969),(265,35737886392352),(266,8855477611153214087283),(267,65894057876106442438860822),(268,7083910055710064762911),(270,450392402021474310),(273,1666395090622832659),(274,2140065534970014351366),(275,62676055515142),(276,14160912434),(277,124257364500594),(278,62129386946608),(279,124258908258418),(280,72844274430684240670031904),(281,30225543778783187941187601),(282,8356649896469834682729152039370784),(283,9150666053128802877545),(284,616566985905080858782836637848),(285,117279012911869340834086950),(288,72544182757539843632652302),(294,9187523510829668040878),(295,123705528360976),(296,1080993115266154608),(297,30226724577600827246051362),(298,702645114417717281),(299,508942495779250208),(305,36574175444396339576037408),(306,16712081601),(307,827016490425814930981164548110),(308,2028481147634191950832189986496518),(310,1630361895557619791),(311,123709018054809),(313,3763342978062366162950),(314,3689560502618174930959),(317,123709554942109),(318,118761349914771),(319,1121528264047124633),(324,54978467217414),(326,2332729662021641504678177730084870),(333,222653386473478),(341,224852409729030),(343,3689767698990916796488),(345,93695994064037129300090902),(347,708157922834867706985820971030),(348,10551785325735635435527),(349,1747451636638908488),(350,1837523629186318408),(351,213857293451270),(353,1504253408134668358),(355,279804674422328775657631514655),(360,1468216364308684806),(361,1468229558448218118),(364,1085481323139809415),(366,13490135175),(369,3689614548562683879439),(370,1824007879146070022),(371,1013430327245922507),(373,2332742054721878788405404268511246),(376,11142914320168420458531),(377,105563787100214),(379,337597330142431757359596737468186002448407),(382,222108462825515),(383,1842004685469507590),(384,463925740354986002),(385,54977863237638),(386,14942074387581001416719),(387,13356465085309967097903),(388,1751932692922097670),(389,27203745788120274705727503),(392,129207717535897),(393,34155991687204313848209440),(395,1486246157188956235),(397,1657386791789404177),(398,1824007880823816198),(402,1072086298937728802744458010638),(405,450392400612024326),(409,299615948062362642307487154210),(410,436892599731879950),(412,36271464338120168576712728),(413,1080984316354281584),(417,55497297305169081365154438718316363807),(418,1794261),(419,20106601917395091232701859726891409414),(420,91277588995457463219240966),(422,123314123386406114666217497),(423,8523413689381267292294),(424,1072086299564918101250582765585),(425,202317723639856),(430,560846487607681651636061303842871993188384),(437,4169428061659701960721),(439,5050891984896494409902851449733174),(440,8265118726203019632697),(441,1058470171944542378),(442,4685796223563058870448514441199730),(443,8523377660582100615283),(444,1121523864255914168),(446,32438814629902),(448,6125867114276492340011549262594062),(449,123709286916241),(450,8892253978219376681096),(451,8855364976076176875535),(452,11437499269896189689875),(453,1085494517279621265),(454,117108256948247),(455,72846340929954487597588656),(457,450406147326279714),(459,886401642377635721902182293551),(460,1080969474289303585),(461,1522266157712302098),(462,11142189240628413808657),(464,517972787999858726),(465,8633940996796946661425),(466,91277699860570041028329486),(467,8080493635292260876342),(468,14698569842),(470,14161174642),(471,14698045554),(472,65894426869586396751994995),(474,127008761110663),(476,554659404142569019890360123423),(477,5030631850959625915637973905571870),(479,8855274924974552252467),(480,3204900521145245383452451831808030),(481,15100780689),(482,9187564043223227007144),(484,2292159902539861837939239400243231),(485,5829855740962542116894),(486,450409992798068742),(490,450639494108667310295430193177),(492,74962256293718157952106630),(500,36573695829055371668422690),(501,1349331213576606419231832020547063060069867543),(503,2914833287466285522969),(504,4564002723181297032928555589623839),(510,136905372737696),(511,12322780866295170981919),(512,508960090112991264),(513,58337459918857551714050062),(514,136902486466710),(516,75264192600716640590872729),(517,1117015867454496920),(519,179772432990214),(521,198464130662406),(522,30226244894692669781499910),(525,136904298930380),(528,9150296712870456139806),(530,4868253726445072753681155605389326),(532,6643924998),(533,12987052816778052313120),(534,166029410197518),(535,30225543832838479641067551),(536,118761148637319),(537,2039922),(539,9150620988537374965814),(541,767553655654936990042380681250),(542,3925095868224296973498571551654234572789637143),(543,337591016228111690787915248042127814549527),(544,504460889471721506),(545,36225154531302033743541614988392398879),(546,16174874738),(550,1013389634442616855),(551,132506251575345),(554,453120210222557928736147374111),(555,117581244339748101895807014),(556,129208119345175),(557,129208120270962),(558,15705358563),(559,15436898419),(560,15705333875),(566,292764765259038737),(571,67707889620189953755709471),(574,936862535235395729),(575,16712081625),(577,986403774296506410),(580,279804674938864631319263182879),(582,1117025212162031731),(583,8523413689378851078278),(584,108816532174566936611143718),(586,450390201588768791),(591,123615579906902096089448479),(593,136353670398067),(594,123709554942105),(596,10551830369978246414353),(597,594273485399174246638800863263),(603,55312045888936696277622801),(608,7464753747913861870062463093432397),(613,1657386792058101839),(614,1085493969134747762),(617,202317723664464),(618,202317723664432),(619,202317723467824),(620,1657386792259289136),(621,842271545871089778),(622,70730646814484067783237687),(623,911181903773496907051444265040),(625,950359589014364275),(628,15235178610),(630,15235440754),(631,8301962600533207539734),(632,950360688727212182),(633,206716306915384),(635,206716307046488),(636,16711852146),(637,206716307046456),(638,17594266599438),(639,19647110820264355939139598),(643,53332488683552),(645,1040448076048302222),(646,30790016974870),(647,981903480251269235),(649,413),(650,127007485796367),(651,120404241244215),(652,12323411391685291794446),(653,1666395090622832695),(655,8634085138376321482785),(656,432),(657,8120893496),(658,113652309244505347708354632),(659,66526359593016),(660,420),(661,1896081970556313655),(664,68462706006797076615730139077420531744),(666,416),(667,11142297321521979711530),(668,26039058466),(669,4206308040657774854162),(672,27448344610),(673,3449143),(674,747788326878469900157426458666),(675,53332488618016),(676,3547439),(678,3186959),(679,132505379938511),(680,3186967),(683,428),(685,3383583),(687,424),(689,3514655),(690,864778000343957537),(691,132505379938449),(693,11806425149669892284448),(695,27112800290),(696,14698078355),(701,1008911880251703329),(702,463901001343385614),(705,1121528812863414441),(707,34155991687194967395319822),(711,96718234826095207838384153),(712,96718529974000387191210001),(713,3383607),(715,8634112177563386011744),(716,1121523315439640691),(717,9150512907648506642489),(718,3547447),(720,15100985398),(727,3547457),(728,3187015),(730,13826089131),(737,136904298438801),(739,711649014735487006),(742,8855419053355559501905),(743,3514703),(745,3187027),(749,3204903001861654426473624013897758),(750,13355960682153647759407),(752,292766415130648598),(753,65287528696793287098974222),(756,13652112894447615426644),(757,3506368),(759,1080944184179867760),(763,15638012054),(769,3449191),(770,70730646814507710705713182),(773,199026302345314),(776,1121516167875862643),(778,3481963),(779,53332220182560),(783,1008912430208385054),(785,544997684231667760),(786,972894081637777558),(787,1657386790581444625),(789,8486511180284925698087),(790,8633913996085943459883),(791,517972787932479526),(792,136905372278937),(793,1121528813870317737),(796,120410617798861),(797,12986944725439260139551),(801,1794162),(802,3416427),(804,16711778504),(806,26391433527334),(807,8855220860884946976800),(808,463901001410535438),(809,1121528813870399654),(814,13873608934620492783681),(827,12281446446),(831,124259512238194),(833,355810211233259542),(845,111838994743414111869878331),(849,98968060395688),(850,66527433523256),(854,12214599734),(880,927854235261141070),(881,113808983597127),(883,819735405792378934),(885,837749804301860922),(889,136905372606609),(891,927821796849270862),(893,981864992377716826),(895,1058472916629209118),(901,14698520715),(902,481935193277063238),(903,7718191154),(907,1121523315305160857),(908,74961665669069155716038686),(913,1121523315305357481),(914,113648177709826069248819256),(915,9150666051479267827827),(916,1531950),(918,203417369329699),(950,136905305284761),(959,1013393482733314071),(974,7600761145750876053526),(980,70730646814484068185931814),(989,981898528287678579),(992,13577344132334766915618),(994,96723215973969593341706272),(996,594269252609454745176567570470),(999,16175079641),(1002,8634112159971199967296),(1003,123708950945937),(1004,12986944727088460570656),(1005,8634116677870720508108),(1007,1035947773545725983),(1010,9150621011627119288416),(1011,9150621011629736509529),(1012,132506252337312),(1013,1058459725644046478),(1014,58830449360938),(1015,3449209),(1017,16711950543),(1018,544997684231733304),(1019,119860928594035),(1020,14564294809),(1026,87971601784974),(1028,113648177664750485657550878),(1029,792356587177400500631468638240),(1030,1053962166686146591),(1032,131953677172766),(1033,8855148803293056737310),(1034,1085494518353657970),(1035,3481959),(1039,66528037625944),(1041,93693817303194937204064271),(1044,117108257243250),(1045,1085484072322023622),(1046,116562259992721),(1049,14698537099),(1050,3547423),(1051,1008926173902405691),(1052,8855364983771751915550),(1053,1044962121640100023),(1054,112163474841735),(1055,1657386790648553519),(1056,123709085573234),(1057,11142315338119512449038),(1058,747786512751789650465547075598),(1059,1008911880251637793),(1061,109412029908202684592807978),(1062,11437526296992653131814),(1063,72543851184603352083382416),(1064,9150404799259365212192),(1065,10551974489564368805902),(1067,15101288608),(1068,136904768422041),(1069,10670751777),(1070,3514721),(1071,3481935),(1072,123708950962329),(1073,63229100089386),(1074,12987016787981637378080),(1075,132506251927705),(1076,864771402066083904),(1077,1008886590141939808),(1078,127007553347786),(1081,503677388429974213412066381604505143140386),(1082,14698537165),(1085,3481903),(1088,70730646787462470421659686),(1089,8301989711202151415872),(1091,896339319089276680707082936350),(1093,9150593972441799458873),(1096,34155733468823776454246414),(1097,108203325485551235583762470),(1098,1121528813467664568),(1099,114363102470286),(1100,113812741693455),(1101,7261682063565781206096727329161263),(1102,72543814246066556087255072),(1108,8892231463520580206646),(1109,13208413754460270542886),(1111,1040445877024710791),(1113,569514684835354546158457708586),(1114,8633787858466026315806),(1116,986402131606364295),(1117,12214255649),(1118,123707273224246),(1120,127008089776263),(1123,837769593899892767),(1126,3481969),(1127,123708951240861),(1128,837769596853174326),(1129,1121523315976560841),(1131,3449203),(1132,7674777888649368551563),(1133,8486484158686758821927),(1135,5050894460773731803735194545209366),(1141,1666395091227172914),(1142,747788327911460495553596801038),(1144,3416435),(1145,127007821758663),(1146,6125901788082387373775800200724527),(1147,11142315338119445266446),(1148,1020135437826175646525613670425),(1149,9150639008432972570679),(1150,129207784546474),(1151,1116976274834137143),(1154,927828394320977935),(1155,106114214731921),(1160,1058466322848465038),(1161,8855473083357954695207),(1163,129204830994486),(1165,8634058098081557733406),(1167,3408064),(1169,8523413684433464967302),(1170,7084369466306188484638),(1176,113812742258830),(1177,10738712606),(1178,544988887400448032),(1180,12322934001327489499150),(1181,1657386792259428431),(1182,9150449853955188408377),(1183,7600923336362504347663),(1185,837768498281513018),(1186,810742502202261534),(1187,12987016787981636993041),(1188,1080943079768596527),(1189,15772377295),(1190,15101141152),(1192,15101272268),(1195,864790096045736000),(1198,136903694032953),(1199,123709018071197),(1202,20066369570),(1203,8043645166094993940544),(1204,1794195),(1209,100957333674368742474727496),(1211,15772377293),(1214,6715263390866586460175),(1219,136904298872982),(1220,11142342363015744405542),(1222,1121528813870227632),(1224,708167596529302768272017711126),(1226,7785453852792479875210),(1227,127007687565462),(1228,16712032473),(1230,1657391190909968432),(1231,508960090113040416),(1237,827014676003959742973000204302),(1238,75264192600716640591093934),(1239,436899747295928345),(1240,114363102478471),(1242,1035946675645563080),(1243,9150566928848098377817),(1245,16711950544),(1246,15772319944),(1251,13208413754460270772294),(1253,62266764043590907841478678),(1254,1121523315976364201),(1259,819742553489719320),(1260,74960116147105199498666038),(1261,116562125267079),(1263,1794123),(1265,544971292731113504),(1267,123709018054801),(1268,123708816728209),(1269,544988887132012576),(1270,203423812051042),(1271,8523413692131724148910),(1273,127008761307302),(1274,9187564043226314375342),(1278,8043600130098720235574),(1282,14094033031),(1286,819754099772031030),(1288,15772377227),(1290,118760544657561),(1294,136904701657289),(1297,1657391190909968464),(1298,16174973128),(1299,1080969473349263407),(1301,981886985562406943),(1303,127008090169494),(1306,132506655146185),(1308,1630361895557636173),(1309,203424348921954),(1310,1666452266368720999),(1313,127008089751687),(1314,4464621008333423632416),(1315,8043600154838469697559),(1317,123158188507169),(1319,16175079584),(1320,9150449851754554531870),(1322,203423812050994),(1331,9150666030035837517881),(1333,203424348921906),(1334,7637771781922016583734),(1335,136904701452438),(1337,1121528814004502732),(1338,16711885004),(1339,1630361894282436650),(1341,136903761952921),(1342,54979474079787),(1343,869294794446463030),(1345,16712032456),(1347,1121523315305275561),(1348,136904298832075),(1354,1121515068565610700),(1355,7084198304778652606528),(1356,8634112154473641828406),(1357,1302574),(1358,136903896195272),(1363,8634116677870720508102),(1365,11437499272096421175334),(1366,99516541018265),(1367,15100805209),(1368,136904298463385),(1369,12987016787981905813536),(1373,8892141388778314014750),(1376,132506252411092),(1378,1121528809910419486),(1379,8265069173412978876431),(1380,229255355842602),(1382,8634058060696819982379),(1383,1072086905319131526619818442786),(1384,1630361895557357615),(1385,127008760971369),(1393,8855364983772758269967),(1394,1013416029836263454),(1395,1049465171511754958),(1399,10552181678238582693913),(1400,12281397278),(1401,8855364996965891448886),(1404,7600878300365559554063),(1407,1777873),(1409,12953297041),(1416,869283249372930078),(1417,1765440743830511622),(1419,1058470170803470504),(1424,124806650757288),(1428,127558852329607),(1429,106113475756062),(1432,8855365002463449587776),(1433,8855148803289835233310),(1434,1040418382992457758),(1435,11437499272096421175318),(1436,8855274878243026100282),(1437,1053941280395296874),(1438,98967590625448),(1439,927840490828922958),(1440,8486430115490425069607),(1443,75264524642109965081100456),(1444,1008905284121591904),(1446,981871590654828574),(1447,1581102),(1449,9150296712868308394014),(1451,1035926881885814886),(1454,199025228603434),(1456,9150620988537844391975),(1457,1499182),(1458,12322906976431257542670),(1460,12323321301549594304543),(1462,1008926169741352991),(1463,9150620967646654177296),(1464,23878056036510077672480790),(1465,1121528813467541680),(1466,1072128616654514500039738646542),(1469,91284894117785883143168038),(1470,747746615026361894596247896098),(1477,123709756547229),(1480,123709555376335),(1482,123708950945945),(1484,15100747921),(1485,1693419987928932408),(1486,8634112156672665083962),(1487,1085495067438227601),(1488,767614100285683728870908674079),(1491,15054209559238154174514),(1492,111829881542927794162778146),(1494,132506251944081),(1495,132506251927697),(1497,15100797085),(1498,14508844018487257410486286),(1499,10537345169),(1500,936862535235256395),(1503,15100780697),(1504,1630423468812492847),(1505,91277847448039477437923375),(1506,13355924644558925160495),(1507,12322785372643577421855),(1508,136904298848460),(1512,1085494517682217105),(1519,1121528812259319953),(1520,1040451924338589843),(1522,7600923328665922953231),(1523,109416420787264120301248559),(1524,119859250954271),(1525,981890284366577728),(1527,1523770),(1528,1008926175781453855),(1530,1121528813870317752),(1536,16107659376),(1537,12482994207),(1539,10671595665),(1541,1080962878159519856),(1546,981890284365807647),(1548,108203104088588605979025455),(1550,981897980947972174),(1552,9150639005135377129515),(1556,7600896314764337471503),(1561,837753099681783832),(1564,1085462078800461854),(1565,9150638968851158327395),(1569,9150512885652569923662),(1570,1080983764853022751),(1571,1080983769819512863),(1575,6862837345655286128655),(1576,869295894763380881),(1581,1040455772897853591),(1585,106113409384593),(1587,1058470170803527819),(1588,1035947767908229151),(1593,16174874805),(1595,109416420733248415314960431),(1600,91277847339953085911261201),(1602,120411020255379),(1609,16712024291),(1611,1085496167688134794),(1617,74958713771164452752982032),(1621,123709286514833),(1622,131952066560054),(1623,123709554925713),(1625,15101263905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8435a804b0cf5 0x91c14f88bc848f 0x155c2b184cf034e 0x75c10985290a86) (w 0x177433841b7836e 0x7dc5f38baf0ce6 0x7fc10981b7006a 0x191425f813100e2)) (q (w 0x6de5f78069123e 0x1c940ffc2a91339 0x1d5c28986370c3a 0x1a43a98131036e) (w 0x1a640ff8694848f 0xc4409b428584c2 0x1aea147c6b7026f 0xa14147813703fe))) (q (q (w 0xa161e18670826f 0xa3e3dc86b7022e 0x1aec353856b16c5 0x12e4a4804a8547) (w 0x32bc38487b10d32 0xa8c29383db1736 0x18dc2d281a7051e 0x150c2ab85630a26)) (q (w 0x93a147c2130a52 0x149a127c6bb022e 0xa3c1278151155e 0x4c4289861d026e) (w 0x91c0388069036e 0x1a644ce8694826f 0x15d41198190851f 0x5dc4e3801f0cae)))) (q (q (q (w 0x1ad422988931732 0x1aec35b86b90d42 0xa3c12e85290c06 0x144c30e82610552) (w 0x311c24384d88323 0x9bc42b835b18d2 0xaa4147819102a2 0x646289861d04c2)) (q (w 0x5dc237801f1625 0x121c2b5889308a6 0x1adc35c86a10d6a 0xf0c025401f8d76) (w 0x12e38487b10d32 0x12c08b8b9b0509 0x18dc2d281a7003e 0x150c2ab85630a26))) (q (q (w 0x64410985290c06 0xf6c3fa8c46803f 0x54442b844918d2 0x4dc0c8801f049e) (w 0x6dc0988071048e 0x107c60a401f80d2 0x1da40c987668097 0x12fc03480718e8e)) (q (w 0x252c60a4131803e 0x1d8c076875f026f 0x18743b3876f0ed6 0x7c03481310a26) (w 0x279c54b875e81db 0x305402586ab0646 0x1dac24384d306b6 0x144c30e87670ede))))) (q (q (q (q (w 0x7c07680690262 0x7e034801f00e2 0x12e1b083431565 0x3c414f801300fd) (w 0xcd415d407f8a92 0x149c08c81c707ba 0x1fc515825d0bc2 0x14843ca86f90856)) (q (w 0x1fe07f85130be2 0x1411980650cd5 0x1be414f80f1006a 0x1782002c79f0f2a) (w 0x3fc37c825d01de 0x1fc0028c1c81db 0x3b45158111097e 0x782002c0ff0f3e))) (q (q (w 0x32415d882905ba 0x207c1ee83e1136e 0x4c18480050f36 0x28ac3ca86f901e2) (w 0x3fc3cf879701da 0x4e0aa8caa800b 0x6b400984b70cd5 0x3b4515800517e2)) (q (w 0x3fc3cf86f90f2a 0x7c0348be917de 0x7e00f8642800b 0x225c1654005800a) (w 0xb54512407f905a 0xe3a03dc1ad00f6 0x131c1eb82cb0bee 0x9740fa852707b6)))) (q (q (q (w 0x149a064c43513c6 0x113433a40ed87b6 0xd2098c7410f4e 0xb64512417781b2) (w 0x5ce1178173035a 0x143427e80930615 0x69e3fc86248323 0x1600f80051829)) (q (w 0x136200fc3371445 0xf6c1ad87f5055a 0x121c09284490896 0x160678004836f) (w 0x11840028a1d0229 0x140c1e240cf897e 0x1bcc0ea820f03c3 0x83e219800483ab))) (q (q (w 0x1c3433440cf819e 0x13640fe83a30cd6 0xc920fec5130c3a 0x3072123c549085a) (w 0x33c0888c4706c2 0xf243cd424f97e2 0x98660186f90f2a 0xf8c1ef80db01d5)) (q (w 0x1bd4346809703f2 0x9843c187870f1a 0x15ac62340978226 0x30745e385d10b5e) (w 0x964280850f059a 0x44404b84850a3a 0x25e14f803517e2 0x17d4466883f188d)))))) (q (q (q (q (q (w 0xd45f883db0c76 0x227204bc097053e 0x1d44374874d037e 0x1be43ca820881b7) (w 0x132a075ca2b01fe 0x3ac06d40e981d2 0x33c002824f012e 0x25c1dc8111183a)) (q (w 0x25e00280cf049e 0x1e0a067cb390e95 0x36e37c87950886 0x44e00280970865) (w 0xffa02ac0550571 0x191413641bf859e 0x1d2c5ce8755123e 0x10cc25f80ff049f))) (q (q (w 0x1e62130c0050226 0x1e5c3a684bf01ba 0x984089891f0c8a 0x2d8a130c0050866) (w 0x98407f826f8956 0x1e0c22a879a850b 0x98414286f90f2a 0x1d5c025889c84c3)) (q (w 0x1d44374874d0e96 0x155c2e785130be2 0x3fc0758782850b 0x3ae13084bf050a) (w 0x3fc127c24f0e99 0x984089824f01b6 0x2fc4002843301d6 0x3ae18f8a7481b7)))) (q (q (q (w 0x27d2089c1a31651 0x20ea0d1c41d078e 0x2f1c31d82cd07b6 0x11e2127c5d10bf6) (w 0xa7c25f84610346 0x68e00280db0926 0x942130c47f02fd 0x131459042518a06)) (q (w 0x942142c49b0a06 0x9461b08999150e 0x2b453789770595 0x93c1cf8835004a) (w 0xa7c01a8251083a 0x1072012c00501b6 0x131458b800d132a 0x126c14285030986))) (q (q (w 0x1406d80250932 0xed40ad85ee801b 0x1264230836112d2 0x1c2c2f74025800a) (w 0x61c62d84f0849f 0x7e4189858704b2 0xa7c01a83b5049e 0x36c1d580050c92)) (q (w 0x121424c8025083a 0x36c14f803500b2 0x140d1800d08c2 0x9461fb89ac804b) (w 0x107423c83c70499 0xa7c0068461004a 0x360d1800501b6 0x1314012c503167d))))) (q (q (q (q (w 0x3ac20f424d8936 0x284437b40eb990a 0x3ae126811301d6 0x93632485030dc1) (w 0x942142c461139a 0x118414f82850932 0x36c002800d01d6 0x2e74305400d841e)) (q (w 0x1914075c4bf0eaa 0xb042134251923e 0xf6c2f6832b135e 0x741eb82ab017e) (w 0x107c18683ff059a 0x152407d80ad085a 0x148434183350b9e 0x94411e840d0aae))) (q (q (w 0x36c14f803500b2 0x59434c4251801a 0x10b41be81f90f62 0xd413f80590d06) (w 0x142908549053e 0x946006825104de 0x1e2425f8a3d0f15 0x36c29488d704df)) (q (w 0xa7c163803484ff 0x1e343a586f50f0e 0x235c51d427f84fe 0x94413f42858a52) (w 0x21aa006c20f001a 0x44c20e83ab1422 0x7e41238629035e 0x44e14f80350f42)))) (q (q (q (w 0x1e940e281651769 0x2b1c0fc86910226 0x44414f80350eda 0x68c3d387a10dfa) (w 0x343a780db000a 0x59622a87a68227 0x12fc3d285970d35 0x59429488d70e9e)) (q (w 0x1e8406d891f0c8a 0x343c281130dfa 0x1922006c0050866 0x194c51a81e9131a) (w 0x44e15284bf08c2 0xb2a0b2c0050222 0x131c28085670406 0x19bc32d82088347))) (q (q (w 0x68c13081290cc2 0xb3423f83d68347 0x2b420f830d07fe 0x9bc2ab85cf0d06) (w 0x235c07581a3006a 0x37439f40eb8a52 0x118c27341a38e7a 0x247c32280ea83d3)) (q (w 0x1406d800d02ca 0x5960e3823a81d7 0x80e289861d06b9 0x2b40c3839511bd) (w 0xb6c5378481079e 0x25dc324420f8932 0x8ee2288461041e 0x107c1d583210dd5))))))) (q (q (q (q (q (q (w 0x68450e8649083a 0xf6c25580350476 0x3ac006872f113a 0x192211dc00501b6) (w 0x2c82128c4c3143a 0x13142b88175033a 0x140c230812d1422 0x81c506412d827e)) (q (w 0x140c0968197143a 0x1b943a08489006a 0x4b600287350e76 0x93a0cec45109cd) (w 0xe6c396420792d2 0x17b424f85d30002 0x2acc1db84270bce 0x19241988207133e))) (q (q (w 0x17c420681a1143a 0x235c10f819d0a26 0x277c0f940018a52 0xd402c80fb085a) (w 0x14842a484670002 0x65c50e824c8003 0x1bd43c682c7006a 0x87c0ce80010f0e)) (q (w 0x8ec29488d7025a 0x1406d80eb001a 0x24ec23485e88003 0xabc2a082c30bb2) (w 0x103426182cb05d2 0x235c2ab85cf0c3a 0x1b9439d873d0a52 0x17c43a08ab30a02)))) (q (q (q (w 0x27b44da412d8a26 0xce4086820c833b 0x28e40ce82e9057a 0xedc096873f1532) (w 0x4fc0f587411566 0x1cd439d872f0dca 0x235c28985f10a12 0x2d40c8410d8a52)) (q (w 0x27c12c82790d0e 0x103426284c31286 0x4b600285030dd2 0x28e40ce82e9055d) (w 0xedc0968755173a 0x22743ab83db1566 0x17c420687510e96 0x43429488d70a26))) (q (q (w 0x3ac000891f0c8a 0x4b600280db001a 0x8220c8c7b10411 0x352074c19101d2) (w 0x2aac238825b090a 0x150c0b3816d0e02 0x1a320c8c5290c06 0x27c12c82790286)) (q (w 0x13144bb8503167e 0x27c475878a813f 0x87c0c880e90f12 0x235c075810d025a) (w 0x36c48f86450a52 0x60028001001a 0x26445a740e98866 0x1122075c5570ac6))))) (q (q (q (q (w 0x59c139410d82ba 0x2d3a096c24b01f6 0x436086814389de 0x4341fa877f0285) (w 0x1e72086c2930b42 0x1a0c5a741439716 0x2fa4581866a82bb 0x44441b812901fe)) (q (w 0x6760868111183a 0x1ba43a682f70e95 0x43414980eb033a 0x2da401a419d8866) (w 0x17341fd829507ae 0xa4c07f8793148e 0x99405685570b9e 0x43408880eb183a))) (q (q (w 0xfc04c87f681d7 0x9dc39183d31486 0x7b434383db14de 0x1d2c0ae80ad016a) (w 0x1d44374874f0e9a 0xfe0ce810d01d6 0x3ec37c80170519 0x13f407f89910496)) (q (w 0x14a42a185570ac6 0x224429240eb843e 0x183c15e82d307ba 0x16419a82ff0b8a) (w 0x1e0c2158295006a 0x1e7c37c87950f26 0x119c07580bb01fe 0x144c31b85f1021a)))) (q (q (q (w 0xd1a075c03f033a 0x1d2c21587d900aa 0x1ba43ad874f0e9a 0x158c01f80eb0ea2) (w 0x43428985570be2 0x29aa01fc2931456 0x14a446b874f043e 0x109a02ac03f021a)) (q (w 0x8044cf8ab3076e 0x16240f983171086 0xbfc18485c90bda 0x2d3c02c842d066a) (w 0x148409485f10a92 0x103423382a70a26 0xffa075c0bb0172 0x22720cec2cd13be))) (q (q (w 0xf5c1ed87f9098e 0x173c14a8035033a 0x1a1c056810d0aae 0x2d401f805501d6) (w 0xf5c1cf88f280ab 0x572075c7f907a6 0x2ab4251405580aa 0x1a343578345029e)) (q (w 0x57602a803f016a 0x57427e82e30495 0x1bd410f85290a86 0x190c02a87870e96) (w 0x29541e9403f807e 0x4b20f5c3fb02bb 0x7ac346412d843e 0x1d2c10f80ad016a)))))) (q (q (q (q (q (w 0x54c105802483d7 0x5c096890518a2 0x2cdc12586af04b2 0x1d2c10f81eb09fa) (w 0x14a42a188d700aa 0x5e01f84670222 0x5e00b8433007d 0x4a43308b030d4d)) (q (w 0x43439c82930e6a 0x1d200bc0170526 0x2645f4829518c6 0x4441bb87bb0016) (w 0x5c05680b7132e 0x960ba848e8017 0x94058894b08c1 0x2dc005883317c2))) (q (q (w 0xd5a005c017015a 0xb7c04e83db08ee 0xfe27e804901c2 0x1c9a02ac00b002e) (w 0xd5c336846106fe 0x1240268911013a 0x185a03ac4fd05be 0x1d404cc4fd1132)) (q (w 0xb7c1ed8295006a 0x26203ac01701c2 0x1d402a409d85be 0x30cc52340558016) (w 0xfc05a80e107f6 0x1d602a80170526 0x43607083ed0a15 0x1244a5846111a6)))) (q (q (q (w 0x15403a800b09fa 0x4fc070400b802e 0x5c149800b00ab 0x1d614988c70017) (w 0xd2096c00b0c85 0x1bec06c80b1060e 0xeb4186804501fe 0x2dc4cb806f10da)) (q (w 0x1914056845906b6 0x2c29a809d0c2e 0x5c07083db025a 0x37c1fa8b6c81b3) (w 0x36401f80e1016a 0xfe00b812d00ea 0x185c22c835b154d 0x3841ed82df013a))) (q (q (w 0x2e09680170016 0x2c3a788cf17d1 0x2e00b812d007e 0x9200bc0ff148d) (w 0x2a012c0c1018e 0x25341c8400b8012 0x1bc3d2403f8896 0x191401a8bc100df)) (q (w 0xa4c51580758a6a 0x306029821c813b 0x62c2be87951742 0x150c0e287df01fe) (w 0x27429085490a52 0x1d401a806f0016 0x7c2a3406f852a 0x2d04125401f86ce))))) (q (q (q (q (w 0x10a427340758d06 0x1d405d88d701f6 0x150c10f806f1296 0x2c14a80350a52) (w 0x56420140758526 0x19ac08c8a4704b2 0x236c1b5824b1556 0xa4c07f87df188e)) (q (w 0x2c2948543006a 0x1d614a8075043e 0x27607f86f901dd 0x27427e80c10495) (w 0xa4c07f88db0f2a 0x190c00585290a86 0x1d614a803500ea 0x252c39a8af90a31))) (q (q (w 0x27601a81111456 0x272060c3e10801 0xa4c3a085570b9e 0x1bc14980750e72) (w 0x1ba03ac009052a 0xb42037c075097e 0x1d605d80b9081e 0x92c02982210511)) (q (w 0x276294854309fa 0x2d4343827710b1 0x12143ad8863013a 0x1d543a8889b1126) (w 0x1cbc0c585290c06 0x31e00587530526 0x1a1c0ac810b17d1 0x1d4c1b58663016a)))) (q (q (q (w 0x2c149872f0c86 0xa5401a806f018e 0x89a06cc06f0eae 0x13f406fc24b00a6) (w 0x62c06380d901df 0x1cbc3a98295006a 0x2c14985290a86 0x31e004806f0eae)) (q (w 0xcf423982cd1055 0x47c27082cb090a 0x10cc21f40d98a9e 0x190c3a686e90e96) (w 0x84462781b48217 0xa4c290854903ea 0x20a406c411f8016 0x2d408586870c86))) (q (q (w 0x14a4301874f015a 0x1d4c149872f0316 0x1bc063811f0016 0x1cbc3a9818b01de) (w 0xa4c03785290a86 0x1d206ccb4f0016 0xa4c39786e90682 0xbac21c8b6481df)) (q (w 0x3bc3a58c2903da 0x1d3c37487510222 0xbbc2ab85cf0eaa 0x1d4c397818b1102) (w 0xa4c29486031136 0x40c037800b01b2 0x1cbc05c80bb0dd2 0x3be5a7829300de)))))))) (q (q (q (q (q (q (q (w 0x1342428b9f0cc5 0x444149889b1852 0x3bc27e8b4f0016 0x1bc294860301b2) (w 0x37a063c009018e 0x37e5a780d98316 0x15f43a682e505f9 0xa5401a81190c86)) (q (w 0x2c3a986e90176 0x12b403782930e5e 0x150c06f40ef818e 0x2c3a9852909fa) (w 0x3bc149806f0e5e 0xa6c17e40df8012 0x2e405d81190afa 0x12b43a986e901df))) (q (q (w 0xa4c397800b018e 0x7a081cb4f00de 0xc5a00fc5130c3a 0x4640258939066a) (w 0x155c2e785130be2 0x241c55689428097 0x1fa085cc5102a6 0x1a1c12f875b0a02)) (q (w 0x9243f582590216 0xa5401a818b0086 0x1d4c088894b17d2 0x150c06f80c70e5e) (w 0x40c27e80490a52 0x2e005829300de 0x13f40058c29169d 0x2403781110206)))) (q (q (q (w 0x1fe401c81a68017 0x6b401cc2cb05aa 0x36408d40438986 0x20a037c8350b3a) (w 0x20e005877f07ea 0xa2063c8cf0015 0x1a9a014c00b02be 0x31c14980290106)) (q (w 0xa60048295006a 0xd400580830285 0x2c2d08029052a 0x2a041c0090526) (w 0x6043bf40c78786 0x2c0ab8293117a 0x85c15b8c1c8017 0x20c08880c70016))) (q (q (w 0x242ab85630052 0x15ba005c08317d2 0x2c4994029863a 0x31e02f85068107) (w 0x135a041c2970105 0x187440986db1666 0x104438740d98a26 0x1b9439d802881bf)) (q (w 0x1b6a014c73d031a 0xeac13e4103897e 0x42c50885c68217 0x47e45a84e68237) (w 0x235c36486d7043e 0x16c44b9412d8a52 0x173c368891b03e2 0xaea0a1c6d50aae))))) (q (q (q (q (w 0x30440f83dd003e 0xf6c07087e682a7 0x38408f86d682af 0x46a08fc52911ae) (w 0x1b7c01d86d71182 0x1b3c36d899f07b6 0x2c4406c411b9072 0x20c0058295006a)) (q (w 0x36614b800b0da6 0x120a0a7c14f0795 0x14a446b84eb072a 0x13240a78c3882b3) (w 0x1a7c06c800b0106 0x20c30f82970016 0x2b40a540d98016 0x167445a821f166e))) (q (q (w 0x14a446b86030a42 0x2ccc48288448297 0x6a45a6414f806a 0x57e00586c910ae) (w 0x57a079c05f01e5 0x57e00580d915ca 0xa920bac17507b1 0x7bc01a418183ae)) (q (w 0x69e0eb84de831b 0x248a0d4c1d70811 0x75c1a741b583ae 0x7be0eb8b4683d7) (w 0xd20f8c1d71395 0x68401a4197832e 0x7ce0eb88d88343 0xd2100c1d713dd)))) (q (q (q (w 0x75c32740359172 0x82e0eb8374840f 0x48207ac1d701e9 0x75c1c0412183ae) (w 0x8460eb8424841b 0x20a0a7c1d7029d 0xa4c06c86c714fe 0xa5c0af400b8016)) (q (w 0x2e149800b0b42 0xf741f0801f0725 0x1b5436087f50012 0x1b5c11e8a510db6) (w 0x2c00286d30dbe 0xb34455401f897e 0x199454d847d0316 0x121c269835b06da))) (q (q (w 0x144c294861d0c06 0x2c3b387630ed6 0x39c4264083803e 0x8f4290817d0b3a) (w 0x2400f8bef043e 0xc6c02d40838106 0x92c29c80150a9a 0x7e40c58651002b)) (q (w 0x187410f83411536 0x1ef4290859d0a26 0x1eac38887b50f8e 0x14041875b0ede) (w 0xea02dc01f0016 0x1d9c3b1876b1662 0x6e454d403b8016 0xec041c009047a)))))) (q (q (q (q (q (w 0x1dba01dc05b003e 0x2c02d803b0106 0x7a01dc4bf003e 0x14ac2d4405b9536) (w 0x8f449e87470ad6 0x243ad84870016 0x20e3a9875700b6 0x14a40a9860308ad)) (q (w 0x62c19940d9890e 0x1d9c3b7876b1536 0x12b400586ed0eca 0x13ea01dc01f0076) (w 0x39e12e85130c6e 0x81c0a9cc070d75 0x7c12e8a4502bf 0x7e004805b0076))) (q (q (w 0x18742ce82830029 0x144c29086510c9a 0xd04005800503f2 0x2d843e387b50e22) (w 0x7c3d587bd00b6 0x5611e80830076 0x2c3b7823d0371 0x5402d801f0012)) (q (w 0x20a401c4015897e 0xf6c657869e803f 0x12fc36d87f50152 0x5411e8a510dae) (w 0x40a01dc00b000a 0x1b5c65983db0fea 0x5401d823d14a2 0x9ea01dc00b000a)))) (q (q (q (w 0x2a6c01d405b81da 0x69c0de87f48107 0x16a076c7670ed6 0xf6c1ad80ed04ba) (w 0x187411e827b12be 0x18dc5cd40ed8a26 0x1f243af41a78a26 0x69c01788611732)) (q (w 0x1d9c3b5818b090e 0x291435d41bd847a 0x12fc00580ed037a 0xee041803b002a) (w 0x6f2041c141149d 0x2401d40ed8016 0x6f61ed85228077 0x2c0028a9b0dbd))) (q (q (w 0xd6c41f41d78076 0x540eb86bf12be 0x2c00286df0ede 0xec289861d0f8e) (w 0x140401c4015897e 0x4de00581368077 0x2cdc24f85c90095 0x4dc3af8433133e)) (q (w 0x1d943768747095a 0x14842ce876b0ec6 0x1b2a025c0150016 0x2b9a09bc00b026e) (w 0xf6c0ebc51d14aa 0x1d7c219899f043e 0x1d1c0258259026e 0x23c43b587630d96))))) (q (q (q (q (w 0x2400a800b123e 0x2040c684bc8097 0x140416586110646 0x10cc00a845f0986) (w 0x43a74081802a 0x63600581378d92 0x404f87a10411 0x8f40c8800b01b6)) (q (w 0x2b40ae409f802a 0x267c1e083db0566 0x1b4c36d86cf1072 0x2c48f88f1013e) (w 0x63410f85210b3a 0x54219804b0102 0xaa411a404b8012 0x12e54d804a8103))) (q (q (w 0x60204fc0fd04e9 0x63611e815d8016 0x1d4a0c8c6110c91 0x6420d5c6e90356) (w 0x85e4a582078986 0x54219821d802a 0xf6c12c81d6844f 0x87c0c5899f048a)) (q (w 0x1d9c3b1876b0ebe 0x14842ce800b0e8e 0x35211dc52911ae 0x144c30e823d035e) (w 0x16942c7825703f2 0x75a06ac23b0a26 0x96412d869907f6 0x1d5c48983bf1556)))) (q (q (q (w 0x167411e823b01aa 0x10cc29488d70a42 0x2400a804b044e 0x542618bc88097) (w 0x2a6c36540d58096 0x198c1c189ba835f 0x13e1b2804e844f 0x1d5c3a586c9044e)) (q (w 0x8a44c3422787e6 0x75c12c8b37015a 0x2a6c2808227043e 0x167441a804b07e6) (w 0x235c2ab85cf0a42 0x35606a80150a52 0x32ca113ca9b0d91 0x159211dc4c30836))) (q (q (w 0x101c20d812713d2 0x354126ca9b1966 0x10cc02580150016 0x93e0c680d5802a) (w 0x1d1c3ab81f90355 0x14842a4800b0ea2 0x9641f981d68357 0x1d9c0c58aab03af)) (q (w 0x14a446b85210b3a 0x75c12b425f843e 0x12920ebc52911ae 0x96c34c8261880e) (w 0x97c0eb89131556 0x93c10e81ab043e 0x12c256823d0016 0x5406a85210b3a))))))) (q (q (q (q (q (q (w 0x5411d804a81ab 0x5600a843301aa 0x92c056822907a5 0x10ba025c5210b3a) (w 0x87c29488d703d2 0x12e1fd804a81ab 0xfcc1e1804f0cc9 0x1a1c12d8116809f)) (q (w 0x45e3eb8b950cc6 0x92202ec14100b9 0x12fc00a41ab811e 0x13e4539851c802b) (w 0x2c5f541d794f6 0x8a61dd86d2843b 0x8f407083db1536 0x8ee0058015014e))) (q (q (w 0x93e00580a7044d 0x2b434f811b0761 0x2a428683db0842 0x1b7c49286d30452) (w 0x2c00a80a7047a 0x8ec1278a9b043e 0xf0c34f411b802a 0x8f436f89250152)) (q (w 0x2a6c00a800b014e 0x59c21d40a98236 0x7a4290859d1556 0x46e10f852911ae) (w 0x2a625f80090151 0x1b2c11dc00904ad 0x2c36f89250db6 0x29143ab424f847a)))) (q (q (q (w 0x2c054875b0e8e 0x1a24061812a84bf 0x1f402f83e517ca 0x2c3b58763180e) (w 0x99600586aa8257 0x17c4137c12b0d55 0x2a4127876f0a26 0x9ce0058015014e)) (q (w 0x1e9c0058a270271 0x29c127823d02a6 0x9cc522800b002a 0x28429441398152) (w 0x4e4050c7110f6a 0x87c00a8467095a 0x2ecc127413984be 0x2c00a80a70152))) (q (q (w 0x54e00586ab0272 0x93c5228bb30d75 0x2c00a80a70152 0x87c05081530272) (w 0x5423384ad04be 0x1bfa050c4bf0012 0x5400580a71536 0x32c10540a98142)) (q (w 0x2a422d80e3033e 0x5400580a70dfe 0x41a050c0a1047a 0x83c32440a78986) (w 0x2a600a80a114ea 0x2a2065ca7b0375 0x54050825108a2 0x301c33a40a992ee))))) (q (q (q (q (w 0x54e2cc8a828273 0x520cfc1f909a9 0x5605480a102a6 0x2a600581370e8d) (w 0x1d2c06781f90405 0x33e37487470eae 0x4de005806d0151 0xf120a9ca9b00d9)) (q (w 0x29ec5fa871704e2 0x54e00581528377 0x282067c00b019d 0x52a00ac0150866) (w 0x8a436d83db090e 0x1b7c36b86c914a2 0x5411e800b000a 0x4b600a812c8143))) (q (q (w 0xd40108a75079d 0x2a5201ac17705c2 0x7020a5c63914ea 0x52c00a83950756) (w 0xd641980a1006a 0x54038c00b00e1 0x42cb84e68143 0x235c005812d0142)) (q (w 0x5409b821f0a52 0x64c3ef4035806a 0x1e209bc015101a 0x1b44360811f07b6) (w 0xd409b86d30db6 0x235c5f7821f03d2 0x305203cc0150a52 0x36c050411f8016)))) (q (q (q (w 0xd403c800b025a 0x54c229851a806b 0x2c01a851f00c6 0xd600a852911ae) (w 0x1ee203cc17d0f79 0x36e29a864501ba 0xa1201aca9b0069 0x1206ec015173a)) (q (w 0x5400586d90fe6 0x1ada096ca9b006a 0x46c12d8695172a 0xd40968453026f) (w 0x52e00a800b0faa 0x54e36c82090f15 0x1adc12d81510d29 0x7a40a984530236))) (q (q (w 0x5b429488d7043e 0x5de00a800b0faa 0x114c08d825b0d29 0x5dc0a381410d72) (w 0x215c27387d50296 0x5429488d70016 0x37606e821f006a 0x114c36b82090f11)) (q (w 0x235c10f81e902da 0x45c5f441418a52 0x89c3ab800b0e8e 0x212a08bc03501ba) (w 0x191408b874b14fa 0x1d543a987510a6a 0x37600a80dd0e9a 0x235c00587d509cd)))))) (q (q (q (q (q (w 0x4b208bc0150a52 0xd408b81370326 0x54a08bc0dd043e 0x504273412d8e0a) (w 0x235c10f81e9025a 0x37408b84dd0a52 0xe8a08bc00b002a 0x2c40586b90786)) (q (w 0x5428985a5047a 0xfcc13d86b8825b 0x23aa096c12d002a 0x4de10f852911ae) (w 0x1a5203cc23d00f2 0x4dc08d825b04c2 0x37426e812d00f2 0x45c0058015006a))) (q (q (w 0xd406d87be806b 0xd600480dd002a 0x64144822109cd 0x1d5c0c588ed1312) (w 0x1d4c5ce87550e8e 0x14842a4800b0ea2 0xd400a852911ae 0x1da43ea8ad080f3)) (q (w 0x1a5c0c5804a81b7 0xd403c821f0f6e 0x29142c787c3002a 0x36c28985a50f7e) (w 0x14d4322803500f2 0x2aaa06ec00b002a 0x45e0c58bc30552 0x5f4096c1f90f81)))) (q (q (q (w 0x71417881170f72 0x2c03c80db01ba 0x1524289861d047a 0x14d432285210b3a) (w 0xd60048035002a 0x2c01a8069035d 0xf6c082807c80f3 0x17c446980e1021a)) (q (w 0xbd449d40dd8a26 0x4de3b585130c3a 0x4dc15e849f035d 0x219455983b70982) (w 0x1bb43b180dd0ebe 0x144c30e85f10eca 0x3763b585570b9e 0x20d40d7804f0d55))) (q (q (w 0x1d7c2ab85cf0a42 0x1e43b580dd01f2 0x2c3a3803508c2 0x89a027c009002a) (w 0x1e601a800b00d2 0x8540868aef0d0d 0xd423086c90152 0x1d3c00a8521106a)) (q (w 0x542308a1d1536 0x1aa2054c079006a 0x1d2c3ab86c907e2 0x3e454d83f30892) (w 0x1e60548079006a 0x2c0348a9b14a1 0x1a6233811b047a 0x1a6408289470ca9))))) (q (q (q (q (w 0x85408683db06e2 0x2d22054ca1d01c2 0x140c085815b02f6 0x25c00083710d22) (w 0x25e12d823d0016 0x1b3c36980810db5 0x68405480970d82 0x144c2f8823d143a)) (q (w 0x119c08d825b04ba 0x1a400a8461032e 0x2a6c01a804f00f2 0xb340fe86ba8103) (w 0x1c3c1ca8419079e 0x544544835b090a 0x111c28e84491732 0x28741f980d10596))) (q (q (w 0x3e4280821f08c2 0x20412d80150016 0x1e408d825900d2 0x2401a8467009e) (w 0x1e611e815d009f 0x33a040c16905e1 0x32c16484670402 0x1d5c2b5893d04b2)) (q (w 0x2c3a385130b4a 0x25c130874e812f 0x16943ab856b127a 0x1a1c00587470a26) (w 0x1d1c3ab8a450b1e 0xd4230823d0016 0x5402785130b4a 0x9bc3b7409780f2)))) (q (q (q (w 0x1e428985f1006a 0x31a054c04f0016 0x2a743b080cf81be 0xaba068c46111a6) (w 0x4dc1db80df14ee 0x3443af88651566 0x17c401a87630152 0x7a429a86450a26)) (q (w 0x7143b5852911ae 0x87c00580150ed2 0x1aaa054c04f012e 0x1e400580a91766) (w 0x1efc0fc880a8153 0x61c4f981a481a3 0x29144c4888b0a62 0x169423381f90ad6))) (q (q (w 0x152404085130c3a 0x3760e2823d0a42 0x1f1c4f18c071291 0x34406e80df8d76) (w 0x144c2d28461047a 0x87c0f48ba881bb 0x1524040852911ae 0x187409640f98a42)) (q (w 0x14842a480810a26 0x2a74067879a820b 0x4e2067c46111a6 0x1aec067878d073a) (w 0x3e40e281050f4e 0x152423380dd0a12 0x412067c21f0a42 0x289c4f140dd948a))))))))) (q (q (q (q (q (q (q (q (w 0x37435d87c70786 0xd6c1c3826681f3 0x257c02e83c30f36 0x3e406e86bb0a2e) (w 0x119c00580a9019e 0x13c2ab85cf006a 0x2404b8079002a 0x39a027c433006b)) (q (w 0x1b2c36b86df090e 0x8dc07387c280bb 0x1454d805c80f3 0x2a6c36d405d8016) (w 0x2c02e8097800a 0xf6c1668a1480bb 0x69c40f88ab005e 0x8f43b3876f0316))) (q (q (w 0x23d2054c5290c06 0x2a4522807903f2 0xc400a85210a92 0x2c002823d00ba) (w 0x1e406f876a80f3 0x1411e805d0062 0x50a02ec0090016 0x1b3c41c81790c86)) (q (w 0x30402f83dd0426 0x294436f86c10daa 0x1b2c36986d90452 0x119c0058005002a) (w 0x1e601a823d00ba 0x4ac13240a99536 0x17ac42e807900ba 0x1e6005876f0152)))) (q (q (q (w 0x2040fc8a450f81 0x148430e854900f2 0x17423380a90a26 0x57c005809680bb) (w 0x1743b58a670db6 0x1760058005047a 0x17203cc1fb1901 0x6ba02ec04f0012)) (q (w 0x1a7a04bc00b000a 0x1454d80d70026 0x8f402e8035035a 0x602054c04f0016) (w 0x63405440cf847a 0x37603c866481af 0x37e4308b990ebe 0x1e433280130d55))) (q (q (w 0x37c34480f30ebe 0x1dac3b4876f01da 0x35c0548bef0016 0x17400a8035035a) (w 0x289c1ce8ca280f3 0x8f44308b99034a 0x1aea06fc5210a92 0x95c4a480e78026)) (q (w 0x71406f802f0f8a 0x16942a4807901a2 0x2c0d685130a42 0x1745f78035047a) (w 0x13c06b80150152 0x1e4005824c80f3 0x6f436f40a980ba 0x8f403c8cb314a2))))) (q (q (q (q (w 0x2c054800500ba 0xe0c06e40a99536 0xd40d6844b1106 0x1dac092805d17de) (w 0x2c29085490ed2 0x35e00a80a900f2 0x1afa06ec0130331 0x4c0a4802f037a)) (q (w 0x6b406e823d1732 0x4cc5ca814e8027 0xfa06ec00b0332 0x1aba01fc95f067e) (w 0xfe01f86570c4e 0x2184420895f04a9 0x1400980dd007e 0x18740058035024a))) (q (q (w 0x17429085490a26 0x2a406b801500f2 0x21841c34013809e 0xe6451380330482) (w 0x2c0d6801301ce 0x1745f78035002a 0x4e06b80a900f2 0x1232019c0830d55)) (q (w 0x1d9a01ac0c3146a 0x14365803501ee 0x25c3a3801308c2 0xd600580150ed2) (w 0x62c3528ad30ecd 0x1a2455583e5030e 0x8f42308035005e 0x14842ce876f0e8e)))) (q (q (q (w 0xd60058015012e 0x1da4087807b0ebd 0x543a386430ec2 0x1d8c01a8013012e) (w 0xebc43440358016 0x1f3c020403f9066 0x1b2c01980348083 0xce009800b000a)) (q (w 0x1429c85510179 0x1674426801b0016 0x6e10f850d0a42 0x1400a80690c09) (w 0x2a6c5f7821f0016 0x12cc141850c806b 0x190c064891b015a 0x131c0d680390d9e))) (q (q (w 0x14d429386450842 0x1b4c52886d90dbe 0x1400a823d0d92 0xd400980330016) (w 0x84a027c0091536 0x2c0028a51089e 0x8f402780350066 0xd60048a9b0026)) (q (w 0x198a027c00b019e 0x23415f405d980e 0x7a40b381890a72 0x17410f8b371556) (w 0x14842ce846d009e 0x97401a852911ae 0x23400d40698066 0x1aa459b86b50d42)))))) (q (q (q (q (q (w 0x1a4359823107ca 0x4c290859d04ba 0x6e01989e303ea 0x54009864300f5) (w 0x19aa03cc01b00d3 0x190c3398669178a 0x13c01a8015180e 0x17429a864500f2)) (q (w 0x13c01a846d0036 0x23da02ec03304ba 0x23c0b5853900ae 0x213423286a90d72) (w 0x62c29586af0492 0x14a400a86b700d2 0xd4290859d0a92 0x6c019825d00ba))) (q (q (w 0x1aa43218c7680af 0x174293805700be 0x5429a86450036 0x6e019825d006a) (w 0x1afc0fb8c070cf1 0x1f0c027803311ea 0x6c2908549006a 0x14542cd4057802a)) (q (w 0x11b41ce88511086 0x1524603867903ee 0xcc005823d0a42 0x30843e1875b009e) (w 0x15c00a801b006a 0x1761c5844480af 0x2400d80570d7d 0x16c5d686568037)))) (q (q (q (w 0x6c027803508da 0xce019825d0026 0x6c02780830d7d 0x6e00480330026) (w 0x7bc2638a750c65 0x2aac0b380d48067 0x3a01ac5210b3a 0x1a5c000820907f6)) (q (w 0x7a400587050f4a 0x96c29488d7043e 0x2fbc2648c39006a 0x54009801b0a12) (w 0xfec1a0800e809f 0x2c3d186950002 0x132461c803504b6 0x4c00d850917de))) (q (q (w 0x2fbc02781930142 0x6c2198a9b0142 0x11840cb81e0806b 0x5401a84330992) (w 0x36a01ac01b0026 0x2b12027c5350c8a 0x1adc0ee8349180e 0x84c0c581890ce2)) (q (w 0x15242648aab08da 0x87c0f485210b3a 0xd4027852911ae 0x5400d8bef0026) (w 0x12c34b40578016 0x16742a4818b022e 0x34a025c21f0a42 0x3ec5d081890852))))) (q (q (q (q (w 0x152402587b7038a 0x14d432285210b3a 0x96c025405b843e 0x4ec02488048097) (w 0x1a5415486b71086 0x16c562804b0f6e 0x2c027805704b6 0x14842a484c9002a)) (q (w 0xd400d801317de 0xca025c01b0866 0x8f401a804b1926 0x5600d8013002a) (w 0x84c0fa8b730229 0x6c00a80130142 0x4c1f98894806b 0x6c01a8259002a))) (q (q (w 0x8e201ac01b0866 0x124c263841b0376 0x8f40058015006a 0x2400d80130992) (w 0x4c5b186c68027 0x2a6c00ac00b000a 0x1b1c4a58a2a8037 0xd654d8b630026)) (q (w 0x2a64009816f0e5d 0x10cc5b180350026 0x234c54e40358036 0x252c027c4610097) (w 0xd400d86c71456 0xd654d8b630026 0x15e08382c50219 0x6e00d80350865)))) (q (q (q (w 0xd60098b631175 0x1b4a02dc0130b41 0x7fa011c02301e2 0x1a628982570c3a) (w 0x1d043a280798e7a 0x2c00987311176 0x1a436b40838036 0x1436d86df0d96)) (q (w 0x20c00d82a10016 0x1b5c0db802280d3 0x1436d86df0d96 0x1a4289861d0016) (w 0x1a604182a10106 0x2d4c23683c30cb1 0x2c00286cb10ce 0x2c002801b0d3e))) (q (q (w 0x25e25f80688107 0x1b4a050cb5d1361 0x1b7c0348083032a 0x2c00280130d8e) (w 0x124032820c8153 0x1b4c07880970152 0x1b7c29085490106 0x1400d80130d8e)) (q (w 0x11b2032c0690016 0x4f409d8661005e 0x4c00587310246 0x25e00d80130d4e) (w 0x27ac1ad88f913ad 0x1ab4289874513b2 0x1cc40328069012e 0xe9204bc0130016))))))) (q (q (q (q (q (q (w 0x198437381f70112 0x25c024806700d6 0x1cc403285210a92 0x4c39e873b0016) (w 0xf6c21840678036 0xdec315406b8c2e 0x19840fb864d00d6 0x1cfc050835b06fe)) (q (w 0x19c32284bf0c5a 0x4c00587310a6a 0xa8403280690036 0x1fa4011406580ca) (w 0x1a400580050dbe 0x4c03288bb024a 0x4c03288bb0542 0x15041418ba68047))) (q (q (w 0x14a42a488d716fa 0x40c032c1f90a42 0x1b0436a84ad0dfe 0x1b2c009801b08ce) (w 0x2c00280230d92 0x7e4567852080cf 0x1b0423386db00d3 0x1ae36c81c50daa)) (q (w 0x1b04233844109ed 0x27ac2898637099e 0x1b24365806700d6 0x8c02f80130036) (w 0x25e00580050dbe 0x1ac04b80830da5 0x4c011801b00ce 0x2c00286cb0d92)))) (q (q (q (w 0xcdc12940678012 0x1cdc0608263018e 0x1b9400587311296 0x1ce400d80130e76) (w 0x8c00987410e8a 0x1ae25f80670542 0x15600980550045 0x2ba041c833074d)) (q (w 0x22bc04187370846 0x185c31b835b066e 0x119c03480c70a26 0x1cec372800b0e62) (w 0x4c3a2805f00ce 0x18b401180550036 0x1ac00d80130e72 0x1560fa8b7c8047))) (q (q (w 0x16c03382a10045 0x19c42d80670542 0x57400d40238026 0x19e3f5819080bf) (w 0x8a035c08904e9 0x8a041c94b040e 0x20e04180978866 0x894273407180e2)) (q (w 0x4d447880a180a6 0x2e743758089123e 0x4c00586e90ea2 0x1c19d801b0106) (w 0x2a6419805f0046 0xc6416582fb06f1 0x21e416808706ae 0x4433780890199))))) (q (q (q (q (w 0x2040b880870ce6 0x152412c8049009a 0x4c290825706fa 0x20cc003833b03f2) (w 0x20c280805f0036 0x4603880a90046 0x4432288870d91 0x6c041800b123e)) (q (w 0x282038c21d0023 0x247c09a88f101fa 0x1d5c3648b9d0e9a 0x4c00586e90ea2) (w 0x9d2043c01b0106 0xdf4289861d06a6 0x3ec623801b03f2 0x6c29085490102))) (q (q (w 0x2a60088071010e 0x247c47882230601 0x1b640fc81c50c9a 0x1b5436d86d7116a) (w 0x2c03880870152 0x25c008801b0106 0x1184025821c8023 0x12e01180830022)) (q (w 0x1c025803f023d 0x1e005802300be 0x1d5c09a804900ad 0x14842a480810ea2) (w 0x8a01fc0230036 0x2b34034404b809e 0x4c0fc835301fe 0x144c30e84670036)))) (q (q (q (w 0x20401f804b188a 0x25c00d85210a92 0x1e0418011000e 0x1b6c36c81c500d1) (w 0x1b2436086d50d96 0x2c0088467000e 0x2400d80830026 0x2c23f800e800f)) (q (w 0x1e1a08023000e 0x1cba007c4f107a5 0x1c088801315e2 0xa1c080812e8023) (w 0x1d0439e873703f2 0x4c00587310e76 0xa8400d894b0022 0x107c39b403f800e))) (q (q (w 0x19343f68029061a 0x2a64316873f03f2 0x4c00587310e82 0xa8400340298036) (w 0x46008803f0052 0xa6009800b05e5 0x95a008c011012d 0x1d04011813f03a2)) (q (w 0x6c009800b0e62 0xa8400880230866 0x18b4034403f800e 0x1cc4372873b0e82) (w 0x4423380130016 0x1c150801b007e 0x5fc09f84328023 0x4400980230682)))))) (q (q (q (q (q (w 0x1a9a008c0070542 0x216c008401b8026 0x1ce2003c013000e 0x639886c70002) (w 0x1c009800b16c6 0x4c00580008023 0x4c4684001800e 0xfe1db82ae8047)) (q (w 0x8642a3833505da 0x1d7c3b2840d133e 0x1d8c60a800b000e 0x2b40a2404b8016) (w 0x7c4027c99f0432 0x1c005875f0d96 0x2cc449f804a80bf 0x12e3b586cb0ec6))) (q (q (w 0x17a038c1f90781 0x1d8c33b876b1662 0x17e0058001000e 0x1b4c1b080710021) (w 0x17c00686cf0db6 0x6003800b0002 0x460008b630045 0x1c005800d0095)) (q (w 0x8e00880010046 0x1b6c36983610bb5 0x4401186cb0d9e 0x6003800b0002) (w 0x257411640119536 0x1a9a011c1f904ae 0x4fc011404b980e 0x4457982630e8a)))) (q (q (q (w 0x1d040058731000e 0x1c4410140238026 0x17e1b081f904c6 0x8e00082a10045) (w 0x1ce2038c2a10001 0x400980230542 0x2bcc13187448047 0xa415080070026)) (q (w 0x8c21980010022 0x60008013195a 0x4c00080710e71 0x1b2c32e86de8003) (w 0x144c31b861d0db6 0x4600580050dae 0x8e0008b6300b5 0x1b2a014c05b0001))) (q (q (w 0x5a448287650422 0x8c2af887b0a8a 0x1b22038c0070016 0x1c41be80070956) (w 0x2c2e18a27120a 0x1c00880230002 0x1abc244869e8023 0x99404081f906a6)) (q (w 0x233443d80110d76 0xa8401180070abe 0x19459a40118052 0x1b042338069038a) (w 0x4c36486cb0daa 0x8c150800b000a 0x1440880110052 0x842032c0290016))))) (q (q (q (q (w 0x1b2c49f82650b86 0x2c00086ed0eca 0x1a6003802300ca 0x1a40fc80810f81) (w 0x2334284801108ce 0x8c032855f10f6 0x2dd2008c0290542 0x1b6c57186bb0b86)) (q (w 0xa8400385210016 0x8c01480650022 0x49a000c0090002 0x49400588471562) (w 0x8e009885a8023 0x2d8c36484bf110d 0x247c32280130d8e 0x2c00280298002))) (q (q (w 0x4414856680cb 0x214015883c80d3 0x2aec1c2806500d2 0x3c401b80c5014a) (w 0x1b7c00088670da6 0x4c00580050d8e 0x251451a8c728057 0x66c25f84c908c2)) (q (w 0x1400080130d8e 0x17201bc02b0016 0x4c2af887b00aa 0x119c36a86c10002) (w 0x2d8c3648b35038a 0x14363802b006e 0x2015c0130016 0x148c36f4037975e)))) (q (q (q (w 0xdc369842100ab 0x14365802b16a6 0x2d4c02a402b8016 0x55436984210d96) (w 0xac0a6800b000a 0x1c641f083e88057 0x1b5436086df066a 0x241436786d306c6)) (q (w 0x2c00280070cb2 0x219c5a9846c806f 0x1b2c0008015006e 0x2c002802b0cb2) (w 0x2400580050d3e 0x2c5b18730800b 0x3a439c40158026 0x1c009800b001a))) (q (q (w 0x225200ac0150057 0x219c00dc01b04d6 0x1400a84070002 0x1cc07a800e806f) (w 0x1a0c056826b07f6 0xac3af87310002 0x3e00380130016 0x3c43384070035)) (q (w 0x3e0008005006e 0x5602d80150009 0x6e1f981610001 0x139200acb630029) (w 0xd7c04a84bf0faa 0x9a432186170a0e 0xcd40598c1511e2 0x1bb400081f1123e)))))))) (q (q (q (q (q (w 0x24fc3b1875f0eca 0x3c0058689000e 0xae00280150056 0xfcc000839f1581) (w 0x4c00b872e806f 0x8641ad89ba802f 0x2c00780170036 0x13bc05683d7059a)) (q (w 0xac1f98015000e 0x2b44c38037000a 0x1c00a800509de 0x2c014400f8056) (w 0x3e002800f0866 0x2c00381290ebd 0x1d8c00081d50cca 0x56002800f0016))) (q (q (w 0x1c005800d0225 0x54002800f0002 0xf12006c0050866 0x131c20d85830992) (w 0x3c002805b0a06 0x2b12006c00d0002 0x3400280010992 0x147a007c035001b)) (q (w 0x12fc005806d0bba 0x3448f864500c6 0xff400780010016 0x3409280050002) (w 0x3c0ea8004801f 0xb14512400f8002 0x15ec13581d709f2 0x22ec008800f07fa)))) (q (q (q (w 0x2c002800d024a 0x2a6c002c0010026 0x14009804a801b 0xfa007c0050542) (w 0xcd44f589350856 0x144c02883630be2 0x1ce439a87450cc2 0xa8400380130e76)) (q (w 0x34002840d001e 0xd8c25f89aa801f 0x1a9c603866100a2 0x1cd439b855f10be) (w 0x1400380130e72 0xa84007800d0002 0xa840024007800a 0x12003c00700b6))) (q (q (w 0x68a003c0070046 0x1cbc2af8615097e 0x1182007c0130002 0x4fc24981a9097e) (w 0x119c1b780010026 0x34267800b001e 0x4c09f8001000e 0x1a000c0050542)) (q (w 0xa04000c0010866 0x1e3948000800b 0x2e3b5899d0edd 0x2006c2910001) (w 0x734000400f8396 0x4e26d80008023 0x200ac28b0001 0xa7400040178532))))) (q (q (q (q (w 0x8e0028b7a8037 0x14ea014cc670001 0x8ac000402b800a 0xde0028b2a806b) (w 0x201fcc010001 0x140774001823a 0x146002806e8097 0x107a002c0050141)) (q (w 0x2a6427540558b6a 0x16e05c808f0122 0x10a2031cc3b0f79 0x278c365406581fa) (w 0xf5439a40698d8e 0xdc365406d816a 0x1be03486de806f 0x6e4003894b1165))) (q (q (w 0x1e2038c94b000e 0x262412b8b6104ba 0xd62039c55f10f6 0x22ac02482cd0976) (w 0x1cc4459818b0afa 0x70c03987670ede 0x1c006855f102e 0x1dac03081b880f3)) (q (w 0x1c01880790107 0x61203cc009001a 0x58a03cc07903a6 0x7e44c481e30a6e) (w 0x21e0dc88b2810b 0x1cc2047c0610ed5 0x6e40f887670096 0x12b4038816906e6)))) (q (q (w 0x134a038c0070062 0x62c02484730dc6 0x1dbc398857d090e 0x144c30e80730ece) (w 0x21c047855f102e 0x12c27e40738062 0x12c0ed800a8097 0xc425687670e62)) (q (w 0x2e0b485130c3a 0x1840f482750269 0x54000821b0112 0x1cc0b4800b0372) (w 0x1ce48f803111e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,819754099637633139),(1,220454363217926),(2,7504776309180828734929961450881039),(3,46),(4,33),(5,337599989592380270543223217287139439239200),(6,193),(7,15772000427),(8,15771984011),(9,98415552807026),(10,1458346),(11,183),(12,517972787932028935),(13,159),(15,932357283320610930),(16,14161666199),(17,11143175551486863466534),(18,1040445323644952714),(19,127007485796494),(20,129207784521867),(21,513465336524455954),(22,123709555335369),(23,1116998272919207993),(24,614090802119094960401670209566),(25,9187564043226314096687),(26,15167807602),(27,10603724830),(28,116562125750425),(29,136903090864281),(30,8301899612269288038433),(31,1966192),(32,16175079538),(33,129206509052018),(35,1058472921126355058),(37,262474420197709230964245520398),(39,3894502447669402177856761697132567),(40,1072090532207275337998464704534),(42,14698528939),(43,136904701501582),(45,916146359717950851494646571027),(46,1085494515601645682),(47,614052415403525413259826290720),(48,5030631855493097532009655514169375),(49,9150639029324633497699),(50,54431932735494),(51,75264303222623837566910579),(52,58035154667980295462191134),(53,5423793143474150432783),(54,510086305889447334345898663959),(55,74960485185573310121115678),(56,337599989592380280820457896260208703029280),(57,2765619114740779176290085408150428117696372768),(58,23576710133417695477227543),(59,2398324453952643661847),(60,614090803521047522106546569331),(61,1085496167688167538),(62,871582331471090706600543387680),(63,954876934147416206),(64,1360219033223684131),(65,5030631862444790244953059898949663),(66,50183022305175722226365433067197554730),(67,41210936217151953296274312366316142624),(69,74961665822243225328615488),(76,62569216512607793287782422),(77,74962034874184199735730190),(78,2332724709052263382128670418395158),(79,3689758668148806246415),(81,1013423728497991744),(83,136904970133711),(85,129208120254671),(88,127008760782983),(91,127007485771918),(95,1992401495543645356038),(96,544997683828957216),(100,4888585663321923851772245739757600),(101,1121523314499977369),(104,53174150463260288632216846802960637984),(108,2454453846526874765782938726744096),(112,15503917263),(113,129208119517298),(114,123705595404402),(117,1040451924137287830),(132,136905372786895),(144,8671010159969080066095),(147,864778000075456545),(152,72542264296176517663350800),(154,279804674422274725315143262222),(159,119309226369078),(171,9150593980686123450457),(172,8080191877072380379178),(178,59485386977857125768486055215932629015),(185,596755410992926355404505563250),(186,9150666051473898553478),(191,136905372663886),(199,127007553347789),(204,105563720744993),(206,12323411438963083567135),(207,1657386792259166255),(210,5030631855191235327246594361122848),(213,11437233557519047376915),(214,1745010),(216,1085481322938507406),(217,55009039670789640770813983),(218,8523413684433464639535),(220,614090803521155609590000640032),(223,100949106322925775902466055),(227,1751930493898842135),(228,1002817873374779577945752330262),(231,13872496541113814548536),(244,203417369485362),(245,8523413689381266964527),(246,16617317566374689056132723329823137815),(248,62266763971481635616194582),(249,7674777888648294653999),(255,13577348635934461534265),(258,4746383463504526401792493467656224),(265,35737886392352),(267,136904969937011),(279,124258908258418),(280,72844274430684240670031904),(281,30225543778783187941187601),(282,8356649896469834682729152039370784),(285,62126769504303),(291,130869909538296972857040910),(299,508942495779250208),(305,36574175444396339576037408),(310,1630361895557619791),(324,54978467217414),(333,222653386473478),(341,224852409729030),(371,1013430327245922507),(376,11142914320168420458531),(384,463925740354986002),(385,54977863237638),(386,14942074387581001416719),(397,1657386791789404177),(402,1072086298937728802744458010638),(410,436892599731879950),(422,123314123386406114666217497),(424,1072086299564918101250582765585),(425,202317723639856),(437,4169428061659701960721),(452,11437499269896189689875),(453,1085494517279621265),(454,117108256948247),(459,886401642377635721902182293551),(464,517972787999858726),(468,14698569842),(470,14161174642),(486,450409992798068742),(500,36573695829055371668422690),(501,1349331213576606419231832020547063060069867543),(503,2914833287466285522969),(511,12322780866295170981919),(514,136902486466710),(517,1117015867454496920),(521,198464130662406),(522,30226244894692669781499910),(528,9150296712870456139806),(532,6643924998),(533,12987052816778052313120),(534,166029410197518),(537,2039922),(539,9150620988537374965814),(542,3925095868224296973498571551654234572789637143),(557,129208120270962),(558,15705358563),(559,15436898419),(560,15705333875),(566,292764765259038737),(582,1117025212162031731),(584,108816532174566936611143718),(586,450390201588768791),(596,10551830369978246414353),(614,1085493969134747762),(625,950359589014364275),(628,15235178610),(630,15235440754),(633,206716306915384),(638,17594266599438),(639,19647110820264355939139598),(649,413),(656,432),(659,66526359593016),(660,420),(661,1896081970556313655),(666,416),(667,11142297321521979711530),(668,26039058466),(673,3449143),(676,3547439),(683,428),(685,3383583),(687,424),(689,3514655),(693,11806425149669892284448),(695,27112800290),(701,1008911880251703329),(702,463901001343385614),(711,96718234826095207838384153),(712,96718529974000387191210001),(713,3383607),(717,9150512907648506642489),(718,3547447),(720,15100985398),(743,3514703),(753,65287528696793287098974222),(756,13652112894447615426644),(757,3506368),(769,3449191),(778,3481963),(785,544997684231667760),(787,1657386790581444625),(789,8486511180284925698087),(791,517972787932479526),(792,136905372278937),(801,1794162),(802,3416427),(806,26391433527334),(808,463901001410535438),(831,124259512238194),(833,355810211233259542),(849,98968060395688),(907,1121523315305160857),(915,9150666051479267827827),(959,1013393482733314071),(980,70730646814484068185931814),(994,96723215973969593341706272),(996,594269252609454745176567570470),(1002,8634112159971199967296),(1005,8634116677870720508108),(1010,9150621011627119288416),(1014,58830449360938),(1015,3449209),(1020,14564294809),(1028,113648177664750485657550878),(1029,792356587177400500631468638240),(1034,1085494518353657970),(1035,3481959),(1039,66528037625944),(1041,93693817303194937204064271),(1049,14698537099),(1050,3547423),(1054,112163474841735),(1056,123709085573234),(1062,11437526296992653131814),(1063,72543851184603352083382416),(1065,10551974489564368805902),(1071,3481935),(1073,63229100089386),(1078,127007553347786),(1081,503677388429974213412066381604505143140386),(1082,14698537165),(1085,3481903),(1093,9150593972441799458873),(1097,108203325485551235583762470),(1108,8892231463520580206646),(1109,13208413754460270542886),(1114,8633787858466026315806),(1126,3481969),(1131,3449203),(1144,3416435),(1149,9150639008432972570679),(1150,129207784546474),(1151,1116976274834137143),(1163,129204830994486),(1167,3408064),(1170,7084369466306188484638),(1176,113812742258830),(1183,7600923336362504347663),(1186,810742502202261534),(1189,15772377295),(1192,15101272268),(1195,864790096045736000),(1202,20066369570),(1203,8043645166094993940544),(1211,15772377293),(1214,6715263390866586460175),(1220,11142342363015744405542),(1227,127007687565462),(1246,15772319944),(1251,13208413754460270772294),(1261,116562125267079),(1265,544971292731113504),(1273,127008761307302),(1278,8043600130098720235574),(1282,14094033031),(1298,16174973128),(1299,1080969473349263407),(1303,127008090169494),(1306,132506655146185),(1314,4464621008333423632416),(1317,123158188507169),(1320,9150449851754554531870),(1334,7637771781922016583734),(1356,8634112154473641828406),(1380,229255355842602),(1393,8855364983772758269967),(1401,8855364996965891448886),(1404,7600878300365559554063),(1407,1777873),(1437,1053941280395296874),(1438,98967590625448),(1440,8486430115490425069607),(1451,1035926881885814886),(1456,9150620988537844391975),(1463,9150620967646654177296),(1464,23878056036510077672480790),(1480,123709555376335),(1484,15100747921),(1485,1693419987928932408),(1488,767614100285683728870908674079),(1492,111829881542927794162778146),(1499,10537345169),(1500,936862535235256395),(1503,15100780697),(1512,1085494517682217105),(1519,1121528812259319953),(1541,1080962878159519856),(1548,108203104088588605979025455),(1564,1085462078800461854),(1569,9150512885652569923662),(1593,16174874805),(1611,1085496167688134794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a047c4e30029 0x1ce03c800d00e6 0x1dbc39883970ed1 0x22418140958ece) (w 0x4d40358000812f 0x2540fc808106a6 0x205c43d85130c3a 0x1cc01880830abe)) (q (w 0x2403c800d000e 0x24fc4a5806680d7 0x1ac256804b0092 0x1cc43b386ed0d96) (w 0x1a22033c007001a 0x27405680b5080a 0x1da43d482cd10c6 0xdac0c5866500ce))) (q (q (w 0x1b2c3b387310eca 0x19e003806b001a 0x21434a84c30075 0x1ce00381f90a6e) (w 0x70c03cc0970001 0x1694035858f00e6 0x204290832500a6 0x7e41a9855f10f6)) (q (w 0x1c03385130c3a 0x1cc10b873480e7 0x19c0fc806b0366 0x25940114073800e) (w 0x1b5c363818b0047 0x21ec04084ad00e6 0x19c0fc83530abe 0x1ce00385130c3a)))) (q (q (q (w 0x21d43cb806509cd 0x148419280530076 0xd4c2af887b0102 0x1c289861d03f2) (w 0x26240428695047e 0x21ec12b81c30a6e 0x16942c781f90abe 0x1ac03c80070a26)) (q (w 0x14c006891f11e2 0x21ec0408521064a 0x18740fc83530abe 0xee00380670a26) (w 0x1cdc0e1809302b1 0x1404480fd0002 0xc9401d8a990e7e 0x3448f88f10a42))) (q (q (w 0xd4c2af887b0102 0x144c30e806703f2 0x1e2002c073000e 0x14dc32881c30032) (w 0x1436b86c70db2 0x7e4040835300e6 0x157c30e887b00ce 0x1601f80070a26)) (q (w 0xee10d81c30029 0x12fc002c0090009 0x16c05d828880cb 0x1da40c58863013a) (w 0x1b2c3b387310eca 0x12c2033c52911ae 0x13f402d806b8852 0x278c3db81dd03b2))))) (q (q (q (q (w 0x18545b0818b0312 0x1c29488d70abe 0x2134110830480e7 0x1c143e187af0ade) (w 0x14a42a1857d10c6 0xe84232828880f3 0x13f4025805b0176 0x20e0b4852911ae)) (q (w 0x278c3da806310e5 0x5a404181db0426 0x157c40b84cf00f2 0x79a031c52911ae) (w 0x15bc05d8289060a 0x97442682490442 0x18c38087ad0f7a 0x150c2af887b00e6))) (q (q (w 0x91a039c0070a52 0xa2203cc1df03b2 0x13f402d8085803a 0x11d429488d703b6) (w 0x2a64290873b00f2 0x24e39e855f102e 0xc9439a80490361 0x11d416680930366)) (q (w 0xd44330886300f2 0x1cec39e8a990e7e 0x205c29080730dca 0x912039c0070abe) (w 0x24940c588630076 0x1b5c36386df0db2 0x14a42a1806700e6 0x1c002800d00ca)))) (q (q (q (w 0x218c0b2809c8077 0x1d943b487d50316 0x1b2c3b387310dda 0x1962af8817099e) (w 0x19cc59d8bdf0f15 0x164026886300e7 0x119443940938afa 0x1cc10984531832)) (q (w 0x20c02c804d03b6 0x133c0c5809302d2 0x235c2af88170a12 0x18c434a40738a52) (w 0x19c45ef878907de 0x1c043d68b5706a2 0x1ce29084c900e6 0x18bc24882cf0825))) (q (q (w 0x6cc046886303b2 0x2a6439f817f0d06 0x1cc372873d027e 0x157c40b8509099e) (w 0x1cc2648c3880e7 0xec28484bf00ca 0x160028007001a 0x12a01dc4950491)) (q (w 0x12e2af887b085a 0x19659e86a30029 0x166c3c386f50075 0xee02c85290a86) (w 0x1fa002c0090009 0x76c04384c30a0a 0x1ce0248007144e 0x278c1a983cd0f3d)))))) (q (q (q (q (q (w 0x1c400581b900c2 0x1cc32681690386 0x34289861d08be 0x12c029818b000a) (w 0x1ef2005c007095a 0x2c3dc8767148a 0x14281800d000e 0x8e0fc80228017)) (q (w 0x1b5c36d86cb0316 0x3400586c10daa 0x12b4003855f10f6 0x12e28187448017) (w 0x34398856b03fe 0x14005873d0e82 0x1c289861d0b4a 0x18bc17780748017))) (q (q (w 0xd041a9809d1832 0x20406889890552 0x19c0dc80610ad6 0x144c30e85a50a06) (w 0x62c2af881710f6 0x97428187bc80e3 0x1c43dc87670ad6 0x1c628985a5001a)) (q (w 0x884125809109d5 0x262432880190512 0x62c00686cb03f2 0x1b5c36d86d9116a) (w 0x157c43d80710daa 0x6629488d70a86 0xb341ad8bb90fd9 0x224c4e3862303be)))) (q (q (q (w 0x12c024855f102e 0x1cc409a81f915f2 0x1d0454c873f001a 0x1b9439d873d0d8e) (w 0x14003800b0032 0xe2200cc4bf0017 0x125427e404b8172 0x1ce0e384fc80e3)) (q (w 0x1d60ee804b0609 0x1ef44f1800d0ecd 0x1d4039407f8a06 0x1b5c03f856f0a72) (w 0x150c00287010f5a 0x212039c0070a52 0x213412488630442 0x1b6461c8a510c5e))) (q (q (w 0x140c03380630daa 0x60c039818b001a 0x14a42a1800b000a 0xc02002c0070032) (w 0x21ec0f284fd00b6 0x18e29488d70abe 0xb3425a80790c5d 0xdfc1aa8357061a)) (q (w 0x18c0248af912fa 0x1cec2af86150a42 0x1cfc54c86c70e7a 0xc0400e847480c7) (w 0x205c27e805b0536 0x7629488d70abe 0x15bc00e81db10c5 0x1b1c54c873f00c6))))) (q (q (q (q (w 0x14372873b0e7a 0x16003800b0032 0x12005c00d0e61 0xbc437640058012) (w 0x15c393401982d2 0x10a45648534803b 0x14e00381df00a6 0x1402484610039)) (q (w 0x1e0c02a800080af 0x15bc18281c90112 0x1e1c3af81a50a06 0x152400c883500b2) (w 0x1c02b81190a42 0xd5c16b8c728003 0x19945e8837f00ca 0x1c264804d0092))) (q (q (w 0x9743da856e80ab 0x167418280530492 0x118400380330a42 0x27ca029c0550232) (w 0x1674029804b030e 0x2e82025c4610a42 0x12c0b4816b02ce 0x14842ce8549000e)) (q (w 0xec0ee89e28097 0xee02c875f0f22 0x46440588fb1045 0x4019803b0096) (w 0x144c29085a50b3a 0x342308005000e 0x12e05881ea8003 0xa2200ec007003a)))) (q (q (q (w 0x13f405d80b90eca 0x7e43d8856e80a7 0x79c0f2829b00a6 0x10b427e80bb0172) (w 0x14e00385210a92 0x1561fd808f07a5 0x14842a4842d00e1 0x1c29488d703d2)) (q (w 0x3427e80530486 0x6744b383fe80a7 0x20f202bc007059a 0x1a2402b81b5098e) (w 0x3423080070ebe 0x2d42ab85cf00a6 0x1dc0f2405789fa 0x1c0ec806a80b7))) (q (q (w 0x175413685e880c7 0xc21482c10f0e 0x16c03181e70512 0x191429488d700ae) (w 0x10b405d80b90a6a 0x13f429080070a92 0x1e9410282308007 0x8cc0fa86731732)) (q (w 0x1a5c40588fb0f86 0x169400387af0ed2 0x12c05b40578a26 0x2d421680570006) (w 0x148427e8549015a 0x3423080070066 0x6002800100a6 0x19645cc82350da5))))))) (q (q (q (q (q (q (w 0x7e452286270cfa 0x169400386c10b1e 0x1423380370c3a 0xe00086db0a26) (w 0x14001801d0d9d 0x2512001c00108c2 0x61c23d849718e6 0x2b4246401d88c2)) (q (w 0xcc03781f50716 0x30e42c8865908c2 0x1c28985a50992 0x14000800d0d96) (w 0x7412440378006 0x2944290859d006e 0xcc03781f50716 0x30e42c8865908c2))) (q (q (w 0x1c28985a50992 0x14000800d0d96 0x27f41ff40018006 0x1c1eb82cd033a) (w 0xe27e80ad027e 0x1cd45e884c91151 0x19840fa838b0006 0x148411982470b9e)) (q (w 0x1400687310bd6 0x1cfc39d86e50d8e 0x2a001c0070002 0x1c39d86e5026a) (w 0x1b1c00187410017 0x38457c40038002 0x1c000813f0006 0xe25f8001800a)))) (q (q (q (w 0x235c011823f1751 0x84c29085290a92 0x12b4233800703f2 0x3436586d50d82) (w 0xc36d80050002 0x8e4bb80ea803b 0xcd421583eb0f36 0x1ec43e386990262)) (q (w 0x16c21681f903ee 0x17c42a480ad016a 0x144c29084fd034a 0x140008007001a) (w 0x1d82019c003003a 0x2ec3448023079a 0x1c27e83ef015a 0x7400687650dda))) (q (q (w 0x400680330ebe 0x74006803b000a 0x3c00a4023800e 0x1c5c1e984e31816) (w 0x7e434c83fb0a06 0x152405680b500b6 0x74000852109fa 0x8c00280070006)) (q (w 0x15400789568067 0x1a241fd85030e2e 0x3427e83ef015a 0x34019875f000e) (w 0x8c00e80050002 0x32c4bb8782801f 0x96c2b7868d0392 0x95c41a811904b2))))) (q (q (q (q (w 0x16437a87870a42 0x3c49f8ae3000e 0x3400380030046 0xe00e80050002) (w 0xc00280a70001 0x22c26187f8801f 0x4055800f001a 0x8e001800501c2)) (q (w 0x13f4290854900b5 0x95a019c06103f2 0x124013806111fe 0x1c25f80230066) (w 0xc00e80050002 0x2c48b4003801e 0x1b1c000800715f2 0xc09f80e10006))) (q (q (w 0xf6c2f14001800a 0xd8402786828007 0xaac1a680be800b 0x67c3d8400b811a) (w 0xc9c014400f88ca 0x2400b8000803b 0x17c44540018036 0x6e423381a504ae)) (q (w 0x116c16d81b48047 0x49a014c001000e 0xce000819901ca 0xde346825b0e69) (w 0x2d401dc683000d 0x1a243af87310d96 0x4219404b8af6 0x1c011803e809f)))) (q (q (q (w 0x205451782ca80a7 0x1a0c05684c7035a 0x4003804f00a6 0x310c293879080a7) (w 0x14c3c280370866 0x14e025857b0002 0xb6c51a84ed079d 0x15f202ac815144a)) (q (w 0x2ec34986950512 0x14c01d80b9016a 0x15e2bd800700b2 0x190c39b806d09f9) (w 0x16402b86850e72 0x15e2bd80070002 0x2d402fc0510a41 0x1a3439a878900c3))) (q (q (w 0x15ec003800100ae 0x1084293405380a6 0x96c00084330dbe 0x12c369867d0d8e) (w 0x1dfc01d404b80a6 0x12c398875f0077 0xee01d85a080a7 0xfc020c0010081)) (q (w 0x1c01d803704ae 0x12c01980530096 0x95c02086da806f 0x1b1c33e825b000e) (w 0x12c01b86cb0066 0x14aa01bc01b002e 0xee39c87ab0fca 0x73a020c23b000d)))))) (q (q (q (q (q (w 0x13c017876f07ca 0x1d8c05a80510c7e 0x1b2c34487310ece 0x1c00080170242) (w 0x2e6c0ab404b806e 0x12e400a405389e6 0x1a744298744802b 0x24c440480530092)) (q (w 0x26f411782d50042 0x6b400b80070242 0x13c01f80150002 0x8600084e8802b) (w 0x276c18d8b6f033d 0x840d6801d0026 0x1fbc2d2855b002a 0x233409085a90076))) (q (q (w 0x5c02787c50b56 0x1c000803f03f2 0x13c017803f0096 0xb2a00ac037002e) (w 0x6b42618951005a 0x12fc0008037002a 0x1d8c05a8098802b 0x5c36586890e62)) (q (w 0x10407083db05be 0xdc00b802f007e 0x21040c78950803b 0xdc070804f003a) (w 0x1843b3401d8002 0x1c36586890e62 0xbc12b8001002e 0x1c01f801d009e)))) (q (q (q (w 0x4321401d802e 0x5420587db0043 0x740708aff0212 0xb9c64b402d806e) (w 0x2bfc43681f3005a 0x5400380e105be 0x4a016c01d006e 0xea433f8173140a)) (q (w 0x117401a807b1066 0xdc000801d005a 0xcc2bd4013802a 0x4e006801b0026) (w 0x148434180510f11 0x10f200ac0070002 0x17c003401d866a 0xd44330402d8002))) (q (q (w 0xb2c00888fc805f 0xd40d6802902ea 0x13c000845b01c6 0x1d9c0c580d88023) (w 0x1d9439887630ede 0x4400384ad0002 0x2dc43c84011809e 0x2d04124402996c2)) (q (w 0x13fc2d280590b26 0x7e4014825d0ad6 0x1c00980430053 0x8c00340338002) (w 0x13c00980010086 0x12fc00b803f0022 0x11940b5802a8023 0x8e0c5852b109a))))) (q (q (q (q (w 0x12fc3b584870f91 0x1dbc009875f1732 0x11c3b3818b009e 0x1cc400880010042) (w 0x28c0094035800e 0x213a01ac011006a 0x111c01f8029015a 0x11c00383f5099a)) (q (w 0x840098b990002 0x168401a804f0022 0xe345c840298022 0xfd425f803f0066) (w 0x402380130002 0xd40088021009e 0xa600885a10052 0x19640fb804f00dd))) (q (q (w 0x440098b990067 0x5c00380290d96 0x2edc35540098012 0x1d7c07083db00fa) (w 0x1dac3b18013000a 0x1600385130be2 0x291409a809f0f3d 0x64289861d001e)) (q (w 0x1c01f855f10f6 0x160278021000a 0x29b401283ad132d 0x44368027008a) (w 0x2bcc1b686610026 0x1d143a0826306b6 0x13c00287310e72 0x740f84005800e)))) (q (q (q (w 0x1d94376893f0ebe 0x152008c5130be2 0x160028001035a 0x30445583dd0829) (w 0x7c01f8331103e 0x180c05680bb00f6 0x44294802d0682 0x1dbc3b387610316)) (q (w 0x4c00087650ec6 0x13c0028009000e 0x10e400140118042 0x16404d831503da) (w 0x1c443e1879f0f22 0x1c06480ad0f6a 0xe0568001035a 0x18ac3d5802b1099))) (q (q (w 0x2e400187a10dfa 0x14a42a180150372 0xb2001c001000e 0x6452287bd092a) (w 0xc03d803f001e 0x21ec289861d0002 0x2400880070abe 0xe010804f000a)) (q (w 0x13f418a81bf0015 0x1cec3728af90e6a 0x10da005c55f10be 0xfc19880c107d2) (w 0x6b4005807b0072 0x1cec37280130002 0x1cf439b87450e7e 0x240018739000e)))))))) (q (q (q (w 0xe010804f000a 0x150c0008023000d 0x6000805c800b 0x62c00281ab1099) (w 0x150c32c80010dae 0x1a4294846d03ea 0x1b1c52886df0062 0x1c02780030d96)) (q (w 0x4a000ca4b002e 0x1cec0174003977e 0x16c25440058dca 0x21ec32b804d03ee) (w 0x17ac2b186ab0abe 0x14843558005000e 0xc0098b99000e 0xcc36540038002))) (q (w 0x4c0038b990006 0x49401e40038002 0x5c00080130006 0xd0036) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h95 h97 h107 h110 h114 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u122 := (R (R u126 (R (R (R Z3226 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3227 u94 94) u110 110) u125 125) 126) u128 128)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1208 u20 20) u22 22),Z2265,Z3784⟩,⟨(R Z402 u70 70),Z1447,(R (R Z2645 u119 119) u123 123),Z3921⟩,⟨(R u13 Z637 13),(R u98 Z1837 98),(R u126 (R u122 Z3003 122) 126),Z4005⟩,⟨(R u82 Z907 82),Z2051,Z3539,Z4099⟩⟩,⟨⟨(R u65 Z116 65),Z1251,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3828⟩,⟨(R Z455 u77 77),(R u127 (R u95 Z1598 95) 127),Z2692,(R Z3941 u14 14)⟩,⟨(R u95 Z767 95),Z1887,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4025⟩,⟨Z962,(R u107 Z2093 107),Z3603,Z4133⟩⟩,⟨⟨(R Z191 u66 66),Z1349,Z2459,Z3866⟩,⟨(R u107 Z542 107),(R u34 Z1726 34),(R u118 Z2782 118),Z3961⟩,⟨Z807,Z1958,Z3328,Z4046⟩,⟨Z1021,(R u122 (R u98 Z2157 98) 122),Z3644,Z4159⟩⟩,⟨⟨Z330,Z1413,(R (R Z2539 u97 97) u114 114),Z3901⟩,⟨Z592,(R u107 Z1790 107),(R (R Z2910 u119 119) u128 128),Z3981⟩,⟨Z824,Z2019,Z3464,Z4069⟩,⟨(R (R Z1151 u31 31) u55 55),Z2240,Z3735,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1224,Z2269,Z3793⟩,⟨Z406,(R u13 Z1464 13),Z2653,Z3925⟩,⟨(R (R (R Z720 u77 77) u94 94) u110 110),(R u98 Z1841 98),Z3071,Z4009⟩,⟨Z934,Z2055,Z3545,Z4108⟩⟩,⟨⟨(R u65 Z126 65),Z1277,(R u63 Z2385 63),Z3832⟩,⟨(R Z509 u66 66),(R u30 Z1617 30),(R Z2696 u114 114),(R Z3945 u14 14)⟩,⟨Z783,Z1898,(R u63 Z3272 63),Z4030⟩,⟨Z967,(R u107 Z2102 107),Z3616,Z4138⟩⟩,⟨⟨Z300,(R (R Z1366 u31 31) u59 59),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3881⟩,⟨(R u107 Z548 107),(R u98 Z1739 98),(R u126 (R u118 Z2794 118) 126),Z3965⟩,⟨Z812,(R Z1983 u55 55),Z3339,Z4051⟩,⟨(R (R Z1048 u5 5) u22 22),(R u107 Z2200 107),Z3670,Z4165⟩⟩,⟨⟨Z336,Z1429,Z2597,Z3906⟩,⟨Z599,Z1799,(R (R (R Z2935 u58 58) u59 59) u61 61),Z3985⟩,⟨(R u18 (R u1 Z836 1) 18),Z2028,Z3489,Z4074⟩,⟨(R u95 Z1160 95),(R Z2247 u43 43),Z3745,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1228,(R u13 Z2283 13),Z3803⟩,⟨(R u1 Z421 1),(R u127 (R u95 Z1583 95) 127),(R Z2673 u20 20),Z3931⟩,⟨Z724,Z1855,(R (R Z3094 u58 58) u59 59),Z4013⟩,⟨(R Z938 u20 20),Z2060,Z3560,Z4112⟩⟩,⟨⟨(R u65 Z130 65),Z1285,(R u63 Z2398 63),Z3839⟩,⟨Z515,(R u95 Z1637 95),(R (R (R Z2722 u54 54) u55 55) u61 61),(R Z3951 u14 14)⟩,⟨Z787,Z1905,Z3318,Z4035⟩,⟨(R u82 Z999 82),(R Z2115 u97 97),Z3620,Z4145⟩⟩,⟨⟨Z310,Z1375,Z2488,Z3885⟩,⟨(R u107 Z557 107),(R Z1768 u43 43),Z2878,Z3971⟩,⟨Z816,(R (R Z2005 u111 111) u119 119),Z3422,Z4057⟩,⟨Z1074,(R (R u107 Z2218 107) u111 111),Z3688,Z1074⟩⟩,⟨⟨Z345,Z1436,(R (R Z2616 u55 55) u59 59),Z3912⟩,⟨Z613,(R u34 Z1811 34),(R u122 Z2948 122),Z3989⟩,⟨(R u82 (R u65 Z862 65) 82),Z2040,Z3496,Z4079⟩,⟨(R u95 Z1172 95),(R u107 Z2254 107),Z3758,(R u95 Z1172 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1234,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3809⟩,⟨(R u65 Z441 65),(R u127 (R u95 Z1592 95) 127),Z2681,Z3936⟩,⟨(R u13 Z735 13),Z1880,(R u122 Z3113 122),Z4019⟩,⟨Z951,Z2083,Z3577,Z4128⟩⟩,⟨⟨Z184,(R u122 (R u82 Z1329 82) 122),Z2446,Z3859⟩,⟨Z524,(R u34 (R u1 Z1663 1) 34),(R u118 Z2733 118),(R Z3956 u14 14)⟩,⟨Z797,(R u34 (R u6 Z1923 6) 34),Z3323,Z4041⟩,⟨(R u82 Z1009 82),(R u34 Z2135 34),Z3637,Z4154⟩⟩,⟨⟨Z320,Z1394,Z2513,Z3897⟩,⟨Z572,Z1779,(R Z2884 u55 55),Z3976⟩,⟨Z820,(R (R Z2010 u111 111) u119 119),Z3446,Z4062⟩,⟨Z1130,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3706,Z1130⟩⟩,⟨⟨Z362,Z1440,(R (R Z2641 u119 119) u123 123),Z3916⟩,⟨Z617,(R u98 Z1827 98),(R u122 Z2994 122),Z3997⟩,⟨(R u82 Z901 82),Z2044,Z3517,Z4091⟩,⟨Z1191,(R u107 Z2258 107),Z3763,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1218,Z2266,Z3787⟩,⟨(R Z403 u70 70),(R u30 Z1452 30),(R (R Z2646 u119 119) u123 123),Z3922⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),(R u98 Z1838 98),(R u126 (R u122 Z3004 122) 126),Z4006⟩,⟨(R u82 Z910 82),Z2052,Z3540,Z4104⟩⟩,⟨⟨(R u65 Z117 65),Z1254,Z2330,Z3829⟩,⟨Z486,(R u127 (R u95 Z1599 95) 127),Z2693,(R Z3942 u14 14)⟩,⟨(R (R Z772 u77 77) u111 111),Z1892,(R u63 Z3269 63),Z4026⟩,⟨Z963,(R u107 Z2094 107),Z3613,Z4135⟩⟩,⟨⟨(R u65 Z232 65),Z1355,Z2460,Z3868⟩,⟨(R u107 Z545 107),(R u34 (R Z1729 u2 2) 34),(R u126 (R u118 Z2787 118) 126),Z3962⟩,⟨Z808,(R Z1979 u55 55),Z3333,Z4047⟩,⟨Z1023,(R u98 Z2158 98),Z3649,Z4160⟩⟩,⟨⟨Z331,Z1423,(R u34 (R u18 Z2551 18) 34),Z3902⟩,⟨Z593,Z1791,Z2912,Z3982⟩,⟨Z827,Z2020,Z3465,Z4070⟩,⟨(R (R Z1153 u31 31) u55 55),Z2241,Z3738,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1225,Z2275,Z3794⟩,⟨(R u13 (R u1 Z411 1) 13),(R (R (R Z1498 u77 77) u94 94) u125 125),Z2655,Z3926⟩,⟨(R (R (R (R Z721 u70 70) u77 77) u94 94) u110 110),Z1850,Z3091,Z4010⟩,⟨Z935,Z2056,Z3546,Z4109⟩⟩,⟨⟨(R u65 Z127 65),Z1280,(R u63 Z2390 63),Z3833⟩,⟨(R Z510 u66 66),(R u30 Z1620 30),(R Z2699 u114 114),(R Z3946 u14 14)⟩,⟨Z784,(R Z1900 u97 97),(R u63 Z3273 63),Z4031⟩,⟨Z969,(R u107 Z2103 107),Z3617,Z4139⟩⟩,⟨⟨Z305,(R (R Z1367 u31 31) u59 59),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3882⟩,⟨(R u107 Z551 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 (R u118 Z2799 118) 126),Z3966⟩,⟨Z813,(R Z1984 u55 55),Z3341,Z4053⟩,⟨Z1058,(R u107 Z2205 107),Z3680,Z1058⟩⟩,⟨⟨Z341,Z1430,Z2598,Z3908⟩,⟨Z604,(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨(R u18 (R u1 Z838 1) 18),Z2029,Z3491,Z4075⟩,⟨Z1161,(R u107 Z2250 107),Z3747,Z1161⟩⟩⟩,⟨⟨⟨Z88,Z1229,(R u13 Z2285 13),Z3805⟩,⟨(R u13 (R u1 Z423 1) 13),(R u127 (R u95 Z1586 95) 127),Z2678,Z3932⟩,⟨(R u13 Z725 13),Z1860,(R Z3096 u59 59),Z4014⟩,⟨(R Z940 u20 20),Z2063,Z3572,Z4124⟩⟩,⟨⟨Z139,Z1286,(R u63 Z2402 63),Z3841⟩,⟨Z517,(R u95 Z1638 95),(R (R (R Z2724 u54 54) u55 55) u61 61),(R Z3952 u14 14)⟩,⟨Z794,(R u34 Z1906 34),Z3319,Z4036⟩,⟨(R u82 Z1000 82),Z2117,Z3632,Z4147⟩⟩,⟨⟨Z317,(R u95 Z1379 95),Z2499,Z3886⟩,⟨(R u107 Z558 107),(R Z1770 u43 43),(R (R Z2880 u54 54) u55 55),Z3972⟩,⟨Z817,(R Z2006 u111 111),Z3424,Z4059⟩,⟨(R u118 (R u82 Z1109 82) 118),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3697,(R u118 (R u82 Z1109 82) 118)⟩⟩,⟨⟨Z346,Z1437,(R (R Z2619 u55 55) u59 59),Z3913⟩,⟨Z614,(R u34 Z1812 34),Z2958,Z3991⟩,⟨(R u82 (R u65 Z864 65) 82),Z2041,Z3498,Z4083⟩,⟨(R Z1178 u119 119),(R u107 Z2255 107),Z3760,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R (R (R Z2324 u77 77) u110 110) u111 111),Z3823⟩,⟨(R u65 Z446 65),(R u127 (R u95 Z1594 95) 127),Z2682,Z3937⟩,⟨(R Z749 u31 31),Z1881,Z3117,Z4020⟩,⟨Z952,(R Z2086 u43 43),Z3578,Z4129⟩⟩,⟨⟨Z185,(R u122 (R u82 Z1334 82) 122),Z2453,Z3860⟩,⟨Z529,(R u34 (R u1 Z1666 1) 34),(R u118 Z2736 118),(R Z3957 u14 14)⟩,⟨Z804,(R u98 Z1932 98),Z3324,Z4042⟩,⟨(R u82 Z1010 82),(R u98 Z2145 98),Z3639,Z4155⟩⟩,⟨⟨(R Z322 u5 5),Z1400,Z2525,Z3898⟩,⟨Z575,(R u107 Z1780 107),(R u118 Z2897 118),Z3977⟩,⟨Z821,Z2011,Z3460,Z4063⟩,⟨Z1132,Z2223,Z3725,Z1132⟩⟩,⟨⟨Z399,Z1441,(R (R Z2642 u119 119) u123 123),(R Z3918 u14 14)⟩,⟨(R u13 Z630 13),(R u98 Z1828 98),(R u122 Z2995 122),Z3998⟩,⟨(R u82 Z902 82),Z2045,Z3524,Z4093⟩,⟨Z1192,(R u107 Z2259 107),Z3764,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1222,Z2267,Z3789⟩,⟨Z404,(R u30 (R u13 Z1453 13) 30),Z2647,Z3923⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u98 Z1839 98),(R u126 (R u122 Z3010 122) 126),Z4007⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2053,Z3542,Z4105⟩⟩,⟨⟨(R u65 Z118 65),(R Z1256 u26 26),Z2331,Z3830⟩,⟨Z497,(R u95 Z1600 95),(R Z2694 u114 114),(R Z3943 u14 14)⟩,⟨Z777,Z1893,(R u63 Z3270 63),Z4028⟩,⟨Z964,Z2096,Z3614,Z4136⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1363 u31 31) u59 59),Z2479,Z3875⟩,⟨Z546,(R u98 Z1735 98),(R u126 (R u118 Z2788 118) 126),Z3963⟩,⟨Z809,Z1980,Z3335,Z4048⟩,⟨Z1038,(R u122 (R u98 Z2163 98) 122),Z3651,Z4162⟩⟩,⟨⟨Z333,Z1427,(R u34 (R u18 Z2557 18) 34),Z3903⟩,⟨Z594,(R u107 Z1792 107),(R (R (R Z2933 u58 58) u59 59) u61 61),Z3983⟩,⟨Z828,Z2021,Z3467,Z4071⟩,⟨(R (R Z1154 u31 31) u55 55),Z2242,Z3739,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1226,Z2276,Z3799⟩,⟨(R u13 (R u1 Z417 1) 13),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R Z2670 u20 20),Z3928⟩,⟨(R (R (R (R Z722 u70 70) u77 77) u94 94) u110 110),Z1852,(R (R Z3092 u58 58) u59 59),Z4011⟩,⟨Z936,Z2057,Z3553,Z4110⟩⟩,⟨⟨(R u65 Z128 65),Z1282,(R u63 Z2392 63),Z3835⟩,⟨Z512,Z1623,Z2700,(R Z3947 u14 14)⟩,⟨Z785,(R Z1901 u97 97),(R u63 Z3274 63),Z4032⟩,⟨(R u82 Z997 82),(R u107 Z2106 107),Z3618,Z4141⟩⟩,⟨⟨Z308,(R u95 Z1372 95),(R (R Z2486 u111 111) u128 128),Z3883⟩,⟨(R u107 Z554 107),Z1746,(R u118 (R Z2802 u114 114) 118),Z3967⟩,⟨Z814,Z1988,Z3382,Z4055⟩,⟨Z1069,(R u107 Z2211 107),Z3684,Z1069⟩⟩,⟨⟨Z342,Z1432,Z2610,Z3909⟩,⟨Z611,(R u34 Z1801 34),(R u122 Z2946 122),Z3987⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,Z3493,Z4076⟩,⟨(R u95 Z1166 95),(R u107 Z2252 107),Z3749,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1232,(R u13 Z2294 13),Z3806⟩,⟨(R u13 (R u1 Z424 1) 13),(R u127 (R u95 Z1588 95) 127),Z2679,Z3934⟩,⟨(R u13 Z726 13),Z1866,(R u122 Z3111 122),Z4017⟩,⟨(R Z941 u20 20),Z2064,Z3574,Z4125⟩⟩,⟨⟨Z159,(R u82 Z1322 82),Z2435,Z3854⟩,⟨Z518,(R u95 Z1640 95),(R (R Z2726 u55 55) u61 61),(R Z3953 u14 14)⟩,⟨Z795,(R u34 Z1910 34),Z3320,Z4038⟩,⟨(R u82 Z1007 82),(R u34 Z2122 34),Z3633,Z4149⟩⟩,⟨⟨Z318,(R u95 Z1384 95),Z2511,Z3895⟩,⟨Z559,(R u107 Z1777 107),(R (R Z2881 u54 54) u55 55),Z3973⟩,⟨Z818,(R (R Z2008 u111 111) u119 119),Z3432,Z4060⟩,⟨(R u118 (R u82 Z1115 82) 118),(R (R u107 Z2220 107) u123 123),Z3703,(R u118 (R u82 Z1115 82) 118)⟩⟩,⟨⟨Z347,Z1438,(R (R Z2620 u55 55) u59 59),Z3914⟩,⟨Z615,(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),Z3993⟩,⟨(R u82 (R u65 Z866 65) 82),Z2042,Z3500,Z4085⟩,⟨Z1182,(R u107 Z2256 107),Z3761,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1247,(R (R (R (R Z2325 u77 77) u110 110) u111 111) u125 125),Z3826⟩,⟨(R u65 Z447 65),(R u127 (R u95 Z1595 95) 127),Z2690,Z3938⟩,⟨(R u95 Z756 95),Z1882,(R (R Z3122 u123 123) u128 128),Z4022⟩,⟨Z953,(R Z2088 u43 43),Z3579,Z4130⟩⟩,⟨⟨(R Z189 u66 66),Z1341,Z2456,Z3861⟩,⟨(R Z534 u43 43),(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),(R Z3958 u14 14)⟩,⟨Z805,(R u118 (R u98 Z1937 98) 118),Z3325,Z4044⟩,⟨(R u82 Z1011 82),(R u122 (R u98 Z2151 98) 122),Z3641,Z4156⟩⟩,⟨⟨(R Z323 u5 5),Z1401,(R (R Z2537 u97 97) u114 114),Z3899⟩,⟨Z588,(R u107 Z1781 107),(R u118 Z2898 118),Z3978⟩,⟨Z822,Z2013,Z3462,Z4065⟩,⟨Z1135,Z2235,Z3726,Z1135⟩⟩,⟨⟨(R Z400 u70 70),Z1443,(R Z2643 u119 119),Z3919⟩,⟨(R u13 Z631 13),(R u98 Z1829 98),(R u126 (R u122 Z2997 122) 126),Z3999⟩,⟨(R u82 Z903 82),Z2046,Z3536,Z4095⟩,⟨Z1202,Z2261,Z3765,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,Z2268,Z3792⟩,⟨(R Z405 u70 70),(R u30 (R u13 Z1455 13) 30),Z2652,Z3924⟩,⟨(R (R (R Z719 u70 70) u77 77) u110 110),(R u98 Z1840 98),(R u122 (R Z3015 u114 114) 122),Z4008⟩,⟨Z917,Z2054,Z3543,Z4106⟩⟩,⟨⟨(R u65 Z125 65),(R Z1260 u26 26),(R (R Z2354 u14 14) u62 62),Z3831⟩,⟨Z498,Z1606,(R Z2695 u114 114),(R Z3944 u14 14)⟩,⟨Z782,Z1894,(R u63 Z3271 63),Z4029⟩,⟨Z966,Z2097,Z3615,Z4137⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u31 31) u59 59),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3880⟩,⟨(R u107 Z547 107),(R u98 Z1736 98),(R u126 (R u118 Z2793 118) 126),Z3964⟩,⟨Z810,(R Z1982 u55 55),Z3337,Z4050⟩,⟨(R (R Z1044 u5 5) u22 22),(R u107 Z2198 107),Z3668,Z4163⟩⟩,⟨⟨Z335,Z1428,Z2594,Z3904⟩,⟨Z597,(R Z1795 u97 97),(R (R (R Z2934 u58 58) u59 59) u61 61),Z3984⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,Z3488,Z4073⟩,⟨(R (R Z1155 u31 31) u55 55),Z2243,Z3742,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,Z2281,Z3800⟩,⟨(R u1 Z420 1),(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R Z2671 u20 20),Z3930⟩,⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z1854,(R (R Z3093 u58 58) u59 59),Z4012⟩,⟨Z937,Z2059,Z3559,Z4111⟩⟩,⟨⟨(R u65 Z129 65),Z1283,(R u63 Z2396 63),Z3837⟩,⟨Z513,(R Z1631 u31 31),(R (R (R Z2721 u54 54) u55 55) u61 61),(R Z3949 u14 14)⟩,⟨Z786,(R Z1903 u97 97),Z3317,Z4034⟩,⟨(R u82 Z998 82),Z2109,Z3619,Z4143⟩⟩,⟨⟨Z309,(R u95 Z1373 95),(R (R Z2487 u110 110) u128 128),Z3884⟩,⟨(R u107 Z556 107),Z1765,Z2859,Z3969⟩,⟨Z815,Z1997,Z3390,Z4056⟩,⟨Z1070,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3686,Z1070⟩⟩,⟨⟨Z344,Z1433,(R (R Z2615 u55 55) u59 59),Z3910⟩,⟨Z612,(R u34 Z1802 34),(R u122 Z2947 122),Z3988⟩,⟨(R u82 (R u65 Z859 65) 82),Z2039,Z3495,Z4077⟩,⟨(R u95 Z1169 95),(R u107 Z2253 107),Z3756,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1233,(R Z2297 u61 61),Z3808⟩,⟨(R u1 Z426 1),(R u127 (R u95 Z1589 95) 127),Z2680,Z3935⟩,⟨Z729,(R Z1877 u5 5),(R u122 Z3112 122),Z4018⟩,⟨Z950,Z2070,Z3575,Z4127⟩⟩,⟨⟨Z172,(R u122 (R u82 Z1323 82) 122),Z2444,Z3858⟩,⟨Z520,(R (R Z1658 u94 94) u128 128),(R u118 Z2732 118),(R Z3955 u14 14)⟩,⟨Z796,(R u34 Z1916 34),Z3322,Z4040⟩,⟨(R u82 Z1008 82),(R u34 Z2128 34),Z3635,Z4153⟩⟩,⟨⟨Z319,(R Z1391 u123 123),Z2512,(R Z3896 u14 14)⟩,⟨Z565,Z1778,(R (R Z2883 u54 54) u55 55),Z3975⟩,⟨Z819,(R (R Z2009 u111 111) u119 119),Z3439,Z4061⟩,⟨Z1129,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3704,Z1129⟩⟩,⟨⟨Z353,Z1439,Z2630,Z3915⟩,⟨Z616,(R u98 Z1826 98),(R u126 (R u122 Z2992 122) 126),Z3994⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2043,Z3505,Z4087⟩,⟨Z1190,(R u107 Z2257 107),Z3762,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1248,(R (R (R (R Z2326 u77 77) u110 110) u111 111) u125 125),Z3827⟩,⟨(R u65 Z452 65),(R u127 (R u95 Z1597 95) 127),Z2691,(R Z3940 u14 14)⟩,⟨(R u95 Z758 95),Z1886,(R u63 Z3235 63),Z4024⟩,⟨Z961,(R u107 Z2091 107),Z3601,Z4131⟩⟩,⟨⟨(R Z190 u66 66),Z1343,Z2458,Z3864⟩,⟨(R Z536 u43 43),(R u34 (R u1 Z1669 1) 34),(R u126 (R u118 Z2781 118) 126),(R Z3959 u14 14)⟩,⟨Z806,(R u118 (R u98 Z1943 98) 118),Z3327,Z4045⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),Z3642,Z4158⟩⟩,⟨⟨Z328,Z1404,(R (R Z2538 u97 97) u114 114),Z3900⟩,⟨Z590,(R u107 Z1789 107),(R u118 Z2901 118),Z3979⟩,⟨Z823,Z2016,Z3463,Z4067⟩,⟨Z1141,Z2236,Z3733,Z1141⟩⟩,⟨⟨(R Z401 u70 70),Z1445,(R Z2644 u123 123),Z3920⟩,⟨(R u13 Z634 13),(R u98 Z1836 98),(R u126 (R u122 Z2998 122) 126),Z4000⟩,⟨(R u82 Z906 82),Z2047,Z3538,Z4097⟩,⟨(R (R Z1205 u20 20) u22 22),Z2262,Z3774,(R (R Z1205 u20 20) u22 22)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
