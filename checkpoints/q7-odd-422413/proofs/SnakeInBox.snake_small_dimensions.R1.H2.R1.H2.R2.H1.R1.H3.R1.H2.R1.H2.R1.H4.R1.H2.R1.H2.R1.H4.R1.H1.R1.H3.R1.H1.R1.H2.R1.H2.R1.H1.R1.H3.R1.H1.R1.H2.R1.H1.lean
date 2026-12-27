import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2567521 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 1468229558850871302) (lf 136905641320629) (lf 17314234374)) (node (lf 121508719730843) (lf 133055269994707) (lf 3473719) (lf 121508719730843)) (node (lf 129205167055019) (lf 53332555816989) (lf 3277173) (lf 129205167055019)) (node (lf 101167352135846) (lf 1908841) (lf 113261912113206) (lf 101167352135846))) (node (node (lf 3422740499) (lf 120410416455883) (lf 1711436585663037532) (lf 3422740499)) (node (lf 87971601760398) (lf 14832803989) (lf 3408207) (lf 87971601760398)) (node (lf 166030416928810) (lf 139103053766813) (lf 3441023) (lf 166030416928810)) (node (lf 136901614182553) (lf 1630362445917274154) (lf 136351925076026) (lf 136901614182553))) (node (node (lf 118209782161559) (lf 15906611405) (lf 138555110064352) (lf 118209782161559)) (node (lf 30239724199943) (lf 53332287348821) (lf 3244381) (lf 30239724199943)) (node (lf 11289668611578937106450) (lf 6376054815) (lf 138548666662936) (lf 11289668611578937106450)) (node (lf 103366643826858) (lf 139104127639757) (lf 131955220676686) (lf 103366643826858))) (node (node (lf 50029859676187) (lf 7584096333) (lf 3473695) (lf 50029859676187)) (node (lf 12416524455) (lf 51133398278171) (lf 3178857) (lf 12416524455)) (node (lf 12685090997) (lf 16242229475) (lf 102265185058846) (lf 12685090997)) (node (lf 4228341815) (lf 1666395090623021106) (lf 136354475212896) (lf 4228341815)))) (node (node (node (lf 1269903) (lf 127008023109831) (lf 2039929) (lf 1269903)) (node (lf 1302559) (lf 5973385299) (lf 3391803) (lf 1302559)) (node (lf 4094009387) (lf 68725987057741) (lf 3408249) (lf 4094009387)) (node (lf 1515577) (lf 1621357445551800360) (lf 128655075131446) (lf 1515577))) (node (node (lf 116560313417877) (lf 129207314800843) (lf 16980549869) (lf 116560313417877)) (node (lf 123705863954585) (lf 47834326425623) (lf 3359063) (lf 123705863954585)) (node (lf 96218744414351) (lf 9298167940976811344028) (lf 85772107743256) (lf 96218744414351)) (node (lf 1531963) (lf 129758144512170) (lf 1785946) (lf 1531963))) (node (node (lf 117659959230615) (lf 1504253957890457670) (lf 3326211) (lf 117659959230615)) (node (lf 127005338443943) (lf 66526963769429) (lf 3440993) (lf 127005338443943)) (node (lf 133603213631667) (lf 15101305049) (lf 113260167282716) (lf 133603213631667)) (node (lf 1548349) (lf 1135039063399170220) (lf 123159664394326) (lf 1548349))) (node (node (lf 50031738740763) (lf 50033618231379) (lf 3309861) (lf 50031738740763)) (node (lf 15637881001) (lf 12765570287955624935450) (lf 3391851) (lf 15637881001)) (node (lf 16443220149) (lf 1612345848116297798) (lf 119857371365406) (lf 16443220149)) (node (lf 4228309023) (lf 134156727894226) (lf 133056342933606) (lf 4228309023)))) (node (node (node (lf 1663131) (lf 14564270279) (lf 1693419988130136120) (lf 1663131)) (node (lf 1288081174635470874) (lf 7852433429) (lf 3178821) (lf 1288081174635470874)) (node (lf 12684992683) (lf 123709890978005) (lf 3219847) (lf 12684992683)) (node (lf 66524279119897) (lf 136904835915945) (lf 1523770) (lf 66524279119897))) (node (node (lf 47832447000599) (lf 1679437) (lf 778303) (lf 47832447000599)) (node (lf 160532187676712) (lf 12617996332616565440534) (lf 3490135) (lf 160532187676712)) (node (lf 96768768655502) (lf 6510338139) (lf 1245208) (lf 96768768655502)) (node (lf 11584834534455804051498) (lf 68727060930667) (lf 1966192) (lf 11584834534455804051498))) (node (node (lf 119309428072601) (lf 13893189774) (lf 3514795) (lf 119309428072601)) (node (lf 126455515512999) (lf 136903762043093) (lf 3162467) (lf 126455515512999)) (node (lf 1482805) (lf 123709823844512) (lf 126454307012636) (lf 1482805)) (node (lf 68723570810909) (lf 16175145137) (lf 123159932829786) (lf 68723570810909))) (node (node (lf 120407194837147) (lf 12470404365078758055954) (lf 3408175) (lf 120407194837147)) (node (lf 58827831894059) (lf 990912328639266970) (lf 3375473) (lf 58827831894059)) (node (lf 11437260579666835947558) (lf 128108608643271) (lf 131951999451166) (lf 11437260579666835947558)) (node (lf 1745097) (lf 133605831098546) (lf 138554169589866) (lf 1745097)))) (node (node (node (lf 13892837519) (lf 1663051) (lf 16712016057) (lf 13892837519)) (node (lf 88521357615247) (lf 14295916693) (lf 3293509) (lf 88521357615247)) (node (lf 15906349229) (lf 139103053766869) (lf 3441021) (lf 15906349229)) (node (lf 101717107875993) (lf 1925227) (lf 126456320278586) (lf 101717107875993))) (node (node (lf 47830836371463) (lf 893005) (lf 2072801) (lf 47830836371463)) (node (lf 12081004712) (lf 972895731106496662) (lf 3440987) (lf 12081004712)) (node (lf 131953275011240) (lf 6376087639) (lf 123155503644696) (lf 131953275011240)) (node (lf 103916399648939) (lf 13429734148749316948012) (lf 119860592590926) (lf 103916399648939))) (node (node (lf 972878685320454292) (lf 7583948877) (lf 3326235) (lf 972878685320454292)) (node (lf 3825541159) (lf 136903762043081) (lf 3408231) (lf 3825541159)) (node (lf 12416622771) (lf 194621209362531) (lf 136349911810076) (lf 12416622771)) (node (lf 103916399599773) (lf 63228563054643) (lf 138553095848026) (lf 103916399599773))) (node (node (lf 12550660251) (lf 133605092925651) (lf 3309875) (lf 12550660251)) (node (lf 129204361732267) (lf 1810525) (lf 3391859) (lf 129204361732267)) (node (lf 101717107957927) (lf 127558852821190) (lf 102266258800686) (lf 101717107957927)) (node (lf 56630687948871) (lf 68727597867061) (lf 138555109113976) (lf 56630687948871))))) (node (node (node (node (lf 2617434119) (lf 118211393167559) (lf 139104664576181) (lf 2617434119)) (node (lf 121508719763613) (lf 133055538430163) (lf 3506487) (lf 121508719763613)) (node (lf 15772016811) (lf 68725718605853) (lf 3309941) (lf 15772016811)) (node (lf 101167352135830) (lf 66528037642343) (lf 117659958689846) (lf 101167352135830))) (node (node (lf 5570224147) (lf 129206509478091) (lf 1711436585663037500) (lf 5570224147)) (node (lf 87421510402190) (lf 16443416725) (lf 3457359) (lf 87421510402190)) (node (lf 166030416928806) (lf 123709890928797) (lf 3473791) (lf 166030416928806)) (node (lf 833265998702641304) (lf 1630361895557480490) (lf 138550948364346) (lf 833265998702641304))) (node (node (lf 118209782210711) (lf 1062970472097464460) (lf 3162371) (lf 118209782210711)) (node (lf 56628540203047) (lf 66526963769431) (lf 3318163) (lf 56628540203047)) (node (lf 102816619602099) (lf 6375989279) (lf 86871887822876) (lf 102816619602099)) (node (lf 103366643826842) (lf 139104127639725) (lf 136353267253326) (lf 103366643826842))) (node (node (lf 50031738724379) (lf 794701) (lf 3490079) (lf 50031738724379)) (node (lf 15637749927) (lf 50033349713947) (lf 3211625) (lf 15637749927)) (node (lf 12416622741) (lf 16242262243) (lf 1294366) (lf 12416622741)) (node (lf 4228341807) (lf 134706483716275) (lf 138553498501216) (lf 4228341807)))) (node (node (node (lf 1400975) (lf 117661570236615) (lf 66528306077785) (lf 1400975)) (node (lf 34636696870935) (lf 6241820755) (lf 3522875) (lf 34636696870935)) (node (lf 7315234859) (lf 68725987057693) (lf 3424633) (lf 7315234859)) (node (lf 66524279136309) (lf 132506789404873) (lf 131953610063926) (lf 66524279136309))) (node (node (lf 1237015) (lf 14698537163) (lf 16980484285) (lf 1237015)) (node (lf 123705863938201) (lf 12617996333166656897094) (lf 3408215) (lf 123705863938201)) (node (lf 792729753094504590) (lf 9298167940976811278492) (lf 86871619387416) (lf 792729753094504590)) (node (lf 33539064487963) (lf 129758144315562) (lf 1835104) (lf 33539064487963))) (node (node (lf 117659959279767) (lf 113813078204559) (lf 3350935) (lf 117659959279767)) (node (lf 127005875314855) (lf 66526426865689) (lf 3490145) (lf 127005875314855)) (node (lf 102266796671155) (lf 123709890961569) (lf 117658213859356) (lf 102266796671155)) (node (lf 68723570860085) (lf 1974385) (lf 131955757547606) (lf 68723570860085))) (node (node (lf 10404369013426366930962) (lf 63228026200147) (lf 3326245) (lf 10404369013426366930962)) (node (lf 1400875) (lf 12765570287405265141786) (lf 3457387) (lf 1400875)) (node (lf 1499191) (lf 1612345848116297766) (lf 123155906297886) (lf 1499191)) (node (lf 4228243487) (lf 134156727894194) (lf 138553901154406) (lf 4228243487)))) (node (node (node (lf 1663147) (lf 15638012103) (lf 1693419987324829752) (lf 1663147)) (node (lf 1288081174635470870) (lf 14564368595) (lf 3195205) (lf 1288081174635470870)) (node (lf 15906218155) (lf 123709890977997) (lf 3375485) (lf 15906218155)) (node (lf 66524279021593) (lf 1080992019110232232) (lf 113262180548666) (lf 66524279021593))) (node (node (lf 30238650327059) (lf 630859) (lf 25636356158) (lf 30238650327059)) (node (lf 1417385) (lf 118211661586583) (lf 3539287) (lf 1417385)) (node (lf 96218677297294) (lf 6510338135) (lf 113259898847256) (lf 96218677297294)) (node (lf 11584834534455804051482) (lf 68726792478765) (lf 1982578) (lf 11584834534455804051482))) (node (node (lf 828750302635278484) (lf 13893157006) (lf 3547567) (lf 828750302635278484)) (node (lf 126456052383911) (lf 119311441764505) (lf 3309923) (lf 126456052383911)) (node (lf 4094074931) (lf 1859683) (lf 128653330300956) (lf 4094074931)) (node (lf 68723570745373) (lf 132506990739632) (lf 126458467762266) (lf 68723570745373))) (node (node (lf 12550643867) (lf 12470512451469814947858) (lf 3440943) (lf 12550643867)) (node (lf 1342104577880981547) (lf 120960977617050) (lf 3457393) (lf 1342104577880981547)) (node (lf 11437260579666835947542) (lf 128108608643239) (lf 133051511095326) (lf 11437260579666835947542)) (node (lf 1745101) (lf 2007157) (lf 136355548954736) (lf 1745101)))) (node (node (node (lf 13892968591) (lf 58829979623499) (lf 1121530463204868280) (lf 13892968591)) (node (lf 88521357582479) (lf 14832836821) (lf 3342661) (lf 88521357582479)) (node (lf 1433647) (lf 121510733455517) (lf 3359103) (lf 1433647)) (node (lf 136901614297257) (lf 59930564976683) (lf 128655343566906) (lf 136901614297257))) (node (node (lf 47832447049751) (lf 7315628109) (lf 2040049) (lf 47832447049751)) (node (lf 1368103) (lf 118761685827734) (lf 3473755) (lf 1368103)) (node (lf 1466419) (lf 6376087631) (lf 128653061865496) (lf 1466419)) (node (lf 103916399648923) (lf 139104396091627) (lf 123159127523406) (lf 103916399648923))) (node (node (lf 1269787) (lf 7584096335) (lf 3359007) (lf 1269787)) (node (lf 7046766631) (lf 119311441666201) (lf 3424615) (lf 7046766631)) (node (lf 12685058227) (lf 194621209395299) (lf 138548935098396) (lf 12685058227)) (node (lf 139100906021037) (lf 1666395641519816786) (lf 126458870415456) (lf 139100906021037))) (node (node (lf 14698143899) (lf 133605361361107) (lf 3359031) (lf 14698143899)) (node (lf 12550774955) (lf 53332555817045) (lf 3424627) (lf 12550774955)) (node (lf 101717107957911) (lf 127558852821158) (lf 1425454) (lf 101717107957911)) (node (lf 47834057990151) (lf 13724918087124272185396) (lf 47834057990151) (lf 47834057990151))))) (node (node (node (node (lf 4764917767) (lf 127007486189767) (lf 134706483601589) (lf 4764917767)) (node (lf 121508719730837) (lf 133055538446547) (lf 3522871) (lf 121508719730837)) (node (lf 15772115115) (lf 68725987057749) (lf 3252619) (lf 15772115115)) (node (lf 101167352037526) (lf 62129454243881) (lf 119858981978166) (lf 101167352037526))) (node (node (lf 5570256915) (lf 129207314784459) (lf 1711436585662906428) (lf 5570256915)) (node (lf 88521357631641) (lf 1761367) (lf 3490127) (lf 88521357631641)) (node (lf 1360121175480811558) (lf 123709890863261) (lf 3506559) (lf 1360121175480811558)) (node (lf 1116994424628740264) (lf 130307900137643) (lf 1687630) (lf 1116994424628740264))) (node (node (lf 100066162573463) (lf 1695823) (lf 3187075) (lf 100066162573463)) (node (lf 10847144907794660253702) (lf 53332287348761) (lf 3375457) (lf 10847144907794660253702)) (node (lf 133602945179827) (lf 1843297) (lf 102265050841116) (lf 133602945179827)) (node (lf 103366643761306) (lf 132507057627309) (lf 138552290541646) (lf 103366643761306))) (node (node (lf 32437673615379) (lf 925793) (lf 3522847) (lf 32437673615379)) (node (lf 12416589993) (lf 12765570287955625001034) (lf 3309929) (lf 12416589993)) (node (lf 16443187381) (lf 1892455) (lf 113260301500446) (lf 16443187381)) (node (lf 4228341791) (lf 134706483585203) (lf 128658296356966) (lf 4228341791)))) (node (node (node (lf 1663119) (lf 126457663258823) (lf 1693419988130267224) (lf 1663119)) (node (lf 1288081172555055126) (lf 7852466261) (lf 3350935) (lf 1288081172555055126)) (node (lf 7315365933) (lf 105180088500219139439820828) (lf 3449251) (lf 7315365933)) (node (lf 66524279136297) (lf 132506789404841) (lf 136351656640566) (lf 66524279136297))) (node (node (lf 30238650343447) (lf 15772278987) (lf 16980353213) (lf 30238650343447)) (node (lf 123156108132508) (lf 12617996333166656897046) (lf 3424599) (lf 123156108132508)) (node (lf 96768768688294) (lf 9298154428528259072156) (lf 100065759117336) (lf 96768768688294)) (node (lf 33539064422427) (lf 129207784521898) (lf 1884262) (lf 33539064422427))) (node (node (lf 10330573028832560988180) (lf 13893189830) (lf 3449251) (lf 10330573028832560988180)) (node (lf 127005875364007) (lf 66526963769369) (lf 3514795) (lf 127005875364007)) (node (lf 133053122248883) (lf 15101304993) (lf 119857237147676) (lf 133053122248883)) (node (lf 68723570860077) (lf 202317723697256) (lf 136353804124246) (lf 68723570860077))) (node (node (lf 10671595675) (lf 63228026216531) (lf 3326247) (lf 10671595675)) (node (lf 32438747504683) (lf 121510733439179) (lf 3309933) (lf 32438747504683)) (node (lf 31339772698647) (lf 1612345848116068390) (lf 126454441230366) (lf 31339772698647)) (node (lf 21743960140) (lf 134156727763122) (lf 131957099724906) (lf 21743960140)))) (node (node (node (lf 13758734477) (lf 15638143177) (lf 16712114361) (lf 13758734477)) (node (lf 10551960982613777399830) (lf 14832804051) (lf 3227973) (lf 10551960982613777399830)) (node (lf 12685025453) (lf 139103322218715) (lf 3391869) (lf 12685025453)) (node (lf 101717107974297) (lf 1117020816129196200) (lf 119859250413626) (lf 101717107974297))) (node (node (lf 47830836371475) (lf 7315497035) (lf 2072825) (lf 47830836371475)) (node (lf 1482921) (lf 118761685926086) (lf 3359067) (lf 1482921)) (node (lf 132503030849709) (lf 6510338127) (lf 117657945423896) (lf 132503030849709)) (node (lf 11584834534455803985946) (lf 68727060930637) (lf 2031736) (lf 11584834534455803985946))) (node (node (lf 972878684850667668) (lf 113813011087502) (lf 3383707) (lf 972878684850667668)) (node (lf 126456052433063) (lf 123709622509769) (lf 3342691) (lf 126456052433063)) (node (lf 7852236853) (lf 63229100089443) (lf 131951865233436) (lf 7852236853)) (node (lf 103916399665309) (lf 1990771) (lf 131956025983066) (lf 103916399665309))) (node (node (lf 14698127515) (lf 12470512453668838203410) (lf 3457327) (lf 14698127515)) (node (lf 102816082665643) (lf 120960977551514) (lf 3482023) (lf 102816082665643)) (node (lf 11437260579666835849238) (lf 128108608413863) (lf 136350046027806) (lf 11437260579666835849238)) (node (lf 14228750536) (lf 68727597867123) (lf 138554572243056) (lf 14228750536)))) (node (node (node (lf 113811198828687) (lf 58829979639883) (lf 2072701) (lf 113811198828687)) (node (lf 87971601793174) (lf 16443449557) (lf 3162439) (lf 87971601793174)) (node (lf 1360121175480811558) (lf 139103053766861) (lf 3383707) (lf 1360121175480811558)) (node (lf 136901614297241) (lf 1630362445917470794) (lf 131953878499386) (lf 136901614297241))) (node (node (lf 100615985504407) (lf 14832738507) (lf 2040033) (lf 100615985504407)) (node (lf 30239724216359) (lf 118211594469526) (lf 3490139) (lf 30239724216359)) (node (lf 32439284441139) (lf 6376087583) (lf 131951596797976) (lf 32439284441139)) (node (lf 102816351084699) (lf 132507057873101) (lf 126457662455886) (lf 102816351084699))) (node (node (lf 17044376608787) (lf 794703) (lf 3408159) (lf 17044376608787)) (node (lf 7046897705) (lf 136903762043033) (lf 3457383) (lf 7046897705)) (node (lf 12148170901) (lf 133606435250403) (lf 95668115193886) (lf 12148170901)) (node (lf 139100906021021) (lf 1666395641519816754) (lf 128657893703776) (lf 139100906021021))) (node (node (lf 120409073901723) (lf 133605361377491) (lf 3408183) (lf 120409073901723)) (node (lf 129205167038635) (lf 53332555817037) (lf 3473779) (lf 129205167038635)) (node (lf 101717107859607) (lf 127558852591782) (lf 102266795671606) (lf 101717107859607)) (node (lf 56630151012359) (lf 13724936101522781667380) (lf 56630151012359) (lf 56630151012359))))) (node (node (node (node (lf 1171597) (lf 127008023060679) (lf 1135043461982617780) (lf 1171597)) (node (lf 8117414155484147122316) (lf 1744981) (lf 3359035) (lf 8117414155484147122316)) (node (lf 1417261) (lf 53332555767837) (lf 3375481) (lf 1417261)) (node (lf 100617260679318) (lf 66527500754985) (lf 123157516910646) (lf 100617260679318))) (node (node (lf 117108525703317) (lf 14698520779) (lf 1711436585126035516) (lf 117108525703317)) (node (lf 123705863954589) (lf 48934106488855) (lf 3162451) (lf 123705863954589)) (node (lf 97318524510375) (lf 9298167940976811344076) (lf 3539327) (lf 97318524510375)) (node (lf 1116994424494424216) (lf 129758144512202) (lf 1753174) (lf 1116994424494424216))) (node (node (lf 117658348617879) (lf 5302214727) (lf 3293443) (lf 117658348617879)) (node (lf 100617059377319) (lf 66526426882073) (lf 3408225) (lf 100617059377319)) (node (lf 133603213615283) (lf 1585320401457348696) (lf 1277980) (lf 133603213615283)) (node (lf 102816283967642) (lf 1135039063399415980) (lf 119861129461846) (lf 102816283967642))) (node (node (lf 50029859659795) (lf 1728595) (lf 3178789) (lf 50029859659795)) (node (lf 15637815465) (lf 12765570287955625000986) (lf 3342697) (lf 15637815465)) (node (lf 12685058197) (lf 57731273482279) (lf 117658348077086) (lf 12685058197)) (node (lf 4228309039) (lf 133605898215603) (lf 131956831289446) (lf 4228309039)))) (node (node (node (lf 1400987) (lf 126458200129735) (lf 1693419988130267192) (lf 1400987)) (node (lf 10551960982613777399830) (lf 7852499029) (lf 3547567) (lf 10551960982613777399830)) (node (lf 11879686315) (lf 105181121517887267174711324) (lf 3187075) (lf 11879686315)) (node (lf 66524279136281) (lf 136904835915977) (lf 138550679928886) (lf 66524279136281))) (node (node (lf 47830836387863) (lf 15772377291) (lf 139104664395965) (lf 47830836387863)) (node (lf 123156108116120) (lf 12617996333166656798742) (lf 3473751) (lf 123156108116120)) (node (lf 96768768688270) (lf 9298167940976408625308) (lf 102264782405656) (lf 96768768688270)) (node (lf 32439015923739) (lf 1941613) (lf 1917034) (lf 32439015923739))) (node (node (lf 101715631349911) (lf 113813011087502) (lf 3482023) (lf 101715631349911)) (node (lf 100067236446375) (lf 123709622509781) (lf 3539297) (lf 100067236446375)) (node (lf 133053390684339) (lf 15101272225) (lf 123155772080156) (lf 133053390684339)) (node (lf 68723570860061) (lf 16175177905) (lf 138552827412566) (lf 68723570860061))) (node (node (lf 102815008792731) (lf 50033618214931) (lf 3309867) (lf 102815008792731)) (node (lf 58827831877675) (lf 120960977617098) (lf 3285391) (lf 58827831877675)) (node (lf 30239992635415) (lf 1612345298024710182) (lf 128653464518686) (lf 30239992635415)) (node (lf 1679561) (lf 1099011914909499570) (lf 136355146301546) (lf 1679561)))) (node (node (node (lf 11745353871) (lf 127557845983430) (lf 16712016089) (lf 11745353871)) (node (lf 88521357615255) (lf 16443416787) (lf 3260741) (lf 88521357615255)) (node (lf 15906250925) (lf 123709890977949) (lf 3416479) (lf 15906250925)) (node (lf 136901614297269) (lf 1117024664621220008) (lf 123157785346106) (lf 136901614297269))) (node (node (lf 30238650327047) (lf 761933) (lf 2072817) (lf 30238650327047)) (node (lf 1482925) (lf 118761685926038) (lf 3391835) (lf 1482925)) (node (lf 132503030849705) (lf 6510338079) (lf 119856968712216) (lf 132503030849705)) (node (lf 11584834533905444192282) (lf 68727060930605) (lf 2064508) (lf 11584834533905444192282))) (node (node (lf 972878685320454294) (lf 6510207053) (lf 3522841) (lf 972878685320454294)) (node (lf 1384489) (lf 123709622509721) (lf 3359079) (lf 1384489)) (node (lf 7852171285) (lf 194620672491619) (lf 133051376877596) (lf 7852171285)) (node (lf 139100906021045) (lf 64329148424243) (lf 136354072559706) (lf 139100906021045))) (node (node (lf 120409073885339) (lf 120410953392339) (lf 3522863) (lf 120409073885339)) (node (lf 11745468587) (lf 120410617757850) (lf 3359091) (lf 11745468587)) (node (lf 11437260579116744491030) (lf 127008828350631) (lf 138549069316126) (lf 11437260579116744491030)) (node (lf 1630279) (lf 68727597867093) (lf 138554706460786) (lf 1630279)))) (node (node (node (lf 1812127763) (lf 1486246157188956235) (lf 68727329235005) (lf 1812127763)) (node (lf 87971601793166) (lf 16443482325) (lf 3342667) (lf 87971601793166)) (node (lf 1360121175480811558) (lf 121510733389981) (lf 3408255) (lf 1360121175480811558)) (node (lf 136901614280857) (lf 1630362445917470762) (lf 133053390143546) (lf 136901614280857))) (node (node (lf 118208171548823) (lf 15906480331) (lf 1974497) (lf 118208171548823)) (node (lf 56628540153895) (lf 1777753) (lf 3539291) (lf 56628540153895)) (node (lf 63225878470707) (lf 6376054863) (lf 136349643374616) (lf 63225878470707)) (node (lf 846779546229620890) (lf 132507057873069) (lf 128656685744206) (lf 846779546229620890))) (node (node (lf 32437673631771) (lf 925775) (lf 3440927) (lf 32437673631771)) (node (lf 11879653543) (lf 1794139) (lf 3506535) (lf 11879653543)) (node (lf 16443154611) (lf 15705358563) (lf 100066161770526) (lf 16443154611)) (node (lf 1135011022027194524) (lf 1666395641519685682) (lf 131956428636256) (lf 1135011022027194524))) (node (node (lf 14698373275) (lf 119861130461395) (lf 3424567) (lf 14698373275)) (node (lf 12550791339) (lf 68725987057755) (lf 3506547) (lf 12550791339)) (node (lf 100617327796375) (lf 127008761233574) (lf 1490998) (lf 100617327796375)) (node (lf 56630687883271) (lf 136905641320661) (lf 56630687883271) (lf 56630687883271))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116a2fdc27d0569 0x1434239445b8a3a 0x17f6005825088e7 0x17cc2ef82cd0a79) (w 0x18062fe83aa8bff 0xde2301c50d0a15 0xb6c0fa460586ba 0x181e28684c885b7)) (q (w 0xe0c20646098a16 0x183622d84c48c17 0x1144307c5250865 0x184e049861188c6) (w 0x185622a851b0865 0x147428346178a0e 0x131428e851a8c33 0x1474243451b8866))) (q (q (w 0x186e1328570890f 0xdbc26ec44f09b9 0x182e30b860a8c3b 0x187e22a8507081d) (w 0x93230cc61908f5 0x38c1cb46218412 0x189600682528c47 0xbd4313c00904a1)) (q (w 0x8b430046298456 0x119622984648c03 0x47a315c1010265 0x13d4230462d8186) (w 0x7dc129462f88ea 0x165c132859c8c63 0x185e30b84108c67 0x10dc31ac2650b61)))) (q (q (q (w 0x15ea31cc5ab0c6f 0x7a42b1463b83c6 0x10401f863d8afe 0xb342d38531056e) (w 0x24231fc2bf0586 0x3a40c0464180d2 0x482321c0cb06fa 0x15742b0864581e2)) (q (w 0x192602180a28c8f 0x108a0b2c165080d 0xeaa325c3f90396 0xefc326c12f001a) (w 0x16aa327c0f9026a 0xc542db46518156 0x1252329c5a90b56 0xc340f684c10a0a))) (q (q (w 0x16dc0ee8590861b 0x145428b84c68cab 0x196600e809e8caf 0x132a32dc4550a25) (w 0x13d425144cb899a 0x129626684a48cbb 0x12d232fc44d08fd 0x198e26286618a3a)) (q (w 0x1174332c5170911 0x19a633085128ccf 0x11ac0f6844b0935 0x148629084328cd7) (w 0xbd2336c22b0b49 0xb6a110c31d0442 0x113c23a42db85a6 0x158c1a085a68cdf))))) (q (q (q (q (w 0x19ce28e847a8ce3 0x12b2241c4510905 0x117e22f86758a1a 0x5da254c51d0951) (w 0x158a241c4630906 0x13d4291467783ca 0x11d6091843308ea 0x61a23bc45308ed)) (q (w 0xc740fa4679819a 0x160c161858c863b 0x145c28a458d8b0e 0x114622884628cf7) (w 0x99c173807b0b51 0x19fe24881ec8cfb 0x112e058844b08d5 0x4ca235c01b0265))) (q (q (w 0x7140e081790012 0x8ac17a468181ea 0x1a1600b809e8d07 0x15fc0f380790af6) (w 0x952344c5910d0f 0x3c0e0468b8566 0x642d2468d8386 0x1a46080812c8d1f)) (q (w 0x1e4349c0170145 0x1a5e0f3857a8d2b 0x1a662d2857f003a 0x28a34dc1010755) (w 0x2404e469d803a 0x11f234fc0430142 0x1a860bb81b30cca 0x12da351c35d0751)))) (q (q (q (w 0xb9c25586a58a2e 0x1aa610482528d4f 0x1182355c4db06d9 0x113435544618cba) (w 0x1ab626e84ae8d57 0x94a357c2af06da 0x11cc23f46b18036 0xa84042802888e7)) (q (w 0x34126416782ce 0x7942bc42a184a6 0x78c2b0447f8aba 0xbba23fc47f03d6) (w 0x3341be455d8456 0x15e606681328ac3 0x94c128820f0026 0x3fc099420f8036))) (q (q (w 0x16d41c185b08d67 0x15ea35ac43d087e 0xdb235bc56303d6 0xd542b746b98706) (w 0xd542ee46bb8ae6 0xa60ae80288d7b 0x1afe2a780610ba1 0x1b0600d80ff025d)) (q (w 0x7ac091862f0125 0x1b0e1e283d28c5f 0x118c292c4cd0a49 0x113e22784f28d8b) (w 0x153c2f183030ba1 0x153e08c83aa89e7 0x143427d46c78222 0x1b2628e84f689f7)))))) (q (q (q (q (q (w 0x11f2365c08303bd 0x13da366c4f90a2e 0x73c1ee84250cb6 0x141c20944f7827e) (w 0x109422685188cb7 0x5840e1444d8a16 0x19ec284450b82b2 0x49423981708a13)) (q (w 0x11ce218813f01e2 0x104228cc50f0885 0xfd42ba46cf859a 0x1b4e28b84f88da3) (w 0x10c41ee86cd02e5 0x1b5605d836e8d9b 0x13e627c851709b1 0x2368c6d10aed))) (q (q (w 0x942221c4450886 0xfd41ef44458456 0x5d430c84128daf 0x1b6614a832e8c33) (w 0x1b3a229c4530915 0x121c289448b831e 0x1b3e1858420890f 0x1b6e00780110759)) (q (w 0x1b76005800d0759 0xea236fc2650b81 0xc6418e46e18776 0xc7603d82f68633) (w 0x11ca371c2030499 0x13d427544738186 0x44408a812e89d7 0x1b9e06f812e8dcb)))) (q (q (q (w 0x145c27446e981a6 0x1bae22981b089d3 0x1244253c50f094d 0x1bbe11482f68ddb) (w 0x109a378c0bb02e9 0x1ec17a46f38762 0x1bde34782508deb 0x19c237cc24d0b49)) (q (w 0x169c19f85a50dee 0x16a419f85a50456 0x16d219fc5a70672 0x94c2d246fb831e) (w 0xcf411585a88dfb 0x1c0602186ff8ac6 0x10c03d800d0145 0xd0c19d85630b52))) (q (q (w 0x16a2381c33f0b4a 0x1c1619883350cda 0xb54383c2030575 0x1c2e008809c8e13) (w 0xaec008824b0c91 0x1c0437f870b069e 0xcfc38285ab0e06 0x1bfe12f85b08497)) (q (w 0x1ec04e834d0de9 0x1c0e13e82f68e03 0xcd42d580430e01 0xcec2d483430ac6) (w 0x136a380c33f0496 0x3840c144db8a1a 0x92c37b450d81a2 0x952385c7010b4a))))) (q (q (q (q (w 0xc4c17a470d8412 0x93413b820303ea 0x7d2387c5a50c4e 0x24189824f0406) (w 0x7d22aec2f70aba 0xc4417747118626 0x1c5618982ee8e27 0x16a438787130ab9)) (q (w 0x158c19b833d0b56 0x92c38085a50e16 0x73c2a3424b867e 0x1c0614d81f48abb) (w 0xc762d4831d0ac5 0x1c2e2d58331066e 0x7d238bc01d04a1 0xcf42d487130e2a))) (q (q (w 0x1c5c12685630406 0x1884385824b01aa 0xd5430e470b867e 0xd0c19d831c8e27) (w 0x169218ec70b0b4a 0x1b8c2d247098e12 0x169437b85628e17 0x1c5619d833d0def)) (q (w 0xc7419f82770b52 0x1c5c19e85628e33 0x188438780d50b52 0xc74125833f0b4a) (w 0x1ec1a68684863b 0x81c07182168e1f 0xb5438780d5019e 0x92c37a831303ea)))) (q (q (q (w 0x16a41a185630e32 0x85e19f831d0676 0xfd418ec4390b6d 0xcd419b86f68deb) (w 0x4ba10bc2170b56 0x37c10b86f78026 0xcfc10480d501a6 0x1ec051470f8496)) (q (w 0x35637480d48e33 0x81c0fa831105e5 0xacc009822701aa 0x16ac2d4807b0e32) (w 0xd0c19a833b0ac6 0x92c19f870f0b4a 0x84415b46e9842e 0x85c00686e88e1f))) (q (q (w 0x1c6e00682168dd3 0x1c6c37483430df9 0x11ec1fa861e8e3b 0x63c21c81750b6e) (w 0xde41c0838f0b6a 0x15fc05d843101aa 0x28c01f85310056 0x9f41b185b30022)) (q (w 0x4c38e8563056a 0xb54374824b0e36 0x8bc19f83350b56 0x1bf410b833b0b52) (w 0x94a06ac71b0dd2 0xad2125c71b0dd2 0x89c0fa8277059e 0x1ba419f833b0b52))))))) (q (q (q (q (q (q (w 0x85c38285ab01aa 0x35412585a481ab 0xb3c16a81f481ab 0x89e0518562842f) (w 0x92e33680110686 0x92c2d4833d044d 0x4ec0c3424b8022 0xcdc347856288f7)) (q (w 0x1ba605981a68c3f 0x7d2125c00d0495 0xd0c38446fd852a 0x189a338c5630ce2) (w 0x10fc37f47098496 0x1c2438ec5a50e37 0x1c7e18887108e13 0xfd4390c43d0b69))) (q (q (w 0x19c41a6809c8e47 0x16a4188831303ea 0x16a438482f50e12 0x92e12587150496) (w 0x28a338c1c30b21 0xcdc2b1807b0c3e 0x16ac19a83310b52 0x64345424b8496)) (q (w 0x169419b85630e0a 0xbdc12585ab066a 0xcdc2b1870500f6 0xbb438543358b56) (w 0x7d41228203056a 0xcde18982170622 0x4ec0e3461f866a 0x13dc366868b8b22)))) (q (q (q (w 0x16ba27bc24b0056 0xeb4382c5ad06aa 0xfd427b835306fe 0x2c21e85b5031e) (w 0x27a27bc5b301aa 0x9f427b8709869a 0x194c17c82b305da 0xc5c2a3834505be)) (q (w 0x1ec021857f066a 0xd0c2b1803f0a62 0x13de125861f0b4a 0x1ec17b800d0e11) (w 0x16941a1856309ee 0xbca27bc3350c3e 0x9f430fc2ef0022 0x13dc179470b89ee))) (q (q (w 0x1c9612885a48e2b 0x13dc38a801105dd 0xd0c12785a48e2b 0x4403d80090ac6) (w 0x1b34239868a849f 0x16b40c783f506aa 0xdfc2da85b70af6 0x14c421e84390266)) (q (w 0x158c021803f0afe 0x16942d783630686 0x8ac009800d045e 0xac06a824f05ea) (w 0x1c2c2d984f7066a 0x93e38a824b0566 0xf340ba867309e1 0x15ec1d886b50186))))) (q (q (q (q (w 0x63c09985af0b5a 0x16dc009822d0412 0x94412985b50b62 0x10c421e843f0872) (w 0x16ac2d2802b01aa 0x15fc19d868f0662 0x158c01f85310086 0x94206ac24b067a)) (q (w 0x3542d4424b8022 0x40c09940d5849e 0xcd627583a0849f 0x95206ac0d5067d) (w 0x14340c3433f803a 0x1154289842688e7 0x428c849088ab 0x5a4203449183da))) (q (q (w 0x175228cc42f09ef 0x5240c3467384be 0x1b360a481c68d17 0x82a335c66b0161) (w 0x7cc195470b8422 0x9f415b43298652 0x1c5614f83e88657 0xaf2393c2290499)) (q (w 0x8f4179470f8e1e 0x145c22e472985ee 0x1cae1fa861688bb 0x147a396c51b068d) (w 0x10cc172872f8d4a 0x1cce19882ff0e63 0x6be1d181af07c1 0x115617284550969)))) (q (q (q (w 0x23a25ac3b10739 0x12da39ac06903ca 0x9a4248445d88ba 0x184174426984de) (w 0x13c41e6426f843a 0x5a40e044b78a3a 0x17c047451d82be 0x82415e473783ca)) (q (w 0x1b9e37381328e73 0x189a39dc43903bd 0x198c1a346278022 0x1b14048473d85ce) (w 0x133427f46c58866 0xe9a39fc4bd07b6 0xfaa1e0c2230782 0x181c1a347418292))) (q (q (w 0x118c04a44ad895a 0x4143664095899a 0x126e24d81ec88c7 0x149621985250961) (w 0xd1a303c6110e69 0x184628a8517098e 0x1cb23a1c51f0865 0xbfc39647458616)) (q (w 0x145428b851e8e8f 0x108428fc4330a2b 0x1d2e28984228e93 0x28a3a6c627038d) (w 0x148c219474f8032 0x12c626684b08ea3 0x14562198515084d 0xe0c1b484b709ad)))))) (q (q (q (q (q (w 0x6dc2298526896f 0x128c12444d78866 0x13d629184a389ea 0x1212291c5130841) (w 0x5cc2938485891e 0xc40c787538866 0x1d5e0e781b28eab 0xad227ac4f50865)) (q (w 0x3440c04759841a 0x60405a80d08eb7 0x1d7e01d808e8ebb 0xab23b0c38306d1) (w 0xdea3b1c4c90cea 0x5141f547658196 0x3c17a47678802 0x12540f64769875a))) (q (q (w 0x1dae1058378892b 0x188e1bc862306fd 0x122624485170e85 0xeb228bc1690385) (w 0x1dbe116876d8bfa 0x1a40db477186ba 0x1dce0fb82b8836f 0x7b21c9c0e30725)) (q (w 0x57c20344998932 0x7b23bac3e907e2 0x133425e46ed8dda 0x133603f82f6897b) (w 0x1d623bbc03b02e5 0x4c1d342cf859e 0x2723bdc3a90ef3 0x12240d9477d80f2)))) (q (q (q (w 0x1dfe02d82e68913 0x1cbe219872f05cd 0x1de6351835d0ef1 0x1cd228cc29f0a31) (w 0x5c1274735867a 0x1d7e0f4875e849f 0x18f223fc47f0c8d 0x78435046478d12)) (q (w 0x1a8619887468d13 0x19f239ec3310e79 0x111c000467d81aa 0x62248000888f) (w 0x2c2224c4670161 0x124c0f640b188d2 0x7b624b81ec88cf 0x115a219c5270865))) (q (q (w 0x143c2684457891e 0x123e287849c88d3 0x1252233c51108cd 0x13bc0f644938a0a) (w 0x111e261844683db 0x116224ac4c30931 0x12342364459891a 0x6246800088db)) (q (w 0x19f2246c3410ebd 0x1a94250449780b6 0x127603187568933 0x19aa250c44f0799) (w 0x111c23c44c3870e 0x134614a871488f3 0xa5e1f5829707e1 0x242251c4a30975))))) (q (q (q (q (w 0x2230c24908c2 0x13be0498039006a 0x18c213866905d1 0x1242282c1cf0606) (w 0xc0c13741fb83f6 0x144600c86a88a1f 0xfb204ac0950c1d 0xec428a452784ce)) (q (w 0x16c13382f28a2b 0x126624c82e48cfb 0x1aa627f84bd05cd 0xf2238ac4bd09bd) (w 0x1d5e1d687478226 0x10423afc0310559 0x1b4c1ed444d889a 0xee424a84ec8f03))) (q (q (w 0x64222410d821a 0xedc1da866a8773 0x1e0e09d83dc89db 0x1b123c2c267056d) (w 0x13ec25c46c580c2 0x1cfe39f82e48f0f 0x9ca3c4c0a70d6d 0x87439842738dda)) (q (w 0x37606e83888e63 0xb923c5c03f056d 0xec4210478d84ce 0x1e4614182b48f1f) (w 0x1e4e103838b06f1 0x1e4a3cac20706f1 0xd743ba479386ba 0x1e661ae83a68f2f)))) (q (q (q (w 0xfaa3cdc0410575 0x8c13a479d8806 0x104213ac2ab055e 0xc3a06ec40d01ba) (w 0xd5a187c4930982 0x8941d3449389a6 0x7dc15d4225877a 0x1e7e10382b48983)) (q (w 0x1e3a3d0c6110849 0x8bc17a478f87ea 0x1da23d2c07f0f47 0x84c1bd4769845e) (w 0xec04947a786fe 0x1d8e3b183468f53 0x1d7620381650eb9 0x5323d5c30b068d))) (q (q (w 0x71c0a6c1c502b6 0x1ebe03981c48f5b 0x8643c647b1820a 0x1ece0fc82aa8f1b) (w 0x1e423dac2670555 0x1a323c8c1f1040e 0xac3c247b78292 0x4ec13383de8f73)) (q (w 0x1ef610c82f48f77 0x7d23dfc1490301 0x1d1a3e0c31f0636 0x1d1e1d383ad0482) (w 0x53a3e1c0cf06f5 0x1f160c3818502b2 0xb4616c82d103e9 0x184a16cc38f0f29)))))))) (q (q (q (q (q (q (q (w 0x13ec1ed47958056 0x198c17447c78a42 0x9b43d94663868e 0x70a292c5250f67) (w 0x51c1f647c98292 0x5243ad47cb8802 0x1d7e162875e8f9b 0x189610486250c41)) (q (w 0x8023e7c7c105e9 0x80615682ab000a 0x188232bc6570849 0xfd421247d18456) (w 0x182630483468fa7 0x2fe1c380bf06d5 0xfee24a850307f5 0xdf2281c23d0e01))) (q (q (w 0xa341fd47d58702 0x1fc23147d782aa 0x1f6e11682508fb3 0xffe13c83ff07d1) (w 0x1f5e21387d70841 0xa0a37ec23d0df9 0x85431147dd8526 0x12c427f47df86f2)) (q (w 0x1f8e13682ac8fc3 0x12aa3f2c26d0555 0xc2c3d047818f02 0xfe41fb84ec8fcf) (w 0x1fa601f805689db 0x188a3f5c06305cd 0x2dc1e447ed86ba 0x1602214c429080e)))) (q (q (q (w 0x1fc62c387ef84ba 0x4ba3f9c2650b15 0xaea3fac3ab079e 0x10ec3f947f785ae) (w 0x1fe61ae83ac8fe7 0x71a3fdc1cf084d 0x6c12847fd820a 0x7640ea80b88fff)) (q (w 0x200e03280009003 0x7d2402c067088d 0x71a403c3250646 0xf6a404c1c502b6) (w 0xc0439e480b87ea 0xa7414983e8901b 0x2b4029429d86ba 0x203e09a812e80a7))) (q (q (w 0x4ca408c01b04a9 0x1a9a409c6e701a6 0x1c42353c7e504da 0xfd432b47118536) (w 0x1f96064837a8caf 0x205603780a7013d 0x196a40bc01d04a5 0xd743ab48198952)) (q (w 0x10041f547578f32 0x324096481b828e 0x18419e8090903b 0x88410281f4903f) (w 0x15c4132856a9043 0xc6618c82f29047 0x13e61b784f907b5 0xdfc1c080bb0c31))))) (q (q (q (q (w 0xa6c179482586f2 0x20a623b8124904f 0x77a413c82703e9 0x20b608a882b82b6) (w 0x712417c17f038d 0x57c0a5483181fe 0x28a419c3f107d2 0x4c38b48358c4e)) (q (w 0xecc21148378266 0x20ee108820c9073 0xfc241ec2bd056e 0x57c1f8483f84fa) (w 0xfc2420c27d07d2 0x210613e88410296 0x209a421c0ff0f59 0x5c32448278e52))) (q (q (w 0x211e0668184908b 0x94410480131025 0x38c067484984a6 0xcba425c37906fe) (w 0x9041e4484d8482 0x2146104837e909f 0x7d2429c4eb0745 0x8244254855840e)) (q (w 0x216613383e090af 0x2d4070814f0305 0xf7a42dc7c501a2 0x4fc0b8485d8da6) (w 0x2186103884a90bf 0x1302431c1190791 0x3417a44c1857e 0x219e1b086dc90cb)))) (q (q (q (w 0xaf415b8207104d 0x21a610382ba904f 0x1334140829505e9 0x1426284842290d7) (w 0x176a140c2950501 0xb34226486d8186 0x72c0d8444d87ea 0x11ea437c1e1027a)) (q (w 0xd541ee447b8176 0xea411f83ac90e3 0x21ce12d85a4847f 0x96c2d548758b56) (w 0x1a5e34b857e90ef 0x161a436c86d0b0d 0x27243cc58b04b6 0x21e42c0487b80de))) (q (q (w 0xefe1df83a890f3 0x15c42b2825b0ad5 0x21fe43a85b090fb 0x22062d882650b55) (w 0x8fc1d488630389 0x1bae375843290c7 0x3ce079844708dd 0x4ba223c07d038d)) (q (w 0x9742c9446f8012 0x221603c81c49107 0x71a443c46f0389 0x2226096817908de) (w 0x103a445c46906b5 0x97c2d245098a12 0x223e09a846e911b 0x1adc33b86810b21)))))) (q (q (q (q (q (w 0x18f40ca81990172 0xec41c185088d03 0xfac14b81648a13 0x2222448c5b302cb) (w 0x3fc05c8681022a 0x18f40ca81990b22 0x16aa340c6770d6e 0x224e054888984ba)) (q (w 0x15fc0f086b30b21 0x1a5c00b86b38d2e 0x10fc2d548958d02 0x226601e8186912f) (w 0x226e09a80f70259 0x16ac44ec25d0b49 0x224e449809c913f 0x228601e80a30d1e))) (q (q (w 0x151c1ef83030d51 0x1f403785b30b52 0xf7e02d84310d16 0x16c433083b10a45) (w 0x16a444d82ff05ce 0x1f140f1827d0af6 0x1e2c13383df0b22 0x10c415f82c30b4e)) (q (w 0x1572291c05b007a 0x16c40508509014a 0x78c2bd889b002e 0x1a2c43885b28a13) (w 0x141c36485090b22 0x228401e85230822 0x15ec44d86348a13 0x16cc345859103c6)))) (q (q (q (w 0x142601e850907ea 0xc0c1ee878705d1 0x151c1fa8355043a 0x1f403785b30b52) (w 0x15ec0f185910d16 0x16c218868f002e 0x1e2c02880a08a47 0x16a4133826d0b4e)) (q (w 0x1a2c03e83df0b66 0x16aa1efc681007a 0x148c28480a10152 0x16d444c813b1142) (w 0x6740cc803d0172 0x1a040c48895032a 0x5c05045098b5a 0x10740bc81648a47))) (q (q (w 0x1aa61fa85b30812 0x1aa40d2815902c9 0xd7c20e83f50b66 0x102428480e10732) (w 0x142407080d28d53 0x7e413684f890e3 0x10fc25a85b089f3 0xbfc27e85ab09d6)) (q (w 0x1cfe218873f07b6 0x99c15e883b0f15 0xd5427c85a70e7e 0x87412280bb0b5a) (w 0x1a0401e84091122 0x1aa4284887102f2 0x13e620e839906be 0xb0c304c6090821))))) (q (q (q (q (w 0x16ac3c583030b4e 0x29405480510a8e 0x14634081890862 0x28439fc01d01a1) (w 0x98c0e8866a9077 0x144c2078425070e 0x12e433082c90c06 0x28c02d82e70e7a)) (q (w 0x16ac13383030e7e 0x29405480510a8e 0x10c427c85a51076 0x41c340803d0312) (w 0x21c407081950172 0x1462d686a90a12 0x34227cc03d0e31 0x1442d484f9002e))) (q (q (w 0x1424070868110e2 0x3460ce80d280a3 0x142407080510b6a 0x5640b0867080a3) (w 0x34e2bf81a503c2 0x16440e381110385 0x33405c857b03c6 0x384069819502f2)) (q (w 0x5640bc81a489f3 0x784323450981c2 0x78c2c846478afe 0x19c6066857b00f2) (w 0x784354c0790b21 0x1a62338c6710afe 0x13c2d580a304ba 0x14433886470152)))) (q (q (q (w 0x67427c46478d02 0x14434086710c8e 0x13e631d859080a3 0x9742d2868f1069) (w 0x1a04054804f0b56 0x191e3d3820a809f 0x1a66340804f0ef9 0x164238cc0170d2d)) (q (w 0x5c2bd46998d32 0x1a0434c81e30e7f 0x1a6401e87188d33 0xf435946998d02) (w 0x14402786990142 0x4ec1ef404f8d02 0x16cc1fa80a3030e 0x15ec0f185910d16))) (q (q (w 0x1a0434b819d0b6a 0xfdc11c84c280a3 0xdac212842707f2 0x12ec33084dd0a26) (w 0xea410c835305d2 0x41c2da84310d8e 0xc0c2d681190392 0x1f403785a90a8e)) (q (w 0x71c0e0805b0ce2 0x1a0402880bb02f2 0x65405c80fd033a 0x15ec0f185910332) (w 0x14602785af0d2e 0xf7e0bc8079038d 0xfe60e2800d0d8d 0x2e407e805100f2))))))) (q (q (q (q (q (q (w 0x78c0ca81990b22 0x16bc340857b0d2e 0x224c3404051809e 0x144340801d0b4a) (w 0x1a661ae837e83c7 0x1ace2d681f90b4d 0x3e437281c50b21 0x6842bf80b903c2)) (q (w 0xdea0cfc19d033e 0x78c05141a186ba 0x6542bf41e38d02 0x20d62c880b903c2) (w 0x4c408080f901ca 0x441d5483b8266 0x16bc0ca80b9022e 0x49c0f180e1009e))) (q (q (w 0x7042c8487180a2 0x15fc0d281e102c2 0x384028812710e2 0x3e441a41278a12) (w 0x34409345098202 0x4bc34081e30ce2 0x16bc41d80e10a12 0x14400b8051009e)) (q (w 0x67c06940518d02 0x20ec2c880e100f2 0x1a5c2bf801703c2 0x13c2d78051007a) (w 0x5840e0404f8d02 0x34621b85b080a3 0x38409640d3911a 0x10e431c412781ca)))) (q (q (q (w 0x13e027819f8b6e 0x9fa0f1c01d1119 0x9742e24509852a 0x20d612f85f28d03) (w 0x3e441dc3c30751 0x3d437281c481f3 0x1460ac805090e3 0x4ae07280e10255)) (q (w 0x156a36fc25d0dbd 0x282448c2ff0602 0x19c423948938152 0xd3c2d546718086) (w 0x151c13382bf101a 0x1ad41b6434f8b52 0xc76181831c912b 0x225426f84bd092e))) (q (q (w 0xaec0fb80af0b52 0x13c2a385ad069e 0x28403d806d00b6 0x33441e80bb0012) (w 0x189c02181790ce2 0x15641668528869f 0x175c166853689bf 0xd3c09984f88ab3)) (q (w 0x13e44228009001e 0x19c60f0857e869f 0xc042a248958b22 0xd3c44a45458b2e) (w 0x5640b081be9133 0x128a0d1c12b0346 0x178a251c2e503ee 0x3fc44c45e38d02))))) (q (q (q (q (w 0x5c32481a29137 0x13c44c889b00f2 0x226e04c81c48347 0x68c34b83df1131) (w 0x228621e80ae87bf 0x13c0cd80b903b2 0xbfc22648a38d2e 0x16ac32a85b30b6a)) (q (w 0x62405785310b52 0x11360e481a9009e 0x2cc22687890e75 0x56434588a3034e) (w 0x61c44c81bb013a 0x68c34b8043009e 0x69c059873a889b 0x61c0ac8789087a))) (q (q (w 0x1a3a0d3c697009e 0x20c432478984ba 0x27422681a7015e 0x10c0c381bb0146) (w 0x68c34b8899009e 0x6ee37f868e834f 0x22641ef81a71135 0x68c34b80430efa)) (q (w 0x1e432441a79132 0x1a5c44c81a707bf 0x1f40e241a78346 0x1df600583de889b) (w 0x10c432c00b0145 0x1a5c3be81a69137 0x9220d1c8990346 0x16e20d3c4310932)))) (q (q (q (w 0x9742e1449984ba 0x153418585d88efb 0x2c0e2454d9122 0x1f8a448c079013e) (w 0x10c43b144ad895a 0x226600687028ec7 0x16e2293c3f30a4d 0xcb2451c5d504be)) (q (w 0x16c2452c1ef03e2 0x153427948a7887e 0x1a1e343863c89e7 0x2e2022c045056d) (w 0x22ae09b88a9826a 0x7040e3811508dd 0x8bc03a82f4915b 0xf361c183cc915f))) (q (q (w 0xbca458c21d05d1 0x84430248b380ee 0x32c0a548b5842a 0x22e61c8837a916f) (w 0x15aa45dc3970f85 0x9742b888bd887e 0x1dc63b8856504be 0x7d245fc1850295)) (q (w 0x1202460c3bd0716 0x46c42544a18942 0xd5430e87509187 0xb0c1638538918b) (w 0x14fc16285e0918f 0xb3429a453f918e 0x9fc1f848c78b92 0x148e02185229193)))))) (q (q (q (q (q (w 0x53e0af83e5029d 0x173219fc33f0b49 0x60a1f2c53f118e 0x1d620a7c2b7029e) (w 0x4b229fc2b50426 0x8643ff45cd8016 0x106c1098392918f 0xaec0c2814f019a)) (q (w 0x169c0d1843b0086 0x16ac16682c50b6a 0xb9a0a7c2bf0a62 0x16a41b683030e2a) (w 0x151c2d6807b0d6a 0x7dc13380bb019a 0xadc0c280a700b6 0xd3c29188450576))) (q (q (w 0x16d416385a70086 0x10e421e85b70a62 0x6a415f8563029e 0x13e433881e50862) (w 0x13c02b414f8352 0x16d41c9841a869f 0x28c007863f111e 0x5c0f882990546)) (q (w 0xafc0ae80290172 0xd3c05285ab00aa 0x6140c180c7019a 0x13c15f857f007a) (w 0x6a40f0814f09f2 0xf400b88928053 0x6a401484f9112a 0xa60f28563029e)))) (q (q (q (w 0x212202ac0410acd 0x40c326414f8036 0x7862e6813082bb 0xf8214cc7710ae5) (w 0xa8e13687e30fc2 0xd3e07380e30261 0x9b41b786ad0561 0x1c42291c43106aa)) (q (w 0xce43f142d585aa 0x9be19d826e8b9b 0x1902287c33b0a1d 0xcec3d9433d867a) (w 0x19061a087a88c7f 0x13ba292c33b0a49 0x1c6431e43418682 0x1936199875e89df))) (q (q (w 0x19020f2c1e50679 0xcec398433d83d2 0x1a9e19c86a68c83 0xfaa0a0c4790281) (w 0x2032203c297080e 0xbe4179447984da 0x1c4610586048d5b 0x152238ac22904a1)) (q (w 0x1bdc38b471984ba 0x87428246f7803a 0x16ac37b889c8a0b 0x6a427c8677087e) (w 0x5c081812e8def 0x17140fc85ea8e63 0x1dc610682ba8ebf 0x4c23d4c4310fcd))))) (q (q (q (q (w 0x78c27c47b3802e 0x1cc41af47e18352 0x1f8e3d980cd07d6 0x5143f3c0f70171) (w 0x1f8c20087e6901b 0x1ecc063812f101a 0x19dc2d884f90fc2 0x1ece33886f70352)) (q (w 0x1bdc2d881e30ced 0x28a0f1c1a909f2 0x16ba3f0c677001e 0xabc39884af0e26) (w 0x10c40fc87e10056 0x1ecc2d986770052 0x3342d680bb025e 0x13e433881e30262))) (q (q (w 0x3c32447138352 0x4bc33b87130b4e 0x6a427c867103c6 0x1ece00982508e27) (w 0x78c09787130b4a 0x4ba0f1c1a909f2 0x6a427c8017001e 0x10c435747138cee)) (q (w 0x7dc0fc833e8d5f 0x4c2d683830d5e 0x4c409780bb019a 0xac02185a7002e) (w 0x13e433b86710052 0x1bdc2d885b50352 0x1a7444641e383c6 0x6a427c871303c6)))) (q (q (q (w 0x78e37b85b10cee 0xcfe1bd87a7072d 0x5c141807b0c91 0x10c41e82bb0526) (w 0xf9c1b046f7819a 0x1f8601e809c8e27 0x198a0ffc1ff04d1 0x1ad435742698602)) (q (w 0xac2d385ad0176 0x1a7432485790266 0x1c5c31381f70026 0x16ac12f85a5102e) (w 0x5c13286710052 0x1f4a331c6770c76 0x8fc1e4469d839e 0x191c1bf46af8752))) (q (q (w 0x191e21e85aa86ff 0x1f8e1b183e705ed 0xdfa3f3c21d05d5 0x5c41b480d8e2e) (w 0x20de31d8671019a 0x99c17c87630b55 0x16a417b82f5087e 0x12bc27583a3043a)) (q (w 0xa421881f7055e 0x19242d386630b62 0xe8a3b1c5a50ce2 0xf442b04849843a) (w 0x3ac12785af0ec6 0xac009880d06a6 0x2e40ac8187106e 0x3c3248137026a))))))))) (q (q (q (q (q (q (q (q (w 0x16c406680170266 0x19c40f1863b0cc6 0x20341b181450302 0x4cc009800f0c92) (w 0x4dc05c8017049e 0x19c406685b1026a 0xf46331863b03c6 0x198c2d8843f1111)) (q (w 0x1c5c3b1c5a50ac3 0x8b43b1480d8c76 0x83c0f888c88ec7 0x18ec33885230b66) (w 0x205a291c5a90b4e 0x1694115852303ee 0x4cc05d817f0ac2 0x1d8c00985af06be))) (q (q (w 0x192440680a30056 0x18ec1e885ad0ce2 0x9a621882688a47 0x16922b0c1a30305) (w 0x16da3b1c5230c4e 0x1a9c181880d886e 0x1a9e33185b10052 0x13c050843f015d)) (q (w 0x2e433881450306 0x198c2d88137026a 0x83240bc1e30c76 0xa1414186f703e2) (w 0x1a9a37bc63b0ce2 0x20f42d3483783f2 0x16cc37b88371127 0x4cc2d48547102e)))) (q (q (q (w 0x18ec007807b00da 0x148c02d83d10b5a 0xfba37bc763048a 0xc0c212849707e6) (w 0xd4c3ce85b7039e 0x1374352867b06de 0x12ac05d817f0b66 0x16a42a386a7095e)) (q (w 0x1b40fc82af0266 0x10c2d3800f00f6 0x16c3b186f70056 0x19c401484310a46) (w 0x4d405c83d10b5a 0x18ec33185b1026e 0x19dc31d801703c6 0x64e0c9866a8053))) (q (q (w 0x14aa0f1c0410305 0x5240b2405580aa 0xfbe192821687a3 0x712218c1430171) (w 0xe0c20744978022 0x18ee13e83e88a47 0xd82331c22f0999 0x764218466b8af2)) (q (w 0x6fa338c1c7038a 0x70233bc1d50286 0x3fc35b46a78292 0xaf410887008def) (w 0x96424d4211856e 0x1d8e00481c68e03 0x19da40bc1db0171 0x75c40b467780e6))))) (q (q (q (q (w 0x1b4e36983dc902f 0x20de35781170751 0x1ab2464c0cd0301 0x32c21846ad84ce) (w 0xdfa465c183030a 0x147c3e948cd8196 0xb9c2938424919f 0x185425e85130a4f)) (q (w 0x195c1a348d18c1e 0xb1c01886188caf 0x4fc0b94619831e 0x14409380b891a7) (w 0x235e0eb81c291ab 0x1c0a28bc5170e81 0x160246cc00f0026 0x17422c0c5bd0186))) (q (q (w 0xf8246dc5bb043a 0xb429a48dd8f0e 0xac15b45358076 0x217e014885e91bf) (w 0x14d4296802f0b05 0x14d6352826e8a5b 0x160e06188290865 0x9f4394821105e5)) (q (w 0x84c10a85fa9053 0xdc4115853e842b 0x7d428184d10bf6 0xbcc3948703042a) (w 0xd0c230421584fa 0x1186014875086e3 0x71a244c0290911 0x1fc08283ad0e26)))) (q (q (q (w 0x51c3ce4503899a 0x1c4e07e883a8a7f 0xf461e884150e81 0x10561d483cf106d) (w 0x1792394c1eb0ac5 0x48c32285890186 0x20de0a483ec8c8b 0x79205bc0b70dd1)) (q (w 0xc1424a46e988ca 0x105408c88869077 0x221e08083a90d5e 0x126a470c00f0a39) (w 0x1472471c309060a 0x1d040a48407020a 0x20ee184883a91cb 0x312473c0cd03c1))) (q (q (w 0x3b422540c58006 0xdec1a7833e91d3 0x6340c5844a869f 0x22b607f88ac91d7) (w 0x2242476c01110c5 0x40c23548ef814e 0x23ce00d812e91e3 0x1d32281c22f0a05)) (q (w 0x8ac3ff474d81fe 0x2dc07f88d491eb 0x23e607f81c691ef 0xeaa45cc0c91171) (w 0x9fa111c3bd0446 0xba247dc3f1052e 0x149a47ec4270736 0x110a293c67b0d4a)))))) (q (q (q (q (q (w 0x117413748ff806e 0x117618087ea84df 0x4823b6c2290ed9 0x2f40b847eb8052) (w 0x3c43f5418d831a 0x240603284428fd7 0x73406080bd0892 0x135c0d8886f024a)) (q (w 0xa4219845308ee 0x49601988fe8183 0x1bae01480f10dd5 0x11a6224846906ad) (w 0x47a23ac0c308e9 0x159a08fc02901da 0x5940c148ff8a5a 0x43c08b83aa82cb))) (q (q (w 0x24161aa83e09207 0x1e723b2c0e90ec9 0x5840c0479d828a 0x34481490782b6) (w 0x16dc35085a89213 0x1df6161877c9217 0x24362fc82ff0bad 0xd1a3d7c0ff0f5d)) (q (w 0x6c373477d8efa 0x244617f8424921f 0x158a489c14303bd 0xc2c34049158c26) (w 0x1df63be87198e32 0x20aa1bec39106f9 0x126248bc1c50232 0x14c224cc34705fe)))) (q (q (q (w 0xc429546fb8df6 0x154a48cc2a50a5a 0x114440f491b8d8a 0x247e22f833c923b) (w 0x1692490c4370dbd 0x1842ea49238dfe 0x9bc40f45558aaa 0xb06160849a8bab)) (q (w 0x432492c13b0911 0x43621084250472 0x8e62e386c50a95 0x152e05c843111ad) (w 0x78a0afc15f0171 0xf322e3c195028a 0x4fc24448d7875e 0x16fc1d885c0924f))) (q (q (w 0xbf417d849a8b7f 0x11fe23f856e9253 0x151a0dbc0f1036d 0x21dc2d8492b8602) (w 0x24be03f81c6925b 0xf82498c10f0171 0x7942bb42e385c6 0x97c2fa49338b46)) (q (w 0xb342e145f58b8a 0x168249ac25d0a66 0x24d41a34937859a 0x150416685f8926b) (w 0x14be49b852e8bf3 0x24de2a4830b0b89 0x1a061a382ff0d01 0x1a0449a82ff0bf1))))) (q (q (q (q (w 0x207e40f855a926b 0x24e62e285bf084d 0x1262472c35d11c9 0x24d649a85d90ab2) (w 0x137a499c9330bb1 0xaea26fc52f0e6e 0x1d417847378fbe 0x1cde104873685e3)) (q (w 0x1f7c31187d10f21 0x4141d646238412 0x196e30a865a8f23 0x15142ca493b8706) (w 0x16561d887488a8b 0x1b6617a86d905ed 0x172a38cc7190e59 0x1f6a29ec53d058a))) (q (q (w 0x131449a45cb8032 0x24fe03d8828927b 0x24622b0c0430ac1 0xa40d9491982d6) (w 0x6d601481b48367 0x12720d8c0290361 0xcc422e449d8052 0x2506014861488bb)) (q (w 0x145a4a1c3430c5d 0x79c23a45178286 0x135e01484d688eb 0x184a322c0290c89) (w 0xcc425643438686 0x13d619d84f4895b 0x1b12199c3330ef9 0xd741f443318662)))) (q (q (q (w 0x1df601488d28d8b 0x1dda0c6c1e70319 0xcec45841e983d2 0x6de01481b68677) (w 0xd0a151c3390545 0x34435433983d6 0x26604c83de8687 0xaaa089c1130171)) (q (w 0x19bc3f543df8f02 0x113e22783cc8cdf 0x1aba3bbc2671165 0x31c34846af8232) (w 0x17ac3af88c48d23 0x17ae2fb85cf0be2 0xbba3afc01b0fb5 0x1e7c0fa478184fa))) (q (q (w 0x1e1615f87848f3f 0x1dd234ec3030d39 0x22c613e861f09a2 0x90a469c0f109ad) (w 0x11ec1b74015802a 0xaec13381f707c2 0x31c0f0436f856e 0x25161aa836e88f7)) (q (w 0x2364097846f1131 0x25260ec81be928f 0x118c1af8517080d 0x1434345494b8292) (w 0x1eec239450d8292 0x169c1fa8041056e 0xb0c15f85b70b66 0x251602089448f77))))))) (q (q (q (q (q (q (w 0x184617f86111221 0x16923e7c0750f9d 0x10bc17a49118ffe 0xd7c009874111f6) (w 0x10be23181c3038e 0x25360e281db0a95 0x1eba4a7c3010959 0x4ac3df41dd83ba)) (q (w 0x76c00480b9018e 0x3fc35381c703ae 0x13c0f149518292 0xb0c16685a70a62) (w 0x10be0a4842e83c7 0x152e4a680fb0a95 0x14ac29483310a6d 0x154419885d2929b))) (q (q (w 0x8840fa43318ada 0x8e42b342218406 0x174e00089288473 0xb0c494c2b70b4d) (w 0x137c2954953857e 0x156226fc02b0082 0x104295852f0e6a 0x25402a452f8056)) (q (w 0x24ac2d440558056 0x1cd619082f28ab3 0x16bc2d487e70b49 0x1cb43c282e68fcf) (w 0x252a3c2c60f097a 0xac3c24955885e 0xafc46f4957812a 0xac3c480a291bf)))) (q (q (q (w 0x1e262d485b3129e 0x4ec17f8655037d 0x4c01582a3095a 0x6a400c82510146) (w 0x169c2d68355113a 0x86417f8454895b 0xeb41d781c90caa 0x6a408283a90f62)) (q (w 0x115425685ae88ab 0x9b416187890a8e 0xd842d985a90b4e 0x131421b868088ab) (w 0x2943f044ad8c2a 0x158c4aa84548f13 0x7c4149877088ab 0x1434149c83d0506))) (q (q (w 0x192442280430032 0xa8222ac4550ac6 0x10dc2a6450d83ee 0x7141df89128ee3) (w 0x1ec608286e1038e 0x151c161806108f1 0x244e4aa85b30b4e 0xe401a85d3068d)) (q (w 0x16cc2d382c30b9a 0x12422e9c4cb0962 0x25662e68039006a 0x12c44ac84370bed) (w 0xd1c17e82fb0d42 0x173a2fbc60f0996 0x173e35085f7086e 0x173c2fbc2c30b4d))))) (q (q (q (q (w 0x202a2e7c0890d6e 0x9b41aa85b709fe 0x169c2d781dd0ba6 0x18d42e785ad0b66) (w 0x174c30744ff92aa 0x4ba2e7c0890d6e 0x19dc05c85cf026e 0x13fc08286dd077e)) (q (w 0xd8422a86351226 0x155a27fc5a912aa 0xb34030894d128a 0x1dc43968957057e) (w 0xcc448d84db09f6 0xcc604486b70a42 0x173e10c821d1221 0xdbc2e9c0410a61))) (q (q (w 0xafc16684dd09f6 0xba413484bb0972 0xd5418080610b9e 0x16b42d985470b5e) (w 0x154a134c3610f62 0x14a42a88557128a 0x255c15f82cd00c2 0x136c27d892b0e5a)) (q (w 0xd843d882690a42 0x115431a87b10662 0x17f2134c36109fe 0x1a84406436f8026) (w 0x14a604486b70973 0x2034298841d0f75 0x148427d8529059a 0x115404486350d6e)))) (q (q (q (w 0x1b243c181be8a53 0xd1c30884c50392 0x2ec30e455185fe 0xaec0c284fd03ee) (w 0x4ec027804107ba 0xafc16681e30a62 0xd542db83f50aa2 0x16b42d985af03ba)) (q (w 0x16bc4a2853083bb 0x22a22a8c5ad0b66 0x7c410686c1121e 0x1e5415b82bb0506) (w 0x18d40ee84b9057e 0x3fc33b84ff08aa 0x14c20eec2690a52 0x12b4106c2cd0f76))) (q (q (w 0xeb4116852109f6 0x1b8420a812f0d6e 0x7741b086dd020a 0x77622a80890c6a) (w 0x18d40ee84371295 0x1b7420a812e83bb 0x7760ee85a884d3 0x16ba141c26d1209)) (q (w 0x10562d685b3118a 0x14ca22ac0290b21 0x12b62a485650f12 0x13fe31f89590ac9) (w 0x14a62cc81e50ad9 0x14ce2c886070ac5 0x216c297c0430a5d 0xab22abc2cd0a93)))))) (q (q (q (q (q (w 0x17342f482af03fe 0x7fc015885a83ff 0x183c39684b105fa 0x15da2b2c5a70586) (w 0x168c01580430c0e 0x155c350843710b6 0x159431a860f08a2 0x1ac22abc1dd08aa)) (q (w 0x15cc46284ff03ee 0x7942cf45658ade 0x183c258845112b2 0x79639682fd05f6) (w 0x2ec00d836f0265 0x7942b9856509fe 0xbf417d860f0962 0xac34985290e5a))) (q (q (w 0x114425882fd03fe 0x796161860f0e5a 0x7fe2b787890a75 0x14ca0f2c1e50b4d) (w 0x7dc20a44ff8056 0x1f1400d80bb04a6 0x79442284ff0526 0x7962ab81dd08aa)) (q (w 0x1d7c129c51b0d01 0x24ca20ac5a70586 0x183c35084ff88a2 0x146c16685308a37) (w 0x21143af82930082 0x79408186e1082a 0x18d41b084550aae 0x13e425c41e583ba)))) (q (q (q (w 0x15da20ac5a70586 0x18d20dbc5f1036e 0x12e60ee84f90972 0x14a62b1868f0c91) (w 0x6de2fc8789036d 0x154a299c6410a51 0x1a429981ff83fe 0x183c25e845d0f0a)) (q (w 0xbfc0db84f28a67 0x10cc22983450a66 0x12b432081fe836f 0x12f422e878500d2) (w 0x10dc0db41ff8c1e 0x11cc133813b0b22 0x1054166852f12a6 0x15ec30784510c6a))) (q (q (w 0x6de25c81dd09f2 0x1a8220ac4ff0c1d 0xb0c2db845d8052 0x12e6014851a895b) (w 0x99c39988c703fd 0x183c228852f12a6 0x16dc17f82cd0052 0x12b42d388450972)) (q (w 0x18d40db84370b22 0x1b7411341b783ba 0x1e14034847307ce 0x183c228852f12a6) (w 0xb0c2d382cd05fe 0x13e40db85910d42 0x10dc2db81dd03ca 0x1d7c44141ff8c6a))))) (q (q (q (q (w 0x12b60148252844f 0x9a225cc13708f5 0xbfc4ab42698206 0x171c29585f900d2) (w 0xb0c16685a7108a 0x1d7c1138029095a 0x12e432784370172 0x18d40f281b703fe)) (q (w 0x31c09641b783ba 0x6dc2d441dd826e 0x1134009886a836f 0xf7c0fc866c83cb) (w 0xbe445982f504ce 0x7243d487a10a8e 0x16bc1aa86b703ca 0x214a0ffc5a70b66))) (q (q (w 0xf6c0ee84fd01d6 0xbd413380b90432 0xbe445981d903aa 0x7243d487a10a8e) (w 0x16bc1aa81ff1062 0xbe43bb41ff8b66 0x1d1439687c70a8e 0xf7e12e8528844f)) (q (w 0x2e2256c6b70112 0x151c0ec81d50972 0x12b441881c90f52 0x16bc1aa822703fe) (w 0x7fe2d985ad0c6a 0x7fa113c22f10d5 0x16cc1fa81b70a06 0x137436a818483ff)))) (q (q (q (w 0xf6c3e384fd009e 0xf6e2d685af06aa 0xadc0fb82670a06 0x169c29880410576) (w 0x7fc15f82c3059a 0x6dc2d985b707ea 0x16ba0ffc635086e 0x99c3e38355045e)) (q (w 0x1cb417c82f305ea 0x16dc10684ad87ea 0x16b429084fb0b66 0x8bc17b420d89f2) (w 0x6dc0ff820c89ff 0xa425685ac841b 0xf6a256c5b70b22 0xaec13381f704d2))) (q (q (w 0x169c298804112a6 0x12b415f82c3059a 0xd842d985b707ea 0x10dc0db81ff041a) (w 0x8ac44141ff8c6a 0x1acc2d2420d8052 0x12c4155822b07b7 0x252c2d3820d0c1e)) (q (w 0x99c13e85a70586 0x6dc0ff82f305ea 0xd7c18d8774841b 0xadc27f804309be) (w 0xb3422885a704fa 0x1cb430782bf0586 0xbe40db81ff1296 0x252c22a41b7841a)))))))) (q (q (q (q (q (q (q (w 0x18d421b81ff036e 0x8e402a82b6836f 0x1cb415f82c3059a 0x1e403986b70a9a) (w 0xcc42d4405580b6 0x1cc02a82850ac6 0x1560db863500f2 0xb344a9852f0b4d)) (q (w 0x15242d341ff8586 0x114448582c3059a 0x15602a84f90c1e 0x74c135821b0985) (w 0x1cf41748151081a 0x2e42a383f50fa6 0x16cc2d485b70b5e 0x19ec26286610b5a))) (q (q (w 0xd1c2648603098e 0x1cc25c888f0a9a 0x1540db805b001e 0x174c15b41518c6a) (w 0x54416682bf0bee 0x78c4ab85a883a7 0x223c2a684310ac6 0x3c03c80730972)) (q (w 0x16c0a881d3050a 0x54631a8055036e 0x94422a86a10bd5 0x2ec00881510b52) (w 0x3c02a80090266 0x146c2b44055836e 0x133c2328455011e 0xac0218041126a)))) (q (q (q (w 0x16c02a86270526 0x24f202ac1b702a2 0xa4c297804108b6 0xb0c16685a70c4e) (w 0x1560a881b700aa 0x5462db830b0a8d 0x189c38c41d38e5a 0x83603a845503c7)) (q (w 0x13ec2a8421b80fe 0xb3415f852109b6 0x86c22a82c30b4e 0x1560db805500fe) (w 0x1541b086db036d 0x101a02ac635086e 0x1d04007851d086e 0x1540db86350292))) (q (q (w 0x234c2a9421b86be 0x189c12942398a8a 0x169c161843708aa 0x86c0db86350b52) (w 0x74c036851a84a7 0x4ec11c41d389f2 0x16c021847300da 0x18dc0e942398af6)) (q (w 0x74e0db821b0b52 0xc0411c84370829 0x1194297878505fe 0x6dc02d86350866) (w 0x16a427c834504a6 0x74e0e982cd0436 0x146c31384990bb1 0x78c30a806d098a))))) (q (q (q (q (w 0x2e42e385f883c7 0x16a417f87848473 0x8e421984650a5e 0x223c22a81e3059a) (w 0x6dc02d800f0972 0x1540e9843704a6 0x8320e9c21b0c6a 0x6dc03f85a70586)) (q (w 0x22c431a81d3086e 0x18d41af81d3086e 0x1443e641d380aa 0x1a3436381df016a) (w 0x10dc008800f00e6 0xeec0f1420d8292 0xb0c008800f0756 0x6dc10684f90b4e))) (q (q (w 0x86e02a81d30c6a 0x7fc29783e708e5 0xb3436d843308ca 0x3c1d583bb03c6) (w 0x86c10684f90022 0x6dc02a81d30c6a 0x2400787f483c7 0x6dc0f181ff8022)) (q (w 0x1ed20f1c1d30c6a 0xbe449b82ef0d66 0xb0c290872d0cea 0x1d6210dc7db0b4e) (w 0xcbc0f8829b0e2a 0xef410d827d05de 0x3c03a83ab0776 0x83427c80110012)))) (q (q (q (w 0x74c31a81b7068a 0x74c0ff81e300aa 0xc9a02ac635036e 0x226c22641b789a2) (w 0x1542da41d383ca 0x79615982a083c7 0x21aa106c6270c91 0x79415a421b80fe)) (q (w 0x94e03d87a28473 0x1b5a135c2670c3d 0x8ac10d428584ce 0xbbe48c88fe85d3) (w 0x13443ba86fd0e8d 0xcbe42a85fa8603 0x15fa198c0ff1025 0xec428243bb8df6))) (q (q (w 0x16a42d785a50b6e 0x105606a85b10a8e 0xb9a22ac0d50c25 0x1792173c0d500d2) (w 0x116e06a858908ea 0xe8419d81ad0de5 0x185427584bd0a26 0xec401484610c1e)) (q (w 0x249446841ad81aa 0xcb21d0c0d50052 0x1de41ae824109a2 0x7bc0f8832688c3) (w 0x12b613386408933 0x6da263c0d50b05 0x6de3bc835d0482 0x6b2264c43f113d)))))) (q (q (q (q (q (w 0x16942d885af043a 0x6b62d482f90992 0xe860e780630741 0x151a267c4c90b61) (w 0x2fa1d0c2f90742 0x13b433f84df9116 0xfdc3bc857f0b5a 0x109c21283af076a)) (q (w 0x19ec1cc83d505f2 0xa429084db0e86 0x1e343ab43f781aa 0xeea27cc0d50f2e) (w 0x112a27fc1890fd2 0xa3424d867f09be 0x96427f893b081e 0x15fc27c85ad0706))) (q (q (w 0xbe41fb81cb039a 0x6b42d2839907aa 0x185428387430d4a 0xa4264852109b6) (w 0x29c1928323099e 0x29c34f80d50742 0xd4c3b041cb8742 0x99c15a877503ee)) (q (w 0x158c27c82e70b5a 0xe8419183250396 0x1a940d682f9099e 0x132429084db0e86) (w 0x169441a80d50052 0x16a4264887f0992 0x72e21e887e835b 0x6b60d682598992)))) (q (q (q (w 0xb9e37986690675 0x6b626481ad0be9 0x1cb42e843a18692 0xafc22e85aa87ef) (w 0xafc01482f907ee 0x6b606a83a1035a 0x12d21fbc0d50e59 0x12b43ba445d843a)) (q (w 0x178a256c5f106be 0x10e40d6c1ad0742 0xeec3a9857e8743 0xe842d544cf81aa) (w 0x34612d80d08743 0x6b60d689210741 0xd1a1d0c35d10c1 0x5243ae434781aa))) (q (q (w 0x14d43a144df8e82 0x16942d785470ac6 0x10fc19444f981aa 0x16c428a85ae89ff) (w 0x207a282c0d50b6e 0x156c2f8857704de 0x184173426f8b8a 0x16c42d785470ac6)) (q (w 0x2242137c26f0b4a 0x1a7c34385050392 0xbe434384f885cf 0x22b4483873a89f3) (w 0x9ba282c68d019a 0x1a340e485050d6e 0x164417384f90292 0xd3417c81ad09fe))))) (q (q (q (q (w 0x2384203426f8652 0x13e40a4894b0e82 0x1644137835f05ce 0xd3417c81ad09fe) (w 0x147c49c426f8652 0x6b42c842e781aa 0xb3e14a82ce89f3 0x90411e81050755)) (q (w 0xb3c27c832d09ff 0x2294194826f08c2 0x16e421f867284df 0x15fa137c32904de) (w 0x9ba167c5ad08ea 0x23da137c329087a 0x3340c387bf0082 0x99c3b940418292))) (q (q (w 0xaec13384a28653 0x16ba196c0d5056e 0x190422d44618c82 0xc941f7879e88b7) (w 0x1a943bf44a38646 0xb9c0e487430386 0x13ac22e41c381aa 0x11840e145058976)) (q (w 0x70e13382f907ce 0x1e9c06488010f5d 0x1a1c3cf81c3100e 0xc8c020834d0692) (w 0x1a5c0e14041864a 0x19ec37f89388387 0x71c075812108e2 0x1adc03981c90af6)))) (q (q (q (w 0xaec0e180430f6e 0x201c251820707ce 0x70e02082f907de 0x70c0208861100d) (w 0x1d0428c87b68083 0x164422081c30082 0x1060d6826f0992 0x1020e1c0c906f9)) (q (w 0x132445184c90396 0xb9422784ba8083 0x16842cc821d0762 0x164c2cd85a30b3a) (w 0x1ebc191c0d505f2 0xd7c268877504ce 0x6b413784c90082 0x17bc27685ec8693))) (q (q (w 0x190406b8427084a 0xb9c25680b90cf6 0x14643a086870e86 0x7240ea81d90106) (w 0x13443ba826705f2 0x16f2173c0d506be 0x170c2df85c1079a 0x1854278845b0b8a)) (q (w 0xd2435b84df0af6 0xc8c17388ef05f2 0xd7c268877504ce 0x9bc0d684c90082) (w 0x1324220404181aa 0x10621e85a90082 0x5243db808111f1 0x1324020887e835b))))))) (q (q (q (q (q (q (w 0x15606a80548083 0xa6e14a829b0eb1 0x112037c06f0d09 0x23540d683e700b2) (w 0x2140ec8863038e 0xd3403787af0102 0x9bc192843f042e 0x1a6a022c0410202)) (q (w 0xc9a037c241047a 0x12640db806f0536 0x11627c8041008a 0x1be1ae83a10601) (w 0x1bc040c0d5059d 0x1142bd8041087e 0x2394039894a808b 0x13e4020826f008a))) (q (q (w 0xa6c27f8326808b 0x1be0db849909f2 0x11621e8041008a 0x2162f380c30b15) (w 0x106020804500dd 0x17542d740458872 0x10dc020406f8a8e 0x6b63c585308083)) (q (w 0x106020804510fd 0x1272022c0d50e5d 0x18220dbc69d090e 0x354047423d81aa) (w 0x24e06a8092811f 0x242137c0d50555 0x354046409181aa 0xa6e06a82e4811b)))) (q (q (q (w 0xac2155c0d5055d 0x35415642af81aa 0xac606a82ea855b 0x18ba124c0d50491) (w 0x35439542cf81aa 0xb9e06a875285cb 0x1852175c0d50ea9 0x35430b430181aa)) (q (w 0xc9606a84328647 0x1d0a193c0d50a41 0x354307434981aa 0xe8606a875086fb) (w 0x9d21e6c0d509ad 0x35404a427581aa 0xfbe06a8940812b 0x1f1a100c0d50401))) (q (q (w 0x354305442581aa 0x10ce06a8748884f 0x1222227c0d5119d 0x35447e445b81aa) (w 0x11c606a86ea88c3 0x302243c0d50a4d 0x35423a40c181aa 0x122606a891488eb)) (q (w 0x24ea24cc0d5124d 0x3542ca44a381aa 0x135e06a87aa895b 0x196a26fc0d51269) (w 0x3543a244ed81aa 0x13fe06a865689f3 0x78a28ac0d50fcd 0x24741be40d581aa))))) (q (q (q (q (w 0x146625e837c83c7 0x157a28dc4b10555 0x151a177c52d05de 0x73c344451d814e) (w 0x148632e82488a3f 0x14ae1558527895e 0xaba25dc5210975 0x1a441b1445f88be)) (q (w 0x2dc21880e50eca 0x14b60668847030e 0x1bca00ac3c50029 0x17c04843c585f2) (w 0x14ce03b86708a5f 0xd2229ac0790ff9 0x253c2d3453b8cf6 0x169a2a2c02b0086))) (q (q (w 0x28402d809908f2 0xa42c8868f0146 0x9142a385ab0a8a 0x12ec28a44798e52) (w 0xaba045c2450116 0x22e04584bb8a4e 0x12ee0fc821d0975 0xc742a380a710f5)) (q (w 0x22c2b180290b22 0x874444802b05be 0x69c25d81f90732 0xbd2045c1f9043a) (w 0x4ec15141a780fa 0xa8e23185350b66 0xb1c16286470b69 0xac1a982a3058b)))) (q (q (q (w 0x16a401e85310b4e 0x10c03c8463044e 0xf416285308547 0x12ee02185a7063b) (w 0x1e421f843910c5 0xa6a28ac2a3020a 0x10ac10c85b705fe 0x14542d5877b075a)) (q (w 0x12ec2e684ab0d4a 0x89c2d4826d0546 0x118c08285b3038a 0xac02185a700f2) (w 0x118e2e685a88547 0x1bfa046c4650119 0x243c35b44bb83ba 0xa437b85908a2b))) (q (q (w 0x145425d85a48a4f 0x12ee29386b70c7a 0x20c40bf882d0259 0x18f40e3854b0ce2) (w 0x1adc014859101fe 0x143c04684be8a2b 0x205c2db408d8ac6 0x2360148591011a)) (q (w 0x704218888f0dfd 0x16c0398547011a 0x164407f863d0a2a 0x23601586b70052) (w 0x5fc25fc82d03c1 0x14cc0e3854b1062 0x18f404685a900fe 0xa42c880ff0976)))))) (q (q (q (q (q (w 0x252405c45158d6e 0xa42c8867700e6 0x164440b81c08a4f 0x242409945458052) (w 0x3fc0bf8431025a 0x2433586da8a93 0x14542d78549038e 0x164407f84bb0c7a)) (q (w 0x143a28ac6b70052 0x9b444945058a0a 0x1e1c158454984ce 0xd5410e854907c2) (w 0x442d483ad0b5e 0x16b4122805b00fe 0x60c09d884706c2 0x164407f85b30a2a))) (q (q (w 0x153631e86b70052 0x158c2a488dd0a1d 0x211c2d68355048a 0x16d2287c63d0d6e) (w 0x1f4c2d885498876 0x16dc17a82f90de6 0x4640ae85af0392 0x60c418882d0862)) (q (w 0x152c07f86710b66 0xa42c884bb0c7a 0x203c2d845518d6e 0x154410c800d096a) (w 0x13f436484eb0a26 0x5742d783550b6e 0x20c441684310232 0x152c07f86710306)))) (q (q (q (w 0x16b401485910976 0x16cc31e86b7108e 0x20f41a186e489fb 0x16a427e83e104ce) (w 0x5742d783550a1e 0x16dc2a3882d0232 0x15342a586711062 0x4ec42385ad048a)) (q (w 0x16cc28a81830862 0x12ec31e86b701fe 0x16a20aec0290b22 0x5240e3807f011a) (w 0x164435b80ff0c7a 0x1ad443b408d8052 0x7fc1a985b106d6 0x136404685af075a))) (q (q (w 0x16b42d48303090e 0x1fc00885470b6e 0x151405d80cd00b6 0x71c0e481830a4e) (w 0x5743db81490f7e 0x1adc014859101fe 0x22a046c4bb0c7a 0x5762d3808b84da)) (q (w 0x15242048055112d 0xf160e483c4890f 0x16442d2874d0d6d 0x6c099817f0052) (w 0x1adc014859101fe 0x136604685a50c7a 0x60c218824b10e1 0x12ec01485910036))))) (q (q (q (q (w 0x1adc26c808d0b4a 0x10ec37f408d8c7a 0x12ee1fa85b68497 0x20c418a831703bd) (w 0x57226cc2f50a16 0x16ac26c85a90526 0x164429685ad00aa 0x34004863d0052)) (q (w 0x16d435b801b0b4a 0x16cc046804f016e 0x14b443385ae816f 0x23435b804f016e) (w 0x13e01485910c7a 0x20c43388179097d 0x13c0cd854b038e 0x23435b80ff0d9a))) (q (q (w 0xa42c880090c7a 0xd542828724809f 0x1a9c0df85b30022 0x158c40786e50b62) (w 0x149c2a385790b5a 0x4cc0bc85450b6e 0x234027812b0c7a 0x1adc014859101fe)) (q (w 0x2de02880b88023 0x13c09585a90022 0xa42c880ff011a 0x4cc0bc892f0d6e) (w 0x164407f808d0c7a 0x4602786b70052 0x1440bc88ad0171 0x4ac00885af0c56)))) (q (q (q (w 0xa42c880ff009e 0x46046863d0d6e 0x5ec01487630b21 0x4cc046863d0022) (w 0x18f4008817d0d6e 0xa42c880ff011a 0xc0c28e40118d6e 0x2e2027c2ff0b56)) (q (w 0x51c046c6e710e2 0xa42c880ff038e 0x25c27786971086 0x4401485910d0e) (w 0x97438d85aa8257 0x2320bdc5a502bb 0x20c17a408d81fe 0xd7c21788fb03be))) (q (q (w 0xe220bec7c90292 0x138c05883fd076e 0x7b423384950a02 0x10440ab82350522) (w 0x1341d1839f0826 0x12a422b84eb0a0e 0xb1c15584b3095e 0x66c3b285b506a6)) (q (w 0x32c0fb87bf0312 0x35c0be83650c86 0x14c401582a50172 0xf5415185af007a) (w 0x44400980eb0292 0x4403c87c90d9a 0x13609580290b22 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447672838),(8,1294399),(10,1085488470234316973),(20,516155),(32,1094496220117393614),(34,414381199000584218),(38,8965928356276588961855),(39,725166959570427995),(40,102816753819818),(41,67706635011892872198930580),(42,1117019163706990689),(55,70727916245988002899673119),(64,15436529711),(66,8855473083357954695207),(69,34760565381073157854191679),(70,842272098110095502),(71,1288063580369010710),(72,157234323775514),(73,157234323775510),(74,34086941048854),(76,7932942225441545248923),(88,222104838832168),(91,842274846687969448),(95,13208413748962376736809),(96,37781108826483329887191071),(98,10847144907794660253719),(104,16979337295),(105,2072782),(106,136354878382177),(110,113652309244507547402813528),(121,2140029502325308669958),(124,1139539913509036205),(134,114852565071887335525417044),(137,130304208887976),(143,1360119526213394470),(146,213858702843927),(147,101716571013289),(149,12215050303),(160,2140065535520911015942),(166,8929066404873313271962),(167,118211393011887),(168,138548934877277),(174,79),(175,134702188298408),(178,76171477315281164491440278),(179,14832607381),(189,206),(198,11437526291494759424041),(201,36573105438651826991104025),(207,124),(208,1094503917638443174),(209,118209916428351),(211,990912328102273183),(214,972895731106177048),(215,7505387856700126030729720984199195),(216,1414163272303001642),(217,1414163272303001626),(218,1414163272302936090),(219,37783396492986988307562525),(221,16107430031),(225,1121523314097250473),(229,16712073422),(233,73148092607368896418406554),(238,1085468127255675049),(240,11812593830),(241,50031940067357),(242,118211661652119),(244,11437373169657520209951),(253,3210111814629971255314),(255,132506923163803),(256,103375185313602399407587406),(262,968387731620356238),(263,963884133134033071),(264,995413729243398294),(266,1094502817254269082),(267,123709622509772),(269,1089991520709853371),(272,76472638732920062094139546),(273,1085496716705767594),(274,1085496717980950733),(275,8929282597998741119130),(284,972895730905170071),(286,4464634536726975152184),(287,129207784546474),(292,183623744045126),(293,2039887),(295,129204361674911),(297,129207382007967),(300,2040014),(308,138554237534383),(309,14765744211),(311,1540279456911474758),(313,4206245004558790656018),(314,846853145309220565352855535686),(320,133055739773139),(321,111829881547431942942285874),(322,13651540942794041221170),(329,8929260079450915717270),(331,133605831123122),(332,1058472916629209118),(333,1558296054712647754),(334,1094503917571219669),(336,1695942),(337,1058448729051488407),(341,1540279456911376406),(342,1540279456911474710),(343,1540278906820018198),(344,1558295504352788506),(352,1837521980254511180),(354,5973401625),(359,25841073643542),(360,136903762043084),(362,1013431426891849943),(364,1121523315976626377),(365,119311441690777),(369,111829881506892948152139803),(370,4612231017210124419128),(371,279253966913945622),(372,1089991520709894331),(373,4464503913093844582425),(375,963870386419859479),(376,990912328639266973),(384,3383358),(390,3542193746401240383516),(391,4575211414528975274012),(396,1139531116342476954),(398,824246153117376599),(401,544999332492329016),(402,3539006),(403,3440702),(404,972895727079022663),(405,1094495120471548054),(406,65289927034732198289334346),(407,73450766923757856256327884),(408,1035930730847658126),(409,106394770402106484743479383),(410,1914089222441615402),(411,1013431426891833551),(412,43433863667734),(413,12765628834750780792858),(414,157236001693727),(415,9150666051479267508390),(416,1842129483596283935),(417,8929210537654111912079),(419,193520556802136),(420,3407934),(423,74962256293718159898493070),(439,1695915),(440,2914918868505602547738),(446,3506238),(447,1040455773099507878),(457,1080992019110232231),(464,3473470),(476,14698537119),(477,136351656902713),(479,1085496717980573866),(480,1139539913509298381),(482,14020520895449146466411),(486,32438948806682),(488,9298253512116429856951),(493,126458200178759),(495,968374535534157854),(498,1117015867252736089),(503,3383355),(507,53332488683582),(508,8670811982892973113487),(509,4427745561524495286324),(511,1121529913046393045),(515,9298276039463032750258),(522,76171182126839191989092411),(530,522480785270915134),(531,4464634545523806371902),(532,9150688574425945243852),(536,842273747646120104),(537,563013732344234046),(545,26105495558),(546,14698537102),(547,986391134678106271),(548,213308745809960),(549,224853617901608),(550,986391685037899935),(551,4612231017210392854588),(552,3514655),(553,3547451),(554,4161003542),(556,3350811),(557,32989308665882),(558,109412398870107956041179215),(559,1292580927314640918),(560,7708172341677700124820318760296474),(561,12618554794363924963350),(562,3547423),(564,3911169165217732329512),(565,113811198918822),(566,3350823),(567,96768768688283),(568,481918149437308975),(569,1035928531555958934),(570,6912663599),(571,3547439),(572,4543772313708350471882265481175087),(573,100617126535337),(575,11142887365099633491998),(577,10588710351726105116694),(578,3547447),(579,16175120567),(580,10603708438),(581,13872496542762679066649),(582,1288077325875011610),(583,3187015),(584,46184588787718),(585,222108463186019),(587,111613048217770),(588,517946946456313882),(589,27381104716),(590,11585118278274758623261),(592,170981642305640),(593,4464621029226359275576),(594,3514703),(595,3187027),(596,3383639),(598,4612208498113751253054),(600,3514711),(602,13356005721448725102666),(603,4464621031976145272902),(604,132503433502889),(605,138546586230899),(606,3514715),(608,118207567044679),(609,36573880323514957748928556),(611,463904850170994730),(612,1974478),(613,3514721),(614,120410617757883),(615,9150404799259163901974),(616,133605831188693),(619,1585335794821431325),(621,3449191),(622,3481959),(623,106394770402113085169139809),(628,3416427),(629,3481963),(630,544992735422562360),(631,12214984767),(633,1135030266030686301),(634,409871001766641726),(635,1135043461982617789),(636,563003285641347101),(637,3449203),(639,37783396492990289057349692),(641,129208053096635),(644,121510666354899),(645,102816753819802),(646,1695815),(648,127008023109791),(651,8966135536155247419546),(652,2842686),(653,1932092624492609558),(655,309502843506551433487194472470),(656,233651523108934),(657,13872496542763753201720),(658,34760417753075723381891134),(660,968374535534002206),(661,3247018813576138244118),(663,1288063582248099869),(665,8080516178031825715357),(666,129205167079583),(669,3121214),(670,8855401009271242760281),(671,1139544311555645621),(676,1974392),(677,1139513522344231066),(679,1058456975791464618),(682,8855419025868774957083),(684,119857237205085),(686,85770296074299),(688,968374537145278527),(700,1040432130981970062),(704,8486430115490425069607),(710,9150593984536427307062),(739,1094492919233421465),(741,15772278943),(742,12618090910408166268950),(767,9150666047626010296409),(768,15839617231),(770,1094503917638443206),(774,2892063),(780,36573843357957120254591001),(781,131951999328286),(783,14765744338),(784,127008023109834),(785,74962330121229603585056975),(786,15503909071),(787,1695899),(788,14765744335),(789,1058448728514674830),(790,11142297325370740170794),(792,13892698183),(793,131956429242426),(794,1966177),(796,2072800),(797,1099011914909573335),(800,3948017612972844769342),(802,11142887389289425362991),(804,968374535870169230),(805,14020088512500382261301),(806,12618009843415447429145),(808,88521223381088),(809,121504357154906),(810,103914385932346),(812,932341340871843994),(814,3481935),(815,3449143),(817,129207314825403),(818,3416379),(819,2580767),(823,233653402034223),(824,6899906535768945041562),(826,3449175),(828,1040432131183337622),(829,3416445),(830,120960976576539),(831,26038927436),(833,120960977592474),(834,96218006151322),(835,102816552321087),(837,1094477526070509718),(839,10671480910),(840,8670811988390934077609),(841,96217939001494),(842,102816082550934),(843,12215238719),(844,1094503917571063974),(847,118209782218911),(848,563003285842886718),(849,1094504467595583658),(850,3416411),(851,1094478076094898346),(852,10671579194),(853,1896072624640409638),(854,120406858768467),(855,76171182140359338062487722),(856,13893157039),(857,126458199138375),(860,13208413754460270542886),(861,8929278060856559296542),(862,8634085096041432768608),(863,8265123215508995563547),(864,113812004274351),(865,1085495067303870637),(866,1099011915513651410),(867,129206173802669),(869,9298154412583192723617),(870,1094477526070542490),(871,14020088509751603503133),(872,9298275992726473170974),(873,1878064824006230066),(875,13651153631026661179442),(876,76170591763467142023053466),(877,15772434587),(878,15772434575),(879,16107815009),(881,118211393175753),(883,96218677321870),(884,238050374803487),(886,22750593100),(887,1058466323049865370),(888,11437733460926311882774),(889,14020088508102268911676),(890,123703179255923),(892,13557612622),(895,1966159),(896,224307956056143),(897,1094495120404332698),(898,128658296430691),(899,972895730905194646),(900,1013431422864801934),(901,119311374598343),(902,1040449725315760270),(903,118211594494102),(904,73450914556265487358607560),(905,1139539913509134509),(907,113813010899103),(910,1843406),(911,123709890977992),(912,1843320),(913,123703447691379),(915,129207314800838),(920,129204428857503),(922,1139531116342124698),(923,74962256293718162583183510),(924,1040449725517127830),(926,3579082731499056414746),(927,10671480878),(928,1099011914909311159),(931,9298240006267967611082),(933,1855551773738893372),(935,113810125045910),(939,76171292834334579537576138),(941,8486331036855090659496),(943,15772278959),(944,13208413754460270772294),(947,1121529913046130869),(948,129207784669403),(949,8560329705974331457736),(950,129207784661199),(951,15772434639),(954,9298276039463033012434),(957,15839617250),(958,11437499272096421175318),(960,1094495670428688586),(964,824246153520562329),(967,114852565094406983399596124),(968,129207784521915),(969,8966203116541158547657),(971,76171477315286115515269330),(972,1094504467595583690),(973,972895730301067417),(974,1139544311555612853),(978,129207382007995),(979,127008761258150),(982,1089973926376063130),(985,13892935822),(987,133603280773303),(988,118761684885527),(990,120960977158219),(991,1094477526137757862),(992,121510733349021),(993,8560329705972183711912),(994,1089973376687325334),(996,1094478076094898330),(997,1121529911972421813),(999,120410080870557),(1000,127008291610831),(1001,14020088512500852293692),(1002,127006881923177),(1003,940872213216484013512659247180),(1004,1094503916765667511),(1005,15772278926),(1006,133055538471123),(1007,9150666051479267909830),(1008,824246703410593945),(1009,8634098664021563957402),(1010,1044962122311000233),(1013,166033436925999),(1014,74962367014719950362837190),(1015,113261912268854),(1016,123159128227894),(1017,136901412266038),(1019,1013428126947156118),(1020,1094503917571096746),(1021,14020088505352482938909),(1023,13893189807),(1024,103916399558813),(1025,1842004685268148230),(1026,1824007878944710662),(1028,102816485294234),(1030,1974396),(1032,113813011087535),(1033,1035927981598785678),(1034,1013412731167154318),(1035,139100906021032),(1036,1544801199621603384),(1037,1121529913046163637),(1038,1040428282691272873),(1040,76473081472792229632860314),(1041,131956429013022),(1042,4685796227187585439156907138277398),(1043,8523382168583801094294),(1044,1094495120403939478),(1045,1135011021960085660),(1046,1135011021960126620),(1047,6899906535768877908119),(1048,103366643802266),(1049,1094498968359354550),(1051,1099011913835569335),(1052,14020088509751536091181),(1053,222659494027357),(1054,1035946125889749142),(1055,1094498968963571890),(1056,8966135553749580988598),(1057,1089973926376104090),(1059,1040432681274695830),(1060,13355924648408021327914),(1061,1040455772025569454),(1062,9298226489421435928732),(1063,1135039063399309484),(1064,1040455773166624934),(1067,8523413693780991590574),(1068,1666447868322136114),(1069,8929260061856581927062),(1070,1878064824006098994),(1071,11437499272096421175334),(1073,76171182131347188388020378),(1074,94018915745942),(1076,1040450275608436886),(1078,8486511180284925698087),(1079,11585118260682304167978),(1080,842269349196808334),(1081,13825351777),(1082,15034073201),(1084,1080987069697146934),(1086,1080987069696950302),(1087,16107962574),(1088,1966304),(1090,103366643761311),(1091,9298240006267967332527),(1092,1835087),(1094,1687665),(1098,12483739711),(1099,1974368),(1100,1094495120403939471),(1102,1687649),(1103,1835214),(1104,136900003463320),(1107,1843312),(1108,1085466478122492072),(1109,132503232192687),(1111,129207382007965),(1114,1094503917571219657),(1115,8523233530552564129959),(1116,1121523315976298665),(1117,614090803558139179633424580776),(1118,132501755133982),(1119,6863017556719449718934),(1120,8892398125847945208020),(1121,1040455772025569327),(1124,1040432681274720431),(1125,8523238036351483216022),(1126,8523413693231168676009),(1130,842274846889312426),(1131,1657454963121332327),(1132,133605361377451),(1133,8265123242997524987979),(1135,118211593576471),(1137,224308761469021),(1139,127005875372207),(1140,15089702393262884872232),(1141,1842038771873669164),(1142,76171182131347189461901482),(1144,129206509232294),(1145,113811266068650),(1146,14698537135),(1148,102816284008602),(1149,1094498968896454834),(1152,1751932692720738310),(1153,129206173704365),(1155,103916131229862),(1157,1135026959375073342),(1158,9298276025712023183453),(1159,113811198918825),(1163,76171071234684124352708762),(1167,188572083085343),(1169,1966286),(1172,118761349890134),(1174,16107962447),(1176,98967926169768),(1180,940910601039015841510602686524),(1183,1094495120403980438),(1185,355810211635912726),(1187,1094495120404119727),(1192,1139544308938367151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567521,get4 s2567521 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567521 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a42d5870905e9 0x13ac262884909ae 0xac15684af0952 0x4ac15185af00f2) (w 0x4404d80290b22 0xb1c20d85b481af 0x99c2d280d7057e 0x151c41b85b704aa)) (q (w 0x1d6c1a9837306ee 0x145c0ea816903ae 0x13405a89070a16 0x1f2407580ff0026) (w 0x164403c81490d9a 0x4ac01e85310052 0x4aa026c0110136 0x16a206bc011063a))) (q (q (w 0x16bc152808b0436 0xa42c8812b0546 0xa6a0abc5b30022 0x9b410e84ab0d4a) (w 0x16bc01585cd009e 0xa42c8812b0546 0x23342a5417d8022 0x55c0be85ad0b6e)) (q (w 0xd8c2d980790b4a 0x86c2d480d70546 0xa94008812b009a 0x26c12880290b22) (w 0x10e423c40d78022 0x71437386550af6 0xa6c02785b70a96 0xac2e684ab0d4a)))) (q (q (q (w 0x26c014859100f2 0x4ac06b80130432 0x1342d9826d0022 0x4ac01e8531058a) (w 0x20bc1bf417d8022 0x5f42d2808b0b5a 0x16cc2d78079054a 0x1644151804d06c6)) (q (w 0x4ac06b80130052 0xb14295408b8022 0x16940bf837f07b6 0x22c2d4822b038e) (w 0xd8c06b82190026 0x1e401582a5009a 0x4ac151803d0a62 0x13600880290b22))) (q (q (w 0x55c0bf837f0b59 0x2c36681c706c6 0x27c00c800d0d1e 0x164403c82a3054a) (w 0x134008812b0052 0x22e12585b4809b 0x35e00880290d51 0x13406b868f0145)) (q (w 0x1bfa026c15d0022 0x245c1d5412b901a 0x274006800b014e 0x44014859100f2) (w 0x58407080b882af 0x1b343e481830222 0x1644070c1490d16 0x1a7c34341118052))))) (q (q (q (q (w 0xd2c00a821682fb 0x3410e8923065a 0x152c2db804f1196 0x61408882930196) (w 0x68c29482450086 0x16a406b86490112 0x164402685a702fa 0x16ba00ac0110052)) (q (w 0x32c2a5801502ae 0x4440c285610526 0x68c29482450086 0x169c06b86490112) (w 0x440148591009a 0x541a682f4802b 0x5f406b8649001a 0x1644008804d0b4e))) (q (q (w 0x35c47c40158052 0xa42c880150d2e 0x20c40ad808c8223 0x1a5c08884ef02af) (w 0xa42c880d7002a 0x26c04b8156802b 0x1a5c014859102fa 0x1342d380110086)) (q (w 0x35e00a88888137 0x164400886950d2d 0xf7a04dc09b0052 0xa42c8817d0132) (w 0x44044804d0b4e 0x5600a85ab0136 0x1a5c04cc14f0b49 0x1342d380150ac2)))) (q (q (q (w 0x112008c0d70022 0x117c047401584da 0x23e13682b0809b 0x15fa04dc91f055d) (w 0x92206bc5310062 0x11d42be4111894a 0x6d20a7c6450b32 0x13ec19341578cce)) (q (w 0x1144048415b87ba 0x21741a4417d86fa 0x6fe19a83a08347 0x1d2a0eac4eb0741) (w 0xac20ebc3b10602 0x8740df41ed87b2 0x85e02f817c837f 0xeaa10dc7610b59))) (q (q (w 0x1fec0da83af01d6 0x146c1be4235839e 0xfd4219424b83f2 0xa46131867e84ab) (w 0xd2214dc02b08a9 0x7541d142a38022 0x14d4082814c83ab 0xc7633783a0829b)) (q (w 0x207219ac13f0799 0x1ba4192434b826e 0x4bc06f862a8747 0x41444240df8202) (w 0x26e01d809a825f 0x50c0ee88a90259 0x56e1aa815a83bb 0xab21ecc6bd0bb5)))))) (q (q (q (q (q (w 0xc9c33a83f70d5a 0xff623185a687bf 0x441be44118b66 0x10be29e85de8827) (w 0x104c25882c50821 0xac0a485310b4e 0x1702208c03d0086 0x21d42f3842f0496)) (q (w 0x4421e85a706fe 0xd8c01e817f0056 0x1044113843b05d2 0x89e03c80430292) (w 0x92e2aa825b0d7d 0x13ca208c0930ac5 0x1222217c07f00e6 0x89c01584338022))) (q (q (w 0x1aec36982a2844f 0x218a22bc5730ada 0xa4297445f8db6 0x119e017845488c7) (w 0x1b3223cc0310555 0x11ec05c449586de 0xdd61ba839288f7 0x12521c9c2270309)) (q (w 0x16a224ac5a50c4e 0x16b42d385b30506 0x56c2d942838b5e 0xd1a0adc5af0b5a) (w 0xe4c0c044a98586 0x7c413b83188303 0xe4e07e83be8633 0x18b20f5c1eb0125)))) (q (q (q (w 0x1e40e944ab83ce 0x23603c808c83a7 0x1ba0adc01102b5 0xa410b406f8022) (w 0x1562048054895f 0xd0a0f3c1e7098d 0x5c046434380fe 0x12fe00884ce811b)) (q (w 0x8f2263c439015d 0x73441c423d8586 0x118c02f8156899f 0x84e109837482af) (w 0x16ac2d2855900dd 0xb42c2406f8b52 0x63c19143758a6e 0x1f94073881c88c7))) (q (q (w 0x136601681ea89af 0x138e2d483a30b21 0x31c34880e50f7d 0x44271856289df) (w 0x13f617f85c489c7 0x21e0038009010d 0x9ba27ec4fd0b71 0xa0417b426f83f2)) (q (w 0x334478428185ea 0xe9c08983ac8a03 0xb2c0c881928227 0x64e11587ce8323) (w 0x1e02165c0d50b55 0x238c1a343ad845e 0x8ee11d830c8a0b 0xcea0dbc13f036d))))) (q (q (q (q (w 0x14841d0430d8a32 0x145638180408a1f 0xb4e13c82d3056d 0x12aa28bc01d1025) (w 0x4448544ab81e2 0x146e313874e8a33 0x13d228ec3d50f59 0xcb43ee82bd03ee)) (q (w 0x442d4821d009e 0x113c045404f8b5e 0x69c0e982f90392 0x2cc2a585b7009e) (w 0x10c07085b3013a 0x1924008868f001a 0x20c216882a8117 0x3840d381d3038e))) (q (q (w 0x19240068043013a 0x32c2a585b68107 0x22c0418293009e 0x274070868f0e9e) (w 0x4aa045c6490086 0x13e3478043009e 0x76c2188199098d 0x4ae0d485b70caa)) (q (w 0x29c17282cd0b55 0x66441585b50a62 0x62400880b30336 0x6744504189883a) (w 0x69c17c844f0b6a 0x4ac0c48533001a 0x614027844d0392 0x1924008808b030e)))) (q (q (q (w 0x10c07085b3013a 0x10c407e83f8809f 0x61c0c4812e8117 0x22c0cf8043030a) (w 0x61c07085b3013a 0x232a045c6490086 0x3414983ab0232 0x7140bc868f048a)) (q (w 0x10c0708865038e 0x4ba045c6490116 0x2c00680830a9e 0x13a041c08b0c92) (w 0x13e32480830016 0x20e00886b30a1d 0x1692045c15d0d1d 0xbdc10c86ef0106))) (q (q (w 0xd0416040838012 0x1194258826f04ae 0x442d2832506fa 0x1f5a095c5ab0ac6) (w 0xc041fb851304c6 0x7dc04d857f00aa 0x4ac1d583af0e4e 0xc5c19085ab0b6e)) (q (w 0x2c00688af05f2 0x441ea808304ce 0xd94152808b0ac6 0x125410b85908107) (w 0x1c9c0fb809b0afe 0x22c2b18011048a 0xbdc13380830a8e 0x8cc10f412b801a))))))) (q (q (q (q (q (q (w 0x424f805f06e2 0x17c02680350072 0x151c2b182df0022 0x13604d857e806b) (w 0xf6c01a85910d9a 0xbdc133812b0b4a 0x158c1cc800b001a 0x20c1b282a50116)) (q (w 0xd7436e40358012 0x169a01ac0350b5a 0xd600480351132 0x1be40fb84b70e41) (w 0x9142d6843f0b62 0x4941484083875e 0x10ec06a84550afe 0x88c37181f5050e))) (q (q (w 0xd4c04185ab0c6a 0x2c00686dd0756 0x5d2041c5630022 0x135447584ed054e) (w 0xe8426e836b06b6 0x2042045c325090a 0x1f7a095c209045a 0x7d20aec379082e)) (q (w 0xab20bcc29d116a 0x52447d41898962 0x67e00d83308333 0x2320d3c24107a5) (w 0x23607f80791012 0x1a8c3fc842b092d 0xdec074833e842f 0x88e35783a8843f)))) (q (q (q (w 0x8ce42582b31065 0x1f82120c06d0d09 0x51447d42638152 0x25401182b0850f) (w 0x19e1be84bd00ce 0x5d2148c0a50481 0xb1c23c4293831e 0xa960ac8678853b)) (q (w 0x13a153c01d06fd 0x2dc464404f80f2 0x4b40ee834b026a 0x11ac44640b7819a) (w 0x40405b85b1019a 0x240c1e78138816f 0x49c066812d0756 0x40c2bc800d1192))) (q (q (w 0xa6e008829a83bb 0x2de05b80cd0f8a 0x33405b824f0ac5 0x45c35140b78af6) (w 0x239c07389310172 0x77406681a1028a 0x104205bc57b016e 0xdfc192864908ca)) (q (w 0x1f1401580e784a2 0x44005800f0026 0x15ec05b8363019a 0x6e40de8830822f) (w 0x39a08bc57b022e 0xac00880130016 0x2dc1b181170cf2 0x39e007857b019a))))) (q (q (q (q (w 0x15e400880170911 0x45e2bd80e70056 0x21442b184670b4d 0x14c412f85a5003a) (w 0x22ac2d8821f033a 0x45c423867902b2 0xd8c0738579025a 0x2dc2bd80cd0022)) (q (w 0x39e00d857a803b 0x1c0c043843f00dd 0x65433c80470a2a 0x2e40a2890702c6) (w 0x7840068009026a 0x5c2b180b70972 0x39c2bd80cd003a 0x239c0a288aa810f))) (q (q (w 0x15ec04380b79192 0x39c2d286ff003a 0x97c1b785a4810f 0x15ec04385790b62) (w 0x1c3438b8046822f 0x2dc0ca84c90026 0x4dc05c81450cf2 0x4c42bc810f022e)) (q (w 0x15ec00e80cd010e 0x43e2288412810f 0x6ba08bc0630a8d 0xf140e241378432) (w 0xe7c10c80eb05ea 0x113a0acc3b1096a 0xfd40eb4163839e 0x6f61aa845c8373)))) (q (q (q (w 0x68a0eec1cf08b5 0x4fc227849905c2 0x1a642d941e187ea 0xbec17e867e8563) (w 0x30607880c0857b 0x175a160c83f0b65 0xabc1368537058e 0x99404242e18556)) (q (w 0xcc6016853084cb 0x16ca1adc31505e5 0x1ec342437187e2 0x2e408a88f286f3) (w 0x189c4878809038a 0xf16241809286f7 0x9742f9843f0bc1 0x11521e7c5c304be))) (q (q (w 0x6c1e743d38076 0x16bc0dc85b0879f 0x3a402c41b98b6e 0xfd42124059872e) (w 0x86c2d840e984da 0x1e5c20286c48437 0x8ac3e082f087e3 0xcde19b862885e3)) (q (w 0x16ca1fcc6a30b65 0x5142d9427d84fa 0x51e0a385b2828b 0x16ca200c4010b65) (w 0xfac2d944038806 0xfa61f485b287d7 0x16ca1f6c3ed0b65 0xf541b1435d86ba)))))) (q (q (q (q (q (w 0xf8e1f185b286c7 0x16ca1f3c3e70b65 0x9ec2d9427984f2 0x5260a485b284f7) (w 0xd82202c7030b65 0x1dd42d9436187aa 0x105e3cb85b28823 0x16ca20ec7930b65)) (q (w 0x13442d9442b8c0a 0xa5e14b85b2885b 0x16ca1ffc3ff0b65 0x1fb42d944318f32) (w 0x116e42085b2889b 0x16ca22ec3d510b5 0x206c2d944678eae 0x120e1ea884288f3))) (q (q (w 0x16ca203c4070b65 0x18ec2d944898e22 0x127e3a085b2892f 0x16ca25bc6a70b65) (w 0x1f2c2d944c78f7e 0x134641985b28993 0x16ca287c8d90b65 0x8542d9432b8656)) (q (w 0x148641485b2842b 0x16ca293c53f0b65 0x1e742d943d187a2 0x14ae3b385b28a53) (w 0x16ca296c7f90b65 0x171c2d9416582ca 0x14ce1ea86228a5f 0x16ca29bc6c50b65)))) (q (q (q (w 0xf541a1453d927e 0x14fe4a885b28687 0x74a2a2c9470b65 0xf5417441d387aa) (w 0x10602085b285d3 0x16ca2a5c7b70b65 0x1b342d9432f865e 0x6860d085b28a9b)) (q (w 0x16ca0a6c3d50299 0xf541414495892a 0x56e1ea815a8507 0x115a070c0e10b65) (w 0xf54140445787aa 0xeb61d685b28503 0x16ca28ac5150b65 0x85c2d944ef89de))) (q (q (w 0xa1e14385b2842f 0x16ca0bcc1790b65 0x8cc2d94035806a 0x153e3ec85b28467) (w 0x16ca169c2d30b65 0xf5400e41998332 0x2de05b85b2803b 0xc321eac3f10b65)) (q (w 0x6d2186c0110606 0x18c18181cf08c2 0x16ac12e809880c7 0x18c2a38241014e) (w 0xd2428984bd0cca 0x164444a830106fa 0x12fa04cc5a9011a 0x6d6015813f0876))))) (q (q (q (q (w 0x10ec09983bb0de1 0x5c2c881b50a1e 0xc9c32f803f0056 0x97c2d8808d112a) (w 0x16dc04c83b90b4a 0xc342a340998b5e 0x1ec03685a50b52 0x264349851100b6)) (q (w 0x126204cc5af0b6e 0x16c0368547039e 0x6d604685910d26 0xeac14a834d1099) (w 0x16a411782f505ee 0x16442db8547093a 0x169212fc103011a 0x29c2d5825d0256))) (q (q (w 0x151a04bc09704be 0x1a14120805b0a3e 0x5dc23e8665012e 0x16dc09f81b50056) (w 0x93c05d808d0b22 0x25c1ae8268812f 0x25e04688950132 0x5e00b81031025)) (q (w 0xc72036c06d0d25 0x4fc0ad40298052 0x8ec21140998afe 0x692095c3f50fa6) (w 0xc5c3de416182c2 0x6d644387c2834b 0x23ca11dc35d110d 0x45c2d440f781ee)))) (q (q (q (w 0x5cc0628170822f 0x2d439880ce818b 0x5ce27280dc819f 0x80212ec7f30b0d) (w 0x24342f0425f84da 0xa9e153834e852b 0x113a18ec26d0345 0x16dc2d485470606)) (q (w 0x6e60dc85b48693 0x68a1a6c55d0b6d 0x9b424c8015083e 0x14ec379434f827e) (w 0x19d431882ae86fb 0x206415643f1864e 0x19d428682ae855b 0x159c157c011064e))) (q (q (w 0x107e0f2802b04ce 0x107a22ac01108a9 0xd342c8441f8536 0x10a621483ea869b) (w 0x118620f80430b4d 0x1184133802b07e1 0xfc620f80190022 0x122176c2ed0a11)) (q (w 0xaba024c1e507e2 0xfc2d3802b04ce 0x21b2024c41f0092 0x11dc0a741e584ca) (w 0x9960188292829f 0x125c0fa829f0759 0xa4e1ae841d044a 0x9f4208842d0c3d)))))))) (q (q (q (q (q (q (q (w 0x1c4c26b80b8853f 0xd7411d81010a4e 0x212c21c82688477 0x7c420b42af86ba) (w 0xefc1e1843d089a 0xd741f4837102be 0xfe4158842b01c6 0x10f41df844c82bf)) (q (w 0x7c413c82870172 0xac421580e306ba 0x10a21d6c2af02be 0x230415d838f02fe) (w 0x57c1d6827f03ea 0xd741fc823f02f2 0x57e157842b0562 0x23041cb81ef08cd))) (q (q (w 0x5142958529052e 0x57c00984310226 0xac421580e306ba 0x10f420b40e3855e) (w 0x7d4103827f0872 0x57e071835d047e 0x2cc1cb822d0911 0x9e421f82af8792)) (q (w 0x7c411f852d07f2 0xac621e835d02be 0xe5c0bf81b509a1 0xabc05982b7067e) (w 0x14b41fc843f0792 0xa5c0f8823f02f2 0xac421e835d02be 0x4c218415f8872)))) (q (q (q (w 0x10fc23341b582be 0xe9421c81f303e3 0x1f0a0f9c15f036a 0xabe1ae80b5028a) (w 0x68415788b70225 0x2d445f411386ba 0x44c1098397043e 0x2d445d411386ba)) (q (w 0x414089840702ca 0x105c13f82b304d2 0xd740fa83bd087a 0x6d41d2843901c6) (w 0x7c2071c1f302be 0x6d41d2843903de 0xf82071c0e302be 0x7d2089c3690652))) (q (q (w 0x202405c415f84ee 0x37e08080df10e2 0x842080c2290809 0xd74203415f82be) (w 0x7d40bc886882cb 0x6d413c82b6836b 0x38c43f41b582f2 0x4c218876f077a)) (q (w 0x143c1ae81b5047e 0x6d61ae81b5047e 0x54e0a981550639 0x7c61ea84030a6d) (w 0x7ce09d83f307d5 0x13fa108c01107a5 0xaf20e7c30b039e 0x84e00883f7024a))))) (q (q (q (q (w 0x15ea055c0ab06a1 0x23b2090c0110242 0x87e082852d06ba 0x48211fc10508bd) (w 0xc02090c0eb0236 0x4400a42778022 0x9fe0088322802b 0x472091c0110245)) (q (w 0x44049411d8022 0x24600880908127 0x5c20bac01102e9 0x440bb41718022) (w 0xabe00883f682ef 0x1a82158c01105c9 0x4417342b78022 0xb9600882ea8577))) (q (q (w 0xc9a173c0110649 0x441d042eb8022 0xc2e00886408603 0x252191c0110681) (w 0x4429240958022 0xc9e0088824864b 0x109a194c0110849 0x4430c433f8022)) (q (w 0xe3e008844e8683 0x128a1cbc01109e9 0x4425643a18022 0xeb600884ec874b) (w 0x1121e1c01109f1 0x4412a40458022 0x78e00881e284ab 0x7520ebc01103ad)))) (q (q (q (w 0x440df41d58022 0xf2600883de837f 0x118a0d1c0110345 0x441d143d38022) (w 0x19e00880668747 0x782045c0110115 0x440be41e18022 0xf1600883c482fb)) (q (w 0xd22074c01101d1 0x440b143498022 0xdf6008837c82c7 0x3120dcc0110371) (w 0x441a740c58022 0x9960088264869f 0x54a18ec0110639 0x119404940118022))) (q (q (w 0x85e082821682a7 0x25a0e9c1d30a95 0x24222409782d6 0x151c078815687ab) (w 0xd342d785630b22 0x14b441082050326 0xdbc1dc8245092a 0x15ec17b827b049a)) (q (w 0x64e11582510036 0xf7e2c884af0a8d 0x64c24343e98ac6 0xfc62d586350327) (w 0x114c28982350b5d 0x17c173827706fa 0xc543298547069a 0xbe416f8345062e)))))) (q (q (q (q (q (w 0xee42b1822b05ea 0x16c412284950b22 0xa820c9c3f10326 0xf540c94205840a) (w 0x11dc3f5857a8327 0x16bc11587ff05ce 0x64c3e882e90b22 0xf563138280846b)) (q (w 0x11fc049802b08b9 0x104c173845108ee 0x8d40c980190036 0xe54361401b888a) (w 0x71c415882d0166 0x1f04005815f038a 0xbd437182510092 0xba403f84cd0876))) (q (q (w 0x64c11582350036 0xd843e883d48037 0x64c115801b0ede 0x111400c83e88037) (w 0x8ac37182f08167 0x57c024845c82bf 0x64c11582810326 0x2ec091415f80ea)) (q (w 0x64c1158280846b 0x57c31080b300ea 0x1d611580b311ea 0xba400d83371101) (w 0x93200dc0750326 0x8ac14083190442 0x6e313801b0326 0x15b203ac2050e3d)))) (q (q (q (w 0x57e2af80b388ea 0x1320a7c14f05cd 0xa840af826703ee 0x6c11585a705ee) (w 0x1a0c03a88f50af6 0x1c7c37184450032 0x53a026c22b0d06 0x18841b0876f0a3a)) (q (w 0x2c47a857b0036 0x1d61158405088a 0x161c157825d0b19 0x13412681f70136) (w 0x99c03a801b0b4e 0x8ac17b82f505f2 0x186c21d85748037 0x6c2b582af0586))) (q (q (w 0x169c02684450032 0x8ac17a82f900ea 0x13623b81228037 0xbca00dc6270035) (w 0x130435c407584fa 0x42c079409b8742 0x42e10e8849073a 0x6220a7c3bd0c01)) (q (w 0xf4c15d841307ae 0x1122018c18f0062 0xd74268415f8886 0x64e1d881be8313) (w 0x4460fc81110825 0x211a0dfc36707b9 0x1a42c84205854a 0xb2433f42218b52))))) (q (q (q (q (w 0x7d2109c1250426 0x6dc2a34027804e 0xac446f877c836f 0x93601581748457) (w 0xf7204dc0c30136 0x24c2150c18d08d2 0x396098813301ca 0xbaa098c2790569)) (q (w 0x112045c08b0d56 0x84a022c0950f72 0x4d42bd427984ae 0x3d607a857a826b) (w 0x15ea152c8710af5 0x54c25941c38386 0x37e06f857a82a7 0x15ea15dc60d068d))) (q (q (w 0x123c15e423b8476 0x104c15784b104be 0xc14376827484bf 0xbac1578675046e) (w 0x9d615b8540846f 0x33410280e5108d 0xec0da85a6840b 0x18942d342e98056)) (q (w 0xc6610486b085e3 0x138a19bc2c305e1 0xe8c2d443678112 0x1e9c0138058872b) (w 0x9e0bc835d0342 0x5f202cc83b02e5 0x1b6c10a417380b6 0x6d4160817f0342)))) (q (q (q (w 0xfd4086417986ba 0xc8415785b70592 0x16c28982f505f2 0xe640be83df07de) (w 0x169a10ac5b50b22 0x8541b342c18422 0xd9c11783cb0b56 0x19418281fa842b)) (q (w 0x5f412b82af046e 0x169c16180658b4a 0x85421b82930b6e 0x16d42c8836705be) (w 0x6c2d586df0b56 0x85621f81fb86ce 0xc443a382ed082d 0x10e43b4829386ba))) (q (q (w 0xd9c0fd8179042a 0x9ec0c4417986ba 0xd5c37a8328842b 0x924002880309aa) (w 0xbcc17a82670432 0x104c02d8317094a 0xd9419c817d07be 0x16440fd83670732)) (q (w 0x1f4a176c5a50b6a 0xc5c18a8653069a 0xd161a282df05f2 0x10e42db826b0dad) (w 0xbac28984fb068a 0x16d41b381fb07de 0x742c8857f027e 0x5e60bc81fb85da))))))) (q (q (q (q (q (q (w 0x5e42bf82e90865 0xd9c00d808903f6 0x11dc3f5801c82f3 0xb24282401d85ce) (w 0x3120fdc2570936 0x23ac207885f01b6 0x133c06081fb08da 0x15fc406813f07ea)) (q (w 0x144c175865f003a 0x169413b84c50a0e 0x5e42c885b50b5e 0x6c2d586df06ca) (w 0xc1c248401d86ce 0xabc12b805d0072 0x7aa02ec17d0672 0xcbc01582bf0576))) (q (q (w 0x1f0418d831f0e1e 0x30613e861f05f2 0xfcc1cf835307d5 0x31607784cf0766) (w 0xb0c04a805b0791 0x151a077c03b01b7 0x10dc060834d02ae 0x3c42d58367003a)) (q (w 0x21c0bc85af0b22 0x138414780dc8183 0xe42838901061e 0x95c0be8065055e) (w 0xb0c02e845504ee 0xd941e580c10b4e 0x164400e836705be 0x21c2d285ab0b6a)))) (q (q (q (w 0xd9c00d85ab0dbe 0xdc0198000803b 0x3bc2d3405d88aa 0x15fc2d585b50c4a) (w 0x761b3889f003a 0xb541974065887e 0x21a060c3110626 0x5e42c885af0052)) (q (w 0x55e198845481df 0x1c02135c2d70655 0xafc494428f91d6 0x1df415881e90056) (w 0x7341458267051e 0x16dc0dc878f0dae 0x164400e813f0872 0x15fc2d285af0b6a))) (q (q (w 0x13ec32f82770a26 0x16c4077817905d6 0x55c2bf406580ca 0xec13585a682af) (w 0x1940ab84550056 0x3bc00e83670afe 0x4da00ec3670036 0xb24086406584ce)) (q (w 0x9dc28982ff056e 0x16c17a822081df 0x7dc3938394821b 0xbac26d85b50436) (w 0x7b41e641378b4a 0x8a407585a90442 0x16441d383a90432 0x235c075c413097a))))) (q (q (q (q (w 0x16ac12d85a5026e 0x16d42d8859106c2 0x203413b84f10b5a 0x4de2db8439003a) (w 0xc8439a80650219 0x16c110805f0a8e 0x13a417584fb0b22 0x1c142d780910546)) (q (w 0x16dc2098451026e 0xbe41c74065803a 0xf7413381ab05e6 0xbac27d83f50652) (w 0xa14179410d80b6 0x95421182f90356 0x15fa09bc05b07ea 0x16940fd805d01aa))) (q (q (w 0x43409b83af01d6 0x1942da859106c2 0x13ec13b8513098a 0x1e6a075c01d05d6) (w 0x3642bf836d03ee 0x238c29880b111d6 0xb0c16685a71076 0x130c207840d057e)) (q (w 0x192c1848305039a 0xfd42c882550846 0x136c13b85130a0e 0x3ac04840b185d6) (w 0x1941fa80ef0b52 0xe6420984510b6a 0x15fa06cc8970796 0xedc24d88eb00aa)))) (q (q (q (w 0x148c05882610592 0x16c419f82770a0e 0x1941fa801d0b5a 0x19441a840b18b6a) (w 0xed41db81910a62 0x17c1a28547026e 0x9dc28985910442 0x16ac15f82eb09f6)) (q (w 0xcfc29180b10122 0xfd42d680d90b62 0x9dc28385b500ca 0x2c600e841308a2) (w 0x6ac1c7828b0255 0x154048806900be 0x56c38283290132 0x9dc28983f50162))) (q (q (w 0x11442c885b500ca 0x20f2032c01d0826 0x1d7c2bd406984fa 0xadc15f80448163) (w 0xa6c290404585fe 0xb6c38381f481b3 0x51406380b881d7 0x15fa086c183030a)) (q (w 0x16dc0fd805500ba 0x169c161826e80bb 0xc8439a807504ce 0x16c02f854700ba) (w 0x9dc26285ad0b22 0x16d404884130962 0x104c228806506ce 0x6c2d2405d803a)))))) (q (q (q (q (q (w 0x1761b3805d0257 0x17c17983170a8d 0xac034413780b6 0x164413e8137012a) (w 0x4440d2854680d3 0x169c048805b00be 0x16b42c885a500d2 0x16ac00d841308a2)) (q (w 0x74032836700ba 0x17e43f843b00bb 0xb741ba82750a71 0x99c1004065857e) (w 0x2ec3ea83ac80d3 0x85411281f48223 0xe140af413786ba 0xf74089802302aa))) (q (q (w 0x13ec26d81b307c2 0xac173845305d6 0x44e13087d68047 0x19405f8295055d) (w 0x5540118449057e 0xd5408483dd024a 0x136c24c813f066a 0xb401b82eb09f6)) (q (w 0x3641604023812a 0x1960be805b005b 0x3aa05fc1250cfd 0x7d410182db0472) (w 0x132c25482f081b3 0xf242d340eb8826 0x3be1fa80ee8213 0x3e32c800f0a2d)))) (q (q (q (w 0x161c157843b0b19 0x1ec1178280824b 0x51616181ce80f7 0xd5c26a88eb0455) (w 0xf740e682670b4e 0xfd40f086d7063a 0xb9c242813f06ca 0x7520aac2eb09f6)) (q (w 0x91c0fc84d306b2 0xb0c25482371076 0x8da0abc4130996 0x5c2bd415f856e) (w 0xd1c00d84f2802f 0x103a0c2c4130996 0x4fc1fa885f037e 0x121426d809a8323))) (q (q (w 0xc204dc2e705d6 0xe0c1a04031858e 0x6ae0e883fa834b 0x15ea063c0c70af5) (w 0x4b42bd41038206 0x4ce099857a825b 0x15ea07fc0ff0af5 0x4a42bd40cd819a)) (q (w 0x326064857a8253 0x15ea0d9c6c10af5 0x93c2bd41bf841e 0x746373857a839f) (w 0x11ca0eac11b0f85 0x120c2bd41e18236 0x7b608d885683d3 0x15ea100c46f0af5))))) (q (q (q (q (w 0x20c42bd4127824e 0x83e2bc857a8407 0x15ea10ac8d50af5 0x7fc2bd421b8a8a) (w 0x89625c857a83ff 0x15ea114c2690af5 0x22e42bd422b8d2a 0x3e607c857a846f)) (q (w 0x15ea11cc34b0af5 0x14042bd424788f6 0x956235857a849f 0x15ea134c8ab0af5) (w 0x46c119426b89de 0x8ce28b857a8237 0x15ea0cfc19f0af5 0x9042bd408d811a))) (q (q (w 0x9be1e7857a8483 0x15ea13ac53f0af5 0x2dc2bd428586f6 0xa2e153857a816f) (w 0x15ea147c2910af5 0x25c2bd40f781ee 0x1b6036857a812f 0x15ea072c0e50af5)) (q (w 0x4342bd4205840a 0x3e007857a821b 0x15ea148c3190af5 0x7340d8429586f2) (w 0x13ec0c582a101da 0xbac158848508a6 0x11c20c5c13f05ce 0x3160e680c50276)))) (q (q (q (w 0x158a088c1f70221 0x11dc08f41b180ba 0x30c1c182e70116 0x36616980d88117) (w 0x14640c280710201 0xac06c8531059a 0x16ac0c88175029e 0xb9c24282770a0e)) (q (w 0x16442db82eb09f6 0x1db42d441018186 0x6161cc836101de 0xeec01f814f01b1) (w 0x1462080c16b0202 0x169c161814f8036 0x5ac00b81850202 0x16b444083cb0362))) (q (q (w 0x40631c85b70b56 0x5e0d8816b002d 0x169c1ed82c302bd 0x79c1c388e882bf) (w 0x4f400081fd06da 0x12140b881750042 0x30c17584db05ce 0x23ac07681e68043)) (q (w 0x13140fd80170042 0x16dc08085a504ee 0x18e42c885ad0b56 0x3b621c80218b6a) (w 0x217c080c1f302e1 0x121413b85070a46 0x30c1b5835305ce 0x4f617584db0706))))))))) (q (q (q (q (q (q (q (q (w 0xaa415f82b90b4d 0x5dc19f82670056 0x121409f83f50dae 0x1ae40fb84fb05ce) (w 0x1fda0c2c2eb09b6 0x61404585a7007e 0x1ae40fb813d0776 0x16442d685b70186)) (q (w 0x6c4010839902d6 0x5c17584db01da 0x16c421f8020802f 0x220200bc5b5002e) (w 0x22e00b8021887a 0x1162d482210089 0x5e00b843b0115 0x158a045c2110ac5))) (q (q (w 0xb0c12f40ed8772 0x4f62da85ab0b52 0x151c0c2c28f0a61 0x29e05382408323) (w 0x7362d880b11119 0x79e00b81790ac5 0x8f417f807b0b51 0x25c2db85a707ea)) (q (w 0xa3c1dd41f3886e 0x7ce2da816b03e6 0x25c2db81450b4d 0x16ac0f98547086e) (w 0x16440e680170b6a 0x5160e6843f03ce 0x21fc12d801b0279 0x1b7a0e6c5b10b56)))) (q (q (q (w 0xbca075c55901d6 0x16a4133831700e2 0x10e42db81550dae 0x220409f85630732) (w 0x164417584fb0b6a 0x16a20aac01702f2 0x1b5c0ee82f90cfa 0x10e42db81b702c6)) (q (w 0xbac27d81550a8e 0x22042c8813f0b6a 0x16dc1fa818a82ab 0x99c15f81ac82c7) (w 0xfd436b818b0916 0xd941cc84370b6e 0xfbc283813f002e 0x62e17584fb0b22))) (q (q (w 0x169c161843702c5 0x5141b283990316 0x158c2da859102aa 0x5162d5801702f2) (w 0x5160a2843f02a9 0xe042ff84a102e9 0x10ac19380bb075e 0xeec15981cf0ef6)) (q (w 0x6d4015803f0312 0x51414c835d02d6 0x33a0aac01702f2 0xa2c06480b90272) (w 0x33e1ae843701f2 0x10dc06781550b69 0x5c0bc82990872 0x164a067c14502d6))))) (q (q (q (q (w 0x16742cb825b0b96 0x51421b81790532 0x46c0da40f9802e 0x1a429b411b86ba) (w 0xaf425883f3091e 0x16a420982af04fe 0xd741b282450eda 0x16ac21b887f0586)) (q (w 0x514067811b0b4e 0x23aa034c16b002e 0x9c24d80bb023e 0xbec17e8477014a) (w 0x16a417380eb055e 0xd7421b876d0782 0x33c08d85a70586 0x5c0a281790532))) (q (q (w 0x1a443f816b0776 0x16d407c84370b56 0xd7411440278872 0x28c01583c880d3) (w 0x14642a3803500e2 0x16ac2db82c30786 0x59201ac11b0b4e 0xe2c0ea80b50296)) (q (w 0x1c6034835d026e 0x5e414c803500d1 0x9c0b58017028a 0xa4c12940358b6a) (w 0x46c01a80e300e2 0x5e414c802700d2 0x5e0a2816b002e 0xb9c13f84850201)))) (q (q (q (w 0x45c3268184804f 0x16dc2d4834f04da 0xd604b85a70b56 0x5c21d8021002d) (w 0x1a621a81b0802f 0x17e00d805f10f9 0x8842d780230505 0x5ac2d685ab0b62)) (q (w 0x4fc00b82eb09f6 0x158c034863300be 0x643d982328047 0x8e011887f02d6) (w 0x6c491405f8872 0x16dc391809880d3 0x8c00b816b00be 0x6f42d740238b22))) (q (q (w 0x16dc2d885a50b52 0x12ac2d7405f8b5a 0xb9c23b85910b5a 0x8e0118071802e) (w 0x3b4299813d0b4d 0x10e443f8365048a 0x5c0118363003a 0x1894446401d886a)) (q (w 0x16c42b1833d0b4e 0x26617384650046 0x16ac01a80ed0dbd 0x12c400e80230112) (w 0xd62c880990826 0x6e417281850699 0x10f400e80170b6a 0x7401180970b4e)))))) (q (q (q (q (q (w 0xd42c8813f0132 0x8e01485ae803b 0x5c00e80298b22 0xd621c8880803b) (w 0x1052022c45b0089 0x2a4147800f052a 0x22042c8801702d6 0x18c0538546801f)) (q (w 0xb1c2d3845b0b52 0x3c29883bb0742 0x164400e835f0b5a 0x16dc2d785b11102) (w 0x144c02e85630b6a 0x12f4173845304ee 0x3e00b816b0826 0x151c03182950b51))) (q (q (w 0x158c2d780a9051e 0x226088829c803b 0x14c41dd8265058e 0x25c2d3801d803a) (w 0x114c25884bd001e 0xb9c2098513090a 0x1742da856304ee 0x5c440859102d6)) (q (w 0x220421e80350b6e 0x164400b8022801f 0x30c013400f801e 0x3a011c35f0b5a) (w 0x12ec0ad4027886e 0x164409f80998b6a 0x3c21d8017004e 0x2d621f800e814b)))) (q (q (q (w 0x158c022808b0b4d 0xd7c0b585ab0b6e 0x2d400b8027014a 0xb340318190808b) (w 0x18e2db85190b52 0x18c1dc845b02bd 0x144c052835f02d6 0x12f4173845304ee)) (q (w 0x16bc02285910826 0x152401385b7002e 0x1c405a800f0b56 0x18c1dc889c808b) (w 0x114c13b85130b56 0x16d420984bd05ce 0x16d404b85a7003a 0x1142c885b70ac6))) (q (q (w 0x114c242851300ba 0x104c25e84b105ce 0x5c01382770b5e 0xcdc06e401d82d6) (w 0x112c27381fb0b4a 0x4fc1fa818d099e 0x1141b2800f0796 0x9dc2898507098a)) (q (w 0x114c078886f090a 0x9c2db859105ce 0x9c19b814e80c7 0x2f41264045808a) (w 0x169c22588eb0a7a 0x144c16f8157018a 0x21bc15184e9090a 0x7ec173845301e2))))) (q (q (q (q (w 0xcea038c277098a 0xb0c1858273004a 0x16a428c82ff0592 0x1142d2825700e2) (w 0x164420984bd00c6 0x16d444b80270b6e 0x3c2d7805d0ac6 0x99200bc01d002e)) (q (w 0xb9c242818f0112 0x5a00ec4130962 0x3e2bf800f0876 0x23a00bc36f041d) (w 0x13ec20984bd035e 0x9b415184e905d6 0x16dc38284b4804b 0x1162d880278b5e))) (q (q (w 0x6c2031c0f7048d 0xd340dc40718042 0x1c40538021006a 0x16da010c0b11102) (w 0xfcc2d885af03ae 0x4cc024817f07da 0x94431380130e9e 0x1c400c80a7069a)) (q (w 0x220400780210872 0x15400740218162 0x17445e805d0aea 0xd6010843b0042) (w 0xf642e880250bb9 0x94410c80d50b2e 0x10fc00d820d0b4e 0x6400780210162)))) (q (q (q (w 0x96010843b006a 0x89405c813500c5 0x1b405740498042 0x64021852f0142) (w 0x10fc00d8049050e 0xd401080b106be 0x93c012c00f004a 0x1e9c0df4035801e)) (q (w 0x33401a836310a2 0x11a01ac00f004a 0x39c0248205032a 0x8401a8291016e) (w 0x5a010c025001e 0x3c01280210032 0x5e2e581b0801f 0x3e00b8029001d))) (q (q (w 0x3c21e88810876 0x227a00bc923001f 0x3e00b843f001e 0x67c00740178352) (w 0x9607f800e8043 0x3a014c51d001d 0x51c00740358286 0x12607e800e808f)) (q (w 0x3a02ac105001d 0x1dc007405d80fe 0x1b603e800e80c7 0x3a038c079001d) (w 0x704007407380e6 0x1e60e2800e80ef 0x1aa03ec1c7001d 0x524007406b802e))))))) (q (q (q (q (q (q (w 0x22607a800e80ff 0x3a045c0fb001d 0x764007408f83b6 0x2860d9800e812f) (w 0x3a052c7a5001d 0x11e400740a7902a 0x2c60f4800e815f 0x3a05ac01701e5)) (q (w 0x142c00740b7854a 0x146028800e818b 0x3a067c203001d 0x198c00740dd8ce2) (w 0x3b624f800e81d7 0x3a078c4b7001d 0x132400740f3898e 0x3de281800e81eb))) (q (q (w 0x3a07cc8cb001d 0x85400740fb87a2 0x3fe1a1800e81fb 0x3a080c22b001d) (w 0x1e4400741058a96 0x45e2a6800e8223 0x3a08dc535001d 0x534007411f9002)) (q (w 0x4be097800e826f 0x3a09cc495001d 0x604007413f902e 0x516113800e8287) (w 0x3a070c0e1001d 0xe4c0074147885e 0x52e135800e8293 0x3a0a6c217001d)))) (q (q (q (w 0x234007414f8a9e 0x50600b8140811b 0x3a0aac199001d 0x564007404f809e) (w 0x566404800e82af 0x3a0adc275001d 0x111c007415f850a 0x5960e9800e82c7)) (q (w 0x3a0bac23b001d 0x87c00740df81be 0x3e11f800e82f3 0x2e200bc0170215) (w 0x50a05bc0b703a2 0x227a063c19b018e 0x72403b410b8036 0x616010887e8303))) (q (q (w 0x62622a803b0afd 0x119412b82130125 0x16a42da85a505ce 0x42c01085630afe) (w 0x24e0c2843b0b56 0xd8436d86dd01bd 0x4fc0ff8440830b 0x61408b814b01e2)) (q (w 0x57a09fc0930206 0x354049414b804a 0x5c0fe839682bf 0xf6446d85bb00ce) (w 0x15ac2ed85d10bba 0x52c18084eb02be 0x13da00bc10b027e 0x3b414b810502b6))))) (q (q (q (q (w 0x4fc1af801700fe 0x10ec31a40178126 0x65c0a14017802e 0x31c04481290172) (w 0x5e00b85aa80cf 0xc941b4840b0651 0x5541aa84dd04da 0x17441af85dd0602)) (q (w 0x24e2e485db03f2 0xbca00bc08d002d 0xd7a085c31104f6 0x9f41ad841101d6) (w 0x2da085c0170216 0x6242b140b782b2 0x4fe27b83ea8253 0x169a0a5c439002d))) (q (q (w 0x6242d341298252 0x56e12a892282ab 0x5c21f80211245 0x16c0be85628043) (w 0x616081820082bf 0x16da03bc13f00ed 0x16942d48547061a 0xd8436e413f8b5e)) (q (w 0x40c01080df022e 0xac04a856281bf 0x61408a80fd021a 0x8436d836101e2) (w 0x25606f805b0206 0x33c0e484390371 0x91409c8095002e 0x10fc00b843d0042)))) (q (q (q (w 0x10e404c40cf802e 0x42c012807d0276 0x3405b4099802e 0x26401281170502) (w 0x17a04cc021012a 0x52c08b830109d6 0x2540678099004a 0x10fc00b843d0042)) (q (w 0x6040dc405f802e 0x26601280950296 0x17a067c6d108ad 0x26409d80cf02e6) (w 0x1da02fc0950296 0x52c02f807f052e 0x9404a835f0042 0x5c21e8017087e))) (q (q (w 0x17e012807c802f 0x40439f817f0265 0x5c010802500be 0x16a200bc01700e2) (w 0x16bc2d285b70326 0x18603085a88043 0x8203bc4050251 0x16c40198037016a)) (q (w 0x1dc2b184550afe 0x34047810702ea 0x45400b80a1016e 0x86058802500f2) (w 0x8405c80c902b5 0x94058805f008e 0x18409f4021802e 0xab2019c5630a8e)))))) (q (q (q (q (q (w 0xe041dd82ef07ca 0x99c0b381a700a6 0xbd436c85a70096 0x11e0b0821b05ee) (w 0x34023806f0ac5 0x46404b83f90142 0x2dc05c826904de 0x9411c807902b2)) (q (w 0x84058843f086e 0xc0c00a4047802e 0x11a00ac5690aee 0x11e00b808702be) (w 0x72449c824b0121 0x9dc289841308a2 0x11c21a887d09e6 0x17e246857e80a7))) (q (q (w 0x114402f80150a85 0x17431285a70826 0x5c023843500e6 0x21f200ac0b100b6) (w 0x2c400a843d02e6 0x8240944015808e 0x17e00b80470386 0x72a030c1cb008d)) (q (w 0x11c04480b900be 0xb4428a824280bf 0x49c1f1841b0e16 0xf1c11b81c30722) (w 0x1e421a8097023e 0x1f40738007001a 0xb62037c017016e 0x4c415a81f507ce)))) (q (q (q (w 0x7d2039c2d1002e 0x1cc1bb820707fe 0x1ce00b85150486 0x15c41182ef0789) (w 0x82c3b5815d0832 0x1f8c36c81ef10f2 0x1cc02580530276 0x20b408c812d0176)) (q (w 0x1c03780ad03be 0x10f421a80e7001a 0x1e403e8175008e 0x5400b805f016e) (w 0x16aa003c0610c4e 0x106c15f85a90e7a 0x51c028813306e6 0x10d4012805d0012))) (q (q (w 0x10040578017087a 0x8407a805b04ce 0x10ec00a8047000e 0x9540e54007808e) (w 0x50c0cb80e500ce 0x1c00b80cd008e 0x2409a80b88013 0x65c0728067025a)) (q (w 0x1c06680c70286 0x1e0468017008e 0x201413840098102 0xe2427084e5094e) (w 0xac420781a30512 0x141c05e816d02de 0x5601b83f504ee 0xeaa00bc1ed000d))))) (q (q (q (q (w 0x22010c22f00aa 0x158c16080d30c4a 0x5402640258afe 0x10cc173801f0076) (w 0x1c2da85b702fa 0x248c21d83cb06ca 0x562b18009004a 0x48a012c2bf0659)) (q (w 0xd4c13383e102de 0xec2d380170e72 0x115423b84fb0056 0x5400382e705d6) (w 0x562bf85630012 0x8403c8119109d 0x5e052805d00aa 0x860cd80cb0285))) (q (q (w 0x31406580490171 0xde0c1818700fa 0x4ec36b8267104d 0x1642544047806e) (w 0x16a402385a70586 0x141c27d802b00b6 0xce40be80ef0996 0xfd4209827705d6)) (q (w 0xd942d585b50b6e 0x1c21b83cb0732 0x87417f8024808f 0x962db85a90a32) (w 0x1b3c124839b0239 0x403580050006 0x104c252802505be 0x7c01582770a26)))) (q (q (q (w 0xb9c23b833902fa 0x622c85b70b5e 0xfd400083230b4d 0x16ac2da85b703f6) (w 0x11c20984cb08a2 0x54491843704b2 0x1694491843f000e 0x248c24380148003)) (q (w 0x1e2000c5630002 0x3e411680550d8e 0x169c0178531033a 0x244015805b0c4a) (w 0xe209845108aa 0x10ec0018361001d 0xe00a8001086a 0x3742d481e30a8d))) (q (q (w 0x67407c808b0036 0x18942d3802f0a62 0x1154048802b00b6 0x16010841308a2) (w 0x55c09d82e30b51 0x244015805b03c2 0x144c209845108aa 0x13a417584fb04ee)) (q (w 0x114382800f8546 0x13a400385b1000a 0x10ec2d785b70546 0x10d400a80010006) (w 0xd4c09d88588007 0x1639b80370e72 0x16a407488050925 0x73421c85b50b6e)))))))) (q (q (q (q (q (q (w 0x142d380390036 0x13ec015809100b6 0x104c175845508a2 0x541cc83650006) (w 0x440a040058002 0x10e42db81b90dae 0x16a409e803904da 0x7c12285b50b4e)) (q (w 0x115420984510122 0x5ac00d82eb09f6 0xd9400283630a66 0x1600180150002) (w 0x9a008c3610edd 0x16ac21c85b7001e 0x13a42d785b10e0a 0x4400386350546))) (q (q (w 0x1600a8001000a 0x169c00d843f0279 0xc3128365048a 0xb2a000c001000a) (w 0xc0008005087e 0x3542f04001802a 0x600085628007 0x10ec4404005826e)) (q (w 0x1c0908028801f 0x1b2a008c2e708ee 0x59411782530d8e 0x10c04e8037006a) (w 0x2204000843701ee 0x56000807b0022 0xcca00fc04f0001 0x104c26584df0f12)))) (q (q (q (w 0x10ec21b801f0b4e 0x5400888810002 0x4242d540158b56 0xac01e814507ca) (w 0x3fc00980a302c6 0x44000804f0502 0x7e00f80108027 0x16ea010c23506fd)) (q (w 0xe06a80030126 0xb9c23b83630041 0x1c00f800f0006 0xe00880150026) (w 0x3e001836f0051 0xf9420984b107f9 0xac021803d0876 0xc00d88810002))) (q (q (w 0xc000874f001e 0xa2001c00100e2 0x794091400b8016 0x5a007c2e708ee) (w 0xc0528315087e 0x4e1a485b48023 0x4a00ac4390005 0xeac00680a3028a)) (q (w 0x4bc41581c90232 0x400a80550236 0x16d2002c011000a 0x10fc0dd400d8062) (w 0xc0008005014e 0x4621e8002800b 0x202009c71d0005 0x141b1800703da))))) (q (q (q (q (w 0x3429840058026 0x142d380110afe 0x4021874e800b 0xac31882e0801b) (w 0x12c400d874f0032 0x3400885a70826 0x160008013000a 0x98c054800b013d)) (q (w 0x1c400280010006 0x54c15540018002 0xd7414c88c303ee 0xe2d38001000e) (w 0x382002c0010299 0x7ac048802b00b6 0x2e2005c001000e 0x32c0b48223077e))) (q (q (w 0x3ec079810500aa 0x36000835d01da 0x15fc2b1810f09b1 0x27a008c0070a62) (w 0x3aa009c1bb00e2 0x40bc401584fa 0x6603683c8802f 0x7e00080c100e9)) (q (w 0x16b42da80c30349 0x86298857f0b62 0x5ec12281390021 0x6428c40118002) (w 0x14c416285ab01ae 0x10f421a82450272 0x5ec00885110b4e 0xb1400e40198002)))) (q (q (q (w 0x14c42da85110b4e 0x4e4008857f0032 0x66000817b048a 0x41228139001d) (w 0x10f40bd8019000e 0xbfc089400f8876 0x9dc28980010a32 0x16dc2d783b10b52)) (q (w 0x16c404d85a6803b 0x4e42bf83bb0042 0x16d4000817b048a 0x1c00c85ad001e) (w 0x5c409d811a8043 0x15fc06182e7090a 0x1c00082450272 0x8c1668896804b))) (q (q (w 0x16d42d680250042 0x4400385310afe 0x4e400c800f0776 0x3e000817b048a) (w 0x52008c581059d 0x21b416740158002 0x96c00840198ad6 0x21401d89428023)) (q (w 0x8600385710b82 0x6200bc435002d 0x1c01d80210022 0x5443c80118b4e) (w 0x110200bc87d002e 0x442b14005800a 0x5c002801510f2 0xb0c00140058036)))))) (q (q (q (q (q (w 0x169c2d585b50007 0x169c00082990076 0x1fc4002843b002a 0x40a7801b01ee) (w 0x21cc0f68154800b 0xa6400385ab0b62 0x46004800106ba 0x44000892d0271)) (q (w 0x4200ac4370023 0x13f421040178876 0x19ec12485bb0b8a 0x5dc240847d0cba) (w 0xebc1c681a10176 0x8641f980b90276 0x14dc0f8837107f2 0x7dc15980550222))) (q (q (w 0x1c0da802b1186 0x66000835d0292 0xce42dd80030b85 0x1c00c85a70076) (w 0x5c00a8011000a 0x41ae876f0afe 0xb2a001c5630012 0x4421b800d0876)) (q (w 0x10fc03440038006 0x1c7400140058006 0x169c04187da8013 0x1407180090312) (w 0x2ca002c0030002 0x1c002855f0532 0x1bfc09c40058002 0xc21f80010013)))) (q (q (q (w 0xa340d54003800a 0xf0c1d2837d04c2 0x16c421a85b702a2 0xc2d784090002) (w 0xb2002c43b0a8e 0x42d5800500c6 0x742d8400584ba 0x1420484350b56)) (q (w 0x162b1843b0006 0x362d282790865 0x16d2008c00100c9 0x15fa00ac5ab01b6) (w 0x342d440118022 0x14006c5ab0b6a 0x14642d540178022 0x5e31280168033))) (q (q (w 0x16ac2da82c30031 0x5e00b82c0803b 0xbfc09286250fdd 0x5c2c3858f0b0a) (w 0x4644086390022 0x5e2d580d10255 0x169c2bf803b0029 0xd7c0008017053e)) (q (w 0x4600280110006 0xac06c8231017d 0x3422a82c90b4e 0x16ac2da8019003a) (w 0x18e4002800f0002 0x162b1857f0022 0x158c002810f0015 0x12005c439000b))))) (q (q (q (w 0x17400f400d887a 0xca008c00502aa 0xb5c31280410156 0xc002800f0002) (w 0xe008800b02aa 0x1fdc0fb86b9114d 0x30c22a85a70056 0x15fc2d685b50312)) (q (w 0xbac26d800f000e 0x158c0028003001a 0x1421f80010012 0x169c01f851a8003) (w 0x6c31c800f003a 0x4440889f0876 0xc05480128007 0xc21f800f0002))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h32 h55 h59 h61 h69 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2567521 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z1769 u33 33) u36 36),Z2995,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z707,(R (R Z2114 u73 73) u97 97),Z3577,Z707⟩,⟨Z1064,Z2333,Z3847,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),Z2647,Z4038,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),Z1880,(R (R Z3198 u61 61) u64 64),(R u1 Z420 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2161 98),Z3682,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),Z2365,Z3883,(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,⟨Z1440,(R (R Z2724 u55 55) u61 61),Z4063,Z1440⟩⟩,⟨⟨Z548,(R u98 Z1948 98),(R u128 (R Z3316 u96 96) 128),Z548⟩,⟨Z934,Z2224,Z3745,Z934⟩,⟨(R Z1256 u17 17),(R u63 Z2401 63),Z3939,(R Z1256 u17 17)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2787,Z4110,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z622,(R u40 Z2025 40),Z3464,Z622⟩,⟨(R u82 Z998 82),Z2283,Z3793,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3965,(R u82 Z1325 82)⟩,⟨(R u63 Z1566 63),(R (R Z2938 u59 59) u61 61),Z4139,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1789,Z3071,(R u69 (R u65 Z231 65) 69)⟩,⟨Z724,(R u34 Z2119 34),Z3591,Z724⟩,⟨(R u18 Z1081 18),Z2343,Z3859,(R u18 Z1081 18)⟩,⟨Z1394,(R (R Z2670 u36 36) u50 50),Z4045,Z1394⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1892,(R u128 Z3214 128),(R (R Z510 u66 66) u73 73)⟩,⟨Z810,Z2185,Z3716,Z810⟩,⟨Z1167,Z2378,Z3918,Z1167⟩,⟨Z1447,(R (R Z2748 u119 119) u125 125),(R (R Z4069 u32 32) u96 96),Z1447⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z1984 u7 7) u55 55),Z3327,(R (R Z562 u67 67) u73 73)⟩,⟨Z950,Z2235,Z3760,Z950⟩,⟨Z1274,(R u128 Z2473 128),Z3949,Z1274⟩,⟨Z1500,(R Z2805 u114 114),Z4115,Z1500⟩⟩,⟨⟨Z634,Z2065,Z3495,Z634⟩,⟨(R u82 Z1011 82),(R Z2300 u61 61),Z3803,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),Z3971,(R u82 Z1332 82)⟩,⟨(R u63 Z1572 63),(R (R Z2959 u123 123) u125 125),Z4155,(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R Z748 u7 7) u16 16),(R u34 Z2137 34),Z3632,(R (R Z748 u7 7) u16 16)⟩,⟨(R u82 Z1107 82),Z2356,Z3868,(R u82 Z1107 82)⟩,⟨Z1410,Z2682,(R (R Z4050 u32 32) u96 96),Z1410⟩⟩,⟨⟨Z522,Z1905,(R u63 Z3246 63),Z522⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2196 u59 59),Z3722,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2385 63),(R (R Z3925 u32 32) u96 96),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1469 u61 61),Z2755,(R (R Z4075 u32 32) u96 96),(R Z1469 u61 61)⟩⟩,⟨⟨Z610,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3337,Z610⟩,⟨(R (R Z966 u67 67) u81 81),Z2252,Z3765,(R (R Z966 u67 67) u81 81)⟩,⟨Z1288,(R (R Z2483 u104 104) u111 111),Z3955,Z1288⟩,⟨Z1519,(R u128 Z2903 128),Z4124,Z1519⟩⟩,⟨⟨Z648,(R Z2086 u33 33),Z3538,Z648⟩,⟨Z1038,(R Z2324 u111 111),Z3826,Z1038⟩,⟨(R Z1363 u59 59),Z2623,Z3977,(R Z1363 u59 59)⟩,⟨(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4161,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u69 Z341 69),Z1852,(R u128 Z3115 128),(R u69 Z341 69)⟩,⟨Z752,(R u98 Z2152 98),Z3639,Z752⟩,⟨(R u82 Z1120 82),Z2361,Z3876,(R u82 Z1120 82)⟩,⟨Z1428,Z2700,Z4059,Z1428⟩⟩,⟨⟨Z530,(R u40 (R u34 Z1917 34) 40),(R u128 (R u127 Z3293 127) 128),Z530⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2220 u123 123),Z3737,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1234 u72 72) u96 96),(R u63 Z2394 63),Z3931,(R (R Z1234 u72 72) u96 96)⟩,⟨Z1478,(R Z2776 u50 50),Z4104,Z1478⟩⟩,⟨⟨(R Z617 u68 68),(R u40 Z2014 40),Z3449,(R Z617 u68 68)⟩,⟨(R u18 Z972 18),Z2257,Z3786,(R u18 Z972 18)⟩,⟨(R u82 Z1316 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3959,(R u82 Z1316 82)⟩,⟨Z1534,Z2932,Z4132,Z1534⟩⟩,⟨⟨(R u69 Z658 69),Z2093,Z3560,(R u69 Z658 69)⟩,⟨Z1053,Z2329,Z3835,Z1053⟩,⟨Z1369,(R (R Z2641 u119 119) u123 123),Z4018,Z1369⟩,⟨Z1763,Z2978,Z4167,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1777,Z2998,(R u1 Z102 1)⟩,⟨Z713,(R (R Z2115 u73 73) u97 97),Z3578,Z713⟩,⟨(R u69 Z1065 69),Z2339,Z3848,(R u69 Z1065 69)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2652,Z4039,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),Z1881,(R (R Z3199 u61 61) u64 64),(R u1 Z421 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2163 98),Z3684,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),Z2368,Z3884,(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,⟨(R Z1441 u96 96),(R (R Z2726 u55 55) u61 61),Z4064,(R Z1441 u96 96)⟩⟩,⟨⟨Z557,(R Z1955 u104 104),Z3317,Z557⟩,⟨Z935,Z2229,Z3756,Z935⟩,⟨Z1262,(R u63 Z2402 63),Z3940,Z1262⟩,⟨(R (R Z1496 u95 95) u125 125),Z2788,Z4112,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z628,(R u40 (R u8 Z2026 8) 40),Z3465,Z628⟩,⟨(R u82 Z1000 82),Z2294,Z3794,(R u82 Z1000 82)⟩,⟨(R u82 Z1328 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3966 u32 32) u96 96),(R u82 Z1328 82)⟩,⟨(R u63 Z1568 63),Z2947,Z4140,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1794 u67 67) u97 97),Z3085,(R u69 (R u65 Z232 65) 69)⟩,⟨Z736,(R u34 Z2122 34),Z3596,Z736⟩,⟨(R u18 Z1083 18),Z2345,Z3860,(R u18 Z1083 18)⟩,⟨Z1398,Z2679,Z4046,Z1398⟩⟩,⟨⟨Z512,(R u69 Z1893 69),(R u128 Z3218 128),Z512⟩,⟨Z816,(R Z2191 u59 59),Z3718,Z816⟩,⟨(R Z1176 u95 95),Z2379,Z3919,(R Z1176 u95 95)⟩,⟨Z1453,(R (R Z2750 u119 119) u125 125),(R (R Z4070 u32 32) u96 96),Z1453⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z1997,Z3328,(R (R Z564 u67 67) u73 73)⟩,⟨Z952,Z2239,Z3762,Z952⟩,⟨(R (R Z1282 u73 73) u81 81),Z2474,Z3950,(R (R Z1282 u73 73) u81 81)⟩,⟨Z1507,Z2859,Z4120,Z1507⟩⟩,⟨⟨(R Z643 u5 5),Z2070,Z3496,(R Z643 u5 5)⟩,⟨Z1023,(R Z2302 u61 61),Z3806,Z1023⟩,⟨Z1341,(R (R Z2616 u55 55) u59 59),Z3972,Z1341⟩,⟨(R u63 Z1573 63),(R (R Z2960 u123 123) u125 125),Z4157,(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),(R u69 (R u65 Z239 65) 69)⟩,⟨(R (R Z749 u7 7) u16 16),(R u98 Z2145 98),Z3633,(R (R Z749 u7 7) u16 16)⟩,⟨(R u82 Z1109 82),Z2357,Z3873,(R u82 Z1109 82)⟩,⟨Z1414,(R Z2696 u114 114),Z4053,Z1414⟩⟩,⟨⟨Z524,(R u40 (R u34 Z1906 34) 40),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z524⟩,⟨(R u82 Z906 82),Z2211,Z3724,(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2388 63),Z3928,(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1470 u61 61),Z2762,(R (R Z4076 u32 32) u96 96),(R Z1470 u61 61)⟩⟩,⟨⟨(R Z612 u68 68),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3339,(R Z612 u68 68)⟩,⟨(R (R Z967 u67 67) u81 81),Z2253,Z3773,(R (R Z967 u67 67) u81 81)⟩,⟨(R u18 Z1293 18),Z2488,Z3956,(R u18 Z1293 18)⟩,⟨Z1520,(R (R Z2908 u104 104) u119 119),Z4127,Z1520⟩⟩,⟨⟨(R u69 Z652 69),(R Z2088 u33 33),Z3539,(R u69 Z652 69)⟩,⟨(R (R Z1044 u5 5) u17 17),(R (R Z2325 u111 111) u125 125),Z3829,(R (R Z1044 u5 5) u17 17)⟩,⟨(R Z1364 u59 59),Z2624,Z3978,(R Z1364 u59 59)⟩,⟨(R u98 Z1739 98),Z2965,Z4163,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u69 Z342 69),Z1860,(R Z3121 u123 123),(R u69 Z342 69)⟩,⟨Z755,(R u98 Z2154 98),Z3641,Z755⟩,⟨Z1129,Z2362,Z3880,Z1129⟩,⟨Z1429,Z2710,Z4060,Z1429⟩⟩,⟨⟨Z531,(R u34 Z1922 34),(R u128 (R u127 Z3295 127) 128),Z531⟩,⟨Z917,(R (R Z2221 u111 111) u123 123),Z3738,Z917⟩,⟨Z1235,(R u63 Z2396 63),Z3935,Z1235⟩,⟨Z1479,Z2781,Z4105,Z1479⟩⟩,⟨⟨Z618,(R u40 Z2019 40),Z3460,Z618⟩,⟨(R u18 Z974 18),Z2258,Z3787,(R u18 Z974 18)⟩,⟨(R u82 Z1319 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3960,(R u82 Z1319 82)⟩,⟨Z1535,(R (R Z2933 u59 59) u61 61),Z4135,Z1535⟩⟩,⟨⟨(R u69 Z659 69),Z2096,Z3572,(R u69 Z659 69)⟩,⟨(R u69 Z1057 69),Z2330,Z3837,(R u69 Z1057 69)⟩,⟨Z1370,(R (R Z2642 u119 119) u123 123),(R (R Z4019 u32 32) u96 96),Z1370⟩,⟨Z1764,(R Z2989 u50 50),Z1764,Z1764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1778,Z3001,(R u1 Z103 1)⟩,⟨Z716,(R (R Z2116 u73 73) u97 97),Z3579,Z716⟩,⟨(R u69 Z1069 69),Z2341,Z3854,(R u69 Z1069 69)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2654,Z4040,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z424 1),Z1886,(R (R Z3200 u61 61) u64 64),(R u1 Z424 1)⟩,⟨Z804,Z2170,Z3686,Z804⟩,⟨(R (R Z1155 u7 7) u55 55),Z2370,Z3885,(R (R Z1155 u7 7) u55 55)⟩,⟨(R Z1442 u96 96),Z2736,(R (R Z4067 u32 32) u96 96),(R Z1442 u96 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z1958,Z3318,(R (R Z559 u67 67) u73 73)⟩,⟨(R Z940 u17 17),Z2230,Z3758,(R Z940 u17 17)⟩,⟨Z1265,Z2435,Z3945,Z1265⟩,⟨(R (R Z1497 u95 95) u125 125),Z2795,Z4113,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z630,(R u40 (R u8 Z2031 8) 40),Z3467,Z630⟩,⟨(R u82 Z1007 82),(R Z2297 u61 61),Z3799,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),Z2594,Z3969,(R u82 Z1329 82)⟩,⟨(R u63 Z1569 63),Z2948,Z4153,(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1795 u67 67) u97 97),(R (R Z3092 u59 59) u64 64),(R u69 (R u65 Z233 65) 69)⟩,⟨(R (R Z746 u7 7) u16 16),(R u34 Z2131 34),Z3613,(R (R Z746 u7 7) u16 16)⟩,⟨(R u18 Z1094 18),Z2351,Z3861,(R u18 Z1094 18)⟩,⟨Z1403,Z2680,Z4048,Z1403⟩⟩,⟨⟨Z518,(R u69 Z1894 69),(R u128 Z3219 128),Z518⟩,⟨(R (R Z827 u72 72) u96 96),(R Z2193 u59 59),Z3719,(R (R Z827 u72 72) u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2380,Z3923,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1455,(R (R Z2752 u119 119) u125 125),(R (R Z4073 u32 32) u96 96),Z1455⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3333,(R Z588 u16 16)⟩,⟨Z961,Z2242,Z3763,Z961⟩,⟨(R (R Z1285 u73 73) u81 81),(R u128 Z2477 128),Z3951,(R (R Z1285 u73 73) u81 81)⟩,⟨Z1509,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4122,Z1509⟩⟩,⟨⟨(R u69 Z646 69),Z2076,Z3506,(R u69 Z646 69)⟩,⟨Z1025,Z2307,Z3816,Z1025⟩,⟨Z1349,(R (R Z2619 u55 55) u59 59),Z3975,Z1349⟩,⟨(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R (R Z2961 u123 123) u125 125),Z4158,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50)⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),(R u98 Z1839 98),(R u128 Z3110 128),(R u69 Z283 69)⟩,⟨(R Z750 u7 7),(R u98 Z2148 98),Z3635,(R Z750 u7 7)⟩,⟨(R u82 Z1113 82),Z2358,Z3874,(R u82 Z1113 82)⟩,⟨Z1423,(R Z2697 u114 114),Z4055,Z1423⟩⟩,⟨⟨Z525,(R u34 Z1911 34),(R u128 (R u127 Z3291 127) 128),Z525⟩,⟨(R u82 Z907 82),(R (R Z2217 u111 111) u123 123),Z3733,(R u82 Z907 82)⟩,⟨Z1212,(R u63 Z2390 63),Z3929,Z1212⟩,⟨(R Z1471 u61 61),Z2767,(R (R Z4077 u32 32) u96 96),(R Z1471 u61 61)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z2010 u111 111) u119 119),Z3341,(R Z615 u68 68)⟩,⟨(R (R Z969 u67 67) u81 81),Z2254,Z3774,(R (R Z969 u67 67) u81 81)⟩,⟨(R u18 Z1306 18),Z2499,Z3957,(R u18 Z1306 18)⟩,⟨Z1532,Z2912,Z4129,Z1532⟩⟩,⟨⟨(R u69 Z653 69),(R Z2089 u33 33),Z3540,(R u69 Z653 69)⟩,⟨Z1051,(R (R Z2326 u111 111) u125 125),Z3830,Z1051⟩,⟨(R Z1366 u59 59),Z2630,Z3979,(R Z1366 u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2966,Z4164,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨Z346,Z1866,Z3177,Z346⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2157 98),Z3642,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1150 u7 7) u24 24),Z2363,Z3881,(R (R Z1150 u7 7) u24 24)⟩,⟨Z1430,(R (R Z2721 u55 55) u61 61),Z4061,Z1430⟩⟩,⟨⟨Z544,(R u98 Z1936 98),(R u128 (R u127 Z3296 127) 128),Z544⟩,⟨Z922,(R (R Z2222 u111 111) u123 123),Z3739,Z922⟩,⟨Z1236,(R u63 Z2398 63),Z3936,Z1236⟩,⟨Z1490,Z2782,Z4108,Z1490⟩⟩,⟨⟨Z619,(R u40 (R u8 Z2020 8) 40),Z3462,Z619⟩,⟨(R u18 Z985 18),Z2259,Z3789,(R u18 Z985 18)⟩,⟨(R u82 Z1322 82),Z2525,Z3963,(R u82 Z1322 82)⟩,⟨Z1536,(R (R Z2934 u59 59) u61 61),Z4136,Z1536⟩⟩,⟨⟨Z660,Z2102,Z3574,Z660⟩,⟨Z1058,Z2331,Z3839,Z1058⟩,⟨Z1375,(R (R Z2645 u119 119) u123 123),Z4034,Z1375⟩,⟨Z1765,(R Z2990 u50 50),Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1780,(R Z3017 u114 114),(R u69 (R u65 Z221 65) 69)⟩,⟨Z722,Z2117,Z3589,Z722⟩,⟨Z1076,Z2342,Z3858,Z1076⟩,⟨(R (R Z1393 u95 95) u123 123),Z2656,Z4041,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z498,(R u69 Z1887 69),(R (R Z3201 u61 61) u64 64),Z498⟩,⟨Z807,Z2179,Z3697,Z807⟩,⟨Z1156,Z2376,Z3886,Z1156⟩,⟨(R Z1446 u96 96),(R (R Z2747 u119 119) u125 125),(R (R Z4068 u32 32) u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u40 Z1959 40),Z3325,(R (R Z560 u67 67) u73 73)⟩,⟨Z948,Z2233,Z3759,Z948⟩,⟨Z1268,(R (R Z2458 u16 16) u64 64),(R (R Z3946 u32 32) u96 96),Z1268⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2801 u114 114),Z4114,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z631,Z2064,Z3488,Z631⟩,⟨(R u82 Z1009 82),(R Z2299 u61 61),Z3800,(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),Z2598,Z3970,(R u82 Z1331 82)⟩,⟨(R u63 Z1571 63),Z2958,Z4154,(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1796 u67 67) u97 97),(R (R Z3093 u59 59) u64 64),(R u69 (R u65 Z237 65) 69)⟩,⟨(R Z747 u16 16),(R u34 Z2134 34),Z3620,(R Z747 u16 16)⟩,⟨(R u82 Z1103 82),Z2354,Z3866,(R u82 Z1103 82)⟩,⟨Z1404,Z2681,Z4049,Z1404⟩⟩,⟨⟨Z519,(R u69 Z1898 69),Z3222,Z519⟩,⟨(R (R Z829 u72 72) u96 96),(R Z2195 u59 59),Z3721,(R (R Z829 u72 72) u96 96)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2381,Z3924,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1464,Z2753,(R (R Z4074 u32 32) u96 96),Z1464⟩⟩,⟨⟨Z597,(R (R Z2006 u104 104) u111 111),Z3335,Z597⟩,⟨(R (R Z964 u67 67) u81 81),Z2250,Z3764,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u128 Z2480 128),Z3952,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1510,(R u128 Z2900 128),Z4123,Z1510⟩⟩,⟨⟨Z647,Z2077,Z3524,Z647⟩,⟨Z1032,(R (R Z2323 u111 111) u125 125),Z3823,Z1032⟩,⟨Z1355,(R (R Z2620 u55 55) u59 59),Z3976,Z1355⟩,⟨(R u98 Z1735 98),(R Z2962 u123 123),Z4160,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),(R (R Z1850 u68 68) u104 104),(R u128 Z3114 128),(R u69 Z340 69)⟩,⟨Z751,(R u98 Z2151 98),Z3637,Z751⟩,⟨(R u82 Z1115 82),Z2359,Z3875,(R u82 Z1115 82)⟩,⟨Z1424,(R Z2699 u114 114),Z4056,Z1424⟩⟩,⟨⟨Z529,(R u40 (R u34 Z1916 34) 40),(R u128 (R u127 Z3292 127) 128),Z529⟩,⟨(R u82 Z910 82),(R (R Z2219 u111 111) u123 123),Z3735,(R u82 Z910 82)⟩,⟨Z1215,(R u63 Z2392 63),Z3930,Z1215⟩,⟨(R Z1473 u61 61),Z2768,(R (R Z4078 u32 32) u96 96),(R Z1473 u61 61)⟩⟩,⟨⟨(R Z616 u68 68),(R u40 Z2013 40),Z3439,(R Z616 u68 68)⟩,⟨Z970,Z2256,Z3784,Z970⟩,⟨(R u18 Z1308 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3958,(R u18 Z1308 18)⟩,⟨Z1533,Z2922,Z4131,Z1533⟩⟩,⟨⟨Z654,Z2091,Z3543,Z654⟩,⟨(R u69 Z1052 69),(R (R Z2328 u111 111) u125 125),Z3833,(R u69 Z1052 69)⟩,⟨(R Z1367 u59 59),Z2636,Z3980,(R Z1367 u59 59)⟩,⟨Z1746,Z2977,Z4166,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z1877 u5 5) u33 33),Z3196,(R u1 Z417 1)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2160 98),Z3670,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1151 u24 24) u55 55),Z2364,Z3882,(R (R Z1151 u24 24) u55 55)⟩,⟨Z1436,(R (R Z2722 u55 55) u61 61),Z4062,Z1436⟩⟩,⟨⟨Z545,(R u98 Z1937 98),(R u128 (R u127 Z3298 127) 128),Z545⟩,⟨Z926,Z2223,Z3741,Z926⟩,⟨Z1248,(R u63 Z2399 63),Z3938,Z1248⟩,⟨(R Z1494 u95 95),Z2783,Z4109,(R Z1494 u95 95)⟩⟩,⟨⟨Z621,(R u40 (R u8 Z2021 8) 40),Z3463,Z621⟩,⟨(R u82 Z997 82),Z2276,Z3791,(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3964,(R u82 Z1323 82)⟩,⟨(R Z1552 u96 96),(R (R Z2935 u59 59) u61 61),Z4137,(R Z1552 u96 96)⟩⟩,⟨⟨(R u69 Z664 69),(R (R Z2112 u73 73) u97 97),Z3575,(R u69 Z664 69)⟩,⟨(R u69 Z1063 69),Z2332,Z3840,(R u69 Z1063 69)⟩,⟨Z1381,(R (R Z2646 u119 119) u123 123),(R (R Z4035 u32 32) u96 96),Z1381⟩,⟨Z1766,Z2994,Z1766,Z1766⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
