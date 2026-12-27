import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 105565599039546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 114912656949392) (lf 136905574121688)) (node (lf 114909770817677) (lf 12685058227) (lf 8120901719) (lf 3522875)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 6241853521) (lf 3244397)) (node (lf 105563922038928) (lf 14027399367) (lf 129757540335786) (lf 119857237147676))) (node (node (node (lf 13355786375) (lf 15369502784) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 120410819158163) (lf 3227907)) (node (lf 5570453523) (lf 1396146124410372118) (lf 136903761928345) (lf 3293511)) (node (lf 102814874558611) (lf 1581243) (lf 958565) (lf 3252619)) (node (lf 1482921) (lf 13758980235) (lf 1657386792527921232) (lf 15435874334))) (node (node (node (lf 2885804043) (lf 15435874382) (lf 2885804043) (lf 2885804043)) (lf 106114751766673) (lf 7852499029) (lf 3359007)) (node (lf 1237015) (lf 35737953542169) (lf 990912328639266970) (lf 3342675)) (node (lf 121508719730843) (lf 614467) (lf 127558852821158) (lf 3539327)) (node (lf 127005875298439) (lf 14832771277) (lf 134706483716275) (lf 14631067738))) (node (node (node (lf 112710479126669) (lf 136354072559706) (lf 112710479126669) (lf 112710479126669)) (lf 133602945179827) (lf 12617996333166656897046) (lf 3244331)) (node (lf 118209782161559) (lf 136902151184553) (lf 121510733455517) (lf 3440993)) (node (lf 18144022470681) (lf 56630151012359) (lf 132506789404841) (lf 102264782405656)) (node (lf 12416589993) (lf 1712209) (lf 136905641320629) (lf 15436464230)))) (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 63228026200147) (lf 136904768684216)) (node (lf 7674638247921714299016) (lf 12416622741) (lf 8120901717) (lf 3440961)) (node (lf 32437673631771) (lf 4094124085) (lf 1585318752055656528) (lf 3408241)) (node (lf 811043) (lf 14564335817) (lf 7584194605) (lf 286750))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 133605092909203) (lf 3350935)) (node (lf 14161191059) (lf 12416639143) (lf 1117012018962432152) (lf 3244363)) (node (lf 120409073885339) (lf 1532079) (lf 2007269) (lf 3539321)) (node (lf 1876149) (lf 5436448843) (lf 132506990739664) (lf 1425443))) (node (node (node (lf 10403029131) (lf 119861129461846) (lf 10403029131) (lf 10403029131)) (lf 132504104607913) (lf 16443416787) (lf 3490079)) (node (lf 47832447000599) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3473751)) (node (lf 8117414157133615939732) (lf 1679561) (lf 66528037642343) (lf 100065222246416)) (node (lf 1384489) (lf 14832738445) (lf 134156727763122) (lf 16241279011))) (node (node (node (lf 17043571204107) (lf 16241279077) (lf 17043571204107) (lf 17043571204107)) (lf 133602945163411) (lf 119311441649815) (lf 3359031)) (node (lf 963870385950048390) (lf 1531963) (lf 121510666272924) (lf 3539297)) (node (lf 2214846489) (lf 127007083520135) (lf 136905372803241) (lf 119856968712216)) (node (lf 8560118009301034123400) (lf 7583965263) (lf 1117027413064843444) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 63228026183699) (lf 208914994790492)) (node (lf 1204243) (lf 9002857885867424759956) (lf 8120901657) (lf 3547567)) (node (lf 50029859659795) (lf 4362575925) (lf 1859683) (lf 3359091)) (node (lf 1859747) (lf 8560262142083443769480) (lf 16175177901) (lf 12482723870))) (node (node (node (lf 92919001391241) (lf 827459) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 1089988771796639890) (lf 3547567)) (node (lf 12013756563) (lf 1515577) (lf 51133398212635) (lf 3408207)) (node (lf 981886983818403986) (lf 35738222010401) (lf 1612345848116297766) (lf 3391869)) (node (lf 56628540137479) (lf 7315529805) (lf 132506722107568) (lf 12482723875))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 16443482325) (lf 3227941)) (node (lf 30238650327047) (lf 136902151184567) (lf 761947) (lf 3359067)) (node (lf 18144022454287) (lf 1876173) (lf 66527500754985) (lf 9664315408)) (node (lf 7046766631) (lf 44535523139599) (lf 66528306159701) (lf 12483674170))) (node (node (node (lf 43432789794827) (lf 131956831289446) (lf 43432789794827) (lf 43432789794827)) (lf 8929061900174174208146) (lf 118761685926038) (lf 3506487)) (node (lf 84122774184073) (lf 1414163272302936090) (lf 778319) (lf 3359079)) (node (lf 4362346525) (lf 1646665) (lf 9150666052578913616040) (lf 133051108442136)) (node (lf 12550774955) (lf 5436448785) (lf 66528305946681) (lf 117659958689846)))) (node (node (node (node (lf 4764852231) (lf 12885540928) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 120410953392339) (lf 3129438)) (node (lf 3422740499) (lf 31339772698647) (lf 136903762043081) (lf 3260741)) (node (lf 50031738707987) (lf 103916399665309) (lf 1089997568963535010) (lf 3539315)) (node (lf 1384611) (lf 12175202411205714526218) (lf 1974385) (lf 14362001438))) (node (node (node (lf 900812294652502150) (lf 16643981379) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524493969) (lf 6241820755) (lf 3522841)) (node (lf 86321931657363) (lf 35737953558553) (lf 12765570287405265141786) (lf 3539279)) (node (lf 33537319477275) (lf 1441187618913386528) (lf 128108608643239) (lf 3408255)) (node (lf 127005875314855) (lf 14027432139) (lf 1666395641519816754) (lf 639011))) (node (node (node (lf 13624500363) (lf 15369715802) (lf 13624500363) (lf 13624500363)) (lf 63225878470707) (lf 48934106587207) (lf 3211559)) (node (lf 84023517438318590189256710) (lf 106115288703129) (lf 6241820701) (lf 3490139)) (node (lf 10551960966121102983182) (lf 56630151028807) (lf 108807751456828358694338600) (lf 10200793112)) (node (lf 11879653543) (lf 100948774286038799349235726) (lf 8121131093) (lf 14362722390))) (node (node (node (lf 96216999387271) (lf 136355548954736) (lf 96216999387271) (lf 96216999387271)) (lf 4094107701) (lf 1777753) (lf 3359035)) (node (lf 119307280490633) (lf 12550758555) (lf 6376087583) (lf 3178857)) (node (lf 88521223381137) (lf 5973352521) (lf 15235375275) (lf 100066027552796)) (node (lf 12550758539) (lf 101553901283135817486237712) (lf 1693419988130136120) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 12482797626) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 1728595) (lf 136905574121656)) (node (lf 114910844559497) (lf 12148170901) (lf 5973401625) (lf 3350935)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 6241853473) (lf 3309933)) (node (lf 319523) (lf 14564270279) (lf 15168258218) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 11745452199) (lf 133604958691475) (lf 3260675)) (node (lf 10134659219) (lf 12416639155) (lf 1117012018962530504) (lf 3424585)) (node (lf 120407060603027) (lf 1581239) (lf 1876195) (lf 3375481)) (node (lf 1876137) (lf 14698504331) (lf 1657386792527921200) (lf 16107044894))) (node (node (node (lf 5033287691) (lf 16107044942) (lf 5033287691) (lf 5033287691)) (lf 132504104607917) (lf 7852433429) (lf 3408159)) (node (lf 17044108140563) (lf 66524816023605) (lf 120960977617050) (lf 3359063)) (node (lf 121508719730837) (lf 680003) (lf 127558852591782) (lf 83572547584016)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 134706483585203) (lf 15435874339))) (node (node (node (lf 918828891648401546) (lf 15435874405) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213615283) (lf 12617996333166656798742) (lf 3309867)) (node (lf 118209782145171) (lf 136902151184537) (lf 121510733389981) (lf 3473761)) (node (lf 35736342749213) (lf 98531217785703672605851654) (lf 136904835915977) (lf 105563317338136)) (node (lf 15637815465) (lf 5436465229) (lf 134706483601589) (lf 16107552880)))) (node (node (node (node (lf 1335435) (lf 12483076154) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 63228026216531) (lf 7852630109)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 5973385241) (lf 3473729)) (node (lf 50029859676187) (lf 33539064438813) (lf 1585318752055656480) (lf 3457393)) (node (lf 1368227) (lf 15638077641) (lf 7315497005) (lf 1335326))) (node (node (node (lf 13355901063) (lf 639043) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 133605361344659) (lf 3449251)) (node (lf 10403111059) (lf 12282388631) (lf 1117012018828214424) (lf 3342667)) (node (lf 120409073868947) (lf 1499311) (lf 1892455) (lf 3187075)) (node (lf 1026919682631073954) (lf 6241755211) (lf 132506990739632) (lf 1425571))) (node (node (node (lf 11476770955) (lf 14362124374) (lf 11476770955) (lf 11476770955)) (lf 132503030800529) (lf 14295916693) (lf 3522847)) (node (lf 30238650327059) (lf 94300641436780481642561560) (lf 1810525) (lf 3490135)) (node (lf 8117414157133615939724) (lf 1745097) (lf 62129454243913) (lf 102264245534736)) (node (lf 3288670247) (lf 15906480269) (lf 133605831098546) (lf 16643981347))) (node (node (node (lf 17043571204103) (lf 16242221170) (lf 17043571204103) (lf 17043571204103)) (lf 133603213598867) (lf 118211661586583) (lf 3408183)) (node (lf 1253401) (lf 33539064487963) (lf 121510263619740) (lf 3162467)) (node (lf 35736342749201) (lf 127008023044231) (lf 132506789159081) (lf 10201374744)) (node (lf 1400875) (lf 5436465169) (lf 2039929) (lf 105565330604086)))) (node (node (node (node (lf 1006706695) (lf 133053390143546) (lf 1006706695) (lf 1006706695)) (lf 12685025453) (lf 102157552558725185994768402) (lf 208914994790460)) (node (lf 1543675923) (lf 1499191) (lf 103972048106303450790821912) (lf 3178821)) (node (lf 32437673615371) (lf 4362575917) (lf 13060754226330580041762) (lf 3391859)) (node (lf 368681) (lf 1663051) (lf 15906480301) (lf 12885426206))) (node (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 11216124826914660876304) (lf 1089990970819895442) (lf 3383707)) (node (lf 14161240211) (lf 35737953558581) (lf 12765570287955625001034) (lf 3440975)) (node (lf 981886983818403978) (lf 35738221944865) (lf 1612345848116068390) (lf 3416479)) (node (lf 10846928731713944436742) (lf 5436448781) (lf 1990771) (lf 12483584058))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 16443416725) (lf 3309861)) (node (lf 47830836371463) (lf 101717107875993) (lf 6241869853) (lf 3391835)) (node (lf 18144022421519) (lf 125358554317000) (lf 66528037642313) (lf 119856431841296)) (node (lf 3825606697) (lf 44535523106831) (lf 66528306159669) (lf 12886327360))) (node (node (node (lf 43432789794823) (lf 133056342933606) (lf 43432789794823) (lf 43432789794823)) (lf 1482805) (lf 972895731106496662) (lf 3522871)) (node (lf 119307280507029) (lf 1414162721943142426) (lf 778271) (lf 3424615)) (node (lf 2214797329) (lf 5436416071) (lf 15906660555) (lf 136349643374616)) (node (lf 11611234443) (lf 7583965257) (lf 66527500640313) (lf 119858981978166)))) (node (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 133605092925651) (lf 3162371)) (node (lf 5570224147) (lf 1396146674501828646) (lf 119311441666201) (lf 3293509)) (node (lf 50031738707979) (lf 106115557138589) (lf 827491) (lf 3277173)) (node (lf 1417379) (lf 12175256454401242972170) (lf 62129722695729) (lf 14630469662))) (node (node (node (lf 1138699) (lf 14362001486) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 7852433491) (lf 3244315)) (node (lf 99516339658901) (lf 66524816023607) (lf 121510733439179) (lf 3244369)) (node (lf 33537319477261) (lf 1441187618644951072) (lf 128108608413863) (lf 3441023)) (node (lf 127004935774343) (lf 14832738507) (lf 1666395641519685682) (lf 14362001443))) (node (node (node (lf 7453250302387237781643) (lf 126458467762266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610002451) (lf 48934106587159) (lf 3260711)) (node (lf 100615582834835) (lf 136902151184565) (lf 761933) (lf 3318163)) (node (lf 10551960966121102950414) (lf 43435608825863) (lf 108807751488355205353373736) (lf 10200834072)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 8121131061) (lf 14631157850))) (node (node (node (lf 1187857) (lf 136355683172466) (lf 1187857) (lf 1187857)) (lf 7852204085) (lf 5973401685) (lf 3391803)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 6376054863) (lf 3211625)) (node (lf 106113677893785) (lf 7047094345) (lf 15839543498) (lf 102265050841116)) (node (lf 6862972516324592599178) (lf 132505178579089) (lf 1693419987324829752) (lf 131953610063926))))) (node (node (node (node (node (lf 1204359) (lf 12482887738) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 50033618231379) (lf 136905573990584)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 66526426882121) (lf 3375425)) (node (lf 7969822190145161560200) (lf 4362575931) (lf 6241787937) (lf 3285391)) (node (lf 352291) (lf 15638012103) (lf 1941613) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 133605361377491) (lf 3293443)) (node (lf 10403094675) (lf 101717107957927) (lf 977398781112287384) (lf 3162443)) (node (lf 102814874558603) (lf 1581231) (lf 1908965) (lf 3424633)) (node (lf 1482925) (lf 119860459298954) (lf 1657386792527724592) (lf 16241279006))) (node (node (node (lf 2885902347) (lf 16241279054) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 14564368595) (lf 3440927)) (node (lf 30238650343447) (lf 66524816023593) (lf 120960977551514) (lf 3408215)) (node (lf 6936696433977169445004) (lf 811075) (lf 127008761233574) (lf 9663922192)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 134156727894226) (lf 16107044899))) (node (node (node (lf 918828892453707914) (lf 16107044965) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602810945683) (lf 12617996332616565440534) (lf 3211569)) (node (lf 118209782145159) (lf 136901614182553) (lf 121510666338508) (lf 3490145)) (node (lf 2214846493) (lf 127008023060679) (lf 136904835915945) (lf 10201186328)) (node (lf 15637881001) (lf 62127843434573) (lf 136905641074869) (lf 16241770610)))) (node (node (node (node (lf 1335443) (lf 15369453626) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 50033618214931) (lf 7852630077)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 8120901705) (lf 3506497)) (node (lf 50031738724379) (lf 4094124077) (lf 1585318752055590944) (lf 3482023)) (node (lf 1400995) (lf 15638143177) (lf 13429734148748914294828) (lf 1425438))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 35737416572945) (lf 1089990970954121427) (lf 3482023)) (node (lf 12013723795) (lf 100617327796375) (lf 1794139) (lf 3375437)) (node (lf 120409073868939) (lf 105565600006318) (lf 57731273482311) (lf 3219847)) (node (lf 1368103) (lf 7315497035) (lf 1085497268139327664) (lf 12214255651))) (node (node (node (lf 13624254603) (lf 15369683030) (lf 13624254603) (lf 13624254603)) (lf 132504104607889) (lf 14832836821) (lf 3178789)) (node (lf 47830836371475) (lf 101717107974297) (lf 6241869909) (lf 3539287)) (node (lf 8117414155484147122316) (lf 1876169) (lf 62129454243881) (lf 105562780467216)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 2007157) (lf 16644333688))) (node (node (node (lf 43431850270727) (lf 16643981413) (lf 43431850270727) (lf 43431850270727)) (lf 6863008549520194945170) (lf 118761685926086) (lf 3424567)) (node (lf 31338296188951) (lf 1414163272303001642) (lf 778331) (lf 3309923)) (node (lf 2214846481) (lf 117661167575174) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 1342096881098178570) (lf 62127843434513) (lf 66528306077785) (lf 12214362166)))) (node (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 102158438002440724053245970) (lf 208914994659388)) (node (lf 1812111379) (lf 31339772796967) (lf 136903762043093) (lf 3195205)) (node (lf 50029859659787) (lf 4362575901) (lf 13060808269526108487714) (lf 3424627)) (node (lf 434221) (lf 50033081294923) (lf 132507057627309) (lf 548894))) (node (node (node (lf 110512261243017) (lf 16107044931) (lf 110512261243017) (lf 110512261243017)) (lf 97318524526737) (lf 1744981) (lf 3244303)) (node (lf 14161436819) (lf 66524279136309) (lf 12765570287955625000986) (lf 3457359)) (node (lf 981886983751221386) (lf 1441187618913452080) (lf 1612345298024710182) (lf 3359103)) (node (lf 10847144904496058220550) (lf 7315628109) (lf 64329148424243) (lf 12885426211))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 9003002018649834406036) (lf 3326245)) (node (lf 47832447049751) (lf 136901614297257) (lf 6241869853) (lf 3440987)) (node (lf 17044242358287) (lf 1630279) (lf 66528037642281) (lf 131951059927056)) (node (lf 7046832169) (lf 43435743043599) (lf 7852679253) (lf 1425475))) (node (node (node (lf 9961593089371192508422) (lf 136354877866086) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3825639475) (lf 118761685827734) (lf 3211577)) (node (lf 119307280507017) (lf 12550824107) (lf 6376087639) (lf 3457383)) (node (lf 4362346521) (lf 5973286983) (lf 15906660523) (lf 10469228572)) (node (lf 12550791339) (lf 5436416017) (lf 1693419988130267224) (lf 12214640694)))) (node (node (node (node (lf 4764917767) (lf 119859653066816) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 118211795902611) (lf 3187075)) (node (lf 3422773267) (lf 1396146674501828630) (lf 136903762043033) (lf 3342661)) (node (lf 85232590831888008332066826) (lf 106115557073053) (lf 860261) (lf 3309941)) (node (lf 1482915) (lf 14698520779) (lf 62129722499121) (lf 827422))) (node (node (node (lf 1006739467) (lf 14630469710) (lf 1006739467) (lf 1006739467)) (lf 106114751783057) (lf 6241853525) (lf 3277083)) (node (lf 117108525703317) (lf 66524279136297) (lf 121510733373595) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 869298094524989600) (lf 127008828350631) (lf 3473791)) (node (lf 127005875364007) (lf 15906480331) (lf 1666395090623021106) (lf 14362632278))) (node (node (node (lf 86321394720907) (lf 131956025983066) (lf 86321394720907) (lf 86321394720907)) (lf 63225878437907) (lf 48934106488855) (lf 3309863)) (node (lf 118207768879251) (lf 136901614280857) (lf 6241755165) (lf 3375457)) (node (lf 10551960965571011592206) (lf 56630687948871) (lf 136905372803303) (lf 11678187544)) (node (lf 11342766217) (lf 12322848423588720590862) (lf 112434528969722038816768052) (lf 1425509))) (node (node (lf 26940249612303) (lf 7852236853) (lf 66526426882133) (lf 3440955)) (node (lf 7969714099905612644488) (lf 1548349) (lf 6376054815) (lf 3309929)) (node (lf 106113677893777) (lf 7047159881) (lf 15839543466) (lf 105563585773596)) (node (lf 1417261) (lf 132505178546321) (lf 136905641238745) (lf 133053121708086))))) (node (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 63227757764691) (lf 1121530463204868280)) (node (lf 7674566190327676371080) (lf 12685090997) (lf 66526426882073) (lf 3408193)) (node (lf 1269787) (lf 33539064504349) (lf 5973352481) (lf 3375473)) (node (lf 417827) (lf 13490512009) (lf 7584194637) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 120410953375891) (lf 3326211)) (node (lf 12013707411) (lf 101717107957911) (lf 1117012018962530456) (lf 3195211)) (node (lf 120407060603019) (lf 1532087) (lf 1941733) (lf 3449251)) (node (lf 1876141) (lf 1679437) (lf 1657386792259289136) (lf 16643981342))) (node (node (node (lf 5033385995) (lf 16643981390) (lf 5033385995) (lf 5033385995)) (lf 106114751733905) (lf 14832804051) (lf 3473695)) (node (lf 47830836387863) (lf 66524816023577) (lf 990912328639266970) (lf 3424599)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 1908841) (lf 11678122000)) (node (lf 8486322021408760414342) (lf 15906611405) (lf 134156727894194) (lf 16107462768))) (node (node (node (lf 1171471) (lf 16108003440) (lf 1171471) (lf 1171471)) (lf 133603213631667) (lf 119311441748167) (lf 3162419)) (node (lf 819738705199775878) (lf 7084382990303170461848) (lf 121510666338460) (lf 3514795)) (node (lf 35736342749209) (lf 118210990497927) (lf 136905372803273) (lf 117657945423896)) (node (lf 15637749897) (lf 5436465225) (lf 1103514964915290292) (lf 16644423800)))) (node (node (node (node (lf 89070240874630) (lf 126456320278586) (lf 89070240874630) (lf 89070240874630)) (lf 11611234445) (lf 63227757748243) (lf 7852499005)) (node (lf 7674638256168252833928) (lf 16443154581) (lf 5973286937) (lf 3522881)) (node (lf 32437673615379) (lf 4094124061) (lf 1585318751787155488) (lf 3506545)) (node (lf 1466531) (lf 14564270217) (lf 16175177933) (lf 12214255646))) (node (node (node (lf 84122371432583) (lf 14630469699) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446953) (lf 981902380739747986) (lf 3514795)) (node (lf 14161207443) (lf 828762948696850582) (lf 51133398278171) (lf 3359055)) (node (lf 837755303000948874) (lf 35738222010417) (lf 1612345848116297798) (lf 3375485)) (node (lf 56628540153895) (lf 6241787981) (lf 132506990543024) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 7084346957107568115856) (lf 16443449557) (lf 3195173)) (node (lf 47832446984211) (lf 136901614297269) (lf 6241869901) (lf 3211609)) (node (lf 8117414157133615890572) (lf 1745101) (lf 66527500755017) (lf 9664225296)) (node (lf 2751782921) (lf 44535523139655) (lf 8121131123) (lf 12215238710))) (node (node (node (lf 43432789811215) (lf 16644874360) (lf 43432789811215) (lf 43432789811215)) (lf 8929061901273753084066) (lf 972895731106496662) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 1414163272303001626) (lf 778327) (lf 3342691)) (node (lf 4362346527) (lf 126457260597382) (lf 9150634525732254580904) (lf 131951596797976)) (node (lf 11745468587) (lf 7583965261) (lf 66528306077753) (lf 12214452278)))) (node (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 102158438020455122562727954) (lf 208914457788476)) (node (lf 1812127763) (lf 31339772796951) (lf 119311441764505) (lf 3227973)) (node (lf 50031738740763) (lf 106115557187741) (lf 16309346531) (lf 3506547)) (node (lf 10773348927599370633250) (lf 50033081278475) (lf 1080994217999302828) (lf 639006))) (node (node (node (lf 900812294115631238) (lf 16241279043) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849709) (lf 5973385299) (lf 3277079)) (node (lf 7748434236364146507923) (lf 35737953558569) (lf 12765570287955624935450) (lf 3490127)) (node (lf 1286173) (lf 1441187618913452064) (lf 128108608643271) (lf 3383707)) (node (lf 127005338443943) (lf 100344827939109294114947084) (lf 1666395641519816786) (lf 12886237248))) (node (node (node (lf 13624369291) (lf 14630559834) (lf 13624369291) (lf 13624369291)) (lf 32439284424723) (lf 1761367) (lf 3162407)) (node (lf 47832446984199) (lf 136901614297241) (lf 761941) (lf 3473755)) (node (lf 10551960966121102983190) (lf 47834058006599) (lf 108807456308923179341512744) (lf 136349106503696)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 7852679221) (lf 1425486))) (node (node (node (lf 96216999387275) (lf 133057014022256) (lf 96216999387275) (lf 96216999387275)) (lf 4094074931) (lf 118211594469526) (lf 3277113)) (node (lf 119309428007063) (lf 12550824091) (lf 6376087631) (lf 3506535)) (node (lf 4362346513) (lf 7047028807) (lf 15906463915) (lf 11678220316)) (node (lf 11745452171) (lf 7583965201) (lf 1693419988130267192) (lf 15369420854)))) (node (node (node (node (lf 11208302727) (lf 12885729344) (lf 11208302727) (lf 11208302727)) (lf 11879702699) (lf 133605361361107) (lf 3195139)) (node (lf 5570256915) (lf 1396146674501730326) (lf 136903762026649) (lf 3162439)) (node (lf 85232590957988797898440714) (lf 864795044787683500) (lf 893029) (lf 3342709)) (node (lf 1417385) (lf 120410282221707) (lf 62129454063665) (lf 1875998))) (node (node (node (lf 1812062219) (lf 827470) (lf 1812062219) (lf 1812062219)) (lf 132503030849681) (lf 7852466261) (lf 3490077)) (node (lf 954862087250813074) (lf 66524279136281) (lf 120960977617098) (lf 3277139)) (node (lf 85837127663781805736280076) (lf 581699) (lf 127558852821190) (lf 3506559)) (node (lf 127005338427527) (lf 13758980237) (lf 134706483716307) (lf 14630469667))) (node (node (node (lf 95118293082253) (lf 133055537627226) (lf 95118293082253) (lf 95118293082253)) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 3326247)) (node (lf 118207768879239) (lf 106115288604825) (lf 761885) (lf 3408225)) (node (lf 1318945) (lf 47834057990151) (lf 132506789404873) (lf 100065759117336)) (node (lf 15637749927) (lf 12322848423038629232654) (lf 136905641320661) (lf 1876142))) (node (node (lf 114908697043081) (lf 12416622771) (lf 5973401673) (lf 3506491)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 6375989279) (lf 3342697)) (node (lf 105563922071704) (lf 99135754527527676485877768) (lf 15839346858) (lf 10469621788)) (node (lf 3288703019) (lf 131955422757064) (lf 136905641238713) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa443ec4f107ad 0xcfc1a2852e90ff 0x60c0c485309103 0x22161c483529107) (w 0x1a14320c7370c81 0x1a12444c157110f 0x12443b7488b8e6e 0x45c0ab488d90f2)) (q (w 0x1a3e318868e911f 0x1a24448c7270e49 0x225628b853e9127 0x143a44bc49b06a5) (w 0x17d244cc16f09e6 0x190436e489b8a92 0x18cc39a8618913b 0x228639b8722913f))) (q (q (w 0x1cd2451c7370db9 0x229e36e88a58e6e 0x22ae28788a98c32 0x1bd233cc7370cf1) (w 0x229439148ad8c5a 0x15c2457c619114b 0xee444248b183be 0x22d639b87069167)) (q (w 0x15ea45bc6310c95 0x1cfc30c48b98b7e 0x186431887409177 0xc0c3c1464b8c96) (w 0x22fe1aa845e917b 0x230619b83030f01 0x2122461c0df08e9 0x562462c4ed09de)))) (q (q (q (w 0x17cc2d348c7822e 0x63c135800e9193 0x193439586669197 0xa6a12fc19704be) (w 0xc1419a46678576 0x233e14585e8919b 0x23462ed83090c25 0x234e1c0838908e9)) (q (w 0x56a378c8b50de1 0x9b245ac169018a 0x19e434248d584fe 0xc1419b82ed11af) (w 0x127430448d982de 0x1cc439986de91b7 0x237e192878c91bb 0x1cba470c7bd001d))) (q (q (w 0x1b9c37248e38c66 0x1ad2473c68d11cb 0x1b9c35b48e98e1a 0x18ae315866c8d6f) (w 0x1a1a336c89d0a19 0x3a475c7310e66 0x1b42476c123024e 0x23c636e88ef8e6e)) (q (w 0x19ea479c62f0cfd 0x23d6321867b8e66 0x2022479c8f30db1 0x3a3d9c7b311da) (w 0x4a409081250f82 0x23bc39741218f66 0x1ece3db800e824b 0x19541a386290d39))))) (q (q (q (q (w 0x1f0639d86188f6f 0x11b244bc497112d 0x239c19c48f7884a 0x23ee27787d891f3) (w 0x4c609980090261 0x13c43cb84fd1075 0x23f639b86688267 0x1a1247fc8930bf1)) (q (w 0x944177490191fa 0xa7c31786709207 0x1c9c36346718c92 0x1b0a483c645120b) (w 0x242e39189098e6e 0x3a486c0ab01d1 0x1c3439e47af8f5e 0x244648286b2921f))) (q (q (w 0x206c3f882bb10a9 0x1fc424087fe9227 0x245e48486dc922b 0x41248cc7330e61) (w 0x18bc324491b85c6 0x19d4396864e8c93 0x1b94286491d832e 0x1ef40d5462f8c5e)) (q (w 0x1a4c1a347bd909a 0x65c3148654923f 0x195605784c28c53 0x3a490c1f50afd) (w 0x15400749238162 0x249e28b857c924b 0x1aba494c4ef0a19 0x24b636e892b8e6e)))) (q (q (q (w 0x191a497c7330da5 0x24ce1ee893191d2 0x24d63eb84ff0f19 0x186419c888b0e69) (w 0x24de18a87769117 0x3a49cc5490a65 0x14a42e2493b8f56 0x1074238493d8a46)) (q (w 0x62c0e2493f892e 0x7640ef85b0838b 0x1cfe373873e9283 0x180a4a1c64b02b5) (w 0x16c24a2c5250a52 0x1c2a4a3c389071a 0x15c2bf49498c5a 0x1f6424087e69297))) (q (q (w 0x83410d857e929b 0x254620184c8929f 0x19f438ac7270e29 0x12c028808492a7) (w 0x255639b87108097 0xcda4abc1e1049d 0x10641a9495991d6 0x1c4c399866a92b7)) (q (w 0x1c46471871092bb 0x17ea471c1e50721 0x1cac30d495f8e46 0x65c000864d12c3) (w 0x25962e787a692c7 0xda389c7330e25 0x186c0004037871e 0x173c2dd461b8c3a)))))) (q (q (q (q (q (w 0xae415d87728c3b 0x259e46b82f08ee7 0x1a024b4c2bf0eb1 0x13c43cb46318c62) (w 0x148c28c496b89e6 0x19e439745198322 0x160a4b7c2ef12db 0x18524b8c05500ae)) (q (w 0x14c2c1496f92de 0x18b4345497380a2 0xaec3c9462d8e16 0x25d612c85bc8d17) (w 0x11be44b80dd08dd 0x10c24bbc25905dd 0x18c417649798892 0x25f62c285a892f7))) (q (q (w 0x1af24bfc2270b61 0x260634986bd8e56 0x1a924c1c5470a5d 0x242438346a58e56) (w 0x261e15f8828930b 0x1bca4c4c4250991 0xc3c3be498b8e4e 0xa40168476931b)) (q (w 0x26462268352931f 0x15ba450c8a10d5d 0x15be2d485af03c6 0x264e227838f06a5) (w 0x179a4cac44706a5 0x265e30086090516 0x180430281e50ad9 0x18cc39786169333)))) (q (q (q (w 0x44b086928c67 0x95c4b14693868e 0x664007496184a6 0x180429489968333) (w 0x1ede3db81969337 0x26763ec84f50fb5 0x142a4cfc38306d9 0xd3c27448f991f2)) (q (w 0x1b9c38744e789ce 0x1c3e212847089d3 0x17124d0c8971185 0x107c26189a388a2) (w 0x18040f28604934b 0x11dc1c18470934f 0x26ae44e850a9353 0x26b626483bb0985))) (q (q (w 0x5624d7c30f05e1 0xc140b582ef11ea 0x186445285f89363 0x142a4d9c5cf114b) (w 0x24bc39c49b59152 0x134430c84b3136f 0xe5c34949b989da 0x145c2e249bb872a)) (q (w 0x26fe18a8336937b 0x1b4247fc8ff066d 0x1152319c4b30c66 0x17d24e0c46b08d2) (w 0x14fc2e285470b9a 0x27162ae85b09387 0x271e23189170a1d 0x3344e4c4050d25))))) (q (q (q (q (w 0x27224e5c46308be 0x15340d949c9881a 0x16c24e6c5350a5e 0xcc42fc49cf8a8e) (w 0x227428749d18a16 0x1bc1f5815913a7 0x275e084815693ab 0x27661a984190749)) (q (w 0x18524edc4d1096d 0x274624085cf13a2 0xe6431386830d55 0x13a437243998002) (w 0x6ac2c8857089d3 0xf5a4eec5e30bbe 0x1dda4efc50f125a 0x9343e949e1817a))) (q (q (w 0x27962c881aa93c7 0x55a4f3c0c90eb9 0xfa42d049d393a6 0x27ae06a878c93d3) (w 0x16a4f6c1690f19 0x15842a0405b80ba 0x143a4f8c1b913df 0x13444da49f387ce)) (q (w 0x27de0b2877693eb 0x27e637685150a5d 0x1b2a4fdc1690eb9 0x118c39fc6190e7e) (w 0x27fe325888e93fb 0x1862500c6df0a15 0xdbc2394a038e72 0x281e26f89b4940b)))) (q (q (q (w 0x28263c689ff0fa1 0x186439887330e71 0x1344506c6111417 0x1a741a34a0f8b9a) (w 0xf5c34183e30d3b 0x153c0d989bb0cbe 0x14bc29a840d0aa2 0x1b1c37986b508be)) (q (w 0x1cf428887270e1a 0x283c30c85c50e76 0x10d43ee87a90faa 0x3fc3ae4a1186ba) (w 0x2856268850a9427 0x41c09489f702ad 0x1cdc397861293ef 0x165c0dd89ee942f))) (q (q (w 0xb42a049ef8356 0x27bc0cf89dd0a7e 0xd3c28b85c50bc6 0x13e40b48a089433) (w 0x243c37a4a098f1a 0x1f8c2a4852f0c32 0x269c4f28998921f 0x286e46a860493cb)) (q (w 0xa7428588a30cd1 0x185a334c0c502d2 0x5d419b88a391d6 0x5d44fa48eb860a) (w 0x99c5044a1d89ee 0x17243ae80ad01ce 0x11b4060844f092e 0x11e44cc4a0988ee))))))) (q (q (q (q (q (q (w 0x127c4f38462943f 0x14bc2a3860108f2 0x1cec39386c70de6 0xd7427b87cf0c32) (w 0x1d724f3c5df0fc2 0x27d44cc8169093e 0x287c27b87df0f1a 0x15a43014a218fbe)) (q (w 0x28842c881ab0546 0x1f7c3d589e704c2 0x17142e485110bbe 0x1bc429749e78bbe) (w 0x1bc62a483e90b42 0x27f2365c6e70d95 0x28863c689fd81aa 0x288e1ae84f70f9e))) (q (q (w 0x192c069807302b9 0x13dc3c681171422 0xa4c13387d10b0a 0x13dc50785c91446) (w 0x7e4465464b8b0a 0x1f644a6864a9423 0xc1450b4a238fce 0x285e30c87d30e6a)) (q (w 0x7ea4f0c9e108a9 0x1d02512c26d0012 0x18641798a278c62 0x1f644f38a229453) (w 0x1f6c3eb836f1412 0xdbc23649e78fc2 0xbbc4b686169413 0x3c09687d1061e)))) (q (q (q (w 0x1ddc08382510162 0x11442e487ab11da 0x279c26484bf0996 0x192c3eb48ed8b0a) (w 0x15cc2e285df0fce 0x177c4a687db0fc2 0x192e3ec85730b8a 0x192c1d189230985)) (q (w 0x172c22784511412 0x23b42b987ab0b8a 0x1e3408b89da8c97 0x1ba434789be91db) (w 0x1f5c1ae8a2092db 0x279e0b2878c937f 0x1d04339c6910ce5 0xafc510c619053a))) (q (q (w 0x27b44da4a238192 0x125c3ae84d11457 0x11c2516c0e508e2 0x1e32517c46d0056) (w 0x28b43e782bf0cd2 0x12543f384970eba 0x113c2e4825109a2 0x28bc23c84ed145e)) (q (w 0x26d40b787d28cd3 0x267426883230f1a 0x28b63ed864b0cd2 0x267451689bf0f9d) (w 0x192c3ed86690fb2 0x98c4f2499d8fc2 0x177c3ef87ab1436 0x26fc16b8604937f))))) (q (q (q (q (w 0x120c2ef875d0b92 0x19a43ec8005129a 0x17da334c4790c96 0x19a44ce49bf8562) (w 0xbdc09746698fb6 0xbba4cec0050006 0x27ac14e4a1b861e 0x11444ce85c893d7)) (q (w 0x192c26484bf09c2 0xc8c50b499d8cd2 0x1eac17b87d104da 0x178c2278a2f11f6) (w 0x17142e589a50b9a 0x1614334899d0ae6 0x1422325c64b000a 0x7ea274c5a109d2))) (q (q (w 0x27c4136466985f6 0x84450885970356 0xa843e7499d8a2e 0x15842a081ad0372) (w 0x21fc3f185910356 0x1cc4399866b0d62 0x1f7c3d584d10c22 0x160c1c980c10b0a)) (q (w 0xd5405687d7133a 0x28641a7846d08e2 0x178c2e687ab0fbe 0x17142e58251089e) (w 0x14fa335c64b0a2e 0x67c4ee899d86da 0x19cc15049dd8a2e 0x6ac2b0899c93e3)))) (q (q (q (w 0x1f6c33589dd0b2e 0x1eac3ef8a19069e 0x192c28b85c50bc6 0x12fc02b89228cd7) (w 0x172c228866b134a 0x192c28b8a190b8a 0x2822325c7df0f56 0x142423c866b945e)) (q (w 0x1d1a491c7d707d2 0x1f40af82270116 0x14342d2807d80ce 0x1f5c1ae83e907ba) (w 0x1ac438489230fb2 0x184439887330dbe 0x1ac63f085c50b9a 0x1422384c8df0fa5))) (q (q (w 0x1cd439b86dd143e 0x11b2491c7df0c32 0x1bc4274835508f2 0xfa449187e70a92) (w 0x26763f087e30fae 0xfa437889230fcd 0x26743ec87d706ba 0x13b42e087e10fc6)) (q (w 0x18222e0c51109a2 0x173450642d585aa 0x1ac42e085c90de3 0x1f8c1e583c30b0a) (w 0xd4c26884ed0b1e 0x226a2e0c7df0c96 0x15433446b1915e 0x170425f87da8cd3)))))) (q (q (q (q (q (w 0x192c1a983c7077a 0x284451245c18fbe 0x14fc2a0802d0372 0xa140d585e90aca) (w 0x145c2e285cb0b06 0xd4c1de85930b82 0x17063ef87ab0c96 0x1f5c1f486f11245)) (q (w 0x1432325c7e30b0a 0x45c0b784b511e2 0xc8c3e8878d0fa6 0x192a378c4ed064e) (w 0x1862457c4ed09a2 0x1c2c38689238e7a 0x1f5c1f485a1133b 0x1f9c2a4858509da))) (q (q (w 0x22be3f087e3115e 0xd742d0898508bd 0x3b4509498587d2 0x26164c287d681db) (w 0x1d743e984831439 0x279416e82db0fae 0x1f643ef87ab0c0a 0x4e40a4877693bb)) (q (w 0x12d40af82fd020e 0x1cbc36a8a150c2e 0x1b1c39b87270dba 0x1f5c1ae845f0d86) (w 0x111c3ec89dd129a 0x106c22584450892 0x22bc2c7835309a2 0x170420185850fbe)))) (q (q (q (w 0x261209cc4ed0fc2 0x22be3f3894d0a92 0x143c2d2807d07b9 0x1c9c36e87070d66) (w 0x117c36186c70e6e 0x192a03ec3e909de 0x7ec094877709be 0x1eac2df858300aa)) (q (w 0x164c1e384c509de 0x107c1a9858f077a 0x1f6c21287d90fbe 0x55a325c5c10272) (w 0x192c4cc498581aa 0x1f5c1ae807d08f2 0x1f841e183cb0fc6 0x161420184250fb2))) (q (q (w 0x1f6c20f83530b1e 0x22bc3ef85c10272 0xd4c277858f0fc6 0x1f6c212841f0fb2) (w 0x100c2c287df0272 0x1c7209cc7e10b82 0x1524297464b8db6 0x181c15288d4915f)) (q (w 0x15040ed8608854b 0xbd446a49dd8aca 0x6ac2f085c70c0a 0x1f7c3d586f113ba) (w 0xd4c2c981aa93cb 0x160a504c4490bc2 0x6e42a04a1383f6 0x23c3a34a158aca))))) (q (q (q (q (w 0x142428583f702be 0x184439887330dbe 0x13121fbc4ed09a2 0xfdc3ed842b124a) (w 0x160c0dd81dd03b2 0xf1c1e183cb0a82 0x28241a98565077a 0x1f7c3d585cd0892)) (q (w 0x4e428b85c10b0a 0x119c50882a483b3 0x151c29f854106d6 0x160c3eb83e909d2) (w 0x1eac1a9842f077a 0x171c05a85850fbe 0x170409c851703b2 0x177432586a083bb))) (q (q (w 0xfcc13e801d06c6 0x184422f846107d2 0x1b7439786c50a12 0x1b4436987370e66) (w 0x160c1c984b30c66 0x106c2cb87d90422 0x13440ee834f086a 0x1f743ea84ad09da)) (q (w 0x100c2c285b30fbe 0x4e428b852b0b82 0x13120eec5eb0fc6 0xf1c2c985830cd2) (w 0x145c20f8353077a 0x7742e387db054b 0x1f8c09c851703b2 0x7663d587df0b82)))) (q (q (q (w 0x28220eec697068d 0x11e409c851713ba 0xfde3d587df0b82 0x160c3eb83e913c9) (w 0x100c1a983bd0b26 0x1f7c26881390a2e 0x1dda274c5c1016a 0x143409d815f029e)) (q (w 0x1a641a383ef076e 0x9f42ee871b0e0a 0x1ab436e872f0c22 0x12cc31986d10e6e) (w 0x87423f85830726 0x165c3ec82110436 0x10d420d844b088e 0xfdc2e384e9069e))) (q (q (w 0x1f743ea84ed09a2 0x145c20185850b66 0x11e42f587e30272 0x4ee3ef85c103b2) (w 0x1542a081bb001d 0x28242c184c50aca 0xd4c2e383bd078e 0x1f6c20f842b054a)) (q (w 0x17043ef87ab0276 0x142209dc1390a2e 0xa961f481d99152 0xede26884ed0fae) (w 0x11ac286815f01fd 0x15c4399853f0dbe 0xa3c30881a10e62 0xfde2e688cf0bd2)))))))) (q (q (q (q (q (q (q (w 0x1504130836b0385 0x13a62b881ab0a7e 0x1eac37882f504d9 0xfdc2e384e90342) (w 0x10a43ae87d707d2 0xedc23c894d0922 0xef42c9858309a2 0x16143ef87ab06a6)) (q (w 0x4e428b85c10806 0x13b409d87e70fc6 0x1504016836c87ef 0x117a2c9c53f09d3) (w 0x1c2c1aa870d0d92 0x15c40ef85a10a8a 0x1f5c1f485930a8e 0xfdc20d87d9129a))) (q (q (w 0x170420185850fbe 0x4ec3f181390a2e 0x22c42a243f789da 0x1f43eb46338a7e) (w 0x25341a983c30796 0x1f6c212841f0fb2 0x1704201858507ee 0x4ec31983550fc6)) (q (w 0x1f63ef81390a2e 0x284a09dc55d0c01 0x70c2a243f7874a 0x98c1fb800306da) (w 0x164c2b081ab04c2 0x106c22485c70a2e 0x16442c78353083e 0x17043ef87ab00fa)))) (q (q (q (w 0x1c2203ec1390a2e 0xbb41798305022e 0xfde4fd878c8273 0x17063d5800f01ba) (w 0x1f8a325c3930afd 0xede3358479076e 0x7ac17c89af0fa1 0x1b94373867f0afe)) (q (w 0x19ac1f484790a12 0x138c3bb87d7126a 0xe7408384bf0996 0x1f41db87db135a) (w 0xede3f187df06a6 0x27244dd80cf08c9 0x1bb428a85350362 0xe5c1a3869b0db6))) (q (q (w 0x142443f847f08f6 0x1b7436386f30d6a 0x1cf439b87270e1a 0xd7427787350e76) (w 0x1f543eb861907d2 0xd4c1d387dd0f52 0x1f3c3f087e30fbe 0x19a626887d909de)) (q (w 0x1cdc36e89e71251 0x1f5c1f486190e6a 0x12fc26584e30eee 0x13bc33487db073a) (w 0x1f643f187df06a6 0x14d2334c3b70b66 0x197428a89cd002e 0xd1c34d86db0dda))))) (q (q (q (q (w 0x14241ee847f08f6 0x1c3436e86f30d6a 0x1cec39e87370e4e 0x1f743d487d50e6a) (w 0x1a5e1f4835d09de 0x18942a586db13f1 0x103400a80011392 0xf7422f8463072e)) (q (w 0x1bdc35786c310fe 0x1b9436e86e70e6e 0xfa41ae84ef0a12 0x186434b87d68a97) (w 0xe9c2d984d10d2f 0x13bc14987e10fc6 0x132c34b46a18fb2 0x1a843ed839d097e))) (q (q (w 0xd4c1d385b309de 0x1f8c1db87d90fbe 0xede33482930fc2 0x272c4dd8115096d) (w 0x118c206840501a6 0x1ce439986d308be 0x19a639d87270d8e 0x14ba34bc5cd0c29)) (q (w 0x45c25b46a18a22 0x118c48b85088d5b 0x1b4e34d83468da3 0x17a2378c4f90c31) (w 0x1c262e285cb050a 0x11e424e8a2b0eb9 0x13443eb84f70cd6 0xf9c334878c8e17)))) (q (q (q (w 0x1f743d487d50a12 0x1cdc36e84d109ee 0x7442ad46698e6a 0x1bf428a852f0a6a) (w 0xd1c34d86db0dda 0x1bcc334847f08f6 0xd7430c873b0e4e 0x1ea43ea870b0fb2)) (q (w 0x16641d385b30fba 0x1f5c27b87e10bd6 0x7463ef8353076e 0x124423880dd0eb9) (w 0xf840ec466988f2 0x19ac23c81d98ade 0x1a6e1db807d0fbe 0x134434d894d03b1))) (q (q (w 0x7441db807d09da 0x24b428641d18fbe 0x26ea34dc06f07b6 0x153c00d840d080a) (w 0x14bc29a83d708be 0x1cdc37b86af0d86 0x1b4437286dd0dce 0x16ba361c35d0a12)) (q (w 0x1541e081fb0416 0x1eac4d684bf05f2 0xd1a368c39d0afe 0x1b443ed46e59302) (w 0x1f7c1a983b703a2 0x125433541d180fa 0x1f4c1268746876f 0x1f42368c16f02da)))))) (q (q (q (q (q (w 0x9440f582f50272 0x1bce24f86048273 0x132237bc6e70db1 0x31c3c6470b825a) (w 0x1c9c36384630e37 0x127c3ae86190e76 0x19bc4f546c788f2 0x14bc3e786f50e1a)) (q (w 0x18142a382b10546 0x23ec12886c70c02 0xedc3ec87d706ba 0x289c30c466f8fc2) (w 0xbec51487d08d8f 0x15fc26481eb020e 0x19bc2e446f584a2 0x7442ef85c50a22))) (q (q (w 0x1cc606a829c8cdf 0x152e26885870a95 0x283c2a581d90fc5 0x19ac3ec894d0fae) (w 0x1f7c3ee87a90faa 0x1f84337807d0b66 0x7660e884d1089e 0x226a2a5c90f0fc1)) (q (w 0x3b2399c87f1142 0x17e423182b10182 0x1cdc38687230d92 0x277c35786b502be) (w 0x1f8c2b783e107ae 0x1f644a6835d0e66 0x12fc1c987d70cd6 0x1f43ef81d90fb6)))) (q (q (q (w 0x17343f0866f0fce 0x7442288453089e 0x3b433588fa81db 0x1f8a076c1d1089e) (w 0x143c1f083e90ade 0x186439a87370dba 0x225c3ae87d713da 0x11e4337834f0fbe)) (q (w 0x1b0a0ecc07d03a2 0x152c2b783e109a2 0x1f7c3ee87a90faa 0x1f841ae84790fce) (w 0xf8435a83d68d87 0x152c39e856f0e1a 0x1f6c25f83930c32 0x1f643eb835d0d86))) (q (q (w 0x1f43ef844d03b2 0x1f8433787e703a2 0x76607685c50a22 0x1ad41eb81390c95) (w 0x1a4438683e10d02 0x152c3a0873d0ade 0x1f9c3ef835d0c32 0x2f422a46818fc2)) (q (w 0x1f434087d68d6b 0x171428885c90cde 0xbba340c7d901da 0x19ac34046c38d8e) (w 0x137c4f0468183b2 0x1cdc36e85090996 0xf5c4f686af0eba 0x152c2b783e113be))))) (q (q (q (q (w 0x1f7c1ae86f50726 0x25343ec87e10fce 0x1a043ed87d70cd6 0x19bc0e8807d03b2) (w 0x3b42e285110b92 0x25b428540ed926a 0x15ec02c83a483a3 0x3543e741d98afa)) (q (w 0x14441c9857a8cdf 0x1bc4453850c8d03 0x26dc25a46af89a2 0xd7443f46c78c32) (w 0xbec17987d08de3 0x9440f589a5020e 0x25342a385f485f7 0xbea37ac7e70b26))) (q (q (w 0x1bd439287270cfa 0x2694058800f145e 0x113c2e585cd0f56 0x1641d285c50bbe) (w 0x1b6447642fb869e 0x4e43e8867f0dce 0x249a09cc4ed05ea 0x1f428b857b05f6)) (q (w 0x4e43ed42fb81da 0x1f7c17d8353073a 0x145c2e5857b0726 0x3b603e80ed124e) (w 0x56209cc55d0b51 0x24cc0ac42fb80de 0xb44302467d80de 0x9c60c782708db3)))) (q (q (q (w 0x179a0e1c18b0385 0x6340fd45e78a52 0x71e0c581c683f7 0x9b2137c18f04dd) (w 0x14a4467426d831e 0x17a629485e88e1b 0x15c22b6c5250ad9 0x149c2cb45718a4a)) (q (w 0x1c960c788d48b2f 0x7b2399c5291325 0x14742ab41ed830a 0xe6e1a0839a8aaf) (w 0x156a2acc51d0ab1 0x14842ee455b8a3a 0x6ce0c181b28bbb 0x105a2c6c51f0b19))) (q (q (w 0xd0c20944178686 0x10561a184148827 0xd8a0dac1830369 0x6242894363867e) (w 0x14560c485148a27 0x24fa39ac4f31169 0x13e4447473781ba 0x1cee27689da8e73)) (q (w 0xe6212fc18704bd 0x13bc4e343998682 0x1eae1a089ba8e7b 0x2752447c4f113bd) (w 0x13b44fa48a189fe 0x22a61a189c8914f 0x19f2458c4f313a5 0x13cc357467d89fe))))))) (q (q (q (q (q (q (w 0x22d627989f68d5f 0x2467c00713dd 0x189c00046258c4a 0x187e30f80008c4f) (w 0x2310c6210001 0x19340cb40018c46 0x193632781968c47 0x65a327c651032d)) (q (w 0x1a541a341978ca6 0xd1e34c83468ca3 0x18621bfc6a306fd 0x1c9c1bf46198e82) (w 0x18fe373863e86ff 0x1baa31cc6910c71 0x1cac34f46538e56 0x195e39586568d23))) (q (q (w 0x187a34ac72d0d4d 0x1cb4326461f8e5a 0x194639686508c9b 0x193a310c7210c41) (w 0x1c840ee464f8e42 0x196e382865a83bb 0xd1a000c7050001 0x1b6c31243478e0a)) (q (w 0x1a6636d86d28c4b 0x189a32fc6830cbd 0x62c00746278d06 0x6760ce800e8317) (w 0x3a0c8c191001d 0x63c007418d831a 0x66e0cd800e831f 0x3a341c78b001d)))) (q (q (q (w 0x1f34007469f8f8e 0x1e00381aa801f 0x6aa005c00b0355 0xd14289400d801a) (w 0x144e1a285148357 0x144a0d5c51b0355 0x13f44c245138a36 0x1a8e02a894a8a2b)) (q (w 0x27f2353c16d1141 0x149c46746d389fa 0x11940aa83de8db7 0x24bc48288e90972) (w 0x1b9e50187c11246 0x10ba375c1c104d9 0x1c1605a818f06d6 0x1c92390c10d1435))) (q (q (w 0x1c0c74727854e 0xc0c19b472b8016 0x1d0608687768e5b 0x1eda3c5c3c70b5d) (w 0x15443db47c786f2 0x227c34247cd8a9e 0x17e448584609143 0x23560858514919f)) (q (w 0x172a476c4471345 0x56247dc5c70892 0x189a485c3df1262 0x243e0ad80d3019a) (w 0x12da48bc3130c51 0x13540868617024a 0xd5c349410d861e 0x18b419c412586be))))) (q (q (q (q (w 0x228c19c462d860a 0x24a605a842e924b 0xcea498c1d50c51 0x100c45f49339142) (w 0x24fe31386c0917f 0x2c00680071275 0x25b620185c89297 0x16c42c282271249)) (q (w 0x19ba492c55d0b52 0x1182337c8df0646 0x55a46fc4bf0806 0x1eaa4c0c8bb0c92) (w 0x12d425b89858822 0x1614308499389ee 0x26be34783369347 0x233a4dbc72f0c29))) (q (q (w 0xb844a548cf8192 0xcda4ddc7df05b6 0x23a41ef48a19142 0x16d62da8614938f) (w 0x165a4e4c5850af5 0x27362c189cb8422 0x233a4e9c0c108e9 0xd5c3d548cf857e)) (q (w 0x1a6437e49d586be 0x163434c870293b7 0x155a4f0c20913bf 0x24ea4f2c64d0df6) (w 0x279e2388a2f0156 0x130c05580571275 0x27ae2388a2f097e 0x161c3db49ef8832)))) (q (q (q (w 0x18c439049f58b12 0x100c1c984be8e43 0x1adc23283d713ef 0x27e63e088bb120a) (w 0x11da4fdc40308e1 0x1f7c4a549fd804e 0x282637284149297 0x117c25983cf0a11)) (q (w 0x22ec482892f11ca 0x1a4a507c7c11406 0x75c2ab4a1380e6 0x229450cc5f5142f) (w 0x2876368878c9437 0x16f250fc40b141d 0xe4c2594a258a22 0x145c2018a278af6))) (q (q (w 0x1f7c2b78a2b81da 0x28c6122894a945b 0x2832519c1750eb9 0x161403e87e50b9e) (w 0x169c0e985f6946b 0x15240d545558aaa 0x9dc13c85b90bee 0x1a643768555032e)) (q (w 0x184430a85890b0e 0x24644a4848d0912 0x248c15287151122 0xfa42e787c11406) (w 0x27415a829c84ef 0x6cc3d58197012e 0x14c42c483610396 0x144c2d085a70a96)))))) (q (q (q (q (q (w 0x1f8432c86ed0a92 0x28ac25a86510d32 0x25242468489072a 0x26e4339898b125e) (w 0x1f045018923054a 0x100c51a83e90c32 0x1f8c13b87e501da 0x1f743ea87a909a2)) (q (w 0x134413b40978fce 0x28de33787d2946b 0x1f543d48a350fcd 0x2bc2194a358fba) (w 0xd9451cc47508da 0xcf42a389be9477 0x5bc36887d30b56 0x18542c282fd0f1a))) (q (q (w 0x1f0444885cf0c22 0x26fe3f38a031232 0x184430a82090b19 0x77438085cf147b) (w 0x1f744df850d07c6 0x280c48c87e30faa 0x26fe3f38489091a 0x26040ac80151325)) (q (w 0x5e43bb878d0216 0x57c28683eb0e8e 0x16324c9c7a90fba 0x157c29f47018e02) (w 0x264c4df4a3f86ca 0x123424484910eba 0x239437b8649146a 0x25f24c9c7e71176)))) (q (q (q (w 0x173c2fa86110a8e 0x280c48c87c11122 0x22ec472850907c2 0x28d43f187e71326) (w 0x264e1a58a3a92fb 0x25f24dfc0c108e1 0xd9429f497d89a2 0x15243f08517146b)) (q (w 0x248c4a485a10a8e 0xad42fb4a3b87d2 0x72c0d981970bb6 0x15241b085310b4e) (w 0x1ea43ee87e10a96 0x25243e088911316 0x7622a5c7e31246 0x1bb4289854b0a2e))) (q (q (w 0x161c32886990cb2 0xd2451d85850b12 0x12b43ea87dd012e 0x1f944a68489091a) (w 0x1f8c1f487e712fa 0x152e1a481d8812f 0x252a51dc517147d 0x1f4c19e82df05b2)) (q (w 0x57c3c686d102de 0x290e04f84149483 0x14bc1e789b90e76 0x1a6435f86ed0a26) (w 0x290428683e3068e 0x184430b85ed05fa 0x262c497891911ca 0x1f743e08a031176))))) (q (q (q (q (w 0x1f842c885850faa 0x12443ae807d1476 0x1f9424684810912 0x1d1c0b6878c9483) (w 0x28b420d835307f6 0x16aa522c7df01da 0x2874523c5af0716 0x65a522ca451493)) (q (w 0xcec19c81cd0626 0x144c3e982730a62 0x91412687e11296 0x89c2a3856b0dda) (w 0x16a434c87471476 0xf8c1f58a2d0b5e 0x2394522850d07c2 0x22ec347898b125e))) (q (q (w 0x1f7430c87c11406 0x12243f287a90faa 0x253404b8a41091a 0x1f204bc7e712fa) (w 0xcec3e94a419476 0x1cec52184b2948b 0x230e1b588c29487 0x12b428b854b1455)) (q (w 0x292e04b82a49457 0x1f4c526c24d0b61 0x15440cb8313149f 0x144c1e7852f0a8e) (w 0x1d1c35f86ed1486 0xf8c1f583470d32 0x14242ed85d907c2 0x246447286110c2e)))) (q (q (q (w 0x280c45d898b125e 0x1f43f083710f82 0x1ea43ea87dd1482 0x29062c284570fca) (w 0x239428483e11459 0x290450188bb125e 0x25f43f287e7012e 0x26d2516ca4b0fc6)) (q (w 0x1f8c5208a2d1492 0x1f9c4be80971496 0x290628b8708945b 0x186c25b803f07bd) (w 0x118c29a801b0f56 0x1a6448f86ed0a26 0x1adc472850907c6 0x22ec482898b125e))) (q (q (w 0x101420687c11406 0x1f84202c35d141e 0xd2c1b88a411487 0x1f543ee87df00fa) (w 0x100c4be87e50f52 0x25c51687d9141e 0x118c00a83de9497 0x145c3f04a5186be)) (q (w 0xd241b881d9080a 0x1ea43ea87dd01da 0x283c20187e5095a 0x25f451687d91496) (w 0x145c2bd4097812e 0x25a4bec393080b 0x22543f0409789a2 0x292e0708474945b))))))))) (q (q (q (q (q (q (q (q (w 0x73c00982990365 0xdfc1ee85330bf6 0x196c1a383e70a9e 0x22444c587d50fba) (w 0x6ce38d875c8027 0x1a640cb8313146d 0x184c0eb854f04f2 0x105c2e789b30bea)) (q (w 0x161426d80130d7e 0x22443d487d50fba 0x22ec35b8a031232 0x117c231809b0872) (w 0x73e1ae87c1120a 0xa661d783ab07ad 0x1d1c021806d0c4d 0xf841fe83dd07ae))) (q (q (w 0x1b63d487d50b52 0x14ac3ef83e10add 0x10c00a862686ff 0xdfa32dc3dd07ae) (w 0x117c04d865b00da 0x1f641ae894d08c6 0x153c34e87d50f52 0x105c2e785f50a8e)) (q (w 0x73c14c80130d7e 0x117c23184390136 0x22ec48288910d6e 0x1f543ee835d0f82) (w 0x25343ec80970fce 0x290445f88948027 0x105a036c34b0abe 0x73e22f84630136)))) (q (q (q (w 0x1f7c3f2806d00f9 0x28644d9406d8fc2 0x194437d806d0b9e 0x1f741f383e309ae) (w 0x25343ec87e70faa 0x224448280130b32 0x54c3c6406d8f82 0x105c32d86c086ff)) (q (w 0x1c6e22f84630136 0x224420185171385 0x22fe1aa87e50f82 0x270e03e855f1129) (w 0x1f543f2871b06aa 0x1f0448287e10f52 0xcf250cc8bb0d6e 0xbf419887d3143a))) (q (q (w 0x173c4d986130562 0x143c0af84d71432 0x1f6404b87e700da 0x280c48c8013129a) (w 0x1b62c288bb11ca 0x28661f383570e35 0x17d43e9860f0671 0x16bc2a38227049a)) (q (w 0xfac28287470b52 0x224430c868f07c2 0x224450d4a378f82 0x25f41ed4a1b8f82) (w 0x143c45f846106fe 0x247c35e81cf146e 0x1f9447287e10fba 0x241445d86b71432))))) (q (q (q (q (w 0x25f63ea87a90f82 0xf6c1bf88bf08c1 0xebc1d582990a1e 0x1f0448287e112fa) (w 0x22fe45d88e50d6e 0x1bee32886fb1435 0x143c231837f07b9 0x173c37d83e706ae)) (q (w 0x1f543ee88bf09b6 0x25343ec80970fce 0x1f0448280130b32 0x1b445d88e50d6e) (w 0xe8c262401389ae 0x1b940e7406d824e 0x3b41b8834686ff 0x117c0e784030d7e))) (q (q (w 0x1b963f287d50fba 0x1f7c1a9841f01d9 0x17d450b85f8917f 0xf8450e850e92fb) (w 0x184a50bc5a90b56 0x65c2c485a5040a 0x1bb40d585b904ea 0x15542fa85530d32)) (q (w 0x224438a85cf1366 0x252450189190f82 0x182c2fa42759246 0xd5444a45538b42) (w 0x1f7413a87e50dca 0x1f0448287a90faa 0x151c2a487e30fc2 0x224426d84d70aa6)))) (q (q (q (w 0xfa449189490f82 0x1f644a680130fc6 0x104a009c0970fce 0x104e2dc85b70142) (w 0x154e2128a3b01d9 0xe8c1ce889713cd 0x16263ef84bf0986 0x28662c7839d0af5)) (q (w 0x24ec1b5898f0a85 0x12fc26183a30246 0x263c2c7895a931f 0x24ea4adc7df142e) (w 0x12fc2628427024e 0xdc42a3895a931f 0x1f742e786fb0bea 0x23943e088910faa))) (q (q (w 0x256e29585991176 0x1f9250bc0df08ed 0x132c3f3895b0aa6 0x136c04b87db0026) (w 0x154e26f877709ae 0xc4c30982070671 0x1d1c52782c3032e 0x1f741f083eb0a0a)) (q (w 0x10c1cd495b8f52 0x14b450dc3dd07ae 0x1aa435e895b0826 0x153c0ee8699123e) (w 0x173c2fa85470aa2 0x1a3c3ea87dd1366 0x1f0444887150c32 0x22ec35b8a031232)))))) (q (q (q (q (q (w 0x21a296c4d709b6 0x5e444b854f877e 0x11dc06180210eba 0x19c03880c10c4e) (w 0x141434e815902ae 0x1f743ef83e107ce 0x135c26d87a90faa 0x256e00884df0eee)) (q (w 0x5a41aa8a170eb9 0x1d1c4ad850f07ae 0x1e3449d89e70d4e 0xe4c08380570246) (w 0x132c21284bf0986 0x1f8a4adc4df0eee 0xf9c1f486fb0a5a 0x135c26d87d50fba))) (q (q (w 0x14b43f046fb8b9e 0x1f9422b87e70aa6 0x22ec35b88e512b6 0x1f6c0098619116e) (w 0x226c13a452d812e 0x173c37d852d0fc6 0x136c26b895b0fca 0x1f9c3d487d50fba)) (q (w 0x4c22b80970fb6 0x1f044488619116e 0x9d645d88e50d6e 0xfde2e080df07ed) (w 0x16244d084271275 0x14b61d1839d0fbe 0x11d429680df131d 0x1aa42808a1b06aa)))) (q (q (q (w 0x12243ea87dd03ba 0x11e4248875d091a 0x1ddc26d87db0996 0x4c45d86b709be) (w 0x4e3f38275012e 0xcf213ac42513d5 0x154e17e87d3049a 0x173c30a89d10562)) (q (w 0x14241f587471366 0x224448c88e502be 0x1f0450188bb136a 0xa943f187d90fce) (w 0x18a437f45c18026 0x75c1b889e48df7 0x17e437a820904f2 0x1f7430886150bea))) (q (q (w 0x1bd63f087e70f52 0x101444dc39d117d 0x256e44a89c30abe 0x1bd41aa85d90dc9) (w 0x1f6c3f3851712b6 0x1f8c3f087e50fb2 0x24142e082a5012e 0x280c48c87c11122)) (q (w 0x22ec472850907c6 0xcc42a946f58026 0x246445286150562 0xdfa2a9c15f1406) (w 0x1bd41ae85530bb2 0x25c3f387d50fba 0x170415287e30fb2 0xf9c3e08905136a))))) (q (q (q (q (w 0x14241f5874707c6 0xdfe00988bb11ca 0x17064c4812709d5 0xfdc3ae83a30b12) (w 0xd241a589a913da 0x173c3f2842501da 0xfac3a389b50aa6 0x1f8c45d88e50a12)) (q (w 0xdfc00987e7054a 0x142a1bfc0970fb6 0x11b22a9c61511ba 0x3b41b28895071a) (w 0xc3c12c896e8b13 0x49c09687770fa2 0xe8c3e784c9020e 0x11c4517893b01c2))) (q (q (w 0x12443ae84790cd2 0x1c4420946f58b9e 0x1c0c35e81ab147a 0x1c4634c891f0dda) (w 0x1e341fe816d0e8d 0xd447283910a1a 0x16dc07081c30e2e 0x14444d084750a86)) (q (w 0xd4c51f83650abe 0x106438883a707c6 0x1f743ef86f50806 0x120424684790faa) (w 0x12443ae87db0912 0x1f9429585cf0b32 0x24ec1b3852c806b 0x1bd421384bb13b2)))) (q (q (q (w 0xe74248875d0fbe 0x18442c2857b0746 0x146450189190b9e 0xd63ed87e5006a) (w 0xe8c1a4834b0b81 0x24ec1c8c42501da 0x109413a8669145e 0x253423c8013006a)) (q (w 0x1f9c1bf80970fb6 0x1f543ee8276806b 0x1f8c00987e70f52 0x262213bc7e5006a) (w 0x5941c98777024e 0xfdc1aa878d10fe 0x9dc212847108da 0x22ec35b88e50a1a))) (q (q (w 0x4c01a87e307d2 0x25c3ed894d08f2 0xc9c3e8401386fe 0x25e01881e8806b) (w 0x1f410883490b2d 0x9de28b84050b06 0xdfe2a283850a81 0x1a4a2e0c3e10b51)) (q (w 0xeec0ec466980e2 0x11d237ac517080a 0x19b40ab471186d6 0x23761d189888fcf) (w 0x24ea4a6c6850675 0x10c24adc0df01ba 0x23324b7c4c50166 0x222a466c22f058a))))))) (q (q (q (q (q (q (w 0x24217498f860a 0x34c3d549c3874a 0x27ae1ae845e93a3 0x274250ec5f10c29) (w 0x12d423284b30222 0x28de2c385a093a3 0x3044fd43e587ca 0x138c270835293f7)) (q (w 0x160c1e389ca947f 0x12641a949cb8af6 0xac42e68602949f 0x1a3c48c83370c2a) (w 0xf8428686e90dbe 0x19840f64925924a 0x15744924a538c9e 0x286c352891e924b))) (q (q (w 0x11fc1ae83ab0d4b 0xeae21e83e90de2 0x1562317c62f1175 0xdf426b84db13b6) (w 0x1694286850f03aa 0x22ec4a488e50b42 0x9342d749db9246 0x14fc01681c294ab)) (q (w 0xb8c3ae4a578a82 0x126423a4a598fa6 0x267c4cb4a5b86ca 0xb449d84270842) (w 0x10863ef853f0a82 0x157409d8449132d 0x297422288b294bb 0xe8c21085730b52)))) (q (q (q (w 0x15743ef84c3098a 0x18241548a568843 0xd4a154c54113ba 0x125425f8a5f873a) (w 0xaa44cf838308ce 0x298629f8541005a 0x16a40f08a310801 0x12fc2b98a318b56)) (q (w 0x29741a5834f0bca 0x298409d89970c12 0x180a52ec7df0aba 0x1f4c227833b0562) (w 0x16a4113824d1166 0x298e3ef85730b56 0x29962c783fb0b51 0x1b4428788e714c5))) (q (q (w 0x298e23c85730b56 0x2cc2228a4f0861 0x17045314a4f897e 0x1d1c5328a4f0ae6) (w 0x298408384790d4e 0x1f7c2ae842114ba 0x96c3e744218026 0x103c49d85bd0382)) (q (w 0x194c30d81ab0122 0x15143ec8357123e 0x64038843513de 0x21fc1ed835306aa) (w 0x15ec1c9839d0746 0x158c2d083e50b0a 0x1f743ef82a90a8e 0xfa429587a90faa))))) (q (q (q (q (w 0x22d412e87d08553 0x186c20780cd0b7a 0x640388435123e 0x21fc1ed835306ae) (w 0x11b41c9839d0fb2 0x1f743ef84bf0986 0x17061f487a90faa 0x14340b4816f14b1)) (q (w 0x16dc2e6860b0c0a 0x16841f285c10806 0x4c2a385630a6e 0x252447487c10e2a) (w 0x22ec47286491246 0xa9245ac51107d2 0xd5422c85c109b6 0x16dc25f839310fe))) (q (q (w 0x27bc2e684490fb2 0x22d44cb86010696 0x4c3ef82a90a22 0x23a43e087150fca) (w 0x22ec32489231292 0x19bc1ce88de8553 0x128424f87d906a6 0x1f4c0b4875d093a)) (q (w 0xaa423c88990a1e 0x1f7c21087e307d2 0x23943e089050026 0x33423242a99176) (w 0x175451e4421881e 0x186c381891f09ae 0x1c403984210c4a 0xf5c1ef83e707c6)))) (q (q (q (w 0xe8c4f387d906ba 0x1f7425f84c30726 0xaba22cc7a90faa 0x15a41428005038a) (w 0x182422485e712f2 0x1d743e782d70c0a 0x119424180c101aa 0x1f843ec835d08be)) (q (w 0x159c1a941c58806 0x11640e289ef132e 0x16643f087e50fbe 0x19a222cc5191432) (w 0xf7c20383e707c6 0x2944210845f07ae 0x12541a945c186ba 0x27dc22f46698932))) (q (q (w 0x19a43ec835d0b82 0x1f7c50c845908f2 0x1f943d487d50fba 0x143222cc5190fc2) (w 0xf740a9850f0756 0x248c474835d13f2 0x19be1f488bb11ca 0x247c2dd825b0c35)) (q (w 0x394245860b0f9e 0xfdc49d850f0a1a 0x11d43ae8403084e 0xd64038852d08da) (w 0x21fc1ed835506c2 0x16142bd83930746 0x265c2a385a107ca 0x1f543ee87df13de)))))) (q (q (q (q (q (w 0x96e1f487e50f52 0x11e43ae81690a1d 0x19bc3ec825b093a 0x146422c87e307d2) (w 0x252447282a90fc2 0x241438a891911d2 0x1f0450189231176 0x1e3400987d50fba)) (q (w 0x1540fd425b8fb6 0x11662b18a348553 0x14b626b847b0a11 0x19be29f83830b25) (w 0x22d6250849f06a5 0xf7c23d80711425 0xf9c1ae84210b82 0x11e44da45c187c6))) (q (q (w 0x249449b84e1132e 0x1d1c368824d0fa6 0x1f7c1f083eb0b62 0x237e009855d0996) (w 0x4ec492c451132d 0x26ec52249378aba 0x251c30182270562 0x164430883530b9a)) (q (w 0x132c3ef8585078e 0xf044424979889a 0x1b444bc4885889a 0x246444285a90b62) (w 0x142437486df0d1e 0x157446f893708f2 0x237e00984cb0fbe 0x13242c882f90551)))) (q (q (q (w 0x17041c9857b0b06 0x1f543ee87d9038a 0x14643f087e50f52 0xd2c2b38996838b) (w 0xaa44ca866a8553 0x146450c87df038a 0x23a43e089050026 0x4120e2c8df1246)) (q (w 0xcc171833d0286 0x1d1c3ae87d3147e 0x5a40b786d10eee 0x14340af816502da) (w 0x4c26587df038a 0x251a0a1c8bb11ca 0x113428583530da2 0x22ec472814308f2))) (q (q (w 0x1f7c46f85191432 0x179c30241438996 0xcc17181050176 0x1d743e984e1147e) (w 0x5a40b787770e8e 0x14340af816502da 0xa9445d847911ca 0x1f7c0a187e307d2)) (q (w 0x1e3412d84cb0026 0x25bc25f41438fb6 0x96e1718608838b 0xcec4a582430fa5) (w 0xac4523822703c2 0x1f4c2a3825a85f3 0x5a40b785a10eba 0x1f7444f89db0e0e))))) (q (q (q (q (w 0x170629585eb0faa 0x1f4a368c305066d 0x130a3bbc16f0646 0xc1419c48df8246) (w 0x274038861a92df 0x1f8a4bcc9431302 0x26562a385670b42 0x276e1a5838b132d)) (q (w 0x279e3e087150b6d 0x12d41af81110f55 0x1e3436586f713a2 0x1ea43ee88bb1372) (w 0x287c23d847f0816 0x27463f2814309a2 0x17941a789a31461 0x4ec4cb86090b9a))) (q (q (w 0x16e24d1c7df0aba 0x9642e6873b0d02 0xb8c3e88605022e 0x1d743e987cf0642) (w 0x5a40b787770b0a 0x1f8c1f4850d0b82 0x1b743c689931346 0x22ec37b889f0e5e)) (q (w 0x27443ec87c10e2a 0x50c25687e509a2 0xf9c3d545c18026 0x5bc49d86af0022) (w 0xd4c3e985d5083a 0x163c0fc83210c22 0x15ec2c187d10b0a 0x12d41c981170222)))) (q (q (q (w 0xaa433584031372 0x13443d487dd0fbe 0x1bdc44f872f0026 0x14643f281431176) (w 0x16841c989c883f3 0x182408b85470e76 0x1f4c19082e30fa2 0x14340b4816f0eba)) (q (w 0x14640fc87e307d2 0x1b7438386f70b82 0x1f643c6889f1176 0x4c0a184d113a2) (w 0x1706167860483f3 0x40a325c20b0c95 0xb9451946818062 0x1abe4dd894b0fa6))) (q (q (w 0x169a3bbca330fa5 0x6842f3462d8c5a 0xe4c2c0493b8ada 0x102620489849347) (w 0x1d742d7817513c5 0x19a424e87470b1e 0x1f8c3ec83e107d6 0x229c1528a1f0a12)) (q (w 0x11e400987df09a2 0x50c44f86dd03f2 0x102c4f541438fca 0x119c07641f98e7e) (w 0x225428b83830cde 0x3b41c284728e8f 0x3b41c2846c88e7 0x17062f085c0930b)))))))) (q (q (q (q (q (q (w 0xd24acc9590c29 0x1d740ba8959060a 0xac416882d70fa6 0xb464ee8a56806b) (w 0x9da4c2c4251309 0x172a13bc5631136 0x3140ab489b8856 0xf1c1de84be9393)) (q (w 0x11e44f688a693a3 0x278e009849d0eba 0x100c0a1838d01d9 0x13444f187d9141e) (w 0xdc452149eb88f2 0x1f543ee80ed0e8e 0x100c0a185b30f52 0x1f644f58479141e))) (q (q (w 0x3b24f1c4d113c6 0x1f6c00984250932 0x15ea4f5c14313c6 0x22b429789ed8a22) (w 0x1f841ae845f0d92 0x22fc201839d080a 0xe343ed80ed00fa 0x50c4f184790a8e)) (q (w 0x1c6a364c9eb0fb2 0xa9435b86cb09ae 0x278e1f4835d1176 0x100c07684a10365) (w 0x1cfc23c845f08c6 0x4c3a387e106ba 0x1b244f587d90286 0x1b262c28a2a8367)))) (q (q (q (w 0x1c1c37b83e90b42 0x157444f88bb0fc6 0x13440a180130a8e 0x173436486108e7f) (w 0x22ec39786f70c02 0x6cc0098143113e 0x1f3a364c73f09a2 0x94406082a71442)) (q (w 0xac40d985c908e6 0xb743bb42a78286 0x1d02239c94b1376 0x7c410787d10296) (w 0x1d06083857f129e 0x12d4259839308e6 0x16140af82a70806 0xd2c4ca850d09ca))) (q (q (w 0x1f8c2b683e90692 0x1b743ec84d1095a 0x22ec37b889f0e0e 0x6cc4d386050d92) (w 0xf042d742a78026 0x57c23987410416 0x144429783cf0a1a 0xd4c1c9857b0afe)) (q (w 0x100c20d84b50966 0x159c3ef80ed00fa 0x50c30289a7054e 0x1f6426881b30026) (w 0x22ec37b889f0dba 0x1b243f087c11316 0xcf43e9407d8a8e 0x1434113833302be))))) (q (q (q (q (w 0xa9e17e83e90b4e 0xcce20185bf144d 0x1f8c2b386c981da 0x184430a8585054e) (w 0x1f4153c5cd0bfe 0x1b7426880130286 0x1bdc44f872f0e0e 0xcca03ec5471176)) (q (w 0x18442c288bb0dee 0x134444f872f0b9a 0x26c51043338286 0x26e21b8a090142) (w 0x12cc1c987410d5d 0xdc4272809b096a 0x1f3c19980ed0692 0x161c286815f006a))) (q (q (w 0x1f543ee83e9054a 0x22ec37b84ad0b66 0x182415885e10bbe 0x18042e686110b0a) (w 0x1b740a181b300fa 0x227c39784d10026 0x1b2452482f88137 0x50c00985e109a2)) (q (w 0x161404d87e305f3 0x180430485cd0c22 0x1a1439786f700fa 0x6cc009889f1176) (w 0xe5434c407d89a2 0x117c259847f08f6 0x144c2e286ed0806 0x14bc15385110b66)))) (q (q (q (w 0x1b2c37b898b06ba 0x1f8436e87070e5e 0x1cfc44f88bb0f82 0x50c3ea87dd0a8e) (w 0x4a04dc4d10026 0x27d2153c1b30c02 0x1f4c29783110a9a 0x1d7437682e30a26)) (q (w 0x14b423f84830d32 0x1f8c1f482a50b0e 0x1f543ee860905f2 0x6cc00985b30f52) (w 0x1f044c586dd0d0a 0x28ac3f0835d0c2a 0x173430885850286 0x227c397809b054e))) (q (q (w 0x1f445d86f709a2 0x6c44bc891e80fb 0xa7c1f1878d0916 0x142c286875d053a) (w 0x256c1b887e10f9e 0x3b42c4803507ee 0x1ea43ea87dd0722 0x30413a87c10c56)) (q (w 0x18042e6842508e2 0x1f6c4c286090562 0x227c36e81b300fa 0x286201ac0130286) (w 0x1f8445f835d0d42 0x26e2a3855d0ace 0x286c1ae82770fc1 0x14b423f81dd0d52)))))) (q (q (q (q (q (w 0x1f8c1f482a507ca 0x4c3ea87dd0136 0x1b740a1807d0fb6 0x22ec35b889f0e0e) (w 0xd43ec87c11316 0xd7451640ed8a8e 0x161c35242a786aa 0x11fc30085cd0c22)) (q (w 0x1f741f482a50a5a 0x1f40d980130faa 0x1adc44f872f0dba 0x1f6407682a71176) (w 0x11ca17cc143006a 0x78428683d70c96 0x16142d485ab07c2 0x180430485cd0c22))) (q (q (w 0x4c15382f90fc6 0x1cbc36e81430366 0x1f6445d86b7113e 0x278a01ac0ed006a) (w 0x166413b87e10756 0x16cc3d487d50fba 0x9d43ec88bb0d6e 0x1f6c00980350996)) (q (w 0x3b60d9814300fa 0x1f643e0898b0135 0x1f6c01a84cb04ea 0x1f8c0a181b300fa) (w 0x772009c01301da 0x286c37286a908fe 0x16cc3ea87dd054e 0x26c28086e48137)))) (q (q (q (w 0x1f6400985b3054e 0x135c26d84cb04ea 0xd445d86b70d96 0x50c03e81b30fb6) (w 0xd602f80848027 0x1f62e289290b8d 0x7ea04dc58f06a5 0x193433240ed8422)) (q (w 0xac430341438466 0x8ce51f84c48367 0x118422f801d06c5 0x9d62e78614803b) (w 0x9de115822f0c51 0x1772153c0d502b5 0x264217cc6990e3a 0x10fc17c43338776))) (q (q (w 0x177c2e2436384fa 0x185c1b186108723 0xeae0f085b086c7 0xfde1a4834f0945) (w 0x237a239c0d50e71 0x111421945018856 0x14fc1c686328a9b 0x17fe36587168b13)) (q (w 0x181e2b282e50c11 0x143c2fd859f0675 0x227c47288910d0a 0x11822cfc8bb0f82) (w 0x173c47f464b8816 0x1a8647982f08ccb 0xbc2009c0130fad 0xf1c2d446af8c62))))) (q (q (q (q (w 0x113c2f346c986a6 0x176c2ec89f48dcb 0x18ce28b86328e7f 0x1d0601480af0315) (w 0x7423a3c16f0f1d 0xb1c3ff41d189be 0x1d7628b8582858f 0x25ba3bbc30f0c2d)) (q (w 0x44c31347a99146 0xc4419b47d1821e 0x9ec30a47d78586 0x1f6e188833704f7) (w 0x1f76182896712dd 0x1f7e08881150c49 0x1fdc006800b0f5d 0x11142e247e1800e))) (q (q (w 0x228e28b87e3889e 0x12fa45fc445085d 0x12ca46fc4c50166 0x12a2478c50b11e2) (w 0x1f82253c4a70696 0x2940a744a98fee 0xfa43f740a58296 0x101428b89cc8fc3)) (q (w 0x24a61c6835291e7 0x252e28b88a30cde 0x253e3d788cb1135 0x256e13185e10b8d) (w 0x18024b3c30f0ee9 0x24ec4cc4925924a 0x257414f493b932e 0x18242e682b10b6e)))) (q (q (w 0x1d0423a49798c02 0xee4200498588da 0xd4c22684c2932b 0x63e056818e932f) (w 0x17144ddc28504d9 0xe0c1b749cd8b96 0x27ae23b847113c7 0x10942e549ef884e)) (w 0x171414285ca93ef 0x9f9884a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(9,1425502),(14,6937391252185562137352696987500616),(26,53199119357155448965939336),(27,977373487780929670),(37,6494024117452704669832),(45,61057026490673648194666635),(54,120960977182859),(62,9003105606939157643476),(75,70124486732194071539032209),(77,1085497817626738888),(82,8117414157133615882380),(118,1067455377946534026),(134,3984920108318981578781),(144,707150362641645626),(146,16617114724944771795730637837180223498),(152,119859250954395),(153,1753183),(156,1121528814205984976),(157,1121530463808970968),(161,277328793864097631546246447120),(197,91819019944070),(198,94018043199622),(199,98416425255046),(200,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,23757373539),(217,1121530463204868153),(218,1324114368224616454),(225,819750800968704134),(226,8929215044004330766538),(227,1035927981128999046),(231,6937420966373282454330931436748870),(232,3468384238362490568733),(236,129757540466892),(238,14647165200672710262850),(246,163830185680906),(252,34760417766588171598618703),(253,837765199746654346),(281,8412701696994047139994),(301,1121523865061171353),(303,282280554095039643588122443794),(310,837769598330101906),(311,1089973376620331187),(312,1089973376486105234),(314,1711434386572542012),(315,123616834470152191827386402),(317,1711418439962665013),(332,12322848430735546228806),(338,508958441114107983),(339,86441664482175249685929998),(340,9187568552323634102473),(355,9150404751430072582169),(360,75264192600716640590938286),(362,1121523865061089449),(380,2434178864865468816033824912195636),(381,86441664446133808216096785),(409,1026942225639629000),(419,14794739153262386675778),(433,63140763971218915807341201539184787522),(447,127008761258150),(456,1121529913046376658),(460,23576857725373137717116934),(461,1486237360156401674),(469,1085495067505270953),(475,9187514494833447813320),(498,1657386792259280973),(507,136354006221005),(514,133606502359242),(516,2332724719933924086383570313297926),(521,916177787583101432530488442964),(522,12470512451469814947858),(523,12470512453668838203410),(528,103367400751573946060759059),(556,1121523315976626377),(567,68916704763853643288092819),(569,86441553801713007995387935),(595,136354006220952),(596,819754099772031030),(627,14832844956),(628,8560329705974331408583),(640,1094495670428213395),(649,23757471843),(650,10551929453568162258970),(652,16242229475),(662,1585318751720087632),(677,129757540466889),(678,1089990971155439762),(679,62871706699349633019265160),(681,4280068014049029750816),(682,113652604392412726822567977),(683,13282160193960348811304),(684,13282196222757367775272),(685,13282196226605859799080),(694,1080992019110232232),(695,74962293209726508034818248),(696,1117024664621220008),(708,74962256293719262833090758),(710,1639371844329504812),(713,1044962122311319752),(715,131957301805228),(719,36574175430889938740510752),(730,14020043460559512240179),(736,1121529912375042229),(750,13724918087124272185396),(755,134706416484532),(756,136355885252788),(767,3039575),(771,1121523315305160857),(780,3539038),(781,14351864145614343323654),(782,1666398390298755122),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(789,3449143),(790,34155991687204314049544224),(791,51683221176352),(792,3547451),(793,74962367014717751138255046),(796,3547417),(799,3514653),(800,3383583),(804,3514655),(805,103367400751576146292432918),(806,14499591230488700059682),(807,14647165183078376472610),(808,14499591248083033849922),(809,3187043),(810,990912324880752787),(811,3186983),(813,67963555842068352477073370509482319890),(815,3350823),(818,36574249190831991095230496),(819,11437526296992653131814),(820,1121521666105204940),(821,1035946675981140168),(822,1292584776276508704),(823,1044962122311344342),(824,1292563883072208918),(825,3547447),(828,3383611),(829,3416379),(830,24181431293125797785845777),(832,65288783422205408773849233),(833,80273610948638),(837,864757652734271518),(839,3547457),(840,3187015),(841,2028448957264014187361744988487686),(842,3219787),(843,208923651702844),(844,14942313105852063088706),(845,232760535631337505000222089233),(846,15052993570294320398402),(847,1080944184179867760),(848,1562782060006162458),(849,15838961803),(850,454633859463090455976202208202782331682882),(851,396360199998488593),(854,104575551798932479471476767),(855,1950091627960025114),(856,4464634545523806421080),(858,73752592536779443454320793),(859,3514703),(862,3187027),(865,423371354281492506),(867,423388948615282714),(868,72846340947973834312122568),(869,3514711),(872,1441187618846343200),(873,396364600662482975),(876,1121530462130938039),(877,71637378225854510466957447),(882,134706416525492),(883,232760233658150531925342208031),(885,69822329082286605218234503),(888,12322934004626561294410),(889,1121530461929537689),(890,1094504467327066330),(891,3514715),(893,13318999609771288756258),(896,1783487032405360684),(898,69823509818040105039192202),(900,9150679560628882538706),(901,986403780672577675),(902,136355885252793),(903,1094495120471548054),(904,1040450275608019079),(905,3416435),(906,3449203),(909,31243321877580584061201579937868077580969868541986),(912,1950108670390321181),(914,837771247731761298),(915,837771247530205330),(917,8412526043962317013138),(918,11806208973589243494429),(920,11437373169657520209951),(921,134704738697353),(922,1288059732078305294),(923,118211795427475),(924,10551947470165694996502),(925,190221619118106),(926,3247018814125625311254),(927,2454461274167221145002836253540386),(928,116009685147786),(931,100059920646177),(942,133606166577322),(953,1116976274834137143),(955,1711427238203187229),(965,1085489020191482032),(980,32644391623271515362295840),(981,2028466290842674116885172300431366),(983,819735405792378934),(985,864771402066083904),(987,2028448957264014187371642338213922),(990,963869287847886934),(992,3440734),(995,16617155289764583561958767352223170594),(998,20106703344301110340738612848971055138),(1000,123615100291544634567647238),(1003,1441218405574549536),(1005,14020966698481915174944),(1006,2398342468351354470426),(1007,122407096840658888262115334),(1008,100063142092854),(1009,133605831155925),(1011,28413151322158912619364374),(1086,1504246261309063238),(1087,1504264403250921542),(1088,196819561537603),(1089,196819561537571),(1090,125359158403281),(1091,2629919),(1092,11843233051280771596310),(1093,423374103127654432),(1094,1117024659184681049),(1095,3246987288378746650656),(1096,3449209),(1097,3088705),(1098,133606233923782),(1099,1026940026482163865),(1100,1585315452715278367),(1101,1094498968963268755),(1102,2892063),(1103,3383390),(1104,423374103127719968),(1105,133606166700245),(1106,544999332895195192),(1107,6107627552),(1108,2028466291749516060052333485178886),(1109,51682952740896),(1110,3481959),(1111,13208413754460270772294),(1112,3246987262537337356310),(1113,1026940026280878283),(1114,1121521666105114777),(1115,3547423),(1116,1103515515207966922),(1117,3506270),(1118,8855139778499468304443),(1119,981904030141407378),(1120,792347517355601883927392223264),(1121,1040450275608043655),(1122,14631485535),(1123,86441664500191847218667534),(1124,111225640025567413313937456),(1125,1094477525801844870),(1126,11806461204855794393129),(1127,299616551824215101230518034457),(1128,1711434386102509621),(1129,118211527385238),(1130,86441553801710807428620317),(1131,2629947),(1132,2398342472749937934367),(1133,1121523864993988761),(1134,1094495120403939467),(1135,120960977551507),(1136,963850593868234838),(1137,65289669010057027776749704),(1138,3514721),(1139,2892097),(1140,3481935),(1141,3984911086825069019161),(1142,133605831188693),(1143,3383643),(1144,28413151371729298268962848),(1145,1094506666350182602),(1146,2580767),(1147,1094495120471548102),(1148,28413151358205853526523936),(1149,133605831123122),(1150,3383607),(1151,36574286084320138514333728),(1152,2629943),(1153,1414228693312036890),(1154,3449175),(1155,2810143),(1156,3383639),(1157,232756606401022273084432007182),(1158,963870386218524806),(1159,67962582286409492337299852447543574538),(1160,2810191),(1161,9150548936445525671993),(1162,1117010367546597430),(1163,123616354697178089397747746),(1164,3416445),(1165,75263602133733207933354120),(1166,11548112178695171801122),(1167,14315123807345938333762),(1168,129755929600175),(1169,3473502),(1170,9187568547375831818456),(1171,133606502359210),(1172,1049464072067252428),(1173,3383631),(1174,2892111),(1175,3416411),(1176,123616539322239865447612450),(1177,423374102859218976),(1178,1425503),(1179,75264561580636860640370904),(1180,13208413754460270542886),(1181,616567288431679170618536394952),(1182,16309330130),(1183,12507189738243388162054),(1184,132505111175335),(1185,423355959239426062),(1186,16711983288),(1187,132505715417264),(1188,3481969),(1189,8966158076695654613196),(1190,1855518784363036704),(1191,601707171482019217629267410998),(1192,120410080493651),(1193,3039547),(1194,3383667),(1195,7084382987553988771984),(1196,4280058992004488953888),(1197,1121529913046163637),(1198,3039543),(1199,1855549573910167608),(1200,16616688732438838669006218255830958086),(1201,2028404384168011861222355525255174),(1202,136347294523422),(1203,85766001090590),(1204,684613667639451678),(1205,95),(1206,134156727500883),(1207,1441187618846277664),(1208,15167873163),(1209,15167774859),(1210,13651108582383788974135),(1211,11585073225236054728730),(1212,5050894460773731803735194545209366),(1213,1950091627960090666),(1214,931039717331005828323848421448),(1215,132506722107441),(1216,423355959239458838),(1217,1612416766616289350),(1218,972895730300936330),(1219,9150449786876590481433),(1220,1094495120404332698),(1221,3449191),(1222,864776894657568827),(1223,423374103060545568),(1224,1026942225639637192),(1225,8929264583050610270409),(1226,114912589840528),(1227,68916852369334729294020762),(1228,75264635363109006095352008),(1229,1121529363693240532),(1230,3022942),(1231,119311374540934),(1232,8412683683694915035271),(1233,129757540073547),(1234,1094498968963555482),(1235,136905573990569),(1236,118211594494102),(1237,1292584776276574240),(1238,120410617782426),(1239,1950094376806318112),(1240,232752374607161227128395145230),(1241,544998783139381304),(1242,51683221241888),(1243,226507180703804),(1244,6107578442),(1245,1103484175502434450),(1246,134156727935186),(1247,118761685925911),(1248,73752592532275843088703636),(1249,8043744303020015976651),(1250,1121528813870252208),(1251,15680155844453767626766),(1252,86441664338047417159204889),(1253,131956563747018),(1254,8966135548799832473746),(1255,132505111232617),(1256,130306826453197),(1257,118761685827607),(1258,2028466291749552967052931537059858),(1259,86441664356061815668711446),(1260,68916704768357243251392650),(1261,9187568545176003158217),(1262,1121523315976634537),(1263,277331515718236839119298248748),(1264,277331515718236839119298248765),(1265,126458401448070),(1266,2271889873848535090615370251567138),(1267,522480785271013458),(1268,1657386792527921231),(1269,1035946125889290374),(1270,15839346787),(1271,8486488680432355401862),(1272,1950088878576943126),(1273,12986931214640310984736),(1274,2292182186367447838471540521107490),(1275,1094498968963571890),(1276,1094498968963571893),(1277,118761684885527),(1278,968389378673074311),(1279,3468397745861227175958),(1280,1873549128207368224),(1281,3407966),(1282,69521204589670402100478086),(1283,51682952347677),(1284,2312442308819152052944432278290450),(1285,3121246),(1286,63778922938460),(1288,1094477525802115206),(1290,1121523315976364201),(1291,968389381894381703),(1292,132506319544525),(1293,827043686091145484349154623558),(1294,14020070482157679116345),(1296,423369154989801494),(1297,4464535452035131523097),(1298,1666456664415027250),(1300,423370803921633306),(1303,118761685926023),(1307,1657386792259289165),(1308,8929206035155875692742),(1309,1094507216106086601),(1311,1026942225773822109),(1312,9150679562278284198098),(1317,972895730301067417),(1318,1085495067505336465),(1321,30225064149931420949954570),(1322,1085497266528592017),(1323,8560329705972183711912),(1325,1121523315238314134),(1327,1026941125792456904),(1330,132506722082961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10944fc826d0b95 0x265e4d68996941f 0x14fc2a281df0385 0x287e05c80fe9427) (w 0x3b62c180ed0af5 0x26a623889a9132d 0x21ba4a9c9530b75 0x151c298486f928a)) (q (w 0x289e38985ba928b 0x278a515c2590535 0x278e23b8471004e 0x28b601280270a89) (w 0x11dc2388365132d 0x28ce1b284749463 0x273a51ac55d0a81 0xc2417649cf87c2))) (q (q (w 0x251c04d425384a6 0x251e4c186008137 0x1c940d489290c05 0x16c42cb492984da) (w 0x180c173819f03c2 0x22d41a988b3071a 0xc842be85830a4e 0x2d449482f512b6)) (q (w 0x24a63f185c70b8a 0x260e2be83bd0b05 0x1e8c412806f1361 0x28f642187551022) (w 0x1d2c3c883ed0cf9 0xdac252467d900a 0x6340fd81bf0a8a 0x2d417a826d034a)))) (q (q (q (w 0x284c233836c894b 0x19f2521c00303ee 0x3ec0af8a3d1452 0x1c940f58251094a) (w 0x4cc01583550506 0x87c010808906d6 0x1c142628107145a 0x7ec0c681bf0a8a)) (q (w 0x2d417a826d034a 0x15b452181fb064a 0xf0c1de83cb0b1e 0x6940d08349078e) (w 0x2d44c182f504da 0x16bc2a2856c894b 0x7ec233821f0446 0xe741d083b900fa))) (q (q (w 0x69430184a50af6 0xbd413687250342 0x2d449483491306 0x119e3f185c70b8a) (w 0x1182252c9350025 0x5b43a6456d81aa 0x4243c1467d8f26 0x142a494c8110f46)) (q (w 0x16442be493589be 0xc1b68a12947b 0xca42524a43874a 0x171405a8725148b) (w 0x119e23386050b8e 0x1862523c3e907b5 0x2a4bdc30512f6 0x1e7c0034a498f3e))))) (q (q (q (q (w 0x293c5248682949f 0x1eca524c79f001a 0x2084003800b001a 0x29461bf836c949f) (w 0x206a52cc5170a89 0x150252ec82306ba 0x111c2174a618a2e 0x2184248876894c7)) (q (w 0x29a621489ea94cf 0x12cc1aa89c70dad 0x271e2e788448daf 0x22a61cb83951151) (w 0x29224b6c5cd12d9 0x16442bf4a6b8422 0x29be0f78a3c94db 0x74c13c83af0f8d))) (q (q (w 0x184c30885a1040a 0xd3c20047c78b46 0x29ce1f4850c94e3 0x292253ac5490b45) (w 0x3f253bc2450496 0x15742d54a798066 0x4be02b812e94f7 0x130a53ec3fd06a5)) (q (w 0x141b74a7f8252 0x22fa540c4331472 0x2d415186050cd2 0x15cc1de84670b8e) (w 0x5de0bb8744917f 0x1e6a541c32b0f19 0xe0c44a4a8589a2 0x1e7c3844a87871a)))) (q (q (q (w 0x3b2544c5171146 0x6e40db826d0012 0x17845088a491517 0x2a3628b85c50b96) (w 0x532547c5650a81 0x1502548c77505fa 0x284452485611516 0x10142c188f30422)) (q (w 0x25a42fb4a8b8a2e 0x227c54487230202 0x17142e6879709ee 0x1e6a4b4c7a70a2e) (w 0x79c1b689691462 0x15041bf854703ca 0x1e7c52481fb036e 0x1c220f3c0590a2e))) (q (q (w 0xdb451883a5069e 0x67c0f78a57070a 0x29c056878f03ce 0x2d413282690162) (w 0x16428b879f000a 0x67c19581fa83cf 0xd3c382870892d3 0x145c02c879f074a)) (q (w 0x259e0a689668e0b 0x28a433d810705da 0x2924107820d1406 0x178c229826d12d2) (w 0xd4c476841f0b8a 0xda40998705073a 0x1e440f3868306d6 0x1640f585170f3e)))))) (q (q (q (q (q (w 0x10ba0f3c2f504a2 0x1a0a107c36d000a 0x83a17ac36b0852 0x1a0a382c353073a) (w 0xd241b481d90856 0x172c47d82f50e0a 0x1e7c2bb805903ce 0xe8c34141e78a2e)) (q (w 0x270e4e189698856 0xd2c1b283690e12 0x145c0f389830f3e 0x2b4518836c9513) (w 0x15c2549c0050162 0x1b6c2c9819f147a 0x178c549868306d6 0x15f41d1841f0b8a))) (q (q (w 0x260c544835311f6 0x2a4e28b879f03ce 0x184430984d51521 0x1734229889f0e5e) (w 0x15c1b6841b0b8a 0xe9427b8003009a 0xd4c4768a930f36 0x15f44c185851512)) (q (w 0x1e5c28b879f03ce 0x17142f18a8a83cf 0x145c1a788fb0836 0x2a260fb878c89ab) (w 0x2a2e28b81e70b06 0xdac17a84d50e11 0x13560f385170f3e 0x83e28b820f0e11)))) (q (q (q (w 0xafc3c984d111d5 0x1e3c0808759064a 0x9fc141879103f6 0x161436d826304c2) (w 0xd3c2c184050422 0x83c28b88fb1146 0x13541b680210056 0x1e9c3cf879b1516)) (q (w 0x178c36d420f83ce 0x1b6e1a7841f0b8a 0x1aa423e848503b9 0x24ac4848a1b08be) (w 0x1d141f685a10e0e 0x1c240f184030112 0xf2c1e187a30ae2 0x1b6c1a983a71432))) (q (q (w 0xdb42a38a2d0042 0x1e7c3cc81330b26 0x1e5c1aa879d0f2a 0x101410885850f4e) (w 0x12b428b81e70b06 0x15426a436d841e 0x160c107836d1312 0x1c22107c51703ce)) (q (w 0xc9c076436d8856 0x121c467878f037a 0x1d0405481010eb2 0x1734384870d0806) (w 0x2a2c341836d00fa 0xe1c1bf87990266 0xd2c1c1836506d2 0x1e7c3d381e7041e))))) (q (q (q (q (w 0x2774524407d8a2e 0x10142c182110203 0xd241c183691386 0x1f42f085df0a2e) (w 0x10142b28a6a83cf 0xd4c38285931306 0x145c3cf82f503ce 0x79e03e85e10bbe)) (q (w 0x15942a0802d1519 0x145c20282111492 0x28440fd420f80fa 0x15942a0802d036e) (w 0xdb603e85171492 0x295c01682690d05 0x1c8435c43ed8a82 0x29c0a6887f0eea))) (q (q (w 0x1e5c1aa86830162 0x2a0c136447d84a2 0x7c43c8847d000a 0x4e43d1836d041a) (w 0xeec1de83bf0f36 0x83c1c9839d0772 0x177c3cf83531306 0x145c2e5807d0bc2)) (q (w 0x184c2658966841f 0x87410d872f0c22 0x7bc2be889f0b0a 0x40428b819f07da) (w 0x232c05880a70f22 0xd941b481330d06 0x172c10783830ac6 0x145c2e685e103ce)))) (q (q (q (w 0x984233410180fa 0x83e28b81e78b8e 0x181407688a30e09 0x2d413682a30656) (w 0xa8e28b85c50b8e 0x83c151826708cd 0xbd405a868306d2 0x1e7c08085c50b8e)) (q (w 0x1712080c07d0a2e 0x160c1d1879f117e 0x1f408081f30afa 0x6f43c6420f8a2e) (w 0x83c2ef835306fe 0x285452481f31306 0x1f4080879f04c2 0xca4168420f8a2e))) (q (q (w 0x260c1a983830ac6 0x177c2f0826d1422 0x2400185170f3e 0x119c107807d0202) (w 0x1f603e8517041e 0x260c1a983651385 0x404001879f0b06 0x145c03e88fb0b96)) (q (w 0xd4a03ec1011512 0x23ca080c58f0abe 0x83e08085710692 0x9842e388fb0bc2) (w 0x7cc2028a131492 0x1e7c001805903ee 0x225428b854503be 0x6fc34141f380fa))))))) (q (q (q (q (q (q (w 0x17142e381fb016a 0x7ea133c5e112b6 0x2d41318683037e 0x83a151c5c50b8e) (w 0x292413382a30bc6 0x77c3cf82110aee 0x1f444a85170a8a 0x1344259420f83e6)) (q (w 0x224424085f485a3 0x1e6446282d10daa 0x1a0c4b484290f36 0x1c24201878d037e) (w 0xa8c3d385cd0bc6 0x15143cf81a504ce 0x1f444a85470a2e 0x83c202839303e6))) (q (q (w 0x145418a1284cf 0x29240f78449085e 0x151444a81df04ce 0x1a0a151c51700fa) (w 0xbd605a82d18dd6 0xd4c1ce89850545 0x23ec2f485630bfa 0x7cc3cf82f50b8e)) (q (w 0x29240f8820f080a 0x145c2a281df04ce 0x284a107c07d112a 0x1514168800504d2) (w 0xa8c10785ca8547 0x99c52481ef03e2 0x145c2a281df03e6 0x9b20f8c07d112a)))) (q (q (q (w 0x1e340d281bd0652 0x15c41a585e90b8e 0x1f444a854503be 0x15f44c18597034a) (w 0x26e20dec51703e2 0x1e6c20185830726 0xd4c2ef85c5083e 0x260c03e88950ac6)) (q (w 0x6f43cf851703e2 0x13402b814c837b 0x1dd452181bf0d06 0x107c3cd88c5021a) (w 0xa0c2e287910836 0x178c13082630502 0x40452488ed11f6 0x1e7c0de855f147a))) (q (q (w 0x1f444a854503be 0x16142c183931306 0x43628b81f10afa 0x404524826511f5) (w 0x15140ef879f147a 0x7c42be807d112a 0x18ca0dec10d0a2e 0xd4a0f9c34b0bbe)) (q (w 0x17140f987090ac6 0x1f444a879f016a 0x43428b81f11306 0x6942cb410d837a) (w 0x23ec1a985630bd2 0x260c0de810d0b8e 0x1f444a81f10afa 0x4d203ec79f0a2e))))) (q (q (q (q (w 0x12443ac410d80ae 0x170c05a8270837b 0x1c1c2d041f1850a 0x11b41c2866a83e7) (w 0x9241218a48841f 0x2b415589ba8493 0x1f8c20d84710b8a 0xb6c524426191f6)) (q (w 0x1f43d2426385c2 0x180c227809a80fb 0x5844e4409b8c12 0x11b41c2860882c3) (w 0x5de0b7817684cf 0x1f3a138c3eb0fdd 0x1f843fd4283864a 0x90412384a88547))) (q (q (w 0xb4605d81048557 0xa0a16dc8b505ba 0x5dc33e42838646 0xb8627c86ac82ef) (w 0x15b217ac00d0e55 0x13d4325436989fa 0xfb60f78a6c86db 0x14b217dc4ff05f5)) (q (w 0x13e4463442f89de 0xaa61a682a888fb 0xa9a210c4fd0841 0x13cc45d42a789fa) (w 0x4062938100890b 0x1c22133c49904cd 0xd0c5044487927a 0xbe629082f889ab)))) (q (q (q (w 0xb6a0fcc4f703f1 0x147c4fa42db8352 0x13d628f873e89df 0x243a27cc51d0f99) (w 0x13fc37344fd89fa 0x15962788a468a5b 0xa922b6c4f114e5 0x18d403a42a589e2)) (q (w 0x17a42e340758c42 0x8c4fe457791f6 0x192e26584c28c6b 0x13a644a851709d1) (w 0x19f629285270b55 0x1e5a354c36f08e9 0xdfc2b846ad86ba 0x1640fd46d58a82))) (q (q (w 0x156236dc57d0af6 0x260c2cb46e78df6 0x29442a246eb8afa 0x1c162ba85aa8df7) (w 0x642384c40b0b6d 0x148c003800b001a 0x1cae006818a8e43 0x1fba39fc4490bcd)) (q (w 0x173c3ff478d80de 0x1f862a485f68f9b 0x28ba45fc4250b89 0x4a426248c5884a) (w 0x1c2e1d1870a918f 0x264234bc6970c09 0x232e23884770706 0x192a2ffc5ff0b75)))))) (q (q (q (q (q (w 0x282c13a464b8806 0x12d44b68614919f 0x227c37b872f11d7 0x25ac467490f9176) (w 0x1c6e1ae871a919f 0xa7249ec89f136d 0x1644c4495b84b2 0x254c179405980aa)) (q (w 0x131425f81070806 0x34003818c85e7 0x259e2ae8a5692a7 0x25a606a80c50ecd) (w 0x53c0a4804900c5 0x42e085877a80c7 0x25a43af80c70fe1 0x25b621289a892d3))) (q (q (w 0x26de1c2838d11ed 0x23b447b8537041d 0x26244db83530666 0x26de21284c3135a) (w 0x58227fc4ff1215 0x63c238490b8212 0x270e1ce857e9377 0x272615c8167066d)) (q (w 0xbb4177804503d9 0xf2e1e5859693eb 0x27f606e80df0319 0xc16e82cf01cd) (w 0x18427240e78012 0x1802167c149028a 0x9b2504c5290a4a 0xaec499426d8012)))) (q (q (q (w 0x282e1ae83dc9267 0x20ea508c6a1096d 0x5bc3cc4a1587d2 0x290e26b8698947b) (w 0x227a48bc311122d 0x28f44d74a4792d6 0x28da4d7c96b0c32 0x135c34e43ef87de)) (q (w 0xe8c2c14a3789b6 0x27ce24689f294a3 0x6d2521c4db1485 0xad43144a578036) (w 0x7ac1294a6b857a 0x29b621585c884a7 0xea41bc820713bd 0x14342858617086e))) (q (q (w 0x1bdc472872f096a 0xbc4508867f0cf2 0xc1426881170fba 0x1052508c16f09e6) (w 0x1b0425a850b086e 0x134450887dd04ee 0x239437b84f302de 0xc1408b82f10cfe)) (q (w 0x20b40488a6d1092 0x1e6440d87bb1096 0x251220ac5b303d6 0x89c19b85ab052a) (w 0x263c4bd8685115a 0x145c427889f1246 0xc142e385110aea 0x13cc3f8885103d6))))) (q (q (q (q (w 0x186a2bac81b02de 0xbc431187dd8226 0x18c4115822f04ae 0x20b430c898f12f6) (w 0x13cc18287bb1096 0x15d440d87f102de 0x15d6470801103d6 0x10563cc81f7082a)) (q (w 0x201a470c55d0c05 0xc7c1468273082a 0x13cc4bd428d841a 0x1fc442982591036) (w 0x7ac3cc8807051a 0x13cc18288a0851b 0x2a42ba441582de 0x9cc20a82b10522))) (q (q (w 0x15d62e481f71036 0x21444a2ca151155 0x180c302856908f2 0x1ef420a82b11226) (w 0x5bc27981ef0aea 0x5c0ad45759036 0xbc43e880d1053e 0x28dc32088fd0cf2)) (q (w 0xcdc4ac848d0d0a 0x20b442a891311fe 0xc143f887bb1096 0x215640d816f09e6) (w 0x145c47ec1b7151d 0x44c03989629423 0x184c178815b040e 0x1cbc3188257052e)))) (q (q (q (w 0x18644bd898f0c92 0x20b441d8485113e 0x13cc18287bb1096 0x7ac20a82b302de) (w 0x21542f087bd0392 0x206c3f885750b9a 0x1c02242c1ef03d6 0x9644bd45758c9e)) (q (w 0x1fc4279848510a6 0x12163cc81eb1036 0x2282357c6af0c31 0x1212380c4f302de) (w 0x26ba146c807051a 0x244c3804485860a 0x20ee3cc881b060a 0x229c2bf839d1091))) (q (q (w 0x11e445a858f02de 0xee42d74855909a 0xd4c2c882370afe 0x177c2b485670f7a) (w 0x215430286090bc2 0x121415882b90ece 0x25123b3c799109a 0x1ef623c896b02de)) (q (w 0x226428983750a5d 0x9dc2ce86ef146e 0x22b44c786130c2a 0x248c0b786dd0e5e) (w 0x212c416896b113e 0x17342a383050f76 0xacc3de86050c12 0x1d9c42884850562)))))))) (q (q (q (q (q (q (q (w 0x12162d98799109e 0x184c3978133113d 0x145c2c284670b9a 0x1fc441d8485124e) (w 0x270a099c81b060a 0x105440d44858b1e 0x19844fa44158f32 0x18c44c781ff0c9e)) (q (w 0x25ac30c897b02de 0xacc18287bb1096 0x206c20a864f856e 0x1fc442982590f32) (w 0xc94403828d0266 0x246449788ea8267 0x10565218196851b 0x892330c0d10c35))) (q (q (w 0x193c380476783d6 0x94440d83050fe2 0x4ce40387990266 0x24c00a83790d25) (w 0x18541d9803d0886 0x5640ab850b0a1a 0x2394397813f027a 0x19fc33c863f0c92)) (q (w 0xc3c08484df05de 0xc94099403d89e6 0x45c26887e68127 0x8540a2413389e6) (w 0x3a605c80e8827b 0x222a09fc96b1141 0x195c31143b392d6 0x18fe08482ee8887)))) (q (q (q (w 0x193e342867912ed 0x156a049c0930fb1 0xdde298853506ee 0x32c06882bd12c5) (w 0x195e08787dc8ab7 0x32c33047bb8c46 0x1ef624685088cc3 0x65c0d585d30b71)) (q (w 0xdec2ac47dd8dda 0x81410485a50b46 0x1e664b487988ab3 0x240c26881170519) (w 0x1b3c249428d822e 0x85c2bf47f18ca2 0xfec53e483b8416 0xd641f383d6909b))) (q (q (w 0xd66355869d0736 0xf5e049832b0fb1 0xff62af83fd0b61 0xdda427c3830a85) (w 0x14c1d246ff8dfe 0x222e16682d090ab 0x1de204dc09b0b55 0x1bc42348eb8576)) (q (w 0x188431d811e9207 0x18862018368823f 0x1192138c2710e91 0xcea31dc33f0686) (w 0x134430a4913845a 0x26be1598622928b 0x270e0388073023d 0x27d610d821314f5))))) (q (q (q (q (w 0xd5c23f83e70e79 0x24f6268893c8e7b 0xb1e3b982c70ebd 0x1dce3b989870ec5) (w 0x115c4b480c90eb1 0x254e0058952930f 0x134e46a84d31355 0x235637b845b0969)) (q (w 0xbd24cec99d0b4d 0x26024d5c2450496 0x23564da88bb11aa 0x136626e84d90d39) (w 0xb2226ec11711a9 0x94436148d58cea 0x1e3c15d88a0942b 0x157430448a18f4e))) (q (q (w 0x212406a87f294db 0x18541d889e09093 0xb7439049e18c22 0x24bc1d484b694e7) (w 0x29f62678a030c5e 0xbd2541c917146d 0x45c3f442f5850a 0x2a2e03081469513)) (q (w 0x432546c58f0799 0x1392086c3cd014a 0x2ec07d4a8f88a2 0x1a0616986809523) (w 0x1b0a086c10d0295 0xf9c3de4a9384b2 0x12dc20484b48f7b 0x2a562f086048813)))) (q (q (q (w 0x12042fd4a9785ba 0xd7429a4a998576 0x2a7602086249537 0x211a3c3c8eb0f0d) (w 0x1a7a475c7ef0576 0x2a7e0058007001a 0x2a8612c840b0b79 0x86618f8219028d)) (q (w 0x1a4a48ec91d0595 0x5943be4aa3880e 0x2a9e1058952954b 0x5944eb41e383c6) (w 0x134e0b284d29553 0x2aae0b781690ec5 0x5d60b781750eb1 0x21c2433c867153d))) (q (q (w 0x12444234a9f86ba 0xfa44554aad8eca 0x1d741088404955f 0x90412688669563) (w 0x2ab41f4888c9567 0x1d62556c50b0a1a 0x1d0a0b9c16d02e6 0x5ce0b9874502d2)) (q (w 0xcf23a1c4d10549 0x90618e817d0482 0x1caa3a2c5250a7d 0x257a395c00b000e) (w 0x182c0f9495f913e 0x152435882a5113e 0x11a44cf41f387d2 0x15244ce402b8056)))))) (q (q (q (q (q (w 0x275c39c878088d3 0xe744e581c4933b 0x120c428499f869e 0x8741e544838ede) (w 0xf2e29289b6843b 0x2aca4c3c293130d 0x13ec5054247848e 0x282e2798aa8936f)) (q (w 0x276a4f9c4f113e5 0x147437349db869a 0x277e28f89de8dcf 0x134a2bac51f0ae9) (w 0x13cc3f344d389da 0xf60b2803c89e7 0x25820c9c1930ab1 0x19f404d4559830e))) (q (q (w 0xa36276828c8137 0x276a33ec4f10f79 0x13b449e43898712 0x7460b881d089db) (w 0x10223deca19133d 0x13c41ac440989ee 0x13c627d871a86b3 0x254a27bc34b14e1)) (q (w 0x1ab43d042118422 0x1ab647489b689f7 0x201a38dc21b0dd5 0xd544e947e78902) (w 0x1f1e27787c6900f 0x18fa49ec425097d 0x12044284961861e 0x1f9c40a499f90f2)))) (q (q (q (w 0x237609388dc8fcf 0x26da4e9c18d0dd5 0x5d43c949db87d2 0xcac00941759556) (w 0x2aa62e784ec94e3 0x2062555c7d704ed 0x5bc3d14ab394ba 0x2ade1828812956b)) (q (w 0x29d42d383f309e9 0x152444088830d62 0x1f044c5889f0e0e 0x220e1f488189103) (w 0x29d605c817901f5 0x2942552caa50f25 0x5e40a24a5183ee 0x5c40b787749573))) (q (q (w 0x5bc3414775954a 0x20640b78796954b 0x208c0b787a09577 0x2a9655287b2957b) (w 0xde07f803701f5 0x2a760cb80151539 0x1e9a44dc2691135 0x11143544abf82de)) (q (w 0x16f2354c4330696 0x27aa560c1870312 0xb1448946a98d52 0x97e0ff825e9227) (w 0x12fa031c18100c5 0x2cc2e541818996 0x11343354ac38162 0x49c0918aa4958b))))) (q (q (q (q (w 0x2b2647684e4958f 0x142439d83a909f1 0x1b7449785db0bb2 0x227c50188a512be) (w 0x5bc4104acb89a2 0x103c5514acd8f3e 0x19ec182828c9547 0x9a421485ca959f)) (q (w 0xd3c1de81c495a3 0x149429385a8877b 0x27be07189ee8a4b 0x16221c2c38506dd) (w 0xe8c25f45898e8a 0x1e664c387988e8b 0x66e0c8819b13a5 0x21c046821500c9))) (q (q (w 0x19be2ae866e80cb 0x1fa205fc0a9017d 0x1faa316c7fb0c5a 0x25ac45047738ee6) (w 0x9c01184749143 0x25ac08b84b4930f 0x1e4c18288a093a7 0x1e6c0b7881c9143)) (q (w 0x1e6c0b1878095a7 0x25ac50a890e8f03 0x27240628888921f 0x25ac4c7488992d6) (w 0xd241a584e4931f 0x28562f0813a9393 0x26d438089191439 0x2b2250ec96b1406)))) (q (q (q (w 0x1bd637a8517078e 0x22864b58a711141 0xf8c1f387db05f1 0x18bc3478919087e) (w 0x186450184ed114e 0x16445244ac992d6 0x2b562d885af0ad2 0x1e5c45085eb1591)) (q (w 0xc142d984cb0f2a 0x2b2608b890e9143 0x228618284cb1142 0xd8410381cb12c5) (w 0x144429783350a62 0x14240ec85ed0be2 0x16142b783e10782 0x46c08c85db0c2e))) (q (q (w 0x1a3c48c88e51316 0x22ec3e0890f09da 0x132c3d386191406 0x1e243ca879d060a) (w 0x46e4b587a10f3e 0x8fc53b85c10659 0x15fc42a822492c7 0x14c41e081ef035a)) (q (w 0x151c28885af1492 0x269c233858505ba 0x173430b86050c02 0x1f0427689191316) (w 0x1e84265832b1406 0x2b520f7c96b0dea 0x111c2e084e50782 0x258c0f7866b065a))))))) (q (q (q (q (q (q (w 0x272417481750236 0x2aec0bb83050dea 0x132c1828ac91142 0xfac33682fa8237) (w 0x100c33541ef92d6 0x132c501892f13a6 0x25ac16ec6f51392 0x1a5a08dc11b0f26)) (q (w 0x1c0448c82fb8562 0x1e2a2e0c96b1406 0x1704430466d8782 0x20745698305143a) (w 0x46e265811b0f36 0x170608b86a113a5 0x90c12482631529 0xf041e3856e8493))) (q (q (w 0x1394223866a84c7 0x98e4e482630d2f 0x1a5a350c79f0dea 0x272435082490cda) (w 0x25ac16e86f50236 0x140568a048493 0x1a5e126866c85bb 0x92437a885904c5)) (q (w 0x1d4c2c28a5484c7 0xf8c1f383eb06c6 0x20bc31789b507c2 0x25ac501891910ae) (w 0x1a5c54786048d43 0x5b43b4875305c6 0x98c2f586a102d2 0x46c124879b107a)))) (q (q (q (w 0xb5208dc5b30996 0xb7439242498ad2 0x11442e486d90c0a 0x19f427a4263888e) (w 0x6c60d8893885ab 0x1e5c3ca878905a9 0x23343c942d5822e 0x185408b87a305aa)) (q (w 0x1864347890f0c2e 0x22ec4728a031232 0x18342aa42d592d6 0x19f44f4848909de) (w 0x208c2a483e9054a 0x1ed440c8817104a 0x1c8c16a83050612 0x22ec44f88e50e0e))) (q (q (w 0x1b7c2b642d592d6 0x20a43d38acf02de 0x1bd416a884710f2 0xa7a16ac11b0996) (w 0x6c216ec2bd035e 0x19f424487ab06c2 0x1e5c3c4878f03e6 0x4643d1879d0f42)) (q (w 0x100c4e984b50966 0xb5426583230cd6 0x2394501892f1392 0x1bd43e0898b1176) (w 0x1e9a0d8c96b0236 0x6c4335840313a6 0x27242658a03125e 0x17da0d8c96b0dea))))) (q (q (q (q (w 0x13d4277861504f2 0x194c28985310396 0x19f42d38489123e 0xf941f481f313d2) (w 0x239438387231316 0x22ec44f87c11232 0x20bc2d984cb1406 0x152441e87bf10ae)) (q (w 0x46c42e86f510b6 0x6c64b581b110c2 0xc1427685cd1331 0x100c4e987930f3e) (w 0x272433589c90996 0x46c37a8a03125e 0x1c9a0e5c96b0362 0x28244cc42d5815a))) (q (q (w 0xb8c45c866a85c7 0x98c1a983c70776 0x46c17486f51392 0x72e0d881cb1412) (w 0x2b4c1b0c96b0c5d 0x217441e83e90996 0x272a0e5c11b0396 0x46c171866b0b7e)) (q (w 0x1bd413184e50776 0xba40d881cb1392 0x2b3c0b78a008237 0x28020d8c8290f4e) (w 0x20643cb8abb159e 0x14d20e5c96b0996 0x25ac0d84263852a 0x209456787a28363)))) (q (q (q (w 0x229c55e81f31406 0x72c4b581b10ade 0xf041a884790996 0x2b4c4da41b1878e) (w 0x272423c84cb0362 0x1bd408d844d09ca 0x5d44da41b192d6 0x11e426581b1093a)) (q (w 0x21720d8c96b0236 0x210a0e5c83d07d2 0xcf4113824d1102 0x1d4456582b1057a) (w 0x243c0b682fd061a 0x45c3dc882b136a 0x1e5c42087ef12d6 0x156c0ae42e3908e))) (q (q (w 0xc341cb83d11596 0x45c14682e10612 0x1f1441a88710ff6 0xa943d1887910ca) (w 0x280c497867b05c6 0x22ec47285090c92 0xa9442e428d92d6 0x5ec2b7828d107a)) (q (w 0xa3623c84ab0646 0x132c34b81731369 0x26d20b9c96b08f2 0x25ac3b2879702d2) (w 0xb8e0b487a285c3 0x25ac4da82a50ede 0x11e424e82e102e6 0xf1c37a828d0996)))))) (q (q (q (q (q (w 0x272427283510782 0x132c08d844d09ce 0xd9c4d0411b8362 0x273405685ca82e7) (w 0x19c40ab41b188e2 0x8fc1fe428d92d6 0x2e406e80fc85c3 0x1e5c1f487a285d3)) (q (w 0xd4616186228613 0x1e0a1cbc0771549 0x22f441243e582e2 0x25ac1f5869a87fb) (w 0x11d420186d68957 0x1e42259c96b08e2 0x1512273c80102de 0x12aa277c36b037e))) (q (q (w 0x111c56244ab82da 0xf1c1dd89208a63 0x19b42b688108aab 0x15fc3c8821f02de) (w 0x4c1dd83c70996 0x1b744b58801100a 0x14c4272811b113e 0x46e4b589c90dea)) (q (w 0x139408d85550949 0x46e4e486f50a62 0x4e4b583250025 0x25ac538411b8236) (w 0x156e23c82a48aab 0x2a022dfc96b0d8d 0x183608d866b0a62 0x55a317c9c7108d)))) (q (q (q (w 0x25ac0ad415792d6 0x117e4b5845e82b7 0x142a287c96b0a1d 0x25ac0ac450b92d6) (w 0x5764b5815c82b3 0x12d225bc96b096d 0x25ac28644b592d6 0x14264b585088a1b)) (q (w 0x1192231c96b08c5 0x25ac230446592d6 0x12e64b584b888c3 0xf721edc96b07b5) (w 0x25ac1ec43dd92d6 0xf7e4b583de87b3 0x26d2329c96b1285 0x25ac47c466d92d6))) (q (q (w 0x1a5e4b589b08ce3 0x275a34dc96b1365 0x25ac51046a192d6 0x1b5e4b58a228d8f) (w 0x186236cc96b1149 0x25ac3e0461992d6 0x1c964b58a028deb 0x248a393c96b1175)) (q (w 0x25ac50d475192d6 0x196e4b5865a8ed3 0x73a3c5c96b1451 0x25ac4c041cf92d6) (w 0xa664b582988f3f 0x72352c96b0d49 0x25ac455401d92d6 0x21564b5897a8f83))))) (q (q (q (q (w 0x1ac242cc96b13cd 0x25ac0b046b192d6 0x22064b58a0c82c3 0x242a361c96b0d85) (w 0x25ac499489f92d6 0x13764b584dc9143 0x29f20e8c96b03a1 0x25ac35748a592d6)) (q (w 0x18ee4b5863a8d5f 0x2a4a455c96b1559 0x25ac0f948b992d6 0x22ee4b5899c83e7) (w 0x257a45ec96b1269 0x25ac50348cd92d6 0x154e4b5855291f3 0x167a485c96b155d))) (q (q (w 0x25ac234459f92d6 0x243e4b589fe88d3 0x118a478c96b11e1 0x1e643c749218d96) (w 0x241c232479992d2 0x190c49784b49247 0x55c39c810a9267 0x24d6037815a8217)) (q (w 0x1432403c80707b9 0xa2c39f4939913a 0x51a4a1c13b14da 0x123c34e495f80ba) (w 0xd541ee49638916 0xabc19381f092d7 0x133c28641f18c0a 0xee41ff42af87c6)))) (q (q (q (w 0x2606084815892f7 0x1a4a4ccc16f0f49 0x25a349c439013e 0x25e0dc856105a6) (w 0x27120dcc92d0a19 0x29ea496c139042e 0x75c373499d8b22 0x3bc04a815683af)) (q (w 0x291c36e40958186 0x3be24085090187 0x1b9e3f28325104d 0x5744d0c6490e4d) (w 0x26664cc86e6934f 0x26c607e8885011d 0x1c924d9c3c30afd 0x3e404749b59232))) (q (q (w 0xf7a4e3c061028e 0x102c2df49119222 0x279e491815c93af 0x5624ffc40b0971) (w 0x1dca500c6b9116e 0x96415042c7858e 0x10b6540842c8ee7 0x164a500ca0107b5)) (q (w 0xa40744a038aba 0x236c0f481050206 0x92412582e50062 0x291c4a640e98ad2) (w 0xbc647a82f08493 0x20224a6c40b08c9 0x762085c8bb0216 0x143245dc57b0772))))))))) (q (q (q (q (q (q (q (q (w 0x59c4444a058996 0x164c1c0853e82cf 0x22264a487508b27 0x2322475c8eb1031) (w 0x23263a882491292 0x1c92503c6cb08c9 0xf542324a0d944e 0x23250dc4b902ba)) (q (w 0x24a510c079005e 0x28f440d83210646 0x289e268850a9447 0x23a510ca210949) (w 0x51a514c06107f6 0x14dc3004a3d8172 0x29561f4850e8c03 0x1c9a4f2c1d513c9))) (q (q (w 0xaec09f4a718d6e 0x29f61f087c094ef 0x130a540c4790f81 0x1d4217bc5c305ee) (w 0xca43ec45c3915a 0x26d430b40938126 0x22b6460881c8fb3 0x1892457c8af1045)) (q (w 0x21fc2b2803f0032 0x11ec23f869c9183 0x137e26f8360951f 0xd74490c9210e4d) (w 0x1f6618287d89527 0xd4254ac5cf1101 0xce419b8229045a 0xfc41fa891e86a3)))) (q (q (q (w 0x12fc09784c287e3 0x58e0b1872c825f 0x1a7a1fac3930b05 0x2072071c0e301ca) (w 0xaec40040e58f02 0x394456469f902a 0x3543f540e59012 0x217408b88108e5b)) (q (w 0xed61da85748f03 0x1e2a456c9f10c31 0x23d44b049f184b2 0x256c48086d092c3) (w 0x119421b84169203 0xe741194aad88c6 0x45c3c2885f155f 0xae40b381d1020e))) (q (q (w 0x127424c86690ee2 0x1ff43d2847910d6 0xc9441383050656 0x271443b47718fca) (w 0x89c28783e107d2 0x291c34286dd12de 0x214c06a8a9310e6 0xcac41387fd0ee2)) (q (w 0x26643d287e5064a 0x11042ee477188f2 0x1cbc18287d90c26 0x2adc1d94441948e) (w 0x23040cb47859332 0x1f2443488370566 0x188c33086c6904f 0x209c19b82ff05d6))))) (q (q (q (q (w 0x44c08784c50726 0x1f244348837020e 0x291c34287a51332 0x65a413c7270d6e) (w 0x156431282ef05fe 0x56406580d100e2 0x186431888b70f3e 0x209c265856c90a7)) (q (w 0x2114429811710be 0x21a441b8a470dba 0x1ff43d289990f92 0x8bc11587e50656) (w 0x5623c2c8130f0a 0xacc15b83010f76 0x9241d988b701a2 0x188a3d2c6190ca6))) (q (q (w 0x55433082ef05fe 0x1b1c32b89ae8f77 0x18c42ac87bb0f3e 0x81c1da45598c32) (w 0x18142e686130c2a 0xacc15d887b0ee2 0x25bc36882b103a6 0x26643e486850e5e)) (q (w 0xcac3fe8a47060a 0x15623b8c4a5108a 0xc0415b807100e6 0x1a1419c833b0f4a) (w 0x1e143b847a5948e 0x153a373c6e71026 0x2ac32a454f8772 0x1dc64b584748cab)))) (q (q (q (w 0x5ca3c2c17914f1 0xe3c4c841738692 0xa9a3ddc0fb01fe 0x11823e4c0d51246) (w 0x192c23045ff8bfe 0x192e37a89050cda 0x26ca3fec35d1299 0x112421948138772)) (q (w 0x25ea224c54d0c0a 0x2140bb438b8716 0x7d42be454d82be 0x11f64d0847c83eb) (w 0x1372413c5171585 0x258435044dd89a2 0x21160838146906f 0x16c2429c4810a15))) (q (q (w 0x149c108485f847e 0x21ae07581748423 0x25a439c00513dd 0xf1c1de40978496) (w 0xef6292856e8497 0x7ba292ca091249 0xd2c29841ef82da 0x21de0c28a528a63)) (q (w 0x3a243dc51d13c9 0xd0c34940e982f2 0x23060bc89c68d27 0x24ea491c3431545) (w 0x1a1419c49259412 0x5ca49dc15b0c82 0x12744624173869a 0x26e2ae809a869b)))))) (q (q (q (q (q (w 0x16ba345c68b0f1d 0xb542e445958b2a 0x12d620184b485ab 0x22ec2d781e30b51) (w 0x53a0f1c9830b1e 0x12609a81310092 0x2012098c2190291 0x8663cb883d022e)) (q (w 0x172a0fdc26d03f5 0x4d2136c42904d6 0x2a141b04135809e 0x5b41f58360929b) (w 0x57c0a5877492c3 0x25ee55f882892d7 0x1fa24c8c68b0f4d 0xaec43c469f8d3e))) (q (q (w 0x22aa4ccc7fb104a 0x113c2f440c38186 0x26be15982769157 0xba24d9c2bb0da1) (w 0x1bc23e49c7912e 0x207440c874d1002 0x27be11883b293cb 0x2da504c9e50f25)) (q (w 0xc543bd40b781ba 0x1240a44315860a 0x294e268883c8093 0x1ea253cc35d08bd) (w 0x8442c147a9860a 0x8ec0f442118af6 0x2a7c4214aa3836e 0x96e45a825a953f)))) (q (q (q (w 0x1b2622688850d91 0x11c2441c8831049 0xfa44084ab7893a 0x79e2f081e6957f) (w 0x63c05581910b95 0x28bc1d184710986 0x28da2f0c93d084a 0x2b16285850f07ce)) (q (w 0x185c3ed82070c45 0x2b2619c833703a6 0x114565c1ff10ed 0x117a567c2ef05da) (w 0x1b2449b4ad586aa 0x14ec0f84ad78aba 0x38416b847508e2 0x1d4447483de83e3))) (q (q (w 0x40c14480fc8a77 0x24ce49981568513 0x1fca56cc0530799 0x11fc26c4a899512) (w 0x46a26cc50d1132 0x145344adb9312 0xaa62d982a894d3 0x2b7653d83c31389)) (q (w 0xdfa56fc49708e1 0x145c1b28a87130a 0x23ec3f189ba930b 0x28640f147e38836) (w 0x26ee24087c083c7 0xfac03786ad0c8d 0xca440046ad926a 0x186445b873915c3))))) (q (q (q (q (w 0x1d8c3f580c510d6 0x5c01f811e8e73 0x55c04a829f12b6 0x22dc31c86730e6a) (w 0x173c45e85f90e52 0x21ac24887b5102e 0x256c5704095818a 0x25208fc0c50ce6)) (q (w 0x20a439c811f0dd2 0x12943b182c70fd6 0x37406f87b2812b 0x17e652e853a823f) (w 0x279435683270e59 0x1e440c874d02da 0x2964411881b094a 0x18e63c98025004e))) (q (q (w 0x2064353811715c1 0x20743c980790e9a 0x18e4011847508f2 0x16fa011c4a5004e) (w 0x109431a463989a2 0x1ab64d081588c6b 0x29e2394c79300ce 0x1aac547839b1222)) (q (w 0xf8c53889b68e5b 0x20043e881130e5a 0x207c3e487eb064e 0x142a396c7b5102e) (w 0x22dc36e815b08b6 0x132c1ef86b91256 0x100c26484c30726 0x19c39481070e5a)))) (q (q (q (w 0x206c25687930022 0x18d455988191046 0x940138a590046 0x9636587268047) (w 0x129222dc3930bf1 0x8c0bb863580f2 0x13c09187b28047 0x206403385f88d73)) (q (w 0x8c35c84c90726 0x141c27e8a8e8bf3 0x1b2c4db8a7907c6 0x186439388b70d6e) (w 0x205c40f80671032 0x1ecc01d87930f6a 0x8c2fc84030856 0x26da2fcc52b08ae))) (q (q (w 0x191c1cd88e90752 0x1dd4084898109fe 0x33406986270d56 0x1ed440b810913ce) (w 0xe6e3be8793095a 0xc9c3f587750f91 0x2064559839b1002 0xec02984c90806)) (q (w 0x14ac22b879300ce 0x116c40c43278bf2 0xc9c3d9842b0992 0x14ac22b802300ce) (w 0x20044d08980864f 0x1df43c980670eea 0xc9c02787b30256 0x22b2193c0230bf2))))))) (q (q (q (q (q (q (w 0x1bec12880d5035a 0x10ac44d85cb0fd6 0x208c28b89730f66 0x1e4c0118457064e) (w 0x2b4413896c864f 0x145c4b989f70f66 0xc9c40d80231042 0x47c0ba86528737)) (q (w 0x25b44c480c100a6 0x206c3c9882100ce 0x2ac4f1445b864e 0x8c22d804f0f66) (w 0xe6c193881b084a 0x228c54383528047 0xc9e26880ee809f 0x212a1cdc8890b4d))) (q (q (w 0x146c42b88690e12 0xb34548445b8a42 0xd842ce87d8859b 0x17c427644ff931e) (w 0x1f1a2cec13f0cda 0x17ce16182c50be6 0x15f2209c1ab0825 0x1c8451a45f98e36)) (q (w 0xb5430246478e56 0xb5620d85df08e2 0xeae2b483ab0c11 0xd2c24a841b0cd5) (w 0x1806300846c8ad3 0x1ae618d831d0019 0x6c623685370361 0x172429b80ad08ed)))) (q (q (q (w 0x14dc13645c58b8a 0x17142fe846d0362 0x9dc38f84408363 0x55c03586568883) (w 0xca4373406b82b6 0x132c0dc83da8b8b 0x6e626484c30726 0xe4c36e8a05097d)) (q (w 0x41c0ac8a010c82 0x17143f241b98372 0x17161f484de8993 0x103620680cd1435) (w 0x1b9e496855d0b25 0x1eda384c91714ed 0x8141bc848904fa 0x224419b88cd0bee))) (q (q (w 0x1c6e52386850dea 0x1e7c09f82eb0d8d 0x1b063608aac85d7 0x1f4a38fc5ef027d) (w 0xc7a394c3230656 0x5ac4c7472d93ea 0xbec368416b8462 0x201c49a42fb860a)) (q (w 0x28644a5473580de 0x12bc50647398a2e 0x173c12c88cf1172 0x1ede52c84c8895f) (w 0x11fc28388a910f9 0x1adc1ae8a9308ca 0x12da3e3c7270d96 0x247a3e9c87d0a0a))))) (q (q (q (q (w 0x14223f2c4cd099e 0xd4a267c4cf07c6 0x1f6216ac66905aa 0x27dc26448078b0a) (w 0x208602785e09037 0x1d5a3c6c78d0e91 0x3243fd484b9206 0x1be41bb40c98ede)) (q (w 0xbd629482f486ef 0x1b6a294c5cb0991 0x1b6a2e5c3210a2e 0x158c42746f98642) (w 0x21a653484c8909f 0x20941fe83e50765 0x1cbc2da486b9022 0x16d652386c30b7e))) (q (q (w 0x228e4968a150c8d 0xbba456c2070ae9 0x103245ec117060a 0x22bc412440d8222) (w 0x240e4ea83da915f 0x74c12c82b3159d 0xfac49c89349223 0x16e03b805a922f)) (q (w 0x79a493c9270991 0x6f43d349398a2e 0x109621284c8837b 0x1322132c2650991) (w 0x171c26445e38bc6 0x17262e484c88b8f 0x179a28bc5170991 0x16cc21945e78b66)))) (q (q (q (w 0x106e20d84c88867 0x132220fc41f0991 0x16cc21844238846 0x10ae21584c88863) (w 0x9ba214c4290991 0x177c264426f8b66 0x9ae13584c88bbf 0x1322134c2690991)) (q (w 0x16cc28c49739312 0x26262d9899a8a33 0x13224cdc9a50991 0x29042644487890e) (w 0x26962d98a389343 0x13224dbca3b0991 0x23b42644895912a 0x23ee47d84c891db))) (q (q (w 0x132249bc5b3126d 0x16cc4c94405880a 0x23de47b84c89327 0xe220e2c5b30389) (w 0x18cc26443898b66 0x140628084c88c67 0x13224eaca0f0991 0x119c26449e393f2)) (q (w 0x23ce47984c888cf 0x1322492c5b31249 0x16cc292494f929e 0x252e4a584c88a4b) (w 0x13222bbc5770991 0x231426444e989d2 0x22fe45f84c8918b 0x1322130c2610991)))))) (q (q (q (q (q (w 0x16426449cd939a 0xf2e1e584c880b3 0x1b924b6c96d0991 0x1d7426446e58b66) (w 0x279650884c88ebb 0x13224f3cab10991 0x16cc3de49bd937a 0x27d656884c88f7b)) (q (w 0x92a44dc89b0991 0x16cc354424b8b66 0x27de56184c88d53 0x132208dc11b0991) (w 0x2854264493d927a 0x18be2d9862e93f3 0x10b24a1c5b31285 0x16cc39f442d8b66))) (q (q (w 0x280653084c88e7f 0x112217bc2f70991 0xd3426444498b66 0xe461c884c8869b) (w 0x13222f0c5e10991 0x79c2644a0595b6 0x237646e84c883cf 0x1322136c26d0991)) (q (w 0x16cc56b4985930a 0x209e41384c8941f 0x1322027c04f0991 0x16cc22d40238046) (w 0x16ce3f184c888b7 0x1322387c70f0991 0x6c426445698ad2 0x1ce639c84c88363)))) (q (q (q (w 0x132216ac2d50991 0x172c26447e39042 0x208645184c88b97 0x1322451ca970991) (w 0xff440844c99272 0x24e60f888da87fb 0x2a15cc2b9027d 0x201211ac239046a)) (q (w 0x1b1a11cc8111216 0x1cc0ae4a1184b2 0x239433e8408942b 0x1e3a33ec7270dee) (w 0x132c3364a1b82ca 0x28ee48587ee9473 0x6ee1b581bb0a85 0x29063f7890b0ff5))) (q (q (w 0x29661a7839d0389 0x71252ec3210fd5 0x23e20e2c4bf088a 0x23e63bc84791436) (w 0xc8450dc2c70d35 0x2a421886690ffe 0x1fdc0a58149077e 0x111447c812908f2)) (q (w 0x11e450d87fe8153 0x24c4b4864a9437 0x286c1df866892d3 0xc5c18c80bf028e) (w 0x231c53f84450152 0x28e447c81290fee 0x11e43af816912d2 0x2aba054c8f90252))))) (q (q (q (q (w 0x4a43fb88970936 0x1a6a05fc0a911f2 0xe3c07d83178562 0x111421884a30172) (w 0x192c26580c114fe 0x23e409484790cda 0x297218cc7ff0126 0x2fc054831902de)) (q (w 0x10c41df8a3c8633 0x127c4d684e30466 0x2fc18c88b50942 0x23e43fb81290152) (w 0x1fac0b788a68153 0x1fcc3c784790642 0xc6607c8086817f 0x2a63c780a9017d))) (q (q (w 0x290205fc2830fd5 0x173c2fa428388f2 0x291c23c87230ffe 0xc0449882488643) (w 0x174c38f85ef0d3a 0x1fd420a438f8ba2 0xce21dfc7ed0f5a 0xa0c1df830112fe)) (q (w 0xe3c36c82c3058a 0xebc190854706f6 0x5bc44c866d07c2 0x291c34286dd017e) (w 0x1fb43d687f50ffe 0x2a43f4878f08f2 0x2fe3a380be8153 0x17a2109c213063d)))) (q (q (q (w 0x1722141c5c908a2 0xb1c368432184a2 0x4fa1c7c0bf0fd6 0x1fa405f83bf860a) (w 0x190449587348863 0x12862688360888b 0x17da251c1071171 0x8dc4b345d18b9a)) (q (w 0x4fa2e9c19f14f6 0x20643bf88050606 0x17be472850c8bd3 0xaec2fb8893066d) (w 0x162e2c586168e3f 0xa6e14e8a570535 0x25b22b5c56b0b61 0x275440d89f7015a))) (q (q (w 0x206c17b88be8e8f 0x1eba17bc7f70e8e 0x26b433488c50e16 0x1d1c40d826b084a) (w 0xaac0bf426b8fee 0x843c680870112 0x564060806708ee 0x19043c780bf02ae)) (q (w 0xd3423c850b0dba 0x253c1e083c9118a 0x41c094812d09d6 0x109405f848704d6) (w 0x132c3fb874713c6 0x1fea010c2f711da 0x223c1f083e90ade 0x1fbc1ce85730cd2)))))))) (q (q (q (q (q (q (q (w 0x11dc1aa836706d6 0x8421287f7017e 0x231423c893d0726 0x2fc3cf878e8113) (w 0x130c08380890182 0x113c52f4089884a 0x11dc38785c90706 0x2243d780ab0162)) (q (w 0x1fdc49e84c300ae 0x17341904089884a 0x1fa4187855305de 0xca43e74129817e) (w 0x28140838129025b 0x109451f83330ef2 0x295437486310996 0x11e43f787f70112))) (q (q (w 0x2fc061426b817e 0x9ac24d84990996 0x1de2061c7fb0112 0x30446584e30252) (w 0x1094083878f02ae 0x142c3748631116e 0x132c23c80bf0fee 0x29341c741298112)) (q (w 0x1e3c26584ab0e92 0x26b41c98669112e 0x1fa409483cb12e6 0x1ba43478885084a) (w 0x11e405f87f70a16 0x30c3f780890996 0x24643bb40c3825a 0x15fc35085850c86)))) (q (q (q (w 0x1643f4878f0ef2 0x2ac3d7870b11ba 0x22426580bf097a 0x30c38780c1118a) (w 0x122c4f04129884a 0x1cbc286850b0ada 0x1fd4096ca470dba 0x22426580bf0fda)) (q (w 0x145c1b783710fde 0x64406e875f11ee 0x63c2e485cd0042 0x1c3c09489730746) (w 0x8621280c3118a 0xd8435b82990d49 0x1f0423d847f0e4e 0x12b405f87ed0fea))) (q (q (w 0x2261f480210126 0x1b9c53681db0951 0x562061c9f9146a 0x1af403881cf120e) (w 0x1a7448f87d10c4e 0x135c094c0cd01a6 0x214c4f9850f075e 0x2fc3f687ad0fea)) (q (w 0x73e0108093095a 0x121c2a3834b09d1 0x100c4de85cd0bea 0x1b84484889108be) (w 0x1ffc48a81cf0dba 0x1fdc28b87390186 0x4a2061c0210126 0x24544dd89f307c6))))) (q (q (q (q (w 0x1fb43d687f50ffe 0x8404984ad017e 0x251a094c72711ca 0xe442ef81cf8a22) (w 0x10d420f8129093e 0x1bd44c580210f32 0xfec3c683dc84d7 0x14bc2a385a907c2)) (q (w 0xaae50c858f0a22 0x4a4429843914f1 0x24c05f87ff122a 0x1c9c47286cb0042) (w 0xbde15886d08253 0x2fc12d86090fd6 0x4a42b387f7116a 0x262c13582ab06a6))) (q (q (w 0x186437a86b70d1e 0x1fe43cc87f70e4e 0x8404487fb0186 0x2fc48540898fd2) (w 0x84049845d0ff6 0x29bc50940c38112 0x26f44e682f5000a 0x157c1a9841f11f6)) (q (w 0x22540ef80c31432 0xd743fc85170f6e 0x24c3fb808906aa 0x272436440898042) (w 0x4a637e897c8187 0x77e23c80bf14f9 0x96e3fc87991525 0x1faa135c4790126)))) (q (q (q (w 0x89c12682b10492 0x113c13589c511c2 0x22d433481df06a6 0x1d241f487fb0fee) (w 0x2fc3e087ef07d6 0xb843e741df88f2 0x1fec3a481df04b6 0x1f043f783e907d6)) (q (w 0x19a40498479017e 0x4a20efc7f7116a 0x1fb43fa8a430f9a 0x5f413841298ffe) (w 0x1fdc44b80a91436 0x11e43e081df11f2 0x77c054424d817e 0x2a40bc82708153))) (q (q (w 0x1f0447c824d094e 0x2a60ef8479017e 0x77e23c80bf1475 0x1d24030839d1519) (w 0x77c3fd87ef07d6 0x1f043f984cb07c2 0x2fc23c88a70cda 0x2b72054c0a911f2)) (q (w 0xa0413741df847e 0x96e05f8a40849b 0x1c5a135c47f0f55 0xa2c32342718bde) (w 0x8ec11b8a6d0276 0xaae15d8336846f 0xbd630c868f0669 0xc3e501866f0551)))))) (q (q (q (q (q (w 0x2832190c3151319 0x102c45c89d70c1e 0x239c429433584b2 0x15442fb43838556) (w 0x149c29181f4871f 0xe46158886e83eb 0xf2615d84810b3d 0x2b3436882ab0721)) (q (w 0x293c18285550fee 0x69c4068a470d0a 0x12940fa81a90346 0x148c19286f88347) (w 0x68e0d181a70a4e 0x1360268057028d 0x257a02bca070e4d 0x26ec41441a782f2))) (q (q (w 0xc8418a88008353 0x57c026877483eb 0x1fcc09987e8809b 0x46a18ac78f017e) (w 0x145c2bb43218866 0x78e0d181e28723 0xd4a121c2430b29 0x68c45943538346)) (q (w 0x10e60d1889687f7 0x2762227c1a308dd 0x68c4d0446f8346 0x360d1800c890f) (w 0x1a005c1a30015 0x68c49b40078346 0x129e0d18668893f 0x28fa254c1a31109)))) (q (q (q (w 0x68c45a44ab8346 0x148e0d18632897b 0x265a293c1a31351 0x68c51845518346) (w 0x15be0d1894a8aa7 0x232a199c1a30665 0x68c4b645778346 0x167e0d189528b2b)) (q (w 0x26aa119c1a30465 0x68c42645a98346 0x183e0d189b08bdf 0x1eea319c1a3154d) (w 0x68c39546698346 0x1b260d186c88d7b 0x13a37cc1a3141d 0x68c323404f8346))) (q (q (w 0x1ae60d186b88c8f 0xb52385c1a30fc5 0x68c41042d58346 0x1cae0d187388e2f) (w 0x271a11ac1a30469 0x68c3a347398346 0x30e0d180c28e8f 0x105a0d1c1a3046d)) (q (w 0x15c21b809f127e 0xfc039835d1526 0x118a04fc6530f3e 0x12dc45483cf01ae) (w 0x1b2c28283e70b7e 0xf7211bc7270dee 0x48c0a443cf9206 0x7ac2e043dd8956))))) (q (q (q (q (w 0x20bc182898309a2 0x9843a3881706a6 0xd0c28b89b7064a 0x205a130c3291006) (w 0x24444b74417864a 0x205c21bc3050da2 0x1c643478631064a 0xd1413082590b7a)) (q (w 0x200c14983431062 0x5bc20b42618652 0xd0c1a28974882f 0x271441c45c19006) (w 0x266c40b85ef1366 0x20bc2e08517064a 0x41c194880308e6 0x1c4c3a78515047e))) (q (q (w 0x1b14037868f116e 0x35431d87c90d9a 0xcfc20b8261105a 0x9863ea882b0686) (w 0x22fc1a984510e15 0xd0e28b89b71432 0x1d3a130c2610f29 0x21f403783e110be)) (q (w 0x1d44474882b07be 0x151c3ca8341067e 0xf7c2e1852e87bf 0x9844198345067e) (w 0xd162a385d084c3 0x1d1a130c2610fa9 0x1adc43f43df8a2e 0x98441a8341067e)))) (q (q (q (w 0x1d1a130c7271056 0xbea19fc5170652 0xc0c31f42fb88f2 0x1fb419587d48683) (w 0x11bc261426184c2 0x15c42744417873a 0x1b02239c597033e 0x4540ac45718c4e)) (q (w 0x221c19b411580e2 0x157c2a1433782ae 0xdac388874108de 0x14c4261446f945e) (w 0x10641a9455f8832 0x1960bf80648b83 0x15da0bfc17306a5 0x55a272c4e5088e))) (q (q (w 0xd142e342f185e2 0x9440d685171402 0x18ac448829d053e 0xd4c0278a32853b) (w 0x15de15d88cc868b 0x1fca2e1c4d111e1 0x170c430881d0aee 0x163c12185ca8aef)) (q (w 0x57c2a781768487 0x22ec1c982430aee 0x145c291858f080a 0x119a121c8950a8e) (w 0x100c21282430bfa 0x1edc23b81c1003e 0x261423c804f112a 0x1c441b58a2d09de))))))) (q (q (q (q (q (q (w 0x121a001c5170006 0x145c00484290b66 0xd1420d8470803f 0x7dc2524243809e) (w 0xc00f818d068b 0x148e28b82431306 0x145c12183451305 0x70c0cf81fa868b)) (q (w 0x14a450082650446 0x10a413689f50362 0xc2918345031a 0x6c628b82431306) (w 0xde423d85dd13c1 0x246436e850d144e 0x98426886430c82 0x62454d87c28387))) (q (q (w 0x120428741fb8306 0x271427b89888487 0x45433087e484db 0x1f04336864907ce) (w 0x4921a2c2610e4e 0xdac3db412584c2 0x2092001c0030052 0x8f44124029956a)) (q (w 0x1e0c0b287a2847b 0x20941fe813e86f3 0x20941fe81668a47 0x26620b3c7a3064a) (w 0x14540b18851156e 0x19fc33c86490d0a 0xc9441283e50682 0x2ac08381670ede)))) (q (q (q (w 0x48c3c187a30166 0x1fec095881104b2 0x74c54e898082cf 0x21ac324825503fe) (w 0x1e7c36186af0a46 0x1e8c43287c50e4e 0xf941fe87831022 0x21e2192c261104a)) (q (w 0x6bc51582bd156e 0x104428861b0c46 0x1e7c4c0851501a2 0xc1c0b0876f06f2) (w 0x27c4324862b0616 0x96439386f50d86 0x41c43287c50122 0x20443d180b30156))) (q (q (w 0x21c409187830256 0x4ae13085550ff6 0x15c20b0c0ab10d1 0x210c54f807100e6) (w 0x35428a8645120a 0x1f14048816110a2 0x1fec3d18107095a 0x1ab4130812b0aaa)) (q (w 0x48c1bc87a3020e 0x58619581668257 0x1292095c8270255 0x4b2095c12b02c2) (w 0xd4c1b8884305c6 0x1dbc2e485cd08a2 0x21942ca80dd015a 0x4ac26184cb135a))))) (q (q (q (q (w 0x192a096c2610856 0x214409580c90906 0x1ac1f840c9825a 0x854433416184c2) (w 0x21c16d810503c2 0x1d540bc8033011a 0x24a425580b902c2 0x19241f0847b00ce)) (q (w 0xd8433686530f3e 0x132c43287c50e4e 0x3543d184bd1022 0x130c09688510f46) (w 0x586215812b135a 0x3220b3c9171085 0x246a064c7fb02c2 0x5bc3aa88250066))) (q (q (w 0x1dbc25e80b902da 0x1e8c1bc82e30956 0x130c4d680c902be 0x1722064c42b0256) (w 0x1e1408280ad0e1a 0x58601980b902fa 0x91c433805f0c1d 0x5f416c82df01ee)) (q (w 0x85645585c881ef 0xaf430a830d0ae9 0x1b6444089190762 0xa442e6872501de) (w 0x2b410a82730636 0xcc0b080f70cd2 0x21e426587c50172 0xb8c32540f782fa)))) (q (q (q (w 0x59a0b0c7a301aa 0x1dbc07b875502da 0x26b427084ab02c2 0x10ac09584c30996) (w 0x21443d180d51022 0x214a07bc12d133e 0x1e0c1bc86a1113a 0x4ac26184cb01ee)) (q (w 0x35443c88110856 0x3de09688510f46 0x20940b783050705 0x130c26587a301ee) (w 0x2144408842b0256 0x185207bc879025a 0x172418285cd136a 0x10ac1918269104a))) (q (q (w 0x1fec06480f6825b 0x132c09688108193 0x10ac064812b0986 0xf4c3e040c9948a) (w 0x194c24180f79242 0x5bc428876f018e 0x130c26581ee818f 0x1d5442187a31252)) (q (w 0x8a41168414825b 0xc1449d873d122e 0x1e8c41280d500de 0xdc0af812d02f6) (w 0x21943e280050eaa 0x1fec42188110256 0x20dc3c1406f84c2 0x20da096c15f02f2)))))) (q (q (q (q (w 0xcc1ee878306f2 0x29c128812d01f6 0x1e8c0028009031e 0x29c03787a301aa) (w 0x2d40028009031e 0x68412687fb1022 0x324137827f04e6 0x1542037c8510aaa)) (q (w 0x21e43018605071a 0x2d4128812b0dae 0x214403787fb0ede 0xcac064826f04fe) (w 0x154c43940a7894a 0x2d40028009031e 0x149c05340fb8256 0x14004818f0256))) (q (q (w 0x24a419240a7816a 0x29c142826e816b 0x1bc06340a78192 0x29c19180fb104a) (w 0x1be3d18a451086 0xf8c1ae829906c1 0x189c32e8a8f036a 0x44c03980f70c4a)) (q (w 0x1c9c35b879f0ca6 0x4c41240a784c2 0x73405380c782de 0x1bd4363862b0542) (w 0x210c43287c50122 0x324522881104b2 0x29e3d1885101aa 0x3ee50588f50681)))) (q (w 0x4b616f82d910cd 0x29e05385550ff5 0x4ac00480e30a4d 0x130a071c0a7084e) (w 0xafc43c82670956 0x227c36387830562 0x19243d1876f018a 0x5863fd82590e4e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,127008022519922),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1116972981198831736),(9,193),(14,846849518089030855946956030024),(15,9150625510281226272882),(16,986406528108871734),(17,986393881107906624),(18,343),(20,131954281152545),(21,14564253847),(26,53199119357155448965939336),(27,455612715245090992391564951686),(30,30225580726323327115976733),(36,544759510679549847462585991314),(37,6494024117452704669832),(38,8117481728719608438817),(39,127008157302898),(43,47834259308566),(44,986406527370879090),(45,61057211016662830317445259),(49,4462635250374772020399927075176592),(50,4219246335129771293613252360093832),(53,7890565457472423925014783756255249),(54,120960977182859),(55,1080984319105851504),(58,193138594659002634868287946758),(62,15503081502),(68,542273958972736937284570701847),(73,14362787926),(74,74960485185570016082788383),(75,8892371075658583056529),(77,1121528813870055600),(79,18943588250979731433760804757630607382),(82,8117414157133615882380),(83,1080984321454661744),(84,119309226369078),(90,72542633564357355266506770),(91,64987511238522682488291475),(95,12214255649),(97,1085495068377956569),(99,131948911796255),(100,1080984316958097520),(113,1080984319374286960),(114,96722109214379864847237176),(115,1121498024188764299),(116,75264524574524632911257745),(118,1017924578943811722),(119,66526628208720),(123,3247018813573319278607),(125,2398342469450127876118),(128,1085497817962438868),(133,86446239720617418101612566),(134,39216688545572550453213186462837874828),(138,10551947481160811274251),(141,121510666362994),(143,7932964726946336424000),(144,707150362641645626),(146,2028456387322359838346022978994186),(148,62478746290117686690466502209677361206),(149,1080984317495238768),(150,8855306451825036828784),(151,8117553796211801292946),(152,544751652587908354480348020884),(153,3357667741823068790806),(154,981886983751221391),(156,1121528814205984976),(157,1121530463808970968),(158,56826044448500371395133588),(159,35738154893344),(161,277328793864097631546246447120),(171,1288047087694594070),(172,1288047087694594062),(173,1288047087694561294),(174,1288046537603203086),(176,39881282253628368116488823238231457851),(177,11806208973589243486237),(181,508942495980445713),(185,118210990121095),(186,12886147105),(187,12886081569),(191,968390481808662663),(192,120410617757789),(197,91819019944070),(198,94018043199622),(199,98416425255046),(200,124804368777350),(201,111234457600773039487164461),(203,14905419600110310195234),(204,92918531571846),(205,131951194357894),(206,99515601338502),(209,9187564043225642967215),(211,66496713050082214595928203),(212,9150449799522517778464),(213,23757373539),(216,127008022642802),(217,1121530463204868153),(218,1324114368224616454),(220,66196436616743308373516302),(221,1044962121572753543),(222,136349643120670),(225,61814923152694904066310066578718621728),(226,8117553800061971415155),(227,1035927981128999046),(229,131956025802833),(231,108208048433061136637419590),(232,48382874157085),(235,297137347494716231541116469282),(236,129757540466892),(238,14647165200672710262850),(239,9187564043224904753297),(241,132506319429812),(243,136904365744242),(246,163830185680906),(248,75264229494199290384801945),(249,544997684231733327),(250,105565599793213),(252,4243215057748501389391),(253,1612415116274950179),(263,1049465171511795922),(264,124258371403944),(265,864795044787683505),(266,9150562457139878969458),(268,119859250315291),(270,16108069005),(281,986399382491603098),(282,810745251450986635),(283,16617195864489124752838068570528423962),(284,1080966171056357408),(286,8855234388731628486720),(288,869295894763380881),(289,1585333595127021600),(292,35737886392352),(293,1067473522573025395),(297,1414224295198384181),(301,131953609867318),(303,2312442299146564760276648040136722),(304,67),(305,108202661326179745518772275),(306,99517816004722),(309,16617195866965004942089304557700136966),(310,616566985905080858781762584691),(312,203965581623328),(314,1711434386572542012),(315,123616834470152191827386402),(317,1711418439962665013),(321,9150580471538388451442),(324,7969808679346279465096),(326,16926990787607296603275286),(332,1504253408134668358),(333,93702598165047054264844328),(334,127247965455200005283831830),(337,131953609809974),(338,62128581705807),(339,10551929453568162258958),(340,1121528812863561843),(341,11806461178467179749408),(343,1585317101915709472),(348,292766964819165209),(355,1116998272919207993),(358,55315034689386229911437448),(359,539805937133561809179447034001),(360,65288783476248604570755208),(362,9187446934790850691186),(366,11437526317883373985814),(368,1085494517279613073),(372,65289927079803932852248712),(373,19647221536770239666315286),(376,18136064199188913963876374),(377,544759813427198308464242081834),(378,35738154893360),(379,1441253589946687520),(380,297140974714950986839901093940),(381,940931153109351108063015690272),(388,16106790942),(391,9187564043226314358899),(394,8043618185728982695958),(395,101712946683992),(396,537328847096122236276697055372),(400,8154442783510117376146),(403,66526561099856),(409,121510599155912),(410,4243161012352003268634),(411,19647258430245742634549270),(415,8523382168581922218098),(417,1085494518487900274),(418,2028466292051599846406918072688663),(419,14794739153262386675778),(422,9187464955233519591538),(424,7870367244415686452791706793541649),(425,14228750536),(428,67797402364884203735086739887042871306),(432,6174670880),(433,63140763971218915807341201539184787522),(436,12617969311018801094687),(438,12618090910408166268950),(443,960749673774033640112840310822),(447,127008761258150),(450,128108541304966),(452,136903225057395),(453,131957033410763),(455,13872496542763081728041),(456,1117019713261944946),(459,58034896359533268515733537),(460,23576857725373137717116934),(461,62129386946608),(469,1121528812863619241),(473,35738154827808),(474,33853944758281041174921250),(475,9187514494833447813320),(478,9150670557827942711496),(479,35738087784480),(484,4464621020428722692128),(485,1049459124130234482),(487,55497297290311987246705503494408912910),(491,14362820694),(492,12322785372643846045710),(493,1504246261309063182),(494,66196068168295132548989075),(495,8523382168582190710898),(502,132504708571309),(503,202317723664461),(506,15167995979),(507,136354006221005),(509,119311240405195),(514,129757875880050),(516,57491443542417847953778846112267059206),(518,856757880895007686586643243027),(521,7505368117057444026126415715549268),(523,66499000721094423130357898),(525,118211795902578),(527,120410819158130),(528,12618090908207934595091),(529,117112149532786),(530,120410953375858),(532,118211661160562),(534,69521278381151396816289907),(535,193519885656144),(536,837769590611574838),(537,981901281160478835),(539,792376530062684656979675635744),(540,119311441690777),(544,19940732411275647949252554162543403042),(545,10884029392041627942946),(546,1022603762376443580140264611857),(548,9187460449436949430387),(551,7933045819780329840787),(556,1121523315976626377),(557,1666451723256750181),(559,1540279456911474758),(560,1540279456911474710),(561,1540279456911376406),(562,1540278906820018198),(563,1121530462801936498),(564,544997684231667760),(567,596756922371597863262438375559),(569,614090803779522634214134055026),(574,409860003831472142),(578,132505849667754),(579,1117019715409690738),(591,9187564043225978830963),(592,6107562016),(593,698121168188039223),(594,174),(595,136903762043084),(596,14832836817),(597,121510733349021),(599,4464630029826665177143),(601,534855082268526168386226962446),(602,1558361475721682970),(603,1558296054712582170),(604,1558295504352788506),(606,136903761952921),(612,136904701288562),(615,1585317102519705677),(617,3357703786014794047517),(618,282280555275775397087943393298),(620,67797767440825499851512387776335306781),(622,409875398806208543),(623,5368971293),(626,995415378846384278),(627,105565598990369),(628,1044962121505898610),(630,7785373756),(631,1040455773166362759),(632,3813882065134531181969828853543102339344777250),(633,3394561215127013769238),(634,299616854756740847033538379810),(635,14295900304),(636,2454431560583041301546289728946210),(637,126449676247070),(638,8296213655892576140887563882840074),(639,508957339790303264),(640,990912325082046578),(644,193520221225040),(645,193520221224992),(646,193520221159456),(647,193519952724000),(649,23757471843),(650,10551929453568162258970),(651,15504007282),(652,15436898419),(658,1121523865396904051),(660,124258908258418),(662,27506272499040244306853919),(664,126458670014677),(669,43435675926542),(677,129757540466889),(678,7084342435913606955041),(679,7564079388915934544008),(682,183),(683,13282160193960348811304),(684,9135121246392914320891094153031535434934031302662),(685,119304595669071),(687,1035948325248606362),(690,1504264403250921486),(692,1121522765482598514),(693,1085481872895901865),(694,1585329197416046624),(695,1040450825297166450),(708,9150666051479267909830),(709,1711418441103540269),(710,1639371844329504812),(713,1044962122311319761),(714,986406526230118514),(715,131957301805228),(718,4464526447035571208224),(719,98967590625448),(724,1085466478256726161),(730,4243165518150721036314),(735,50583642456090),(736,986406530055766216),(738,62127708831773),(745,75264524664630714949877933),(751,136905641074802),(752,990912329042026610),(753,134704470073458),(755,134704402956403),(756,7084387479602300649504),(759,132505379938449),(761,34714767388441415629828555067799001901058356617250),(764,131956563484842),(767,35063091916325800731099158),(768,75264635322574959376261330),(771,1121523315305160857),(774,8486497689285307326664),(780,432),(781,14351864145614343323654),(782,1666398390298755122),(783,14499438098204019736582),(784,12618523254323059023903),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(789,3449143),(790,4868238873580977138766269760536608),(791,136347294523470),(792,3547451),(793,98967926169768),(794,9731956871),(796,6107578394),(800,3383583),(803,9187564043223227007144),(804,3514655),(805,8080367507011749019670),(806,14499591230488700059682),(807,11843327642267988451354),(808,14499591248083033849922),(809,17594266599438),(810,120960977133715),(811,117570471193471488694116358),(813,8296332496021207130562548075782162),(815,3350823),(816,117570471175457090184601610),(818,36574249190831991095230496),(819,11437526296992653131814),(821,1035946675981140168),(822,6174736416),(823,9187564043226314383574),(824,3394597262067920928800),(825,3547447),(828,3383611),(829,3416379),(830,2454456318477427859907135211257862),(832,65288746528717261354746001),(833,80273610948638),(837,864791192133902366),(839,3547457),(840,3187015),(841,2028471242300489109506482273075206),(842,3219787),(843,19647221509735447359791118),(844,14942313105852063088706),(845,66528171720760),(846,15052993570294320398402),(847,9150449853955188408377),(849,15838961803),(850,55497297287835200326191574136708972610),(851,396360199998488593),(852,69521278376613707965841523),(855,32989308600346),(856,544999334170386520),(858,73752592536779443454320793),(859,3514703),(860,869298643206906003),(862,98967590600871),(864,1010262439420710375717817466898),(865,32989308665882),(867,30790016974870),(868,1085495068377948360),(869,3514711),(872,1441187618846343200),(873,396364600662482975),(874,9150666051479267508390),(876,66528238829624),(877,1062973769357050028),(882,134704738500723),(883,9187564043226314358957),(885,131956563345578),(888,12322934004626561294410),(889,1121530461929537689),(890,420),(891,3514715),(892,9187564043225978699891),(893,1040455773099180166),(895,1010267275345448851108805279782),(896,35738154893343),(898,1085495068780265643),(900,1012671525831125986356962279456),(903,986407080079573106),(904,1040450275608019079),(906,3449203),(907,75264524642104469267742834),(909,1349336658592734821139891561664246735689760800),(911,36574286156377732552253472),(912,124806650757288),(914,416),(915,428),(916,1499200),(917,8892371095453014081650),(918,75264524642091273853288628),(920,11437373169657520209951),(921,134704738697353),(922,6775032974612055878588697816588305),(923,118211795427475),(924,64987289796530653948436616),(925,190221619118106),(927,134704335847539),(928,116009685147786),(929,62128514596943),(930,120960977617035),(931,8338914727845095194738),(936,424),(942,127007150391410),(947,792729752825872427),(948,100957481194278136622710854),(952,100953275899617767240359950),(953,11437499272096353927190),(954,12886179873),(960,8855419042361449373723),(962,65289410557456870878118033),(963,9150404801458388541468),(965,32438948806682),(966,819734300642762767),(975,17594266632214),(978,16616952421097869300463539164922773535),(980,3984911086825068953632),(981,2028466290842674116885172300431366),(983,819735405792378934),(985,864771402066083904),(987,127006881923186),(990,1017933926671949939),(992,5906235424),(995,2089335804690251615226250368565254),(1000,123615100291544634567647238),(1001,856755455849084218238610710554),(1003,1441218405574549536),(1004,59379802447931),(1005,14020966698481915174944),(1006,67133518578307852587661242631723483170),(1007,122407096840658888262115334),(1008,13872496542763753201720),(1010,14315123812294747291714),(1011,1117010367815032890),(1016,2434136767347830231678982132613144),(1022,103367400792108542871592982),(1027,130298302439483),(1033,14027432106),(1037,1017933926738837618),(1043,127003996086386),(1053,13557440685),(1058,8117288054694178029595),(1060,8043744286519219970071),(1061,1116971880478400527),(1063,1121523315372531878),(1065,1585333595462623264),(1066,35738087735338),(1068,63779392733266),(1075,1080962878159519856),(1076,1035946121862733938),(1083,3689583026114675408906),(1085,277330306866150144393750085666),(1086,1504246261309063238),(1087,1504264403250921542),(1089,131954280898624),(1092,369),(1093,65288746582760457151651976),(1094,1117024659184681049),(1096,3449209),(1098,127558852591730),(1101,1017933924591100018),(1104,544971292731113504),(1105,1121515066619011186),(1106,50032946708506),(1107,6107627552),(1108,2028466291749516073564784185065478),(1110,33853944681719847845167138),(1111,886437612163876186140134916160),(1112,3246987262537337356310),(1115,3547423),(1116,517946946456313882),(1118,11584965141593776865311),(1120,4462667441652123926058495919726737),(1121,1040450275608043655),(1124,36574175408367542557081632),(1126,66527433523256),(1127,66528171753532),(1128,1711434386102509621),(1129,118211527385238),(1130,118479157797546218477649944),(1131,2629947),(1132,2398342472749937934367),(1133,1121523864993988761),(1134,986406526431354994),(1135,120960977551507),(1136,1121530463808970936),(1137,65289669010057027776749704),(1138,3514721),(1140,3481935),(1141,1116998272918601785),(1143,3383643),(1145,1080990917853790322),(1150,1121523315976298665),(1151,36574286084320138514333728),(1152,34759015656393339046199318),(1154,3449175),(1156,3383639),(1157,62128313196576),(1158,963870386218524806),(1159,409860003831472150),(1160,6368961371981203987926392372650033),(1161,11806461178465904492561),(1162,1117010367546597430),(1164,3416445),(1166,2434136759790973803798492227059736),(1167,14315123807345938333762),(1168,48384350666774),(1169,2332724718724998253256490438705158),(1170,75264487744112722489966707),(1171,129757875617906),(1173,3383631),(1174,1121528813870252205),(1175,3416411),(1177,27808651527870649867649046),(1178,10551893412126692392977),(1180,75264155639668449299849369),(1182,990912328974811250),(1184,132505111175335),(1185,9187564043225643245683),(1186,208914994651196),(1188,3481969),(1190,119852136398878),(1192,120410080493651),(1194,3383667),(1195,7084382987553988771984),(1196,4280058992004488953888),(1197,11437499272096421175318),(1198,3039543),(1200,50582836731921),(1201,15052993573043099418649),(1202,136347294523422),(1205,8117432186925086769185),(1207,1441187618846277664),(1208,15167873163),(1211,11585073225236054728730),(1212,5050894460773731803735194545209366),(1213,136352327729185),(1216,10551803340134145040398),(1217,15168282794),(1219,118761685377159),(1220,1121523865061326963),(1221,3449191),(1223,35738087718944),(1224,1116998272918429726),(1225,8523377665534265466995),(1226,114912589840528),(1228,9150666030035837517881),(1229,1017933926604423282),(1230,1121528813869990061),(1231,1117024663345430617),(1233,129757540073547),(1234,8043753311868605218931),(1235,17044175241230),(1238,120410617782426),(1239,1012669107979486758199131250722),(1241,11806461178467112640544),(1242,381),(1244,6107578442),(1245,66526292607008),(1246,134155922456690),(1247,118761685925911),(1248,73752592532275843088703636),(1249,14955417426364607916704153666395979791),(1250,1121528813870252208),(1253,131956563747018),(1254,8338874179505261527154),(1255,132502963167313),(1256,130306826453197),(1257,12765561280206010277919),(1259,517964540790104090),(1261,12322934004626561294350),(1262,1121523315976634537),(1263,33853944717761840547381292),(1264,7707602885330361681725441530462274),(1266,1121523312553697394),(1267,127007150415986),(1268,1657386792527921231),(1269,1035946125889290374),(1270,15839346787),(1271,508942496047562769),(1272,517946396431958042),(1273,1585333594590093344),(1277,118761684885527),(1278,968367938397724810),(1279,12765664862997775466522),(1280,127558852329586),(1282,995413728706117746),(1284,8043645209530065223712),(1285,1288061931101593622),(1286,63779392602162),(1288,517946396499173398),(1290,10551893411576601034759),(1291,968389381894381703),(1292,132506319544525),(1294,4464526432741584273439),(1295,65288783381671362860073107),(1296,7674638256168789745799),(1297,14362001441),(1298,1666456664415027250),(1299,193520154116128),(1300,72845344589573134576918664),(1303,118761685926023),(1306,1121528813870399654),(1307,1837523629790265410),(1310,66496823744058005826723980),(1313,1824012830908153922),(1314,187),(1315,413),(1316,98967590600734),(1317,972895730301067417),(1319,864790096045736000),(1320,124259512213643),(1321,14630494286),(1322,1585329197147611168),(1324,990912328907726963),(1325,1121523315238314134),(1329,995415378779332754),(1330,132506722082961),(1331,1117012564556595289),(1333,123617129618052973334986786),(1334,1121528813870317752),(1335,132506319184045),(1337,9187500967539139477657),(1338,55616380669045303061651592),(1340,12618036865563303231567),(1341,1121528814205984944),(1344,14563278880),(1345,247616118039010515035940519970),(1346,14630494238),(1348,8043618185727237677083),(1349,66498483964537087903039633),(1351,15052993573043837698114),(1353,463919145969901590),(1354,66528171884636),(1356,13872496536164938293303),(1360,111829881506892948957519927),(1361,72846340961464289745772680),(1362,864771402066083873),(1364,66528171745340),(1365,8296297846092851304669252262576160),(1369,1035945574924869696),(1372,56825306493165181198278796),(1373,12885540897),(1374,126456722931745),(1375,1080966170586767418),(1376,203417369329699),(1378,123323420558928413895180320),(1379,8080538681735304495137),(1380,7870515857364460345852436593000480),(1381,3689583028863454478346),(1383,777456570030584208179836887080),(1385,119859653066785),(1386,1540340479873966162),(1388,71334740861516985543000203),(1390,1121528813870227632),(1391,968391031967129750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc05c80130169 0x4ac04880e302c2 0x1bc0648a451022 0xf3a037c0a7084e) (w 0x2172053c7270d6e 0x6540e140b589a2 0x1a64381871d0b1a 0x11ec39d83a906c6)) (q (w 0x2d428584f308fe 0x190449789190dba 0x217443285150c86 0x9842f5885101aa) (w 0x15543fd806f018e 0x2b410a40b58f46 0xc453a8105015e 0x2b60d0817b0172))) (q (q (w 0x31e32086dd144d 0x1d540b680c98a2a 0x3fc1fb873281c7 0x178c16780ab14ea) (w 0x1ae443382650522 0x5ec05c80e3015a 0x2d44cf84d30f06 0x15543fd806f10ba)) (q (w 0x4f2071c7a310a2 0xc7401b833d0156 0x14071819f0482 0x134c3c1817b0172) (w 0x1bc42e80b5133e 0x1e8c42885550ff6 0x2c40598282806f 0x1d5402f814f028a)))) (q (q (q (w 0x4b435c80c902da 0x5ec01b82df05b2 0x267c26987830172 0x1fec037885d016a) (w 0xde3d188510aaa 0x1fec412816f0191 0x1dbc0b480c88163 0x2d44cf80b1006e)) (q (w 0x1e8c037885d10a2 0x55a01bc5550ff6 0x1a41fc40b1818e 0x77433086bb022a) (w 0x1a613084cd0fca 0x2d603788a710b9 0x184037811b0149 0x11c421c816d0eaa))) (q (q (w 0x1dbc01b842901ba 0x1e8c0b2878302d2 0x2b2052c0b502be 0x29418e86b9025a) (w 0x20943b787550f06 0x5bc0b4816d02ca 0x11c2052c7a3016a 0x11e444680ad81ba)) (q (w 0x29601b8429014a 0x135449783a9096d 0x55c49984f30c86 0x5a4245848f09a2) (w 0x11c406080dd0ede 0x2174432809108f2 0xdc21484570f46 0x314058409180de))))) (q (q (q (q (w 0x127405640b582d2 0x29404880b50ede 0x15543fd80370852 0xde3d1806f10ba) (w 0x1892000c2610001 0x984313409184c2 0x2d613084fc814b 0x1a62063c261068d)) (q (w 0x98448f40c984c2 0x4ae130869c81c7 0x186a096c2610ca1 0x98430f413d84c2) (w 0x596130865a82c3 0x1a920b3c26105f1 0x9843ef416984c2 0x5ee13084f482db))) (q (q (w 0x13e20bec2610fa1 0x9844ef419584c2 0x7761308a428387 0x28da0f7c26109e1) (w 0x98401e421584c2 0x9061308358807b 0x195a123c2610cc1 0x9844f0424d84c2)) (q (w 0x99e13089c284cb 0x1562134c26112c5 0x9843d2426f84c2 0x9fe13087f084e7) (w 0x1d2141c261151d 0x984562407584c2 0xa4613084d8850b 0x1aa15fc2610be5)))) (q (q (q (w 0x98438d406b84c2 0xb661308a82859f 0x27a16dc2610fc9 0x14c4275409f84c2) (w 0xb7e1908a6284c3 0xb8e40088b90fd5 0xf9c13e820510f5 0x1b6446687010492)) (q (w 0x130a13ec16f1376 0x4f407142f9884a 0xc6e14c8282860f 0xc761b983af0d25) (w 0x9b62ae81a304d9 0x1ff41ae842104cd 0xbb402282ee8643 0x1b0c14b879e85df))) (q (q (w 0xc9632783388647 0xcf611a80bb1571 0x273211ec23f0479 0x1e41cb43418a2e) (w 0xb9425e8104868f 0x8dc39480be85cb 0x1ed44bd83270902 0x8de3c98117103e)) (q (w 0xd2c09184ab098d 0xd8e02e8aa486b3 0x4ec07485e50c8d 0x846390821081d3) (w 0xa2c22a84cb1529 0x63400f80ff083a 0x13bc2c281f713fa 0x2f40af857b0b06)))))) (q (q (q (q (q (w 0x5d424b80e912f6 0xfb4108877502ee 0x89429e846c803f 0x2b7c06f819d03ee) (w 0xbf45544379892e 0x10642238ad30092 0x145c39b834706f2 0x57c1948211003e)) (q (w 0x3a44bd823f017a 0x5d43ba83ed092e 0x7dc112401f82ee 0x1ce40dd83470332) (w 0x7c01881b70ac2 0xd3c3ba817502be 0x164a00fc177047e 0x8ec04682250e0a))) (q (q (w 0xc5a0ccc561036e 0x288c5008aa30902 0x25ec00f81b70ac2 0xc451480bd05ca) (w 0x5d40bb823b0eea 0x1e24456401f82be 0xbd43ec83e30bb6 0xc9c36c86d3060a)) (q (w 0x139c569823709a2 0x2fc211832906b2 0x7a415882d30d36 0x25ec24081c90b32) (w 0xc451480bd05ca 0x57c0ba823b0eea 0x5dc55d835d068e 0x7e00f8abd1446)))) (q (q (q (w 0x36c48683290261 0x2f40828a75089a 0x76c0f2801e81b7 0x68403c834701b6) (w 0x5dc3ba81750062 0x1a6c0f7401f82be 0x1adc36587891322 0x120419387270da6)) (q (w 0x2fc55d80db86ba 0x10d4046832b07c2 0x28a405e82e512f6 0x5d40bb80310eea) (w 0xc7a082c23b02be 0x67c0d083dd0652 0xe9400f41a18696 0x2f403b83470342))) (q (q (w 0x8ec3ba80311452 0x7e0af817502ee 0x7c0cc81051579 0x5dc018815f1446) (w 0xd8c042401f82ea 0x1ce407e834701be 0x28a405e801f092e 0x8ec3ba81750062)) (q (w 0xd4a00fc15f02ee 0x28a400f85ef0ad6 0x5dc0ba87750062 0x6e200fc15f0476) (w 0x140c4eb410587d2 0x6660a9815106da 0x14b423f847b0f55 0xd740fc840b081a))))) (q (q (q (q (w 0x1c9c37b86cb0c92 0x6de1ae853a8343 0x295413c837d03ad 0x1a1436e83390676) (w 0x2b74253813a8373 0x2b742538a6c8377 0x72414581ba8393 0x25dc46b82aa8393)) (q (w 0x76e43d85f683af 0x16fc02184110731 0x1bdc3dc8a530e76 0x1cc20440438e4e) (w 0x1a4407141e582b2 0x169410481b883d3 0x45c40041f98b4e 0x8fc2524209903a))) (q (q (w 0x56403481e4846f 0x4f416d40698f3e 0x21f41ed801906ea 0x8ee08a81110962) (w 0x38a169c4d11529 0x45412383450912 0x1a2071c7270c92 0x19241f183e707d2)) (q (w 0xa22034c7270dee 0x13b2144c0df005e 0x11ac3db42db8b9a 0xd941a942e58362) (w 0xc7e1cf8232862f 0x366000863701b1 0x23604683c50109 0xd4c003836711c5)))) (q (q (q (w 0x21a003c06100be 0x5dc0af802f130e 0x17e00981750026 0x1a194c01302e9) (w 0xa2408180fd017a 0xca406f8177005e 0x1dd4009815f00be 0x6c455e40078026)) (q (w 0xbc31a808680bf 0x1dd421c806102be 0x5d4003801302ee 0x4c0bb40078026) (w 0xd1c0178174868f 0x153c2bf43478026 0x40c0f086330786 0x5cc1a9808d0512))) (q (q (w 0x37c07e80bd130e 0x1c3ba8175068e 0x3f60af801302ee 0x23455e822708d1) (w 0xf840af802706d6 0x10e424e897b068e 0x3f424b85ef0052 0x4c003817702ea)) (q (w 0x4c50b8174804f 0x25ec23c81f2811b 0x17bc0148abb093a 0x5dc0ba80fd092e) (w 0x6c20b9c013000e 0x5cc55e84970866 0x3f4013808d000a 0x16009817501be))))))) (q (q (q (q (q (q (w 0x173c42c85110b11 0x5cc55e8005127a 0x12a4013808d0806 0x17bc1fd849d12f6) (w 0x5dc0ba80fd092e 0x1302002c013000e 0x2a92003c4270246 0x1dd4002800700da)) (q (w 0xbf419e40078026 0x16c0f5804b05da 0x96430c8631094a 0x2a9402e84e702be) (w 0x5d40198775000a 0x23a013c01302ee 0x1a04469800b1076 0x9c05f80e1059a))) (q (q (w 0x174271843902be 0x5dc0ba84ab0066 0x2a940938007140a 0x9e0098775000a) (w 0x2e425584390f09 0x1c271802701ba 0x4c0bb877502ea 0x52c05d8212800f)) (q (w 0x1ce2013c05d034e 0x12e27184ab0066 0x12c0a482810261 0x2a9405c8427016e) (w 0x5d4002815f0746 0x2b1c00981770eea 0x140098775000e 0x22e41988a10800f)))) (q (q (q (w 0xf1451e84328097 0x6c202dc34f0782 0x1274015897b095e 0xe04002836f02ea) (w 0x2a1413a402b8026 0x2554318872f117a 0x9642e785bb0e32 0xc1423881b10806)) (q (w 0xd0418284ae811b 0x5d404680dd08d6 0x2fc0038ad309ce 0x1644074408d8026) (w 0x2de1e1835307fe 0x17bc37c80bd034d 0x144078854c81fb 0xf0440981a7004e))) (q (q (w 0x57c35180fd07fe 0x5dc3ba805d02ea 0x3742358aa50682 0xac046897b016e) (w 0x2b4c2aa80bf060a 0x141b784e7000e 0x5d43ba81770702 0x2cc21940b78026)) (q (w 0xffc1a7805b80b6 0x2dc23881b11286 0x5d40af808d12f6 0xe04002836f0eea) (w 0x155405f83050056 0x4c273800715a6 0xa40f9805e8057 0x5d424e897b08f2))))) (q (q (q (q (w 0x57c23b805b0026 0x125c0bb85ef0eea 0x16e00981750872 0x4d417a82270a99) (w 0x1240a382bb05fa 0x38406e80f3017e 0x1c0af805b01ea 0x25ec0158abb0eea)) (q (w 0x10e41e284a9093a 0x11b202dc01302ea 0x2114025405f8836 0x11d423680c1088e) (w 0x17e05e805f02be 0x5d452580bf0bde 0x4c0bb877500ba 0x89c11284a4811b))) (q (q (w 0xbf409a805505ea 0x129205bc049028e 0x1dc19640f3846a 0x2ec07880f3010a) (w 0x1740ba815f016e 0xa7c0d681770eea 0x2fc060897b0576 0xb4205bc6190ce6)) (q (w 0x20e11a808301ce 0x1541128927038d 0x3c41ff81470786 0x20c04280310066) (w 0x1740ba815f00ee 0x129403bc1770eea 0x2340ba8a4b016e 0x11d42738005154a)))) (q (q (q (w 0x16c23682df134a 0x20e003802b0026 0x20a02ac0550eb9 0x14552805d00be) (w 0x2fc27381770eea 0x5d4015805b1496 0x37423a405f8026 0x5d4015805b00be)) (q (w 0x2cc238402b8026 0x1fc1a983c1028e 0x3740af82e90f0a 0x1ca4171405b8172) (w 0x824002836f104e 0x126c0158793000e 0x12a40a782fd028e 0x2e40af8439078a))) (q (q (w 0x11dc009877502ea 0x12a41e281470166 0x37405c805b0872 0x5dc3ba817502be) (w 0x1d0c569405b8026 0x20940098479000e 0x5dc55d802b0bde 0x734150405f8026)) (q (w 0x186413c867310ee 0x9644f88a110402 0x30407080bf05c6 0x82440f843308e2) (w 0x1fe0098793000e 0xd4c1dc83c3080a 0x139c0ba838106de 0x16c552803b0056)))))) (q (q (q (q (q (w 0x20e02f8013000a 0x129428b81f707e9 0x2b4c39386f70972 0xac3c980070412) (w 0x4c002805b154a 0x20c02f846d0806 0x25ec28888ae810b 0xe4c1ea80770b06)) (q (w 0x262c25c84a503ee 0x1c9c37a89a70dee 0x11b40608403010a 0x824569811b08ea) (w 0x5dc2f78793000e 0x16c5528abb0056 0x17c0418a4b000a 0x20c4d2801302ea))) (q (q (w 0x12202dc00700be 0x1dd40af80090c1a 0x113a02fc013000e 0xbf402f8aa5083a) (w 0x141b78a4b05c6 0xd2c3c980070412 0x5d405e8497069e 0x1eaa02fc0130eea)) (q (w 0x304208848d142a 0x274c25b850912f6 0x2b4c265849f09ca 0x1de47286490026) (w 0x100c23880e105c5 0x1e4c273817513a6 0xbf426880838026 0x824569815f0092)))) (q (q (q (w 0x4c3ba8793000e 0x21403b8726810b 0x82440f87b509ce 0x1de0098793000e) (w 0x1cdc03b892f0e49 0x10d41a78abb00be 0x1dd40ba80bd092e 0xbf416d405f8026)) (q (w 0x106c39b80490d6a 0x2f41ff805f0236 0x16c1a5834f092e 0x5d43ba8ad30056) (w 0xf84003801302be 0x2a944fe8a1e8057 0x15ec0ec857d0742 0x1f8415882d30b0a))) (q (q (w 0x1464194800502be 0x291c3918ad30eea 0x25ec2e78abd000e 0x152c1de405b8026) (w 0x1464015805b0052 0x2b4c4bd82d30b0a 0x1b6a02dc013000e 0xa42d6823f048a)) (q (w 0x11e42fa86b10a8e 0x5dc28c802b00b6 0x25ec16985850b9e 0x2b4c55e8a470e46) (w 0x21a202dc013000e 0x7cc014405f81ba 0x25ec1d083cd0b1e 0x17455e84790872))))) (q (q (q (q (w 0x9a03bc01302ee 0x2160478087026a 0x23623a836f070e 0x46c015815f00ee) (w 0x2a9402e8abb000e 0x1dd4002832900be 0x1de009817700b6 0x2ec07880f3011d)) (q (w 0x100c31c40b780ba 0x19aa073c01315a6 0x21c01980e701ea 0x2dc0a38107026a) (w 0x5dc552805d00ee 0x1dd4015800502be 0x17c003811b0026 0x2fa02dc32900b6))) (q (q (w 0x30407082b11422 0x1ce41c286a90c12 0x14c41a48033134a 0x1dd4002811b0c1a) (w 0x57c0ba849d02ee 0x83c46d40778026 0x2fc50882b10892 0x1435480c101c2)) (q (w 0x1e1421640e7893a 0x37405c873713d6 0x5dc3ba800501ce 0x39e0098175093a) (w 0x11c41a980b31515 0x3ce06e80b90e6e 0x16c00980e709cd 0x4d404540e7800e)))) (q (q (q (w 0x17402481a70426 0x2340af80b681fb 0x17c552805d01fa 0x1403b80e71146) (w 0x139c0bb8775000e 0x57c0158175093a 0x21202dc05b0026 0x8342bf407780ba)) (q (w 0x2cc0a28287001a 0xba423880ff0062 0x3605c80dd02be 0x1c8c4aa89ed0b71) (w 0x11e42d685470bea 0x9642ad8029047e 0x2aec265832b017e 0x1294009897b0b9e))) (q (q (w 0x46c006849d010b 0x139c03083c70776 0xac003801306a6 0x126c3c2400d8e6e) (w 0x2de2c282d2811b 0x1c9c35b86f70fa5 0x48e45c80be81cf 0x2dc1e6839301cd)) (q (w 0x11dc55d8355104e 0x41c0598ad312f6 0x1840798147093a 0x57c0468353001a) (w 0x37401580070026 0x5dc05c805b0e6e 0x3600987750026 0x18629281f10245)))))))) (q (q (q (q (q (q (q (w 0x236252832b017d 0x45c03088cf12f5 0x139c18284cb15a6 0x4c02d80070236) (w 0x175c117887680c3 0x13b41cd88550406 0x7c405f82590fb2 0xc1426585250a8e)) (q (w 0x1be401483090f3a 0xc1403088cf12f6 0x2a9401d8ad309ce 0x264c2658005001a) (w 0x4c02d80070236 0x100c4df815c80c3 0x1c9c2df80730c92 0x1ed43c9897b0cfa))) (q (q (w 0x1602059c013103e 0x11b41c985850a6e 0x1c1c20184b70b42 0x291c2df81eb0dee) (w 0x7c405f89f10e4e 0xa444185250a8e 0x1e4c10480b30df2 0x132c08d899300c2)) (q (w 0x2aec0038ad309ce 0x1fa030c05b0026 0x20c17e814f017a 0x139c0af87270dee) (w 0x2a9402e803b15a6 0x5dc3ba8005001a 0x1e4c003820900c2 0xb5c49c407f8026)))) (q (q (q (w 0x2b4c268807e8107 0x10ca03fc013000e 0x3040a78471017a 0x57c45c804b05fa) (w 0x1dc07884708097 0x41c0d380bd0866 0x20c05f807f0096 0x139c015800702be)) (q (w 0x140068aa500ba 0x4c03081770eea 0x6c06c407780b6 0x256c08b81190306) (w 0x96415d804b0cce 0x3ac22b80bf00fe 0x2a9402e803b09ce 0x5dc3ba8005001a))) (q (q (w 0x2b4c30c867300c2 0x3f200dc013000e 0x2f407f8049050e 0x57c07084710866) (w 0x5dc3ba802b000e 0x4c002800d154a 0x6c4bd403b80c2 0x6e01d801300ee)) (q (w 0x57c0a3804d00a9 0x34552805d00b6 0x4c0bb8775000a 0x1d7201dc01b00c2) (w 0x3c4043805300a2 0x17402d802b02be 0x5dc002800d154a 0x4c3ba803b0036))))) (q (q (q (q (w 0x23c0f081028037 0x2b64045404b8062 0x12c00582130436 0x6c23a836506a6) (w 0x17402d802b02be 0x5dc002800d154a 0xec05e80bb00c2 0x43200dc0130eea)) (q (w 0xcc0058353042e 0x4d4043808b0062 0x2ec05e801b12d6 0x2a9402e80610076) (w 0x4c0af877502ee 0x340158007000a 0x53c09a83188017 0x5dc3ba815f12d6))) (q (q (w 0xf1c04281768037 0x126c199849706a6 0x6c08d8013093a 0x17400384e70056) (w 0x1dd4002800d154a 0x6e009800b02ee 0x2302018c4cb04e9 0x1c9448c8031004e)) (q (w 0x9e0bb877502be 0x14c02881350eba 0xd4c003805b0056 0x12744bd84970936) (w 0x2c002800d154a 0xc600d82fd0026 0x1dd402e804d0799 0x504013403b82ee)))) (q (q (q (w 0x3e40d880b70076 0xbf4018808701ea 0xd4c4bd805d0036 0x1dd40bb8ad3154a) (w 0x2c24b849b093a 0x14009815f001a 0x5d402d802b000e 0x26e2002ca450026)) (q (w 0x26d430940078806 0xf9c21f81668017 0x25142da859d0fb6 0xc1426884a1114e) (w 0x1a143928919114a 0x81430b400d948e 0x16842d181970a0a 0x17641f7817b0192))) (q (q (w 0x3bc30585a08037 0xad42fa801b07e6 0x24643838723057a 0x12043928a47119a) (w 0x1e7c4fd85be8037 0x24433181ec804f 0x22e4020830b0057 0x42406880cb13e2)) (q (w 0x2832018ca0b1302 0xabc071403b8806 0x10652386dd121e 0x19dc186858b018d) (w 0x9ea025c2cb123a 0x17fa025c04b04f2 0x13620385d508f6 0xa0c23183730a1d)))))) (q (q (q (q (q (w 0xa0a028c4db042a 0x1cc0be4053814a 0x1f044e788cc80ab 0x33422e816480b7) (w 0x8244eb881c80bb 0x1efc04f885a80c3 0x1fe18282b880ef 0x1e4a041c0f70ca5)) (q (w 0xc143324085812a 0x22e1808338810f 0x2c2047c29d0dc1 0x1ee418e4095822e) (w 0x20c33687c1107e 0x1e7c329803f0032 0x248439386cb08c2 0x2ce4f284a48163))) (q (q (w 0x271205bc2d90571 0x248205cc825047a 0x6da05dc0b109f6 0x248c0388159008e) (w 0x23a414c83e714f2 0x1f0406988b7120a 0x186437a87510cda 0x244205ec35d1526)) (q (w 0x44c4d340c9865e 0x6d432c816100e2 0x9644ad82a1057a 0xd4206cc6190ce6) (w 0x24409e81970602 0x22dc489815b01a6 0x43c08986e90d1e 0x1d241f586a70a1e)))) (q (q (q (w 0x1fbc3d687f50f1a 0x39e06a877281c3 0x3543d680bd0fdd 0x21c205ec0d50fea) (w 0x15b2077c8411216 0x2ea078c05d0636 0x2f407740f5817a 0x1a1421b40bb8176)) (q (w 0x2f6392867b148e 0x1ffa00dc5490035 0x1fac3f4891501c2 0x1a5c3ab40e187ae) (w 0x1fba077c8150f4e 0x211a044c0d50112 0x110c14d40f9813e 0x17602e828281fb))) (q (q (w 0x3fe28980a50ddd 0x4361b083d1096d 0x194c2448073060d 0x27cc11380e300b6) (w 0x1ec434f88150492 0x44454482af1016 0x4544728209022e 0x38a02dc7270c92)) (q (w 0x202c40a87e913e6 0x38e39388e5055e 0x43208cc31303b5 0x1c9c324815909a2) (w 0x48e23c87348237 0x24bc08d832b00b5 0xc9a02dc4a50e4a 0x3544d3873b07a2))))) (q (q (q (q (w 0x1c944978117017e 0xcac0028a2312f6 0x16e02d84e7094a 0x1a3c15585550fe5) (w 0x20744308619060a 0x16e02d8ad31012 0x75a09ac7f51595 0x6c41eb4141860a)) (q (w 0x51e06080d5028b 0x201442389b30fdd 0x1a7c34d41499032 0x1a3c0a4414b902a) (w 0x2aec02d85550c32 0xfa4250405b80b6 0x5864028811029f 0x106020848d0689))) (q (q (w 0x3cc219844b0091 0x1260bc84711326 0x45c39386f70235 0x211c0a087ee81e7) (w 0x15540b0811701e6 0xbf402440f380b6 0xf5c3a984cb0182 0x299c363813f01ca)) (q (w 0x1a3c118836108f2 0x242c12c82bb0792 0x1fcc30c88a107d2 0x20f4404886110ba) (w 0x5bc02d855501e6 0x155402087ea8093 0x207c3da8819121e 0xf3a020c801103a)))) (q (q (q (w 0x288c1f48199099a 0x186445b840d000a 0x1b2c0028a230dee 0x206403087270d6e) (w 0x14511881f0f6a 0x20a44128041103a 0xb92024c05b0092 0x254146899f035a)) (q (w 0x1fec4cc81470682 0xdc42e88110aaa 0xde024805b0f02 0x1861f481b90b4d) (w 0x55c2b6823b14a9 0xa7432286e10d66 0x1fa434f83e9028e 0x12440587b1102a))) (q (q (w 0x3960a387fe812b 0xfa407289bb0289 0x155404a890f0182 0x243a01bc049006e) (w 0x1fbc4028095828e 0xde0248555006e 0x1fcc15d83bf1011 0xde2aa803710c2)) (q (w 0xde01b80411051 0x494231404182de 0x1334053815300e2 0xfa424084cf0a12) (w 0x1bdc2068a470dba 0x186445b87270d96 0x1ed440c80051446 0x16c412881d103e))))))) (q (q (q (q (q (q (w 0xde01b80411052 0x1061f184db0a19 0xb0431482690509 0xed430940498082) (w 0x246434287d7119e 0xb6202dc6430c82 0x1c044b0848d045a 0x1ec4405814b1142)) (q (w 0x29e34f87e9102a 0x3962ab81dd0df9 0x15543a580a71009 0x1924123806a814f) (w 0x324159867f0c46 0xaa035c22d0452 0x1ac48088d901a2 0x8a40778113021e))) (q (q (w 0x1ffc3ab884b04b2 0x48a015c86d0f96 0x1c9c3e088b70d6e 0x257414d406b8c32) (w 0x1eba077c65d0fba 0xd9421384ab00da 0x3ce23a871108e2 0x38448a82c30cc9)) (q (w 0x2604060877901e6 0x8a4116805b126a 0xdc3d680a90e92 0x29c18285550b32) (w 0x774077405b8b9e 0x7541be818503fe 0x236433289590a3a 0x16c12c82bb0e3e)))) (q (q (q (w 0xac29583050b9e 0x16e2aa80a7131e 0xaec0a081551201 0x263c015805b0f1a) (w 0x1fba015c555014e 0xac41f805b817a 0x2052015c0a70aaa 0xc4408c40a79142)) (q (w 0x52c09f8723091a 0x173c34f87b1148e 0x75407240e1902a 0x19944ac871f091a) (w 0x38405340e58b9e 0x15542cc852b0fd2 0xf9c1ad83d8814f 0x1bb404881dd00e6))) (q (q (w 0x100c1c985bd0356 0x24626584c3098a 0x10fc10183e70385 0x19c430a87a90a1a) (w 0x239417680410122 0x19e449589551232 0x1a340838113021e 0x25bc19286850d0e)) (q (w 0x2f2048c30504b2 0x104a070c7ff10da 0x31c24086ed0d7e 0x27cc26b812903ba) (w 0x224447282750082 0x1a2434689551232 0x173c3fa86850d0e 0x50c103800a818f))))) (q (q (q (q (w 0x1f5c4b786d103a6 0x1eb418285cf018e 0x2e256852b0fea 0x31e03684170465) (w 0x123428e80a50429 0x44c087818501a2 0x2404332871f12b2 0xc142e7814111b2)) (q (w 0x38400582590576 0x1554015807b014e 0x1a4a005c0370b32 0x34430e848d09b6) (w 0x255433289590226 0x96418281411202 0x1fbc475862f0d0a 0x2c41f87b90292))) (q (q (w 0x2e2aa80a701c2 0x23243428aab0429 0x242c5238361091a 0x201440a881107d2) (w 0xae005880b0f62 0x392030c70700c1 0x1fec4cc8091060a 0x1ee07087c510ca)) (q (w 0x17c43fa87ad057d 0x1c1c39786d10576 0x291c24684890d0a 0x1554070807b1216) (w 0xac00580370a56 0x1294195805a8017 0x2e015800b107e 0xc0417f822f01f9)))) (q (q (q (w 0x155434f827c8057 0x16641a183d70fce 0x1ec400580370a56 0x23c121405b902a) (w 0x1fa434f83d7028e 0xfa4252832b067e 0xdc40a805b1022 0x104141405b8016)) (q (w 0x1e7c03986dd02fa 0x1ee3298083148e 0x20a047c86d0f96 0x22404780918902) (w 0xdc1a183d70aaa 0x9ba047c05b0016 0x8ac117807100e6 0x182053c2730ca6))) (q (q (w 0x21e2030c6850116 0x21b43e587ff014e 0x1d1c1eb80890122 0x145c01b808f0aaa) (w 0x7202dc05b0016 0x100c1bd83af03d2 0x26f42fd824310a6 0x1764484889111ca)) (q (w 0x1a14344868d0b9a 0xc1429586d111fe 0x1554475401d8902 0xdc1a183d7003a) (w 0x764238805107e 0x63c50089710795 0x6c4001881b055a 0xf241eb40038a2e)))))) (q (q (q (q (q (w 0x210c2aa87ef0e8e 0x145c02d8847003a 0x11b2005c0370016 0x12ac24d83650076) (w 0x1ed42e7803d0efa 0x20043f58259103e 0x12140bf87b2803b 0xbcc3be81eb00da)) (q (w 0x12fc20c85cf007a 0x1ed401b801d11be 0x1fac12c8829103e 0x354058401d9002) (w 0x7401dc3d70902 0x20a439487eb010a 0x109c3d9401d8016 0x47c2378471007b))) (q (q (w 0x1fac042803b0872 0x741ce83a30e52 0x760058829006e 0x120439480890105) (w 0xdc00e834307ae 0x7600588191052 0x47c23887110079 0x1fac018877d00da)) (q (w 0x19241eb87630e52 0x6a423c84910996 0xdc48583610e4e 0x220c41488010f6a) (w 0x2c40c801d104a 0xee0d483d68063 0x7444180370006 0xea01ec0310016)))) (q (q (q (w 0xc428b803d0e8e 0x2c01b801d1106 0x11cc0cf86da8017 0xe740e0837f0daa) (w 0x226c00180ed0336 0xd02001c32b0a2e 0x145c4cd841f104e 0xc60b7800a803b)) (q (w 0x103c06c403b8e52 0x12043698a0d06be 0x2fc2e7825901aa 0x14511852b0076) (w 0x200441488190f6a 0x225201dc00b0062 0x1c9c08086cb15aa 0x100c25d840511e6))) (q (q (w 0x120427084e3090e 0xf641480051446 0xe442d48035149d 0xd0201ac0971116) (w 0x1b2c01a80bf0c42 0x12040af872b0e4e 0x8c41480051446 0x14040368aa5005e)) (q (w 0xec0188775007a 0x2c0ba8177006e 0x100c01283688047 0x8c00180bf0682) (w 0xdc01e806d0a02 0x1451184810eea 0xec01888290016 0x2e06a807a8007))))) (q (q (q (q (w 0x49c261831f0b81 0x9614182848047 0x27a2017c3eb00d5 0xaaa018c51d0a3e) (w 0x1224142402b8056 0xd602089f30256 0x58a01bc18710a9 0x1a1408483030646)) (q (w 0x3440ad403b948e 0x1e7c083864a807b 0x194c02a879e80b7 0x34406580a480ab) (w 0xbe41eb406b80aa 0x20e3b384a480db 0x45c12688570c45 0x22e0388158810b))) (q (q (w 0xbfc3118247049a 0x8ac11780d1027e 0x1ffc13980a70192 0x21b442384a50656) (w 0x192443c88150f96 0x23e30c86310e4e 0x96445082bb0055 0x21c443187c30ff2)) (q (w 0x1bd43158a470d0a 0x24608b800c8057 0x1c2204bc861108e 0x15543f4869f071e) (w 0x203c40285cf006a 0x1b7440587b1102a 0x2fe0018a470e46 0x184c3d682c51159)))) (q (q (q (w 0x10418286d10fae 0x3844c785cf1366 0x166405f85550292 0x291c39786dd0d0a) (w 0x12242468264817f 0x1cbc26884a1114e 0x93431140c9948e 0x123415f85f68197)) (q (w 0x1c1c391872f0912 0x15242e78a470d62 0x1ec440a8811101e 0x2f43f940d99016) (w 0x123415f40e190ae 0xaec35887f50f5a 0x1c1c39784d71332 0x291c50e813f0056))) (q (q (w 0x23c2aa85cf060a 0xae05f800301b2 0x1faa041c2270105 0x23e01a806b0aaa) (w 0x207c3da81131032 0x291c36e88291002 0xd5452540bf8056 0x29ac0e687eb0a66)) (q (w 0x77410a8763032e 0x1204246849107ae 0x6542fb85f508f2 0x234426d84d7061a) (w 0x207c3da8a950c26 0x1cbc39185cf1002 0x36637a898b148e 0xd4038825d0149))))))))) (q (q (q (q (q (q (q (q (w 0x15f40f588190f16 0x56400a80d90b0a 0x1ed428c80bf0f3e 0x20a44118801103e) (w 0x1c9c3248a470dba 0x15b2015c0030056 0x3e205fc3e90476 0x9ba06cc7ff01aa)) (q (w 0x9cc038822f0456 0x11e426585e081cb 0x4fa076ca550ada 0x2052077c7ff0646) (w 0x17b41674097812e 0x1284064804105ba 0x1b74071814f114e 0xaec45086f50c56))) (q (q (w 0x26cc40487b11016 0x203c52386851512 0x291c3428a891366 0x38c40440c98432) (w 0xb1409a40e38f62 0x263c36889b30d5e 0x1f5c03880e3060a 0x5643cf8a470d0a)) (q (w 0x1c9c32480970192 0x1a140a480030aaa 0x9a04bc555148e 0x9e26888a708f2) (w 0x326290851f0c25 0x1b1c329809d04cd 0x1ec42758137013b 0x157c40280c10fd2)))) (q (q (q (w 0x10942ca82f9135a 0xac04b84ad0006 0x38e08385550d3e 0xf5c06a87e700b5) (w 0x1fa404b80e301e7 0x1dea071c79f0aaa 0xe740e8893d09c6 0x1c3c3b084790872)) (q (w 0xac07180c1018a 0x155434f87e9012e 0x155404b87e901e6 0x37c06e800e81c7) (w 0x1e1c08388dd0b2a 0x8401d89b30646 0x291c3428305027e 0x1f2c06c8874801f))) (q (q (w 0xb1c00783d7095a 0x15540718305027e 0x36601580970006 0x100c10a837308bd) (w 0x132c0aa84c3016a 0x245442989bb0c96 0x44c06c89b30f5a 0x192436e8685020e)) (q (w 0x1cbc06487270d96 0xb1c00783d7148e 0x15540718305027e 0x97a007c02b012e) (w 0x1abc3cf82c30132 0x3c07783230d86 0x4fc0e9872f0192 0x38c182898f148e))))) (q (q (q (q (w 0x982007c02b0aaa 0x16446e812f090a 0x432004c4250012 0x206423e87270dee) (w 0x44c047402b89a2 0x1b74400881f0f6a 0x1ac01a4059948e 0x1294038832b0fd6)) (q (w 0x1b74324805902b2 0x207c3da8a470e4e 0x206400788291002 0x1554044400f801e) (w 0x3a01ac4ad013e 0x294360405982de 0x285423280710142 0x23e365864902ba))) (q (q (w 0x20a424086d30119 0xc0028ab31446 0x2622007c00f00b2 0x15741f084f71502) (w 0x1b94147806280b3 0x182447080c3097a 0xecc15882fd03ea 0x4e4113858f0492)) (q (w 0x157402c892d138a 0x8dc4e24059801e 0x4c4040814c80c7 0x1e7c085872d020e) (w 0x4ec060828b08a6 0x12544a1847114da 0x1be42f787270c92 0x2022040c00f0712)))) (q (q (q (w 0x4fc2db840b060a 0x29b409d82b10b9a 0x144454086f50e2a 0xf8404083d70b26) (w 0x3c2ae805900c6 0x29b40d1895680b3 0x164c373866f138a 0x88412740638aba)) (q (w 0x20649689c51282 0x7644ee85910d79 0x145c50081e3009e 0x1c5a04bc55d0992) (w 0x16404b40998756 0x21940344059801e 0x72c3c088430f8a 0x25e444803080d3))) (q (q (w 0x22f2050c22f0675 0xfa4318880504b2 0xa8c0e580690c32 0x1fec18288b880d3) (w 0x202205ac7811022 0x23bc25a40c38942 0x30405486dd08e2 0x4cc45c83d70a1a)) (q (w 0x36608b84dd09a2 0x8ac06882b30109 0x9cc053813f045e 0x3643df87f31172) (w 0x2160618097060a 0x21441e830501b1 0x155403480b50186 0x2afc402406980b2)))))) (q (q (q (q (q (w 0x2d61ba8768810b 0x13fa06cc695025a 0x214048884314a6 0xadc05040df8396) (w 0x65c0c98ac88143 0x1f6c0b6813d0dfa 0x1cc01e40e38222 0x38c0a384f2807b)) (q (w 0x246408a80a1007a 0x1b7c34788b71292 0x134428686e90dc6 0x1ec440288110fd2) (w 0x512071c52b1016 0x25418a80c109ba 0x25606f85eb01c6 0x217442b87bf014d))) (q (q (w 0x20f43f981471012 0x3c02c8069012a 0x1c33540598aaa 0x1ff432983d707a2) (w 0x11e439386cb0942 0x443d54007914e 0x12cc216836f086a 0x682008c66b08ea)) (q (w 0x55400883d701a6 0xaa408880070182 0x1bdc1f3847903ca 0x1c9c25088a70c92) (w 0x1ec4407880509a2 0x159c16a40079016 0x17bc2d785b10b1e 0x1e00388088023)))) (q (q (q (w 0x10a034c117004d 0x45c00a88a5001a 0x1c070890f08fa 0x3604280c2800f) (w 0x334560826b0fdd 0x3544ff80bb08f6 0x541eb845b0816 0x243c23e811700d2)) (q (w 0x1c54003800d01c2 0x3c39386f50dee 0x42003c55500b2 0xbc3a58011847e) (w 0x2c200ac8050ad2 0xf5c06a840d00a6 0xabc08a803d002a 0x1b7432486cb0dee))) (q (q (w 0x20143f48a470e4e 0x10e40587b11012 0x44048802f0ea5 0x212403b40538ad2) (w 0x14e02983d709ba 0x243c06a802707ad 0x14c41e82190fde 0x155402c832d0086)) (q (w 0xf5a003c007001e 0x9e006806909ba 0x30442480e50ee1 0x29c06884790d6e) (w 0x1fcc42e87c10e4e 0x1efc42b81cb107a 0x1554003800d004e 0x1be424c849e800f))))) (q (q (q (q (w 0x250c1ce84a6804f 0x10e01384c3098a 0x6ec253873f08e1 0xac404d405395ba) (w 0x1a144b786d1044e 0x131202cc00f148e 0x5f401240699396 0x219403d804101a6)) (q (w 0x10641db40258f8a 0x24624c82a880ef 0x24403b8a1906a5 0x3c448540918a32) (w 0x2044042835d013e 0x291c36e880b101e 0x262c0fd87270d6e 0x2743cf40958dea))) (q (q (w 0xac406084df013b 0x26c0e4805307c2 0xbc3a58237138a 0x14e3f488050f62) (w 0x11e424f89430985 0x354153810701ee 0x192402983d70a2a 0x12b440287e90e4e)) (q (w 0xa42029c059001e 0xc84052892307c6 0x11fc210805700e2 0x3541538515007a) (w 0x20143f480f506ba 0x1b7440587b1101e 0x1c9c3658649148e 0xc14064807a80b3)))) (q (q (q (w 0x26e523872f01aa 0x34c0be808b0149 0x10403d82830842 0x1fe43fa80f506ba) (w 0x291c36e81fb0136 0x262c39386cb0c92 0x6b4041408b8dea 0x39c4c7885500ce)) (q (w 0x22c3f78259054e 0x18ac04883d700b2 0x14c39386f50c92 0x14e2aa8007001e) (w 0x291c38381f90765 0x6b420189788107 0x296c2a1846d0182 0x182048c56306ca))) (q (q (w 0x2352030c231088a 0x95413b864d04d2 0x42407d83371162 0x1d140c840a5845e) (w 0x11c451784510caa 0xd4a05dc4190c02 0x2ee05d89890ac6 0x41c03c876705e1)) (q (w 0x12ac01182330322 0x30405780a50ef2 0x11d423682270456 0x151c29c85370c5a) (w 0xd3c1d3839d1312 0x1fd42f580bb0692 0xc143fd80a90f5a 0xa8c03087490fd2))))))) (q (q (q (q (q (q (w 0x1fbc3d680a90ff6 0x8e2f5852b0fd2 0xe425583ff00c9 0x2ac06e84c3135a) (w 0x109c082847100ce 0x23f42778a510336 0x1294011803988b2 0x1fec15180610e92)) (q (w 0x1fbc3f487ad0152 0x14ac02980070bd6 0x1c42011c00f0aaa 0x41c090879f0182) (w 0x1dec2658091018e 0x20442e284790ada 0x291c36e84ad0472 0x6cc17540618a22))) (q (q (w 0x11c423680c10a6e 0x142c1ce818080cb 0x100c0328479094e 0x9642dc85bd0b9a) (w 0x1bd438a8a470dba 0x18440240658a22 0xe4252406180ca 0x8e4408874b08f2)) (q (w 0xbc003805300c2 0x128a01cc023001e 0x1e0c25580c7060a 0x19e04b80bc80cb) (w 0xe401d845900ca 0x1c029802300c2 0x2f44024039801e 0x8c01c8061907e)))) (q (q (q (w 0x1ec020805c8047 0x1fa43d6825b0546 0x291c36e87ef0fea 0xa0a01cc7270d6e) (w 0x104041809d135e 0x1ec440880850b8a 0x35452386dd1016 0x39c0c1809a80bb)) (q (w 0x2c437a862b00ba 0x5c03a406581aa 0x39c087830513de 0x19440287b91086) (w 0xe41538515007e 0x1c9c37a86490c56 0x17ac295802307ae 0x155400384ad001e))) (q (q (w 0x41c063402380a6 0x124c12a83710d86 0x19d436780490592 0x74c3bc84cb0456) (w 0x263c02084d701b2 0xa8c18285c509fe 0x1eb412d84310ff6 0x17ac3f787f50fd2)) (q (w 0x1adc52386dd095a 0x9fa024c4570e4e 0x249203cc43d016e 0x15b403c837100ee) (w 0x204402084790142 0x17ac40587b10472 0x115c52386dd0d0a 0x7fc06540798092))))) (q (q (q (q (w 0x215445c82b70566 0x219413983050da2 0xf452386850f8a 0x19c12c87270c92) (w 0x124030804900f2 0xc144f780748093 0x210c00b803f021e 0x39c15385150f72)) (q (w 0xf5c02c80390116 0x1bd4324862b0092 0x3c02980230e4e 0x64200bc555000e) (w 0xf7c0034023869a 0x13a201fc0170aaa 0x18a024c55d05c2 0x155419680490a2e))) (q (q (w 0x12601f800f002e 0xda01cc03907ad 0x9401880e5030a 0x1e7c329807300ba) (w 0x291c38386dd01aa 0x13fc4d78050804b 0x1ee442182eb131e 0x1b2c012883f100a)) (q (w 0x16c52387270dba 0xf5c024803901aa 0x12b42f5852b007e 0x960078555000e) (w 0x841eb8089013d 0x12b43fc87ef0f5a 0x11d420c83168043 0x1274387403188e2)))) (q (q (q (w 0x35406283d70eca 0x177c37940378182 0x14a43a081028073 0xa8414f82510562) (w 0xd4c1bf8033035a 0x145c1d1839d0ade 0xfe0c480fe8067 0x6e002801b1445)) (q (w 0x132c404809500d9 0x2014485856d017e 0x291c36e87b11016 0x204439386b70c92) (w 0x11c2b24049820e 0x2532023c07102b2 0x109c05640598612 0x100c512897080b7))) (q (q (w 0x1a0c1d184bf098a 0x1954238405b80b6 0x230c02d405d884e 0x1862c289a280b7) (w 0x1292031c1bf0949 0x87c25240678446 0x1c653784a480db 0x129203cca510949)) (q (w 0x13bc252408391fa 0x22617084a4810b 0x1292045c1df0949 0x9b42524091867e) (w 0x25e05c84a4812b 0x129200fc01f0949 0x442524015802a 0x26e0028a228023)))))) (q (q (q (q (q (w 0x6e3ce87890035 0x145a04ec56706a5 0x4fa04fc5111542 0x1e4c3c883050036) (w 0x12bc3cd401b8026 0x201c2d640a1860a 0x10ec06d83e10a0a 0x120453c85470db2)) (q (w 0x1b2c04d82271532 0x1c9c09f82f50e46 0x6c3d18797148e 0x1e843c98991060a) (w 0x3c14987910f4e 0xf84250400f8026 0x148428d85b88037 0x200400b8790814b))) (q (q (w 0x1ac12040a98026 0x15b402384a109ae 0x10640c88830082 0x1ed441188250f26) (w 0x22dc52386dd0026 0x29439386b70c32 0x2a412c86f50e2a 0x1bd438a80a5017a)) (q (w 0x182055c0a904b2 0x21544dc87d903d6 0xcd408b8793150a 0x96404d8ad30816) (w 0x272c20184be80c3 0x21fc06a839300ae 0x1c9c35b88250f26 0x1f64265896a80af)))) (q (q (q (w 0x15f42fc8585043a 0x215445c81eb020e 0x2aec1ae8057060a 0x139c12c809b00c2) (w 0x2ac28c8013157a 0x1c5405280bc8157 0x24a056c2590dea 0x124006851501da)) (q (w 0x1c9c32488e5100a 0x2ac14988110f22 0x22dc35b80408093 0x291c30c87270dba) (w 0x207c41188250f26 0x14ca020c0130f6a 0x1d42cd88410032 0x262c0b58441014e))) (q (q (w 0x1cbc064898f0dea 0xc8c08986530566 0xc1452386850da2 0x15401f86fe8033) (w 0x644388843007a 0x262c45b83230226 0xa5c14a81870dea 0x18c41598acf04ae)) (q (w 0x1b444c781d30c32 0x291c39780c90d0a 0x1440494019860a 0x1e5c13b84ff01da) (w 0x61c14b80190f46 0x3240e982b3159e 0xa4c182898f0da2 0x291c39786dd0d0a))))) (q (q (q (q (w 0x1c9c36586190c62 0x6400380588033 0x2ac00785eb0026 0x207200cc0490082) (w 0x1b1a020c8830942 0x14d404781af0096 0x14440a8850308fe 0x276c21781ef01aa)) (q (w 0x2094441879300ae 0x291c39786dd103e 0x262c39386cb0d6e 0xd740ba80eb0dea) (w 0x126256809b1576 0x11fc3ec858702d1 0xc2421781ef0a06 0x26c1ae816f0052))) (q (q (w 0x1560e7846680a3 0x12418280c900a1 0x1cbc36e85eb095a 0x1c9c36586b7148e) (w 0x262c55d81fb157a 0x1f1a024c09b0dea 0x1e4c4ed80d500e6 0x1adc04d881f104a)) (q (w 0x94c0b340518e4e 0xe542c2847f0afe 0x1f64152842f0726 0x2a1418484ed0de2) (w 0x1b7404d816f0052 0x1adc30c8631148e 0x2b4c02883050e4e 0x139c55d81fb0092)))) (q (q (q (w 0x2ac2f58013157a 0x1bd44c580190136 0xbec4534019801e 0x291c397868509a2) (w 0xe404e86088053 0x14c3c84039897a 0xd4a024c0131002 0x14625382a900ee)) (q (w 0x1ed440c800b0f25 0x24c02cc0bd00a7 0x1bd438a80a500a2 0x96428c8a190526) (w 0x6400780130092 0x11fc0e6804a80a3 0x39c398804d0a06 0x26c3c980d50da6))) (q (q (w 0x291c397817501d6 0x1c5405286190ce6 0x21f2026c2590dea 0x16141c987d90a0a) (w 0x21540f5857d0b06 0x1adc4c581fb009a 0xd7412c87270dea 0x26c55e84e71576)) (q (w 0x3c2f5801300a2 0x82401540518a32 0x2b40098793103a 0xae00c80510092) (w 0x144015806109cd 0x1d32015c5190026 0x24c2b4802f0022 0x207c40c879300a6)))))))) (q (q (q (q (w 0xac14980131002 0x24a008c00f0032 0x20143c88015006a 0x8ca00ac7b1101e) (w 0x41c01c8349073a 0x1e7c3b282b10efe 0xdc03f86d10076 0x6452386850f2e)) (q (w 0x17c011402f801e 0xe2004c7470012 0x98a011ca1905ee 0x2c56787a109f6) (w 0x1b4406482b70566 0x8c2888305131e 0x1a14004809303f6 0x18643188a470e5e))) (q (q (w 0x5401786f51316 0x3c00c82930022 0xa541bb40098056 0x44c087824d007e) (w 0xacc191803d159e 0x1d6c3b58759056e 0x1fc18286d10eda 0x16642f58009131e)) (q (w 0x18c445b8a470d0a 0xbc37a898b0c32 0x641498011002a 0x1e6a004c02b001e) (w 0x4400387910052 0x2600780130012 0x5a42e683ad0c21 0x11ec23f805510fa)))) (q (q (q (w 0x1b4c23c85070a06 0xd74149881f0f26 0x1adc523872f0136 0x2e37a898b0e4e) (w 0x35c08e80010c79 0x1b1c36182ef019e 0x2922000c6190c62 0x29ca008c1e700e2)) (q (w 0x29942d580390b22 0x44288852f0a8e 0x4611b816f003e 0x2c3e381171429) (w 0x4440f879301aa 0x1bd445b898b03f6 0x5d455d835d0c32 0x26c55e84e702ee))) (q (w 0x64009802b0012 0x4c2734009801e 0x3e05087a68017 0x6f44aa84cb00b5) (w 0x21c342895908f2 0x259400789b3060a 0x1e4c14987a70d16 0xf84b2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14955579670786459701862723332285382684),(1,1117019714067316767),(2,1761313),(3,8043645209524763361311),(4,15436562487),(5,12482723873),(6,1080983769819070496),(7,5030609574990610982782940754477086),(9,193),(11,7084387457061439668255),(13,14026498080),(14,8523382167482679083122),(16,569518613622907340628833861663),(18,8523260555441211703327),(19,9187564043225978822771),(24,8523382169133892862102),(25,3456929963071238879293465514604119014337077270),(32,1080983770221772832),(33,75264524642106119004831859),(35,100955857984381888701390859),(37,4237304939874156584344922882737281995301470232),(38,3894519784269749359017571582754849),(39,127008157302898),(43,4868337919969930459113449484451895),(44,58032682543046949035499552),(46,990912329042026643),(48,68312352453397040069009441),(49,15503515783),(50,2676342613845416621646233034329786624065667103),(51,1400999),(52,1080988170081353882),(53,1012658830597341971164761939978),(54,1450155),(55,131956093378672),(60,15168397451),(61,247614304908503967882344128534),(62,15503081502),(64,75264524642100070147481744),(65,136904701657257),(66,127008761372807),(67,36574249190831991028121632),(68,132506654941329),(69,1121528813870227601),(70,442401),(72,1040451924875722866),(73,14362787926),(74,9187564043225642696819),(75,75264155603627005279338560),(76,9187564043225643221106),(77,704545),(79,111834161732482401504288823),(82,203417369485362),(84,102262299377696),(86,517949695235383328),(89,136904701190258),(90,827043685943567028159850840137),(93,616563963406010338278819594355),(115,93695994163116321102151711),(116,5050916748231637524401333480923281),(149,1837523629186318408),(153,3357667741823068790806),(156,1121528814205984976),(163,8523233494260357783575),(186,12886147105),(187,12886081569),(197,91819019944070),(198,94018043199622),(205,131951194357894),(206,99515601338502),(218,1324114368224616454),(226,8117553800061971415155),(241,132506319429812),(260,8043645209524696244251),(264,111062755410088),(266,224307083714632),(283,16174686353),(292,35737886392352),(293,1067473522573025395),(312,203965581623328),(338,62128581705807),(391,9187564043226314358899),(425,14228750536),(432,6174670880),(447,127008761258150),(452,136903225057395),(453,131957033410763),(535,193519885656144),(563,1121530462801936498),(578,132505849667754),(591,9187564043225978830963),(595,136903762043084),(596,14832836817),(597,121510733349021),(606,136903761952921),(612,136904701288562),(627,105565598990369),(635,14295900304),(651,15504007282),(682,183),(715,131957301805228),(719,98967590625448),(745,75264524664630714949877933),(751,136905641074802),(755,134704402956403),(756,7084387479602300649504),(771,1121523315305160857),(780,432),(815,3350823),(825,3547447),(837,864791192133902366),(845,66528171720760),(859,3514703),(865,32989308665882),(868,1085495068377948360),(885,131956563345578),(890,420),(891,3514715),(893,1040455773099180166),(906,3449203),(915,428),(920,11437373169657520209951),(925,190221619118106),(954,12886179873),(987,127006881923186),(990,1017933926671949939),(1043,127003996086386),(1053,13557440685),(1063,1121523315372531878),(1066,35738087735338),(1083,3689583026114675408906),(1087,1504264403250921542),(1089,131954280898624),(1098,127558852591730),(1108,2028466291749516073564784185065478),(1115,3547423),(1135,120960977551507),(1136,1121530463808970936),(1157,62128313196576),(1174,1121528813870252205),(1185,9187564043225643245683),(1192,120410080493651),(1208,15167873163),(1217,15168282794),(1220,1121523865061326963),(1226,114912589840528),(1230,1121528813869990061),(1248,73752592532275843088703636),(1253,131956563747018),(1256,130306826453197),(1257,12765561280206010277919),(1267,127007150415986),(1272,517946396431958042),(1284,8043645209530065223712),(1290,10551893411576601034759),(1292,132506319544525),(1296,7674638256168789745799),(1306,1121528813870399654),(1314,187),(1315,413),(1324,990912328907726963),(1337,9187500967539139477657),(1341,1121528814205984944),(1373,12885540897),(1385,119859653066785),(1390,1121528813870227632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401217 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x24a008c481010d 0x1e9c3458011001e 0x1a6a007c7930526 0x1a2c007809b0902) (w 0xc3c882930f4e 0xc03e80130012 0x2072001c0090026 0x240098801013e)) (q (w 0x1e440328804801f 0x2429580131002 0x162008c0030bd6 0x4c0088259014a) (w 0x17a200ac6f50e2a 0xac403784ab10fe 0x18140cd80a31382 0x24c25380850062))) (q (q (w 0x12b41498013002a 0x241a9835500f2 0x6600187270d6e 0x5dc0ba8a210df5) (w 0x179400c815f000a 0x15141bf838b06a6 0x1b41c9859f0a82 0x165c2bd808300ce)) (q (w 0x2400180130dd6 0x1744b8818a8033 0xb401384a70086 0x157451a853f061e) (w 0x6600480030032 0x237c4b880850319 0x260c3de80691396 0x2400c8a19073a)))) (q (q (q (w 0x16f408389508033 0x1bd438a825913e2 0x4c2738010803f 0x7ac2bc801e8023) (w 0x129c05d401f8a22 0x181c53986048047 0x5d42dc84bd0b9a 0x4c008801504b2)) (q (w 0x8c0498511095a 0x1c5414980090032 0x1002008c0030dea 0x4e453d8389046e) (w 0x4c27380a8804f 0x250c24f84be8053 0x224040884e8057 0xac0e286c90952))) (q (q (w 0x8c2ae80270ae6 0x2400180130022 0x7c05440118032 0x1dd400a401f800a) (w 0x7c0498a5909c6 0x12b414980130afe 0x56008839d0032 0x1c542de82590151)) (q (w 0x274400284030dea 0x6428880150496 0x1b456e40158022 0xc0088015090a) (w 0x2b402040118012 0x44006c00d0026 0x18404f8ad2802b 0x4c37a87150136))))) (q (q (q (q (w 0xa400880198012 0x640144015802a 0x282400d80968033 0x2400980ad103a) (w 0x542cc80110006 0x3a44c440118052 0x22c25e855d012a 0x440bb81750eea)) (q (w 0xc00480150026 0x3c26882708023 0x4aa007c013103a 0x1aa00ac6ab016a) (w 0x1adc30c88b7008e 0x136c00a87930e4e 0x1c9c1b0843d0d6e 0x209440c88831216))) (q (q (w 0x2b425687b5103e 0x3600680130152 0x12740498249001d 0x179c47082b105ce) (w 0x100427b84851312 0x174c11382450416 0x16444ce83e10712 0x4c006855d125a)) (q (w 0x69400480030526 0x852006c011033e 0x7340da804b0cbe 0x39c398835f06ae) (w 0x5d43c9804d01d6 0x96440f87b50136 0x18643398a470e5e 0x220c52386dd085e)))) (q (q (q (w 0x14ac00988011032 0x3404d80030bd6 0xadc43b400f8012 0x1b0c00080450566) (w 0x1e243ce830510aa 0x5bc0b884ad0136 0x7f4007800b04b2 0x20ea000c00d0022)) (q (w 0x26741c48245132a 0x240018001125a 0x6400640018022 0x9440040018002) (w 0x1ec049400d8026 0x220c099881d0122 0x3e3da881f1032 0x403e80130049))) (q (q (w 0x51c006800f0012 0xa4c004800100fa 0x18c0ce400d8026 0x1a410887b7104e) (w 0x15c019835513ce 0x57c28b801d00f2 0x2aec0ba81770166 0x1864339807d028e)) (q (w 0xa4c0048001000a 0xc006809b0026 0xa9423f88a8800b 0x13444e98a150e76) (w 0x1bdc0028ad30412 0x209430c8727116e 0x2c04d87b5103e 0x51c009800d1576)))))) (q (q (w 0x5bc000800900fa 0x34004800100fa 0xd4c1c08098800b 0x22540f185df009e) (w 0x142ae84c908ce 0x2400180010a2e 0x5c3c740018526 0x155400080130fd6)) (q (w 0x1c01280208007 0x400987eb0f1e 0x232001c0030aaa 0x52280030002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h48 h55 h59 h61 h62 h79 h95 h97 h103 h112 h117 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4050,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),(R (R Z2059 u103 103) u112 112),(R (R Z3118 u123 123) u128 128)⟩,⟨Z394,(R u82 Z1319 82),(R u48 Z2229 48),Z3596⟩,⟨Z615,Z1502,(R u48 Z2446 48),Z3813⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1826 98),(R (R u117 Z2751 117) u125 125),Z3951⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4072,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u95 Z1160 95),Z2097,Z3321⟩,⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),Z2269,Z3649⟩,⟨Z650,(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u82 Z907 82),(R u117 Z1888 117),(R (R Z2880 u55 55) u64 64),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4108 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1222,(R u34 Z2134 34),Z3460⟩,⟨Z512,Z1406,(R Z2324 u111 111),Z3706⟩,⟨Z707,(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨Z963,(R u98 Z1942 98),Z2947,Z3998⟩⟩,⟨⟨⟨Z288,Z4131,Z288,Z288⟩,Z1265,(R Z2193 u59 59),Z3521⟩,⟨Z548,Z1438,Z2362,Z3760⟩,⟨Z778,Z1765,Z2680,Z3924⟩,⟨(R u82 Z1007 82),Z2011,Z2995,(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),Z2070,(R (R Z3122 u123 123) u128 128)⟩,⟨Z402,(R u82 Z1328 82),(R u48 Z2235 48),Z3616⟩,⟨Z621,(R u62 Z1507 62),(R (R u48 Z2456 48) u64 64),Z3827⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),(R u62 Z2768 62),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,Z2106,Z3328⟩,⟨(R u65 Z441 65),(R u95 Z1372 95),(R Z2274 u112 112),Z3665⟩,⟨Z654,(R u127 (R u95 Z1594 95) 127),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4114,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1226,(R u98 Z2151 98),Z3465⟩,⟨Z522,Z1418,(R (R Z2328 u111 111) u125 125),Z3721⟩,⟨Z720,(R u98 Z1735 98),Z2652,Z3901⟩,⟨Z970,(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨Z302,Z4147,Z302,Z302⟩,Z1277,Z2205,Z3572⟩,⟨(R Z564 u79 79),Z1447,(R (R Z2379 u112 112) u126 126),Z3764⟩,⟨(R u48 Z784 48),Z1782,Z2691,Z3930⟩,⟨Z1021,(R u48 Z2019 48),(R Z3017 u126 126),Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,(R u82 Z1109 82),Z2083,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z406,Z1337,(R u48 Z2242 48),Z3620⟩,⟨Z631,(R u62 Z1513 62),Z2488,Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),Z1850,(R u117 Z2783 117),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z184,Z4087,Z184,Z184⟩,Z1202,(R Z2114 u97 97),Z3339⟩,⟨(R u65 Z449 65),Z1394,Z2285,Z3682⟩,⟨(R Z667 u79 79),Z1618,(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨Z937,(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,(R u98 Z2160 98),Z3491⟩,⟨Z529,Z1427,(R u62 (R u48 Z2332 48) 62),Z3733⟩,⟨Z726,(R u98 Z1740 98),Z2656,(R Z3906 u103 103)⟩,⟨(R u18 Z974 18),Z1962,Z2968,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z315,Z4154,Z315,Z315⟩,Z1286,(R (R Z2219 u111 111) u123 123),Z3578⟩,⟨Z593,(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3784⟩,⟨(R u48 Z793 48),Z1799,Z2699,Z3937⟩,⟨(R u117 Z1058 117),(R u48 Z2026 48),Z3087,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4067 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),Z2091,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z420 1),Z1349,Z2257,Z3637⟩,⟨Z637,Z1532,(R Z2538 u97 97),Z3841⟩,⟨(R u82 Z901 82),(R Z1875 u53 53),Z2859,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4099,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1214,(R u34 Z2122 34),Z3439⟩,⟨Z486,Z1400,(R Z2302 u61 61),Z3688⟩,⟨Z674,(R (R Z1630 u31 31) u64 64),Z2624,Z3882⟩,⟨Z952,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1248,Z2172,Z3500⟩,⟨Z534,Z1432,(R u48 Z2342 48),Z3739⟩,⟨(R Z748 u31 31),Z1752,Z2671,(R Z3919 u79 79)⟩,⟨(R u82 Z997 82),Z1980,(R u62 Z2977 62),(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z332,Z4163,Z332,Z332⟩,(R u18 Z1299 18),Z2223,Z3589⟩,⟨Z606,(R u95 Z1487 95),(R u63 Z2398 63),Z3793⟩,⟨Z814,(R u34 Z1810 34),(R u117 Z2745 117),Z3944⟩,⟨(R u117 Z1069 117),Z2034,(R (R Z3094 u59 59) u64 64),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4051,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),Z2064,(R (R Z3119 u123 123) u128 128)⟩,⟨Z398,(R u82 Z1322 82),(R u48 Z2230 48),Z3613⟩,⟨Z616,Z1503,(R u48 Z2448 48),Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4073,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u95 Z1166 95),Z2100,Z3323⟩,⟨(R u65 Z434 65),(R u95 Z1368 95),(R Z2270 u112 112),Z3654⟩,⟨Z651,(R u127 (R u95 Z1586 95) 127),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u82 Z909 82),(R u117 Z1898 117),(R (R Z2881 u55 55) u64 64),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4110 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1223,(R u34 Z2137 34),Z3462⟩,⟨Z513,Z1407,(R (R Z2325 u111 111) u125 125),Z3716⟩,⟨Z716,(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨Z964,(R u98 Z1943 98),Z2948,Z4005⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4141,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1268,(R Z2195 u59 59),Z3524⟩,⟨Z554,Z1439,Z2364,Z3761⟩,⟨Z780,Z1769,Z2681,Z3925⟩,⟨(R u82 Z1009 82),(R u48 Z2013 48),Z3001,(R Z4030 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4057,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),Z2076,(R u62 Z3194 62)⟩,⟨Z403,(R u82 Z1329 82),(R u48 Z2236 48),Z3617⟩,⟨Z622,Z1508,(R (R u48 Z2458 48) u64 64),Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),(R u62 Z2773 62),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4079 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,Z2109,Z3333⟩,⟨(R u65 Z443 65),(R u95 Z1379 95),(R Z2275 u112 112),Z3670⟩,⟨Z663,(R u127 (R u95 Z1597 95) 127),Z2594,Z3866⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4116,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1227,(R u98 Z2152 98),Z3467⟩,⟨Z524,Z1420,Z2329,Z3722⟩,⟨Z721,(R u98 Z1736 98),Z2653,Z3902⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z4013⟩⟩,⟨⟨⟨Z305,Z4148,Z305,Z305⟩,Z1280,Z2211,Z3574⟩,⟨Z565,Z1453,(R (R Z2381 u112 112) u126 126),Z3765⟩,⟨Z785,Z1792,Z2692,Z3932⟩,⟨Z1023,(R u48 Z2020 48),Z3071,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4062,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1113 82),Z2086,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u1 Z408 1),Z1341,Z2247,Z3632⟩,⟨Z632,(R u62 Z1515 62),(R Z2511 u53 53),Z3835⟩,⟨(R u18 Z890 18),Z1852,(R u117 Z2789 117),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z185,Z4091,Z185,Z185⟩,(R Z1205 u23 23),(R Z2115 u97 97),Z3341⟩,⟨(R u65 Z450 65),Z1395,(R Z2297 u61 61),Z3683⟩,⟨(R Z668 u79 79),Z1620,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R Z938 u23 23),(R u34 Z1918 34),Z2912,Z3986⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,(R u98 Z2163 98),Z3495⟩,⟨Z530,Z1428,(R u48 Z2333 48),Z3735⟩,⟨Z729,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2664,Z3908⟩,⟨(R u18 Z981 18),Z1965,Z2969,(R Z4019 u23 23)⟩⟩,⟨⟨⟨Z318,Z4155,Z318,Z318⟩,Z1288,(R Z2220 u123 123),Z3579⟩,⟨Z595,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3787⟩,⟨(R u48 Z795 48),(R u34 Z1800 34),(R u117 Z2732 117),Z3938⟩,⟨(R u117 Z1059 117),(R u48 Z2028 48),Z3091,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4068,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),Z2093,Z3317⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2258,Z3639⟩,⟨Z638,Z1538,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R u82 Z902 82),(R Z1877 u53 53),Z2872,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4103 u103 103),Z194,Z194⟩,Z1215,(R u34 Z2125 34),Z3445⟩,⟨Z497,Z1401,Z2307,Z3691⟩,⟨Z685,(R (R Z1631 u31 31) u64 64),Z2630,Z3883⟩,⟨Z953,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨Z244,Z4127,Z244,Z244⟩,Z1251,Z2174,Z3503⟩,⟨Z541,Z1433,(R u62 (R u48 Z2343 48) 62),Z3756⟩,⟨(R Z749 u31 31),Z1753,Z2673,Z3920⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),(R u62 Z2978 62),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z353,Z4165,Z353,Z353⟩,(R u18 Z1303 18),(R u48 Z2224 48),Z3591⟩,⟨Z612,Z1490,(R u63 Z2399 63),Z3794⟩,⟨Z815,(R u34 Z1811 34),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3945⟩,⟨Z1070,Z2053,(R (R Z3096 u59 59) u64 64),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4053 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2065,(R (R Z3120 u123 123) u128 128)⟩,⟨Z400,(R u82 Z1323 82),Z2231,Z3614⟩,⟨Z617,(R u62 Z1504 62),(R u48 Z2450 48),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2753,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4075,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1178 u119 119),Z2102,Z3325⟩,⟨(R u65 Z437 65),Z1369,(R Z2271 u112 112),Z3661⟩,⟨Z652,(R u127 (R u95 Z1588 95) 127),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R u82 Z910 82),(R (R Z1900 u97 97) u103 103),(R (R Z2883 u55 55) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4111 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,(R u98 Z2145 98),Z3463⟩,⟨Z518,Z1412,(R (R Z2326 u111 111) u125 125),Z3718⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨Z966,(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4145,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1271,(R Z2196 u59 59),Z3546⟩,⟨Z558,Z1440,(R (R Z2376 u112 112) u126 126),Z3762⟩,⟨(R u48 Z781 48),Z1780,Z2682,(R Z3928 u103 103)⟩,⟨(R u82 Z1011 82),Z2014,Z3007,(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),Z2077,(R u62 Z3195 62)⟩,⟨Z404,(R u82 Z1332 82),(R u48 Z2240 48),Z3618⟩,⟨Z628,(R u62 Z1509 62),(R (R u48 Z2459 48) u64 64),Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R Z2776 u53 53),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1199,(R Z2111 u97 97),Z3335⟩,⟨(R u65 Z446 65),Z1381,Z2276,Z3671⟩,⟨Z664,(R u95 (R Z1600 u79 79) 95),Z2597,Z3868⟩,⟨Z917,(R u34 Z1911 34),(R Z2908 u119 119),Z3983⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4117,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1228,(R u98 Z2154 98),Z3488⟩,⟨Z525,Z1423,(R u48 Z2330 48),Z3724⟩,⟨Z722,(R u98 Z1737 98),Z2654,Z3903⟩,⟨(R u18 Z972 18),Z1955,Z2965,Z4014⟩⟩,⟨⟨⟨Z307,Z4149,Z307,Z307⟩,Z1282,(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨Z571,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3773⟩,⟨(R u48 Z786 48),(R (R Z1794 u97 97) u103 103),Z2696,Z3934⟩,⟨(R (R Z1046 u23 23) u53 53),Z2021,Z3085,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),Z2088,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u1 Z411 1),Z1343,Z2252,Z3633⟩,⟨Z633,(R u62 Z1516 62),(R Z2513 u53 53),Z3837⟩,⟨(R u18 Z894 18),Z1854,Z2795,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z187,Z4095,Z187,Z187⟩,Z1211,Z2117,Z3385⟩,⟨(R u65 Z452 65),Z1398,(R Z2299 u61 61),Z3684⟩,⟨(R Z670 u79 79),(R (R Z1628 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨(R Z940 u23 23),(R u34 Z1922 34),Z2922,Z3987⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,Z2166,Z3496⟩,⟨Z531,Z1429,(R u62 Z2339 62),Z3737⟩,⟨Z735,Z1746,Z2665,Z3914⟩,⟨(R u18 Z983 18),Z1971,(R u62 Z2971 62),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4156,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨Z600,(R u95 Z1484 95),(R u63 Z2394 63),Z3789⟩,⟨(R u48 Z796 48),(R u34 Z1801 34),(R u117 Z2733 117),(R Z3940 u79 79)⟩,⟨(R u117 Z1064 117),(R u48 Z2029 48),(R (R Z3092 u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4069,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),Z2094,Z3318⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),Z2259,Z3641⟩,⟨Z640,Z1540,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u82 Z903 82),(R u117 Z1886 117),Z2875,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4104 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1216,(R u34 Z2128 34),Z3446⟩,⟨Z498,Z1403,Z2311,Z3697⟩,⟨Z694,(R Z1658 u128 128),Z2636,Z3884⟩,⟨Z961,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z275,Z4129,Z275,Z275⟩,Z1254,Z2179,Z3505⟩,⟨Z542,Z1436,(R u48 Z2344 48),Z3758⟩,⟨(R Z750 u31 31),Z1763,Z2678,(R Z3922 u23 23)⟩,⟨(R u82 Z999 82),(R Z1983 u55 55),Z2989,(R Z4026 u23 23)⟩⟩,⟨⟨Z361,(R u18 Z1306 18),Z2226,Z3593⟩,⟨Z613,Z1500,(R u63 Z2401 63),Z3799⟩,⟨Z817,(R u34 Z1813 34),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3946⟩,⟨Z1076,Z2056,Z3111,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),Z2067,(R Z3121 u123 123)⟩,⟨Z401,(R u82 Z1325 82),Z2233,Z3615⟩,⟨Z618,Z1506,(R u48 Z2453 48),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),(R u62 Z2767 62),Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2103,Z3327⟩,⟨(R u65 Z440 65),Z1370,(R Z2272 u112 112),Z3663⟩,⟨Z653,(R u127 (R u95 Z1592 95) 127),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u82 Z912 82),Z1905,(R (R Z2884 u55 55) u64 64),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4112 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1225,(R u98 Z2148 98),Z3464⟩,⟨Z519,Z1413,(R Z2327 u125 125),Z3719⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),Z2647,(R Z3900 u23 23)⟩,⟨Z967,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨Z300,Z4146,Z300,Z300⟩,Z1274,Z2198,Z3553⟩,⟨(R Z559 u79 79),Z1441,(R (R Z2378 u112 112) u126 126),Z3763⟩,⟨Z783,Z1781,Z2690,Z3929⟩,⟨(R u82 Z1012 82),(R u48 Z2016 48),(R Z3016 u126 126),(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4059,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1108 82),Z2080,(R u62 Z3196 62)⟩,⟨Z405,(R u82 Z1334 82),(R u48 Z2241 48),Z3619⟩,⟨Z630,(R u62 Z1510 62),(R (R u48 Z2460 48) u64 64),Z3831⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),(R u117 Z2782 117),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z172,Z4083,Z172,Z172⟩,Z1200,(R Z2112 u97 97),Z3337⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),Z2283,Z3680⟩,⟨(R Z665 u79 79),Z1617,(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨Z926,(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1229,(R u98 Z2157 98),Z3489⟩,⟨Z528,Z1424,(R u48 Z2331 48),Z3726⟩,⟨Z723,(R u98 Z1739 98),Z2655,Z3904⟩,⟨(R u18 Z973 18),Z1959,(R u62 Z2966 62),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z309,Z4150,Z309,Z309⟩,Z1283,(R Z2218 u111 111),Z3577⟩,⟨Z588,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3774⟩,⟨(R u48 Z787 48),(R (R Z1795 u97 97) u103 103),Z2697,Z3936⟩,⟨(R u117 Z1053 117),(R u48 Z2025 48),Z3086,(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4065,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),Z2089,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u1 Z417 1),Z1344,Z2253,Z3635⟩,⟨Z634,Z1529,(R u117 Z2525 117),Z3840⟩,⟨(R u18 (R Z900 u2 2) 18),Z1867,(R Z2805 u126 126),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4097,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1212,(R u34 Z2119 34),Z3427⟩,⟨Z455,Z1399,(R Z2300 u61 61),Z3686⟩,⟨Z671,(R (R Z1629 u31 31) u64 64),Z2623,Z3881⟩,⟨Z950,Z1929,(R (R Z2933 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4125,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1247,Z2170,Z3498⟩,⟨Z532,Z1430,(R u62 (R u48 Z2341 48) 62),Z3738⟩,⟨(R Z747 u31 31),Z1751,Z2670,Z3916⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),(R u62 Z2972 62),(R (R Z4022 u23 23) u103 103)⟩⟩,⟨⟨⟨Z329,Z4162,Z329,Z329⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3585⟩,⟨Z601,(R u95 Z1485 95),(R u63 Z2396 63),Z3791⟩,⟨(R u48 Z797 48),(R u34 Z1802 34),(R u117 Z2736 117),(R Z3943 u23 23)⟩,⟨(R u117 Z1065 117),(R u48 Z2031 48),(R (R Z3093 u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4071,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u95 Z1157 95),Z2096,Z3319⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),Z2265,Z3642⟩,⟨Z643,(R Z1548 u126 126),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u82 Z906 82),Z1887,Z2878,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4106 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1218,(R u34 Z2131 34),Z3456⟩,⟨(R Z509 u66 66),Z1404,(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨Z695,(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z962,(R u98 Z1938 98),Z2946,Z3997⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,Z1259,(R Z2191 u59 59),Z3506⟩,⟨Z547,Z1437,(R u62 (R u48 Z2345 48) 62),Z3759⟩,⟨Z777,Z1764,Z2679,Z3923⟩,⟨(R u82 Z1000 82),(R Z1984 u55 55),Z2994,(R Z4027 u23 23)⟩⟩,⟨⟨Z392,(R u82 Z1316 82),(R u48 Z2228 48),Z3595⟩,⟨Z614,Z1501,(R u63 Z2402 63),Z3800⟩,⟨(R (R Z826 u79 79) u112 112),Z1824,(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3949 u103 103)⟩,⟨(R u18 Z1077 18),(R (R Z2058 u103 103) u112 112),Z3112,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
