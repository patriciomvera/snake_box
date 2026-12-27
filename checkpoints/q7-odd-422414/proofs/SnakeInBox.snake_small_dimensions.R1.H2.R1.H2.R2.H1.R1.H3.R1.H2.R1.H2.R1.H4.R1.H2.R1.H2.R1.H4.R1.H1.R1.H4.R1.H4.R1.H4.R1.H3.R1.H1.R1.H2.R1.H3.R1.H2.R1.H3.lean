import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2568861 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677319203) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12550774955) (lf 6241787981) (lf 68727329415253)) (node (node (lf 11745222795) (lf 15369502784) (lf 11745222795) (lf 11745222795)) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 3244303)) (node (lf 1253401) (lf 136901614297269) (lf 120410617757850) (lf 3162443)) (node (lf 12953297041) (lf 1581121) (lf 16712081641) (lf 3506557))) (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (lf 12684992683) (lf 62128917192777) (lf 9298276040563618513108)) (node (node (lf 3422773267) (lf 131955757547606) (lf 3422773267) (lf 3422773267)) (lf 8929061900174174208146) (lf 53332287348821) (lf 3522847)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 123709890977997) (lf 3539291)) (node (lf 1859747) (lf 11953940565911115726914) (lf 15839346858) (lf 136349106503696))) (node (node (node (lf 900812294115631238) (lf 131953073193006) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154436111) (lf 133605092925651) (lf 136905573990584)) (node (node (lf 86321931657363) (lf 138553498501216) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 123709622509781) (lf 3309875)) (node (lf 6862900449933387776138) (lf 68723570860085) (lf 9298154428528259072156) (lf 3309929)) (node (lf 30239724216359) (lf 14430036103) (lf 24562761774) (lf 136349643374616))) (node (node (node (lf 13624500363) (lf 105565599039546) (lf 13624500363) (lf 13624500363)) (lf 35737416605713) (lf 7852433491) (lf 1139544861982818492)) (node (lf 47832446984199) (lf 1515577) (lf 9150593986187843240136) (lf 3440961)) (node (lf 1302671) (lf 139100905906333) (lf 1876195) (lf 3277173)) (node (lf 7046832169) (lf 1044953874296258696) (lf 64329148424243) (lf 10603487262)))) (node (node (node (node (lf 1204363) (lf 12482723875) (lf 1204363) (lf 1204363)) (lf 12550758539) (lf 7315496973) (lf 112434676543674628493180980)) (node (node (lf 6420178585566483398790) (lf 138551351017536) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225610002451) (lf 1540279456911474710) (lf 3326229)) (node (lf 10330573028832560971784) (lf 136902151184565) (lf 68725987057755) (lf 3211601)) (node (lf 15100747921) (lf 175926223011888) (lf 16712016041) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 1728595) (lf 9298276040562678857908)) (node (node (lf 14161191059) (lf 123159932829786) (lf 14161191059) (lf 14161191059)) (lf 4094074931) (lf 66526963769431) (lf 3260709)) (node (lf 50031738707987) (lf 12685107355) (lf 121510733455517) (lf 3408225)) (node (lf 10773348927599370633250) (lf 1745101) (lf 68726792233005) (lf 95667712540696))) (node (node (node (lf 1812062219) (lf 102266795671606) (lf 1812062219) (lf 1812062219)) (lf 11879702671) (lf 133604958691475) (lf 1711436585663037532)) (node (node (lf 117108525703317) (lf 16242221170) (lf 117108525703317) (lf 117108525703317)) (lf 11437233557518980268054) (lf 136904298930391) (lf 3424567)) (node (lf 10478164998020038606860) (lf 68723839311925) (lf 193520556802136) (lf 3309933)) (node (lf 12282306727) (lf 7047028807) (lf 7584194609) (lf 100066027552796))) (node (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 62126769446929) (lf 7852499029) (lf 3195139)) (node (lf 100615985504407) (lf 35737953558553) (lf 1558296054712647754) (lf 3547567)) (node (lf 10671595673) (lf 9298023808193998979228) (lf 15638225095) (lf 3375481)) (node (lf 12416524455) (lf 14698520779) (lf 1666395090623021106) (lf 102265185058846)))) (node (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 15906480269) (lf 136905641320629)) (node (node (lf 11879456905) (lf 16107044931) (lf 11879456905) (lf 11879456905)) (lf 133602945179827) (lf 119311441748119) (lf 3522841)) (node (lf 32437673631771) (lf 136901614182553) (lf 51133398229021) (lf 3424599)) (node (lf 1008911880117485712) (lf 1581241) (lf 9150666052578913616040) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 102266258800686) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488486540) (lf 63228026216531) (lf 1693419988130267192)) (node (node (lf 12013756563) (lf 133055537627226) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 66526426882073) (lf 3211559)) (node (lf 102814874558611) (lf 12550758555) (lf 139103322218709) (lf 3514795)) (node (lf 1417385) (lf 1630279) (lf 16175177901) (lf 10201096216))) (node (node (node (lf 5033385995) (lf 119858981978166) (lf 5033385995) (lf 5033385995)) (lf 11745419407) (lf 133605361344659) (lf 139104664527069)) (node (node (lf 47830836387863) (lf 16913309820) (lf 47830836387863) (lf 47830836387863)) (lf 1396146124410372118) (lf 136903762043033) (lf 3359035)) (node (lf 8117414155484147122316) (lf 68723570745373) (lf 15101296856) (lf 3285391)) (node (lf 12282290311) (lf 5436416009) (lf 13577312604388730732592) (lf 117658213859356))) (node (node (node (lf 25840603750411) (lf 133053390143546) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849705) (lf 14832804051) (lf 3293443)) (node (lf 118209782161559) (lf 66524279136281) (lf 121510733439179) (lf 3260741)) (node (lf 10671562897) (lf 1581215) (lf 15571108038) (lf 3506553)) (node (lf 15637815465) (lf 1794251) (lf 133605898215603) (lf 119857371365406)))) (node (node (node (node (lf 2617368583) (lf 14631067738) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 1622158) (lf 139104933028053)) (node (node (lf 3422724115) (lf 119861129461846) (lf 3422724115) (lf 3422724115)) (lf 133603213598867) (lf 118761685926038) (lf 3359007)) (node (lf 32437539397643) (lf 1531963) (lf 53332555702301) (lf 3359067)) (node (lf 811043) (lf 680003) (lf 15235375275) (lf 119856431841296))) (node (node (node (lf 40134926082057) (lf 119858445107246) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 102157552558725185994768402) (lf 136905641238713)) (node (node (lf 15944596496403) (lf 15369764960) (lf 15944596496403) (lf 15944596496403)) (lf 12685058227) (lf 53332287234073) (lf 3309867)) (node (lf 120409073885339) (lf 35738222026805) (lf 139103322218653) (lf 3228003)) (node (lf 1876141) (lf 14430052551) (lf 139104396091597) (lf 10201374744))) (node (node (node (lf 11476787339) (lf 131953610063926) (lf 11476787339) (lf 11476787339)) (lf 35737416622121) (lf 1089990970954113170) (lf 139104597410012)) (node (node (lf 47832446984211) (lf 136355683172466) (lf 47832446984211) (lf 47832446984211)) (lf 12282388631) (lf 136904298930377) (lf 3522875)) (node (lf 157232243326990) (lf 139101174472885) (lf 827491) (lf 3391859)) (node (lf 3825541159) (lf 14564270279) (lf 132506990739632) (lf 131951865233436))) (node (node (node (lf 9731956871) (lf 117660629778496) (lf 9731956871) (lf 9731956871)) (lf 132503030833297) (lf 16443449557) (lf 3482023)) (node (lf 118209782145159) (lf 66524816023593) (lf 990912328639266970) (lf 3211591)) (node (lf 15101075615) (lf 1499311) (lf 15168225446) (lf 3375485)) (node (lf 32438747504683) (lf 1679437) (lf 133605831098546) (lf 131951999451166))))) (node (node (node (node (node (lf 1138823) (lf 11678277678) (lf 1138823) (lf 1138823)) (lf 11611234443) (lf 7315529805) (lf 68727329415221)) (node (node (lf 10671480967) (lf 131954281152576) (lf 10671480967) (lf 10671480967)) (lf 1466419) (lf 1761367) (lf 3178773)) (node (lf 10330573028832560988180) (lf 136902151184567) (lf 1810525) (lf 3195211)) (node (lf 15100780689) (lf 35738222010417) (lf 16175145161) (lf 3539325))) (node (node (node (lf 9597689991) (lf 16241279011) (lf 9597689991) (lf 9597689991)) (lf 11611234445) (lf 53331750363153) (lf 9298276040563618513076)) (node (node (lf 5570256915) (lf 133055269191766) (lf 5570256915) (lf 5570256915)) (lf 8929061901273685835922) (lf 66526426882133) (lf 3178789)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 139103322218715) (lf 3244381)) (node (lf 368681) (lf 1679561) (lf 129757540335786) (lf 138548129792016))) (node (node (node (lf 1138699) (lf 133052584837166) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 118211795902611) (lf 136904768684216)) (node (node (lf 99516071190675) (lf 16107044965) (lf 99516071190675) (lf 99516071190675)) (lf 16443220149) (lf 136903762043093) (lf 3326259)) (node (lf 1286173) (lf 33539064438813) (lf 9298167940976408625308) (lf 3342697)) (node (lf 30239724199943) (lf 1646665) (lf 1974385) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 12482797626) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 6241853525) (lf 1139544861982818492)) (node (lf 87421443301523) (lf 35737953558581) (lf 8265118743802991411352) (lf 3473729)) (node (lf 87421577519247) (lf 7084401006900703232156) (lf 1908965) (lf 3309941)) (node (lf 7046897705) (lf 1663051) (lf 1666395641519816786) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 12483584058) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 14832738507) (lf 112434676557187076642734132)) (node (node (lf 44533509398543) (lf 14362001475) (lf 44533509398543) (lf 44533509398543)) (lf 92484965266054652776169490) (lf 1540279456911376406) (lf 3375385)) (node (lf 12416393353) (lf 136901614280857) (lf 53332555816989) (lf 3162451)) (node (lf 15101075609) (lf 175926222979120) (lf 136905372803273) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 16912449571) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 50033618231379) (lf 2039929)) (node (node (lf 10403111059) (lf 14630559834) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 53332287348761) (lf 3309861)) (node (lf 50031738707979) (lf 103916399648939) (lf 139103053766861) (lf 3440993)) (node (lf 1384611) (lf 1876173) (lf 13429734148748914294828) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 105565330604086) (lf 2885804043) (lf 2885804043)) (lf 11745452199) (lf 133605361377491) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 16643981413) (lf 1237015) (lf 1237015)) (lf 1396146674501828646) (lf 123709622509721) (lf 3506487)) (node (lf 14832345243) (lf 68723839311917) (lf 193520556802128) (lf 3162479)) (node (lf 11342766215) (lf 4899528713) (lf 7584161873) (lf 102265050841116))) (node (node (node (lf 17043571204107) (lf 12483076154) (lf 17043571204107) (lf 17043571204107)) (lf 97318524526737) (lf 6241820693) (lf 3227907)) (node (lf 118208171548823) (lf 66524816023607) (lf 1558296054712647706) (lf 3178821)) (node (lf 10671595665) (lf 1581243) (lf 15638225063) (lf 3408249)) (node (lf 11342766217) (lf 1679563) (lf 134706483716307) (lf 105563719991326)))) (node (node (node (node (lf 1006706695) (lf 14362001443) (lf 1006706695) (lf 1006706695)) (lf 3020251149) (lf 1062970472097464460) (lf 139104664576213)) (node (node (lf 1204243) (lf 16241279043) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 118211661586583) (lf 3244315)) (node (lf 50029859676187) (lf 7084382990303170461848) (lf 68725718605853) (lf 3490135)) (node (lf 319523) (lf 1581233) (lf 15906660555) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 105564793733166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 50033618214931) (lf 1693419988130136120)) (node (node (lf 14161240211) (lf 136354072559706) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 66526963769429) (lf 3309863)) (node (lf 120407060603027) (lf 102816351084699) (lf 123709890928797) (lf 3539297)) (node (lf 1482921) (lf 1468213065706651654) (lf 16980484301) (lf 117657945423896))) (node (node (node (lf 5033517067) (lf 123157516910646) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 981902380739747986) (lf 139104664527037)) (node (node (lf 47832447000599) (lf 133057014022256) (lf 47832447000599) (lf 47832447000599)) (lf 12416639155) (lf 136904298930389) (lf 3391803)) (node (lf 1302559) (lf 139100906021045) (lf 1859683) (lf 3457393)) (node (lf 6715398561535624495238) (lf 7047159881) (lf 132507057856689) (lf 119857237147676))) (node (node (node (lf 25840603750407) (lf 136351925076026) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607919) (lf 16443416787) (lf 3326211)) (node (lf 118208171532435) (lf 35737953542169) (lf 121510733373595) (lf 3293509)) (node (lf 12953313433) (lf 1532087) (lf 15571108006) (lf 3539321)) (node (lf 15637881001) (lf 14698504331) (lf 134156727894226) (lf 123155906297886)))) (node (node (node (node (lf 4764852231) (lf 15033720928) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 13557612686) (lf 139104933028021)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 118761685827734) (lf 3408159)) (node (lf 50029725442059) (lf 33539064487963) (lf 68725987057693) (lf 3391835)) (node (lf 1368227) (lf 811075) (lf 15839543498) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 123156980039726) (lf 84122371432583) (lf 84122371432583)) (lf 3288719375) (lf 102158438002440724053245970) (lf 136904835801273)) (node (node (lf 46731190542357) (lf 131956428636256) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 66526963769369) (lf 3326251)) (node (lf 120407194820755) (lf 35738222026797) (lf 139103053717661) (lf 3309923)) (node (lf 1876149) (lf 1761479) (lf 139104396091565) (lf 15369175064))) (node (node (node (lf 13624270987) (lf 133053121708086) (lf 13624270987) (lf 13624270987)) (lf 35737416622097) (lf 1744981) (lf 139104597409980)) (node (node (lf 30238650327047) (lf 138554706460786) (lf 30238650327047) (lf 30238650327047)) (lf 100617327796375) (lf 123709622395033) (lf 3350935)) (node (lf 1288046537603203086) (lf 139101174472877) (lf 860261) (lf 3424627)) (node (lf 7046766631) (lf 15638012103) (lf 16175169712) (lf 133051376877596))) (node (node (node (lf 10671497359) (lf 119859653066816) (lf 10671497359) (lf 10671497359)) (lf 132504104607913) (lf 14564368533) (lf 3514795)) (node (lf 6715326495144419672198) (lf 66524816023577) (lf 120960977617050) (lf 3293511)) (node (lf 10537345169) (lf 1499295) (lf 1908841) (lf 3391869)) (node (lf 32438747488267) (lf 5436448843) (lf 2007157) (lf 133051511095326))))) (node (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (lf 12550791339) (lf 5436448781) (lf 68727597867061)) (node (node (lf 11745222791) (lf 133053792796736) (lf 11745222791) (lf 11745222791)) (lf 32439284441139) (lf 48934106587159) (lf 3227925)) (node (lf 84628054252196339615170568) (lf 136901614297257) (lf 53332555817045) (lf 3244363)) (node (lf 15101075613) (lf 1441187618913452080) (lf 16175145129) (lf 3383707))) (node (node (node (lf 11208302727) (lf 16241680498) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 62128917192721) (lf 9150688575524852891828)) (node (node (lf 5570453523) (lf 136353804124246) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 48934106603545) (lf 3195173)) (node (lf 50029859659787) (lf 12685107379) (lf 123709890977949) (lf 3318163)) (node (lf 434217) (lf 1745097) (lf 15168258218) (lf 86871619387416))) (node (node (node (lf 1006739467) (lf 136351119769646) (lf 1006739467) (lf 1006739467)) (lf 11879702695) (lf 133605361361107) (lf 2072701)) (node (node (lf 117108257235091) (lf 16108003440) (lf 117108257235091) (lf 117108257235091)) (lf 9002857885867424759956) (lf 119311441764505) (lf 3359031)) (node (lf 51129237069845) (lf 68723570860077) (lf 1843297) (lf 3178861)) (node (lf 10846892702916925472774) (lf 5436416071) (lf 7584194665) (lf 86871887822876))) (node (node (node (lf 42333143965709) (lf 117660227125306) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 7852466261) (lf 3162371)) (node (lf 100615582834835) (lf 66524279136309) (lf 9150593986187708924056) (lf 3506497)) (node (lf 10671579279) (lf 9298023808194401697948) (lf 1941733) (lf 3342709)) (node (lf 89464347826477860678582280) (lf 1486237360156401730) (lf 1666395641519816754) (lf 95668115193886)))) (node (node (node (node (lf 1335443) (lf 12885426211) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 15906480331) (lf 139104933028083)) (node (node (lf 9731956873) (lf 14630469699) (lf 9731956873) (lf 9731956873)) (lf 92487031301390908245950482) (lf 1540278906820018198) (lf 3424537)) (node (lf 7969822186296669536392) (lf 136902151184553) (lf 68725718605909) (lf 3359063)) (node (lf 864778000343957648) (lf 1581245) (lf 136905372803241) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 63227757764691) (lf 66528305946681)) (node (node (lf 12013723795) (lf 15369715802) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 66526426882121) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 12550824107) (lf 121510733389981) (lf 3473761)) (node (lf 1417379) (lf 1876181) (lf 16980517101) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 12214362166) (lf 5033287691) (lf 5033287691)) (lf 96218744414351) (lf 120410953375891) (lf 1711436585662906428)) (node (node (lf 17044108140563) (lf 16644874360) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501828630) (lf 136903762043081) (lf 3522871)) (node (lf 103914386186389) (lf 68723839311901) (lf 193520556769360) (lf 3211631)) (node (lf 12282355879) (lf 5973352521) (lf 7584161841) (lf 105563585773596))) (node (node (node (lf 17043571204103) (lf 15369453626) (lf 17043571204103) (lf 17043571204103)) (lf 132503030849709) (lf 7852433429) (lf 3260675)) (node (lf 100615582834823) (lf 31339772715033) (lf 1558296054712582170) (lf 3195205)) (node (lf 12953313437) (lf 1581239) (lf 15637995687) (lf 3424633)) (node (lf 15637749927) (lf 14698520779) (lf 134706483716275) (lf 10603749406)))) (node (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (lf 7315234859) (lf 1654982) (lf 139104664576181)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 133602810945683) (lf 118761685926086) (lf 3391773)) (node (lf 32437539397651) (lf 9150449853405433594008) (lf 68725987057749) (lf 3539287)) (node (lf 352291) (lf 581699) (lf 15906660523) (lf 9664225296))) (node (node (node (lf 40133315338247) (lf 11677491246) (lf 40133315338247) (lf 40133315338247)) (lf 26941189349415) (lf 63227757748243) (lf 1693419987324829752)) (node (node (lf 14161436819) (lf 138553095848026) (lf 14161436819) (lf 14161436819)) (lf 7852236853) (lf 53332287332377) (lf 3408169)) (node (lf 102814874558603) (lf 846779546229620890) (lf 139103322218701) (lf 3162467)) (node (lf 1876137) (lf 14430052551) (lf 16980484269) (lf 119856968712216))) (node (node (node (lf 13624254603) (lf 12214640694) (lf 13624254603) (lf 13624254603)) (lf 1450033) (lf 1089988771796639890) (lf 139104664395965)) (node (node (lf 30238650327059) (lf 136355548954736) (lf 30238650327059) (lf 30238650327059)) (lf 12416639143) (lf 123709622493337) (lf 3440955)) (node (lf 157232243359766) (lf 139100906021037) (lf 1594329250314862626) (lf 3482023)) (node (lf 1384489) (lf 7047028745) (lf 16175169768) (lf 123155772080156))) (node (node (node (lf 9961448974183116652550) (lf 138550948364346) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 132503030849681) (lf 14295916693) (lf 3350935)) (node (lf 118209782145171) (lf 66524816023605) (lf 120410684874907) (lf 3342661)) (node (lf 15100797081) (lf 1532079) (lf 127558517047462) (lf 3187075)) (node (lf 15637749897) (lf 1663115) (lf 134156727894194) (lf 10604027934)))) (node (node (node (node (lf 2617434119) (lf 1876131) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 62128917192781) (lf 136905641074869)) (node (node (lf 3422740499) (lf 14362124374) (lf 3422740499) (lf 3422740499)) (lf 8929061901273753084066) (lf 118211594469526) (lf 3440927)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 105181121531399715324264476) (lf 3440987)) (node (lf 1400995) (lf 630857) (lf 15839543466) (lf 131951059927056))) (node (node (node (lf 110511187435657) (lf 11677769774) (lf 110511187435657) (lf 110511187435657)) (lf 3154468903) (lf 102158438020455122562727954) (lf 136905574121688)) (node (node (lf 10182981059645284720658) (lf 133055940280416) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443154611) (lf 66526426767385) (lf 3162419)) (node (lf 120407194820747) (lf 35738222026781) (lf 139103053652125) (lf 3342691)) (node (lf 1026919682631073954) (lf 14430036103) (lf 9298240007367613317292) (lf 131951596797976))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (lf 62126769446959) (lf 5973385299) (lf 139104597278908)) (node (node (lf 47830836371463) (lf 138555109113976) (lf 47830836371463) (lf 47830836371463)) (lf 12282290327) (lf 136904298930329) (lf 3375425)) (node (lf 1302683) (lf 139101174472861) (lf 893029) (lf 3506547)) (node (lf 3825606697) (lf 15638143177) (lf 16175136944) (lf 136349911810076))) (node (node (node (lf 11745239183) (lf 123158187999296) (lf 11745239183) (lf 11745239183)) (lf 132503030800529) (lf 16443482325) (lf 3547567)) (node (lf 7895918115861830975622) (lf 66524279021593) (lf 120960977551514) (lf 3342663)) (node (lf 12953297049) (lf 1433759) (lf 66528037642313) (lf 3416479)) (node (lf 10994466657705893576714) (lf 6241755211) (lf 68727597867123) (lf 136350046027806))))) (node (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (lf 11745452171) (lf 7315628109) (lf 112434528969722038816768052)) (node (node (lf 11745353871) (lf 136352327729216) (lf 11745353871) (lf 11745353871)) (lf 63225878470707) (lf 1540279456911474758) (lf 3277077)) (node (lf 10330573028832560988168) (lf 136901614297241) (lf 53332555817037) (lf 3342667)) (node (lf 12953264273) (lf 175926223011896) (lf 16712016073) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 16643981347) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 12396716465226405969936) (lf 9298262528114529304756)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 53332287348809) (lf 3227941)) (node (lf 50031738740763) (lf 12685107371) (lf 139103053766869) (lf 3375457)) (node (lf 434221) (lf 1876169) (lf 1941613) (lf 10200834072))) (node (node (node (lf 2885787659) (lf 138550143057966) (lf 2885787659) (lf 2885787659)) (lf 97318524477583) (lf 120410819158163) (lf 68727329235005)) (node (node (lf 99516339658901) (lf 16241279077) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 123709622509769) (lf 3408183)) (node (lf 10478164998020038606868) (lf 68723570860061) (lf 1585320401323098192) (lf 3244397)) (node (lf 11745435815) (lf 5973286983) (lf 7584194641) (lf 95667980976156))) (node (node (node (lf 918828891648401546) (lf 119859250413626) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446953) (lf 5973385237) (lf 3187075)) (node (lf 118207768879251) (lf 35737953558569) (lf 1794139) (lf 3522881)) (node (lf 10671546511) (lf 9298023808194401632412) (lf 2007269) (lf 3252619)) (node (lf 11879653543) (lf 1486229663507824650) (lf 1666395641519685682) (lf 100066161770526)))) (node (node (node (node (lf 89070240874630) (lf 12886237248) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 15906611405) (lf 136905641320661)) (node (node (lf 11879456911) (lf 15033172035) (lf 11879456911) (lf 11879456911)) (lf 92487031319405306755432466) (lf 119311441748167) (lf 3490073)) (node (lf 1269787) (lf 136902151184537) (lf 68725718605901) (lf 3408215)) (node (lf 1008911880251703440) (lf 12953526449) (lf 132506789159081) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 100067235512366) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 63228026200147) (lf 1693419988130267224)) (node (node (lf 14161207443) (lf 131956025983066) (lf 14161207443) (lf 14161207443)) (lf 3825639445) (lf 48934106505241) (lf 3162407)) (node (lf 120407194837147) (lf 12550824091) (lf 139103053766813) (lf 3490145)) (node (lf 1482915) (lf 125358554317000) (lf 16175177933) (lf 105563317338136))) (node (node (node (lf 2885902347) (lf 117659958689846) (lf 2885902347) (lf 2885902347)) (lf 11745452175) (lf 133605092909203) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 16912449637) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501730326) (lf 119311441666201) (lf 3211577)) (node (lf 12684861581) (lf 68723570810909) (lf 15101305049) (lf 3244399)) (node (lf 11745419399) (lf 7047094345) (lf 7583965233) (lf 10469531676))) (node (node (node (lf 25840603766799) (lf 131953878499386) (lf 25840603766799) (lf 25840603766799)) (lf 97318524493969) (lf 14564368595) (lf 3285391)) (node (lf 118207768879239) (lf 66524279136297) (lf 1558295504352788506) (lf 3227973)) (node (lf 15100797085) (lf 1581231) (lf 15235342503) (lf 3449251)) (node (lf 12416589993) (lf 13758980235) (lf 134706483585203) (lf 117658348077086)))) (node (node (node (node (lf 1543626759) (lf 14630469667) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 1654926) (lf 134706483601589)) (node (node (lf 1812111379) (lf 16912449603) (lf 1812111379) (lf 1812111379)) (lf 133602945163411) (lf 972895731106496662) (lf 3490077)) (node (lf 50029725442067) (lf 9150449853405433495704) (lf 68725987057741) (lf 3293529)) (node (lf 417827) (lf 614467) (lf 15906463915) (lf 117657408552976))) (node (node (node (lf 22541666230281) (lf 117659421818926) (lf 22541666230281) (lf 22541666230281)) (lf 3288719403) (lf 63228026183699) (lf 136905641238745)) (node (node (lf 1220629) (lf 15033213024) (lf 1220629) (lf 1220629)) (lf 12416622771) (lf 66526963769417) (lf 3244331)) (node (lf 120407060603019) (lf 1548349) (lf 123709890863261) (lf 3195235)) (node (lf 1482925) (lf 1646791) (lf 15906480301) (lf 123155503644696))) (node (node (node (lf 10403045515) (lf 15369420854) (lf 10403045515) (lf 10403045515)) (lf 35737416622125) (lf 1089990970819895442) (lf 139104127525053)) (node (node (lf 47830836371475) (lf 138554572243056) (lf 47830836371475) (lf 47830836371475)) (lf 12282388647) (lf 136903762026649) (lf 3506491)) (node (lf 157232243359758) (lf 139100906021021) (lf 1990883) (lf 3359091)) (node (lf 3288670247) (lf 99135754527527676485877768) (lf 132506990739632) (lf 15369207836))) (node (node (node (lf 9731956875) (lf 12885450816) (lf 9731956875) (lf 9731956875)) (lf 132504104607917) (lf 14832836821) (lf 3449251)) (node (lf 118208171532423) (lf 35737953443865) (lf 120960977617098) (lf 3162439)) (node (lf 15100797073) (lf 1532063) (lf 15570878630) (lf 3219847)) (node (lf 1400875) (lf 14698504331) (lf 134156727763122) (lf 15369224222)))) (node (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 53331750395921) (lf 139104664330421)) (node (node (lf 5570224147) (lf 15369683030) (lf 5570224147) (lf 5570224147)) (lf 8929043885775664726162) (lf 1777753) (lf 3490079)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 123709890978005) (lf 3490139)) (node (lf 1466531) (lf 696393) (lf 129757540335786) (lf 133050571571216))) (node (node (node (lf 756688309946753158) (lf 15369355310) (lf 756688309946753158) (lf 756688309946753158)) (lf 3154468879) (lf 120410953392339) (lf 136905574121656)) (node (node (lf 10182981059645553156114) (lf 136354475212896) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685090997) (lf 103972048106303450790821912) (lf 3277107)) (node (lf 120409073868947) (lf 68723839311931) (lf 8265136760400524181660) (lf 3211625)) (node (lf 1368103) (lf 1630343) (lf 925743) (lf 133051108442136))) (node (node (node (lf 13624369291) (lf 138550679928886) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 6241820755) (lf 139104060407996)) (node (lf 47832447049751) (lf 828762948696850582) (lf 136903761928345) (lf 3408193)) (node (lf 1302679) (lf 139100905971869) (lf 958565) (lf 3539315)) (node (lf 3288670217) (lf 15638012041) (lf 1990771) (lf 138548935098396))) (node (node (node (lf 10671480971) (lf 12885729344) (lf 10671480971) (lf 10671480971)) (lf 132504104607889) (lf 16443416725) (lf 3383707)) (node (lf 7896026205551422750854) (lf 94298575369917379513745432) (lf 990912328639266970) (lf 3457353)) (node (lf 15100780697) (lf 864793395251757214) (lf 13282160193960214593576) (lf 3441021)) (node (lf 11745468587) (lf 7315497035) (lf 66528306159701) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97e12f82691065 0x97c3c6825d0f25 0x237e3c2869884bf 0x238e0aa88e18dba) (w 0xe22472c7850db9 0x12ec3de48e791c2 0x552474c8d51176 0x16404448eb824e)) (q (w 0x23be03e841691db 0xe2c373c67d0dcd 0xe2c33d86e491e3 0x1dbc3b648f38d3e) (w 0x18c447bc6e111eb 0x21a247dc38b11f3 0x155c2b848fd824e 0x240626783ae91ff))) (q (q (w 0x1db4481c76f0e55 0x241646f87268edb 0x18ca483c7850ed1 0x24142a6490985f6) (w 0x24363c286d09217 0x10943c5490f8e4e 0x1c9435549118ff2 0xe84489c1a90de6)) (q (w 0x245e4858154922b 0x1b1248cc5bf106d 0xfc427b4907920e 0x24760f685909237) (w 0x1a8248fc0270831 0x49c0ab86a18cfa 0x22bc28587d89243 0x24961d8841a9247)))) (q (q (q (w 0x1f62493c0df11d5 0xec420c4929867a 0x24b61d884869257 0x24be3f282050fd1) (w 0x126a498c4250a99 0x49c0ab493381de 0x67c14c800e926b 0x1af63ba86bc926f)) (q (w 0x24e60d4828d0d46 0xe1249dc2eb0595 0xb04314493d867e 0x25060678158927f) (w 0x196a4a1c2b70535 0x1b724a2c221044a 0x252618e8947921a 0x5624a5c33f070e))) (q (q (w 0x5fc43e494d8d3a 0x148c444494f82fa 0x17524a8c87b10fa 0x1d9c34249538b5a) (w 0x1c8c3b386ee8d0b 0x7342b947238742 0x255e268864292ab 0x5624acc60d0bed)) (q (w 0x1ca24adc38911c2 0x152c4aec77b0efa 0xdc41b787e492bf 0x258e0bf87f292c3) (w 0x20ba4b2c815001d 0x19fc3bc4967810e 0x1cbe398872e92d3 0x25b62a5896b8dca))))) (q (q (q (q (w 0xb3c33bc6770d91 0x1a664b4869892df 0x1b7a4b8c9050a95 0xe244b9c77b0efa) (w 0x25de3c2871892eb 0x19ec36b49798e4e 0x1b4e3be86d292f7 0x25ec38f497d8d36)) (q (w 0x206640c800e92f7 0x3a4bfc9770ef1 0x203c0074981905a 0x206e40d800e901f) (w 0x1faa405c80b001d 0xeec20a49838316 0x14d429883ae930b 0x14ac1f484fc930f))) (q (q (w 0x240626289009313 0x3a4c5c96b0711 0x1b1240ec3af103a 0x23dc319498d8f0a) (w 0x26464c686dc931f 0x19ec3654993859e 0x265e34f82cf132b 0x26662b285670cb1)) (q (w 0x1a744cdc76f0e21 0x1c324cfc48b133b 0x268e3b489a18f0a 0x3a4d2c6770d39) (w 0xbac4524807900e 0xeba4d3c879109e 0x12a442e49a98a56 0x1c9a4d5c853109e)))) (q (q (q (w 0x1df43bd49ad9342 0x19ee33d869e935f 0x1c3234fc4d10c81 0xbac45f470d91ca) (w 0x1afa4d8c85310fa 0x19be354828f0cde 0x205644f88150379 0x196a4d9c6eb0741)) (q (w 0x6f24dac5650ace 0x15fa416c8d1105a 0x19d435649b78b7e 0xabc48946758352) (w 0x183432042af8742 0x15842b385f48d5b 0x26e610285a09227 0x1b1a4ddc0b1001d))) (q (q (w 0xb4418f89bd8da6 0x270630685f4937f 0x16724e1c05d001d 0x4ec00749c58aae) (w 0x27263be871a938f 0x273627589cb8e1e 0x13aa4e7c58111ad 0x160445049d18862)) (q (w 0x27562dc85da93a7 0x1b26364876f1299 0x106420a805b0111 0x275e4cf8158929b) (w 0x15da4ecc7e5106e 0xcf43ef49db839a 0xcf443849dd867e 0xd3442349df8fb6)))))) (q (q (q (q (q (w 0x23cc0ac49e18f8e 0x2796401800e93c7 0x279e2b085670be5 0xfac0ff85b70b3d) (w 0x131422184988b3f 0x79c0f685dc898b 0x158c2b3863e93d3 0x27b61ee85dc93d7)) (q (w 0x211233cc6790ea5 0x22a23a9c8370952 0x27be3ea88c10a26 0x27c6110822d0b41) (w 0xc524f9c3bf0831 0xe2a18ac3170366 0x1dbc3ad431784b6 0x27d63c287568eb7))) (q (q (w 0x7bc14049f78dba 0x27ee4b9838693f3 0x27f63ac877d0d8d 0x1da24b4c9690ead) (w 0x1b741c349ff921a 0x280e4a3831e9403 0x1a8c502c7750cc9 0x18c2503c1a90002)) (q (w 0x17fc3194a098af6 0x282e25d86328bff 0x1d62506c5fd0ff9 0x1d5c2f247598efa) (w 0x28343ff47578cfe 0x199c3328000941b 0x19fc36282cc8ccb 0x1b1601784188ccf)))) (q (q (q (w 0x18d2507c5fd0bcd 0x150a508c2cf120e 0xbac3e04a1388e2 0x251c1c34a1585d2) (w 0x28664a38320942f 0x286e41782eb1065 0x282a33ec67d0db1 0x24343bc46d985e2)) (q (w 0x17402f85a49417 0x287e1f8841a943b 0x288602c805b0b49 0x1672511c2eb0715) (w 0x17ec2f24a258b5a 0x28a62fd8658944f 0x28ae2fd83370cb9 0x1faa516c5ad0cb1))) (q (q (w 0xa1c2f44a2f85d6 0x149e29389a89463 0x264416649a989ee 0x26f418e4a33870e) (w 0x197c1618658937b 0x28de143831e946b 0x175251cc5830ba9 0x11f432f4a3b8b4e)) (q (w 0x1c2e3ba870a947b 0x1dd43804a3f8dd6 0x271e4e388b28e03 0x18d2520c3f10a01) (w 0x15ec2ba4a438af6 0x210412d879c948b 0x2926119825d148f 0x221a523c25f148d))))) (q (q (q (q (w 0xedc20c4a4b85e2 0xed426083ae949b 0x126a527c49d0932 0x294e2638a51876a) (w 0x295623784710aa1 0x112c2804a57875e 0x296e1dd841a94b3 0xeba52ec52109f9)) (q (w 0x148427b4a5f8a42 0x298e1a387cc94c3 0x105a532c477075d 0x131c1d74a67810e) (w 0xef424e4a698982 0x29b626c83ae94d7 0xeba537c3d9075d 0xb043134a7188e2))) (q (q (w 0x297a539c63d0c86 0x12c43194a5f8a3e 0x19fc3bc864e94eb 0x450286ea8cff) (w 0xb0c3144a058742 0x6ac00746558caa 0x29de19b865e8357 0x1f4253cc4790cb1)) (q (w 0x1ea253dc899023a 0x152253ec82f05d2 0x11f42f9498b9316 0x2a0622284fb14ff) (w 0x1522541c3f10829 0x7cc3204a858956 0x1bc3c74a878c7a 0x19be33781a89513)))) (q (q (q (w 0x1522545c99d0911 0x2a3e0aa8a8d920a 0x1a6a548c0d102a9 0x25f40ab4a938efa) (w 0x17ca54ac33f063e 0x25f41904a978aae 0x2a6e36482cc9533 0x196415f822d0379)) (q (w 0xe1a54ec641150e 0x263c1c34a9f869a 0x13a433f8718931f 0x2a8613d85d68cff) (w 0x1532551c5810bb9 0x1c6a552c48b135a 0x13b44758a939526 0x13541d74aa7824e))) (q (q (w 0x15ec2ee4aa989b6 0x18d4556c2551557 0x29b2557c2fb0716 0x242c0ab4a6d89a6) (w 0x2ac608881549217 0x2a4406884ab133d 0x2ad61dd849c9567 0x105a55bc50909d9)) (q (w 0x2aee02f8ab980ae 0x13ac55ec9790a91 0x178c398875c957f 0x1b6c3834ac18e3e) (w 0x2b0e00083e70ce6 0xfac562c5b30b35 0x6f42d88590958f 0x1c4a564c6170c1e))))))) (q (q (q (q (q (q (w 0x26941664995932a 0x1522566c1551597 0x562388c7111206 0x2b3e2448903933a) (w 0x37c4cfc99f02a9 0x2b4e2c2857295a3 0x5443e34ad58392 0x19243258513066e)) (q (w 0x1df4394854895af 0x14243248ad98ef6 0x211c1ab87c695b7 0x211a56ec5090a16) (w 0x2b7e2fd861315b6 0x2b4a37ac6f50741 0x2b4e0de85bd0396 0x15c4570c0310ae5))) (q (q (w 0x184c56981b11592 0xea42ab85f30c2e 0x2b8e2a8883a95a7 0x193a078c0f10f51) (w 0x1a420b497392e6 0x20cc19f883095cb 0x2b9e3f2896106ee 0x1c4a574c7270a95)) (q (w 0x82449b47138e62 0xa6c004820a8413 0x2bb61fa800e95d7 0x2a7a577c75315c5) (w 0x1b32578c7330dce 0xec420a46cd8dd2 0x105c015841495e7 0xef4013841a95eb)))) (q (q (q (w 0x2b7c5714af794d6 0x2b7e577847d08f2 0xc7a571caf10a91 0x261c32e4aef868e) (w 0xcce199820a95e3 0x16f40de8ad50535 0x2be62ab82250412 0x74a57dc2d1105d)) (q (w 0x155c564857305b6 0xb640df8afa85b7 0x6c42de85850ae6 0x1dec3be86c705b6) (w 0x169402a805f15ae 0x32c056800f15f2 0x2b4c1d485a70932 0x185c2fd8803107e))) (q (q (w 0xa0c23e847f08f2 0x17cc30988470bf2 0x169c41c8adf0aae 0x17cc307847d08f2) (w 0x17c4dd42d98aae 0x11f416c8a8109ee 0x155c56985f30bf2 0x1f9216cc83f1006)) (q (w 0xdb441942db80f6 0x164104820a9377 0xcce02e83329593 0xc40e4820915d5) (w 0x18a42c485710ae6 0x17e42d282bd037a 0x16cc2db85570be6 0x200c16c83af081a))))) (q (q (q (q (w 0x10942a542d9907e 0x2b7e4bc854a95a7 0x5524afc95f0c9d 0x103c2a84aeb81be) (w 0x110426483af15f3 0x1cd43ba86ea95f7 0xf8c33f46eb8742 0x1f1c4f085a50a26)) (q (w 0x2bfe392876295fb 0x2c061d086090de6 0x1cac581c99b0911 0x15cc0f48642960b) (w 0x16dc0de4b078b12 0x2c262398611075e 0x2c2e2ab8b070c82 0x16dc004820b0b49))) (q (q (w 0x2c361d78453081a 0x2c3e2c481c90ae5 0x2c4630882910be9 0x11bc2388a9d0cb9) (w 0x2a762d9860d075e 0x20e422889c309f9 0x15cc2d281cb15b6 0x211c2c4840d081e)) (q (w 0x11cc3068b09075e 0x169c41f88030bf6 0x26124e1c55705b2 0x2c4e1d78453081a) (w 0x270c2fa80b5107e 0x1bea58ac2d90aae 0x7c1d9860715fe 0x121c2448421056a)))) (q (q (q (w 0x1de438785470c92 0x1c6c3c2877d0e4e 0xf8c274867f0e32 0x16f441b82250b4a) (w 0x2c541d4845b0882 0x20f441a84e70a12 0x10a42d385df107e 0x18ac420855705b2)) (q (w 0xccc27e46fb8c8a 0x103420785b70b4a 0xcce2ab8445075e 0x270c37d85f51072) (w 0xb6454e88470aae 0x276237dc803107e 0xec420b80df00d2 0xddc2b8882f0fca))) (q (q (w 0x2c342c48b0f081a 0x200c2398b09075e 0x2bec41b84e70aae 0x19fa38dc83f05b2) (w 0xf8c3e389e10a26 0xc4c2d2883302fe 0x6dc112839105a6 0x11bc2de8b071616)) (q (w 0x17d405a84530752 0x10a42d384e70e36 0x200c54e88470aae 0xb6437d883b15f6) (w 0xcc410546fb907e 0x16dc2d284fd00ba 0x11141d7840d081e 0x20fc40186fb1072)))))) (q (q (q (q (q (w 0xe82198c55705b2 0x129c25086ef8dde 0xeec38288370ece 0x13a4275805107ce) (w 0xfe42b887850e32 0x19241d785890ef2 0x20d42fd84731612 0x155c21485a7107a)) (q (w 0xb6454e88470a12 0x2c4a37dc803107e 0xb6405a883f09ce 0xe8420e854a8e37) (w 0x181c3b087510de2 0x1c9c3bc8649056a 0x13a433f87190f0a 0x89425385a507c6))) (q (q (w 0x116c22085bd106e 0x1bec2fa871b0752 0x177c41e88350a12 0x21042ab84290b4e) (w 0x2a7442383310c56 0x1bee401883f05b2 0x8bc419815115f9 0xdac197832d064a)) (q (w 0xa6c0de847508e2 0x2d416982b708a6 0x2c1c5858b090bea 0x139c37d883b15f6) (w 0x211c2ab84290b4e 0x200c41f82d9153a 0x3a169c331093e 0x162402e85730396)))) (q (q (q (w 0x103c58485a509fa 0xccc1d785f5081a 0xb4c41c844508a2 0x155c16c883f1006) (w 0xcc62fd8ada85a7 0x13a237dc7270a91 0xcc4423471b957a 0x2d44c284528663)) (q (w 0x155c27383310bea 0x724104829a8663 0xcc44c287529387 0x20fc1d7840d0b66) (w 0xcc616982d90b4e 0x15c42b9803115d9 0x6c411285910b4a 0xa441df81d2953b))) (q (q (w 0x16440de85710ae6 0x15cc1df89c2957b 0x270e0d985570ae2 0x72c576c3bf0af1) (w 0x105a57dc3f5001e 0x15e41df8ac99592 0x155c2d289c303da 0x2a742ab8abd15f6)) (q (w 0xcc422484730bea 0x155c16c883f1006 0x24742bc433185a6 0x17ec56b491d8ae2) (w 0x2d405488470bea 0x16cc20784110166 0x169c41f83af08a6 0x270e273855705b2))))) (q (q (q (q (w 0x13f402e8af5001d 0x10342d2840f08a2 0x20e42ab8445075e 0x20fc16c88030662) (w 0x2a7624f85508663 0x1dec3be870f090e 0x10a41d789c3081e 0xeec41b83b105b2)) (q (w 0x155c48e83311076 0xb6452a82d3107e 0x2b82198c3311076 0x1740d9800f0b22) (w 0x17d42d284fd0c52 0xccc20685b3081e 0x20e42228451075e 0x200c169891d0662))) (q (q (w 0xb4e2ab82d9107e 0x1692198c5810c79 0x155c00783f51592 0x15e401484188667) (w 0x155c199877b877e 0x11cc2fa85b11006 0xb4c2d783af0892 0xb4e2ab82d9107e)) (q (w 0xc8c16cc12715cd 0x183432c4333863a 0x29561f185a09387 0xfb45304abd83ee) (w 0x2b2609384ec94c3 0x18a2379c6f30741 0x2b5e2f985f9057a 0x18ba570c2fb070d)))) (q (q (q (w 0x28fc1d04ae78eda 0x20c41b9882e947f 0x2bf61c4883295f7 0x7dc19683331061) (w 0x1cc438f43338506 0x20c41bb87e495ff 0x1c6647287189613 0x2c22472c0df0599)) (q (w 0x105a584c113023a 0x2c362d08b0b80b2 0x3c2487c90f063d 0x3c64198a1b05f6) (w 0x2c4e30985310cb1 0x142458ac659108d 0x37c4174b178a06 0xcac110820a9633))) (q (q (w 0x11e423e85509637 0xfac1d74b1d8be6 0x166c41f8b1d163f 0x18ba58ec2d30aae) (w 0xb6455b4b218af6 0x1cc43bc871f0c9a 0x20c436886d70f0a 0xb66284832d0666)) (q (w 0x20e2199c3bb0929 0x184c42383f105b2 0x17cc2fc85fb138a 0xb4c2ab859b07c6) (w 0x1932368cb1d1076 0xb64423471f9416 0xfb420588390cbe 0x2c7441d86d1075e)))))))) (q (q (q (q (q (q (q (w 0xf8c2f985fb107e 0x17e42cd80611636 0x200c16989c50aae 0x1b462c085d485b3) (w 0x74a150c19f0541 0x159c31041d38336 0x18962b386248c43 0xa7a313c5670c4d)) (q (w 0x674105429f833e 0xa8e0cf82a28417 0xa72311c5670c45 0x67c14d429d833e) (w 0x1e162b3893e8537 0x1642314c5670c51 0x15942de45918ac6 0x200e0cf89428b7b))) (q (q (w 0x195249fc381148d 0x67c58d465588fa 0x7f60ca81fc9287 0x18222bfc55b0afd) (w 0xe5c1f246098abe 0xf9e1cb83e687cb 0x181a305c55f0c15 0x65c14746078abe)) (q (w 0xa360cb828c851f 0x16aa145c1970515 0xe6421e45ab8aba 0x10e61cc8438887b) (w 0x71221dc3990875 0xe541d941c58326 0x15560cc85548767 0x13124dbc55b136d)))) (q (q (q (w 0x20a44e344c581ce 0x24e60cb8938938f 0x2523c3971585 0x19cc00046718ce2) (w 0x19a633480008ce7 0x2335c66b0001 0x1a8c0d440018cda 0x1a8e35281a88cdb)) (q (w 0x6a2352c6a70351 0x1aac0d446a78d52 0x79635a81e48353 0xe82354c6ed0741) (w 0x1bfc1eb43a18de2 0x1aae3a785c087af 0x170235ac74d0b81 0x1df434a45c18e96))) (q (q (w 0x1a363b7868c8d2b 0x1a3a1ebc75507ad 0x1cc434b468f8e62 0x1a4637486908d2f) (w 0x1bda374c7750e69 0x1dd435746ed8eea 0x17063ba85c08d5f 0x1c0a378c7770e6d)) (q (w 0x1ddc33446f78eee 0x1a8e3bb86a28cd3 0x1ce2354c7770d51 0x1d9c33546ff8ece) (w 0x1a963b386a48cd7 0x2377c7670ddd 0x1d4435340018ea2 0xe863a883a08d4f))))) (q (q (q (q (w 0x19c2381c7250e2d 0x1c9437946718e4a 0x1a2636d86888de7 0x1b0a35dc6db0d75) (w 0x1b6c33946c38db6 0x66e0cd800e8ce7 0x3a0d7c1af001d 0x67400741a18342)) (q (w 0x67e0cf800e833b 0x3a0d6c1ad001d 0x1f8c00746db9022 0x1c96412800e8e2f) (w 0x3a398c821001d 0x1c0de400f9052 0x2e00581bc800f 0x1552006c00d0379))) (q (q (w 0x19520dec5590736 0xfac52b45558ace 0x155c2cd883f05b2 0x1b4c18f465585a6) (w 0x1cde08e8aee8e6b 0x1ce60058007033d 0x2a7a3a5c33d070d 0x2d42fa474d85f6)) (q (w 0xbec1c5474f88a6 0x1d5637383888ea3 0x55a3b3c37b0fc9 0x19c4360476f9526) (w 0x18cc4d184888eeb 0x1cd639a869a8eef 0x29fa3bec11315d5 0x11cc2fc47e388e2)))) (q (q (q (w 0x55c3f248118bea 0x209654984ee9043 0x13b2414c34b0ce9 0x144c08e864f12fe) (w 0xec448e4a57868e 0x2b0e19f8ae094ff 0xe22570c4291569 0x19cc39e4aef92e6)) (q (w 0x193c34c81569637 0x24b6214892c8d33 0x2c761c588f70c69 0x176c2ea82550af6) (w 0x2c961c985da9647 0x2c006800713c9 0x1f1c0898a90964f 0x2ca60c581850f52))) (q (q (w 0x2bba4ecc0d113b1 0x17542ee85a704aa 0x12c45814b2b8b02 0xdb458c4b038d3a) (w 0x3e44f24b1992c2 0x25a43244b2d81ea 0x1b9c1c34b2f8bc6 0x2cce4bf84ea9663)) (q (w 0x34427589cb0911 0x13aa59ac4310962 0x3c41c34b379612 0xd1c3bc864c81e3) (w 0xdac275883112ee 0xccc41b4b399612 0x126259ccb390862 0x2cdc218883701e2)))))) (q (q (q (q (q (w 0x1e0c3bc86e712ee 0x2ce441989e10c9a 0x140c42385fd0f8e 0x11dc32a8843108a) (w 0x147c41c853308e2 0x3c641f83af0a62 0x13aa3bbc0d30eed 0x20cc5848a9f0e32)) (q (w 0x1c6621882e10722 0x20cc3f288e3153d 0x32c584839102be 0xb8438c8837149e) (w 0x140c32a88430c82 0x211c28f883908e2 0x11dc29987c70a62 0x3c441f83af08fa))) (q (q (w 0xe4654984ea81e3 0x1f943d481131522 0x193228fc1790316 0x14c61a3811d1666) (w 0x193439b85e109d5 0x2cce47083868e33 0xe2a59bc3731061 0xbec06884890e1a)) (q (w 0x20cc3d487e50962 0x6140bf816f04be 0xdec4174b398306 0x3c42a84b3b8fca) (w 0x2cfe1438acc967b 0xd344bac9750c99 0x19725a0c5fd0a26 0x8942de4b4386ae)))) (q (q (q (w 0x166c5a3c5a5168b 0x1b9c3a687a89693 0x193412f87830312 0x20cc289834d1682) (w 0x344581474d8bfa 0x1f942188b291607 0x2ca60c587a902f2 0x1dda5a5c0d30911)) (q (w 0x34c59d477785e2 0x1b744d0848901a2 0xbec32e8337070e 0x2ca43a68833108e) (w 0x21042188b390f8e 0x135423c88370f52 0xebc59e849f0982 0x210c42280f1107e))) (q (q (w 0x17ec2f14b398caa 0x1d025a6c5531677 0xcfc59b4b4f8de6 0x17f43bb898f105e) (w 0x28ac3194b3785f6 0x26843738769070e 0x1bcc3a44b518e2a 0x2d5610e8b538b56)) (q (w 0x1cfe351873f0afd 0x211a58dcb1b0379 0xbec5918b370b5a 0x1ea42188b291066) (w 0x127c26084d5106e 0x20fc1d78b39167a 0x130632a8843108a 0x13f2594c05b13c9))))) (q (q (q (q (w 0x1a44954b3787e2 0x2bd44f24b398916 0x18ca27ac4f51576 0x2bea5abc2cd0bc2) (w 0x1b745574b5981be 0x2abe34e88df11ea 0x2cf45adc46f1235 0x20fc1d784c11072)) (q (w 0xffc52344c181e2 0x14c62898530967b 0x19742da82bf164d 0x186454386410cb2) (w 0x134c2a84b5d907e 0x20fc1d784c101e2 0x130608784fa81e3 0x2d225afc6190cb1))) (q (q (w 0x43c5754b4987e2 0xb842fd864096c3 0x144c08e871896c7 0x44c28984ea8e33) (w 0x17ec2fe8b1496cb 0x2d9e161865e962b 0x13a25b4c2c30c49 0xac24e4ac19582)) (q (w 0x19645b4865e96d7 0x1b94397854c96d3 0x2c9e41f8b2696db 0x197a21dca3f0875) (w 0x15fa56ec50315ba 0x3ac24c4b6f83c6 0x14ec29e83ae96e3 0x17a25bac65f16e7)))) (q (q (q (w 0x10a42744b778aa6 0x2dee1f184e896f3 0xb642ab84290b36 0x29e623b8a7896fb) (w 0x2bc22b4b7f96d2 0x16aa5c0c49b092a 0x2e0e324864d043a 0x15c25c2c7470b55)) (q (w 0x2e261dc8b878b06 0x18bc324857b1475 0x2e2e21484ea9477 0x2e361d283b91701) (w 0x15c25c7c1bd0bc9 0x155c5c44b918772 0x2e4e1ed85d49713 0x20ca5cacb8905a5))) (q (q (w 0xf044994b978716 0x2e662ab8ad69267 0x18225cdc5570b35 0x17ca5cec6350562) (w 0x18ba5cfc6130882 0xee42bb4b9d973a 0x2e8e30a85f49743 0x160c5cc892d11fd)) (q (w 0x27c21e492d874a 0x13f204fc4870916 0x111416c4ba587ee 0x18ca5d3c83f075e) (w 0x2c9a5b7c62f16de 0x4cc4f24ba986be 0x178c05284389757 0xfb42cd40a58bca))))))) (q (q (q (q (q (q (w 0xe745b744398b5e 0x2eb6388848696df 0x150a3b3c7671435 0x193250dca59026e) (w 0x25ac2a44a5995b2 0xe9416c4baf870e 0x12525d8c83f1732 0xb641dc88ff07ba)) (q (w 0x1bcc3a48b829767 0x28fe51f80a4976b 0xfdc1d183a51435 0x71250dc44b05b2) (w 0xe8c2de4bb78d66 0x2e6c2d282d3044a 0xf6c2b94bb98aae 0xca432f4bbb8af2))) (q (q (w 0x2c1658285488653 0x15225dec33d1315 0xf0424d4bbf8a36 0x25c64b881549783) (w 0x17d25e1c3dd12a5 0x27925e2c6150526 0x11525e3c0ef01ce 0x29845e4c4fd0166)) (q (w 0x29861d4852107da 0x2ee45d883e316f1 0x26bc47a8a3a96f3 0x1a6c4e48b649477) (w 0x2f362dc8b689797 0xeba5e7c5ad1645 0x2d12294c52d0a52 0x14b62cd85a5081e)))) (q (q (q (w 0x1ade35286b703f9 0x20bc143833d063d 0xddc1bd88331062 0xc40e94b4586e2) (w 0x126a018c5730ae2 0x19025e8c3b9099a 0x3cc4f24bd3893e 0x190c16a803097ab)) (q (w 0x17525ebc573160e 0x16bc2cd4bd98b5e 0x133426183ae97b7 0x2f762c385708987) (w 0x2f025c8c5871721 0x135c1d74bdf81f2 0x11f45394be189be 0x2f962c0833117c7))) (q (q (w 0x2f9e1d2858b14e5 0xcfc3268b63070d 0x2fa6088832096c7 0x89c5f5c1ef164d) (w 0x197c2eb861b0c86 0x2fb62d68a2d0b02 0x197a5e4cbc909ed 0x190a5f7c5b513e2)) (q (w 0xcfc1c34bf1861e 0x2fd609984fa97e7 0x2f5a5fbc33f0711 0xd7432f4bf98b02) (w 0x2b161f68ac497f7 0x2ff62da83550cbd 0x2ffe30d83530cb9 0xca2552c0d11549))))) (q (q (q (q (w 0x2952194c9890b66 0x154c5938ac1043e 0x2f5c2fd861b03de 0xcc42eb85030c86) (w 0x10c42d68bed0b02 0x2fb61b0865e94ab 0x6f459d4c018b6a 0x19745438ba89677)) (q (w 0x162418286429753 0x175c0f786429807 0x254a602c5ad0b1a 0x186c5934c078af6) (w 0xe941d480f09813 0x30362b4859a9817 0x303e1af8361164d 0x1f1a4c5c33f1315))) (q (q (w 0x3046281850b1802 0x1932609c33b0cd9 0x2c1c0184c1593f6 0xb4c29389c2982f) (w 0xcfc5954c19907e 0x197460787c69837 0x197260ec5030a16 0x33c0aa4c1f845a)) (q (w 0x308e1a483869843 0x2faa5ebc55717ad 0x2fae2ea85dd0b62 0x17ca612c5bb0cb5) (w 0x155c5c8474f8e9e 0x30a61f18af2984f 0x1c62615c3eb1309 0x30ac2614719868e)))) (q (q (q (w 0x30a42744c2d907e 0x30be4d08977090e 0x10c424f86fb8df6 0x30c64218c2d106e) (w 0x2d2429683a91791 0xfc420a85810ad2 0x30d62378bc89867 0x208261bc5af075d)) (q (w 0x10a4280810f02ca 0x1c9c35089a1090e 0xec403485490e66 0x127c0b2c415082e) (w 0x20e41f88c2d106e 0xeec2b848219862 0x2086410883a985b 0x291c37e839d0765))) (q (q (w 0x7c028809b0ce6 0x122424384e909d6 0x30c6112820a873b 0x24525eacbd50fc9) (w 0x2cb407d491583ae 0x110c0138167178e 0xeec1d7849b0832 0x2cb641f8333171a)) (q (w 0x247e1de891f0935 0x30ac4c283f51659 0x30e629d8b5c965b 0x139c5964c3b875e) (w 0x1e403b89e4965b 0x2cb64108b2c987b 0x26cc61fc70107cd 0x17a4155860a9883)))))) (q (q (q (q (q (w 0x3845034c438bc6 0x20bc2e8820d04ce 0xc1c4208b271066 0xcc42bd830b061e) (w 0x180c31e8641150e 0x1234324809b0bf6 0x31041d883ff07f6 0xf8c02887a9082a)) (q (w 0x13ac25384a10956 0x30bc33c89af09d2 0x1cb439489a112ee 0x200441a883d0e4e) (w 0x17462a5809b8862 0x10843778601165d 0x1bfc35a81bd0b8e 0x1441f387050dee))) (q (q (w 0x20f427484eb07f6 0xc3c5cb4679906a 0x19242fd864105c2 0x2cea377c5c70b9e) (w 0x210435a83310de2 0x1b9c3ad87790dde 0x19e4390871d12ee 0x26c2e88a850f52)) (q (w 0xfe461d409b8862 0x105462087c7076e 0x17461f180511612 0x13a427584a70942) (w 0x20f441f8977185e 0x17442754679906a 0x20d441e883f09d2 0x10c433c8ae88ba3)))) (q (q (q (w 0x1bde25085488ddf 0x6f462145d18ba2 0xe8437987610e76 0x1c743ad86f70e0b) (w 0x1bbc20e84210ba2 0x295442086790e4e 0x20d441e809b108e 0x20dc42184310c56)) (q (w 0x26e41d8821165a 0x20dc2e8c3bb1505 0x149c5ae8bc88cf3 0x11cc48d46ef907e) (w 0x30cc31e8a7308fa 0x20fc20a83b70dde 0x12ac5a546ef87e2 0x123403489248def))) (q (q (w 0x19e424186ee8e5b 0x26e410809b1072 0x19e62938b5f075d 0x261448f8b290831) (w 0x14462046ef8776 0x20860ac87e480a3 0x13f2492c9e115dd 0x1d846214a558a52)) (q (w 0x9c0ac8bd4950b 0x13a4214849d0196 0x1ccc39386a112ee 0xf8c1fa80690a92) (w 0x127c1dd89850832 0x121c00f83b295d3 0x10c437d4aef8912 0x127c57488370df7))))) (q (q (q (q (w 0x126a594c8431076 0xccc1dd86ef015e 0x20dc3a986fa8ddf 0x26c41d8b290dde) (w 0x59c4104b299086 0x2da2410c0690196 0xe72596c3af0b66 0x2ca441c439d8862)) (q (w 0x1ca451d872a9653 0x26ec4174a3b8a92 0x2cbe58585a49377 0x29e42704b3b87ea) (w 0x2d6a5a5c5ad1786 0xedc20a4b5b88ee 0x1d4c0b2883696bb 0x174441d809b07e2))) (q (q (w 0x2ba4377409b9652 0x126c5e387a882cb 0xe2a574c49f0976 0x2f6a594c6350b9a) (w 0x247c4f24b5f87d6 0x2cc27a4b979676 0x13d61f8891b09fa 0x19324aec95d0c99)) (q (w 0x1db42a44bc78bfa 0x98c13386748edb 0x2f6e3b686d897ab 0x30ba619c0df02b1) (w 0xb4c5be4c3b8862 0x311e1538938988b 0xb642c383b711fd 0xfc441c84e90852)))) (q (q (q (w 0x25dc04d8bb907c6 0xf8c20b4c498e4e 0x313622483ae9897 0xefc1db89e505b2) (w 0x31242a44c4f907e 0x1d8c3034c499076 0x31244224c518de6 0xebc1f58b9a9893)) (q (w 0x20fc6138b9f05a6 0x1f8c4e14c538aae 0x306660c82d30e9e 0x121c1d888ff0b0e) (w 0x2a5c2148c53106e 0x1c9c4d0860d0aae 0x26c4228c490a92 0x102c5324c499076))) (q (q (w 0x5960b2883a98ab 0x59441c844b1761 0x596624862b0136 0xe9432485fb0e9d) (w 0x313c2a3891d0b8e 0xfac1fa87290ef2 0x155c5dc89c912ee 0x139c420883f16f2)) (q (w 0xfc45dc4b79908e 0x5945bc883918af 0x20ec04d8c490c56 0x286c5d5854282cb) (w 0x2bdc28083a3074a 0x112c1f882d91236 0x113c1ee8b968897 0x155c5d988ff123a))))))))) (q (q (q (q (q (q (q (q (w 0x18ac2a1c3bb107e 0x121a50dc09b1892 0x1d3c21483a514fe 0xedc6224a7f8be6) (w 0x17ec317857b11fe 0x26844bb88f514fe 0x20dc41f87270e56 0x15242ab84e70c56)) (q (w 0x2b145ae8ba694ff 0x29fc41c855707e2 0x594624883b1436 0xb8416541658136) (w 0xb4012882f021a 0x279414186cd03a2 0x11d422488110e42 0xb6416983af16fa))) (q (q (w 0x23fc2bc8587037e 0xfac1fa8839189e 0x1ea42ab8bb918ae 0x20fc37788370956) (w 0x314250dc845093e 0x105a53fc2b508ca 0x3d424c4af787ea 0x183c2f94b79889e)) (q (w 0x19225d3c441172f 0x140253fc64f14fe 0x20ea5d5c451027e 0x286e0b2809b1436) (w 0x161c2ab8c531831 0x2ece306863d0c1a 0x59424f809b1436 0x150c3a94a1b908a)))) (q (q (q (w 0xfac20b4bb98c56 0x5945dc8a1a9833 0x17520b2c09b1076 0x286e2c08985081a) (w 0xedc1d7846f05b1 0x20fc2ab88ff16be 0x2ee60b285810136 0x2f5a622c3eb0829)) (q (w 0x18445f54bd78b02 0x2f5a5f5c63d0c86 0x21140b2809b1772 0x2f0c53c83ae9773) (w 0x23c43994c498b5a 0x31660f785dc91e3 0x316e4f280290af1 0x2e545c48b7d1071))) (q (q (w 0x152439389770896 0x127c0b2809b1076 0xe8c1d484e08897 0x18ac2378bb096fb) (w 0x2e2449684e09713 0x20dc0b2809b107e 0x26845dc862b0896 0x127c41d85490e4e)) (q (w 0x112462d84188897 0x2d7c59d83af189e 0x2e2616c883f0aae 0x562550c5851541) (w 0x2c664b08b191672 0x56441c812716b1 0x105403483f102ae 0x20fc4964b398832))))) (q (q (q (q (w 0x18ac2a487271342 0x2e243158753106e 0x26c41d844b0dde 0x126a225cbb902ca) (w 0x1ccc35088211892 0x105402d8ae90a92 0xe8c41f83b50832 0x2ce43b348219712)) (q (w 0x268458c8833179e 0x152439986a10e4e 0x208441b862b0ea6 0x2ee42258b89076e) (w 0x26e04d883b02ca 0x122a0b2c40b14e1 0x25dc1ce444b8762 0xe762a487271342))) (q (q (w 0x291a3b3c76f09d5 0x1bcc3b1482187f6 0x29c6254854c925b 0x20e4574c50309e9) (w 0x211c41d809b0a12 0x2d661df841a9633 0x2cda574cae90135 0x7445764b89825e)) (q (w 0x2ec62288bf4972b 0x2ee60e883bf0aed 0x2ad45e7c46f08ad 0x106402d89e5004e) (w 0x27961dd89850dde 0x2bee49a894115f5 0xf74616859316d1 0x3cc55a846f075e)))) (q (q (q (w 0x130c3d48afb0fca 0x10641f5890100d2 0x140c41f89850dde 0x2fd61dd8b190136) (w 0xeec24d80af0665 0x1a845fa89e48667 0x279641c88370e66 0x18d417d82f11375)) (q (w 0x2bec34e88f50b96 0x130c48088450f52 0x1ec1f580690fca 0x1e344c286ef0832) (w 0x20fc4f2854d1262 0x20e441b83bb1082 0x79c2bb478d9076 0x197c60785850bae))) (q (q (w 0x2c64281878d0b5a 0x26c41c850b0f8e 0x1e3641b83bb1076 0x166c2ce83f50415) (w 0x16b46088add1377 0x1e3424f86ee93cb 0x18dc60e478d906e 0x2cc43af4add8b12)) (q (w 0x72441985e314fa 0xcdc607835d0bf6 0x154c2c9865f162e 0x2f8456e85710aee) (w 0x142c3e38503107e 0x2c9c0f5857695bb 0xebc30d858707c2 0x304456e8c391752)))))) (q (q (q (q (q (w 0x142c3e38503107e 0x15c41ee891c83d7 0x17ec3b4862e95bb 0x7b45778c1d1342) (w 0x15e42b886ed0af6 0x2da41e185931366 0x20d441e883f165a 0x10c428285070a06)) (q (w 0x18ba57dc8451086 0x1b9c3b583890b9a 0x178c419875f0eb2 0x197c58a833706ba) (w 0xe9448e85530b26 0x1f1c281883f15f6 0x10c441d809b0a16 0x2c6441c88430f1a))) (q (q (w 0xfac0f588451082 0x20e43c68431082a 0x20ec04d8b191086 0x15f4573854c83d7) (w 0x1bb4577457d8842 0xd7457e4ae79366 0x17ec32e8afb866e 0x172c2e787050c5e)) (q (w 0x1cac3b4854d0842 0x266c4d086e70eb2 0xec424387150e1e 0x140c41a883d03d6) (w 0x1f1c28285070c8a 0x10c441d809b0a16 0x2c6441c88430f1a 0x1c4c3ae41eb9082)))) (q (q (q (w 0x1b9c12a8afa8843 0x178c2c2875f0bae 0x154c32f85fb181e 0x7ac4f285ad145a) (w 0x26c28587c70a06 0x210c3c684311076 0x2f320f5cb191072 0xc4432147058752)) (q (w 0x302460e4afb8b12 0x20ec04d8afb1822 0x127c3a984ab0f52 0x20e43c6848303d6) (w 0x7ae5748b191076 0x15ca3c6c3b717b9 0x2c562c28afd93d2 0x150a58bc1e703a5))) (q (q (w 0x7b45934ba998a6 0xedc5dd82bd0ae2 0x155c16c85f90be6 0x270c3c682d285b3) (w 0x172c2a64bcd8aae 0x1d8c3958769173a 0x2b9c379899b1342 0x15f41698a2895cf)) (q (w 0x2f344228ae70786 0x2ea441b82d90852 0x20f42ab89e51082 0x177c3228503106a) (w 0x26c60885050a0e 0x2c640f5883b1072 0x18345438c1c85b3 0x15f437787528afb))))) (q (q (q (q (w 0x2c640f58839093e 0x2ba441d82d90136 0x7ae21884888137 0x210a16cc431090d) (w 0x13a421484311732 0x20fc0ac869b1392 0x1f94068809b1816 0x17f44c7457d906e)) (q (w 0x1d4e0c1809a8ddf 0x10641ec83eb01e1 0x2b3a41dc09b082e 0x29a241ec0d10862) (w 0x20f441b89e59856 0x28a624f883f0136 0x2b9e1ee83d911fd 0x28a44218ae98caa))) (q (q (w 0x26c41c883b00d2 0x1f9427a883b8f52 0x26c2a8816f02fe 0x13a44e5848c9453) (w 0x26c52680f09633 0x9c22b84969753 0x125e1da894d000a 0x266c2748c290919)) (q (w 0x56434d869d1392 0x125c41b80d10862 0x20e404d8c0b0bbe 0x253224bc0690fca) (w 0xa3a5e6c3b5123e 0x1afc54d83870692 0xdcc000882f14fa 0x13b44188433024a)))) (q (q (q (w 0xf8c0088aa709d2 0x200441a8415129a 0x237c36e869b1392 0x1f943d480d102b2) (w 0x125c5e68837076e 0x20cc3d48ba900d2 0x153c0c2816f02fe 0x14dc29280f11072)) (q (w 0x211c04d8a290a06 0x279404d40018ea6 0x20ec16d4011907e 0x29b426e893f1832) (w 0x9542d388450bb6 0x19341c4864f0bfa 0x20cc36e877913c2 0x20dc218851f185e))) (q (q (w 0x20fc04d849f0022 0x1f1c42388390a26 0x102c4c240118002 0x1544000854105b7) (w 0x125e04d8c0b0022 0x29ca35fc97b0641 0x21043a68845181a 0x102c20a8af90bbe)) (q (w 0x302c00885510a82 0x144c218851f107e 0x20dc3e388471072 0x1d36000809b092e) (w 0x176c42282551681 0x147c419874d17ca 0x2be424b88370862 0x144c00885510a82))))))) (q (q (q (q (q (q (w 0x20fc04d8c0b1072 0x211c2ef80010f8e 0x125e1f489848023 0x147e41f809b14d2) (w 0x3c43a6c3d91505 0x177c530809a8ea7 0x4428f809b0ea6 0x3c41da8a828a3f)) (q (w 0x2a0a3a9c09b0a42 0x14840788801876e 0x26c008851f0aa2 0x3c649288328023) (w 0x1a41f181610af9 0xf643d48419082a 0x154426c84c709b6 0x302c41c85410a26))) (q (q (w 0xe8c00087c7108e 0x26c00888430caa 0x210c3a686548a3f 0x148628f809b0022) (w 0x14842a887530a3d 0x315c28f457d8136 0x2faa3a9c0111086 0x12c44ec48318b16)) (q (w 0x62c0bc87a90fca 0x169c12a80f1106e 0xf6c5c980690bba 0x211c20a84170762) (w 0x1d4c418884507e2 0x147c32a80010afa 0x154428180111086 0x1f92000c09b0a42)))) (q (q (q (w 0x1a4008c83d02c2 0x137441b87a91832 0x26c41f8a6d0992 0x261c59640f1893e) (w 0x1ea424f80108a3f 0x1a4263883709b6 0x147c04d83d90832 0x26c000883f1816)) (q (w 0x4641c884301e2 0x1f92078c5b90da1 0x19f41db8b451672 0x2c2427587210d42) (w 0x20e45c688370862 0x1f1c42189870a06 0x20fc00885510a72 0x2ba4008c0010136))) (q (q (w 0x2ecc00844c78136 0x2ce226dc001098e 0xf8c3f284ed1526 0x106420a8b0902c2) (w 0x20e42a183b7106e 0x1f1c28180110caa 0x26c26385510a72 0x3122263c4db0002)) (q (w 0x1dbc3f244db8746 0x1a4584816109da 0xf6c20a841907c6 0x1f1c281883912a6) (w 0x131c26d85510a72 0x26c41f80110caa 0x148c27a40118002 0x604d80010022))))) (q (q (q (q (w 0xeba008c61b0c81 0x33c54d409b88fa 0xebc20785d4898f 0x13d6186864289b7) (w 0x18fc290c4790c4d 0x15f628d8a588a87 0x13aa32ac5570be9 0x155c48e4753823a)) (q (w 0xb4057819a8edf 0x1f1e2fe89748f53 0x142c42f83570f91 0x14244c548318a12) (w 0x20ee10385a09073 0x8642028467055d 0xabe0a4814703ba 0x259a41fc51b15c5))) (q (q (w 0xbec42e48418b7e 0x211e19e8388908b 0x2476284896d17ed 0x24c2492c5570b49) (w 0x25cc5fb49678e5e 0x12ec17d8bae92eb 0x47c09186729317 0x27662df88588ce7)) (q (w 0x19324f0c2f51845 0x28a61a483870562 0x296612b82590cd9 0x29ce19f8a1917ed) (w 0x29f609081250ce1 0x14ce29b8533075d 0x142c5de45378aa2 0xce4179838695c7)))) (q (q (q (w 0x95c12c81a885e7 0x2be61f588ee95d3 0x215c006800b100d 0x210642084189613) (w 0x20ba596c5fd0bc5 0x2c5a59cc5bf04a2 0x2162123c029048e 0x15dc12385dd1672)) (q (w 0x91e1ec83dd0832 0x28ee2fe85091475 0x2c2258bc50b157d 0x16044a94b09800e) (w 0x213c28486fa9673 0x16bc53684c310a6 0x215c59c885f0da2 0x28ea37dc85b093e))) (q (q (w 0x30ec3bc4a3b893e 0x1a420c4b418c92 0x1f240b787e7107a 0x1eac4278b410a26) (w 0x28ec4298aa914d2 0x16bc2d6885f0bfa 0x216c24f88570b4e 0x1f240b787e69683)) (q (w 0x1424289812510a6 0xf8c33884e909de 0x6f404e859b0e76 0x178c2f3801f0aa6) (w 0x213421882d90912 0x1d44425401f900a 0x1f2426581850f56 0x1d46284851310a6)))))) (q (q (q (q (q (w 0xbf401c80bf0209 0xa2c35280cb0e32 0x10bc154849d176a 0x178c2f28429086e) (w 0x1ba435e8685037a 0x1eac5c187450e8e 0x215c53484cb07f2 0x127c42a8805109a)) (q (w 0x17f43268649043a 0x1e3c13f884a8073 0x2ed41458423067e 0x179421b842f0552) (w 0x1ba435e81bd0bc6 0x151c2018b830e8a 0x1924326803910a6 0x1cbc00f884f0ea2))) (q (q (w 0x26844bb89f5135e 0x1dc437386910cfa 0x18bc3b987690ed6 0x127c42a884d0bfa) (w 0x17542bd885b0b86 0x21745a085db04aa 0x102c20a401f8df6 0x7c42f8c490e0a)) (q (w 0x212200fc8570df6 0x214201cc37517ee 0x17ca00fc01f1506 0xeba082c47908de) (w 0x7c2ab810516be 0x217a00fc24710ae 0x237c53c86dd0072 0x15e413489350b26)))) (q (q (q (w 0xdd4128884b1092 0x1a45ad885106de 0x16fc417807d0f1e 0x105420c88410fce) (w 0x7c42c8c45075e 0x1eaa00fc857048e 0xdf43f34039907a 0x151e2fe8b20886f)) (q (w 0x13ba342c5570209 0x23aa37dc431148e 0x21243a2c4311516 0x1d46040841a8e8f) (w 0x21061fa8081082d 0x17f442e84d70071 0x10c438787590bc6 0x217c5ad885105b2))) (q (q (w 0x16bc2d6885b075e 0x2cec2d085530aae 0xfd41d8824710ae 0x2bdc03f87e700d2) (w 0x216400f83bb109e 0x127c420882f0b7e 0x312459c87048073 0xe74281850910be)) (q (w 0x2014426885710b6 0x2c2c01c44d7893e 0x2b0c425403987ea 0x614420c85d0f56) (w 0x175226ac4d309aa 0x2d7c2d78ac38ad2 0x2d0612784169617 0x1c345fb4b458b42))))) (q (q (q (q (w 0x212c42482d904d2 0x1e3c1b7837510a2 0xfac1d48af91792 0xec42ab885b109e) (w 0x103c58588590776 0x27325c1c5b310be 0x16924e6c2d90862 0xfac5a28b831682)) (q (w 0x2c2c42c85bf105e 0x2d12585c01f093e 0x2d1628484e907c6 0x18cc17d81851095) (w 0x2aa442e87ab0bfa 0x10c45a2885314da 0x26843b4870f1392 0x127c5ad885105b2))) (q (q (w 0x29e442f801f0762 0x215c1238b0b075e 0x21742a385d4968b 0x151e24f885714da) (w 0x13a42ea83e31819 0x21642a388530a12 0x10c45a2882f0b7e 0x26843b4870f1392)) (q (w 0x127c5ad885105b2 0x29e442f801f0762 0x215c1238b0b075e 0x217c5b287c90a8f) (w 0x1c3c4e4843114f2 0xebc5ad885105b2 0x127c42b82471616 0x2d1600f83b110b6)))) (q (q (q (w 0x134e26984d710a5 0x1cf426a86c30515 0x18cc42981bd054e 0x17f451d85e70bc6) (w 0x201c04984d310ba 0x1c543738039077e 0x1f244d087690eb2 0x1c3c4e4843116ca)) (q (w 0x216c24f884f05b2 0x2d6c428801f0762 0x215c1238b0b075e 0x3740268a468517) (w 0x5540ab80930a1e 0x43c40389cd09de 0x8bc1168151077e 0x2d943e4828b0b7a))) (q (q (w 0x11dc01c88050c8a 0x1c54350843108f6 0x214416c870f1392 0x91c58583af16b6) (w 0xec442d849f10ae 0xa2e4278b45003e 0x14c52380dd11d5 0x2734277832107fa)) (q (w 0x20141ab8849024e 0x1c5433e86a10862 0x217c16c870f1392 0x2a443d542a7866e) (w 0x273428588531552 0x24c15387c90226 0x217c32e83bf100e 0xb6438a86a10516)))))))) (q (q (q (q (q (q (q (w 0x7c1d8849f109e 0x214423c84770072 0x91c58583af16b6 0x7c1dd885b10ae) (w 0xa2e1dd801e8073 0x2172153c039086d 0x14242fe885314da 0x151c2d3864f0c96)) (q (w 0x212c38c833f0f92 0x217c1bb83711092 0x20bc2df88591892 0x19f44e489af054e) (w 0x213c16c87150e1e 0x216c01c87e70516 0x214400f83b1093e 0x91c58583af16b6))) (q (q (w 0x14242a4401f90ae 0xebc342801e8073 0x7e12388571616 0x13da123c5fd12b9) (w 0x1972145c4fd0166 0x3444eb42a786be 0x29b221bc06906af 0x71c2b9447b97b2)) (q (w 0x135619f86ee89a7 0x176a26bc5af0bb5 0x272c24345478b4e 0x24b45ce495d89de) (w 0x273642b8b08925b 0x275e5cd8557168d 0x17d251dc3dd075d 0x176a584c2930c22)))) (q (q (q (w 0x44c0ab4b0b844e 0x2d1e1db83ae968b 0x149c27d4b839312 0x2ea61f98414973b) (w 0x17925d9cbe30c79 0x27f41674bb5850e 0x190c2fd82e10bc6 0x1ea424d4bcd8c7a)) (q (w 0x6fc5084bdd892a 0x28462b885790af6 0x28ca5f1ca190711 0x264c1c54a3385d2) (w 0x2fd65e7849a97d7 0xa6a604c0ad033d 0x302e2fc85f3057a 0x74a5f5c2e917d5))) (q (q (w 0x30362b8857903da 0xef4535846f0935 0x1694618859a981f 0x30761ee85769823) (w 0x3032611c3bb0af1 0x10a42f44c2f8776 0x30e614385e69863 0xb2a61dc9eb1199)) (q (w 0x158c6164c4f850e 0xeec20c4c538ac2 0x316e247841898af 0x31761cd8559140d) (w 0x158c2b285d51189 0xf741ed849a98bf 0x1b744c682ca98c3 0xa4015857898c7))))) (q (q (q (q (w 0x319e12d8bf698cb 0x1152484c4b11211 0x16042b9445588e2 0x31ae23c863e98d3) (w 0x15cc0188c1703d2 0x31be04189f298db 0x51a60ec3b71839 0x175205cc1170172)) (q (w 0x16d439c41178b16 0xadc2b1832d0b3a 0x1904543863d1006 0x13c4261874e98e3) (w 0x16742d2865d0aca 0x17cc2fa832d064a 0x28ec31f43258c1a 0x28ee14d88030376))) (q (q (w 0x17cc05a8c71064a 0xa6a192c60d0bea 0x102c15c85a30656 0xcae2d986590cb6) (w 0x1ce42da83550cb5 0x18f440182b70ac6 0xc922d1c641150e 0x2d419585a3020a)) (q (w 0xc9630685f50be6 0x6c40f785dd0b79 0xebc1ee863f0626 0xdac2ce856517c2) (w 0xc9451d832d1612 0x4142fa85f3016a 0x167420685a48657 0x2d457a819c8b47)))) (q (q (q (w 0x28ee2d1840d1676 0x82c247824b0af1 0x166c1f683ef0e9e 0xcb414d81b71476) (w 0x17cc05a832b0b46 0x1222195c1050bea 0xfb452e448f81be 0x1fe408887d89477)) (q (w 0x16c42ce4a5d90de 0x274c57587f898e3 0x16fc4414c7390b2 0x31cc4d282ca98eb) (w 0x15e40df85bf10b2 0xa0c1fa819f077e 0x1fe408987d8934b 0x5444d285bf115e))) (q (q (w 0xddc1ba832f05a6 0x2e9c3f1844508ea 0x168c63882e1075e 0x1674117822d0b4a) (w 0xadc39c88030402 0x18f42b18a870c82 0x17d42f980b50656 0x11d606f8a9a85a7)) (q (w 0xcac31e858705a5 0x2c003872485a7 0x1c405432b9192 0x200e006886d0016) (w 0x1fdc003800b0e2d 0x203a4d2c7f7001a 0x2204003800b001a 0x17d440887849103)))))) (q (q (q (q (q (w 0x14c62fe85308f0b 0xca3b6c76d0c65 0x5a43e64033877e 0x31ce2ab8578974f) (w 0x189263bc5570ae5 0x307c32c4625947a 0x307e2da859c947b 0x18943114c7983fe)) (q (w 0x142428587de8c47 0x22cc25d87b48c4b 0x21a428587ca98f7 0x31fe2d685d698fb) (w 0x2afa640c5fd0ed9 0x110c1d74c838a12 0x1f4c28d88b48887 0x17f445846258c4a))) (q (q (w 0x1c4638881ea990b 0xe12312c62513dd 0x9b44d249ef98c6 0x16c42d04c6384e2) (w 0x32260ff8c70990f 0x322e08287e30aa1 0x28b257ec58f15f9 0x175a5b3c5ad16ce)) (q (w 0xd4c32d4c8d8b02 0x11dc1984c8f8c36 0x50c2a284e70a7e 0x32444c387f29923) (w 0x149c5b987f10f8a 0x186c3fb85dd0b16 0x32466478bff081e 0xc243f588f10a91)))) (q (q (q (w 0x18f431f849f05c2 0x18f2478c5030c36 0x23c43f9898709b2 0x323c64882550ba6) (w 0x32463fb861b17fe 0x1752649c58d18b1 0x1634649863f0ca2 0x325e2c68952992b)) (q (w 0x269262ccc590c85 0x32466488c99992e 0x10ea64dc61b0c79 0x101405d83cd0956) (w 0x51c2a58549050e 0xc7c3a980b90292 0x24344bb86950e5e 0xe1c36e86df0dca))) (q (q (w 0x1fc43e2833d023a 0x1974281852716e6 0x1e943f38af10fe6 0xc2418583010fd6) (w 0x1fb43fb82e1057e 0x2e62c5861b0fea 0x190205dc5ad0cb5 0x269430d8c9b0172)) (q (w 0x2e664887e9180a 0x23c232bc6570ba9 0x29b43f985dd04aa 0x195c32d87f70b72) (w 0x32544d246578c36 0x2e62c080b90cae 0x18fa32bc30d0c7d 0x326430d865d057e))))) (q (q (q (q (w 0x13ea05cc5810172 0xf742c848f18272 0x1f9231dc63b03e6 0x14243f84af18b7e) (w 0x1cbc47885491923 0xd343b887e90f8a 0xbec4c78633067e 0xa6c0048c1091e3)) (q (w 0x269464ac1c9038e 0x17cc2fc86110412 0x71c5784c998aae 0x2d7c2c487f90ae6) (w 0x183c30883af134a 0x2cea64dc5570fee 0x17d405a87170aae 0xedc1df85571936))) (q (q (w 0x1c5c1f58c4c9937 0x326c11282031736 0x31361db83bf0fee 0xfd41d784490e2d) (w 0x1fdc62685a50b46 0x31361db83bf0aae 0x269464dc5890ae5 0xfac5cd85b71932)) (q (w 0x183c30883af0b46 0x155c3fb8c4d0be6 0x142626c3b7077e 0x13a427584a3095a) (w 0x1de44d08977090e 0x5443e285130c92 0x1fb422880b30fe2 0x14621487ef0fea)))) (q (q (q (w 0x142251cb3b0e2d 0x1d3c2fd86290586 0x2b5c25184510152 0x103c20885b30ffe) (w 0xfe41f58b9b0b4e 0x1ff42ab87f70752 0x14242548bac80a3 0x128e3ff85510fe6)) (q (w 0x16b45d6c5bf0ff1 0x169410387e50946 0x1fc438b83f51736 0x1fbc21484450892) (w 0x128e2ab86850fc6 0x26942c28c950ae5 0x16944eb82250412 0x18ba104c5571736))) (q (q (w 0x1f142bd873713fe 0x6c411181510062 0x1fa4141820b1286 0x26942c285d89287) (w 0x165c4a18c8918c6 0x31c458a89a49287 0x15443f984a91286 0x5443e2494387ea)) (q (w 0x16f452b822f045a 0xc24ffc7ff0b4e 0x2c560d881ff0b22 0x1fcc3f584bb11e1) (w 0x434645836f0f4a 0x71c2b981f303ea 0x271458a89a50416 0x2c43f4894313fe))))))) (q (q (q (q (q (q (w 0x1c5c49b8c09052e 0x1ffc10483e307ea 0x185c23f86130fe2 0x128c2f9891b0bf6) (w 0xebc3f186851022 0x1fbc62687fd00a2 0x1fdc1dd83bf076e 0x1c5a028c3b10aae)) (q (w 0x1dda0f9c45107ee 0x160c1d742098962 0x275a251c5af08ff 0x185425185910746) (w 0x17d440886110eef 0x2e6c60689a50522 0xc03082070406 0x155c2bc81ed0fee))) (q (q (w 0x1c5a101c05111fe 0x17d410580b5039e 0x23c63088b090be6 0xa4c38b81cf0415) (w 0x250e2f985f5016a 0x23c44a186170eed 0x1fdc1128597134a 0x23fc2ab857903da)) (q (w 0x82a3bbc20300a2 0x30324ffc1cd06e6 0x80c0db89ff0ef6 0x2c262ab80510af2) (w 0x47428489630f89 0x1fca4b1c4ef09d2 0x18c425482eb1306 0x258c38e88f50c5e)))) (q (q (q (w 0x1fc43f782090f4a 0x24bc38b81f3089e 0x1f9c5848233039e 0x2b5c3ff842913fe) (w 0x1ff42fd86170c2a 0x1fdc0db88f11286 0x23fc2bd85570af2 0x2e6c1f1820300a2)) (q (w 0x176c5d641f38eee 0x269410f81ff0fca 0x15e40f6877703e6 0x7ce02888ff0aae) (w 0x1f940e783f50e2d 0x15e42d687f90b7e 0x7cc2ce85a500a2 0xdd414d42038aae))) (q (q (w 0x1dde57881b7039a 0x16441d286290bea 0x14447f857903da 0x168c2de81b70ff2) (w 0x155c0f9859d0406 0xebc3bb88108fcb 0x1fe42de87e50b0e 0x1442bc88ff0fee)) (q (w 0x155c0f985a30b3a 0x34c50847778406 0x1fcc3d284a905e2 0xb40128551021a) (w 0x1fbc3f38579181a 0x15402f8150805b 0x1f1401681cf0e2e 0x110422287f114ae))))) (q (q (q (q (w 0xadc15d85f30fd2 0x185c14882930572 0x26943f186851022 0x160463884a30ffa) (w 0x1fdc10187ff0eee 0x14447f857903da 0x16742d385a507c6 0x2042016c55703e6)) (q (w 0x31c425189a5052a 0x23fc2bc81ed0fee 0x155c0f9859d00a2 0x183c3b74055805a) (w 0x161c1d7405f874a 0x26942da805f15ae 0x1fdc05a82950be6 0x14447f857903da))) (q (q (w 0x155c0f985a30b3a 0x18a2016c055005a 0x16f202fc9a50b6a 0x161c02f81b70c2a) (w 0xb42fa8811075e 0x7cc2ce85a300aa 0x14447f857903da 0x126a016c7f70aae)) (q (w 0xfc420b405185ba 0xd940db836680ab 0x21cc25887ac80bf 0x217425887aa83e7) (w 0x12a425887b68407 0x1f0425588be8573 0x12ec3d942bb8572 0x12ec3d243659136)))) (q (q (q (w 0x17bc05a82a086cf 0xd9445245ef857a 0x25a4325476f8576 0x1efc25588bc8eef) (w 0x19e20880668fcb 0x1772016c02d0ff5 0x1aec38344118b1a 0x23c62d9865e8d77)) (q (w 0x2dc14185fb0589 0x26bc0a3831f0c9a 0x2de1a386950da6 0x30f2497c61f075d) (w 0xae41b2494380fa 0xd9600687388573 0x317239cc3a717cd 0x159425149638332))) (q (q (w 0x10ee1cc843a8947 0x2a924c1c55f18a1 0xe5c6204a578956 0x27fe4ff82de954b) (w 0x1d2194c52b0651 0x200a03ac66b0d02 0x18a42fa468190da 0x9c5b548039022)) (q (w 0x2bc61f888ee95af 0x105c1d883e312b9 0x15cc5dd85909613 0x1a8c36782fe962b) (w 0x1b3e2fe857c85ff 0x87c1054b6b868e 0x2f9e4e28b9b00c2 0x2f1a161c2c30c7d)))))) (q (q (q (q (w 0x168c2de4c3d868e 0x340074c418b3a 0x313646680070016 0x314645185fd114d) (w 0x25fe5b2897f0c99 0x178a62ec5950bad 0x188c6124c638862 0x144c59a46238b76)) (q (w 0x340d04c958226 0x32662b080070016 0x189a64ec00d0335 0x17f442e462788e6) (w 0x3286101884e993f 0x13f25acc08516b1 0x15c38b4ca38272 0x12741ec8a6480af))) (q (q (w 0x12c40f54a658932 0x29161d88a44994b 0x329e30c84770c81 0x32a626484dd01f9) (w 0x179202bc02700ad 0x91c2a44cab8eb2 0x32b614382cc848f 0x32623bbc7770bc9)) (q (w 0x195e31f86570612 0x32be18083051931 0x160460b8c6d14dd 0x34003819c982f) (w 0x18fc32985d698db 0x104613d84109963 0x275630c89d5075d 0x19742dc8ca7075d)))) (q (q (w 0x17742c589d50cb6 0x18fa2c5c62b1876 0x1f4a2e9c65b0ba6 0x55c49a89d58222) (w 0x174e2e9858a994f 0x2892659c5810061 0x340058007033a 0x159c30d8cb59932)) (w 0x162c13b84110ba6 0x823 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(8,1139547609419415733),(15,14564114486),(22,10604134430),(24,1044959370579132584),(25,747680011046158471),(28,1585335794821455960),(40,972895730301067431),(42,1794190),(43,5829869268257387700254),(47,1135012671898730652),(51,1067447679351627914),(58,163421989087055435124835434502),(77,1103507267864068296),(79,846853145309220565352855535686),(82,916177787583101432530488442964),(91,8458230325794783856397525666996250),(92,9335174030106943537182),(93,139104597450940),(120,139104932995277),(130,133605831155925),(139,136905372827849),(178,1026942225236975816),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,2900067),(226,1324083581899038726),(233,819750800968704134),(242,125732122414916735919767560),(245,12618090910408166268950),(249,9150422813659485626426),(254,1342097980676988938),(257,9150404799260976144438),(260,4464634531228745654297),(261,837765199746654346),(291,37783396492990289057349692),(303,864786795631353905),(325,120960977551507),(326,11289920813158069854226),(327,11289920815357093109778),(333,837769598330101906),(334,1089973376620331187),(335,1089971177462849682),(336,1089973376486105234),(337,1089973376620322962),(339,1139544860908757149),(343,25942769225122153660684405521167855167062856146970),(348,1008923974476701785),(349,1117015863091470423),(353,1121523863249158325),(361,1121530463943147702),(364,12618090910408166268998),(365,14832820429),(377,1441187618846318617),(383,2028399433919380983149711151349784),(394,1116998273120780440),(395,1441187618644942865),(402,1139547611231699126),(404,139102919434427),(405,8929034874177625145458),(408,136905574195416),(409,14497276051),(427,3247018808625449869326),(434,1026919683100868776),(435,5829855740962542395422),(456,1292583676697788442),(462,284755528881373903497284042786),(464,14794739153262386675778),(473,179225227747334),(491,128452205653182433972502536),(498,181425459003467),(499,181424519471114),(520,9335174030108353069240),(528,3039575),(539,5276165169681594048537),(540,132506319544525),(541,282280555275775397087943393298),(542,12470512453668838203410),(545,8412683687543608770707),(549,1540340479873966102),(554,1089992620221554834),(570,3209985700644520189966),(573,9187564043776204480729),(575,1085495618603483340),(583,12617969311018801094687),(587,14698602701),(593,132507057856724),(608,120960977616923),(609,1121521666105204940),(610,118211795427475),(611,2066283061724846432270),(617,127558516859049),(618,37783396492985339442847800),(619,16174915760),(621,8892375604000712196296),(634,1121523865061171369),(655,76473708765682324488224968),(656,1135041812513890484),(659,1139536064883155144),(660,1026942225773822109),(662,1135039062661112010),(664,37783396492986989851140125),(665,1026944424931295389),(667,1026944424595751069),(673,76171514204269013099806900),(675,16174678125),(682,136355885326525),(702,4612208489316382900253),(703,1621357445551554600),(712,1117024664621220008),(719,124258572689581),(721,15168282794),(725,1639371844329504812),(734,1135039063399170220),(736,26106265646),(744,1794263),(759,134704335896755),(767,13872496542212319518776),(771,13724918087124272185396),(772,13724936101522781667380),(773,13724936103172250435636),(784,1135043461982863572),(785,76473708765689468830515373),(786,1135030266030686301),(787,1135041812513841332),(788,1135043461982617780),(797,131957033476281),(810,16376553650),(811,9187577554575019221164),(818,14351864145614343323654),(819,1860017436120989718),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,14942159955973048975366),(825,123615100291544634567647238),(826,15089887040847405711394),(827,3449143),(828,76473745632148873740386504),(829,3514655),(830,3547451),(831,37782916774058281973399612),(832,837768498281513018),(834,16309231829),(836,3350805),(838,3449113),(839,3514649),(840,3547417),(842,3416349),(843,3514653),(844,37782916774041236120223758),(847,1121530462063755417),(848,3547423),(849,14499591230488700059682),(850,14647165183078376472610),(851,14794739135668052885538),(852,14499591248083033849922),(853,26576027694),(854,1139547611231617208),(855,3186983),(858,26307592238),(859,247603725590029681966163705866),(861,2711851),(862,3186995),(863,1562782060006162458),(865,3350835),(866,10134601863),(868,170976138674190),(870,3547447),(871,37783396492990288788684829),(872,16712081644),(873,3416379),(876,13872496542762679066649),(877,80273610948675),(883,3547457),(884,3187043),(885,13097638698481107927106),(886,3187015),(887,37783396492985339442855992),(888,3219811),(889,14942313105852063088706),(890,15052993570294320398402),(891,12618009843415447429145),(893,57491443520133415535762473393254907910),(895,3252579),(896,3187019),(897,3318105),(898,9335169527061703000269),(901,3187027),(902,2810177),(904,34760196396652087829258262),(905,3514711),(907,711649014735487006),(908,940939013525403965817992208413),(909,3579082731499056414794),(911,1418702609883824188),(913,12876277769596593307714),(914,1089951383434608754),(918,12618482721376321060879),(919,3514721),(920,1080944184179867760),(922,1292566082363998234),(923,11585118278274758623261),(924,9298280542513911234761),(927,277330306792363168098576302114),(930,34759975017706603835285526),(931,3772978831213485594980855520157718),(933,1441187618846343197),(934,14698619081),(935,9003105606939157643476),(936,111063963394187),(937,12765561280206010277917),(938,238048629981232),(939,1860050425496748082),(940,3416435),(941,3449203),(947,3394610782210705539086),(950,4464634536726975152184),(951,1117015867252736089),(954,11326598117525976858630),(955,37783212025555599678210098),(957,1851527),(958,10551947485560401289245),(962,9298276039463032791218),(966,16711958729),(980,116009685147786),(995,37783396492987538466111536),(1009,133605831188693),(1010,8929233021562488823895),(1024,1794249),(1025,9298276039463032750258),(1027,819735405792378934),(1029,837749804301860922),(1031,864771402066083904),(1032,133605831123122),(1034,963869287847886934),(1036,981864992377716826),(1037,1008886590141939808),(1038,7822338331537795268742),(1040,2988710328605905862662),(1042,1292583126337929242),(1044,1012672734756945604285477224482),(1046,1135006073687965820),(1048,57128644878783260614418486),(1052,37782510941183410327478320),(1053,129755929501835),(1054,34759975017706601956188174),(1055,4612122915974116999197),(1056,792356585627828945952193339446),(1058,9150404751430072582169),(1059,1441187618846277661),(1088,864790096045736000),(1135,3383583),(1136,2629919),(1137,176473696845846),(1138,11437373169657520209951),(1139,157784281153584),(1140,9150666047626010296409),(1141,1288079525166702614),(1142,6420237140058287759494),(1143,13557424273),(1144,139102986543292),(1145,157784281120816),(1146,3449209),(1147,3088705),(1148,1445722008624889912),(1149,4464634540573453647920),(1150,8264979067335235330075),(1151,16309354694),(1152,1026940026482163865),(1153,188568324718606),(1154,2892063),(1155,3088695),(1156,13872496542762008059929),(1157,3579064711049407315982),(1158,3383611),(1159,1589803657770450970),(1160,8855148803293056737310),(1161,16309330098),(1162,16617053857906804222948496783695994914),(1163,3579064711049407315990),(1164,117659422040150),(1165,14765744338),(1166,37782510941179012280967216),(1167,14497276039),(1168,1950108670390165518),(1169,8855419025868775497821),(1170,16309108906),(1171,10551947485560669921311),(1172,8855139778499468304443),(1173,1163335),(1174,511805285337479959051515661745160391819330),(1175,9335156008563756302517),(1176,1585329197751664657),(1177,118761685459079),(1178,1288079525166702606),(1179,1094477525801844870),(1180,282280554095039643588122443794),(1181,11437526296992653131814),(1182,11806479192865622130736),(1183,1080959577744744497),(1184,1288059732078305294),(1185,80274080784430),(1186,139104596893867),(1187,2629947),(1188,1445688469694595114),(1189,4611978784842518511658),(1190,891808394335355014),(1191,86321931223104),(1192,8154325639884241059904),(1193,16980517096),(1194,127558516924591),(1195,1121523864993988761),(1196,1139547611231568050),(1197,2398346971950243561486),(1198,27506309415048039130251290),(1199,4612172460519632535612),(1200,12952387614),(1201,29922832695026112912244742),(1202,963850593868234838),(1203,1932106369059192849),(1204,3121523),(1205,2892097),(1206,176478126571600),(1207,1896046233139855382),(1208,3579082725447916797974),(1209,1445724207111176252),(1210,37782916774043986845720624),(1211,3383643),(1212,2892123),(1213,2842939),(1214,2580767),(1215,309520072064724675183499272221),(1216,1134987379708313724),(1217,297140974714950986839901093940),(1218,1761482),(1219,1139536065151606984),(1220,139102919434394),(1221,4464548965583463874585),(1222,3383607),(1223,4464634531777360658488),(1224,2629943),(1225,1445686270402805782),(1226,2810167),(1227,1292563883072208918),(1228,16980418780),(1229,3449175),(1230,2810143),(1231,3247018808625449877526),(1232,3383639),(1233,3088727),(1234,810742502202261534),(1235,9150548936445525671993),(1236,9335079442422691348680),(1237,9150593984536427307062),(1238,2892119),(1239,3416445),(1240,9150593972441799458873),(1241,14315123807345938333762),(1242,16980418748),(1243,1621353595046060072),(1244,129755929600175),(1245,1062973769357050028),(1246,1400652473420890154),(1247,18136064257745605194104854),(1248,1139547611231699122),(1249,1139547611231781084),(1250,16309387434),(1251,74959267578856266007511130),(1252,3416411),(1253,2842967),(1254,819754099772031030),(1255,1135044010932404336),(1256,12765664863547799822362),(1257,1121524414682103894),(1258,8043483027161217228827),(1259,1135040712867938506),(1260,131953609588783),(1261,127556637876399),(1262,1134992872366907451),(1263,8929061886975671803965),(1264,1441220608355999797),(1265,2398328957551734079502),(1266,125359426838743),(1267,16309330130),(1268,16174620839),(1269,16711983288),(1270,132505715417264),(1271,19647258430258388293517350),(1272,13557538989),(1273,1163399),(1274,3383667),(1275,3039553),(1276,7084382987553988771984),(1277,209461327659064),(1278,3039543),(1279,55617340012339222881157258),(1280,226503757889592),(1281,1445688469694595098),(1282,2028448957264014187361744988487686),(1283,2028404384168011861222355525255174),(1284,1693481561117065272),(1285,3121467),(1286,9298275992726473170974),(1287,13651153631026661179442),(1288,68311614263863674535338006),(1289,9298167940976341516444),(1290,1116976274834137143),(1291,173177443942456),(1292,1445688469694529562),(1293,136905372655821),(1294,15167873163),(1295,14698463374),(1296,15167774859),(1297,1441218405574565936),(1298,139104396001450),(1299,1666466560019808306),(1300,14020966716625669070901),(1301,139102985822269),(1302,139104597450972),(1303,7084261359569871495198),(1304,13651108582383788974135),(1305,2398346975799809351702),(1306,139104060407989),(1307,11585073225236054728730),(1308,16175169737),(1309,123709756645530),(1310,139104597278893),(1311,503637179181652529255754080857739783372866),(1312,14698561690),(1313,1693481561116835896),(1314,124255954870343),(1315,2804242887868810346502),(1316,1080943079768596527),(1317,9150449786876590481433),(1318,1646734),(1319,8412728725739308417174),(1320,118761685852310),(1321,123709488177302),(1322,8412701696994047139994),(1323,3579060207452397232153),(1324,117269494144196338226946082),(1325,14430060686),(1326,8855274911783164182555),(1327,1026944424931451080),(1328,1089994819580379341),(1329,7084252354570109820987),(1330,8412710711340798935190),(1331,13557424287),(1332,1026944424662982860),(1333,118211594076295),(1334,1121521666642092236),(1335,1026940026280837319),(1336,1585333595798167632),(1337,4611978784841981575194),(1338,13872496542762007986201),(1339,139104060407869),(1340,139104060383445),(1341,8043744272225300602907),(1342,122407096840658888262115334),(1343,517249969341432039186687935647780430217282),(1344,1094498968963555482),(1345,1794246),(1346,990463861641951598581708914770),(1347,136905573990569),(1348,6715263390866586460175),(1349,1292581477406097430),(1350,157786428899416),(1351,3579082729845963309078),(1352,1288077324264357913),(1353,2842911),(1354,37781330205426611837419534),(1355,16376553682),(1356,1292566082363932698),(1357,2066283061724846407694),(1358,15101296729),(1359,1441220604597829661),(1360,132506990420137),(1361,16712081584),(1362,3689727158897085054986),(1363,3394610777814538117142),(1364,1026944424662892697),(1365,16174678121),(1366,16174096433),(1367,10589516532345838510105),(1368,1288061931101593622),(1369,3579060201952221806617),(1370,14430126230),(1371,12765709902292852490266),(1372,13557260427),(1373,1269899),(1374,15838306347),(1375,3579082731499056414746),(1376,35063091961364546388115530),(1377,132506990698695),(1378,139103389311181),(1379,16980394189),(1380,12765561280205473407007),(1381,1292563883072307222),(1382,2066283061724846440470),(1383,3247018815222519611406),(1384,3247018808627060531226),(1385,1585329197751697425),(1386,132506319249577),(1387,118211594018951),(1388,209463475404888),(1389,4612208495364301086808),(1390,9150666049830000468166),(1391,190771777732688),(1392,14429634643),(1393,29319808829428677921341469),(1394,1654799),(1395,16309231817),(1396,122105197422654854925770786),(1397,1288077325875011610),(1398,15167963271),(1399,12619041168280206852168),(1400,14698274961),(1401,1654855),(1402,1654919),(1403,1163403),(1404,13758750865),(1405,136903694557337),(1406,132506319397033),(1407,3514715),(1408,2515308503280075497729613917339700),(1409,10588976081698453446681),(1410,3579082729849721864214),(1411,136904366031017),(1412,60149298811020685395771418),(1413,132506990387373),(1414,15839346827),(1415,136904365760681),(1416,1121529913046130869),(1417,1139544312227045589),(1418,1117024664151195814),(1419,3579078226249758515226),(1420,27808651550416138681237526),(1421,3652752582862803386374),(1422,4464580488581832179760),(1423,125358554308808),(1424,1693481561117065304),(1425,8892393559566422908984),(1426,16175169729),(1427,810743601982406702),(1428,113650833504979999760326712),(1429,9187563984943204278332),(1430,13651153631026661310546),(1431,15168258187),(1432,238048629981240),(1433,157784281153592),(1434,299616249518986732073845473305),(1435,14765744282),(1436,16980582641),(1437,1851531),(1438,4021727996733640753158),(1439,34758794281953104282992662),(1440,13557424299),(1441,1139544860908806301),(1442,1288079523287638030),(1443,125358554316999),(1444,1135039062661095628),(1445,9335169526510806311126),(1446,1666466567536140370),(1447,13318999627365622546498),(1448,103674724075314193145274424),(1449,277331515718236839119298248748),(1450,277331515718236839119298248765),(1451,7626953570371634206016490371997718),(1452,13557424263),(1453,14698619093),(1454,1654985),(1455,16175087821),(1456,1288114711418036255),(1457,940931153109909574209830920251),(1458,12765709898993713274909),(1459,139104395952309),(1460,9335169527061367455956),(1461,37783396492990288788676637),(1462,176478126538832),(1463,113652309244507547402698829),(1464,972895731106177177),(1465,1139536064882999453),(1466,9335115476166841434269),(1467,1666456664415027250),(1468,1094493471136735379),(1469,1558357077675171922),(1470,1117015867454570701),(1471,9335169527061367455961),(1472,8929206035155875692742),(1473,9335079442422825541786),(1474,1783487032405360684),(1475,132506319397062),(1476,120960977199261),(1477,1558361475721682970),(1478,1089990971088363721),(1479,1666526483470770226),(1480,136904366022857),(1481,132506990485703),(1482,15168102535),(1483,1121529913046376658),(1484,9298276039463167230162),(1485,16309387466),(1486,9335079442422691332250),(1487,1139544311555875029),(1488,127557778874534),(1489,1139544311555596466),(1490,120960977158283),(1491,864778549897723932),(1492,14698463371),(1493,1094495119531794579),(1494,131951998918686),(1495,3579082729848245289016),(1496,1094495670428213395),(1497,76171514204269013838307544),(1498,13651113095330338922551),(1499,1819479540909793286),(1500,15570755719),(1501,15168250022),(1502,29319845722916825340444701),(1503,1585335794821431325),(1504,118761685434503),(1505,139104395927753),(1506,1139544311555645621),(1507,14020088512500852293692),(1508,8929215044004330766538),(1509,10588994098295986184221),(1510,5050894460773731803735194545209366),(1511,1089990971155439762),(1512,136903627710614),(1513,136905573728345),(1514,123616834470152191827386402),(1515,1121529914053034158),(1516,16175136973),(1517,36574286124867380446683161),(1518,972895730300936330),(1519,118761685704839),(1520,1121521666105114777),(1521,2398346977998698528794),(1522,76171514204273961640632536),(1523,1094504464306806958),(1524,11584825526705652490269),(1525,2398324453952576495638),(1526,1139540462862180509),(1527,139102986518701),(1528,1121523865061171353),(1529,1441220604597854264),(1530,73148055835491134084399250),(1531,1441220604597854256),(1532,1121528813534773422),(1533,1139540462862344349),(1534,139102986395821),(1535,1139547609687875765),(1536,139102986281117),(1537,136903694672041),(1538,1139547611097399465),(1539,16980516969),(1540,98416425255046),(1541,8966135548799832473746),(1542,1017922379652120710),(1543,118211795402887),(1544,1017924578943811722),(1545,960671696029296940649682370594),(1546,4612208486566060326968),(1547,616566985757484381598423367854),(1548,1679502),(1549,9187563984943204278331),(1550,14564270246),(1551,139103388934314),(1552,1288059732078313497),(1553,15168364710),(1554,1139544862318100653),(1555,136905506873545),(1556,614471),(1557,1761485),(1558,15571108055),(1559,1017931725500956806),(1560,1666447868322136114),(1561,1288077325875011598),(1562,73148129640485127041212618),(1563,1085497817626738888),(1564,13651113095329265180727),(1565,15369437304),(1566,114852565094406981989916701),(1567,213860112490506),(1568,1135039062660710570),(1569,921139219441970303187357958226),(1570,1679558),(1571,282280554205729115229634494482),(1572,1139543212178481356),(1573,1163339),(1574,1116991675178483832),(1575,11437499272096421175334),(1576,9298249001915302977622),(1577,1876183),(1578,1026942225639629000),(1579,1761422),(1580,1121528813937426601),(1581,119311441748110),(1582,1085495068780265643),(1583,1876080),(1584,128107534688406),(1585,13651113095330339184727),(1586,15167774855),(1587,11806479192865622056977),(1588,136905372745894),(1589,1121523865128444088),(1590,8412526040113959207050),(1591,1302663),(1592,132506319167658),(1593,16309076134),(1594,131954280759343),(1595,16309354662),(1596,139103388950701),(1597,9150566928848098377817),(1598,8264979100320718872634),(1599,139104396050608),(1600,37783396492990289057349688),(1601,4612122917624928157722),(1602,8929205985121787617370),(1603,132504708554922),(1604,132506319184045),(1605,133605831221461),(1606,136905372827824),(1607,1139547610761617589),(1608,8043492053604476100638),(1609,136905372410025),(1610,309521584070549423607439925273),(1611,139104932995241),(1612,124806650757288),(1613,136904365645990),(1614,68915413320611904489603206),(1615,9150404784419448447030),(1616,9150548930945954291766),(1617,990912328102273181),(1618,103367622207080622914215958),(1619,10552519480646496935950),(1620,75263934283211826116313222),(1621,1878064824006230066),(1622,11437499272096421175318),(1623,1121521114201645228),(1624,76473745654669068887064752),(1625,9187564040474582171816),(1626,9335137994163635978408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568861,get4 s2568861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32d22c5c36f164d 0xd641ad862b1876 0x1d6c34e45d38822 0x30ee306863e964f) (w 0x9ec208858d1961 0x49c4ea44118ba6 0xc0c1198cb28ba7 0x1044184830d1932)) (q (w 0x104418683090b16 0x175c31c8c248607 0xc0c1ad82770822 0x131c42742778b5a) (w 0x33c3d943038f66 0x1c40d441181be 0x1f122c5c00b001a 0x1f2a31cc11d024e))) (q (q (w 0x34443249d58226 0x213a612c7ad0fd2 0x32c620887ab01a2 0xcaa2c5c8b90b15) (w 0x1bc49a432b801a 0x32de06f82ce996b 0x126265cc1111841 0x80460f4cbb9812)) (q (w 0x32f61748386983f 0xc7418f804f03f9 0xc8411e82ce997f 0x1a6c34e86d30cee) (w 0xc45af847e9983 0x96c03789e288ff 0x30e62188c389987 0x164c2d78a6f0829)))) (q (q (q (w 0x160465986430baa 0x331616081b30c3a 0x3112663c9530c41 0x28e41d78b5f0ad2) (w 0x18863108cc70b5a 0x33261b7836d1989 0x18842ab836d08fd 0x11fe1b781b31992)) (q (w 0xa3430386c30ec9 0x17ec5e946c38556 0x159c2b1863c97a7 0x292412f88829993) (w 0x25ce4b9893c84bf 0x25fa524c0090535 0x13b24bfc34d0a26 0x32c459f46bf8d7e))) (q (q (w 0x1bc0ab4ccb909e 0x1bcc20f854a999b 0xbd43c081a90e5e 0x12dc2598c150c9a) (w 0x33461f88898999f 0x1eca414c3491051 0x335617d8cd382fe 0x335e17d81890f65)) (q (w 0x145628b85150de9 0xe1a0e7c1cf15d9 0x5ec3cb4aed934e 0x32fc0d181c499b3) (w 0x32b41438c4f003a 0x71266dc90d131a 0xb9433a4cdd803a 0x4c44b24cdf85de))))) (q (q (q (q (w 0x33861f18ac88263 0xa6a671c139166d 0x7dc1914ce58366 0xd541a9881499cf) (w 0x228c6288bb499d3 0x33ae03c89f2976b 0x7124fdc9fb0c95 0x74357c66d0d5e)) (q (w 0x33be0ff89c499db 0x146c44c8bb10fa1 0x152a678c5030a12 0x5f43e84cf38a12) (w 0x33de1f8828a99eb 0x200a67cc51b0fa1 0x1c2c52c4cfb836e 0x33fe1f88af499fb))) (q (q (w 0x142428b89f5147d 0x305436e84b3096e 0x105a51fc3870dde 0x340e03b8d0187e6) (w 0xfec1e6821b16a5 0x152c2a4864f08ba 0x2bfc397877909d6 0xc8435f86d7121a)) (q (w 0xcfc284812714e6 0x341e0bf889a9a0b 0x285a684c1230cc9 0x43c59b4a17867e) (w 0xc8409388990a4a 0x2cde0fb833f142e 0x2282685c5810c7d 0x2f842a685cf09ae)))) (q (q (q (w 0x269c12a8641093e 0x1cbc44f894b0712 0x1b7465e87b30dae 0x21e419f831d121a) (w 0x137432044d7909e 0x1ecc26b8d069a1b 0xc7448686dd197a 0x21e419f88a3050e)) (q (w 0x16645a04d0f909e 0x640ac45998bea 0xc8433980db059e 0x145446f898d121a) (w 0xe1c60a84b70dba 0x222c45289a7131e 0xcfc4278813113a 0x71c64d4b4190f2))) (q (q (w 0x2054688c5571937 0x16642fd8b410c22 0x2e125a0c1ff03ee 0x172428b8b858d4a) (w 0x17ec325864d0436 0x1b743bc84d70712 0x243417082e705c6 0x228c143831d1296)) (q (w 0x213c409889d1682 0x252e0fb8879067e 0x2cdc50b8be90fa1 0x18444d381f7067e) (w 0x200a50bc7ef10f2 0x285c40a85571a22 0x226c2cc81ff0c8a 0x21e22ccc7ef1296)))))) (q (q (q (q (q (w 0xc2c6864a1795da 0x13745434aed942e 0x1b7465e87b3142e 0x228c143831d121a) (w 0x2cde4278879067e 0x1ecc59b8aed1029 0xc7448686dd197a 0x21e419f88a3050e)) (q (w 0x17241c44aed909e 0x285c2b989d3166f 0x179432585530496 0x1b743bc8aed0bf6) (w 0xc7436a890d0eb6 0x226c2cc88a3050e 0x21e419f884f1296 0x16660ff81f70fde))) (q (q (w 0x252e45089d30bb9 0x219250bc5031829 0x49c55b45998b32 0x2bb61f183f11132) (w 0x1b9c2ee82551279 0x17ec251864b0f06 0x155c2d385f51022 0x31025a0c33f138a)) (q (w 0x269c5a0855719f6 0x16825f4c8790c8a 0x344e2d78cfb87d6 0xeba68ac5b11029) (w 0x155c2d188110f1a 0x1cf25f4c89f17d2 0x2ed400e81bd0ce6 0x27d449d8cad063e)))) (q (q (q (w 0x204c445898d121a 0x228c143833f0c8a 0x101c2e48b529a2f 0x192c10d846307a6) (w 0x24f43198631178e 0x345c36e87690ef2 0x222c45289a718a2 0x21e419f8645113a)) (q (w 0x336a1e9c84f1146 0x13c33886b30d72 0xc7418f801d01aa 0x263448682cb195a) (w 0x204c4458a01050e 0x1682500c8a3067e 0x226466dc5af07da 0x2cac321850917c2))) (q (q (w 0x140268bc89f0b02 0x169444c85531862 0xc7c576810f024e 0x30c6486897713ea) (w 0x17242a68bd30c95 0x1c9c3bc83890b9e 0x345c4508c310dba 0x290444c4bd3867e)) (q (w 0x179c08781270852 0x30c648689f5063e 0x1b743bc8b370c95 0x19044e985fb1862) (w 0x2f4c44d84dd0c86 0x280417082e90f66 0xa1c43c833f07a6 0x1fbc1e9c84f1146))))) (q (q (q (q (w 0x1b42500c23317d2 0x140c2a84b378b4e 0x1bbc60a8bd3893e 0x2fa6451864518a2) (w 0x166643285991401 0x28062fc881108a5 0x16922ccc37d0b31 0xdbc2cc4c31840e)) (q (w 0x345e0c287d08b33 0x100c1e6846d1305 0x193c2a581470c9a 0x20824c1c51b0a92) (w 0x152c06a80db009a 0x1cbc4758935156e 0xc7c36b867b15fe 0x33ca68cc509024e))) (q (q (w 0xfc42d04cf3884a 0x29040a5891a9a37 0x7dc1f885a50be2 0x226415e82b709ae) (w 0xa0c43c833f1a32 0x29020a5c813109e 0x52c14d80b50266 0x21e419f8d191132)) (q (w 0x204c432884f0506 0x274a0a5c17f1136 0x13743cb864304d2 0xb8c4c1889b0312) (w 0xe2417089a705d6 0x1cbc36e8779070e 0xc7c36b890d0d2e 0x222c0a587d10222)))) (q (q (q (w 0x21e419f8283109e 0x28ca0a5c5df10ca 0x260e42787b31962 0xb9c1718261140d) (w 0x5541c3838901aa 0x1b4035867b0dba 0xc7c54a86d7121a 0x52c4c14a33867e)) (q (w 0xa0c43c833f0fde 0x226a0a5c8650b32 0x28cc3cb84d70312 0x7dc68787d10222) (w 0xa7415e82b707a6 0x227444589830296 0xa0c119884f1026 0x219443c833f0b32))) (q (q (w 0x36c332414b8fde 0x135e0fb825287a7 0x28120a5c37d0295 0x11b404a8017079a) (w 0x152c3268405008a 0x51c0ab81550a92 0x19ec39787790292 0xc7c36b890d0d2e)) (q (w 0x5e1a381110a36 0x31da0a5c36f0295 0x28ce0f8859983ce 0x2a561af83611029) (w 0x31fa687c58d1141 0x25b41c54c7f8b0a 0x176a4b6c269084a 0x16d46774d198b76))))))) (q (q (q (q (q (q (w 0x34762fd8a0899df 0x1b744bb8b8b0bed 0xb8444c838b024e 0x197416285030a5e) (w 0x9b440a8615018e 0x31e5198a9504aa 0xb1622e83fb0875 0x2e2e0e385571775)) (q (w 0x2a5268fc5ad0bb5 0x348e4538d219466 0x17ec30686d91149 0x22642978d230cba) (w 0x1b8446f88f511d6 0x229c44d838b0dba 0x2052691c25505d2 0x197411586151466))) (q (q (w 0x14e4690cd210cbe 0x32e2691c8a71a46 0x349619e82e91666 0x308446f86dd1979) (w 0x155c4e08b149a4f 0x21941228a33018e 0x1fbc43c814b114e 0x19642c985f4818f)) (q (w 0x18c42bd84d29467 0x17ec30685eb114a 0x226427e84fb1466 0x135a269c10f024e) (w 0x237c0ab832100d2 0x14bc44c44d7921a 0x23d426b812709a6 0x21e41c386dd0dc2)))) (q (q (q (w 0x30ea269ca95038e 0x134c17089a70b12 0x17ac2b944d3952a 0x43c093889909f6) (w 0x18c40e3857b09ae 0x183430a88a5102a 0xb122f5c65d0bf6 0x23ac2758ac901aa)) (q (w 0x152c44c83c3024e 0x140c2978b730a92 0x25dc47a872f0bd6 0x1b7437086e511be) (w 0x177c44f889d070e 0x137c5b942c599de 0x269c30686410cba 0x227c26982c505c2))) (q (q (w 0x1772162c879109e 0x227c2dc83af0b1e 0x2e2c47883ae89a7 0x19743098615102a) (w 0x22c66c458f913e 0x1c9c1c581570a96 0x1c844bb86e70d42 0x18545c588148bd7)) (q (w 0xb8432089a69467 0x2afc275849f0bd6 0x49c51985f70852 0x140c2978b731132) (w 0xb1419b8cef0b1e 0xb166838879113e 0x43c09384fd1131 0x219406382c48bd7))))) (q (q (q (q (w 0x31e0a588a70fde 0xb164278d230fdd 0x23ac2f5ccd10bd5 0x71c36e88df09ae) (w 0x219419b8a95197a 0x1ecc658814b114e 0x33bc2c74a33909e 0x52c4538a330b1f)) (q (w 0x1ecc3f78cb1058a 0x1dba162c8650296 0x13ac2a4842912b2 0x1a6c46f89c90e4e) (w 0x226444d812711d6 0xb14281852f0a72 0x21e443280c71962 0x31e0a588a70fde))) (q (q (w 0x1772162c50b0ea5 0x14640a34a338b06 0x199434189b3017a 0x35406d82850096) (w 0x2ac40ab831f0642 0x1b7c46f890d0d2a 0xe1c25b84b30dba 0x183445289a7131e)) (q (w 0x227444586550bf6 0x21e419e884f1026 0x263a05ec1010222 0x183445289a7153a) (w 0x2f444d86550bf6 0x229c3e88879067a 0x1fbc06388650296 0x19c435c81fc817b)))) (q (q (q (w 0x35406d804b0426 0x2ac40ab83210292 0x1b7c46f890d0d2a 0x204c44583890dba) (w 0x954088833d0466 0x140c3f78879109e 0x20540318230850b 0x1a5412581c70292)) (q (w 0xe1c36e86df09ae 0x18542aa8651134e 0x21e419e86550c1a 0x2f414285030222) (w 0x1f443f7814b114e 0x1eca031c865018e 0x31c3e880631a4a 0x1fbc43c884f10ca))) (q (q (w 0x2f6230860a80c7 0x31e19b865d114d 0x24ec65681db19d9 0x227445289a70c62) (w 0x213c45182871026 0x76e43c83390676 0x15cc0f88c011029 0x55a118c553037e)) (q (w 0x258c09183230096 0xb9c142c0d501b6 0x186c1188c4f05a2 0x31c2fd85e503b6) (w 0x263448689f511ea 0x229c36e86e111be 0xcec42788a3050e 0xb42063c8790672)))))) (q (q (q (q (q (w 0x27d42f28231050a 0xa1c46f898d121a 0x127c49842319146 0x9bc45086430f2e) (w 0x205444d827103e2 0x186c11887271802 0x269c173865d0bf6 0x213c063838b05c2)) (q (w 0xcdc12a88a70466 0x5fc43c83390676 0x49c2f540c78fde 0x1b74486831f03e3) (w 0x21e406382550712 0x213c45182870fde 0x194c2c685d6818f 0x2bec40a4231952a))) (q (q (w 0x173c2a68c01093e 0x7c60f884d684df 0x269c31f826f1a1d 0x1c9c1c3838905c2) (w 0x2a540e381f10dba 0x7c643c82a70cba 0x49c21484fb1131 0x27d418f85e7021e)) (q (w 0x134c40a4285921a 0x2284118865f1a32 0x269c30d861904de 0x1b7439383870712) (w 0x229c0f885fb050a 0x228c14388790296 0x7c66838865109e 0x1cf43b481bd0ead)))) (q (q (q (w 0xe2c2e68bd50c62 0x204c44e88a5134e 0x1ba40de423190f2 0x754142c66d04df) (w 0x17940ed861b102a 0x1b844c689f511ea 0x8cc409889d0dba 0xcec42788a3050e)) (q (w 0x76e2fd88790672 0x32b400e81d70d5d 0xce419d82871276 0x1da4555863089a7) (w 0xe2c45084d3131a 0x227445289a70462 0x213c45182871026 0x19742fd88790672))) (q (q (w 0x2f8457d4231866e 0x8c430d881511e2 0xcdc32e8c0103b6 0x8cc432889f03e2) (w 0x190a0edc14b114e 0xc442dc858d17c2 0x219406381da8463 0x76e03187ef0296)) (q (w 0x15342dc85cf1141 0x190444d849f17c2 0x134e44f86591a1a 0xd8c26bc2210b39) (w 0x205228cc5530cbe 0x8c644f82310b76 0x2f542aac73d0379 0x179428c82311142))))) (q (q (q (q (w 0xb8c26985fb0c36 0xe1c1c482e1134e 0x52c4538813113a 0x1b7436a875b0e5e) (w 0xa1c18f86d7121a 0xcf4088884f1146 0x8c643288790fa2 0x76e03187ef03b6)) (q (w 0x4443e88d21018d 0xe2436e890d063e 0x1fbc43c88a704aa 0x2ec41af829a818f) (w 0xc7c09388990b1e 0x269c1c386dd121a 0x21e40a588a710ca 0x2d454b45198506))) (q (q (w 0x183432e835f0536 0x52c45381f10a32 0x269c30684d283e3 0x1b741c3838905c2) (w 0xc7c36b890d0e5e 0x7c43e882310222 0x52c4538865018e 0x76c14187ef10f2)) (q (w 0x198c0bd8066818f 0x29c0db82bd02a2 0xa8c14e80090162 0x5ec117806683e3) (w 0x2405880a702a2 0x197c2f685ef1816 0xcf43e881f10cba 0x21940ed80c7066e)))) (q (q (q (w 0x19e43c814b114e 0xa0c14380631145 0x1fba031c84f10ca 0x1cd465c40c79306) (w 0x163c45341db8222 0x19c43c80c7066e 0x332a0f8c14b00c6 0x19ec47588990982)) (q (w 0x17ec2f384290d96 0x32c465686c70eb2 0x228c32e8865109e 0xba4063833703e2) (w 0x229c42780670f66 0x18c3f788790296 0x11741fd8a0480cf 0x35406d804d018f))) (q (q (w 0x2b2427585490a96 0x2bfc39788eb126a 0x49c18f86d70cf6 0x14e444c83c31136) (w 0x2274445852f16e6 0x140c3f78813113e 0x8be0888a0283e3 0x35406d80450cc9)) (q (w 0x1160888ab102ae 0x19ec0a482190cda 0xb8c18f86d70d2e 0x222c1c4838705ce) (w 0x21e44278813113a 0x1f4411781110a06 0x7c63f7884f03e2 0x35406d804b018d)))))))) (q (q (q (q (q (q (q (w 0x2b2427585490a96 0x1cbc0aa81570646 0x1b9446f890d12ee 0x2b22063c1270dba) (w 0x12c026832312f6 0x55c06a80db0cca 0x12fa025c12702aa 0x1c9c2758549085e)) (q (w 0x12c34d88df1392 0x6a438186ad1146 0xbac17384df0cda 0x227444582e1134e) (w 0xf0c080884f1026 0x3362026c879024e 0x222c025866d04ca 0x109a025c813113a))) (q (q (w 0x6a45ea870904ca 0xfec37986f50d52 0x13ac2a4854b08ba 0x237c4e487271592) (w 0x1341c5804b0d36 0xf0c44d8127018e 0x14bc5b985391132 0xcec19e83390fa2)) (q (w 0x227c44e888b03e2 0x1fbc43c884f1026 0x117448a404b8a06 0x13ac16485490676) (w 0x32f4179838b07f6 0x25c44e486770e4e 0x1a6c34e88df018e 0x226c09388eb154e)))) (q (q (q (w 0x2dcc29c88990786 0x227c44e888b0a5e 0x13617485031026 0x1343e8833d03b5) (w 0x19c02587b31962 0x229c427886500c6 0xdf43f788790296 0x1360878ce68097)) (q (w 0x28da031c60d0cb9 0x228a033c6dd121a 0xdbc02540c7850e 0x4061ad88148097) (w 0x11420283cd1365 0x5242a4854b08ce 0x1a5c33d872f028e 0x2cdc32540458222))) (q (q (w 0x51e4508d0b0bf6 0x1baa0a5c04b06fd 0x12dc25981bd0a2e 0x76e3778a3f182a) (w 0x25920f8c8a318a2 0x25cc6378b3b19e2 0xcfc2ab8be70b4e 0x7c210cc25510ca)) (q (w 0x7c6453889d1116 0xcfc28485470c9d 0x8c65978c10845f 0x8bc44c429d87e2) (w 0x7c42ab8219053a 0x22841c386df135e 0xcfc44d88370b7e 0x22944d38865114e))))) (q (q (q (q (w 0x7c60a588790096 0x155c47f8b5f182d 0x22645c487d08433 0x2cac28185090a36) (w 0xcfc41b85bf1142 0x219444d81f1045f 0x52c43c88a70096 0x30346458b4683e3)) (q (w 0x2fa2151c55716be 0x229c43c88a5134e 0x10165f285508593 0xb244e9842788f6) (w 0x16fc4508c6f0546 0x52c0f88837113e 0x229c0258879067e 0x11436b414b90ca))) (q (q (w 0x116088851b0642 0x1e5c167806f0d91 0x1f440be81811962 0x204c44e888b008a) (w 0x200a0f8c89b109e 0x155c40885f508fe 0x10be4de82ca8593 0x228a0f8c1f1114d)) (q (w 0x2a6c14182870592 0x1f440be8cb10593 0x227c44e888b008a 0x226c453884f1026) (w 0x119e47a8a0888bb 0x22840a5845d10c9 0x90402588370b7e 0x20dc0a5886503e2)))) (q (q (q (w 0x248444c41f18096 0x117657683f10e42 0xa1c00b8cf50605 0x222c22e89251146) (w 0x226c4278813113a 0x21940f881f7047e 0x12c41b88a70296 0x5f402287d083e3)) (q (w 0x226c409889d1116 0x1ecc0a58865114e 0x22943f781f105e2 0x31c00b4045909e) (w 0x5f422e87d1124a 0x8fc409889d1116 0xbc43d9804503ee 0x52c432884f03e2))) (q (q (w 0x20dc453889b0fde 0xb22022c8a50096 0x32c43cb82f100de 0x227c0be81810f66) (w 0x22942df88a1109e 0x35406d8b1a818f 0x19ec3ac815b176a 0x204c44586cb0d8e)) (q (w 0xd1c06387d08303 0x52c4538865008a 0x11602588370fde 0x1ecc2fd830f1a15) (w 0x1d6c2a989410bca 0x1b5c36a85730cf6 0x10bc18e81bf0482 0xa1c2df89d31142)))))) (q (q (q (q (q (w 0x7c66628520818f 0x190a164c27f0bb9 0x31c1708d0b03e2 0x213c44f82191146) (w 0x20dc2df88a113a6 0x1cf42fd8b8e818f 0x1a6c33a8d0b0eb2 0xc0c4a082ed05c2)) (q (w 0xd141a0817d0f66 0x5c3e8883700de 0xa1c44d82c90f2e 0x213c44f82191146) (w 0x222c44e8813114e 0x1ddc2fd865683e3 0x16942d385b10aa6 0x7c406381f70b42))) (q (q (w 0xb243cb806f08ba 0x274c10c88a3050e 0x227c2df88a1008a 0x12c41b884f10ca) (w 0x229c44d87ef0296 0xbbc0e082ca808b 0x7c608f8d08818f 0xa8e2ab877b0545)) (q (w 0x15442ea849f1641 0x2f1c32585030b4e 0x1b5448688f50ef2 0xbbc4b142ed863a) (w 0x35406d8bb505ca 0x6044df875b189e 0x8f40fd81f90daa 0x4441768a37047e)))) (q (q (q (w 0x22946288d17068e 0x16fc45087ef114e 0x36e4518287106e 0x2a8c1c7847b0c85) (w 0x228415180db13a6 0x20dc427889f0b7e 0x35606a83d281b7 0x12c43280db0089)) (q (w 0x1160a583710296 0x176a06dc5090c99 0x22840a5c5ad17ce 0x11402588370b7e) (w 0x27bc11b842e8303 0x21940c088a3050e 0xa8e0258837109e 0x8e411e89490709))) (q (q (w 0xa8c0c088a3050e 0x12c41b884f10ca 0x2282151c879134e 0x17a2172c5bf1672) (w 0x1d940de85e5017a 0x2f633686750dd2 0x12c176c2e5106d 0x155c19242ef808a)) (q (w 0xa8e17782a28607 0x14ec5b98583198d 0x22842d6865f0cb6 0x20dc0c0889f0b7e) (w 0x1f4419b80450096 0x21e443282a3067a 0x114025883705ca 0x4061ac81008547))))) (q (q (q (q (w 0x197c32d847d0c41 0x22842d68aa10202 0x20dc44f85bf0302 0x40615180450096) (w 0x19c20c0c06900a9 0x2282177c07300e2 0x40413b83858b7e 0xa8c022804b106e)) (q (w 0x12e05a829a808b 0x2282080c6130cb9 0xa8e12a825d1a3e 0x1121c7ccb10fdd) (w 0x2bb411843d386f2 0xe1c36e89770aae 0xf4c44d8865067e 0xdec0224231914e))) (q (q (w 0x33e2118c2310fde 0x76c451442f82d2 0x2274432889b067e 0x229c1188c511116) (w 0x117449241db914a 0x2262118c1f7047e 0x155c1188d05053a 0x219444e888b0b7e)) (q (w 0x226c3f783d3106e 0x8c6022837b114e 0x142468282370f8d 0x29222ec5bf067e) (w 0x1c2c2a481bd0966 0x29644fa872f0dd2 0x2f1c3e387790f02 0x287c011810c814b)))) (q (q (q (w 0x4dc4b283bf01da 0x13f41458b5b0192 0x146c3e883f11792 0x117444c80a50a06) (w 0x227444583d3106e 0xcfc44d80451026 0x29645188a510ca 0x1e5c2be8261199d)) (q (w 0x1f4421781710f8e 0x204c44e888b02d2 0x1fbc432833f1136 0x8c44518c51014a) (w 0xbec17c82f50f66 0x229c45281db05c2 0xc041828814814b 0x4de0bd87b28193))) (q (q (w 0x76e10f822b0b41 0x8c613e82791029 0xc8418e80a1188d 0x1141bc883684c3) (w 0x32413c818e885f 0x21e40528045060e 0xe2436f89af028e 0x2194453833f04aa)) (q (w 0x252c4508879014a 0x10bc2df8879014a 0x8cc117889a8193 0x219405288a7085e) (w 0x196a052c8790192 0x2dca064c2c1057e 0x1ab461d806307ba 0x20541138622828f))))))) (q (q (q (q (q (q (w 0x8be1488ba2831f 0x2af4276445d8aae 0x1b7448689770642 0x29ec3e8833d0712) (w 0x227c2938b731132 0x21e412a8a390a06 0x21945b38d1f0b5a 0x16144a9447f814a)) (q (w 0x8cc0a5818f0967 0x294217847f1a3e 0x10bc172842f070a 0x28e45ba40a5814a) (w 0x161c26f86428297 0x33545f4418f860e 0x11fe66b879685cb 0x1b045a082f50519))) (q (q (w 0x27417781f70506 0x23ac49a8321063e 0x237c2ef833f024e 0x2b9c2a8409d921a) (w 0x2a043e883af0a4a 0x6040ab810f0222 0x237c04e88990872 0x2194409889f1116)) (q (w 0x155c0528879058e 0x276022837b0fde 0x28cc6458c370bb5 0x27436e8bf704aa) (w 0x29443c8865113e 0x10bc45283850aae 0xb943e8409d914e 0x24344bb89af0e32)))) (q (q (q (w 0x228c19f86dd0dbe 0x319c23f8386851b 0xa3619f828d05cb 0x246c1f88c350aa1) (w 0x1b7c4d78bc70a06 0xa3444c82e51146 0x229c052809d067e 0x10bc452887910ca)) (q (w 0x11ec5eb8404813b 0x274052889f0b02 0xf4c41b838507a6 0xa3612e894a813b) (w 0xcf417d8cd30fa1 0xe12172c3890716 0x2b2428185511892 0x1a460c841707c6))) (q (q (w 0x25dc46f889f126a 0xbbc1bd87ee85df 0x11415182e50dba 0x21e4452809d014a) (w 0xa8e43283d3106e 0xfc42a88b9b16fd 0x148c2df88a10b5a 0x20dc1518899014a)) (q (w 0xbb2052c09d07a6 0x114052809d06f2 0x14245468cb4813b 0x1f6c2fe87de814b) (w 0xb9617583868547 0xa3a176c2eb0f91 0x142445942ef8eea 0x191c319438591ba))))) (q (q (q (q (w 0x288a1e9c769070e 0x16142ee442f84b6 0x19ac349812c88ff 0x1bcc201864e825b) (w 0x55a25bc2e315d2 0xe6424644bf91c2 0x28417744c1872a 0x9941c542ef832e)) (q (w 0x2b2c57544d385ce 0x37c33344df81be 0x1bc4ad45198dba 0x15f62db85a08a8f) (w 0x163e11682271919 0x22a3c25b0a8d 0x2a343be45b786de 0x173646a87d90952))) (q (q (w 0x1022f5c4a90a91 0x16fc00045ef87be 0x184e2188b648c17 0x2352310c113151d) (w 0x152c2a484250952 0x198e2c485768ca7 0x1772333c5090e21 0x1eaa335c58d04fa)) (q (w 0x1eba349ca15108a 0x1e9234bca151496 0x1aa62418cb101a6 0xe2a357c20118e1) (w 0x160410c46c18476 0x1b260058c6c8433 0x1bae30d830b0c81 0x2a32381c5b319f5)))) (q (q (q (w 0x166a384c77d0a16 0x1be41d94719963e 0x1d5e1d882d88e6b 0x1f6442c850b0b99) (w 0x188628586208b9b 0xcaa3b2c9e71191 0xbac3c7432b9192 0xe1c12d87758f42)) (q (w 0x140c53b47778712 0x1f1e1fb85a08f03 0x21163d185090f31 0x235a48acc910ffd) (w 0x22ba490c7d9069a 0xc8a4a4c7d90226 0xe224b1c2d1047a 0x1b4c36e8321046e))) (q (q (w 0x2eba4b2c69b11be 0x2c8a4c1c4a905d6 0x8fc53949bd8952 0x49c4b289350476) (w 0x8fc5f149bf867e 0x156c31749e78476 0x79c2eb49ef8abe 0x280e60388828baf)) (q (w 0x2142504c5810c85 0x2d52511c89901be 0x100e324864d0806 0x19361c58991196d) (w 0x25be34e823912dd 0x3b403c81d10065 0x4d409840338076 0x4c615e83648077)))))) (q (q (q (q (q (w 0x11fa09ac1271091 0x39438b4a3384fa 0xbac2548634947f 0xbb617687dc9497) (w 0x29ce4e682eb1899 0x1cc253bc5af0da1 0x29ee0058007001a 0x2a3e14384310bd1)) (q (w 0x19c2410c12b1041 0x1c6254ac1290256 0x1d5a555c3af0b66 0x29dc5f04abd893e) (w 0x2ba618385810c86 0x55a576c21f0d91 0x345004b1f8222 0xd6464c4b2186ca))) (q (q (w 0xd94500435b86b6 0x21d449a87fe965f 0x1b4c33b8962966f 0x22ea5a0c69b0d3a) (w 0x32645974b558b7e 0x1c40c4b2f801a 0x2a8240cc00d0016 0x231453d4aa18b5a)) (q (w 0x22cc093887294f7 0x2066456881896eb 0x2e6a5c5c4bb10e5 0x1eb25c7c925044a) (w 0x146c3ee4b8b9716 0x33343f74baf91ba 0x18742714bb18f2e 0x2f9e1f88c10976b)))) (q (q (q (w 0x27025f4c5bf11ad 0x16b44dd4c0786ca 0x2cde59b88b4982f 0x30d643a81271169) (w 0x1bc3cc81270f21 0x68261bc15902aa 0x1f72623c0f501f2 0x209c46588dd002e)) (q (w 0x15c2636c873112a 0xeec24d4c918ac6 0x32f62df88d4996b 0x327600580071939) (w 0x126424e83d909c9 0x331e63e8866998b 0x219a13dc27b08fd 0x31b2665c7cb0226))) (q (q (w 0x61c3d04ccf8506 0x2ac447587d2830f 0x33560ce85a499a7 0x335e3de84ab1141) (w 0x33663d684ab10c9 0x15a12fc23304bd 0xb1c354405782c6 0x188e0db862282c7)) (q (w 0x2e12354c55d16a5 0x27bc496455d8aba 0x15e0558056925b 0x2fd24b9c33f12e5) (w 0x1b2256bcad70056 0x47458b4b53844a 0x85610a831c962f 0x1f2a5c2c11d0fbd))))) (q (q (q (q (w 0x2d125fac8670a26 0x13044454ce780de 0x2194254886899db 0x22fc63687fc90cb) (w 0x33be1bc800098db 0x193c32585130545 0x1c92151c64b190a 0x12a44534c858516)) (q (w 0x44418f4cf19182 0x30f267cc34719eb 0x339c3c84c3d8a26 0xc72673c8670f96) (w 0x140c48d4cfb83ee 0x12a445d4d058852 0x21ca683c8d51142 0x174c3f84d0990ca))) (q (q (w 0x339c3f44d0f8c72 0x345e0ce8c4099cf 0x2b662848ad901b5 0x28fa690c07715ed) (w 0x140c58240e981d2 0x28fe28084fd0852 0x1cac37388f51651 0x172c58e4b058e66)) (q (w 0x2c16582854d0b9e 0x19fa58ec52f09f5 0x6642f44b298a12 0x12a44514199832e) (w 0x32062848c809a47 0x188a586c3f51619 0x349660b8a250442 0x6bc0cf8a251005)))) (q (q (q (w 0x1052694c1a1033a 0x209449a4d2b87c6 0x34be19f82469a5b 0xd8a698cb930829) (w 0x2cc2fc4d33857e 0x28644234d358162 0x34de1df8a1e9433 0x14607845714d5)) (q (w 0x29ae0028ad688af 0x17c42bb863b05bd 0x113c2fc45f19846 0x110c527463b852e) (w 0x10345e4444394a6 0x60c4a64a4f8752 0x158c2b285d4929b 0x2b5e6488adc94a7))) (q (q (w 0x308a56ec07f15ed 0xeec1998bdd0342 0x2bde1f58a688667 0xe3a607c9e50aa1) (w 0x32c55a416382c6 0x26141fa8332871f 0x940e94c91923e 0x15dc1f089e9048a)) (q (w 0x32b2012c5830bba 0x6b468b4245920e 0x66c0d58b149a2f 0x34e663781a118de) (w 0x2e9268bc1a11a2d 0x58402a4ba5827a 0x6d418989ea9a77 0xfc45e44d3d8376))))))))) (q (q (q (q (q (q (q (q (w 0x350603f87309a7f 0x212a58dc39b1635 0x2e1445a46978d2e 0x13ae09384ea970b) (w 0x1afa549c8eb1526 0x284235fc11d068e 0x26fc6774d4385e2 0x351e30883309a8b)) (q (w 0x352613e82791031 0x14ca6a5c58d1031 0x2b7c56445338786 0x35361be800095bf) (w 0x17e26a7c20b0b41 0x354624c8c0b015a 0x2ac24cbc99702a9 0x3ea599c33d1666))) (q (q (w 0x18e418f40fb82fa 0x24a649488829aa7 0x339a6aac6930715 0x21d43e587e91796) (w 0x71c3314bcb90ce 0x198e0678bea838f 0x301a598c2e91661 0x282c39b4beb9932)) (q (w 0x282c5e34c07987a 0x6fc1294a0b863e 0x564167825500d2 0x1b9c35086cd0716) (w 0x13d62c684f4987b 0x13d2673cc330ff5 0x6cc2c6830d0a86 0x58c3f3430d84ee)))) (q (q (q (w 0x144c35f41639962 0x1d3c3088b2089eb 0x16c40ed85da8a87 0x26764ce848c8d7f) (w 0x27523a9c97b0ea5 0x29aa4eac15511d6 0xb043134a6b804e 0xc4a313c3311412)) (q (w 0x23845f943138582 0x5bc3ed48e1926a 0x44425f88469643 0x32c603b8418897f) (w 0x355e001800901f9 0x28e22f80a31409 0x281623580971409 0x2c2a6acc44d1569))) (q (q (w 0x18641984b0b8b76 0x1b441158aa29ab7 0x2db65b683168457 0x334081809702a9) (w 0x3362df8842812f 0x234a6aec3770415 0x11dc23c85bf145a 0x358664888a29abf)) (q (w 0xeba6b1c49f0952 0x15cc3c681e918d6 0x1c341c34c6b8b12 0x216c1d880d30916) (w 0x7a418288850aee 0x31ac31f865705c2 0x2f843df849f0b12 0x195e46484c31146))))) (q (q (q (q (w 0xde43998b3110b5 0x357c28588430a92 0xd641af88850fb6 0x22c419b86570656) (w 0x11dc5ad865d17de 0xebc45e87bf08f2 0x232424f8a6d17c2 0x2cc62b484148caf)) (q (w 0x32630d80c90c7e 0x1fec56e8a671ab9 0x26143ed88a30e12 0x127c2938b731162) (w 0x299e38183a31192 0x1fea6aec12715a1 0xeec4518d5d06fa 0xcac06681c70762))) (q (q (w 0x10526aec6590c36 0x35726afc65707b2 0x127c4388d5f0b66 0x3326aec8b117de) (w 0x16cc6af49b99372 0xcac64b88d29acb 0x168464789b90402 0x7fc06649b99aca)) (q (w 0x35746af870314ce 0x2ce446984e71372 0x21439249b990b6 0x2f2462d820b14cf) (w 0x26a402e8bef0516 0x1c0c4c483290a56 0x1765ad88c90746 0x17602e874d0cad)))) (q (q (q (w 0xf741ec89db0199 0x2ce446986571372 0xca64648a6d117a 0x307420c82510199) (w 0xf6659c88d307b2 0x4742a4897909d9 0xd7c43887db0a16 0x164c635832b17fe)) (q (w 0x11e453c865d0b6a 0xf8c1ec8c55075e 0x29b445e849f0652 0xfc402e43299192) (w 0x234c1bc80cc80bb 0xca41f589b91672 0xd8a1ecc05d1162 0x2fbc193838d029e))) (q (q (w 0x22f44c388f10826 0x1c0c2cd80c907b2 0xca41d183eb0b66 0x176464805d1162) (w 0x29d2064c1eb10f5 0x53e65285fd1346 0xc9e143811109bd 0x122a194c28709bd)) (q (w 0x10c4277438d932a 0x190415f865c87b3 0x108424643dd8c36 0x195e05c87fc8843) (w 0x25e62c0847b0661 0x10da4c4c17f0f85 0x6cc29044378762 0x276e143886e9373)))))) (q (q (q (q (q (w 0x29e6143812709bd 0x147625787230a39 0x1c8e08988250ef9 0x212a5ffc08f0831) (w 0x1a5a60ec7af01a6 0x140c27446978d26 0x1c1629a870498b7 0x261a647ccab0e1d)) (q (w 0x325e2a886511472 0x34b25f6c5bb17d9 0x1e3440e4cab824e 0x3400580070b72) (w 0x186c11586d11932 0xcc46ad8c050ace 0x2e293865c800f 0x3666989d510cd))) (q (q (w 0x7f61f386bb03f9 0x13bc108805307fa 0x2bfc191831f09d6 0x17a43af875d0cfa) (w 0xdd40004211824e 0x176a40ec3170d77 0x301651982311a2a 0x18f2161c2bf0585)) (q (w 0x9541464cd38ad2 0x18f41898642851b 0x1f4417481368627 0x10641f48b46826f) (w 0x142c2764b47882e 0x1141ba89189a2b 0x7860f0873e9233 0x21e44d388f9153d)))) (q (q (q (w 0xdd4022473f8c56 0xd54259881491f3 0x34b62d6865b06a6 0x23ee12a857b11f5) (w 0x176c2ea88a5134e 0x21e469685fb0da2 0x22842d6804506d6 0x23ec2ea4d2d9232)) (q (w 0x43c5d848fb8bb6 0x356e1b580449763 0x229c1758c5113f5 0x1b9c14683889abb) (w 0x4e427f4d5f8f06 0x1424271889908de 0x226c0f7831113da 0x17ec4bc8d0b0662))) (q (q (w 0x357c327864b0a06 0x20541b48d5d114a 0x227c2d385930b62 0x7be19b8879114e) (w 0xda668585211411 0x32342c7823113f2 0x314447d44e3914a 0x20dc0f784e305d6)) (q (w 0x10c04441ef90f2 0x330c06a841715ea 0x1fbc33682310f2e 0xd241bb81d508fe) (w 0x16c46ae88150696 0x314447d85a70b26 0x222c409889d05d6 0x356c43c88a7106e))))) (q (q (q (q (w 0x246445088f91a5a 0x2ec2021c045109e 0x20dc022833506ee 0x27e4646423191f2) (w 0xa0c11882010b2a 0x1b7446f89f50bca 0x154c4518797103a 0x23e46ad81ef10f2)) (q (w 0x22941b48045109e 0x24644508d2d0086 0x7be48c88a1180a 0x22642818b5b1a7d) (w 0x1b9439780390a92 0x127c6028797103a 0x17ec4bc83311136 0x22941b482e103de))) (q (q (w 0x2464450889f0086 0x21e469688a7008a 0x24644a540439ab6 0x10c0db81b30502) (w 0x1b820f7cd5b11f2 0x314421785dd08ce 0xa040f788a5134e 0x23e441b884f0f2e)) (q (w 0x21e469689191142 0x10c0db81b31ab6 0x127c2a882b883df 0x23d432486330a06) (w 0xe2c36f86e1135e 0x5ec59885dd04aa 0x164c6ae834d0fa2 0x269c62888fb0b4e)))) (q (q (q (w 0x2464450884f114a 0x356c43c8d2d114e 0x2bd401d423183de 0xa0c1a683350fa2) (w 0x27d44d785e50c96 0x4da01dc6dd0dbe 0x213c1c4838b069a 0x1fbc3238d26826f)) (q (w 0xcd41bb8549021e 0xc2c15b849f0f66 0x25e468583311136 0x1b9401d872f0bf6) (w 0x169c2ca8593026e 0x228c44f884f0da2 0x34b445380450aa6 0xb0c0f78d5b10f2))) (q (q (w 0x246445082310b02 0x21e4118828d0086 0xee47c88371ab6 0x146c44c8ca30fa1) (w 0x338a021c5030a12 0x142466841378a52 0x127c2a8889b0086 0x23d432486330a06)) (q (w 0xe2c36f86e1135e 0x1144528c51134e 0x2c1a021c879114e 0x356c0218cb318d6) (w 0x169c12a8b5f12a6 0x228444f85d50bba 0xee01d88f91232 0x17ec6288ce90cb5))))))) (q (q (q (q (q (q (w 0x5bc0b141ef91f6 0x1424167817b1136 0x10bc32482390f2e 0x1b344d780431132) (w 0x1dcc3b581370dce 0x314439f86310fa2 0x7bc2d385ad114e 0x213c0228879134e)) (q (w 0x15ec47c8837113e 0x160445285830b0a 0x356c48c88a10076 0x10e03d84188077) (w 0x1e5a09bc6550075 0x1f44373817b085e 0x213c318873f0ee6 0x21e42bd8d2d114e))) (q (q (w 0x20542ab8c7083df 0x17ec09b832d0526 0x2464450803b03de 0x4de0228375106e) (w 0x265c26380a1051d 0x296435e82390476 0xbba050c9e11aaa 0x18c402480190c0a)) (q (w 0x5540ac82cd059e 0x1b8446f898d11ea 0x1ecc0b180a10dba 0xdd43f78837026e) (w 0x222c409889d06ee 0xec2ef8319109e 0x15ec0228d2d114e 0x356c4d38879114a)))) (q (q (q (w 0x24642c288a0808b 0x11648c89d3008a 0x11401d85570061 0x11401d859911f2) (w 0x246445080450bba 0x214c4d586ce8077 0x128425386f4808b 0x4de08e84ec8143)) (q (w 0x12ac2a689ad03d5 0x8c619e8a1883df 0x217a146c11d1a29 0xacc50342b796ce) (w 0x40c0ef8013042e 0x564083838b012e 0x107c21189b283bf 0x8c085803e842f))) (q (q (w 0x15dc20c81e9011a 0x161c1db864307c2 0xd5453d402389b2 0x77c1c3403f86a6) (w 0x42e4718386811b 0x77e07a80f90e61 0x1fc2159c4311605 0xae616c848b1446)) (q (w 0xb0e43982eb10c1 0xd563fd8ad110b5 0x21ba1b4cce710b5 0x33e21f0c8af024e) (w 0x2654656446792fa 0x138e624800689b3 0x13fe656899117e5 0x94a290c07d18ad))))) (q (q (q (q (w 0x1864240458f8b2e 0x142406288d911b6 0x154445e87e51ac6 0xebc3928ac90a06) (w 0x1541f583f51162 0x272446489f3076e 0xf8c20c849f0d36 0x5fc4ef40c5882e)) (q (w 0x12a41c387bf117a 0x221418c82eb0962 0x2fdc12a8aa28b2b 0x165446c800711b6) (w 0x28222cac49f110a 0x10143f24599861e 0x127c46482770b32 0x1efc0c588bc880b))) (q (q (w 0x101446c84b10952 0x21c43a58b20880b 0x16661b8888506ee 0xcfc0b78d3b0545) (w 0x1b7c4d785ad11b6 0x127c59185a70b32 0x216c175837710e2 0x16661b8888506f6)) (q (w 0x1664302c5bf11a5 0x22ccc37d0002 0x19561be86318c0a 0x12ec4518b710f7d) (w 0xcdc239898f0952 0x28b432f8b690bf6 0xdec42d82eb0c56 0x19542d68371110a)))) (q (q (q (w 0x2dc4691854888e7 0x262c37287bf0e5e 0x11c43ed89df0e96 0xbac1bb88710a76) (w 0xdc4442837b10b6 0x277c4c546cf8a06 0x2e04075852f0f7e 0x140c1b888850936)) (q (w 0x349423986cf1586 0x16b41bb862b06fa 0x26f445140eb8caa 0x216c17585ad01d6) (w 0x19541b8888506f6 0x4bc1f88a5481d7 0x146c28487db1162 0x358c2a444739192))) (q (q (w 0x11cc40088b08d9f 0x1b9439786cf0a12 0x21c407588db17e6 0xdec42d82eb06ee) (w 0x22c2075c371110a 0x105c69d83e3026e 0x1d2c36e897702c2 0x1544281816f0fb6)) (q (w 0x216c175837710e2 0x22f41b8888506f6 0x2e2445840eb81d6 0x1cbc32780390a06) (w 0x1b7c37287db135e 0x236c19f8bf3107e 0x21c459185a70b5a 0xdec42d82eb06ee)))))) (q (q (q (q (q (w 0x127c32a8371110a 0x1664075413781d6 0x1a075c137117a 0x3ac46c805d80ba) (w 0x23242c08426826f 0x4de09b80eb11b2 0x11cc458874d0e71 0x236c19f8b2b0a12)) (q (w 0xdc4442837710e2 0x4dc45e80eb11b2 0x17607588d900ba 0x1812075c4d70cbd) (w 0x1761be800100ba 0x126a09bcd2b154d 0x33c45187bf099e 0x216c09b80cb01be))) (q (q (w 0x16fc42183b706f2 0x236c5b9852f1162 0x1fec46489df067e 0x4de281887100ba) (w 0x1a4213cc571145 0x1743fd8935124e 0x228c572836888e7 0x11cc45883f1130a)) (q (w 0x210c46f837910b6 0x4dc1c485bf0dba 0x55209bc87100ba 0x43c21483b1133a) (w 0xfc427e84f70836 0x1fec1bc885b01be 0x126e09b860b00ba 0x2040428cf70e49)))) (q (q (q (w 0x4dc24d85bf1086 0x296c3a88a668103 0x210c1f883bb0516 0x4dc04088a30b7e) (w 0x1bac57d832a8103 0x23644788c0117c2 0xbac19b89df0f7e 0xe2c1c488db05d2)) (q (w 0x11cc46f86dd17ee 0x16fc421837910b6 0x20445888711192 0x1544584081826e) (w 0x21602e87fb024e 0x10a420c80c50895 0x22c447783e309de 0x1a744e4899b15e2))) (q (q (w 0x37c0428aeb0d36 0x216c290807d1146 0x9a4421879f06f2 0x1743fd808104ba) (w 0x15b42c7408190e2 0x17742ed84170832 0x3492062c27500fa 0x30644a984e30ad2)) (q (w 0x26fc46d88c90832 0x20446980c50002 0x4de02e87fb10e2 0x277c12ec5ad0295) (w 0x24d44b28275866e 0x26fc46d813700d2 0x1743fd88c9024e 0x234c062800110e2))))) (q (q (q (q (w 0x44405b41378102 0x1f6c02f86df05c2 0x140c2948bf712e6 0xa2c12a85a711b6) (w 0x17742ea89530656 0x15a435f8a330e4a 0x2a0c1f88079076e 0x1fec4648be700aa)) (q (w 0x3141c0887100ba 0x234c09b88b11a06 0x2f84504405f8102 0xba417587bf11b2) (w 0x109a05bc8c905c2 0x3c446c40c581be 0x2de17580b711b6 0x3c61758aa311b1))) (q (q (w 0x2de5fb80b70715 0x236c2d3833f0c9d 0x140c29784151726 0xfc43ed84fd14aa) (w 0x55c458810f0222 0x1743fd88c9126a 0x1b7c4d786dd11be 0xde4062885a826f)) (q (w 0x1bc042884302aa 0x1b7446f813700d2 0x30c209bc05d0ff6 0x3140aa442787ea) (w 0xde442d805d0ff6 0x349c1798c12818b 0x24c26286650f7e 0x231c44983bd0e4a)))) (q (q (q (w 0xef602e87fb1046 0x112e06f85950915 0x109c1de84739146 0x1fec4648b5f075e) (w 0xde442d838100ba 0x214062869d1336 0x317412943bd8762 0x15bc2b480b704aa)) (q (w 0x11ca05bc37910b6 0xec405b83bd076a 0x216c1c0805d0ff6 0x31434e899b06f2) (w 0x216c2698419010a 0x1bc035884306f2 0x4dc02e87fb00da 0x266c1c0844a816f))) (q (q (w 0xec41bc885b0d3a 0x1fec04281570832 0xeec45140c580ba 0x2dc09b8419018a) (w 0x204469805f0f3e 0x9d446d40c590e2 0x3140008c6712ca 0x232404280b702ae)) (q (w 0x1e7c09b805d0ff6 0x21c404088d300be 0x1f6c19b825c816f 0x319c25f838911b6) (w 0x1fec464800104b6 0x2fca062c87100ba 0x216c68f88db01e2 0x1a406283790492)))))))) (q (q (q (q (q (q (w 0x17c3cf8137016e 0x17e04088d310e2 0x3302040c1890f3d 0x236465c80cf05e2) (w 0xe4c0c58aa30f7e 0x6143ed83470222 0x1743fd85bf11a6 0xdbc000836d10b6)) (q (w 0x2de438805f110a 0x234c062c5ad1649 0x405b88db0b7e 0x2de02f888506de) (w 0x17c442836f0c61 0x1014042835481e3 0x315c20c88a30762 0x21c41b6805d00d2))) (q (q (w 0x216078805f110a 0x23241f88b5d14a9 0x49c08888b10fb6 0x4de02e87fb021e) (w 0x926451840515a1 0x1fec20a89850762 0x9761b6885b00ba 0x1fec1d883bb0491)) (q (w 0x9261b6885b00ba 0x140c3ed85ad17f5 0x2adc564828d11b6 0x1a6c4e4825d07c6) (w 0x1743fd813702ae 0x97454188b084bb 0x3c404281370492 0x17c44280b7117a)))) (q (q (q (w 0x2a4086405f90e2 0xba406789e2810b 0x3c612a8c7e816f 0x18fc30c8a6f0c85) (w 0x37c4ce8c32826f 0x13f450985008493 0x9d6136836484bb 0x22ea064c0c910f1)) (q (w 0x24841c4428d99ae 0x24543f943559106 0x816102859c876b 0x2a4a1dec711115d) (w 0x2efa202c4310a12 0x34c245444b8952 0x2ac224dc4ab08e7 0x3194044446788ce))) (q (q (w 0x13ac2f080da898b 0x113c07a849c81b7 0x186400544cf8776 0x10fc5ce400b874a) (w 0x15945a944d3874a 0x138e1b5805e89af 0x2a074c0ed01d1 0x103c527400b875a)) (q (w 0xeb61d684d289d7 0x1ada269ccc91765 0x156c0f04195832a 0x28e1cc80a283c3) (w 0x2ad215cc4830571 0x159c64b45218be2 0x12de1c184b68ab7 0x55a290c3bb0a41))))) (q (q (q (q (w 0x15b6037825b11ce 0x1db22c7cb510911 0x28bc3f345958952 0x17c66328c568b33) (w 0x10c45494631985e 0x1ed406788508cab 0x1eb417d88728d6f 0x16142eb85728d9f)) (q (w 0x1ffc48e87ea8baf 0x82a39fc7f10fd2 0x332c0ab476b9492 0xa642fc4797994e) (w 0x16643fe4299889e 0xb0e16188488f67 0x216444182eb11a9 0x204e0be87bc8fa3))) (q (q (w 0x8b6031822d1385 0x349a40ec2eb17e5 0x9a43c54837867e 0x1cfe39f87eb0ff2) (w 0x27743e5834d10e9 0x213e30a82a68f17 0x140213ac27104e9 0x25d222ac4fd08aa)) (q (w 0xfec5524879867e 0x114c3d480849137 0x1692042c3f107ea 0xc8a26bc59b09ae) (w 0x10c414384ef12f6 0xb444ca848c914b 0x8c04d8550914f 0x16045ec897908f6)))) (q (q (q (w 0x21a41ce88668137 0x11ee404886310e2 0x136a471cbe117e1 0xdb401d447788ee) (w 0x134424c409d813a 0x184458882d289b7 0x86c336461189ae 0xe1c0ee864f1452)) (q (w 0x83c0ca48e78712 0x65618f831d009e 0x83e3d282fb0ff9 0x23e63e2833d1aa5) (w 0x197a157c3cd055d 0x24665b983af0b72 0x11de2c0847717c9 0x28da48ec5bf19dd))) (q (q (w 0xa1c603494b92f6 0x25d6218820892e7 0x21624bcc3071a19 0x5fc3de498b86f2) (w 0x44c31c87ca932b 0x14e43eb89868c73 0x174c31c88668faf 0xe461c881548ba7)) (q (w 0x2a1a31cc5bb1471 0x28ac61c49a78c1a 0x26b63ac86d3146e 0x270e3da82e910f5) (w 0x31fa09ac13510a1 0x24243da49d384e2 0x226644c887b1166 0x24263fe84b10f49)))))) (q (q (q (q (q (w 0x261420c805b0665 0xabc2a4491f923e 0x1c9c1c483870a96 0x1a6c46f86950dba) (w 0x177c39c42af867a 0x3ae2da80ea8e73 0x269c66482bf17d5 0x34d215fc0630d5a)) (q (w 0x41465d49df8aae 0x402082c4411022 0x137c3f941018a76 0x1d341d7453b90a6) (w 0xdd4430474d96b6 0x281e35088eb13e7 0x1dcc2a685cb0c69 0x221c34b8a070e66))) (q (q (w 0x2222509c5bf0002 0xe431a8a131406 0x12ec50387330ee6 0x212c0678697110e) (w 0x1240964a038f5e 0x25c1678cad0032 0x1a44366894102aa 0x2efc31987730d42)) (q (w 0x21dc4a988890bfa 0x281e06784bb101a 0x33c3668cad13e5 0x1e4c145894293e7) (w 0x220c49883f100aa 0x18d4281857b140e 0x27cc39987730a92 0x12ec1198a0310f6)))) (q (q (q (w 0x1ebc34b884b110e 0x254c2e588829287 0x18d42fe857b1112 0x27ce25d87730db2) (w 0x1c4501c3d11409 0x41c08182cf0032 0x1a44366894102aa 0x152420089f30d42)) (q (w 0x203443b887f0a9a 0xb3a4f9c0cf0976 0x1a8436689410482 0x250c00089f30e66) (w 0x212c44387af019e 0x311448049438d2e 0xc824f9ccb50776 0x12cc140471f8e3e))) (q (q (w 0xac6394a079a3e 0x1a4124402b8052 0x11444ef8a409427 0xac2ab8a21101e) (w 0xafe11682be8057 0x31a464681e71965 0x17be0fa85ee9433 0xeba515c5fd1871)) (q (w 0xc72517c68515ce 0x1f32524c7330cfa 0x49c2774a4f8306 0x1efa533c43114b7) (w 0x29be3fd88a31522 0x22ac4638c631139 0x121a44ec55f0ab2 0x1bc3fc4ac38952))))) (q (q (q (q (w 0x17b45ca4ac98f3a 0x2bc61f58af48bdb 0x21ba581c3eb1821 0x17b41504b218b7e) (w 0x2bc45f08641057a 0x3b416f89eb000a 0x3b60e88373060e 0x1fe41f08a910f79)) (q (w 0x17b62c08bb8857b 0x115a578c5571729 0xc6238bc10a42 0x2a2a0e8cb9503a2) (w 0x1ef415e843101a2 0xa3446988af0ff2 0x2bc41bd80ed123a 0x33fc0e88373013a))) (q (q (w 0x25e40c640ed8bda 0x29b42a8853708fa 0x3b46228ceb075e 0x2ee42c3856306f6) (w 0x1b12076c36d077e 0x24c4441418d804e 0x353a0e8c87d0f26 0xfd441d452193e2)) (q (w 0x2bc0558a408bdb 0x103e20785d88d8b 0x126a2ecc6130f99 0xec4509483b8762) (w 0xf7c0fa859092f3 0xf7e2548b0483eb 0x1c544d086e707a5 0x17242e7895e87a7)))) (q (q (q (w 0x30342498c0a92bf 0x25ae4b58bf293e3 0x284e64e8c9918d1 0x23aa2c6c58d18b1) (w 0x334c24a4a8b819e 0x12542b48d5095e3 0x15a4056849c964b 0xa622f9c5f30bee)) (q (w 0x18dc24a8b250ad2 0xa4450045f38be6 0x140c5b38384964b 0x2d461ba805e9657) (w 0x33c61082f11595 0xf2404f88a29597 0xfc44c2870b073e 0x96415a866d03c2))) (q (w 0xe1c319863504ae 0x1b9c4d088f50716 0x208c39987270e56 0xbec2738843118e) (w 0x33425d84e3110a 0x13f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(3,139104932995288),(5,1139547609620979900),(6,10552519497145680912406),(7,1116972981198831736),(8,1139547609419415733),(11,2535548817783202240660741470543901),(15,14564114486),(17,16711950537),(18,1085486270942593206),(21,1094495118860345408),(22,10604134430),(24,1044959370579132584),(25,100615582785671),(28,1585335794821455960),(29,14362787926),(31,9335133469124001595504),(33,13288857745),(34,41210611658976957585359223545498353693),(37,950361788171845811),(38,1414224301640867890),(40,972895730301067431),(42,1794190),(43,85222285762590),(46,16241647730),(47,16241868914),(49,1139547611231649980),(51,11843327642267988451354),(58,163421989087055435124835434502),(64,1089994815150374928),(66,4381530376806428834236605427556488),(70,29233222134314316329596799643072931737703702249482),(75,86448526675474818955157523),(77,136905372762337),(78,14362820694),(79,874058815828022756291902185497),(80,123314123386405015691821122),(81,2028471242300489109506482273075206),(82,309514329630174494103362068497),(91,2398324453952106733582),(92,9335174030106943537182),(93,139104597450940),(94,61479310120983581664321861974965420066),(98,16980517057),(99,11437526291494759424041),(100,846816881224440323224990384150),(102,133052584837233),(106,117570471175457090184601610),(109,517286689366230118061172669833153459150879),(116,824242854582894622),(117,139103389319341),(118,16711606407),(120,139104395534385),(125,58337386122903750878314630),(128,1139544310683238557),(130,8966135551550423122054),(133,2398346976348290105366),(139,136905372827849),(150,1825580289944514897476308764278790),(152,1103507265045233832),(154,8043618185727237677083),(155,76473745614134474224230584),(163,76473745663674069051441309),(165,9335137998564903846045),(167,309521584070549423609117614102),(177,963870386419859479),(178,1026942225236975816),(192,1794063),(195,1116998820728602640),(198,1237127),(199,136902688039065),(202,6368924221690545833409223779008552),(204,203417369329699),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,2900067),(226,1324083581899038726),(227,136902486646953),(231,15168036999),(232,106394327572154627270574144),(233,819750800968704134),(237,13557440685),(239,8855405529915917942896),(242,125732122414916735919767560),(245,12618090910408166268950),(247,34760196392146288641253398),(248,117570471193471488694116358),(249,9150422813659485626426),(250,136355549880457),(254,2804242894467625213962),(257,9150404799260976144438),(258,129757540212911),(260,4464634531228745654297),(261,837765199746654346),(263,9150296712868308394014),(264,284755831075894770665110487071),(266,11585046203638290464813),(267,117269494288329120636485649),(268,9187573055923261194414),(277,16712081581),(278,1139547611231649965),(279,1139544311555612853),(280,2398342468351354445850),(290,13909362977973501091862),(291,37783396492990289057349692),(292,3210102802481504575502),(302,76170591763467142023053466),(303,1080969473349263407),(304,52174511276858908223245567086349860904),(311,3186787),(314,8892357563211104788655),(315,139104932995265),(317,16174817449),(322,3689794699695275442210),(325,120960977551507),(326,8855446079355061403737),(327,11289920815357093109778),(332,1094498968694907027),(333,837769598330101906),(334,124259512303790),(335,1089971177462849682),(336,1089973376486105234),(337,7707939644315490162489976549113916),(339,1139544860908757149),(343,47688082829932397457944366957449158682),(345,86744892187379471762055193),(347,8892321535513731235894),(348,846816880043695580120248672326),(349,1117015863091470423),(350,708174246064032567532456902743),(351,1139547611231650008),(353,9150449853955188408377),(354,12765583798204147130397),(356,132506721984657),(361,1121530463943147702),(364,12618090910408166268998),(365,14832820429),(370,1441218405574606903),(374,9150404801458388541468),(375,282270278373146871828672757766),(377,1441187618846318617),(383,2028399433919380983149711151349784),(385,139104933011638),(390,1121529364297031849),(393,75264192533143952200892568),(394,1116998273120780440),(395,1441187618644942865),(402,1139547611231699126),(403,34759827313132582266462237),(404,34759827313132582266462234),(405,1089970077414260850),(408,136905574195416),(409,118761685336198),(426,96723363809152957745594416),(427,3247018808625449869326),(429,1139535513248047272),(434,1026919683100868776),(435,5829855740962542395422),(436,86447125146319662665621518),(450,9298276025712023183453),(454,1400667868462891030),(455,14430126103),(456,3394610782210705539094),(462,284755528881373903497284042786),(464,14794739153262386675778),(470,1139531116678127770),(473,179225227747334),(474,9298167939323516395550),(478,4868318081494279149040043335278614),(489,103670001262959567227592760),(491,128452205653182433972502536),(492,12765664862997775466522),(494,1139547609688113333),(495,4464621025927757307960),(496,8855419042361449373723),(498,181425459003467),(499,181424519471114),(513,63140865388219903148654454255768895554),(514,309519770017737215012013072406),(519,1085495068377850032),(520,963853886832238615),(528,1670883296013762582),(531,15168037003),(535,11806461178466844139537),(539,7342448204467465871385),(540,132506319544525),(541,282280555275775397087943393298),(542,12470512453668838203410),(545,8412728725738905321619),(549,12987070844371909402653),(554,8929210537655118545042),(555,1089990971020722311),(558,139104529866933),(563,4611951758295274070038),(569,12617969311017995788313),(570,3209985700644520189966),(571,76171514204273961640632520),(573,599230686903640608536456257594),(575,16174678185),(583,12617969311018801094687),(587,14698602701),(589,12618009843414642122777),(593,132507057856724),(601,16980517033),(603,284361177655804617240852458975203837999482091549876258),(607,2398342468350616248334),(608,188022327369750),(609,1121521666105204940),(610,8338712034522963239050),(611,2066283061724846432270),(615,133605092679827),(617,9298280542513307295960),(618,37783396492985339442847800),(619,124258371403944),(620,12654984380961251581974),(621,1121514518809354390),(623,3209985700644520189978),(625,16241926258),(629,1090001416650145997),(634,4612095886679368613917),(639,37783174906860530037088278),(650,123315045737123898500644930),(652,11843201539279130345503),(654,168796671290074395025922142542957067337753),(655,76473708765682324488224968),(656,8707773033831969702026),(659,1139536064883155144),(660,1026942225773822109),(662,1135039062661112010),(664,37783396492986989851140125),(665,1026944424930943049),(667,1026944424595751069),(669,554652149554246349471216975898),(673,5050921699085469258634026959601832),(675,2398346971400487747601),(682,3342435),(685,1139545412074217688),(686,33853944681719847509622818),(694,2398346971400487780369),(702,112713499254954),(703,1621357445551554600),(709,1008905284121591904),(710,136905372663977),(711,5131994359914411246737367526473750),(712,1117024664621220008),(714,4464634536726975143992),(716,7084369466306188484638),(719,124258572689581),(721,15168282794),(725,1639371844329504812),(731,1581102),(734,1135039063399170220),(736,26106265646),(742,5030631847936351928743985414856735),(744,1794263),(745,8043618172539943247899),(747,132506990690473),(748,7018189138991282721664266175774751),(757,1585333595798208599),(758,15839125643),(759,128102769434758),(760,15168364679),(761,75264598438087413739208851),(767,13872496542212319518776),(770,133057014022191),(771,13724918087124272185396),(772,13724936101522781667380),(773,1425521),(776,1121529913046286504),(777,104576695600647841765384221),(784,3579078226246335963158),(785,9335169527061702738093),(786,1135030266030686301),(787,9298280542513911234771),(788,1135043461982617780),(792,124259243835566),(796,139104395796653),(797,1094498968694874259),(806,26296534905579585715617823),(809,106394622792065170369339409),(810,34760011924705550136500246),(811,9335137963375833579550),(817,2398324453952576544793),(818,14351864145614343323654),(819,37783175050993312446734358),(820,14499438098204019736582),(821,136905372278929),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,14942159955973048975366),(825,123615100291544634567647238),(826,15089887040847405711394),(827,3449143),(828,76473745632148873740386504),(829,3514655),(830,3547451),(831,37782916774058281973399612),(832,837768498281513018),(834,16309231829),(836,3350805),(838,3449113),(839,3514649),(840,3547417),(841,1116992773347090489),(842,3416349),(843,1116998272919207993),(844,37782916774041236120223758),(847,1121530462063755417),(848,3547423),(849,14499591230488700059682),(850,14647165183078376472610),(851,14794739135668052885538),(852,33853944717761840547381292),(853,26576027694),(854,1139547611231617208),(855,132506319282349),(858,26307592238),(859,8043600154838469697559),(861,1531950),(862,3186995),(863,16174891181),(864,1441187618644942863),(865,36272091640008663909163026),(866,14698078355),(868,1026919682631098536),(870,3547447),(871,9150422813657874776121),(872,16712081644),(873,3416379),(876,13872496542762679066649),(877,80273610948675),(883,3547457),(884,3187043),(885,1139547609419391129),(886,3187015),(887,37783396492985339442855992),(888,3219811),(889,14942313105852063088706),(890,15052993570294320398402),(891,12618009843415447429145),(893,57491443520133415535762473393254907910),(895,3252579),(896,3187019),(897,16980222122),(898,9335169527061703041229),(900,29319808829440772280672285),(902,2810177),(904,34760196396652087829258262),(905,3514711),(907,711649014735487006),(908,1062974871553343688),(909,3579082731499056414794),(911,37783211921946417352228890),(913,27506272499037494252396573),(914,1089951383434608754),(918,12618482721376321060879),(919,3514721),(920,1080944184179867760),(922,215509111463942),(923,11585118278274758623261),(924,9298280541962477576307),(927,41875550185329618828039415127968710686),(930,34759975017706603835285526),(931,3772978831213485594980855520157718),(933,1441187618846343197),(934,125359024185548),(935,9003105606939157643476),(936,111063963394187),(937,11621863147636018077725),(938,238048629981232),(939,12618469225971206258775),(940,3416435),(941,3449203),(946,15369650290),(947,3394610782210705539086),(949,56221766037669437796352171),(950,4464634536726975152184),(951,1117015867252736089),(954,9150404794861318774800),(955,96723215973965195295293487),(957,1851527),(958,10551947485560401289245),(960,139104059367485),(962,9298276039463032791218),(965,1135009371148263485),(966,16711958729),(971,10552519497145680912398),(980,116009685147786),(985,9150449851754554531870),(995,129757070311563),(1000,9150666030035837517881),(1003,1139534415615557660),(1009,133605831188693),(1010,8929233021562488823895),(1024,1794249),(1025,9298276039463032750258),(1027,819735405792378934),(1029,837749804301860922),(1031,864771402066083904),(1032,133605831123122),(1033,1080970023978008600),(1034,963869287847886934),(1036,981883686357368922),(1037,1008886590141939808),(1038,11806479223652350386231),(1040,225329570665063748400385769478),(1042,1292583126337929242),(1044,123617277192009961460531234),(1046,1135006073687965820),(1048,57128644878783260614418486),(1051,37781330205429360616488985),(1052,37782510941183410327478320),(1053,12618469216075332902937),(1054,34759975017706601956188174),(1055,4612122915974116999197),(1056,792356585627828945952193339446),(1058,9298140877039728304144),(1059,1441187618846277661),(1063,1139544311152943261),(1074,8265105217604838694970),(1084,4612172457769041354800),(1088,864790096045736000),(1100,931005870987166365753912754266),(1101,3689727161645864124426),(1102,1666464917665529957),(1106,284753715308100463677694885914),(1107,26297162157928486757777430),(1135,3383583),(1136,37782289463144991978414094),(1137,9187523509178924015769),(1138,11437373169657520209951),(1139,7870515857365382719099762832277538),(1140,9150666047626010296409),(1141,1288079525166702614),(1142,6420237140058287759494),(1143,13557424273),(1144,139102986543292),(1145,157784281120816),(1146,3449209),(1147,3088705),(1148,777474102996887604790609461278),(1149,8892393559568301957176),(1150,8264979067335235330075),(1151,16309354694),(1152,1026940026482163865),(1153,188568324718606),(1154,2892063),(1155,3088695),(1156,9150296712869919252510),(1157,3579064711049407315982),(1158,3383611),(1159,1589803657770450970),(1160,8855148803293056737310),(1161,16309330098),(1162,9298140884736309698590),(1163,3579064711049407315990),(1164,76473450448206100000374941),(1165,14765744338),(1166,1499249),(1167,14497276102),(1168,9298239962829606625341),(1169,8855419025868775497821),(1170,16309108906),(1171,10551947485560669921311),(1172,8855301932278463569979),(1173,1163335),(1174,62476231120297846563851675032787419202),(1175,9335156008563756302517),(1176,1585329197751664657),(1177,118761685459079),(1178,1288079525166702606),(1179,1094477525801844870),(1180,282280554095039643588122443794),(1181,11437526296992653131814),(1182,11806479192865622130736),(1183,1080959577744744497),(1184,1288059732078305294),(1185,614076294640189571752417296415),(1186,139104596893867),(1187,2629947),(1188,8855419025868774957083),(1189,12802558334100885135386),(1190,8301926641563633688710),(1191,86321931223104),(1192,8154325639884241059904),(1193,16980517096),(1194,127558516924591),(1195,1121523864993988761),(1196,1139547611231568050),(1197,2398346971950243561486),(1198,27506309415048039130251290),(1199,4612194978517769224241),(1200,12952387614),(1201,777520038599202472565867233302),(1202,10588723865274370351130),(1203,1932106369059192849),(1204,3121523),(1205,1589839392301080632),(1206,4169401060404111015953),(1207,10588683330128273858582),(1208,3579082725447916797974),(1209,37783396492986988307603485),(1210,36574286205931623916429337),(1211,3383643),(1212,7342448203917374709791),(1213,2842939),(1214,2580767),(1215,37783211917454912755327005),(1216,1134987379708313724),(1217,36573585126071831024336951),(1218,1761482),(1219,1139536065151606984),(1220,1135030811692597272),(1221,131953140301878),(1222,3383607),(1223,4464634531777360658488),(1224,2629943),(1225,1445686270402805782),(1226,1080987616164053016),(1227,2066283055127776673814),(1228,16980418780),(1229,3449175),(1230,1292580927314640918),(1231,3247018808625449877526),(1232,3383639),(1233,3088727),(1234,810742502202261534),(1235,1139547611231617193),(1236,9335079442422691348680),(1237,9150593984536427307062),(1238,8458391268877788209022059355234330),(1239,3416445),(1240,9150593972441799458873),(1241,14315123807345938333762),(1242,16980418748),(1243,1621353595046060072),(1244,1135041812513890473),(1245,1062973769357050028),(1246,72846488039973085749190712),(1247,4612095881731566329887),(1248,1139547611231699122),(1249,8043645190834743615543),(1250,16309387434),(1251,74959267578856266007511130),(1252,3416411),(1253,2842967),(1254,819754099772031030),(1255,1135044010932404336),(1256,12765664863547799822362),(1257,139104395583657),(1258,10552375365460568563734),(1259,1135040712867938506),(1260,131953609588783),(1261,8855274888140710928435),(1262,1134992872366907451),(1263,16308723859),(1264,1441220608355999797),(1265,2398328957551734079502),(1266,125359426838743),(1267,2398346977998631288847),(1268,16174620839),(1269,16711983288),(1270,132505715417264),(1271,206716307021912),(1272,4929185147571738717735974387990662),(1273,125358755225750),(1274,3383667),(1275,3039553),(1276,7084382987553988771984),(1277,4612208495362153349176),(1278,3039543),(1279,55617340012339222881157258),(1280,8966135553199758000274),(1281,136128400686889749762659555718424179056646),(1282,16617236399593237087901235419493253126),(1283,9335137974372024025232),(1284,136905372663992),(1285,309521584070553912365539541018),(1286,9298275992726473170974),(1287,13651153631026661179442),(1288,68311614263863674535338006),(1289,9187564041573959565480),(1290,1116976274834137143),(1291,8154023894309080105016),(1292,9187564045975093166254),(1293,136905372655821),(1294,15167873163),(1295,14698463374),(1296,15167774859),(1297,8043744286519219970071),(1298,139104396001450),(1299,1666466560019808306),(1300,14020966716625669070901),(1301,916113412467674390415538610231),(1302,139104597450972),(1303,133605965373644),(1304,13651108582383788974135),(1305,16174620817),(1306,139104060407989),(1307,11585073225236054728730),(1308,16175169737),(1309,123709756645530),(1310,139104597278893),(1311,66196141802114400809312278),(1312,14698561690),(1313,1693481561116835896),(1314,124255954870343),(1315,2804242887868810346502),(1316,1589803657770450986),(1317,113643491624268673533354039),(1318,1646734),(1319,1013415479005937692),(1320,118761685852310),(1321,1974501),(1322,8412701696994047139994),(1323,3579060207452397232153),(1324,117269494144196338226946082),(1325,12765556771658043711519),(1326,8855274911783164182555),(1327,1026944424931451080),(1328,1089994819580379341),(1329,7084252354570109820987),(1330,8412710711340798935190),(1331,104576326557677776622018591),(1332,1026944424662982860),(1333,1089990971020664967),(1334,1121521666642092236),(1335,86447125290434853291835418),(1336,1585333595798167632),(1337,74960116241692341310070841),(1338,13872496542762007986201),(1339,16712081613),(1340,34759975013187610843996191),(1341,1080962878159519856),(1342,122407096840658888262115334),(1343,517249969341432039186687935647780430217282),(1344,1094498968963555482),(1345,1794246),(1346,990463861641951598581708914770),(1347,136905573990569),(1348,6715263390866586460175),(1349,10551947470167238500377),(1350,157786428899416),(1351,111829881506892948957519927),(1352,1288077324264357913),(1353,3394610782212584628246),(1354,122407096840672632358789126),(1355,16376553682),(1356,1292566082363932698),(1357,2066283061724846407694),(1358,15101296729),(1359,1441220604597829661),(1360,139104395731113),(1361,16712081584),(1362,3689727158897085054986),(1363,3394610777814538117142),(1364,1026944424662892697),(1365,1139536065218642120),(1366,16174096433),(1367,10589516532345838510105),(1368,1288061931101593622),(1369,3579060201952221806617),(1370,14430126230),(1371,12765709902292852490266),(1372,13557260427),(1373,1269899),(1374,12618550336945597931607),(1375,3579082731499056414746),(1376,35063091961364546388115530),(1377,12618117935304398225478),(1378,139103389311181),(1379,16980394189),(1380,8855148803294063091727),(1381,4464359791307088150553),(1382,2066283061724846440470),(1383,3247018815222519611406),(1384,3247018808627060531226),(1385,1585329197751697425),(1386,132506319249577),(1387,1117024664151597254),(1388,4612208489316584456252),(1389,4612208495364301086808),(1390,1302667),(1391,29319845736435871566487583),(1392,14429634643),(1393,29319808829428677921341469),(1394,1654799),(1395,16309231817),(1396,1121528813668720793),(1397,1288077325875011610),(1398,1026919682966642856),(1399,12619041168280206852168),(1400,9187577551825502134482),(1401,1654855),(1402,1654919),(1403,1026944424662982859),(1404,13758750865),(1405,136903694557337),(1406,132506319397033),(1407,3514715),(1408,2515308503280075497729613917339700),(1409,1017926228211253386),(1410,4464621025927824416824),(1411,136904366031017),(1412,60149298811020685395771418),(1413,139104395698349),(1414,1933451),(1415,136904365760681),(1416,1121529913046130869),(1417,1139544312227045589),(1418,1117024664151195814),(1419,3579078226249758760989),(1420,27808651550416138681237526),(1421,445875056015392774),(1422,1139531116342124698),(1423,1288061931101593614),(1424,131953878057007),(1425,8892393559566422908984),(1426,73450582451812417874075794),(1427,3039519),(1428,37782916796576280110252092),(1429,74962293128634769458602077),(1430,13651153631026661310546),(1431,73450656238788712510881960),(1432,15638225098),(1433,2398342472748662759446),(1434,299616249518986732073845473305),(1435,86447494243346119557873678),(1436,16980582641),(1437,1851531),(1438,4021727996733640753158),(1439,34758794281953104282992662),(1440,86742604520875811462660118),(1441,1139544860908806301),(1442,1288079523287638030),(1443,125359024144526),(1444,1135039062661095628),(1445,9335169526510806311126),(1446,1666466567536140370),(1447,13318999627365622546498),(1448,16241778802),(1450,131956428505135),(1451,7626953570371634206016490371997718),(1452,13557424263),(1454,1654985),(1455,16175087821),(1456,1288114711418036255),(1457,940931153109909574209830920251),(1458,12765709898993713274909),(1459,139104395952309),(1461,37783396492990288788676637),(1462,29319698112935438443733009),(1463,113652309244507547402698829),(1465,1139536064882999453),(1466,9150566947541339070491),(1467,1666456664415027250),(1468,1094493471136735379),(1469,1558357077675171922),(1470,1117015867454570701),(1471,9335169527061367455961),(1472,8929206035155875692742),(1473,9335079442422825541786),(1474,9298140883638609731611),(1475,132506319397062),(1477,9150422813660022513722),(1478,1089990971088363721),(1479,16309108909),(1480,136904366022857),(1481,132506990485703),(1482,15168102535),(1483,1121529913046376658),(1484,9298276039463167230162),(1485,16309387466),(1487,1139544311555875029),(1488,127557778874534),(1489,1139544311555596466),(1490,120960977199243),(1491,864778549897723932),(1492,14698463371),(1493,1094495119531794579),(1494,131951998918686),(1495,9298275991627162722397),(1498,616568194535689516738900566168),(1499,1819479540909793286),(1500,15570755719),(1501,15168250022),(1502,29319845722916825340444701),(1505,139104395927753),(1506,1139544311555645621),(1507,14020088512500852293692),(1508,8929215044004330766538),(1509,5111707018198229858482824394784815),(1510,5050894460773731803735194545209366),(1511,1089990971155439762),(1512,136903627710614),(1513,15100256345),(1514,123616834470152191827386402),(1515,1121529914053034158),(1516,16175136973),(1517,36574286124867380446683161),(1518,972895730300936330),(1519,118761685704839),(1520,1121521666105114777),(1521,2398346977998698528794),(1523,1017933924792647818),(1524,138554572242991),(1526,1139543211641249949),(1527,139102986518701),(1528,1121523865061171353),(1529,1441220604597854264),(1530,8043618171438351753274),(1531,1441220604597854256),(1532,1121528813534773422),(1534,139102986395821),(1535,13289005201),(1536,139102986281117),(1537,136903694672041),(1539,37783396492986988307562525),(1540,98416425255046),(1541,8966135548799832473746),(1542,1017922379652120710),(1543,125359426863319),(1544,1017924578943811722),(1545,960671696029296940649682370594),(1546,4612208486566060326968),(1547,9335137993064527020204),(1548,1679502),(1549,9187563984943204278331),(1550,7084369463005371957271),(1551,139103389049005),(1553,15168364710),(1554,7896044219949998620695),(1555,136905506873545),(1556,614471),(1557,1761485),(1558,15571108055),(1559,1017931725500956806),(1561,1288077325875011598),(1562,9298140900131283918875),(1563,86446239720610822038478870),(1564,111829918476942290041921591),(1565,1139547611231748280),(1566,1072108970797933207916078424086),(1567,213860112490506),(1568,1135039062660710570),(1569,921139219441970303187357958226),(1570,1679558),(1572,1139543212178481356),(1573,1163339),(1574,1116991675178483832),(1575,11437499272096421175334),(1577,1876183),(1578,1026942225639629000),(1579,1761422),(1581,1558366973212639306),(1583,1876080),(1584,128107534688406),(1586,15167774855),(1590,623996741465626866982448988210),(1591,1302663),(1593,16309076134),(1594,131954280759343),(1595,16309354662),(1596,139103388950701),(1597,9150566928848098377817),(1598,8264979100320718872634),(1599,139104395591849),(1600,37783396492990288990240824),(1601,4612122917624928157722),(1602,73148129640476875603099762),(1603,132504708554922),(1604,132506319184045),(1605,133605831221461),(1606,136905372827824),(1607,1544798451580813362),(1608,1769687),(1609,136905372410025),(1610,309521584070549423607439925273),(1612,124806650757288),(1613,136904365695145),(1614,1026919682631073959),(1615,9150404784419448447030),(1616,9150548930945954291766),(1618,103367622207080622914215958),(1620,75263934283211826116313222),(1621,3357676757270472679438),(1622,11437499272096421175318),(1623,1121521114201645228),(1624,13288743051),(1626,14497276054),(1627,11437373169657520111647),(1630,136355548954671),(1631,94911671369464737698267180),(1633,2398328957001978265617),(1634,74961665925842512922214550),(1635,8265123232005697019962),(1636,16711983320),(1638,1288055334031802385),(1639,623996740063642791081203736607),(1642,1017924576259162246),(1643,8855401009271242760281),(1644,7896044216647773003834),(1645,132505849667754),(1646,1324083581899038743),(1647,123617129618052973334986786),(1648,12766061180315008196639),(1650,837769598262911122),(1653,1187975),(1654,188030850195478),(1655,1499182),(1656,9298167937122211668057),(1657,12987070839973862924305),(1658,11584825526706189361181),(1659,14765744275),(1661,1414224295265525810),(1662,102460152853917130836795426),(1663,1794183),(1664,14698004619),(1665,14698029195),(1666,14697603155),(1667,9150666047630171045977),(1668,9150593984536695742522),(1669,136905574195384),(1670,1121530462734844057),(1671,981871590654828571),(1672,136905506545833),(1673,16174915754),(1675,1135039057291722886),(1676,139104395591853),(1677,15839486122),(1678,1693488165703065656),(1679,16980517040),(1680,1187979),(1682,76473708765689471380701358),(1683,2398346975798534291481),(1684,9150679567770338803846),(1687,309521584070576447957808717883),(1688,132506990493897),(1689,7084401006901038776476),(1691,14698004615),(1692,1117024659654721674),(1694,1121522214183026840),(1696,8855153307995283177584),(1697,68311614263863674467983382),(1698,6752071330963258826783),(1699,1121529914053034165),(1700,8892312527214696603738),(1701,75264524651112766155096154),(1702,1302574),(1703,8707773032181896937610),(1706,11807033199947460124720),(1707,963857191877664907),(1708,120410952876179),(1712,133055403409494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7861f88cff1909 0x340c04f85490a06 0xc4a04fc7bf0976 0x138c1b9858d0b02) (w 0x23644648a770e9a 0x17c04f80cd11a6 0x17e1b9805e813f 0x210c2df8d1f11a5)) (q (w 0x9e45b3832a84b3 0x142446d825904fa 0x210c2df88d30a06 0x127c3f28d6084b3) (w 0x1743fd427d8a8a 0xe2c11d894100bb 0x152439986e70d42 0x210c174825904fa))) (q (q (w 0x22c427188850f7e 0x17c42d409f813e 0xa0204fc09f00bf 0x342c50489531372) (w 0x236455185810456 0x138c44282e105f6 0x342c4dc8a0884b3 0x8ac4a989f90502)) (q (w 0x26da1cfcaa30b02 0x18cc31a8469169e 0x1cbc2a4839f11b2 0xc5c37086e511ea) (w 0x107c211827d04b2 0x22143df88c71126 0x234c04f879f09c6 0x2db2234c843019a)))) (q (q (q (w 0x246a385c2fb0976 0x142424f88b10c4e 0x1f9646d854b0a9a 0x11a4385839f11b1) (w 0x138c44287bf1086 0x334469809f0f3e 0x2fc41f860888d3 0x1bd437986890ec6)) (q (w 0x236423580950c66 0xe7c2a481070212 0x224c20f842304fa 0x23d401b81a5118e) (w 0x1b9439786e10d1a 0x11a417b879f062e 0x1efc04f80cd11a6 0xde27188851086))) (q (q (w 0x140c24f80070fc9 0x1c2c2a5854d11b2 0xc5c372872f006e 0x334469846905ee) (w 0x2214421809f0f3e 0xe7a01bc7bf09c6 0x12c46b0409589c6 0x26da04fc7bf093e)) (q (w 0xd343a187db0a66 0x208c281864f1052 0x221442188c9118e 0xec4239410989c6) (w 0x69656a857510b6 0xec4034835700b9 0x6942c98415082e 0x23240848c0f1146))))) (q (q (q (q (w 0x1b7c4d786dd1342 0x2c8c2d688db0b4e 0x15ec2ee81e703aa 0xc5c37088f50c6a) (w 0x210c27188850f7e 0xdc45e88d9013e 0x15ec2d885dd0502 0x236404f86351646)) (q (w 0xc5c37088f5012a 0x138c442879f1086 0x210c30287bf04b2 0x44c6488a6e812b) (w 0x27e3fd88df1162 0x297c04783db0bb9 0x153c04f80551506 0x60c3ed88c902ee))) (q (q (w 0x23e04a8037117a 0x22c40898c0f14dd 0x60c3ed808f03c2 0x237c69081770ff6) (w 0x2214464838b0dba 0xdc45e809509c6 0x29b415188d8813f 0x23c4d7855103c2)) (q (w 0x2a7c1a686dd0dbe 0x221446481830fb6 0x169c68f88db09c6 0x27c12a85db0b5e) (w 0x25401b88bd1a42 0x17a01bc8430c0a 0x22143df803705d2 0x96c040403789c6)))) (q (q (q (w 0xdc27188851086 0x37c65a88a28103 0x216c1758cc30196 0x1bc25f887106e6) (w 0x22140ba854f0ff6 0x26c04088d909c6 0x6243cf817f0fb6 0xdc42185bf11a6)) (q (w 0x8a414040819192 0xfac2ed84130b0a 0x154455485af17b2 0x16fc46981890102) (w 0xdc27188431192 0x228c06f805e8103 0xdc46480cb13e6 0xe422f843c80bf))) (q (q (w 0x23e25484890bd6 0x23a04ac0e713e5 0x1b7439389e119fa 0x236c34e88df1336) (w 0x2a8c68f815911b2 0x208c12a823b00be 0x138c44288bd118e 0x1c9404a88a30126)) (q (w 0x234c4218d2119d6 0x232401b8081019a 0x140c0f088b080bf 0x22f425485eb0072) (w 0xdcc42d408f8102 0xe2c5fb82eb10e2 0x221404787330dce 0x1c9404a88a309c6)))))) (q (q (q (q (q (w 0x232401b8d2119d6 0x18f41608642811f 0x8ac2c08be10656 0x232401b866b14ee) (w 0x30c048810c813f 0x9e4591832b05c2 0x347c2598b4b0b5a 0x138c442808f11b6)) (q (w 0x228c45e88d90952 0x34846758725012a 0x23e46480370102 0xbac4f182410c99) (w 0x23c06580e510b6 0x228c02f809f11b2 0x34846758725012a 0x138c44288431192))) (q (q (w 0x17e06688d3006e 0x2240048abb08a9 0x1541f88cff130a 0xda2047c05f02a6) (w 0x1ccc23d86a106e6 0x24601c85091072 0x2c3425485ad11b6 0x105c4c280891146)) (q (w 0x96c0a988bd15ea 0xe7c46c88b100de 0x1e7c04785bf11a6 0x210c442808100be) (w 0x24445e409589c6 0x22c4037825b02a6 0x20402f879f011e 0x23e42184e3110a)))) (q (q (q (w 0x2465038b0b0c45 0x22f445184a9011d 0xe7c04888db11b2 0x20402f85bf11a6) (w 0x247a02fc84309c6 0xfac02f83bb1202 0x17401b88c9012a 0x1940fe403796a2)) (q (w 0xc842768213008e 0x1a5436989c90292 0x176175864c808f 0x1a744cd892b0915) (w 0x196218821080bf 0x2061b683791065 0xdb407c80f5101d 0x2562df8080811f))) (q (q (w 0x27e64887bb13c9 0x30e24f83130575 0x26ca066cc73006d 0xda07cc5050a0e) (w 0x8d418e4109864a 0x22fa0d2c287189e 0x21620f0c7a10ca6 0xef20fec7bd01a6)) (q (w 0x84e45d81fd1246 0x27a098c5670261 0x17e401b4229819e 0x9660bc87e6846b) (w 0x26ea12dcb650fb9 0x140c4d6427986d6 0xa064ac803684fb 0x26ea151c27f0bb5))))) (q (q (q (q (w 0x8a420842f78466 0xc9621887228453 0x284a195c17f0fb9 0xea1b4c22b1a8e) (w 0xc7a1cfc09d06e6 0x2a5a1dec127067e 0x652208cb990c2e 0x6560ee828705c6)) (q (w 0x1ff2209c9c5006d 0x177c150436786ce 0xa4614880368543 0xda149c293006d) (w 0x185401b4295852a 0x117e2fa8036887b 0xda234c5f7006d 0x24dc01b446b8aae))) (q (q (w 0xa7e2ef829e88e7 0xda23dc60d006d 0x111401b44418882 0x11262248036888b) (w 0xda22cc5df08b1 0x113c01b445188a2 0x138e3078036889f 0xda14bc297006d)) (q (w 0x2c4c01b45339502 0x155e5cc80368a9f 0xda2fac5df1701 0x23fc01b45f7973e) (w 0x18163f180368bf3 0xda304c811006d 0x2f5c01b460d984e 0x18565cd80368c1f)))) (q (q (q (w 0x2f2230bc5df1719 0x1d3c01b46538bbe 0x1a365bc80368d13 0x2982385cbab006d) (w 0x177c28f47258bbe 0x1d3e2ef8b7e8a3f 0xda342c685006d 0x275c01b42d385a6)) (q (w 0x134e2ef84d28f3f 0xda3ddcc8b006d 0x1e1401b47bf95ce 0x1f6e4e080368f0b) (w 0x188a3f1c803006d 0x2e8c01b46238bbe 0x1fee61d80368fcb 0xda401cc0b006d))) (q (q (w 0x18c01b480f978a 0x1ab6356803680c7 0xda0a3c147006d 0x8bc01b445d88ba) (w 0x20465888036845f 0xda411ca01006d 0x86401b43038606 0x20ce49280368433)) (q (w 0xda41fcd11006d 0x2a5c01b4843971e 0x18ee31d803690b7 0x13aa438c5df1a49) (w 0x177c53544eb8bbe 0x224e6948036910b 0xc3222bc5df08ad 0x177c313430d8bbe))))))) (q (q (q (q (q (q (w 0x1c162ef87048c4f 0xda451cb2f006d 0x31dc01b45438a86 0x22f62ef8bce9163) (w 0xda463c913006d 0x2e5c01b44cf899e 0x11562ef84549193 0xda116c22d006d)) (q (w 0x269c01b484f909e 0xa6614c803691a7 0xda308c611006d 0x177c23b41018202) (w 0x2366592803688ef 0xda46dc9df006d 0xac01b48ff945e 0x2462ef80908057))) (q (q (w 0xda2efc5df1139 0xafc01b489d93e2 0x4160828036857f 0xda2f9c5f3006d) (w 0x104401b436986d2 0x10463ba8792806f 0x1cda3bac92910dd 0x263465647538ea6)) (q (w 0x16e449749138dba 0x16e60dd865f0cba 0x249645484a91165 0x24a645f82c50fb9) (w 0x2df2159c2b31521 0x132428f492b8a6a 0x194a28fc3a90746 0xea61d483ed0a56)))) (q (q (q (w 0x194e0ba81790d2d 0x1aea497c01f1921 0x24bc0b189379986 0x338420b492f8fce) (w 0x238436e806912ee 0x1f9c49788491082 0x149442f885102de 0x60c3c785030a72)) (q (w 0x58a420c6971096 0x1542470c0cb196a 0x614420492f803e 0x5fc0118841925e) (w 0x14de00f88570a6e 0x20ba420c17f1081 0x20be42c85bf06ea 0x159c2ed8aed1449))) (q (q (w 0x149a2ebc5d7087a 0x197a497c1b90c72 0x16ec49789599616 0x269e5858622925f) (w 0x1982311c3610c45 0x45c5b946618fae 0x45e2dd81b917da 0x188a3ebcb93170d)) (q (w 0x28e448c4117822e 0xd8408b81010372 0x1c243f441178b76 0x1f2c433886910ca) (w 0x1b42311c2c70076 0x175a432c9a70b76 0x21942ea840b1662 0x24bc32d847d0a7e))))) (q (q (q (q (w 0x16ec68c82270cbe 0x18e44c34117822e 0x16ec4ac81170372 0xb3466e82ca822f) (w 0x16ee077881a844f 0x8222ebc16d0ff1 0xc2c34042098bfa 0x313c4fe8a8e8c73)) (q (w 0x21bc58b87d89233 0x252e4a582c4925f 0x21bc3ec88590eea 0xcc41608a1292b3) (w 0x9b6138826d1412 0x22fa160c4310ded 0x298c44449a7870a 0x1de45b149ad8f16))) (q (q (w 0x198446849b78dce 0xe9c19b833f067a 0x21d3c5650ace 0x158c2b085bf12aa) (w 0x27ac5394567918a 0x6e40da81bb05c2 0x34f426e8cc88cc3 0x158c2b0857289bb)) (q (w 0xb2c14188c691a3 0xb9436e898d189e 0xc41ba886d074e 0x158c2b088d1037e) (w 0x6ec0da88810cc2 0xb1c26e88cd0372 0x15842b18954874f 0xe9e1d3885709bb)))) (q (q (q (w 0x198600085bf18bd 0x15845a443a7874e 0x14bc1b143ab8756 0x231c025876491a3) (w 0x294c2b3404b8376 0xbac1ef404b8096 0x26d4468899887bf 0x227a2b3c1b90376)) (q (w 0x37c4d2476598a6 0x127c281837d0e22 0xf7c4668cc91332 0x6e40dd81b51102) (w 0x294c46283a71172 0x22b402584dd10ae 0x231430587650ace 0xdf43fb43a794a6))) (q (q (w 0x205421888a701be 0xa1c1d588ad18a6 0xec4330895510ae 0x15842b98571037e) (w 0xe9c4368a530ac6 0x12c0dd81b9036a 0x15942b082048097 0x294c462860b0096)) (q (w 0x15841b782788097 0x12e02585650372 0x15c016845508b1 0x9c057871700b6) (w 0x1c5c02d898480af 0x9e057802700ae 0x242202bc17f0f89 0x6d638b80e901da)))))) (q (q (q (q (q (w 0x6e605784590059 0x15ec24489a30c69 0x3b45dc87fd041e 0x32c6ab80fd036a) (w 0xdb43f580af0852 0x9c20b41b58fde 0x6d407481b907e6 0x3a62488c90804f)) (q (w 0xde40444027804e 0x23ac0938824836b 0x106402d81b48373 0x32c420a849117be) (w 0x16e2488bdf0666 0x2bc2bc818d0341 0x6ee1fa81b58f52 0x106c03b88ed1065))) (q (q (w 0x11640dd87510006 0x2ea4057805b036a 0x1a4481405b836a 0xec42148417091a) (w 0x32c1b9809d07e6 0x6d602d8493004e 0x6ee0bd83730019 0x6ea102c3730139)) (q (w 0xec424687150d42 0x6e20ddc2050852 0x267461b420587c6 0x10a41bc809d0002) (w 0x24fc1c4420f8762 0x6ec1b9820e84f3 0x3f401380cb036a 0x16c24980af005e)))) (q (q (q (w 0x6ac22c88a2804f 0x9c0d781ad0926 0x12c057805b005e 0xdcc1bc8be681fb) (w 0xbc01380fd0342 0x3fa013c0af00b6 0x9e01380af031a 0x2182017ccf111b9)) (q (w 0x152a02dc9ad0f16 0x9a07ec79b108a 0x250c3f5402781d2 0x22d40dc887481d3) (w 0x21440dc884881ff 0x9e0af8026831b 0xe1b6800301f5 0x261a07dc04b075d))) (q (q (w 0x12c480415f8096 0x6d602585268357 0x29b20ddc04b14d1 0x12c2ab420f8096) (w 0xeae0258678874f 0x31221d7c04b0985 0x12c29444598096 0x124e0258be08923)) (q (w 0xd92261c04b16e5 0x12c4d443658096 0x149e0258b8289bb 0x592294c04b18a9) (w 0x12c53241658096 0x51e02581468aaf 0x8620a5c04b0295 0x12c38c42198096))))) (q (q (q (q (w 0x158e02586c88ac3 0x29522b2c04b15d1 0x12c22145678096 0x15e60258c0e8887) (w 0x297a330c04b15ed 0x12c45146798096 0x150e02585428d93 0x2aaa38cc04b15d9)) (q (w 0x12c64e47518096 0x4de02581368ecb 0x26a3c5c04b11c5 0x12c13a409b8096) (w 0x1ea60258b4684eb 0x23fa23bc04b08ed 0x12c50947f78096 0x1d36025874c902b))) (q (q (w 0xda201bc04b006d 0x12c28f43698096 0x12e025826c8a3f 0xa02136c0df1665) (w 0x280c08348258852 0x222a422c4010206 0x37c67648578492 0xe6c596486d9116)) (q (w 0x37c0dc489f8732 0x6aa451c88d1116 0x32444c285db081a 0x22b6648888a914f) (w 0x286c45cc3af1921 0x231e1be87ec918b 0x1d7438984c101be 0xe641cd82870bd2)))) (q (q (q (w 0x23463a587ce919b 0x2394575831b070d 0xba4360431b90ee 0x218a471c0010d83) (w 0x10fc27d48e586ea 0xe2c12a8d1e89f7 0xe6c51848ff85d6 0x282444a49018732)) (q (w 0x1b3418d82e105d6 0x130438a86e70d42 0x21dc648888b01be 0x11ac5af87f68637) (w 0x222c2e8888c9207 0x240c14388cd0422 0x8cc1cc839b0636 0x228a18dc36f11ca))) (q (q (w 0xe5c481829d1922 0x11ac18c831b0732 0xe641cb8a5a9147 0x1d3406f88ac919b) (w 0x7dc11f8d1302b6 0x19f435082870646 0x223418d88350ebe 0x24043ae8aff119a)) (q (w 0x2d74248415b9146 0x43c08884fd0f9e 0x233444683f102b6 0x228c480875d15fe) (w 0x1a44c2885682b7 0xe641ca83f100aa 0x238c0bd87b090af 0x1bc3ca836b10ee)))))))) (q (q (q (q (q (q (q (w 0x13bc08987cf0492 0x1c5438786e71392 0xe5424180df19da 0xc6c41a8399072e) (w 0x215c446815b10c6 0x223c284871a82b7 0xe5c22c81bb112e 0x3244622849f0732)) (q (w 0x22340ad888b0776 0xddc3f6415b90ae 0x13d43e7431b82b6 0x18142998151111a) (w 0x3ec14d80a70162 0x88c5af87e3112e 0x7dc0db81170442 0x104c3eb8a191376))) (q (q (w 0x218c23582c7072e 0x56c3f6837d0636 0x16144f488b0814f 0x16b423587e306ca) (w 0x2ca444640b18b62 0x128c3dd8445111e 0x2c40d980370062 0x225c3fb833f0c1e)) (q (w 0x29c2d385ad0b5e 0xe5c1be837110ee 0x56c3f682c70732 0x29e18d886308d6) (w 0x219411c893d112d 0x205441a8877189e 0xdf45f882e10616 0x22542c08a0915f6)))) (q (q (q (w 0x1ec40ba888f0952 0x121c260849f01a6 0x56c3f68399072a 0x1c4c3af86cd0dce) (w 0x54605389010eba 0x16b422c8a1b0e9d 0x15e444742239922 0x140c11188970a12)) (q (w 0x222c2e8888d09d2 0x2bfc1cc839702a2 0x29e05389010eba 0x16b422c892b0e9d) (w 0x1c3c3ac889f112e 0xe641ca849f090e 0x218a0a8c88b112a 0x56c3f680a706ee))) (q (q (w 0x56e46688c6814f 0x332026c04d0b49 0x11ac14e431b8396 0x13262648c908983) (w 0x13d61cc83951585 0x20d22bcc46b0c61 0x29c2d7c8910b7e 0x56c4e5886c8b63)) (q (w 0x2904056888d156a 0x1c3c4e4815a8c0b 0x113c228886d111a 0x181411a415b8b62) (w 0x236c1be87ed02b6 0x11ac21381cf0db6 0x23943ae85b11202 0x21b4463415b8b62))))) (q (q (q (q (w 0x18160ad87130b62 0x31140dd463198ae 0x1f43ca8931111e 0x16c405388910c62) (w 0x127c1dd815b0e5e 0x1302053c6051922 0xdcc053884d06f2 0x183a0adc0a7109a)) (q (w 0xde441a45b19206 0x29c1b9884c8c0b 0x289438c8d1e8c1f 0x11762358ad508ba) (w 0xdec41a89bf0fd9 0x218c22e889706f2 0x21341b688770c1e 0x56e0ad888d014e))) (q (q (w 0x6dc148878513fd 0x1c844bb89b68c63 0x1c661bd87ec8db7 0x29c42685bf0c09) (w 0x21320adc15b1122 0x16ba302c0a706f6 0x1ec418383791412 0x13d424f84ab112a)) (q (w 0xe641ca888b090e 0x33d227ac0a7109a 0x315c27a45af867a 0x32ac38e80691336) (w 0x1fb41cc8397119a 0x159a38dc88f0c0a 0x1f3c087874f96ba 0x1a840c08b1f02ae)))) (q (q (q (w 0xfc42e884f50e2a 0x18143f6871b111a 0x13d63078863111e 0x18b444b853911a1) (w 0x127c2f1889f0aa2 0x1c744ae86e70eb6 0xe5446681270e42 0x21dc1cc839b072e)) (q (w 0x56c053884d06da 0x19e42a8439589ea 0x2a0c0a883b7072f 0x54627a809b02b6) (w 0x54444683950e31 0x218c04d88950906 0x29c42684f506e6 0x3244330898482a3))) (q (q (w 0x22440a8888b02b7 0xde441a84f50b7e 0x1dea053c0a7109a 0x11ac3dd415188d6) (w 0xe6622488c8872b 0xe6e06682510831 0x13d60a8846b181a 0x33423582d70469)) (q (w 0x11ac16b86088c0b 0x114a307c4f5019a 0x1fdc302860f00a2 0x13d4066846b0b46) (w 0xe8c3cf40518012 0x8bc30484a30b22 0x185426b82911022 0x7b4235805100c2)))))) (q (q (q (q (q (w 0x14627a80cd0bf2 0x1a743b388f51131 0xb404287970ba6 0xdec16a85030a72) (w 0x1a43f184290cbe 0x165c0db8221046a 0x82c2fd82970832 0xdcc344819b1822)) (q (w 0x11ac56b81f517ba 0x7341b681510bf2 0x18602880cd09ea 0x8d431b81650aa1) (w 0x161c30882d708be 0x1f8a0b2c1ed08d6 0xb7416b845d0c62 0x334235816500c2))) (q (q (w 0x18602884f50bf2 0x59630482970335 0xdec328894d0a81 0x1fdc48f86890aa2) (w 0x59403084130b46 0x54427a81cd00a2 0x3ea028c46b019a 0x11ac2d18061876e)) (q (w 0x54623587bb00a2 0x11ac1db87bb01f5 0x3ea0b2c0510b66 0x18540e6c3b707d6) (w 0x59602881650a9e 0x1eec30a81cd00a1 0x2410541cd88d6 0x4c4018882306e6)))) (q (q (q (w 0x177434481e70486 0x2eec1ed83b90f3e 0x594028846b0746 0x5440e682250b2e) (w 0x92400f4131872a 0x18a45838161005a 0x2c0c1b981d30366 0xefc0b283b1049a)) (q (w 0x1a241cf80fb1676 0x105c034846b0776 0x7342cb80510262 0x18a20b0c39502a2) (w 0x2c520f3c1b30b12 0x1a242b981e70a86 0x10a4239823483cf 0x79c12681611606))) (q (q (w 0xefc1dd84171676 0xe5409880fb16be 0x5940e68597044a 0x146235805102a2) (w 0x55a098c5870625 0x10fc07d415191e6 0x3dc079898082c3 0x13f4145814081ef)) (q (w 0x5860b085568283 0x20b2ca9902a9 0x244439f41cd907e 0x141c2828b0083cf) (w 0x11ac3f141f5814e 0x89668e845e8443 0x8be07d87f714a1 0x1852121c46b0be1))))) (q (q (q (q (w 0x17dc11785b307d6 0x4141d3424d88d6 0x4162358009089e 0x1fdc11784410931) (w 0x41459d819c845f 0x11ac11785a30486 0x11ac5108c56820b 0x74c0d8876a8523)) (q (w 0x8d445882950496 0x113c14c863b0be6 0x90c0828291033a 0x934235822f0b46) (w 0x21f4641887a820b 0x32dc62b803a83a7 0x8ec1c586dd131a 0x6aa117c0690482))) (q (q (w 0x9361dd824b988a 0x37c3de803b196a 0xa4642c80cb019e 0xa560ac896f13c5) (w 0x1f4442c822f0522 0x181c201422f8702 0x152c01c83cd0942 0x1a6c46f89af0e4e)) (q (w 0x235a148c0a70a12 0x10f442d4147828e 0x17ec22f4037806e 0xb5e6308ba085ab) (w 0x1a6216ec3bb15ad 0xe5646b87f91242 0x52451484090ab9 0x1a54490881f072a)))) (q (q (q (w 0x2a7c0ee869b135e 0x1b741aa87d911ae 0xe043fc815711be 0x1b741aa83950436) (w 0x1fe41c0815711be 0x220c3ba8d268293 0x1f4210dc7f906de 0x2bac3a588a109b6)) (q (w 0x1b5c486867b0dba 0x1ef41b788830b5e 0x2cc055810f0436 0x4cc3ec813b0ff2) (w 0x216409f886f050e 0x25944f38b1e8167 0x1f6443787f9021e 0x4ec441813f0eea))) (q (q (w 0x2ca10dc0010266 0x2d0457540b386f2 0x2164450828701be 0x410d836d1ab2) (w 0x1fe4055810f0166 0x236c09f886f0276 0xe1c0ee82608157 0x2ce373867d0712)) (q (w 0x4ee22880ab1481 0x5c40b4877504f1 0x7760be87d8827f 0x16841a3867d19f5) (w 0x1f6427588d70ebe 0x159c07d81b50bd2 0x245f388010aa6 0x111c214813b10de))))))) (q (q (q (q (q (q (w 0x29044c280ab09e2 0xa1c0558cf707e2 0x15d210dc13b10de 0xb442f78553037e) (w 0x1d6433b810d0bd2 0x1a6c34e83b1093e 0x37c6198249159e 0x2a4214813b000a)) (q (w 0xdf43fc844d1142 0x154414640a9815e 0x9864508acf093e 0x98405482e108e9) (w 0xdf43fc80df0852 0x1ea2054c44d1142 0x2bcc124426180fa 0x228421480a909e2))) (q (q (w 0x9841be87f9089a 0x13c420b40a9888e 0xfa452680fa84c3 0x2a4034826109fa) (w 0x2a64c580ab088e 0x2164143837510dd 0x2a609d80a906f2 0x10a402a89791505)) (q (w 0x22841bb87f90277 0x9861b98859089a 0x2a41bd821b10b1 0x1402a808904c2) (w 0x86a1aac0a90012 0x522054c2610152 0xdb42b3888314ba 0x140c42c8527076e)))) (q (q (q (w 0x2a4541806900f6 0xd541f8805519ee 0x1ee055844704c2 0x2a617480cf09fd) (w 0x1ee055807b1481 0x2ae558897d0b5d 0x25620a4c9130e95 0x5d43ec88bb023a)) (q (w 0x10c40b9831902d2 0x86e03d88af1142 0x86c130c37710dd 0xf9c55b88d68437) (w 0x1b740fd810912ee 0x24fc13c823108d6 0x85c1be87010002 0x474461879d083e))) (q (q (w 0x23542508171014e 0x248c2f5854b0a92 0x1f640b987751106 0x22ea08ec8af10de) (w 0xddc03d811d02ea 0x47610d88a102d2 0x220c1be8377027d 0x47439986e702e6)) (q (w 0x38e0718cb4823b 0x1cbc2a481691245 0x22ec3e883170dca 0x38c24f84cb09a2) (w 0xdf400081710f3a 0x5cc441807b023a 0x10c43a940e386f6 0x4fe0798104823b))))) (q (q (q (q (w 0xec418b870d0935 0x442c8c0d05d2 0x5ac441879d06f6 0x11ac3de800502da) (w 0x22ec071813f1142 0x5b603d837d00a2 0xdec42c883b1819 0x248c2a487271342)) (q (w 0x11ac3de800502da 0x38c09f8cd71142 0x1ec1be80511176 0x7bc1bd81fc82db) (w 0xe2c17d8c4282e3 0x1c5438786e70eb2 0x1bb43b181bd15de 0x108c10b86f30dd2))) (q (q (w 0x220c12f8171014e 0x141c28285090bae 0x1e741be8001073a 0x1ef40a988c3103e) (w 0x5b44508cd70862 0x29c03d88af01c6 0x5bc45d417182d6 0xddc497417182e2)) (q (w 0x38c0bb88bb051a 0x22bc0b688a10862 0x6420b9c17100f6 0x2284146821306da) (w 0x5220c8c0e300f6 0x5e444141ef85d2 0x7f4130885903de 0x228407187bd06f6)))) (q (q (q (w 0x5c40b981910fb2 0xdf449f417182da 0x1d2c1c587d902d6 0x1ef41bd885905d2) (w 0x10a45bb40e381c6 0x27d41be8ab5185e 0x1444180e30dba 0x5b4143817101e6)) (q (w 0x21bc1b8837b10b2 0x15b467740e386ee 0x38c3fc833f01e7 0x235c29c822c82db) (w 0x29ec43783e102da 0x1ec180830506e6 0x61444180e30ff2 0x349a0b6c1830f3a))) (q (q (w 0x2d0c32e83e1066e 0x5fc3de853908f6 0x20da0b8c1851106 0xdd40b9c86f07c2) (w 0x330c000817111ae 0x1ec0b688590452 0x5fc3de80e30ff2 0x60c3ce81851106)) (q (w 0x1bc0a8416d85c2 0x5c61bc8001127e 0x5b418a837307c2 0x38c3fc807b05c2) (w 0x1e740c2888302fe 0xbec0b8416d8306 0xf843ce87bd11aa 0x5c603d80e30ff2)))))) (q (q (q (q (q (w 0x51e19b833f028d 0x21bc1f0817101e6 0x5fc07187f900f6 0x60c3ce81851106) (w 0x24da0b8c37302da 0x61444187bd05d2 0x216411481830f3a 0x38c3fc817f02e2)) (q (w 0x17ec54e86328323 0x14e447a88d50cba 0x235c34e8337028e 0xf840b98a8b1a4e) (w 0x2164174819110de 0x1ef4441816d02e2 0x1ec457817f030a 0x21ba0a3c0e30ff2))) (q (q (w 0xdb4441833f06e6 0x22bc6a2886e82db 0x1ec07181718ff2 0x5ce1b9836d1106) (w 0x449f8ac902a1 0x22462b41918ff2 0x24071800506f2 0x1224252851c83df)) (q (w 0x2a4c0dc899b07fa 0x10c415e80d10d3a 0x21bc3fc88af1186 0x7ba0fdc0a70f7a) (w 0x1ec0fd88a10306 0x51c0a1854501c6 0x5ce0bf817306e6 0x2cfa0f7c7591871)))) (q (q (q (w 0x1e720fdc86f07c2 0xba40fd8183126e 0x8a43de81851106 0x51c0b9885902fe) (w 0x51e03d80e30ff2 0x1b9c35086910119 0x7ac41e871500d6 0x2f4c0f54173814e)) (q (w 0x1a6c4e488af13a2 0x25240aa869d1336 0x38c3fc807b028e 0x86e0c587bc8427) (w 0x84e109815b1141 0x2411484cb0665 0x1fe410980df1142 0x235a109c00501c6))) (q (q (w 0x38c1b6888302e2 0x84c42c837300f6 0x6245648cee82e3 0xe443b380d10f7a) (w 0x3ca118c4310ff2 0x21641b688830eea 0x1ec0a389490426 0x3443de81890f3a)) (q (w 0x21641b980e30ff2 0x2a740f540f38426 0x3cc0aa869d1336 0x252445782310a06) (w 0x84c42c807b0ff2 0x6ea079c0e3028e 0x3cc45081710a3e 0x77c29a8442828f))))) (q (q (q (q (w 0x216407988a10012 0x51c2a881710426 0x51e03d805101e7 0x5c64c7846b05a9) (w 0x1fdc07d803d0109 0x2c0c11a86091822 0xa5c16f800908d6 0x341c0b882e101ca)) (q (w 0xdcc46a8297099e 0xde4000856d0f3a 0x1fe41b68883028e 0x15ac3fd403d81c6) (w 0x26fc46b40858fb6 0xde44378001010a 0x22bc18382df06e6 0xa5c07187f900f6))) (q (q (w 0x5c6072836d1106 0x13820b6c16d11ad 0x293402041bb8f7e 0x6ec086817b0112) (w 0x4041bc81c9020a 0x38c14b800905be 0x3040b680e5028e 0x5c401e8337000a)) (q (w 0x220c0bd81908083 0x10417080e306da 0xdcc3ba404186f2 0xdb40b8803d0082) (w 0x19f4361831e807b 0x2b6455f873308c2 0x235c0b685090072 0x18ac1b9886f0502)))) (q (q (q (w 0xb1c03d88af0126 0x113c0a388bb052e 0x3312020c68d093e 0x3d434680410d0a) (w 0x10601e8147089e 0x2acc31a83c903e9 0x230c46a82fb14ea 0xe42a4869d11ea)) (q (w 0x228454888df0e4e 0x32bc04282de8183 0xa0411687db015e 0xdcc43782f30182) (w 0x152401c850311ae 0x2a4446f86dd0e4e 0x1ef402088a1051a 0xdb414b8883007a))) (q (q (w 0x38c3fc807b115e 0x209201ec1471176 0x21bc18f848f0506 0xafc5a18337093e) (w 0x142446b847b00c6 0x1b4c45785031246 0x10634e899b0d36 0x75c2148a930cdd)) (q (w 0xe1c1c582810552 0x137c441820d0506 0xb841878a7b196e 0x207c46986ad0dd6) (w 0x1a7433b80df1186 0x21657588df0dba 0x1d8c2d581a70521 0xfec53f86f30e92))))))))) (q (q (q (q (q (q (q (q (w 0x128404288d7156e 0x25c424f828d094e 0x26bc39380410a92 0x2bac34d88df1392) (w 0x37c45d88af1186 0x106053862b1142 0x21640a3807b0126 0x21607187f9007a)) (q (w 0x152401c82ab03e9 0xf1447a87270c66 0x245c26f869d11be 0x2be06f8aeb15a2) (w 0x214683870903b9 0x1ec45781471176 0x1fe4450803d10b2 0x1f4405740c181c6))) (q (q (w 0x39646a88591186 0x3043de82f1015d 0x21446a8d0701ca 0x1ec45788c31142) (w 0x51c45d80e30ff2 0x7d2042c03d10b2 0x152401c82ab079e 0x23d439386330c6a)) (q (w 0x245c566869d11be 0xc7c43740af82aa 0x7d41418473056a 0x15342fd83cf08d2) (w 0x23d439386330c6a 0x1a6c34e88df0da6 0x113c4618009000a 0x22ec28488d5010a)))) (q (q (q (w 0x30603d88af028e 0x55c072c06918ad 0x21407187f90182 0x1a841c781548183) (w 0x38c3fc85490e66 0x204a07ac1471176 0x248c06087d105e2 0x51c45d807b01ea)) (q (w 0x2354042844f10b2 0x39c24c40c1807a 0x30424f88e901eb 0x306042844f028e) (w 0x10ec4e483fb09d9 0x5541c889710d36 0x235c25a84b90a12 0x2b407382810f7a))) (q (q (w 0x24c24f84990196 0x38c3fc88af1186 0x113c24181471176 0x2b6060807b010a) (w 0xcdc1ae8d271105 0xe428188d700c6 0x237c3ec87270a92 0x18e06781550c42)) (q (w 0x18c3de84d101e9 0x21422780c1015a 0x1ec457803d10b2 0x51c45d80e30ff2) (w 0x18e0538670807b 0x1bca042c0a70741 0x29c4d940ad814e 0x40605386f48183))))) (q (q (q (q (w 0x19a2086c0a70cc9 0x29c53e416d814e 0x69e053839c82e3 0x24b20ddc0a70ce5) (w 0x29c35441d7814e 0x7d6053851483bb 0x35200bc0a7002d 0x29c0f840d5814e)) (q (w 0x84e05384b683e3 0xbba096c0a70259 0x29c54a422d814e 0x97e0538a048463) (w 0x282046c0a70119 0x29c10b40a1814e 0x1d60538074842f 0x3e2130c0a7055d))) (q (q (w 0x29c42240f9814e 0xa0618c809c814f 0xa148c1530ba5 0x22f455a40038012) (w 0x8ec5f142a99922 0xad64b28b1e855f 0x2ea215ec0951105 0x15b43ff42bf8776)) (q (w 0x1f6216ac8890f46 0xbbe441886f097e 0xbce06f899d15d5 0x21644298ad30f1d) (w 0x115402c8832861f 0xfcc68082bf0012 0x335202cc3f31572 0x1640d0805919ee)))) (q (q (q (w 0xbc4053428b8516 0xa2408680c0857f 0x2d5a18ac2cd0bfe 0xe2c444431785d6) (w 0x1c5441686e70612 0x342c16c82e11926 0x1d343fb8479116a 0x2a8c12a822b093e)) (q (w 0xb661db80fb0762 0xcc42c6861d1059 0x8ac1db80fb05b2 0x15c42c9841485b3) (w 0x235c4e786d105b2 0xc74027831e85b3 0x19e0338388809f 0x137c184cc570139))) (q (q (w 0xcce1f0886f050e 0x4b206ac06b01a9 0x12408380970026 0x4c283825e812f) (w 0x40c2a4854d07a2 0x1b2c347872f020e 0x131c1668acd0092 0x4940534049819e)) (q (w 0x25042a4854d0026 0x19ec397810702aa 0x2afa009c0cf0d1e 0xa3c09285070bc2) (w 0x1a1c35e810d010a 0x26423680bf0d06 0x41c08183d5002a 0xc5411640998556)))))) (q (q (q (q (q (w 0x49400c8507079e 0x5544a085490a9a 0x1a2c34888df0e66 0x18d416782ab0132) (w 0x4c3b886cb0db2 0x12625d80cf0092 0xa2a04cc23b0001 0x2fe67f80a787e2)) (q (w 0x1082012c3b70049 0x154c2358a8f0862 0x8b62358802825b 0x274212fcc9909ad) (w 0xe42147c32112f6 0x81c3e342ab8a06 0xc564ed8858840f 0xc86281865f0769))) (q (q (w 0x2b2a1aac0cf1599 0x251c1724375850e 0x2f6c3d6437d946e 0x16e21c0c8731716) (w 0x20621c7c35f0986 0x2182180c301060a 0x16ea182c87b024e 0x27c3db439581ce)) (q (w 0xe764428242813f 0x17921cfc46b0061 0x1ff45068bc712d2 0xe8e26886ea8743) (w 0x31e06382850bc9 0x1f8a142c5bf0b6d 0x13e21e7c1a1033e 0x32421e8c44d0266)))) (q (q (q (w 0x11c407d43d5893e 0x94e129800087b7 0xcd21f3c07d0001 0x6bc1e7429f853e) (w 0xcd62688c90835f 0x28424583c50a99 0xb420fac51703ea 0x237c4c68c330032)) (q (w 0x1b3416643cf81be 0xfce14382d087d3 0x6d2201c37911c1 0x2c9c51544098b0e) (w 0x71c0004413924e 0x107e056873a838f 0x21f2210c1eb1165 0x13640f540e981d2))) (q (q (w 0x10ee4b580388847 0xec447a8a430bf1 0x49c475899f0d3a 0x50c024443d81a2) (w 0x202443586230fd2 0x172c2bf41439092 0x141c05681d70e82 0x12242a480390856)) (q (w 0x23d44cd8727078a 0x1a7446f8ab3122e 0x21243f388eb024e 0xbc417e885510a2) (w 0x212421e87e683af 0x27ba17ec1d710a2 0x49c34e80af11ea 0x50c01680af91d6))))) (q (q (q (q (w 0xbf601d82fd03ae 0xb3c2a48015057d 0x1a443668727020e 0x295c38a89a10246) (w 0x152200ac49b15a2 0x1c9c0818097028a 0x1c544d086a10d22 0x126c5688357002a)) (q (w 0x14240d3401585e2 0x266c18b8488812f 0x21d2081c8f50cee 0x232083c8670cce) (w 0x1a441748a91024a 0x202443586e70d42 0x1d1438a884910c2 0x2320a2c0d103d6))) (q (q (w 0x48c347867b0dba 0x32b456686cb131a 0x214443382e9050e 0x51440b88ab10f6) (w 0x2ed4504408d81a2 0x5ac31241459a16 0xafe3a387e682d7 0x1aca18bc10710d1)) (q (w 0x1f221abc1c500c6 0x10c4433443d82f6 0x11062f285e3050e 0x652221c8fd1151) (w 0x6ea0caccad0706 0x2fdc03386dd079e 0xe0e19f828717aa 0x69c04b8503056d)))) (q (q (q (w 0xade2548851100a 0x10864cd81030841 0xe42064c99b0192 0x10c409388cb01f2) (w 0x249425484a701be 0x2172223c2811356 0x23fc45a42b7856e 0x22cc43d86e1103a)) (q (w 0xa0406f87450192 0x19f40ca8bf68503 0x26920cac6e70d9a 0x241c627444f96ce) (w 0xfca230c57b0c6a 0x1ec39843f381be 0x2b6419f880c88d3 0x11b625485fd012e))) (q (q (w 0xbc3fe80df0809 0x1fe223cc9ab0952 0x1fac3fe87b3160a 0x120e06f874488f7) (w 0x1f2224cc16d0e69 0x128e29b88510c26 0x14c41be85370f91 0x127c15c44a5867e)) (q (w 0x12de63e8390896b 0x12da25cc17d0f91 0xbac13644b78522 0x9b642887d31166) (w 0x21ca25dc8cb1549 0x12ea263c8490c46 0xfec21584a900a6 0x18845538165079a))))))) (q (q (q (q (q (q (w 0x14e28589710722 0x15341e280210145 0x1cbc245848f059e 0xf4c28b8123131a) (w 0x260c08586dd0dca 0x28e175833f103a 0xe241c382690821 0x28e25480a282cb)) (q (w 0xdf21e6c9ef1195 0x16b40a543d3867a 0xe240788c4c8297 0x52c19b835f06c2) (w 0x2fb451a8c9881e3 0x237419f8a368857 0x1ed225dc88710ba 0xcfc1be44cf82fe))) (q (q (w 0x13860bf87cc89b7 0x41404e44f18f5e 0x1bba27ac0cb01be 0x22cc3da8c7b05f6) (w 0x2f0c294898489f3 0x272111cc910446 0x1d543af451587aa 0x31fc2f182550a2f)) (q (w 0x197c21585fb066e 0x69c2818cc7145a 0x202443088691a12 0x27421885530b5a) (w 0x1d9c3c089648a3b 0x14fa28fc127126a 0x2ec32f847d1832 0x8fc5f183370296)))) (q (q (q (w 0x16b428f80690476 0x105223ec1270002 0x1a741f1899b0eae 0x149e21889351956) (w 0x347c048856917fd 0xde4438852992a6 0x7cc0bf89d48a7f 0x1b8421088df1a12)) (q (w 0x212447f80df0dba 0x7ce04e886110e6 0x27342818c010f91 0x26ac15b81a7162e) (w 0x8440cb828710a6 0x274c35586ff037a 0x65e21885c30466 0x21f444384a90501))) (q (q (w 0x88c0cb847d1096 0x57c2a841978862 0x1c1451c8459056f 0x88c04e81f3032e) (w 0x14ea0cbc53f0b5a 0x26ac254828705d6 0x1086584841883e7 0x7cc23ec52700d2)) (q (w 0x14ee218812702a6 0x15722a0c4a90905 0x1b3c17c81ab07f2 0x2b6410e876d0692) (w 0x127c4348adb0a12 0x20242e18c9102b6 0x342404b421d90e6 0xd2604e880910d2))))) (q (q (q (q (w 0x1eb43678c25029d 0x25fc3e5834902fe 0x54c10e809d0862 0x218443a88730bfa) (w 0x351446e414f832e 0x2abc59b421d910e 0x10640d580690f86 0xde400089bf188a)) (q (w 0x324424f83bb02a6 0x34840478ab48693 0x2940e987930852 0xd24040887d1112) (w 0x56c648849f024e 0x49c254847c8103 0xb54677408f8862 0x1f0c0c4817f00b6))) (q (q (w 0x49c0a98d451182 0x1ebc29884e0814b 0x23c052887d1112 0x20404e84310566) (w 0x65c0a7821d024e 0x23e03483088103 0x1b5c33d8935124e 0x296093885d0976)) (q (w 0x1eba0e9c24b0f85 0xdd40e984db0496 0x87664883bb003e 0x217c14382eb09bd) (w 0x10c4093853b094a 0x212c20988888567 0x29410e809d0566 0x65c040814f024e)))) (q (q (q (w 0x53e4818c908103 0x2f0c01241978102 0x9c42ee421d8986 0x66c61142718b0a) (w 0x2364421825e8337 0xace235800907ea 0x3ec1db85830bf1 0xacc44982970c12)) (q (w 0x2e545af87f71922 0xe214bc46b15aa 0x1eba159c8691a12 0x20414b42d581a2) (w 0xa4402d810a8613 0x1b2413a847e8693 0x3ec2248609006e 0x2d7c644839b076e))) (q (q (w 0x11ac0e784271126 0x54c1bf8081032e 0x14fc22e40818612 0x22a412584f8832f) (w 0x9d664883bb02b6 0x15ec5fb88f70c5d 0x17f42ed85d504aa 0x2fdc556862e8613)) (q (w 0x1e0c3bf86e711ea 0xcfc18485a70c96 0x27449283098bfa 0x219c19f88b304ea) (w 0x1e644b28ccc8737 0x1ed40bf81890522 0x2741cd83090962 0x219c19f88b304ea)))))) (q (q (q (q (q (w 0xa5c45a83790002 0x65e040887b032e 0x249425884cf04d9 0x219c1118281013a) (w 0x65c42888b310f6 0x6fc23042758102 0x32446118c2d093e 0x1bbc1ea8a228503)) (q (w 0x9d445a833f09fe 0x65c42882eb10ce 0x9d6040887b1166 0x87442782711031) (w 0xdfc0a7809d04da 0x21ec4338153022e 0x87613a8081032e 0x288c05180511151))) (q (q (w 0x87445a814f013a 0x22cc0cb885104ea 0x205c455886710f6 0x10ac43840818102) (w 0x324468440a38b5a 0x2474437414f893e 0x247446a41978102 0x6ac4768702843b)) (q (w 0x149a138cc91073a 0x315a13ac09d1a0e 0xbec3de827504e2 0xde4000819100de) (w 0x9c609381530f3a 0x10a427783e31309 0x1a6c1dd849d1392 0x1dc49a827503be)))) (q (q (q (w 0x79203bc12700d2 0xf2c1e489c905f2 0xce41ec895d0352 0x18c08680c10676) (w 0x141c06b8be3148e 0x90403880730a0a 0x69c3a2823b047e 0x27468382750862)) (q (w 0xde4000807718ae 0x207c46188d704e2 0x1de6a281271176 0x127c2548c910139) (w 0x87448e80768183 0x22ba03bc1970102 0x20403b81df923a 0xbec4ca82ee80ef))) (q (q (w 0x40c8893f00de 0x49c0a9879d06f2 0x3484398419191aa 0x24740a3819119d6) (w 0x77c0408077032e 0x99435240778102 0x1a43ce81510d56 0xccc19d833900fa)) (q (w 0x23543e8837d0002 0x207c46183e1045e 0x1dc040885910de 0xb0c5828868828f) (w 0x23aa0c8c14f10e6 0x1d7c350893501aa 0x356143866d017a 0xb9c26f808f02a1))))) (q (q (q (q (w 0x19c19d833901aa 0x23e143812704d2 0x120c108826f088d 0xa1c45f809d0862) (w 0x1f462b80d590ba 0x294322808f0f42 0x4465882710ba 0x1dc0a381910b7e)) (q (w 0x141c4bb86fa832f 0x1c9c036806b01ae 0x29c42938745034e 0x1094648809d1356) (w 0x26c42088805003e 0x77e0c8812705d6 0xf7c0f2c5151609 0x214a10ec78f0f36))) (q (q (w 0x2740f980df1262 0x237c39788eb18ae 0x54436e86e500d2 0x77c10e82690716) (w 0x5460c8812702a6 0x26ac2188b170879 0x1a4c4d88c57013a 0x2c1442941df85d6)) (q (w 0x315c04e81f30906 0x65c0a8807d03be 0x16fc0008191024e 0x54603b8153028e) (w 0x21441ef82eb03c9 0x54445988af1152 0x23a0a8c0770102 0x217443988271196)))) (q (q (q (w 0x77e1148acc832f 0x65c3d081890d2e 0x29409382870c8a 0x1262052c87310ba) (w 0x4842468021095a 0x37c65b848f024a 0x56c04e843115d6 0x1b7446f898d1342)) (q (w 0x65e40482690716 0x10c417981830521 0x106462b83b1013a 0x40cb879100fa) (w 0x29442482c30b7e 0x65e03b8151028e 0xf6428880d7148d 0x237c4bb804711d6))) (q (q (w 0x1b403586dd0dbe 0x27419e84bf108e 0x14dc134815b0f92 0x2941758411100a) (w 0x77a052c5bf024e 0x324400f84cb050e 0xf642888a4683bf 0x1b7c06b8977008e)) (q (w 0x42c036806b0dba 0x9a419e84bf0716 0x201429b878f0f92 0x77c04e8329024e) (w 0x29609385bf014a 0x108417981890405 0x106404e83b10862 0x16fc000807d18ae)))))))) (q (q (q (q (q (q (w 0x51c0cb8127014a 0x32b2052c15100ee 0x1b740ad898d1446 0x214445782690716) (w 0x2740c1826c81af 0x35c3cc807d18ae 0x214417585bf0002 0x29443388b3115e)) (q (w 0x1de040807702a2 0x150404e824d1921 0x25442583750f5e 0x2184182887b10fa) (w 0x1a6c31681ee814b 0x274241892709be 0x254425828702b6 0x2184182887b014a))) (q (q (w 0x20403b88871106 0x25616e8c9080ef 0x11ac5ca8b3b0e61 0x20448e83e1007a) (w 0x64443740a580ee 0x1dc02880a50102 0x2bc0828d0681af 0x1f4440184f5004e)) (q (w 0x235401e88bb10b2 0x11ac02880a50102 0xf606b812700ee 0x282085c0e70209) (w 0x141c498833b0cea 0x232c0f087a102ca 0xbb2050c8bf104e 0x1a4c19e814782f6)))) (q (q (q (w 0x544029814682a3 0x1a4c085809d0142 0x49c04082e705c6 0x1c9c36e8051117e) (w 0x109c00788eb11be 0x13d42df8001039e 0xf406b80a510ba 0x3ea029c07708d6)) (q (w 0x2eec30487a115f2 0xe2c0df828304d2 0x40298997159a 0x23ac46f85bf0dba) (w 0x294235885d09ea 0xf406b812700ee 0x109403e841080a7 0x49c475891700be))) (q (q (w 0x434609816480fb 0x242c399806b0dce 0x21543c784251262 0x24e448740a1900a) (w 0x51e2e7826314e2 0x5440a38ae30879 0x26ac03e80dd0142 0x201c0858093013a)) (q (w 0x26c417a82f910aa 0x29402882eb0d26 0x14c01e80d7024e 0x1dc2358427039e) (w 0x214c4d58b048127 0x22c447a82248143 0x137c0df869d0506 0x28427a8997124e))))) (q (q (q (q (w 0x28604e812708d6 0x25405080930c15 0x11ac06b803d00a6 0x29403b808100a2) (w 0x2541ef809c807b 0x22bc028846b1152 0x29401e88511166 0x2ba01ec0770102)) (q (w 0x16fc254800100fa 0x13d443e8095013a 0x21ec03b805108d6 0x204441888710c2) (w 0xf601e80a51096 0x16b41bc86bf1a9d 0xb7a029c05907e2 0x15bc3628491199e))) (q (q (w 0x105405f800f076e 0xa7402983f10066 0x222007c05906f2 0x43c02a8455000a) (w 0xfc40a987a10ada 0x1f02019c00100b2 0x15420a876f086e 0xfc41bc8033001e)) (q (w 0xcfc2e8809d117e 0x3e439805311ba 0xedc58f84910fb9 0x15420a80bf00d2) (w 0xb845f986dd11be 0x21cc02988dd001e 0x16c123400f87e2 0xce05f85030922)))) (q (q (q (w 0x26203bc491017d 0x2ef4130815706f2 0x1f7c0a081110a06 0x21d441588cf00ee) (w 0x14c04e84a90066 0x2d7402c81530ba2 0x8fc15a407d87e2 0x50408885030e3e)) (q (w 0x21a419f81530faa 0xde400080770bfa 0x2d74029807d1182 0xf402c83f1001e) (w 0x16467f8468801f 0x3c1bc80010b7e 0x1dc3ee400f807a 0xa1c04e80df0156))) (q (q (w 0x3c439885d0ba2 0x1f601e83f116ba 0x40c51f869d16c1 0x21242e8809d01be) (w 0x2fa040c3f1029e 0x43c26f4093836a 0x217c2b3828705d6 0x217a04cc33f00b6)) (q (w 0x26425482471306 0x28628180be8133 0x1744049809d0132 0xfc45ae800f0102) (w 0x13fa03ec07d007a 0x24c04e88c101be 0x21a442989b10ba2 0xf41f88b5d00fa)))))) (q (q (q (q (q (w 0x16fc117400f801e 0x114446d8a4080fb 0x20cc14e81cf033a 0xfc402c800f08d6) (w 0x12a4019400f807a 0x2d74029809d1112 0x221c15e83f10ba2 0x14e007803d10fa)) (q (w 0x28fc0878af315a1 0x174404e84a901be 0x21f444380531096 0x14e01e83f1001e) (w 0xfc4029802b082d 0x1f02007c03d001e 0x236c116402b8656 0x14e2358533088a))) (q (q (w 0x19e2040cb5d072d 0xfc405f809996ba 0xa02007c03d001e 0xf6648801f05d6) (w 0xf3c0318bb707e5 0x19c36e8123131a 0x13b2033c2870712 0x2964338291198e)) (q (w 0x49c0f888ab0cd9 0x35e0f8866c815f 0x25dc4d780db0779 0xcfc36e86df121a) (w 0x42e29280a681b7 0xc22088c5a713f5 0xfb426e4147953a 0x28605085ea82a3)))) (q (q (q (w 0x152a049cd310125 0x1ca45a288470116 0x142c02382610dbe 0x20143c787c9067a) (w 0x16b4049404790aa 0x43c51f408b87e2 0x604619409382aa 0x6462c6836882cb)) (q (w 0x197a0cbc61901f5 0x67619b87750986 0x77e17382670715 0x3ea0f0c1bb0201) (w 0x87c68f41e58e72 0x32320f7ca25182e 0xcfc17085fb0222 0x217c50483310096))) (q (q (w 0x10a45e6404b803e 0x15dc24a80cb037e 0x4462c383b917a2 0x16d4320814d1a65) (w 0x2c1d6843f0902 0x6d407d83ab0c32 0x5365628b910017 0x2bc42668151075d)) (q (w 0x17942f485fb0852 0xebc0a641518aa6 0x64c1ab414d958a 0xd1405741f183b2) (w 0x72e0e58764815f 0x32b408f81f105a1 0x6840cd41f1850e 0x24e48280928337))))) (q (q (w 0x1a435b89350f59 0x2746488c5709a2 0x58a0f9c0df019e 0x10a4577421d8972) (w 0x159c52086fd0786 0x37408781bb0f92 0x26840ac8157163e 0x28439987270d42)) (w 0x2174402809d07e2 0x6042a2836d1356 0x1bb 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,869281600038428811),(3,139104932995288),(5,5132066190060095322362427674722490),(6,10552519497145680912406),(7,136352328269855),(8,1139547609419415733),(9,71281879755114352782148243267682295833),(10,1349331213576586159108473548230447996327895062),(11,309515236545769524621889232925),(15,14564114486),(17,16711950537),(18,132505648308406),(19,1728663),(21,1117016410699300888),(22,10604134430),(23,9298276029016866521177),(24,1044959370579132584),(25,41875124210162100728538190908444385368),(27,136353536188530),(28,1585335794821455960),(29,14362787926),(30,68312241727899903831056443),(31,9335133469124001595504),(32,338961118836927814842548535442753395572754),(33,13288857745),(34,41210611658976957585359223545498353693),(35,247751485985268178059780981974201222291482),(36,164713282907300581937537245383196120678425),(37,623997044324253064087099367478),(38,11585573202866460909618),(39,1414163272303001611),(40,15101280370),(41,986405428866236530),(42,1794190),(43,1013396787844857884),(44,1794187),(45,1135012671697158205),(46,36573216069575573567225887),(47,1292611164287197206),(48,14228750535),(49,1823976541990764550),(50,284755831075917288663247339551),(51,1282411277980393873645798759398728482525798418),(58,13903901385238838151036934),(59,14698479773),(61,131956093378672),(62,9150666024530427109407),(64,123709756735690),(66,1805998431794724936),(69,16980517083),(70,4422040718792915483331490442633241),(71,16991339343528701389402382748909070761685911068689),(72,76473708761158930228445299),(73,874051863877023878352961003542),(74,136355549823191),(75,37783175050993312446734370),(76,123709890977994),(77,16712081633),(78,14362820694),(79,118207701319704),(80,1585387473478623319),(81,5132063720829256202814043997839475),(82,856722215074999740898906423327),(83,14765744262),(84,37783174906860529969782809),(85,2398342469450127876118),(86,1824012830304206920),(87,36223998337385932362728991461736669190),(88,1117025214645305458),(89,8782565638935674197615565276020778),(91,2398324453952106733582),(92,9335174030106943537182),(93,139104597450940),(94,61479310120983581664321861974965420066),(95,1802459),(96,102262702350425),(97,574471885158684338592804446295),(98,16980517057),(99,4126059831970073725396112846896313674863312930),(100,69955653855569445169670854628402978838),(102,13288915058),(106,2765597333844362211776536410246592364575834143),(107,2028387053007461865898507810070534),(109,6510963002542203947807878729392159),(110,5030579864127473892017297833771039),(113,131952066846832),(114,1761295),(116,614085966415816501892018495552),(117,139103389319341),(118,16711606407),(120,96723400738696840285716545),(121,1080987615492989040),(122,972895731106128019),(123,9298127374490807648380),(124,14315123814493904920648),(125,14228750536),(126,106394770294026689950908432),(127,623987673119747942697870286870),(128,1837523629186318408),(129,1042382087327481035551121268758),(130,14429634674),(131,5111707018196643172749321368453142),(132,1139547610090487922),(133,123709756252294),(134,1751918947952836614),(136,75263602232834937173327927),(139,16980517037),(142,309519769833269774274917711901),(150,68609897962403275251048470),(152,75263602169779599084683416),(154,8043618185727237677083),(155,9335174025161289031864),(157,986404322709790751),(159,118208171499634),(160,66499000662538279307149450),(161,2497980224020006716282850654372152990708989977),(162,616566985609856383613188612248),(163,596755109130037024306250653755),(164,34759015656393339046174742),(165,139104395690141),(166,76473745587107929395822778),(167,1117015865373171770),(168,916152102816773014954374488114),(173,1843415),(175,139103322218696),(176,8154447287109207785622),(177,963870386419859479),(178,1288149895790125087),(181,9298167939323583930461),(182,1769933346462318598),(184,14942272545964605792262),(185,1282428976984032725543442498211747406125645841),(192,1794063),(195,1116998820728602640),(198,539798078894022058797917528086),(199,136902688039065),(200,136905372663922),(202,8782592878151301594139630334492694),(203,1139547611365736648),(204,203417369329699),(205,118207299010694),(206,626470204135343325131421122621),(207,98416089710726),(208,124804368777350),(210,6369444173129812637842476311650351),(211,34760196396652087829258274),(212,14905419600110310195234),(213,119311441690777),(214,95117554827398),(215,9298275986130812846194),(218,139103053766856),(220,3357676757270472679446),(222,2900067),(226,1324083581899038726),(227,136902486597678),(229,98967590592647),(230,136900539990062),(231,15168036999),(232,106394327572154627270574144),(233,9298136412479541968920),(235,2431034426963968925084370586900953283292241942),(237,13557440685),(238,4132561611054912176172),(239,1441214007528054825),(240,2028448957264014155836548469448710),(242,76171514199756617044033651),(243,5111761497232619485844655166988318),(245,12618090910408166268950),(247,1139543212044009646),(248,51509917459863459080055932323620798470),(249,708176966147126713635729301527),(250,8276094731445308154166524626264086),(253,4868318102952823195198354429829142),(254,8855256894083166822423),(257,9150404799260976144438),(258,7489787966576105086998),(259,129757070352523),(260,37783396492984790827851801),(261,837765199746654346),(263,136904298930380),(264,284755831075894770665110487071),(265,34712057819312087065533747433459632737751801389090),(266,11585046203638290464813),(267,14315123814493300858897),(268,1121528810581639282),(269,1080987618579972120),(270,64684652612337109957836823),(272,1135043457620263026),(273,139104395911283),(275,93702597957880921314410536),(277,16712081581),(278,945858188544196722),(279,74962256072979098611605535),(280,14942272559708702466054),(282,124258908258418),(289,14429511794),(290,13909362977973501091862),(291,37783396492990289057349692),(292,3210102802481504575502),(293,119311441641625),(297,792727004046802990),(300,1013416031244697630),(301,856729466342246424166632407071),(302,76170591763467142023053466),(303,111062755410088),(315,139104932995265),(316,11806997166751857778748),(317,16174817449),(318,8458391237142673787398800298926106),(322,1581169),(325,120960977551494),(326,8855446079355061403737),(327,284754017687187867269845041178),(329,102816485367922),(330,19647110851797799667941390),(332,1017931725836279922),(333,837769598330101906),(334,124259512303790),(335,465521978768795551508016021619),(336,837768498751094899),(337,132506990420113),(339,1139544860908757149),(340,981902926334279795),(341,8153870753227769856022),(343,19647258443764788592066575),(345,871584749322829038142922383418),(347,139103322177736),(348,846816880043695580120248672326),(349,1117015863091470423),(350,131954281734208),(351,3772978844210323613065008059432982),(352,103367400765086945107173401),(353,9150449853955188408377),(354,12765583798204147130397),(356,132506721984657),(361,1121530462801936498),(362,7084234319280879165463),(363,118210990227606),(364,9298280521615337717847),(365,14832820429),(370,1441218405574606903),(374,9150404801458388541468),(377,3210102802481504575514),(379,1062973769357033519),(382,20463453995171895019789112561243893638136024211478),(383,2028399433919380983149711151349784),(384,9187460435143231373402),(385,139104932511858),(386,8043645209524696244251),(388,72842392862798617900490811),(390,1121528811319795827),(391,106394327572149129712468022),(393,75264192533143952200892568),(394,8855274924974552252467),(395,5111721883151140672952913604591638),(397,108862993653874),(400,71334888480496226650529822),(402,34759975013195857113899037),(403,34759827313132582266462237),(408,136905574195416),(410,16711868569),(420,5111707020012651605529463437385750),(426,2066283061724846440473),(429,1139535513248047272),(434,98968060395688),(435,9150296712870456139806),(442,36574249060222102396944409),(446,36574249087246450819522586),(448,614074480144493365903556558903),(449,4560672553392917500983468777805583707694972959),(450,9298276025712023183453),(454,1400667868462891030),(455,1139543210299138205),(456,3394610782210705539094),(458,8265109703064537874528),(460,1121520566324584562),(463,1044935180786401394),(464,41875712296033391199970725645223608350),(465,1139547609352282265),(467,1135043459768008818),(468,1139531116610953331),(469,9335174027361318961352),(471,136903762043084),(473,179225227747334),(474,9298167939323516395550),(478,94905288935630121780789279),(486,206724829847640),(488,8117553798961654112403),(489,36574249087245900795060250),(491,128452205653182433972502536),(493,121510196510920),(494,1139547609688113333),(496,8855419042361449373723),(498,181425459003467),(499,9731956782),(500,1950089428668399638),(505,93695994163116321102151711),(513,972873737383903255),(514,309519770017737215012013072406),(516,1139547610560569563),(519,1085495068377850032),(527,1598832848935682120),(529,284753715345052498620337020950),(531,15168037003),(535,11806461178466844139537),(540,132506319544525),(541,37782510941183410327478328),(544,916141522391061676920597569591),(545,8265123232001669980187),(548,117112149532786),(549,12987070844371909402653),(551,76473450412155310601125918),(552,120410684416114),(554,8080637785666051260531),(555,981902926334189683),(556,139104395927756),(559,134155586650226),(563,4611951758295274070038),(564,1080984316354281584),(565,1859698),(566,475406758482079015850253934651),(569,842271545871089778),(570,3209985700644520189966),(571,9298280541962813112435),(572,2810231492345568855080013181682822329930539067),(573,614090802119094960405026111518),(577,34759975017706603835482143),(585,136903761952921),(587,14698602701),(588,2656650920880624451590),(589,12618009843414642122777),(593,7018270861774328734662755027959839),(601,16980517033),(602,846816881335075775312286113862),(603,4543799549295909006867944270192662),(607,2398342468350616248334),(608,120409006915698),(609,139103053611165),(610,8338712034522963239050),(611,5030592244737567328732507689680954),(612,16711950551),(617,9298280537015010918515),(618,37783396492985339442847800),(619,124258371403944),(620,12654984380961251581974),(623,3209985700644520189978),(625,136905641074802),(629,1067473522573025395),(632,1013415473569824792),(634,837732206544936983),(637,990912328974901402),(639,37783174906860530037088278),(651,203963769520176),(652,11843201539279130345503),(654,2821381867769707433023675582604631144831606842),(655,5132033964928503271775723579498510),(656,8707773033831969702026),(659,34759975017706603835285518),(660,76473708761178172890136691),(662,1135039062661112010),(664,37783396492986989851140125),(665,1017933926604423282),(667,123707273224246),(671,76473708761158931034071155),(672,299616249703454172812820275231),(673,616562451916671906465533198450),(675,2398346971400487747601),(682,3342435),(685,1139545412074217688),(686,33853944681719847509622818),(688,129757540417736),(689,98967590625448),(690,136905372393625),(691,986399382491603098),(700,118209715224690),(702,112713499254954),(709,1008905284121591904),(711,5131994359914411246737367526473750),(712,1117024664621220008),(714,4464634536726975143992),(716,7084369466306188484638),(719,124258572689581),(721,15168282794),(728,136905372319858),(732,9335137989766931775669),(734,1135039063399170220),(736,26106265646),(742,5030631847936351928743985414856735),(744,1794263),(748,7018189138991282721664266175774751),(751,1666451723256750181),(757,1585333595798208599),(758,15839125643),(762,8043753311868605218931),(764,15570878578),(772,124259109585010),(774,136903627710578),(776,1121520565586559090),(779,981903480452620403),(784,3579078226246335963158),(786,1135030266030686301),(787,9298280541962477658227),(796,75262495293066586417733690),(806,26296534905579585715617823),(809,1117016414861123641),(810,34760011924705550136500246),(811,9335137963375833579550),(817,2398324453952576544793),(821,136905372278929),(822,14315123789751604543522),(826,15089887040847405711394),(827,3449143),(828,123709890977992),(829,3514655),(830,3547451),(831,37782916774058281973399612),(832,837768498281513018),(843,1116998272919207993),(847,1121530462063755417),(848,3547423),(849,14499591230488700059682),(851,14794739135668052885538),(855,132506319282349),(858,26307592238),(859,8043600154838469697559),(861,1531950),(864,11806208971389616201743),(870,3547447),(873,3416379),(876,13872496542762679066649),(877,104883502302964033425776699),(883,3547457),(884,3187043),(885,1139547609419391129),(888,3219811),(891,12618009843415447429145),(897,16980222122),(898,9335169526510873321587),(901,986399381619105906),(904,34760196396652087829258262),(905,3514711),(907,711649014735487006),(913,27506272499037494252396573),(914,1013430327044579443),(918,12618482721376321060879),(919,3514721),(920,1080944184179867760),(923,11585118278274758623261),(930,34759975017706603835285526),(933,1441187618846343197),(934,14698619084),(935,120410080518298),(936,139103389253832),(937,37782326473739374294351901),(940,3416435),(941,3449203),(946,98967590600871),(947,3394610782210705539086),(950,4464634536726975152184),(955,96723215973965195295293487),(958,10551947485560401289245),(965,1121523864255864985),(966,16711958729),(985,9150449851754554531870),(1010,1139534962686836850),(1019,14564294770),(1029,837749804301860922),(1031,1139534963089514610),(1032,1121520564311597170),(1034,1121528810447405224),(1036,981883686357368922),(1037,1008886590141939808),(1038,11806479223652350386231),(1040,225329570665063748400385769478),(1041,8338910223695174844530),(1044,123617277192009961460531234),(1047,131953946181686),(1048,57128644878783260614418486),(1052,37782510941183410327478320),(1056,1117016414861107254),(1069,16376283250),(1080,76473708761177622731669619),(1084,4612172457769041354800),(1088,864790096045736000),(1101,3689727161645864124426),(1102,4584356940863936239962730404036722),(1106,284753715308100463677694885914),(1107,132505580994713),(1112,15570616434),(1116,16711868620),(1122,16712081623),(1135,3383583),(1136,972877585674600471),(1139,7870515857365382719099762832277538),(1141,1288079525166702614),(1143,13557424273),(1144,139102986543292),(1146,3449209),(1148,777474102996887604790609461278),(1149,8892393559568301957176),(1151,11807055750379109621815),(1153,16175014002),(1156,9150296712869919252510),(1158,3383611),(1162,9298140884736309698590),(1164,284755831075917288663650066470),(1165,14765744338),(1168,9298239962829606625341),(1170,9150593986729276547159),(1171,10551947485560669921311),(1172,856729468851143229779579912251),(1177,118761685459079),(1178,1288079525166702606),(1181,11437526296992653131814),(1182,11806479192865622130736),(1186,139104596893867),(1188,8855419025868774957083),(1189,2332717292293651395036583345496090),(1191,86321931223104),(1192,8154325639884241059904),(1195,1121523864993988761),(1197,2398346971950243561486),(1199,4612194978517769224241),(1200,12952387614),(1201,777520038599202472565867233302),(1203,1932106369059192849),(1206,4169401060404111015953),(1208,3579082725447916797974),(1209,37783396492986988307603485),(1210,36574286205931623916429337),(1211,3383643),(1214,2580767),(1215,37783211917454912755327005),(1217,36573585126071831024336951),(1218,1761482),(1220,1135030811692597272),(1222,3383607),(1224,2629943),(1225,1445686270402805782),(1229,3449175),(1232,3383639),(1234,810742502202261534),(1235,9298276029017134923869),(1237,9150593984536427307062),(1239,3416445),(1240,9150593972441799458873),(1246,72846488039973085749190712),(1247,4612095881731566329887),(1249,8043645190834743615543),(1251,74959267578856266007511130),(1252,3416411),(1254,819754099772031030),(1256,12765664863547799822362),(1257,139104395583657),(1260,131953609588783),(1262,1134992872366907451),(1270,132505715417264),(1274,3383667),(1275,3039553),(1277,4612208495362153349176),(1284,136905372663992),(1285,309521584070553912365539541018),(1286,9298275992726473170974),(1287,13651153631026661179442),(1288,68311614263863674535338006),(1290,1116976274834137143),(1291,8154023894309080105016),(1294,15167873163),(1295,14698463374),(1296,15167774859),(1297,8043744286519219970071),(1299,1666466560019808306),(1302,139104597450972),(1305,16174620817),(1306,139104060407989),(1307,11585073225236054728730),(1308,16175169737),(1309,123709756645530),(1310,139104597278893),(1312,14698561690),(1314,124255954870343),(1315,2804242887868810346502),(1316,1589803657770450986),(1317,113643491624268673533354039),(1318,1646734),(1319,1013415479005937692),(1324,117269494144196338226946082),(1331,104576326557677776622018591),(1339,16712081613),(1340,34759975013187610843996191),(1341,1080962878159519856),(1345,1794246),(1346,990463861641951598581708914770),(1347,136905573990569),(1348,6715263390866586460175),(1349,10551947470167238500377),(1350,157786428899416),(1351,111829881506892948957519927),(1353,3394610782212584628246),(1357,2066283061724846407694),(1360,139104395731113),(1362,3689727158897085054986),(1363,3394610777814538117142),(1368,1288061931101593622),(1370,14430126230),(1374,12618550336945597931607),(1375,3579082731499056414746),(1376,35063091961364546388115530),(1378,139103389311181),(1379,16980394189),(1380,8855148803294063091727),(1382,2066283061724846440470),(1383,3247018815222519611406),(1384,3247018808627060531226),(1385,1585329197751697425),(1388,4612208489316584456252),(1390,1302667),(1391,29319845736435871566487583),(1392,14429634643),(1394,1654799),(1397,1288077325875011610),(1400,9187577551825502134482),(1404,13758750865),(1405,136903694557337),(1406,132506319397033),(1407,3514715),(1409,1017926228211253386),(1414,1933451),(1415,136904365760681),(1419,3579078226249758760989),(1420,27808651550416138681237526),(1421,445875056015392774),(1422,1139531116342124698),(1424,131953878057007),(1425,8892393559566422908984),(1427,3039519),(1429,74962293128634769458602077),(1434,299616249518986732073845473305),(1436,16980582641),(1437,1851531),(1438,4021727996733640753158),(1446,1666466567536140370),(1450,131956428505135),(1452,13557424263),(1454,1654985),(1455,16175087821),(1458,12765709898993713274909),(1459,139104395952309),(1461,37783396492990288788676637),(1463,113652309244507547402698829),(1466,9150566947541339070491),(1467,1666456664415027250),(1469,1558357077675171922),(1474,9298140883638609731611),(1490,120960977199243),(1491,864778549897723932),(1494,131951998918686),(1495,9298275991627162722397),(1499,1819479540909793286),(1500,15570755719),(1501,15168250022),(1509,5111707018198229858482824394784815),(1510,5050894460773731803735194545209366),(1513,15100256345),(1524,138554572242991),(1527,139102986518701),(1529,1441220604597854264),(1530,8043618171438351753274),(1531,1441220604597854256),(1532,1121528813534773422),(1534,139102986395821),(1536,139102986281117),(1537,136903694672041),(1539,37783396492986988307562525),(1540,98416425255046),(1542,1017922379652120710),(1546,4612208486566060326968),(1548,1679502),(1549,9187563984943204278331),(1550,7084369463005371957271),(1551,139103389049005),(1553,15168364710),(1554,7896044219949998620695),(1556,614471),(1557,1761485),(1559,1017931725500956806),(1561,1288077325875011598),(1562,9298140900131283918875),(1563,86446239720610822038478870),(1564,111829918476942290041921591),(1566,1072108970797933207916078424086),(1567,213860112490506),(1568,1135039062660710570),(1569,921139219441970303187357958226),(1570,1679558),(1573,1163339),(1574,1116991675178483832),(1579,1761422),(1581,1558366973212639306),(1586,15167774855),(1590,623996741465626866982448988210),(1591,1302663),(1594,131954280759343),(1596,139103388950701),(1600,37783396492990288990240824),(1603,132504708554922),(1607,1544798451580813362),(1608,1769687),(1610,309521584070549423607439925273),(1612,124806650757288),(1613,136904365695145),(1615,9150404784419448447030),(1616,9150548930945954291766),(1618,103367622207080622914215958),(1620,75263934283211826116313222),(1621,3357676757270472679438),(1622,11437499272096421175318),(1623,1121521114201645228),(1630,136355548954671),(1631,94911671369464737698267180),(1643,8855401009271242760281),(1644,7896044216647773003834),(1645,132505849667754),(1647,123617129618052973334986786),(1650,837769598262911122),(1655,1499182),(1657,12987070839973862924305),(1663,1794183),(1666,14697603155),(1667,9150666047630171045977),(1670,1121530462734844057),(1671,981871590654828571),(1675,1135039057291722886),(1677,15839486122),(1679,16980517040),(1687,309521584070576447957808717883),(1691,14698004615),(1692,1117024659654721674),(1696,8855153307995283177584),(1697,68311614263863674467983382),(1698,6752071330963258826783),(1700,8892312527214696603738),(1701,75264524651112766155096154),(1702,1302574),(1706,11807033199947460124720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8420080ad176d 0x15342a4842d078a 0x55e56783cd0916 0x6ee5678d050a91) (w 0x17a408784291481 0xa7411e85530646 0x170410b421f8002 0x140c0c3854b15a6)) (q (w 0x87c1198b590516 0x232c0dd82bb0942 0x1c9c1f983f10142 0x237c36987590cee) (w 0x1514619869b0d3a 0x374143809d01be 0x26448d40dd8302 0x266c244842907e2))) (q (q (w 0x80c3e48ab10d3a 0x214c0c5884111c2 0x61e0a9836d003e 0x28dc3ea83430d45) (w 0x71408781330d62 0x122c21480210a02 0x1a6c36980df159e 0xfcc0ec81931336)) (q (w 0x11d4619869d0cee 0x1402010c8b7050e 0x17942148553009a 0x82026c3f10bce) (w 0x16445f881b0c5a 0x26414384750562 0x8cc5ac828b009a 0x1d6433b83f3043e)))) (q (q (q (w 0x30cc34d869d0da6 0x61c0c083f1050e 0xa72010c09d01ba 0x84026c46b06de) (w 0x28425480928043 0x6140a0409387e2 0xfc404988690132 0x212406f805902a6)) (q (w 0x84439809d06da 0x78419140218ba2 0x8f40e183c50802 0xfcc245854d0bd6) (w 0x1b4c33b899b0e4e 0x1a6c34e88df085a 0xa1c06f8c33159e 0x7640ab40dd8952))) (q (q (w 0x19dc4cd872707e6 0x2a6c34e88df11ea 0x55e14380df1866 0x7c403a89670d95) (w 0xb4203ac11f0246 0x6e00c801b071a 0x47e2c18afd073d 0x1d14091cb170439)) (q (w 0xdb44d588510862 0x23520c3c54502a6 0x2baa0e2c8af0a82 0x6c40b805f00ea) (w 0x37c0ab848300d2 0x12a406a401b850e 0x7142df801b124a 0x15141b6809d030e))))) (q (q (q (q (w 0xdd412587bc8037 0xeec64883e111aa 0x39c077819a80eb 0x22d42fe88b281ab) (w 0xa1403a40e78bca 0xdb400d8c91003e 0xa14437401b8042 0xa1442c401b8036)) (q (w 0x5ec262407586da 0xbf402f87bd1442 0x173446a8d0715d6 0x11ac2df83e1115e) (w 0x37c2a281530002 0x302411a40ef813a 0x18945464027804e 0x350a006c545001a))) (q (q (w 0x22ac3da80150762 0x37c5ba8127102e 0x1d41b780ee802b 0x1d600d802106da) (w 0x6c03a846b0129 0xafc21881228037 0xdb442489ab10a2 0x1d604e854502a6)) (q (w 0x1c4c20c83b10571 0x1a412082d10d96 0x205c45588b301ba 0xa1c06f81530906) (w 0x2a845958c98812b 0x11e4549811710e2 0x25449284a90862 0x54c1b6836f0002)))) (q (q (q (w 0x6c03a80df0a8a 0x16e204ac09d0042 0x9ec20c8681076e 0x45c567850300d2) (w 0x41c218871106ba 0x254433814f098e 0xdb404e807501be 0x6c2a2802102a6)) (q (w 0x10542c982a280eb 0x115c0048c2f0112 0xeec1b68c570552 0xbc412286d88113) (w 0x1ed445a80958bfa 0xbc40e940dd9166 0x2a9c56683850a12 0x3541f180dd024e))) (q (q (w 0x32c0068003130a 0x127c1dd81530112 0x324400f82870446 0x1d400d802106da) (w 0x11bc45384e481bb 0x3be64889ed156a 0x35206ec36f01b9 0x142400683810006)) (q (w 0x22443a80cb0bfa 0x127c00d81530446 0xdb403a8c91003e 0x8406e886710e6) (w 0x1eb4178804881ab 0x32c31087cb02fa 0x219c06a827301de 0x374435880910e6)))))) (q (q (q (q (q (w 0x1d4648849f003e 0x6c2a2802106da 0x10a401b80b080eb 0x217c2848abf0bb6) (w 0x6c23581ef0726 0x21442a289ab00ea 0xdbc1b68021026a 0xec46328c0c806f)) (q (w 0x545758ad100be 0x37c010800d02fa 0x1d4235801b03de 0x5f4636400d86da) (w 0xa0c00684a90576 0x2d7c01280fb0c12 0xdb4481846b03de 0x1d400d854502a6))) (q (q (w 0x3604e803706de 0x5f43d681d70285 0x21240a784c701be 0x274006887310ce) (w 0x1514010815306da 0xdb42bc400d80ea 0x1d4006836f002b 0x23541ba821a801b)) (q (w 0x22ec42c83e110de 0x16fc006802106da 0x2cd43d5401b8002 0x154404e85030316) (w 0x214c42881351922 0xde1b6801f10ba 0x22a423381850fa5 0x230202fc287116a)))) (q (q (q (w 0x154451b8c390c8e 0x1a6c28186d30eb2 0x120c4938a93093e 0x37c02f81270862) (w 0x17945938c3680bf 0x196c68f85fb04fe 0x2a84438855306b6 0x406f805f0b5a)) (q (w 0x3400d8037050e 0xc1ca405f8042 0xdd44b987b70faa 0x22a422188bf1182) (w 0x274111808902b6 0x6c01b815300be 0x2f2a001c021001a 0x8243d6817f0312))) (q (q (w 0x17e433843110ea 0x1a0451c815f16cd 0x27402f81170b5a 0x21cc434815b04f6) (w 0x54c00d80370006 0xe000800d0042 0x6e2df80511175 0x14442940378002)) (q (w 0x19dc141896280bf 0x1a6c34e86090da6 0x2d7c475802501f6 0x240c454844310d2) (w 0x17c235805109ea 0xdb40008003006e 0xe1b7800d0042 0xa7403d8cff0341))))) (q (q (q (q (w 0x3602c80010b7e 0x9f446b402186de 0x10c4202869b1526 0x22e2012c0df124e) (w 0x27403ac3bb188a 0xf84457886f004a 0x42df88bb10b2 0xc1b6802106de)) (q (w 0xf1c20f81bc804b 0x120c5e98a928113 0x56c04e80df0862 0x16fc42c88af10de) (w 0x94010836d0002 0x189c48d402186de 0x2d7453b84770e9a 0x101442f402587e2))) (q (q (w 0xc72058c85310a2 0x22d43018323015e 0x64c11e81c30382 0xa1c1f98a8f0bca) (w 0x1b4c3ac86770162 0x58c61b869b0d3a 0xdb404e8a770f16 0x2be164827702a6)) (q (w 0x21a466c8163020d 0x27453b80af0f16 0x40188553118a 0xdb41b7809b004a) (w 0xc342c0827702a6 0x2a4a010c0030042 0x13d428480410866 0x235c1f088af013a)))) (q (q (q (w 0x42400a885910de 0x11ac02880370b7e 0x84026836d0002 0x86200ac36f0006) (w 0x54010836f06da 0x144c3a940038006 0x1f6446b8431002b 0x11ac08f4021915e)) (q (w 0x14c21c80fa806f 0x4ec520404188d6 0x38458d8a8e809b 0x219c1598874815f) (w 0x21d4679886e8163 0x258206ac8670f22 0x37600187f90b7e 0x1152077c4a9012d))) (q (q (w 0x426004813d07ee 0x39e1438a8f01cd 0x287207ac44d01e9 0x13dc27e842916ee) (w 0x3d607a871707ee 0x3d206ec37101b9 0xdc43f940f59266 0x31606280dc823f)) (q (w 0x43c1f8843904b9 0xa1c4b98a0b0fe2 0x48e3ff87c5068e 0x1db40b185d10769) (w 0x28341b382f1012a 0x1e9401687ff0ffa 0x27425581a6812b 0x9446287f1122a))))))) (q (q (q (q (q (q (w 0xdb40be87a5012a 0x3143f487e101ba 0x48a04ac003005a 0x3743fe83a10aa6) (w 0xd1c28d802d050e 0x1ffc3f480950f8a 0x272091c003018a 0x9446287f1023a)) (q (w 0x2543e2851b0246 0x3143ff802d050e 0x25606e80030fd2 0x3163e182c11169) (w 0xc08f83710129 0xfc402c8140812b 0x47e1f88099023b 0x82a091c1ff0001))) (q (q (w 0x8cc1bf413b8466 0x50e1278000827b 0x20a9c2510001 0x9ac0004087810e) (w 0x5ee2cf800082af 0xc20bec8ef0001 0x2be400040318466 0x66e1198bf8830f)) (q (w 0x30ba0e0c2331819 0x8cc14e41c58466 0x76611981ee83af 0x20f0cc3d0001) (w 0x31e400041ef9936 0x7fe213800083e3 0x242101c5ed0001 0x8cc44e40918466)))) (q (q (q (w 0x85e1198b028417 0x210cc23304f1 0x8cc2bc41cf839e 0x87611985b08437) (w 0xe7a103c2070001 0x8cc290421f8466 0x8a62018000844b 0x130211fc9d30001)) (q (w 0x8cc29442458466 0x28e11980a2849b 0xda006c2330019 0x2d6400040378466) (w 0x602580008467 0x1902025ca0d1871 0x11aa127c587032e 0x1f9a128c553151e))) (q (q (w 0x2541b6800306e2 0x12ac648803a812b 0x61408e4261893e 0xa2c1df8a1f0106) (w 0x47604a83f10132 0x1164132c55b0175 0x2a844d2870506b2 0x37404a8003022e)) (q (w 0x25cc08e87f084cf 0x99c3ff81850f8a 0xc3fe87e9012a 0x2540bc8003005a) (w 0x96404a80dd0136 0xe1b68003012a 0x6a204ac72f0141 0xed460a40dd8462))))) (q (q (q (q (w 0x15208ec7ff067e 0x25431241798106 0x27743a589830dca 0xc1204ac2eb0fbe) (w 0xc5758c330302 0x8c60b487d8830b 0x61600181850fd5 0x9662af85590bc9)) (q (w 0xba4133c1750f59 0x640c980d684d7 0x35e61983f315d6 0xa2a0c9c20f0aa1) (w 0x9b61f88cff0a5a 0x16fc137c9bf115d 0x1ef4174843a84e3 0x49444d4273851a))) (q (q (w 0x9de174835484eb 0x7760ee890d0429 0x85643e840510f5 0x9e6493897d0779) (w 0x16741f185a70cfd 0x37c10a427b8b4a 0x18746a5427d8fd6 0x1ed424986410c86)) (q (w 0x9e43da849303ca 0x37c05484ff05c2 0x34c18b40a9850e 0xb1c01d87ad19b2) (w 0x34c1f441e590d2 0x3143e1871505d2 0x1f7c5c2894a818b 0x10c4062816900b6)))) (q (q (q (w 0xc44488c1116a 0x12ac388427f850e 0x5a43d78c1d0503 0xfec61f42858f9a) (w 0x152c12c819911ce 0x1d6c36e877909d2 0x24340958aff0e5e 0xc7414786d70daa)) (q (w 0xa1419f827b03ee 0x4ae21880150a12 0x19520ccc27f10e9 0x9663f5887b01be) (w 0x13fa13fc3370175 0xe1a147c2e901a6 0x37c23342918a32 0xec6a68184852f))) (q (q (w 0x61616383f1130a 0x11ea14ecd4d0fd5 0x35343fe87f30952 0x11ec3f942a38076) (w 0xac6648849f1a9a 0xc163800f0545 0xc00782c70562 0x42a158c15b0547)) (q (w 0x163a085c3f10466 0x14e40bf890902c6 0x2072159c7fd0076 0xacc3ff804b13ee) (w 0xec08587f10862 0x1f12025c7fd058e 0x12c08f8d0f07a6 0x1ff42cc87e90fd6)))))) (q (q (q (q (q (w 0xac41518003001e 0x264145404b858e 0x12e6a6804a8217 0x472151c4d91949) (w 0x26f401d411d941a 0x13543ff85ad0446 0xb1c3fe85990182 0xc00787eb0fd2)) (q (w 0x52c1af89a48563 0x3d2159c117047e 0x127c1b389f50a06 0xcfc26a86dd182a) (w 0x1ffc506811d103a 0xb1c3fe85990566 0x3d63f982870fd6 0x13543ff85ad1379))) (q (q (w 0x13ec07d411d8952 0x7dc16b8cdb02c2 0x243449d831d037e 0x32c0878d0f131a) (w 0x1d2c0a4837d0dba 0xec07a87c5067a 0xb1c3fe8599023a 0x32e3f982870fd6)) (q (w 0x45c29c823f089d 0x12f420381dc81eb 0x27ec60a86dd08c6 0x283440e833f09aa) (w 0x5fc3d280f50ffe 0x3d614387fd0b86 0x1ae411381a3197d 0x24ec00e80630d66)))) (q (q (q (w 0x46408a898d121a 0x1d2c0a4837d0dba 0x1ff407a87c5067a 0x1fac06582870fc2) (w 0xb1c3fe85990fd2 0x35340258003001e 0x22d406982a2803b 0x108c4a8404b9312)) (q (w 0x307444084b116ce 0x45c32282c70f5e 0x32e590801c80c7 0x34e0018c750039) (w 0xeec20c807f1a71 0xc0078bad01c6 0x291203fc01d0b7e 0x121c1288a4b037e))) (q (q (w 0x26844fa88f51276 0x3d636e86e1131a 0x1ba40de82391231 0xb941c5833914b2) (w 0xbac143843101ea 0x4560bc873081eb 0x341c07a88af0212 0x38c45d807f0076)) (q (w 0xb1c2df881f1186 0xc007801d175a 0x7465e80d30196 0x5240ba81fc80ff) (w 0xbac163816f0fb2 0xb1c0ad803b0b7e 0xc007801d175a 0x32f4069807f0196))))) (q (q (q (q (w 0xfc422a407f803a 0x19f40d2893c8197 0x34e19f86e70d9a 0x45c2598b671101) (w 0x1b344fa80c68233 0xd041a287330e4e 0x21ec2fe8ad90072 0x203411185d11112)) (q (w 0x462063c28710fe 0x22c43d81a70a06 0x4660608003101a 0x4761f8812f0e9d) (w 0x11b45b5887b0f9a 0x31c01d81191112 0x74163887d0182 0x1fac443886100fe))) (q (q (w 0x18a063c003001e 0xb1c0ba84b30d2e 0x202031c545110e 0x56c39283f10e9a) (w 0x301c4ba84f08103 0x22242fe808110f6 0x31c0ad803b00c6 0x218444387eb050e)) (q (w 0x1fc001800f058e 0x22c28e886680c7 0x31e00181d90446 0x140c28480bf10cd) (w 0x31c43a85fd0eda 0x21cc1618869029e 0x9fc18e40bf8006 0x24ec2f2823d0bf6)))) (q (q (q (w 0x1b744c6890d13ea 0x24a2063c28711fe 0x1d743738aff01e2 0x22cc2188a8f0ebe) (w 0x31c111808b0076 0x2fc03181d90aa6 0x466163801d00fe 0xc00782b10fe5)) (q (w 0x17a407b8ae08293 0x10bc36e89f515ba 0x3dc02187a281ef 0xf424f855309aa) (w 0xa1c1638c910776 0x47445a403d85d6 0x233c017809501ea 0xb1c01d88c11056))) (q (q (w 0x12143af8a0e8087 0x10c26a84ff01a6 0xb1c175803d0076 0xf600e8149050e) (w 0x20e401c82371491 0x32442e8849f1166 0x4bc2b34043867e 0x103c0ed813a812b)) (q (w 0x2a0c12e856919b6 0x2540bc828b138e 0x1641f881d716ba 0x13c057409589ce) (w 0x1b7406c875f121a 0xa1c5f984ff01a6 0x16a443c404f867e 0x1ba4056867514b2)))))))) (q (q (q (q (q (q (q (w 0x152a056c73b0e7a 0x1de45fb80af8426 0x1d744fa86e70e5e 0x2b40de80e70ebe) (w 0x129c02782e705c6 0x22cc4d381a70942 0x2374021803b012a 0xf441388cb117e)) (q (w 0x2fc14381190292 0x74031807f058e 0x10e0bb8090807b 0x10c43a820904cd) (w 0x20401d88670862 0x3c16387e902b6 0x1fc01e801d0006 0x7642a980c6812b))) (q (q (w 0x16c5c2837c815b 0x12e17580030096 0x17f419f8a17028d 0x56c040803b0096) (w 0xb1c1758095015a 0xf4031807f003a 0xa3c00a802a8097 0xec45988dd0862)) (q (w 0xa1c0ad80810086 0xf402588730ffa 0xc00782c700c6 0xb4200ec07f003a) (w 0xb2015c0e10386 0x74001800f1a9a 0x41409f820a807b 0x87a025c46b0486)))) (q (q (q (w 0xa6c1d281b30b22 0x75c116882308a6 0x12c23585bf01c6 0x18e001800f005a) (w 0x7401e846b03b2 0x18c6a6403d858e 0x3c00e802d058e 0xa6c11040638006)) (q (w 0x160c22880310366 0x11ac0298041074e 0xc007802d1a9a 0xc405a8ce48083) (w 0x17ec2bd885b08be 0x12a423585950c6a 0xa0c39b8ba680a7 0xedc0e0407f8c12))) (q (q (w 0x1fc04ac0fb18de 0x19f447a80530d2e 0x142401c87330e56 0x222443d84a916be) (w 0xec235886110fa 0x3c0168d4d0096 0x14a03fc0410006 0x2c4284872b11ea)) (q (w 0xec434887510ce 0x3c0168d4d0096 0xa6a029c0410006 0xc442d81b30892) (w 0x292c319857b0bf6 0x12c01d84a905d6 0xb1c001800f005a 0x2b600e846b0c12))))) (q (q (q (q (w 0x1b341c582390595 0xa0c05687730dce 0xb46a6846b0c12 0xbac001801d001e) (w 0x2565af8094815b 0xb1c6a6846b015a 0xc00e800f005a 0xc7411e82ca815b)) (q (w 0x1b74141898d121a 0x25419f881d0c12 0xbac02980ad1182 0xb46a6846b00fe) (w 0x740318003001e 0x6ba029c03d058e 0x31bc56e885b0892 0x1fe19f8c150bf6))) (q (q (w 0x1c9c3bc80af0711 0x7e406e40ad8dba 0x2434015831d063e 0x129c01c40af931a) (w 0xb8c0578727015a 0x1824141807f05ce 0x237419f809508b6 0x221c41388cb117e)) (q (w 0x14c45989a710e6 0xec23580630082 0xb401e8d4d0096 0xb1c00e8003001e) (w 0xf41228050807b 0xc007802d1a9a 0x15ec458401d803a 0x14bc153403d837e)))) (q (q (q (w 0x53401d83270f9a 0x186c0018861058e 0xe8c3d74041803a 0x137c566803b019e) (w 0x741638041060a 0x1060018861050e 0x1d3401d808d0f5d 0x127c56388b90926)) (q (w 0x220402082e10022 0xb1c00181ef03e2 0x1a840c24041803a 0x43c58e40538ebe) (w 0xec19384df0f9a 0x14c2f481510852 0x2184143801d058e 0x1eba031c5530006))) (q (q (w 0x2b3401d80cf066a 0xb1c031830509be 0xc4308287003a 0xea43a6864080c7) (w 0x14c2f281510bf6 0xc4308287003a 0x15a42fa40538aa6 0x134434f89570c32)) (q (w 0x22e40c381d080ff 0x2a2c46f872704c2 0x21ec163807f0f5e 0x256032803a80ff) (w 0xb84029887b00fe 0xa1c020855300c6 0x7409e88610fd6 0x97a020c2c70006)))))) (q (q (q (q (q (w 0x124c375405387e2 0xf74204831280c7 0x14c031874d00ff 0x2b1409e81f103de) (w 0x2c61638003003a 0x7405acac71171 0x1a0453c8818817f 0x34e5638062818f)) (q (w 0x2343d640dd803a 0x23601d800319b2 0x22ac40b81df0179 0xcec09387590dba) (w 0xa4426f86c7131a 0x3740468287195a 0x37c0fd80c7054a 0x18ac16380bf0076))) (q (q (w 0x7c400e81ef0c8a 0x58c2558422818f 0x2d4031803b0f4a 0x1fa44d287f1158e) (w 0x7bc02080b1018e 0xc00e813d03e2 0x1d3400840b1858e 0x7bc562801d00a6)) (q (w 0xc00e813d03e2 0x10c410240c7858e 0x39e340881904be 0x127c4e184830119) (w 0x37c073801101ba 0xb1c00180bf0076 0xb840f8801d03de 0x269406987a4817f)))) (q (q (q (w 0xb8417480c7017e 0x4f40f781f10162 0x1041638003003a 0xebc088800a8163) (w 0x71a005c01d0006 0x2fbc0d08c990782 0x81c51a814107a2 0x2c2d9852b07da)) (q (w 0xb1c001801d027a 0x48c68d40bf8aa6 0x7403180530b6a 0x161c2da83aa818f) (w 0x1d3403f831300a6 0x2c405f83a9018e 0xb1c001801d027a 0x2a1c30c806080a7))) (q (q (w 0xea402981c70e9a 0x7409e80b1017e 0x2bc2029c2c70006 0xebc30b83dd07b6) (w 0xb6c51a407f8c36 0x7403fc07f0b66 0x28f42388af0818f 0xebc30b80fb0c32)) (q (w 0x74069c1230e06 0x3d61dd81c681cf 0x39c64c40f7803a 0x105a063c0c701ee) (w 0xcdc034865b0b26 0xa9a073c29108ea 0x10c403184b70a7a 0x186c01d8867011a))))) (q (q (q (q (w 0x1f4c26182a681ef 0x18fc24f85870906 0x2ac07382e10022 0x37c30d80f7050e) (w 0x2c402980c70076 0xc00e813d0082 0x316c60040f7858e 0x29643380a50862)) (q (w 0x2941438a2701cd 0x154c0f087210ebe 0x16841f1803b01be 0x2c406381230b6a) (w 0xc09e804100a6 0x11942f140e7858e 0x266c3ad8c4303d6 0x1a9c218871d0ec2))) (q (q (w 0x20244358867014a 0x190a052c20d0c8a 0x6e2087c493049e 0x1c0c08789c30862) (w 0xb8417382e3014a 0x48c2d083e301ce 0x37c2a9862b0b6a 0x2c402980c70076)) (q (w 0xc00e813d0082 0xfac57240a5858e 0x10c4188810f0492 0xec00e8867011a) (w 0x1d6405e408d858e 0x22ac40b833b0672 0x32b409682910d8e 0x1914315808d050e)))) (q (q (q (w 0xb1c063803b01be 0x740e383b103aa 0xae41438c8e817b 0x190c2fd849f011a) (w 0xec405e82e10c7e 0x29464c8589038e 0x4f4063803b01ee 0x1041638003003a)) (q (w 0x23602980b10aa6 0x1fc07a80d31931 0x18c2d9865a80ff 0x2bea052c61b06be) (w 0x168205ec1c7157a 0xd8419080c796f6 0x2f464c85b50246 0x23e437b87a5014a))) (q (q (w 0x1d7433e871315fe 0xec12884310ebe 0x1fa43f8828700fe 0x1040588053011a) (w 0xb1c001801d027a 0x1540a985768083 0xa2c0da8587076e 0x7409e83f10466)) (q (w 0x162a029c003058e 0x740f781f101ba 0x21f422182770f6e 0x1fe43482870006) (w 0x9dc3db83350039 0xa1c001887d0886 0x1fc2a9809510d2 0x1fcc14380531152))))))) (q (q (q (q (q (q (w 0xc09e804110d2 0x10600e8b39058e 0x892029c00318e9 0x14ac1f6865f174a) (w 0x154c005407f8b66 0x2e00e8003029a 0x4242df80e30229 0x1046a6807f0016)) (q (w 0x15c40f481368017 0x108a03fc5890ae6 0x1ef466b81fd05d2 0x21bc53d88af00c6) (w 0xbdc2d9807f0b7e 0xb1c01d8053003a 0x161c0cb8944811b 0x135c018859d0816))) (q (q (w 0x6dc0d885b501d6 0x353416380b5011a 0x236005801d0082 0x38c62b81670551) (w 0x4ea04acd4d0b7e 0x124c2d98703161a 0x1f640528c9915f6 0x2bfc37b82c50f7a)) (q (w 0x10c4547875d0e26 0x154c2df886f115e 0x746a680950076 0xb1c020800b011a) (w 0x13a40948820814b 0x3004281854b13a2 0x1cbc01582c50fb2 0x1d7c3ae86cd15fe)))) (q (q (q (w 0xc544578431151e 0x2942df881f10de 0x2342a980950076 0x1046a682c70016) (w 0x2ce40208d4d16aa 0x2eec15b400b803a 0x161c0af402b8eca 0x186c1ee863d0083)) (q (w 0xae107807f0056 0xbdc51a81ef0ac5 0xac2d985350b46 0x3ac02080308057) (w 0xc601581b103e2 0xf7451a85b3041d 0x2fc09783628083 0x64c3928a3b11e2))) (q (q (w 0x10416380310006 0x1fe00e800b0a46 0x148c03f83f117dd 0x18c098407f8016) (w 0x10429a815f041e 0x8c0af408d9932 0x25600e800b0326 0x29600e84c90015)) (q (w 0x71c1d884b50aa1 0x1d743898003027a 0x19642fd803b0882 0x1fc04a85350b66) (w 0xb1c00580310aa6 0x23c41b1816f003a 0x23404a85350366 0xc163801d0062))))) (q (q (q (q (w 0x2fba018c0a50016 0xc404a853507d6 0x94136800b8016 0x1fa2018c00b003a) (w 0x4ec2d0407f82ca 0xe22046c05907e2 0x4cc2a5805b0b9e 0x237c02686dd0e4e)) (q (w 0xc430807f0fd2 0x15a4269407f90d2 0x8cc0a1828b143e 0x16f41f8874d0b42) (w 0x23400e800b0062 0x2c012800b0b7a 0x50c20b4031803a 0x25601883ed0b42))) (q (q (w 0x254052c49709d5 0xc4052808d0062 0x40441483888063 0x129c250841d0b9e) (w 0x14240ef81a70a96 0x25dc3738727011b 0x142421884e90e42 0x21bc434887510ce)) (q (w 0xc404886b10c2 0x9f444440958016 0x22d461a88a4814b 0x1f8404640b18ffe) (w 0x35a046c7f90fe2 0x2d657583e104c6 0xb9c05a808d0fe5 0x1b742ef8bf317ee)))) (q (q (q (w 0x19ec39786770eb6 0xc7436b86d5121a 0xc05280b1067e 0xec04a82870016) (w 0x4ac43d408d858e 0x5ac07e40b190fa 0x17242e782690c9e 0x1cbc36e877917ee)) (q (w 0xcfc18e86d7121a 0x2340cc80e30162 0x7dc2b18d17054a 0xc62081ef039e) (w 0x254143800b003a 0x23601882c70076 0x1963ff80651169 0x7d421a895f00cd))) (q (q (w 0x1ccc3af83830bd2 0x65417182e70e2a 0x1fc440b8a230522 0xb1c01d88af1156) (w 0x145a033c33f050e 0x142412887f912be 0xb1c01d806704f2 0x2c619f8553050e)) (q (w 0x2c43f982791151 0xb1c01d80a500ca 0x3534058c553050e 0x2c001808d016b) (w 0xb1c01d83e3012a 0x30ca05fc2030062 0x1c9c35089a10e5a 0x2a9420e854b0e66)))))) (q (q (q (q (q (w 0x34e06f8391024a 0x12840698d4d0fd1 0x21ac40481a7094e 0x21d4434850910de) (w 0xec43384310016 0x254163801d1172 0xb1c00e88b90076 0x22e405f859b016a)) (q (w 0x16f4018801d0006 0x10c407f40b58016 0x2fe3ff88b501be 0x5c2062c0c51181) (w 0x7cc4b8815900da 0xd2c0b481a90fd2 0x1a843d6838900b6 0xb8c17482e70dce))) (q (q (w 0x10944b682690e66 0x219c3c8850901aa 0x2184437886910ea 0xb1c001880910d6) (w 0xe0c383406d803a 0x22d43f8881707ca 0x1fca06ac8af1156 0x92206bc00303ce)) (q (w 0x1a406a83b10862 0x135c20b82a5188a 0x2940f781ff011a 0xc615803b0162) (w 0xfac1fc801d058e 0x2d40c380d700da 0x1552046c00b0062 0x22a440b80670706)))) (q (q (q (w 0xec45788ab116a 0x35340464067858e 0x22bc4df87f8811b 0x2d62df888311ae) (w 0x2c06ac0031642 0xb9c05780ac81af 0x128402784a705c6 0x142419f8287034e)) (q (w 0x315c0418d40809f 0x235c457804f0076 0x207c461888301c6 0x2d5406b8b210b7e) (w 0x20e00582c70006 0x18e2046c031011a 0x7942498a0915f6 0x231453b80310016))) (q (q (w 0x306a057c01d011a 0x6f403280a9076a 0xc05286b50de2 0x29dc2e180310016) (w 0x23400e88c50076 0x35340578287058e 0x35e2848c1a8153 0x282457d830b1029)) (q (w 0x31444440dd8926 0x30742848280818b 0x39e43e887b0f5e 0x1edc3dc87a7009d) (w 0x314073828f0f6a 0x2bc01d828701ba 0xb1c00188c514ee 0x7404680310016))))) (q (q (q (q (w 0x4cc3e640318152 0xa74143804d002e 0x203443f887d1112 0x6b4005800310c2) (w 0x16401883f10466 0x13e005807e802f 0x37c09980ab0fbd 0x257a026c7ff009a)) (q (w 0x1360268879067e 0x37c32781950f05 0x22dc46087f3067e 0x5c0278287009a) (w 0xa2c01d807b0a06 0x169c45c8d4d035a 0xfc42d0857d0466 0x2c00e82c700b2))) (q (q (w 0x7200bc0310246 0x54142404d80ea 0x13401d80a50862 0x222443d82870a12) (w 0xb1c001886110fa 0x34a027c0170016 0x25425384a107c6 0x1fa401d8431034e)) (q (w 0x14240c38d4d1172 0x21a443a886700da 0xb1c404886b10de 0x1fe00b800b003a) (w 0x1ba41c884a701f1 0x6f4093848301be 0x22d403287ff0862 0x19a032c287119e)))) (q (q (q (w 0xa1c13c829105c6 0x19e19f82c70076 0x1fc41da843104f5 0x48c032833f00ce) (w 0x2c4163803b0062 0x5c026807f009e 0x1fca032c0030016 0x2c03288c100ce)) (q (w 0x13403f804f002e 0x3404140179a9a 0xc400e822b002e 0x57409e8232801b) (w 0xfc404c84fd0516 0x25fc3e540178006 0x1eb4686817f0bf6 0x218400e82e105d2))) (q (q (w 0x48424c40318006 0x237c4d08155091a 0xe2c00c806b0dba 0x5cc33184af016e) (w 0x5fc3c887ad04d2 0x37c01883490306 0xc430886b1012 0x219c218800b10ea)) (q (w 0x34264803b002e 0x2cf200cc2c7003a 0x193c06c80e10236 0x26bc16689d109d2) (w 0x1b7436f898d12ee 0x2182018c431070e 0x1eb2026c00304d6 0xec401a83d7095e))))))))) (q (q (q (q (q (q (q (w 0x291c552879102ea 0x17142e381770836 0x193c08d83e307fe 0x25dc4d789d109d2) (w 0x1b7c37186010512 0xe1c60a80310dba 0x16c5fa87cb009a 0x643f4816f010e)) (q (w 0x21bc43a88670862 0xc404886b10c2 0x5c264803b0016 0x66163801d001a) (w 0x1434287808905e5 0x10c424183050422 0x222443d87eb04b2 0xec005800310fe))) (q (q (w 0x7400680170992 0x1e8a018c287058e 0x2fc04783e302fa 0x233c46b88b50ffe) (w 0xec005862b1056 0x7400680170992 0xd600c8031058e 0xa5c3da817f0fa5)) (q (w 0x543e2404d84f2 0x1fc43d2843102fe 0xc401a828f009a 0x3400b84c90076) (w 0x6414382c7003a 0xc659080199a9a 0x5c00580030169 0xc400c82c7001a)))) (q (q (q (w 0x5bc2df8020806b 0x640188287006a 0x5c264803b0016 0x26c163801d001a) (w 0x3ea005c00d003a 0x1b440581870732 0xc0c13681cf03fe 0x11ac00e878d058e)) (q (w 0x3643785bf0016 0xe642a1817b01f5 0x7fc68b8027020a 0x1e3413681cd039e) (w 0xc0c029801788d6 0x66163800b003a 0x5c00c827117d1 0x11ac181826d001a))) (q (q (w 0x2c01682c7003a 0xa0c00a8230801b 0x9cc11688230852 0x16fc46b88af01c6) (w 0x12c5aa8b2118ea 0xc0c001826d002e 0x2c163801d08d6 0x9b4028400d801a)) (q (w 0x742358303001a 0x3ea006c00b058e 0x260048399042e 0x345af87f70321) (w 0x2e00e800b08d6 0x1f9a006c38f1101 0xc007800b19de 0x2fdc42f40159a9a))))) (q (q (q (q (w 0x1ccc3e486e70a5e 0x1e3c1878269097e 0x140c02a806907ce 0x21641f882330516) (w 0xf7411482aa8033 0x15ac129401d8616 0x273409181f102ae 0x190431e8a87003a)) (q (w 0x61c52680fb0c32 0xf744e640218fce 0x7bc3c681f10986 0x300405e89cc804f) (w 0x1c7428188e11336 0x21245338adf031a 0xec42884310fce 0x312c005801f1922))) (q (q (w 0x84023878f084a 0x214c09a803b0862 0x64648885110b2 0xc42588490fce) (w 0x860058015003e 0x2a12008c01d0021 0x9c3ac80850aa6 0x1a6c25384a107fa)) (q (w 0x149c3b38cab008e 0x8403483e7126a 0x215431586450022 0xec218813510a6) (w 0x6400f8c9110a2 0xc42588490fce 0x2fda008c00b002a 0xcfc284895f01b6)))) (q (q (q (w 0x64428801110be 0x212442c88530fce 0x33bc00580031096 0xc0c00b40119a9a) (w 0x4667780150022 0xada00acd4d0fcd 0x1f9c007801f0046 0x5e00580110006)) (q (w 0x217c25185130db5 0x144428801f002e 0x212c3f3811f001e 0x14dc3e488490006) (w 0x2c008815b013a 0x52008ccef1a9a 0x1c0004015801e 0x212c0088015003e))) (q (q (w 0x33bc00588490006 0x1ffc48a8d2e8003 0x4601682230ba2 0x16fc3fc824d03b1) (w 0xc0078001005a 0x1fc428180a6802b 0x1ffc19f8097048e 0x304008809d002a)) (q (w 0xb42df87f90fe6 0x1ff43f487e10fd6 0x46001800f0002 0xb4005853f0fcd) (w 0x242200bc003001e 0x1ffc184853100ae 0x2743f88431002e 0x16fc3fc815b0102)))))) (q (q (q (q (q (w 0x1ff43f487eb005a 0x5e001800f0002 0x91c2c180331229 0x3043ff8bb9067e) (w 0x5c3f980150022 0x401685bf0ff2 0x1f9c3f587e90ffa 0x3e001800f0016)) (q (w 0x2164008c5bf0001 0x2c8400040158016 0x6600182bc802f 0x5400ec37b001d) (w 0x217c2818d2e8043 0x5e41f8808b0516 0x3c42480031096 0x9e005885d0182))) (q (q (w 0xcdc2f189f70eed 0x52c2a985fb1466 0x1f240ec8a2d0146 0x10c4285885f0a06) (w 0x9c4288097034e 0x400f8c91013a 0x30440280031096 0x1cca013c00b10ba)) (q (w 0xe412b82370166 0x214442f833f1072 0x9c235824503b2 0x2124001884b0002) (w 0x2c42e80c110aa 0x74010800b10a6 0x217c65084d48043 0x216402181750ca6)))) (q (q (q (w 0x212c00780010b7e 0x840ad88490006 0x91402f40278016 0x1514000800b004e) (w 0x217200ec01d0042 0x3c005801d06f6 0x4001813c801f 0xa2c5ae81b4803b)) (q (w 0x6400e402187e2 0x9e183810e8033 0xa343de80d10e89 0x674157851e8063) (w 0x9c38185b303ee 0xf842188031031e 0x5c00887f9115e 0x8403a809d0032))) (q (q (w 0x7407680010006 0x16fc2344027801e 0x74076800100b2 0x9bc46b4031801e) (w 0xc401380010022 0x45d680170032 0x22e40cf8822802f 0x2426b83eb07ea)) (q (w 0x914587878d1022 0x3b4000801708d6 0xb7a004c00f003a 0x29ec0e48c031952) (w 0xfd45f7802b195e 0x4407987310542 0x74076815f0082 0x46004800f0046))))) (q (q (q (q (w 0x7407683f10215 0x4406a4017801e 0x14400480170002 0x92004c009002e) (w 0x4600780091672 0x21a46128cd9020d 0xb5410a4017813a 0x170c16c40199112)) (q (w 0x3c462809d0047 0x5140348a4c804f 0x9546a4830112b6 0x151c3cc85dd0456) (w 0x351419f87b501a2 0x29dc00b8019004e 0x231404e85810aca 0x7400480011672))) (q (q (w 0x8740088003001e 0x46004800f0002 0x1ffc60d80250769 0x1fa401687eb1672) (w 0x2400780030022 0x4404d800e8023 0xdec00a40098012 0x7c00340118012)) (q (w 0x214200ac00b001e 0x217c10e80d7004a 0x212c0078001002a 0x214c00588490006) (w 0x22000c0110016 0x42000c00106f6 0x600780010136 0x1eba001c1891211)))) (q (q (q (w 0x2222004c87b194a 0x2e443887d0896 0x2007c3190001 0xd4c00040118526) (w 0x5e1008000802b 0x200cc4730001 0xdcc000401d8272 0xae35d8000804f)) (q (w 0x2018c3770001 0xcbc0004033865a 0xe61b58000806b 0x2020c70b0001) (w 0x20c4000404397fa 0x12e4078000808f 0x2026cc1f0001 0xa64000404f8d5e))) (q (q (w 0x15e417800080a7 0x201fc03f0001 0x3c0244001853e 0x212c3be887a801f) (w 0x217c02287c88093 0x8e4167404590ba 0x16e06782e9016e 0x315c61180290389)) (q (w 0x2440018b228053 0x88c3f789bd0fe6 0x16b401c87eb0056 0x45c05c86570f66) (w 0x34dc01040038072 0xac0018bac8043 0x427985a08007 0x29ec00b80430b6a))))))) (q (q (q (q (q (q (w 0x124c0318afb007e 0x31d4015400180f6 0x2ce402fc039007f 0x61d4800080c7) (w 0x10c2da8503018d 0x1bac57d8a7b002e 0x22bc21881eb093e 0x16fc02d87bd0002)) (q (w 0x1a744e486771336 0x37c0158c330d36 0xb8432640018076 0x8ec33187bd021e) (w 0x1a42df8c190482 0xec59c80630002 0x6001802b00ea 0x401c824b01d1))) (q (q (w 0x1f464883bb02b6 0x4001802b0446 0x18e0c480908087 0x12c425487af10fa) (w 0x1f32032c8870056 0x1245198a39001a 0x324037869d0f26 0x21ec2188065159e)) (q (w 0x17c08b85ad0116 0x37c00080390056 0x3600180430076 0xc000807d0055) (w 0x30a43914049801a 0x3c421887dd0492 0x237c36e88ff1166 0x26446aa405f9866)))) (q (q (q (w 0x2854120823b059e 0x5430f80ba80cb 0x28cc51c8c4d01f6 0x562d687a11832) (w 0x54175899311fd 0x17c034806f0482 0x3402481170116 0x4021803b01be)) (q (w 0x2762000c02b0006 0x400f802b000e 0x1e2df802a8007 0x2b3c19b82651355) (w 0xec01c884b12b6 0x11c32f400d9922 0x214c4d581a70a06 0x18c00ac03b100a))) (q (q (w 0x10c412a800d11c2 0x16b404588511a3e 0xe4015800710b2 0x324401d80030fce) (w 0x52006c001003e 0x21642d68a39056e 0x1a40108851000e 0x7c0018c91001a)) (q (w 0x2fa401540018002 0x106c03c82188007 0x68400e83bf1242 0x164136807b0196) (w 0x9d42a5400787e2 0x1424250839109d2 0x340bf88ba801b 0x2d9412487d9078e))))) (q (q (q (q (w 0x1c457843103d6 0x1b74393805b0f7a 0x237c4e486771336 0x37c619869b0d3a) (w 0x220c11780750076 0xc01585bf1186 0x287c1df81a0800f 0x5602c826d00f6)) (q (w 0xd2c24689a10159 0x129c250866d0766 0x19340d382e705c6 0x5b445d86f90a12) (w 0x25240908183021a 0x230c015807300e2 0x22bc21880df103e 0x14240c488ba803b))) (q (q (w 0x22bc218801d0722 0x315c01d80df002a 0x220c56486630f7a 0xac2df82410476) (w 0x400380690006 0x188400740038072 0x230446e82e9019e 0x233c0e98889116a)) (q (w 0x1f02003c49f1056 0x33c35b809f1902 0x6ac0748a15052a 0x231424f8007188a) (w 0x17440ad83bb1922 0x1e00080030056 0x127c0cd8b4d0661 0x190a007c43103d6)))) (q (q (q (w 0xa5417089c30926 0x29dc012800f10f6 0x1d6406f802b0b02 0x30cc34e899b0d36) (w 0xbc08188dc801f 0x2c3e640159112 0x129c25080ac8017 0x232c0dd8baf069a)) (q (w 0xbac4d882ed104e 0x1dc00a800b052a 0xac1f8808116ba 0x237c393869d01be) (w 0x2e01d800f1866 0x3443e89b10529 0x24942188249078e 0x237c39389c9002a))) (q (q (w 0x32434d87590bbe 0xec619869d01be 0x23741758294801b 0x253c2ec40159112) (w 0x2643d88870012 0x22cc0bf843104b5 0x2414a82eb142a 0x2c0068545002a)) (q (w 0x1a744e4899b001e 0xec06f8c330d36 0x4001802b000e 0x2611580dc800f) (w 0x243da400b81ce 0x19ac06181a68013 0x1edc3c387a70a12 0x13c2a98bcc801b)))))) (q (q (q (q (q (w 0x10c400680dd0926 0x8c00586630012 0x26c2c08a77004a 0x2372004c03b01be) (w 0x221a005c88900ba 0x203443d887d01de 0x3e02e88b2801b 0x10641f183b11631)) (q (w 0x269a00ac069082e 0x3c218801500ba 0x2e06f800b001a 0x1e4c2188723149d) (w 0xc943c4400d90f6 0x1940c4817f0f32 0x2c20b83e3001a 0xec06f80090302))) (q (q (w 0x1bc120823b01ca 0xc015800700d2 0x78c31740038002 0xe01c8002800f) (w 0x260018bad0055 0x337c2ae874316dd 0x18bc156835103c6 0x23d4123876d0c92)) (q (w 0x1ca4395851b135e 0x1dc25480a10f8a 0x1fbc3f98a0d0ffa 0x1744040802516ba) (w 0x1ffc3fa87e107e2 0x242e180030002 0x1ff43d9876c8017 0x1fcc1da849f141a)))) (q (q (q (w 0x56c64888c50072 0x2c00480030002 0x2b041f18c86801b 0x3742a985fb002e) (w 0x66c19887a5001f 0x1ff424f826114ee 0x1fcc1da80ef034e 0x43ff87e10056)) (q (w 0x343f784310012 0x56001800b0fe2 0x23ec2d3834d13f5 0x62c3fe87eb0f66) (w 0x25d43d2817f0f8a 0x5404d8a0d0ffa 0x2c3f8800d0fde 0xc00087ff0012))) (q (q (w 0xbfa004c0570007 0xd3c47a8595000e 0x1cac28d834d06a2 0x2843e4804501a2) (w 0x327c4d580770126 0xfc40128b5d10ba 0xec42f8855100a 0x1e429801f1922)) (q (w 0x66c198800f0f55 0x69c42e826114ee 0x214428480ef0862 0x20140158853000e) (w 0x7c648803b10be 0x1d9c0c48a88800f 0x325408984310f56 0x21743e488510a06))))) (q (q (q (q (w 0x26c29b80810aa2 0xec42f802b000e 0x1f9c004801f1922 0xc401380010006) (w 0xb3c01e86348003 0x1c544d086cd0ed2 0x11ac6a183b10936 0x72c0e040038956)) (q (w 0x1343a883b71776 0xac23587e50c12 0xc6a003c001004e 0x13400c8365077e) (w 0x11ac003804b1676 0x86c01540078002 0x9b2004c001004e 0x2e000800708d6))) (q (q (w 0x4c14a86e50d81 0x207c14688af05d2 0x16fc00d87bd1186 0xb4028803f13b2) (w 0x2400581630056 0xaa006c001004e 0x360068001043a 0x15441db867900a1)) (q (w 0xc4818a1110fa 0x12c42df888308d6 0x1a5c01580090076 0x212c067800d110e) (w 0x1fac3d78001004e 0x10463281ae8007 0x423583f100aa 0x1824030400f80b2)))) (q (q (q (w 0x9c01580190382 0x7b41b240138002 0x208c2fc80cd0022 0x160098005077e) (w 0x3c59d804f16be 0x16fc117800908d6 0x9c00680070056 0x401680010006)) (q (w 0x1822001c0390062 0x3ea003c533006a 0x1c0158439006e 0x9c005800108d6) (w 0x345c1f78610800f 0x90c0298afb01f6 0x11ac00184d10c1a 0x92402b40038002))) (q (q (w 0x1a41d882350852 0x168c20b84150066 0x1e342b080fb081a 0xb4c27180030076) (w 0x4016846b0606 0xac03e803e8007 0x9c000802d0006 0x2d7c59d80048007)) (w 0xac235804f0052 0x9c00180070002 0x390062 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h95 h97 h103 h104 h115 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568861 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3981,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u117 Z1058 117),(R u34 Z1916 34),Z2971⟩,⟨⟨(R u103 Z342 103),Z4072,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1229,Z2166,Z3385⟩,⟨Z565,Z1424,(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨(R u80 Z817 80),Z1606,(R u115 Z2678 115),Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1107 82),Z2028,Z3012⟩,⟨⟨(R u1 Z423 1),Z4120,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1286,Z2224,Z3467⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),Z2357,Z3741⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4030,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u55 Z1148 55),Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z486,Z4140,Z486,Z486⟩,(R u82 Z1329 82),Z2250,Z3560⟩,⟨Z665,Z1507,Z2380,Z3799⟩,⟨Z922,(R u115 Z1792 115),(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55),Z3938⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4050,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1196,(R u34 Z2125 34),(R Z3228 u125 125)⟩,⟨Z532,Z1394,Z2270,Z3616⟩,⟨(R u95 (R u80 Z758 80) 95),Z1546,(R u98 (R u82 Z2577 82) 98),Z3847⟩,⟨(R u18 Z983 18),(R Z1850 u104 104),Z2922,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3985,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1069 117),(R u34 Z1924 34),Z2990⟩,⟨⟨Z347,Z4078,Z347,Z347⟩,Z1251,(R (R Z2193 u47 47) u59 59),Z3420⟩,⟨(R Z591 u16 16),Z1433,Z2332,Z3690⟩,⟨(R u80 Z821 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u115 Z2682 115),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1114 82),Z2064,Z3017⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1293 18),Z2229,Z3493⟩,⟨Z637,(R u95 Z1476 95),Z2362,Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),Z2773,Z3922⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4034,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u95 Z1163 95),Z2100,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z498,Z4148,Z498,Z498⟩,(R Z1362 u31 31),Z2255,Z3575⟩,⟨(R Z695 u16 16),Z1513,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3816⟩,⟨(R u115 Z952 115),(R u34 Z1802 34),(R u55 Z2863 55),Z3944⟩⟩,⟨⟨⟨Z300,Z4056,Z300,Z300⟩,Z1202,(R u34 Z2134 34),Z3319⟩,⟨Z544,Z1400,(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨(R u80 Z804 80),Z1552,(R u115 Z2623 115),Z3858⟩,⟨(R u82 Z998 82),(R u103 Z1880 103),(R (R Z2938 u59 59) u61 61),Z3965⟩⟩⟩,⟨⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R u18 Z1081 18),(R u98 Z1950 98),Z2995⟩,⟨⟨(R u80 Z396 80),Z4095,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1265,Z2200,Z3439⟩,⟨Z621,Z1440,Z2338,Z3719⟩,⟨(R u80 Z829 80),(R u95 (R u80 Z1638 80) 95),Z2699,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4018,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1126,Z2076,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4130,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),Z2233,Z3500⟩,⟨Z650,(R u95 Z1487 95),Z2367,Z3763⟩,⟨(R u82 Z906 82),Z1746,(R u117 Z2783 117),Z3926⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4040,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u95 Z1172 95),Z2109,Z3220⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,(R (R Z1367 u31 31) u59 59),Z2259,Z3589⟩,⟨Z722,Z1520,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3823⟩,⟨(R u115 Z963 115),(R u34 Z1812 34),(R Z2885 u64 64),Z3950⟩⟩,⟨⟨⟨Z314,Z4062,Z314,Z314⟩,Z1215,(R u98 Z2148 98),Z3325⟩,⟨Z548,Z1404,Z2307,Z3637⟩,⟨(R u80 Z808 80),(R u127 (R u95 Z1589 95) 127),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3863⟩,⟨(R u82 Z1009 82),(R u117 (R u103 Z1892 103) 117),Z2958,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3003⟩,⟨⟨(R u1 Z414 1),Z4114,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1280,(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨Z626,Z1447,Z2344,Z3733⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),(R u117 Z2745 117),Z3908⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u55 Z1136 55),Z2086,Z3112⟩,⟨⟨Z460,Z4134,Z460,Z460⟩,(R u82 Z1319 82),Z2241,Z3524⟩,⟨Z654,Z1501,Z2371,Z3769⟩,⟨(R u82 Z912 82),(R u115 Z1780 115),Z2793,Z3932⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4046,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1187,(R Z2116 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z528,Z4165,Z528,Z528⟩,(R u95 Z1379 95),Z2266,Z3596⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1539,(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),(R (R Z2908 u104 104) u119 119),Z3957⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4068,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1224,(R u98 Z2157 98),Z3335⟩,⟨Z558,Z1412,(R Z2324 u111 111),Z3644⟩,⟨(R u80 Z813 80),(R u127 (R u95 Z1597 95) 127),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3873⟩,⟨Z1025,Z1905,(R (R Z2964 u123 123) u125 125),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3982,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u117 Z1059 117),(R u34 Z1917 34),Z2972⟩,⟨⟨(R u103 Z344 103),Z4075,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1235,Z2170,Z3412⟩,⟨(R Z588 u16 16),Z1427,Z2329,Z3663⟩,⟨(R u80 Z818 80),Z1617,(R u115 Z2679 115),Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4011,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1108 82),Z2029,Z3013⟩,⟨⟨(R u1 Z424 1),Z4121,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1287,Z2226,Z3488⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),Z2358,Z3745⟩,⟨(R u18 Z890 18),(R u98 Z1735 98),(R (R u117 Z2751 117) u125 125),Z3917⟩⟩,⟨⟨⟨Z194,Z4031,Z194,Z194⟩,Z1156,Z2094,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z488,Z4145,Z488,Z488⟩,(R u82 Z1332 82),Z2252,Z3561⟩,⟨Z671,Z1508,Z2381,Z3800⟩,⟨Z934,Z1799,Z2859,Z3939⟩⟩,⟨⟨⟨Z247,Z4051,Z247,Z247⟩,Z1197,(R u34 Z2128 34),(R Z3229 u128 128)⟩,⟨Z539,Z1395,Z2271,Z3617⟩,⟨Z761,Z1547,(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨(R u18 Z985 18),Z1852,(R (R Z2933 u59 59) u61 61),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3986,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,(R u98 Z1936 98),Z2991⟩,⟨⟨Z363,Z4081,Z363,Z363⟩,Z1256,(R (R Z2195 u47 47) u59 59),Z3432⟩,⟨(R u80 Z608 80),Z1436,Z2333,Z3697⟩,⟨(R u80 Z822 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2690,Z3897⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4015,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),Z2065,Z3071⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),Z2230,Z3495⟩,⟨Z638,Z1478,Z2363,Z3760⟩,⟨(R u82 Z901 82),(R u98 Z1740 98),(R Z2776 u53 53),Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4035,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1166 95),Z2102,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,(R (R Z1363 u31 31) u59 59),Z2256,Z3578⟩,⟨(R u80 Z701 80),Z1515,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3818⟩,⟨(R u115 Z953 115),(R u34 Z1803 34),(R u55 Z2865 55),Z3945⟩⟩,⟨⟨⟨Z302,Z4057,Z302,Z302⟩,Z1211,(R u34 Z2135 34),Z3321⟩,⟨Z545,Z1401,(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨(R u80 Z805 80),(R u127 (R u95 Z1583 95) 127),(R u115 Z2624 115),Z3859⟩,⟨(R u82 Z999 82),(R u117 (R u103 Z1881 103) 117),Z2946,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3995,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1082 18),(R Z1955 u104 104),Z2997⟩,⟨⟨Z406,Z4097,Z406,Z406⟩,Z1268,Z2211,Z3445⟩,⟨Z622,Z1441,Z2339,Z3722⟩,⟨(R u18 (R u1 Z833 1) 18),(R u95 (R u80 Z1640 80) 95),(R u117 Z2732 117),Z3903⟩⟩,⟨⟨⟨Z139,Z4019,Z139,Z139⟩,Z1129,Z2077,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4131,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1305 18),Z2235,Z3505⟩,⟨Z651,Z1490,Z2368,Z3764⟩,⟨(R u82 Z907 82),(R (R Z1769 u39 39) u51 51),(R u117 Z2787 117),Z3929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4041,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1178 u119 119),(R Z2112 u97 97),Z3221⟩,⟨⟨Z522,Z4162,Z522,Z522⟩,(R u95 Z1368 95),Z2261,Z3591⟩,⟨Z724,Z1533,Z2488,Z3829⟩,⟨Z964,(R u34 Z1813 34),Z2898,Z3951⟩⟩,⟨⟨⟨Z317,Z4063,Z317,Z317⟩,Z1217,(R u98 Z2151 98),Z3327⟩,⟨Z551,Z1406,Z2311,Z3639⟩,⟨(R u80 Z809 80),(R u127 (R u95 Z1592 95) 127),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3864⟩,⟨(R u82 Z1011 82),(R u103 Z1893 103),(R (R Z2959 u123 123) u125 125),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4000,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3004⟩,⟨⟨(R u1 Z417 1),Z4115,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨Z627,Z1453,Z2345,Z3735⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,(R u55 Z1139 55),Z2088,Z3117⟩,⟨⟨Z472,Z4137,Z472,Z472⟩,(R u82 Z1322 82),Z2242,Z3525⟩,⟨Z657,Z1502,Z2374,Z3773⟩,⟨(R u82 Z914 82),(R u115 (R u103 Z1789 103) 115),Z2794,Z3933⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4047,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1190,Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z529,Z4166,Z529,Z529⟩,Z1381,Z2267,Z3613⟩,⟨(R (R Z750 u31 31) u47 47),Z1541,(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4069,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1226,(R u98 Z2158 98),Z3337⟩,⟨Z559,Z1413,(R (R Z2325 u111 111) u125 125),Z3649⟩,⟨(R u80 Z814 80),(R u127 (R u95 Z1598 95) 127),Z2647,Z3874⟩,⟨Z1037,(R u34 Z1906 34),Z2965,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1064 117),(R u34 Z1918 34),Z2978⟩,⟨⟨(R u103 Z345 103),Z4076,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1236,Z2174,Z3415⟩,⟨Z589,Z1429,Z2330,Z3665⟩,⟨(R u80 Z819 80),(R (R Z1628 u31 31) u64 64),(R u115 Z2680 115),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2031,Z3015⟩,⟨⟨(R u1 Z426 1),Z4122,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,Z2227,Z3489⟩,⟨Z633,(R u95 Z1474 95),Z2359,Z3756⟩,⟨(R u18 Z891 18),(R u98 Z1736 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4032,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u95 Z1160 95),Z2096,Z3177⟩,⟨⟨Z489,Z4146,Z489,Z489⟩,Z1337,Z2253,Z3572⟩,⟨Z678,Z1509,Z2435,Z3810⟩,⟨(R Z940 u51 51),(R u34 Z1800 34),(R u55 Z2860 55),Z3940⟩⟩,⟨⟨⟨Z262,Z4054,Z262,Z262⟩,Z1199,(R u34 Z2131 34),Z3317⟩,⟨Z541,Z1398,Z2275,Z3618⟩,⟨(R u95 Z764 95),Z1549,(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨Z995,(R (R Z1873 u39 39) u53 53),(R (R Z2934 u59 59) u61 61),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u98 Z1937 98),Z2992⟩,⟨⟨(R u80 Z384 80),Z4083,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1259,(R (R Z2196 u47 47) u59 59),Z3434⟩,⟨Z615,Z1438,Z2335,Z3716⟩,⟨(R u80 Z824 80),(R u95 (R u80 Z1635 80) 95),Z2691,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2067,Z3087⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),Z2231,Z3496⟩,⟨Z643,(R u95 Z1484 95),Z2364,Z3761⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),(R u117 Z2781 117),Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1167,Z2103,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z513,Z4150,Z513,Z513⟩,(R (R Z1364 u31 31) u59 59),Z2257,Z3579⟩,⟨Z703,Z1516,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3820⟩,⟨(R u115 Z961 115),(R u34 Z1810 34),(R u55 Z2866 55),Z3946⟩⟩,⟨⟨⟨Z305,Z4058,Z305,Z305⟩,Z1212,(R u34 Z2137 34),Z3323⟩,⟨Z546,Z1402,(R (R Z2300 u47 47) u61 61),Z3633⟩,⟨(R u80 Z806 80),(R u127 (R u95 Z1586 95) 127),(R u115 Z2630 115),Z3860⟩,⟨(R u82 Z1000 82),(R u117 Z1886 117),Z2947,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1083 18),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z2998⟩,⟨⟨(R u1 Z408 1),Z4099,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1271,(R (R Z2217 u111 111) u123 123),Z3452⟩,⟨Z624,Z1443,Z2341,Z3724⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),(R u117 Z2733 117),Z3904⟩⟩,⟨⟨⟨Z148,Z4020,Z148,Z148⟩,Z1130,Z2080,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4132,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1306 18),Z2236,Z3509⟩,⟨Z652,(R Z1498 u125 125),Z2369,Z3765⟩,⟨(R u82 Z909 82),(R u103 Z1777 103),(R u117 Z2788 117),Z3930⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1182,(R Z2114 u97 97),Z3222⟩,⟨⟨Z524,Z4163,Z524,Z524⟩,(R u95 Z1372 95),Z2262,Z3593⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1535,(R (R Z2511 u51 51) u53 53),Z3830⟩,⟨Z970,(R u34 Z1815 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3952⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4064,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1218,(R u98 Z2152 98),Z3328⟩,⟨Z554,Z1407,Z2320,Z3641⟩,⟨(R u80 Z810 80),(R u127 (R u95 Z1594 95) 127),(R (R u115 Z2643 115) u119 119),Z3866⟩,⟨(R u82 Z1012 82),(R u117 (R u103 Z1894 103) 117),(R (R Z2960 u123 123) u125 125),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),Z2025,Z3007⟩,⟨⟨(R u1 Z420 1),Z4116,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1283,(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2355,Z3737⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1719 34),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3914⟩⟩,⟨⟨⟨Z185,Z4026,Z185,Z185⟩,(R u55 Z1142 55),Z2089,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4138,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1323 82),Z2243,Z3553⟩,⟨Z659,Z1503,Z2375,Z3774⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1790 103),Z2805,Z3936⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1191,(R u34 Z2119 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z530,Z4167,Z530,Z530⟩,(R u95 Z1384 95),Z2268,Z3614⟩,⟨(R u95 (R u80 Z753 80) 95),Z1542,(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4070,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1227,(R u98 Z2160 98),Z3339⟩,⟨Z560,Z1414,(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨(R u80 Z815 80),(R u127 (R u95 Z1599 95) 127),Z2664,Z3875⟩,⟨(R Z1046 u53 53),(R u34 Z1910 34),Z2966,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u117 Z1065 117),(R u34 Z1922 34),Z2989⟩,⟨⟨(R u103 Z346 103),Z4077,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1248,(R (R Z2191 u47 47) u59 59),Z3417⟩,⟨(R Z590 u16 16),Z1430,Z2331,Z3670⟩,⟨(R u80 Z820 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u115 Z2681 115),Z3895⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4013,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),(R Z2034 u39 39),Z3016⟩,⟨⟨(R u65 Z440 65),Z4123,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),Z2228,Z3491⟩,⟨Z634,(R u95 Z1475 95),Z2361,Z3758⟩,⟨(R u18 Z894 18),(R u98 Z1737 98),Z2753,Z3920⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4033,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1161,Z2097,Z3196⟩,⟨⟨Z497,Z4147,Z497,Z497⟩,Z1341,Z2254,Z3574⟩,⟨(R Z694 u16 16),Z1510,(R (R Z2456 u47 47) u64 64),Z3813⟩,⟨(R u115 Z950 115),(R u34 Z1801 34),(R u55 Z2862 55),Z3943⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4055,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1200,(R u34 Z2132 34),Z3318⟩,⟨Z542,Z1399,Z2276,Z3619⟩,⟨(R u95 Z767 95),Z1550,(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R u82 Z997 82),(R (R Z1875 u39 39) u53 53),(R (R Z2935 u59 59) u61 61),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3988,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z2994⟩,⟨⟨(R u80 Z387 80),Z4085,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1260,Z2198,Z3437⟩,⟨Z618,Z1439,Z2337,Z3718⟩,⟨(R u80 Z828 80),(R u95 Z1637 95),Z2692,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4017,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),Z2070,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4129,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1302 18),Z2232,Z3498⟩,⟨Z648,(R u95 Z1485 95),Z2365,Z3762⟩,⟨(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2782 117),Z3925⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4039,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u95 Z1169 95),Z2106,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z518,Z4151,Z518,Z518⟩,(R (R Z1366 u31 31) u59 59),Z2258,Z3582⟩,⟨(R u80 Z711 80),Z1519,(R u80 Z2474 80),Z3821⟩,⟨(R u115 Z962 115),(R u34 Z1811 34),(R u55 Z2869 55),Z3947⟩⟩,⟨⟨⟨Z308,Z4061,Z308,Z308⟩,Z1214,(R u98 Z2145 98),Z3324⟩,⟨Z547,Z1403,(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨(R u80 Z807 80),(R u127 (R u95 Z1588 95) 127),(R u115 Z2636 115),Z3861⟩,⟨(R u82 Z1007 82),(R u117 Z1888 117),Z2948,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3997,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3001⟩,⟨⟨(R u1 Z411 1),Z4101,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1277,(R Z2218 u111 111),Z3456⟩,⟨Z625,Z1445,Z2343,Z3730⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),(R u117 Z2736 117),Z3907⟩⟩,⟨⟨⟨Z158,Z4023,Z158,Z158⟩,(R u55 Z1133 55),Z2083,Z3111⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,(R u82 Z1316 82),Z2240,Z3521⟩,⟨Z653,Z1500,Z2370,Z3767⟩,⟨(R u82 Z910 82),(R u115 (R u103 Z1778 103) 115),(R u117 Z2789 117),Z3931⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4043,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1184,(R Z2115 u97 97),Z3223⟩,⟨⟨Z525,Z4164,Z525,Z525⟩,(R u95 Z1378 95),Z2265,Z3595⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1536,(R u117 (R u115 Z2525 115) 117),Z3833⟩,⟨(R u18 Z971 18),Z1824,(R (R Z2907 u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4065,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1223,(R u98 Z2154 98),Z3333⟩,⟨Z556,Z1411,(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨(R u80 Z812 80),(R u127 (R u95 Z1595 95) 127),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3868⟩,⟨Z1023,(R u117 Z1898 117),(R (R Z2961 u123 123) u125 125),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),Z2026,Z3010⟩,⟨⟨(R u1 Z421 1),Z4117,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1285,Z2223,Z3465⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),Z2356,Z3739⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1720 34),(R (R u117 Z2749 117) u119 119),Z3915⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4027,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u55 Z1145 55),Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4139,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1325 82),Z2247,Z3559⟩,⟨Z663,Z1504,Z2377,Z3794⟩,⟨Z917,(R u115 (R u103 Z1791 103) 115),(R u63 (R u55 Z2815 55) 63),Z3937⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4049,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z531,(R Z1391 u123 123),Z2269,Z3615⟩,⟨(R u95 (R u80 Z756 80) 95),Z1545,(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨(R u18 Z982 18),(R u98 Z1841 98),Z2912,Z3960⟩⟩,⟨⟨⟨(R u103 Z341 103),Z4071,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1228,(R u98 Z2163 98),Z3341⟩,⟨Z564,Z1415,(R Z2327 u125 125),Z3656⟩,⟨(R u80 Z816 80),(R u95 Z1600 95),(R Z2670 u51 51),Z3876⟩,⟨(R u117 Z1053 117),(R u34 Z1911 34),Z2968,Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
