import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10469810204) (lf 155655) (lf 155655)) (lf 368675) (lf 7181393995) (lf 9298226494919463764140)) (node (node (lf 1140973575) (lf 12482797626) (lf 1140973575) (lf 1140973575)) (lf 15906218125) (lf 8929206034056162730178) (lf 1711436585663037532)) (node (node (lf 14563877013) (lf 15369764960) (lf 14563877013) (lf 14563877013)) (lf 1482901) (lf 9150593986187708924056) (lf 3522875)) (node (lf 17044242358287) (lf 139100905971869) (lf 1013430876934635680) (lf 3506545))) (node (node (node (lf 4764917767) (lf 119857371365406) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 7315628109) (lf 7852679219)) (node (node (lf 783713206245908618) (lf 119859653066816) (lf 783713206245908618) (lf 783713206245908618)) (lf 35737416622125) (lf 14295916693) (lf 3260675)) (node (node (lf 50031738707987) (lf 16912449637) (lf 50031738707987) (lf 50031738707987)) (lf 16711688373) (lf 53332555817045) (lf 3162439)) (node (lf 18144022437905) (lf 581699) (lf 7047274535) (lf 3383707))) (node (node (node (lf 900812294115631238) (lf 14362632278) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747504683) (lf 183623408467982) (lf 112434528969722038816768052)) (node (node (lf 3422724115) (lf 1876163) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 118761685926086) (lf 3277079)) (node (node (lf 120407194820747) (lf 138555109113976) (lf 120407194820747) (lf 120407194820747)) (lf 103366643826858) (lf 123709890977949) (lf 3359067)) (node (lf 88521357631641) (lf 1876173) (lf 1925227) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 16912769148) (lf 11476885643) (lf 11476885643)) (lf 8633913990596238000266) (lf 132505178546321) (lf 991319)) (node (node (lf 29138736029715) (lf 15369683030) (lf 29138736029715) (lf 29138736029715)) (lf 133603213615283) (lf 123709622509781) (lf 3162407)) (node (lf 103914654638235) (lf 68723839311901) (lf 9298167940976811278492) (lf 3178857)) (node (lf 106113677861009) (lf 7047094345) (lf 68727060930637) (lf 10201382936)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 434221) (lf 120410282221707) (lf 1925295)) (node (node (lf 2080497675) (lf 123157785346106) (lf 2080497675) (lf 2080497675)) (lf 1360113478899417126) (lf 1744981) (lf 139104664395965)) (node (node (lf 1269787) (lf 133055940280416) (lf 1269787) (lf 1269787)) (lf 1466535) (lf 1558296054712647706) (lf 3375425)) (node (lf 88521357615247) (lf 9298010295745849426076) (lf 1053967672365564066) (lf 3342709))) (node (node (node (lf 13355786375) (lf 10604036126) (lf 13355786375) (lf 13355786375)) (lf 11342766215) (lf 13758980237) (lf 134706483716307)) (node (node (lf 82209907429036952849072140) (lf 12885737536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688745) (lf 16443482325) (lf 3482023)) (node (node (lf 87421711769747) (lf 16241279078) (lf 87421711769747) (lf 87421711769747)) (lf 1116998272785121432) (lf 68725718605909) (lf 3408207)) (node (lf 53328528793617) (lf 1630403) (lf 1908841) (lf 10939924496))) (node (node (node (lf 1006739467) (lf 15033720928) (lf 1006739467) (lf 1006739467)) (lf 58827831894059) (lf 6510223433) (lf 136905641320629)) (node (node (lf 5570224147) (lf 15705071722) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 14430126278) (lf 3490077)) (node (lf 6862900449933387776138) (lf 1548349) (lf 121510733389981) (lf 3539291)) (node (lf 88521357598865) (lf 5839069255) (lf 1630362445917274154) (lf 85772107743256))) (node (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (lf 4094042157) (lf 1728595) (lf 2039929)) (node (node (lf 117108525703317) (lf 133055269191766) (lf 117108525703317) (lf 117108525703317)) (lf 133603213598867) (lf 136904298930391) (lf 3359023)) (node (lf 121508719730843) (lf 106115557187741) (lf 53332287299617) (lf 3457387)) (node (lf 7084274890716363292816) (lf 15638012103) (lf 110016824881924623227781164) (lf 136349643374616)))) (node (node (node (node (lf 1597579) (lf 10603487262) (lf 1597579) (lf 1597579)) (lf 1482915) (lf 981896882577490058) (lf 1657386792527921200)) (node (node (lf 96216999387275) (lf 128655343566906) (lf 96216999387275) (lf 96216999387275)) (lf 11879702695) (lf 5704933397) (lf 139104597278908)) (node (node (lf 50029859676187) (lf 1876070) (lf 50029859676187) (lf 50029859676187)) (lf 2039989) (lf 121510733439131) (lf 3522881)) (node (lf 87971601793166) (lf 175926223011888) (lf 893029) (lf 3187075))) (node (node (node (lf 891803995215036551) (lf 136350046027806) (lf 891803995215036551) (lf 891803995215036551)) (lf 7046766631) (lf 15906611405) (lf 134156727894194)) (node (node (lf 6493974569610265067656) (lf 136352327729216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 5973401683) (lf 3178761)) (node (node (lf 102814874558611) (lf 133056611369066) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272303001626) (lf 68725987057741) (lf 3162451)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 66528037642313) (lf 9664225296))) (node (node (node (lf 5033385995) (lf 15704342563) (lf 5033385995) (lf 5033385995)) (lf 102815948431499) (lf 62128917192781) (lf 139104933028021)) (node (node (lf 82814444134824463330082835) (lf 16241942642) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827497320616) (lf 66526963769431) (lf 3473695)) (node (lf 8043618171440365453450) (lf 68723839311931) (lf 139103322218701) (lf 3408225)) (node (lf 123705863954577) (lf 6912794631) (lf 130307900334251) (lf 102264782405656))) (node (node (node (lf 95117487743115) (lf 15369355310) (lf 95117487743115) (lf 95117487743115)) (lf 12684992683) (lf 120410953392339) (lf 1693419988130267224)) (node (node (lf 17044108140551) (lf 14630559834) (lf 17044108140551) (lf 17044108140551)) (lf 7852171315) (lf 136903762043033) (lf 3522863)) (node (lf 121508719730837) (lf 103916399599773) (lf 1585320401054597152) (lf 3309933)) (node (lf 319523) (lf 14027399305) (lf 139104127639757) (lf 95667980976156)))) (node (node (node (node (lf 1105927) (lf 105563719991326) (lf 1105927) (lf 1105927)) (lf 1482925) (lf 6241755211) (lf 16175145169)) (node (node (lf 96217938911371) (lf 138550948364346) (lf 96217938911371) (lf 96217938911371)) (lf 11745452175) (lf 7852433429) (lf 3162371)) (node (node (lf 50029859659795) (lf 16241279077) (lf 50029859659795) (lf 50029859659795)) (lf 1384601) (lf 120960977617050) (lf 3227973)) (node (lf 18144022470681) (lf 12953559201) (lf 1941733) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 12483584058) (lf 110510650499207) (lf 110510650499207)) (lf 1384585) (lf 5033746447) (lf 68727597867123)) (node (node (lf 7674638256168252850312) (lf 14630469699) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446929) (lf 5839052823) (lf 3490065)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648923) (lf 105181121517887267174711324) (lf 3539287)) (node (lf 35736342700049) (lf 1679561) (lf 136905372803241) (lf 123154966773776))) (node (node (node (lf 13624254603) (lf 16241680498) (lf 13624254603) (lf 13624254603)) (lf 129205167055019) (lf 123709085556881) (lf 9298262528114529304756)) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (lf 63225878437907) (lf 66526963769417) (lf 3195173)) (node (lf 51131384569883) (lf 68723570860061) (lf 139103053652125) (lf 3514795)) (node (lf 123705863938201) (lf 1646665) (lf 1062978719843958954) (lf 117657945423896))) (node (node (node (lf 112711552868493) (lf 133052584837166) (lf 112711552868493) (lf 112711552868493)) (lf 11879686285) (lf 133605361377491) (lf 16712016089)) (node (node (lf 1253401) (lf 131956025983066) (lf 1253401) (lf 1253401)) (lf 1482931) (lf 123709622395033) (lf 3473717)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 123709823844560) (lf 3408241)) (node (lf 1368227) (lf 8560262142083443769480) (lf 139104396091565) (lf 13087506460))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369207836) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 434211) (lf 6107521035) (lf 9298240007367613317292)) (node (node (lf 25840603766799) (lf 13087752250) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 8043744303020015894674) (lf 1711436585663037500)) (node (node (lf 14563942553) (lf 15033221216) (lf 14563942553) (lf 14563942553)) (lf 2007221) (lf 1794139) (lf 3277117)) (node (lf 1288047087694594070) (lf 139100905906333) (lf 1859683) (lf 3539313))) (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (lf 56628003266567) (lf 14027432139) (lf 64329148424243)) (node (node (lf 783713206245908614) (lf 123158187999296) (lf 783713206245908614) (lf 783713206245908614)) (lf 26941189365777) (lf 14832836821) (lf 3293443)) (node (node (lf 50031738707979) (lf 16913309820) (lf 50031738707979) (lf 50031738707979)) (lf 12953395353) (lf 53332555817037) (lf 3162443)) (node (lf 35736342749209) (lf 614467) (lf 6913024071) (lf 83572547584016))) (node (node (node (lf 900812294652502150) (lf 14630469667) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026571307) (lf 1712209) (lf 112434676543674628493180980)) (node (node (lf 5570207763) (lf 835651) (lf 5570207763) (lf 5570207763)) (lf 97318524493969) (lf 14497276114) (lf 3522841)) (node (lf 120409073901723) (lf 103366643826842) (lf 139103053766869) (lf 3391835)) (node (lf 88521357631633) (lf 1876181) (lf 59930564976683) (lf 133050571571216))) (node (node (node (lf 13624369291) (lf 102266258800686) (lf 13624369291) (lf 13624369291)) (lf 8633913991695749628042) (lf 132506252353681) (lf 942183)) (node (node (lf 46731190542357) (lf 14362132566) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 136903762043093) (lf 3211559)) (node (lf 121506840682651) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 3211625)) (node (lf 123705863905425) (lf 7047159881) (lf 68727060930605) (lf 128653061865496)))) (node (node (node (node (lf 1597575) (lf 133051376877596) (lf 1597575) (lf 1597575)) (lf 10773348927599370633250) (lf 129206375243915) (lf 16108044462)) (node (node (lf 2080497671) (lf 12483076154) (lf 2080497671) (lf 2080497671)) (lf 1360113478899417102) (lf 5973385299) (lf 139104127525053)) (node (node (lf 17044376608787) (lf 136354475212896) (lf 17044376608787) (lf 17044376608787)) (lf 1458342) (lf 1558296054712582170) (lf 3408193)) (node (lf 87971601793166) (lf 9298023808193998979228) (lf 1089996469384528034) (lf 3252619))) (node (node (node (lf 11208351879) (lf 128653464518686) (lf 11208351879) (lf 11208351879)) (lf 11745419399) (lf 14832771277) (lf 134706483585203)) (node (node (lf 82209907429036952849072136) (lf 128655746220096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416622097) (lf 14832803989) (lf 3514795)) (node (node (lf 87421711769739) (lf 16643981414) (lf 87421711769739) (lf 87421711769739)) (lf 1531963) (lf 68725718605853) (lf 3457359)) (node (lf 53330676293663) (lf 1663171) (lf 66528037642343) (lf 95667175669776))) (node (node (node (lf 1812062219) (lf 1876131) (lf 1812062219) (lf 1812062219)) (lf 58827026554891) (lf 7584096337) (lf 139104664576213)) (node (node (lf 3422773267) (lf 16107044931) (lf 3422773267) (lf 3422773267)) (lf 106114751733905) (lf 1777753) (lf 3359007)) (node (lf 8043492070650799079562) (lf 35738222026805) (lf 139103053766813) (lf 3244381)) (node (lf 106113677910169) (lf 6912811079) (lf 1630361895557480490) (lf 86871619387416))) (node (node (node (lf 9887797121270329483274) (lf 117659421818926) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315267629) (lf 63228026200147) (lf 8121131113)) (node (node (lf 954862087250813074) (lf 136353804124246) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929061900174174208146) (lf 123709622509721) (lf 3408175)) (node (lf 103914654638221) (lf 139101174472891) (lf 1585320401323098192) (lf 3506539)) (node (lf 8265006124671624773784) (lf 13490512009) (lf 139104396091627) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (lf 1417385) (lf 1053954476615417994) (lf 1657386792527724592)) (node (node (lf 87420906365063) (lf 131953878499386) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 6241853525) (lf 139104060407996)) (node (node (lf 50029725442067) (lf 15705350250) (lf 50029725442067) (lf 50029725442067)) (lf 1581225) (lf 121510733373595) (lf 3547567)) (node (lf 10738720910) (lf 175926223011872) (lf 958565) (lf 3219847))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 1384615) (lf 14832738445) (lf 134156727763122)) (node (node (lf 7674566190327676371080) (lf 138551351017536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672337) (lf 5973401671) (lf 3195149)) (node (node (lf 120407060603027) (lf 136355146301546) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272302936090) (lf 53332555702301) (lf 3293523)) (node (lf 35736342732817) (lf 1646787) (lf 66528037642281) (lf 13087408144))) (node (node (node (lf 5033517067) (lf 15704809578) (lf 5033517067) (lf 5033517067)) (lf 129205167038635) (lf 62128917192777) (lf 139104664330421)) (node (node (lf 10403094675) (lf 16643981379) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 53332287348761) (lf 3490079)) (node (lf 8043618172539877081226) (lf 33539064504349) (lf 123709890863261) (lf 3440993)) (node (lf 123708011454623) (lf 98531217821732469624815622) (lf 130307900137643) (lf 105563317338136))) (node (node (node (lf 95118293049483) (lf 11677777966) (lf 95118293049483) (lf 95118293049483)) (lf 11611234445) (lf 133605092925651) (lf 136905641238745)) (node (node (lf 47830836387863) (lf 15369715802) (lf 47830836387863) (lf 47830836387863)) (lf 4094074901) (lf 136904298930389) (lf 3162419)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 123709890961569) (lf 3342701)) (node (lf 352291) (lf 15638143177) (lf 139104127639725) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 10603749406) (lf 1543626759) (lf 1543626759)) (lf 1876141) (lf 6241787981) (lf 132507057856721)) (node (node (lf 96217938911367) (lf 12885450816) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 14564368595) (lf 3187075)) (node (node (lf 32437673615371) (lf 16242221170) (lf 32437673615371) (lf 32437673615371)) (lf 2039977) (lf 120960977551514) (lf 3260741)) (node (lf 18144022470673) (lf 12953460897) (lf 2007269) (lf 3473789))) (node (node (node (lf 110511187370119) (lf 12886237248) (lf 110511187370119) (lf 110511187370119)) (lf 1908905) (lf 183623811153990) (lf 68727329415221)) (node (node (lf 7674638256168252833928) (lf 14631329882) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 12617969311018801217558) (lf 3424531)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 123709890978005) (lf 3178841)) (node (lf 53328528744465) (lf 1745097) (lf 136904835670185) (lf 15369109520))) (node (node (node (lf 10403045515) (lf 16643981347) (lf 10403045515) (lf 10403045515)) (lf 129204361715851) (lf 132505178579089) (lf 9298276040562678857908)) (node (node (lf 14161436819) (lf 119861129461846) (lf 14161436819) (lf 14161436819)) (lf 11289920812058490978322) (lf 53332287234073) (lf 3260709)) (node (lf 85837127537679366701088780) (lf 35738221977629) (lf 9298167940976811344076) (lf 3539297)) (node (lf 106113677893777) (lf 7047028807) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 112711552966797) (lf 136351119769646) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 120410953375891) (lf 136905574121688)) (node (node (lf 48929945346069) (lf 133055537627226) (lf 48929945346069) (lf 48929945346069)) (lf 12685058227) (lf 136904298930329) (lf 3359035)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 123709823844512) (lf 3441009)) (node (lf 1400995) (lf 1663051) (lf 132507057627309) (lf 117658213859356))))) (node (node (node (node (node (lf 1138823) (lf 10469818396) (lf 1138823) (lf 1138823)) (lf 368681) (lf 99740291233316286277107722) (lf 1974507)) (node (node (lf 2080514063) (lf 117660227125306) (lf 2080514063) (lf 2080514063)) (lf 1433647) (lf 8929188018558074372242) (lf 1711436585662906428)) (node (node (lf 14563877001) (lf 128657893703776) (lf 14563877001) (lf 14563877001)) (lf 12685058197) (lf 51133398212635) (lf 3326269)) (node (lf 1288047087694594062) (lf 7084401006900703232156) (lf 63229100089443) (lf 3178869))) (node (node (node (lf 9597689991) (lf 10604027934) (lf 9597689991) (lf 9597689991)) (lf 10847144904496058220550) (lf 14832738507) (lf 7718330451)) (node (node (lf 783713206178758790) (lf 12885729344) (lf 783713206178758790) (lf 783713206178758790)) (lf 35737416622121) (lf 16443449557) (lf 3326211)) (node (node (lf 85231410240267290920763402) (lf 15704342630) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 16711688361) (lf 68725987057755) (lf 3342667)) (node (lf 53328528793625) (lf 680003) (lf 6913024039) (lf 85771570872336))) (node (node (node (lf 900812294652559497) (lf 14631067738) (lf 900812294652559497) (lf 900812294652559497)) (lf 58827831877675) (lf 6510223437) (lf 139104933028083)) (node (node (lf 1812127763) (lf 1597542) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 118761685926086) (lf 3244315)) (node (lf 120409073868947) (lf 103366643761306) (lf 121510733455517) (lf 3473755)) (node (lf 106113677910173) (lf 1026937276964864194) (lf 1630362445917470794) (lf 136349106503696))) (node (node (node (lf 13624500363) (lf 105564793733166) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 1080987069898653896) (lf 942167)) (node (node (lf 86321931657363) (lf 128657222615126) (lf 86321931657363) (lf 86321931657363)) (lf 16308986035) (lf 119311441764505) (lf 3309863)) (node (lf 121506572230805) (lf 106115557187765) (lf 1843297) (lf 3359083)) (node (lf 123708011454617) (lf 14027399367) (lf 110016382146554406048989228) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 1384611) (lf 129207314768011) (lf 1974385)) (node (node (lf 3154370575) (lf 15369453626) (lf 3154370575) (lf 3154370575)) (lf 1360113478899384334) (lf 6241820755) (lf 139104597410012)) (node (node (lf 17044376608779) (lf 138553498501216) (lf 17044376608779) (lf 17044376608779)) (lf 1581237) (lf 1558295504352788506) (lf 3473729)) (node (lf 87971601793166) (lf 1581121) (lf 827491) (lf 3424633))) (node (node (node (lf 13355835527) (lf 131951999451166) (lf 13355835527) (lf 13355835527)) (lf 783718705347707014) (lf 15906513101) (lf 133605898215603)) (node (node (lf 114908697059465) (lf 131954281152576) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446959) (lf 16443416725) (lf 3547567)) (node (node (lf 102815008792731) (lf 16912449638) (lf 102815008792731) (lf 102815008792731)) (lf 33539064422427) (lf 68725987057749) (lf 3490127)) (node (lf 18143888220177) (lf 1728707) (lf 62129454243913) (lf 102264245534736))) (node (node (node (lf 5033287691) (lf 835619) (lf 5033287691) (lf 5033287691)) (lf 102816082665643) (lf 6510223377) (lf 139104664576181)) (node (node (lf 5570256915) (lf 16107724912) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 53332287348821) (lf 3408159)) (node (lf 8043618172539944263826) (lf 35738222026797) (lf 139103322218709) (lf 3318163)) (node (lf 123705863954585) (lf 6912925767) (lf 15906726115) (lf 10939990040))) (node (node (node (lf 9887797121271134789642) (lf 119858445107246) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315365933) (lf 63228026183699) (lf 8121131097)) (node (node (lf 954862087519248530) (lf 138552827412566) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 136903762043081) (lf 3457327)) (node (lf 121508719763613) (lf 103916399665309) (lf 1585320401323098144) (lf 3539307)) (node (lf 8265006124671624741008) (lf 14564335817) (lf 132507057873101) (lf 86871887822876)))) (node (node (node (node (lf 1597587) (lf 95668115193886) (lf 1597587) (lf 1597587)) (lf 1482921) (lf 1679437) (lf 1657386792259289136)) (node (node (lf 96216999387271) (lf 133053390143546) (lf 96216999387271) (lf 96216999387271)) (lf 96218744414351) (lf 7852466261) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 16107044965) (lf 50031738724379) (lf 50031738724379)) (lf 1581209) (lf 120960977617098) (lf 3178821)) (node (lf 10671571086) (lf 1441187618913386528) (lf 1876195) (lf 3375485))) (node (node (node (lf 9740205152083120300038) (lf 11678277678) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11342766217) (lf 15906480269) (lf 133605831098546)) (node (node (lf 7674638247921714299016) (lf 14362001475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446953) (lf 5973401623) (lf 3244301)) (node (node (lf 102814874558603) (lf 138554169589866) (lf 102814874558603) (lf 102814874558603)) (lf 1414162721943142426) (lf 68725987057693) (lf 3342675)) (node (lf 53328528777233) (lf 1679555) (lf 108807751456828358694338600) (lf 117657408552976))) (node (node (node (lf 9597722763) (lf 16107462768) (lf 9597722763) (lf 9597722763)) (lf 129204227498123) (lf 62128917192721) (lf 9298276040563618513076)) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 66526426882073) (lf 3522847)) (node (lf 1286173) (lf 68723570860085) (lf 139103322218653) (lf 3473761)) (node (lf 88521223381137) (lf 118210990497927) (lf 15772442827) (lf 10201096216))) (node (node (node (lf 95118293082253) (lf 128654538260526) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 118211795902611) (lf 16712114409)) (node (node (lf 47830836371463) (lf 14630568026) (lf 47830836371463) (lf 47830836371463)) (lf 7852236853) (lf 123709622493337) (lf 3309875)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 123709890896033) (lf 3285391)) (node (lf 417827) (lf 14564270217) (lf 130307900154029) (lf 105563585773596)))) (node (node (node (node (lf 2617368583) (lf 13087522846) (lf 2617368583) (lf 2617368583)) (lf 1876149) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 711647915559436422) (lf 13087801408) (lf 711647915559436422) (lf 711647915559436422)) (lf 792729753094504590) (lf 14832804051) (lf 3195139)) (node (node (lf 50029859659787) (lf 16643981413) (lf 50029859659787) (lf 50029859659787)) (lf 2039961) (lf 120410617757850) (lf 3293509)) (node (lf 35736342749213) (lf 106115489988768) (lf 7047274595) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 1597603) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 183623811153934) (lf 68727597867093)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 97318524526737) (lf 119311441748167) (lf 3162391)) (node (node (lf 120407194820755) (lf 136355683172466) (lf 120407194820755) (lf 120407194820755)) (lf 102816351084699) (lf 123709890977997) (lf 3211609)) (node (lf 53330676293657) (lf 1876169) (lf 1080992018976014504) (lf 9664512016))) (node (node (node (lf 11476787339) (lf 16644333688) (lf 11476787339) (lf 11476787339)) (lf 129205167022219) (lf 132506252353737) (lf 991347)) (node (node (lf 945853788618653843) (lf 123159664394326) (lf 945853788618653843) (lf 945853788618653843)) (lf 12550840499) (lf 66526963769369) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 68723839311925) (lf 8265136760400524181660) (lf 3309923)) (node (lf 123705863938193) (lf 4899528713) (lf 68727060930667) (lf 123155503644696))) (node (node (node (lf 918820095555379338) (lf 138550143057966) (lf 918820095555379338) (lf 918820095555379338)) (lf 12684992653) (lf 133605092909203) (lf 2072701)) (node (node (lf 48929945346057) (lf 136354072559706) (lf 48929945346057) (lf 48929945346057)) (lf 16443154611) (lf 8265118743802991411352) (lf 3391803)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 123709823778976) (lf 3457393)) (node (lf 1466531) (lf 6107537483) (lf 139104127393965) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 434217) (lf 129207314784459) (lf 1974447)) (node (node (lf 3154255887) (lf 119859250413626) (lf 3154255887) (lf 3154255887)) (lf 26941189349391) (lf 8929206032956583854226) (lf 1711436585126035516)) (node (node (lf 972865490711117960) (lf 131956428636256) (lf 972865490711117960) (lf 972865490711117960)) (lf 16443220149) (lf 1558296054712647754) (lf 3350935)) (node (lf 1288047087694561294) (lf 9298023808194401697964) (lf 106994141352965631956762658) (lf 3309941))) (node (node (node (lf 11208302727) (lf 15369224222) (lf 11208302727) (lf 11208302727)) (lf 11745435815) (lf 15906480331) (lf 7718330419)) (node (node (lf 1187857) (lf 15369502784) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 14564368533) (lf 3350935)) (node (node (lf 85232590957988797898440714) (lf 16107044966) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16711688345) (lf 53332555816989) (lf 3359055)) (node (lf 35736342749201) (lf 811075) (lf 6912794663) (lf 86871082516496))) (node (node (node (lf 1138699) (lf 15033172003) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 7583965261) (lf 136905641320661)) (node (node (lf 3422740499) (lf 15704342595) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 14497276102) (lf 3391773)) (node (lf 120409073868939) (lf 102816283967642) (lf 139103053766861) (lf 3490139)) (node (lf 123705863954589) (lf 1630279) (lf 1630362445917470762) (lf 138548129792016))) (node (node (node (lf 7453250302387237781643) (lf 11677491246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234859) (lf 1080978823225868432) (lf 843863)) (node (node (lf 99516339658901) (lf 131955757547606) (lf 99516339658901) (lf 99516339658901)) (lf 16308920467) (lf 123709622509769) (lf 3326247)) (node (lf 121506572230797) (lf 106115557187757) (lf 53332555800657) (lf 3391851)) (node (lf 123708011454609) (lf 14564270279) (lf 110016824868412175078228012) (lf 133051108442136)))) (node (node (node (node (lf 1335435) (lf 138548935098396) (lf 1335435) (lf 1335435)) (lf 1417379) (lf 1053962173263995074) (lf 1657386792527921232)) (node (node (lf 87420906365067) (lf 12483084346) (lf 87420906365067) (lf 87420906365067)) (lf 1360112928808026126) (lf 7852433491) (lf 139104597409980)) (node (node (lf 32437673631771) (lf 835685) (lf 32437673631771) (lf 32437673631771)) (lf 1482905) (lf 121510733439179) (lf 3506497)) (node (lf 10738720922) (lf 35738221944865) (lf 860261) (lf 3449251))) (node (node (node (lf 13356032135) (lf 133051511095326) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 14027432077) (lf 134156727894226)) (node (node (lf 114908697043081) (lf 133053792796736) (lf 114908697043081) (lf 114908697043081)) (lf 62125695688721) (lf 1761367) (lf 3383707)) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (lf 1414163272303001642) (lf 53332555767837) (lf 3539279)) (node (lf 35736342732825) (lf 1859779) (lf 62129454243881) (lf 105562780467216))) (node (node (node (lf 2885902347) (lf 1335398) (lf 2885902347) (lf 2885902347)) (lf 96218878664843) (lf 7583965201) (lf 139104933028053)) (node (node (lf 5570453523) (lf 16241279043) (lf 5570453523) (lf 5570453523)) (lf 132504104607889) (lf 53332287348809) (lf 3440927)) (node (lf 8043618172539944263818) (lf 35738222026781) (lf 123709890928797) (lf 3375457)) (node (lf 106113677910161) (lf 5839052807) (lf 15906726059) (lf 95667712540696))) (node (node (node (lf 86321394720907) (lf 123156980039726) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 102158438002440724053245970) (lf 8121032793)) (node (node (lf 17044108140563) (lf 123159932829786) (lf 17044108140563) (lf 17044108140563)) (lf 4094074931) (lf 119311441666201) (lf 3506479)) (node (lf 121506572181645) (lf 139100906021045) (lf 1585320401323032608) (lf 3244397)) (node (lf 8265006124671490523280) (lf 15638077641) (lf 132507057873069) (lf 10940022812)))) (node (node (node (node (lf 873787397950750854) (lf 102265185058846) (lf 873787397950750854) (lf 873787397950750854)) (lf 1876137) (lf 5436448843) (lf 16175177961)) (node (node (lf 96217938927759) (lf 136351925076026) (lf 96217938927759) (lf 96217938927759)) (lf 11745452199) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 32437673615379) (lf 16108003440) (lf 32437673615379) (lf 32437673615379)) (lf 2040001) (lf 990912328639266970) (lf 3195205)) (node (lf 1318945) (lf 175926222913568) (lf 1908965) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 12482723875) (lf 84122371432583) (lf 84122371432583)) (lf 1450153) (lf 5436432399) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 14362894422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 5839151127) (lf 3457297)) (node (node (lf 120407060603019) (lf 133057014022256) (lf 120407060603019) (lf 120407060603019)) (lf 103916399648939) (lf 105180088500219139439820828) (lf 3359063)) (node (lf 53330676293661) (lf 1745091) (lf 136905372803273) (lf 119856431841296))) (node (node (node (lf 10403029131) (lf 16241279011) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 132506252353741) (lf 9150688575524852891828)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 63225878454323) (lf 53332287332377) (lf 3178789)) (node (lf 51129237069837) (lf 68723570860077) (lf 139103053717661) (lf 3490145)) (node (lf 106113677893785) (lf 109964519030918) (lf 15772442795) (lf 13087473688))) (node (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 133605361361107) (lf 16712114393)) (node (node (lf 10256777027746147745798) (lf 128657491050586) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 11363716799950764785684) (lf 136904298930377) (lf 3326259)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 123709622460577) (lf 3375473)) (node (lf 811043) (lf 15638012041) (lf 139104396091597) (lf 10469531676)))) (node (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (lf 1026919682631073954) (lf 5436448781) (lf 1990771)) (node (node (lf 783705509597364358) (lf 117660629778496) (lf 783705509597364358) (lf 783705509597364358)) (lf 1450033) (lf 16443416787) (lf 3227907)) (node (node (lf 50031738740763) (lf 16644874360) (lf 50031738740763) (lf 50031738740763)) (lf 12953493657) (lf 1810525) (lf 3342661)) (node (lf 53328528793629) (lf 1597507) (lf 7047274567) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 14362001443) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 183623811121166) (lf 68727597867061)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 118761685926086) (lf 3211543)) (node (node (lf 102815008776331) (lf 138554706460786) (lf 102815008776331) (lf 102815008776331)) (lf 846779546229620890) (lf 139103322218715) (lf 3277145)) (node (lf 53330676293649) (lf 1745101) (lf 1117020815994978472) (lf 128652524994576))) (node (node (node (lf 13624270987) (lf 16912449571) (lf 13624270987) (lf 13624270987)) (lf 8633859947400709554314) (lf 123709085524113) (lf 991335)) (node (node (lf 15944596496403) (lf 14362124374) (lf 15944596496403) (lf 15944596496403)) (lf 16308936883) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 68723839311917) (lf 9298167940976811344028) (lf 3342691)) (node (lf 123708011454621) (lf 5973352521) (lf 68726792478797) (lf 15369175064))) (node (node (node (lf 1171471) (lf 105565599039546) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 133605361344659) (lf 68727329235005)) (node (node (lf 10330573015638421438472) (lf 138553095848026) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1548469) (lf 9150562459341049888920) (lf 3506491)) (node (lf 1302559) (lf 139101174472861) (lf 123709555343520) (lf 3482023)) (node (lf 1859747) (lf 58829979623499) (lf 8855504637150434525356) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21924a1c479097d 0x1eba4a2c2af0572 0x25164a287ab055a 0x242c4a3c44b0875) (w 0xfb41e249499272 0x25363d086ca9297 0x13743f0494f8e12 0x254e3d0870892a3)) (q (w 0x1f924aac94f0729 0x255e49c890709ba 0x6ac4acc11f0305 0x256e47e8831112e) (w 0xe5c388c6ad0e21 0x24ac4a8890292bb 0xe5c355870e92a3 0x4241a1495f8da6))) (q (q (w 0x1e363c7878c92c3 0x14024b1c11f1111 0x13bc1e2496587da 0x25a63d086e892cf) (w 0x25ae47a811f111d 0x1bea4b6c94d0e9d 0x11543de46fb8f42 0x254c374496f924e)) (q (w 0x25ce23c851492e3 0x1dda4bac4231295 0x1ab436a49778f42 0x1c643c5876e8dab) (w 0x1ae22f3c3b10bce 0x25a43bb46b98eb2 0x25ee156839692f3 0x25f647c85271011)))) (q (q (q (w 0x25fe376877f0da1 0xc2a4c0c34f1011 0x198447149838442 0x199c47549858cbe) (w 0x6124c3c9851256 0x262e0d58989823e 0x1ee24c6c2490515 0xe5a4c7c1ab034e)) (q (w 0xba400b49918e12 0x7440c9499383fa 0x265e32f88f4932b 0x1b5c379c7910de5) (w 0xe424ccc20b05b6 0xc0c32d499b86a2 0x18fc1aa8682933b 0xaa42d98610933f))) (q (q (w 0x268601380428553 0x268e1f283ed098d 0xf5a4d2c02f0459 0x25fc0c249a787ca) (w 0x6141a489609353 0x1aa438486d10726 0x1ba637486ed0d5e 0x258613882750d1d)) (q (w 0xcbc4d5c6fb0e11 0x6ac1a889ad8726 0x26c60e98192935f 0x2284451853f1165) (w 0x15f424d89749367 0x25d628d85190af6 0xec43a5878b0e31 0x253c0c345378a6e))))) (q (q (q (q (w 0xda444c49b5872a 0x13e42bf43699166 0xdfc1ba887e936f 0x1e643a8436986d2) (w 0x63c40a49b98f2e 0x22dc42080169377 0x26fe3578794937b 0x1c3c4e0c7590ead)) (q (w 0xe544e2c56f1387 0x1cae3bf872a938f 0x1cb24e4c45d0afd 0x1bbe377872d8eb2) (w 0x15ba4e5c28d087e 0x1e6438549cd92da 0x1e843a049cf8f2e 0x1bfa4e9c74f13a3))) (q (q (w 0x1e6437e49d58d56 0x1d1a4ecc6cd13af 0x211400b49d593aa 0x27443ca48459176) (w 0x218446c801693b7 0x227441d801693bb 0x212445f80169077 0x220c41c80169093)) (q (w 0xec4353871e9073 0x15341e249df8dbe 0x13944b349e18aa2 0x278e4e1839492cf) (w 0xa34376c6a90dd9 0xe1434749e58e1a 0x86c10e85990b36 0x53c006814c93cf)))) (q (q (q (w 0x4400a8148829b 0xf144258016829f 0xeac1d685149097 0x27ae16a833093d3) (w 0x27b62cc859b0d19 0x1b2a39bc7a10e6d 0x1ab437846cb92ee 0xdf415d839c8de3)) (q (w 0x27c62a383c493df 0x1e5a39bc7370e9d 0x1aac36949f38f32 0x2384420821e8d57) (w 0x210638a83b08da7 0x27d62cc859b0d1d 0x21864918861043d 0x27de40f86611061))) (q (q (w 0x1a9e10586a70dbd 0x18c236fc13b031d 0x27ee2ca89f98b36 0x1d3a4fec05d068d) (w 0x50c0ca49ff92d2 0x7e40fe830a9403 0x281604c81949407 0xeb42644a07827e)) (q (w 0x19143184a098752 0x26fe4df87269417 0x1c9a506c9e50729 0x28463a78a0f8f42) (w 0x1e643a14a13887e 0x285e39586d0942b 0xb1c1ce4a19887e 0x3b250ec37d1437)))))) (q (q (q (q (q (w 0x5c618284ab02e2 0x203a50fca19030d 0x2012510c351069e 0x2252511c88f069e) (w 0x21f2512c80b069e 0x61a513c7f106c2 0x21a400b4a2992be 0x280c00b4a2b906a)) (q (w 0x3b2516ca091407 0x28be06984ab02ca 0x28c62ca859b0c5d 0x1394519c4750985) (w 0x28de0fc822c946b 0x28e6333866311d1 0x223c414810f1009 0xd9416e83409477))) (q (q (w 0x28fe354877c947b 0x14ac4774a418c2a 0x1d92521c7ff121a 0x92419947658f42) (w 0xaac1cb47a186b2 0x291e4f28396948b 0x1302524c1c1031d 0xe4a525c3a9075a)) (q (w 0x8ec1fc4a4d939e 0xe2617f8388949f 0xd0a300c5990c01 0xe4a528c2f905fe) (w 0x26ac1984a538e12 0x1a6252bc39314ab 0xc36b8a598f22 0x90c1258a5b8416)))) (q (q (q (w 0x2976124828e8487 0x297e14589710729 0x1a6634d86990005 0x1a0a34dc9f30ef1) (w 0x9bc1304a618c6e 0x1bf43cc86ea94c7 0x29964d583328dfb 0x299e44b824910f5)) (q (w 0x162a356c6ad0e01 0x1e522c5c1ff0b2a 0x25dc39347018df6 0x1df4354870c8e4f) (w 0x1df62f5868c8d53 0x195a2a1c54313e1 0x1dfc3b44977894a 0x29a612485c893e3))) (q (q (w 0xa2a3b3c7990ecd 0x12a4349497992f2 0xeac1d6851c94d7 0x1c543c8873094db) (w 0x1c8e3c887228e63 0x2ea537c1d3031d 0xaac3e04a7187ea 0xa141568a7390ee)) (q (w 0x29ce4a28a7294eb 0x147253bc5dd0d0d 0x17743094a7988f2 0x29f629e83c494f7) (w 0x132253fc3590fe9 0x128c1e24a81805e 0x2a1625283c49507 0x2a1e27084e70789))))) (q (q (q (q (w 0x15f2544c2770709 0x3640a84a8b838e 0x2a3e27b83c4951b 0xca2548c2d50615) (w 0x2a1c2634a938426 0x2a5e24e83c4952b 0x2a6633d83030cb1 0x29f254dc2fb0709)) (q (w 0x18dc33d4a9d8a76 0x8ec2de4a9f8b52 0x8cc51b4aa18cf6 0x35c552c30b1547) (w 0x1f3400b4aa7831e 0xbfc1ce47cd8fae 0x1abc3ca86869553 0xc52c87148d5f))) (q (q (w 0x18242c447158762 0x1a24183865a94b3 0x130c24e857a9557 0x8361068016955b) (w 0x2a62557c45d0789 0x642558c67b0b36 0xb941854ab3811e 0x15fc215857a956b)) (q (w 0x2ae61728346956f 0x15ea4efc9df0415 0x1a3255dc57d07da 0x1ab41984abd894a) (w 0x236c08a87fa957f 0x23c0e881909583 0x16262ca85889587 0x15824f1c9e30ad9)))) (q (q (q (w 0x15c22afc55f077e 0x1d643c0456188aa 0x2b1623c84c28f03 0x146a563c007013d) (w 0x131a564c547080e 0x12a43174acb92ce 0x2b3e23b8519159b 0x19ea568c1cd0dbd)) (q (w 0x19ea2ddc5bb09da 0xf9c261423b8476 0x10cc05a4ad38992 0x109428c4ad58856) (w 0x3cc0c14ad78a3a 0x2b6e172863495b3 0x1c5256ec7990d99 0xcca201c3fd0806))) (q (q (w 0x43c56c8adf93b2 0x2b8e27484c295c3 0x104a572c27f0d19 0x2b9e28c851500c6) (w 0x195a574c3610725 0x119a575c2fd0c56 0xeec2bc857b03ba 0x1abc3a04aed877e)) (q (w 0x28442b546af8a0e 0x1712577c44b087a 0xfac0214af18bba 0x2bd611c8af38052) (w 0xf123a1cadd0e85 0x2a3a56ec4f909ea 0x115c5574a8f89e6 0x1004088850a955f))))))) (q (q (q (q (q (q (w 0x1da43bf874495ef 0x10042e585070ed3 0xbf4183834095f3 0x2bf64b6857095f7) (w 0x2142268aff830a 0x2c0e08781829603 0x2c163d1819b0f91 0x2ec05b80250085)) (q (w 0x2c26292850a960f 0x2c2e28489d30ad9 0x1d5a586c1c90325 0xb9431847818f02) (w 0x16b4229860e961f 0x2c4e22586129623 0x15ba58ac12f0321 0x11e44364b178896))) (q (q (w 0x23c0e4818a9633 0x15c4508843a8317 0xbe42f7821e9637 0x60a2f7c23b1542) (w 0x17bc3194afd95fa 0x183a2f7c64709c6 0x97455c4b1d8896 0x21ec32f8872963f)) (q (w 0x2c8e26e856c9643 0x21ea592c66710d5 0x1d442b64b278cbe 0x20d42f78b249653) (w 0xec22f7c87310e2 0x17bc593471f8e3e 0x273c34345ef90e6 0x2cae1a881bd0726)))) (q (q (q (w 0x10ea30dc61b0cf5 0x25b40c14b2d8886 0x2cbe3888ae892db 0xd643f84b318eb6) (w 0x2cd61a888649667 0xcc2598cb310ad9 0x199c4394b3786b2 0xd044314b3990d6)) (q (w 0x2cf61a483591677 0xb7c10f831b164d 0xf1443985f5106a 0x2cfe43888690bde) (w 0x8e419280bb1289 0xa7c43d8649043e 0x183c30981970b56 0x1d443bc844b0ade))) (q (q (w 0x18dc34087970f32 0x20d42928b3f0c66 0x10d42fa842d0bb6 0x21f42f6887310ee) (w 0x21a42f783c50be2 0x13a455045ed90e2 0x2cfe27485788ef3 0xbf432d8b41964a)) (q (w 0x17343174b4390e2 0x17b443788731686 0xf142f88431085a 0x17b62f7887110d2) (w 0x17b62f685cd0c69 0x109c2f6851510d9 0x21a42f783c50862 0xc6c10f45ed90e2))))) (q (q (q (q (w 0x17ba5a1c2df0bdf 0x17345a186310c92 0x15ba2f7c871106a 0x6ac2848b4393a6) (w 0xd4459d4b45823e 0x17d42f74b3b8692 0x17d62398b248bdf 0x21a443885ef078a)) (q (w 0x21cc59388730bda 0x17be23c8b248bdb 0x2d1e218842d0af1 0x2d2632482df0c61) (w 0xec25a5c44b0ad5 0x1d445a547198e32 0x1a023cbc7970f32 0xd0a5a5c60f0d36))) (q (q (w 0x127c33d4b4d860e 0x2d4618b8864969f 0x2d4e172886306a2 0x1322205c40b0bb1) (w 0xe4a5aac86907ae 0x1d5c3ac870f16a6 0x6f426585250ad6 0x2d4e26184f10f9e)) (q (w 0xd245abc70f0725 0x21f43ab868f0eb2 0x21940de8b530ae2 0x2a041858677062e) (w 0x1f3c26585ed16aa 0x21dc22584c309e2 0x2d56067850896a7 0x15ba5acc6450d19)))) (q (q (q (w 0x2ba44324b5b8e9e 0x1f3c0d88b5d862e 0x1d6438784c309e2 0x112c265856b0eae) (w 0x150c3f8887d0986 0x101c28a851f0a92 0x21a41e28b5310da 0x21ba3abc87710e2)) (q (w 0xcd23abc75715c6 0xdc0594b53823e 0x74c513886496bf 0x15e42bf855316c3) (w 0x15ec0e38b6096c7 0x14525b0cb630856 0x2c925b1c4070a7a 0x1eaa3abc8730eae))) (q (q (w 0x47c2854b6583ba 0x113c5b2858096cf 0x1c741d84b658886 0x2da620385148e3b) (w 0x18bc31a82fd0cb5 0x2db60e98ab696d7 0x18144398757164d 0x4a404980168eaf)) (q (w 0x1fc43d5812b0326 0x6dc0df89bb102a 0x21a441a81970356 0x10f4508856e96df) (w 0x1cc639883b096e3 0x130a509ca130ae1 0x1d643a34b7389c6 0x1d5c5b98b388e8f)))))) (q (q (q (q (q (w 0x2dd625185148eaf 0x1d025bbc1470a39 0x254e1c9874192a6 0x130a5bcc4e10985) (w 0x15343464b7b894a 0x1494346887c96fb 0x1d5c5934b7f8a3e 0xb54197475790e6)) (q (w 0x2e0e08485089703 0x2e162be84a30afd 0x64a5c3c7010d09 0x8b25c4c18f00b6) (w 0x2052116c30b0466 0x1de45934b8b832a 0x2e3643888730c56 0x131c185802f0459))) (q (q (w 0x2e3e0428184845b 0x8b25c8c3c7087d 0x13a4593422d906a 0x1d5c59c8b8d045a) (w 0x61241ac60510e6 0x162a5c6c0851432 0x8d44d0458b875e 0x16260ff85889343)) (q (w 0x120a175c1fd05d5 0x166c32b4483875a 0x19662cd86588caf 0x982243c3ad090d) (w 0x7ec12f426183f6 0x10461d5841084bf 0x1212240c3ad0901 0xea41eb4485875a)))) (q (q (q (w 0x19562cd865487af 0x196a4cec59b1339 0x7ec131465b8b36 0x17fe2cc85fe84c7) (w 0x103a209c3ab0825 0x165c2de440f8756 0x180e2cc86028b7b 0x29ca2dfc5970b7d)) (q (w 0x166c4bb4a73871a 0x298e0fd8a6292ef 0x2baa52cc1ff14b1 0x12a45554aeb8b36) (w 0x26960fc89a49557 0xf4a321c5930c85 0xe8c20243d38742 0x163e2c785b4880b))) (q (q (w 0xb6a2dac5930c81 0x16442f442db83ea 0x17962c885e48bd3 0x892237c3a508dd) (w 0x7dc2c341f183e2 0xea61d489a6844b 0x2bb22c3c1f51331 0x7cc12146418a9e)) (q (w 0x90e1d1840283e7 0xa201c6a30005 0x1a7400146a38d4a 0x1a7e34f80028d3b) (w 0x342001c6a10005 0x1b5c10540d18d76 0x1a9636c820a8d43 0x82a35dc6db0415))))) (q (q (q (q (w 0x1be417b420b8dba 0x1b5e38b83b085ef 0x1b1a1d8c71b0761 0x1e3c06846c78f32) (w 0x1ade3bf86b681a3 0x1b0a364c7590d91 0x1e4439046c38e26 0x1af63c886bc8db3)) (q (w 0x1aca36dc7910dc1 0x1e4c34e46b38f26 0x1a963c986a48d3b 0x1a7a36bc7930dad) (w 0x1e2c38c469f8f16 0xe3ba80028dbb 0xec235dc7750d75 0x1d3439943b18eea))) (q (q (w 0x100e3a684028dc3 0x1b9a37cc74d0e39 0x1c1c37b46e78e0e 0x1c1638387048def) (w 0x5a351c7070d45 0x84400b41f983f2 0x7fe0ff80168423 0x5a0fdc1fb002d)) (q (w 0x83c00b41fd83fa 0x1c1e4098016841f 0x5a389c84f002d 0x215400b471790b2) (w 0x1c6e3f780168e33 0x5a38ec85d002d 0x1ea400b472190a6 0x26004821e802f)))) (q (q (q (w 0x87a007c00f043d 0x20f410f40138026 0x16341d38224843f 0x1cce1d78588844b) (w 0x2baa3a6c59514b1 0x166c5554759893e 0x7fe1d781fe8eeb 0x1c1a10fc8c1043d)) (q (w 0x23143894707903a 0x1c5e46887168e27 0x1c6a38cc8cd0e31 0x235438e471b8ff2) (w 0x1c8646487208e3b 0x2b8200bc7b3002d 0x6a4580477f8332 0x1e3e50a87288f17))) (q (q (w 0x2ce23c8c115166d 0x21a443883c516f2 0x21c41e288730bea 0x1c0434145f590d2) (w 0x9c51b47018662 0x1e66015830a8f27 0x1ea6007800903f9 0xe4a3d9c4010a19)) (q (w 0x4543f847ef869e 0x147c2a985091027 0x213e2748b24907b 0x21a4429c5890c5d) (w 0x1c445ae4855906a 0x65c20085070e92 0x154c3f8851f156e 0x21f423484570af2)))))))) (q (q (q (q (q (q (q (w 0x2a8422b857913c2 0x21d42fa886910e2 0x2c8442a884f106a 0x182a42ac86d10e6) (w 0x130c592445788ae 0x2c84439884f10e6 0x154c599868490b3 0x18412f485d8a3e)) (q (w 0x26660038aa49193 0x20541388b6d0715 0x4240888ab90686 0x1840a549a78fe2) (w 0xd245b08b3d0686 0x14244e887950d0a 0x9c412f49a7934e 0x36452cc3470686))) (q (q (w 0x21b44d38aab801a 0x1fc428f887d08d2 0x1c441ca49a78aa6 0x1e544e8883c95c3) (w 0x21b44d3886310ba 0x172241ec87d08d2 0x1aa4309485d865a 0x115c2bc49a7872a)) (q (w 0x2c843248645107a 0x18ac31b88350bea 0x2c8222bc85510b2 0x115e4398457109e) (w 0x14542118b41164d 0x17d42f7853d10e6 0x2b3222bc87308ae 0x127c31a45ef893a)))) (q (q (q (w 0x285c0c245f58c62 0x64241ec441106b 0x1d0c286484f8212 0x1a4413f85fe90ab) (w 0x1a9a566cb7d10b3 0x276c285435f86be 0xd6429581150d0e 0xf3c1e4871495d7)) (q (w 0x2c061bd839c95db 0x2c9e1a886a90729 0x1fc2599c52b15ed 0x36c2414b3796ca) (w 0x2d062c18634967b 0x154c22c81dd0af9 0x2d8602e825e96bb 0x3c00980091455))) (q (q (w 0x2d9623486329457 0x113c3094b9385aa 0x20d641a843c972b 0x1c0a84b97810a) (w 0x21422788349733 0xb542348b409737 0x17742008aea9683 0x2e7e1b58692973b)) (q (w 0x90a5d0c9f30d09 0x1c441c9424388da 0x2e964ed85089747 0x100434089bf0875) (w 0x273c34249bf8bba 0x177420086ae939f 0x2e9e3a185088d5f 0x2ea643c866310e5))))) (q (q (q (q (w 0x2e943424bab88ae 0x2eb63958440974b 0x1e7a5d7c4010a0d 0x188c2844ae195c2) (w 0xe4a5d8c6850f22 0x2ed60c18bb3929e 0x1dc25dbc1dd1289 0x15e25dcc5e50df2)) (q (w 0x24c0c94bbb88ce 0x2efe0e68192977b 0x277a5e0c10f171d 0x1a0a2f1c5e30bc2) (w 0x18645a74bc393e6 0x216642c868c978b 0x193c3464bc78c9e 0x2f2e1fd85149793))) (q (q (w 0x2ec629581151761 0x2f361cb86a90c29 0x2f3e088852b0a11 0x26625e8c31305a5) (w 0xc1c32b499981b6 0x5e406980ea97a7 0x1a4a5ebc17d17ab 0x17a25e9c68d17a6)) (q (w 0x28aa5ecc5c504ce 0x6dc4f14a2b90e2 0x1cc6398846e97b7 0x15aa5eec469175d) (w 0x15641e24bdf9382 0x11a42834be18aae 0x2f96353877297c7 0x2f4c55ec4a31579)))) (q (q (q (w 0x2fa60de839297cf 0x141c1e38469097d 0x11a42844beb928e 0xe725f7c10917db) (w 0x1fc41bf8bf1859e 0x6ec0d888650f56 0x1d725f9c197037a 0x334112846f0dc2)) (q (w 0x1d9458485070b8a 0x1b86340879513a2 0x2fd632584730c5d 0xb7c5fbc64d0c61) (w 0x2fee213841297f3 0x14e636e874b0a71 0x10fc21d804d0809 0x10a621480b28e97))) (q (q (w 0x15b25fec3c7098d 0x15b25ffc6851372 0x1d6a600c3931386 0x30161a88c039746) (w 0x301e0a3840d0a35 0x97a604c6370c61 0x2f6a605c34706e6 0xc1c32d4bdb869e)) (q (w 0x303e4e68182981b 0x974608c1350689 0x3056557857c9827 0x2aaa60bc5db0c39) (w 0xad41c84aab81b6 0x1a1431f863d0bc6 0x178430745e38d0e 0x13842bd4447888e)))))) (q (q (q (q (q (w 0x11745d5463d982a 0x28545e7445d8af2 0x104c28d463f8d9a 0x121400680d91833) (w 0x160c6044c1b95ce 0x2e9e5d381829813 0x30762a485450789 0x26ea60fc3e91531)) (q (w 0x1c8c42049bb832e 0xf5426347238e96 0x10f439386128e97 0x15bc4dc86869843) (w 0x1a32611c53506b2 0xbe41754c258bee 0x132c2b84c278616 0x131c03f8b909853))) (q (q (w 0x138c1e24c2b832a 0x13342b54c2d89da 0x1c942024c2f8a5a 0x30ce2548a989863) (w 0x252e251842b1295 0x30d61dd85b71531 0xe5261bc3510725 0x2f2c58d4c3986a2)) (q (w 0x2f2e26583c7097a 0x30ee2f983730d25 0x17c4349833b0bb1 0x2a6219dc4071592) (w 0x30aa564c3bb07de 0x251a5f7c4c317de 0xc2a61ec4bf078e 0x2a7c3074c3f85c6)))) (q (q (q (w 0x27cc3aa8a3f0d02 0xc1c32c4a9f8ea2 0x283c4e88bee9883 0x17cc1c1869297df) (w 0x2eae1dd8baa9887 0x1962593cb270c29 0x28aa622c5bd042a 0x1a4a623c3810706)) (q (w 0x14ac59b4c498bfa 0x25743974b378a3e 0x90e23582429897 0x1a42235c35113c5) (w 0x147c29387f1188e 0x31364e9850a988f 0xcba627c6770c61 0xb944318317166a))) (q (q (w 0x176411f8c4f05aa 0x2e2a59ac4ed0bda 0xc6c51b811f0056 0x18b455c830b10c6) (w 0xfec0848b350bae 0x1ab44e885070a12 0x112c2b5875b0e9e 0x11a4265860510ee)) (q (w 0x199c43584ed0eae 0x14945d48b2110e6 0x21ac27687571632 0x2c845d488730cce) (w 0x1d5c1f484be9633 0x15bc5b78b50966b 0x8b25a8ca150ea2 0x2fbc5ad422d85ca))))) (q (q (q (q (w 0x218c08f88151376 0x2d442848109045a 0x21dc2258b3508d2 0x21f42928b190c0a) (w 0x21cc5928b211752 0x26ee5268684845b 0x293617282530681 0x26ec1a4835110c6)) (q (w 0x219451587cf037a 0x192418b831b063a 0x1494116867b0c6e 0x21f458c8ba91642) (w 0x2ce423c8b34845b 0x11fe23f863496a3 0x21b45adcac51671 0x21bc43e8b19045a))) (q (q (w 0x204c585422d9752 0xdcc0de855910c6 0x2d643478b7f08d2 0x1d5c3e78a2b10ca) (w 0xc4418d83170be2 0x21ac61684ed09e2 0x21a426588730cce 0x15723abc64510e2)) (q (w 0x2cd455084730772 0x2d6434786050706 0x21c41888a2b0be6 0x1d5c11d867b0a06) (w 0x199c435864510de 0x150c5ac475790e6 0x17b643888690bda 0x19ea409c4ed1671)))) (q (q (q (w 0x21b42f6881316a2 0x2ea411686450eae 0xd444a9422d9642 0x21942838863037a) (w 0xc5c23482e50bdb 0x2c845d4862f0c62 0xb2430e47578a4a 0x1d5a58cc5fb1027)) (q (w 0x2c8427887cf0cee 0x21d443485890802 0x21bc116887d1672 0x28545f98b288eaf) (w 0x11a426585070c16 0x2dfc2fb860a966b 0x21a42c4862f166a 0x15c259ac8750802))) (q (q (w 0x2cd43e74b519386 0x21c44348c2d09e2 0x2ce45d48b210c8a 0x1d5e437822d0eae) (w 0x11a417285ed0f9d 0x18bc318831d062e 0x17b62928b211752 0x2cd650789d117d5)) (q (w 0x112c2ee860f0eee 0x17b25b7c5250802 0x2c8443485890cea 0x141a2f6c8750802) (w 0x1e5437089d10916 0x2a7c340859f0ad6 0x112c2ee8b6f137e 0x1b8625785250802))))))) (q (q (q (q (q (q (w 0x187439585a31659 0x9d4137874515f2 0x11a459d8507047e 0xd444318adb05ca) (w 0x1f3c43281bd1376 0xc6c18e83171456 0x1b8443b88730b12 0x21a433d86370c92)) (q (w 0x10045908ba90c3e 0x21f42f6852510ea 0x176c34745ed9672 0x28fc1c9860f0692) (w 0x15bc3ad87550e22 0xc5c3e78865037a 0x19ec2d4844b063a 0x1b865908ba90c8a))) (q (q (w 0x1d245f983491745 0x141c3e788650d1e 0x11a418e83170bee 0x16245fa862f078a) (w 0x21a437088770b6e 0x19ec43a840110e2 0x2c845d485ed0c8a 0x191411d8c471672)) (q (w 0x2c845d487570bda 0x214a2f6c22d10de 0x214a370c8690ce6 0x1d444f986810c6e) (w 0x1d5e22585dd0ad6 0x10ec4dfc3c70991 0x11e42b5874f141e 0x109c28a4b2d9752)))) (q (q (q (w 0x2c645154b3b8862 0x113430e87ab059a 0x170c3404a2b8886 0x1d4435689f3066a) (w 0x28ac2b58b2d0eb6 0x18d416a82e510c6 0x214c31b86490b12 0x21d4370875710ee)) (q (w 0x2cec56b81090996 0x21a44388b21185a 0x2d622c4cba908f2 0x162443e87578a8e) (w 0x21a423c8c2d1676 0x2ce45d48b2110e2 0x17b4436822d10de 0x21d65e584c88b13))) (q (q (w 0x21dc42986491455 0x69437088750896 0x2cec3e7812f102a 0x11e461684f10a32) (w 0x1daa370c87110d2 0x9e40be48539382 0x1fc43708b3890eb 0x2c845d4887d0a6a)) (q (w 0x17b4436822d10de 0x30b2116c5890a3e 0x2ce4370c4791676 0x162428f822d16b2) (w 0x21b4590887110d2 0xd0a116cba90bda 0x2d6c5d4458985ca 0x8b62f6886d045a))))) (q (q (q (q (w 0x17b661686e10ead 0x21aa370c5f90d1d 0x2eda3abc667098e 0x2cfc2bf856303be) (w 0x18bc59e86308fe3 0x21cc1f4875690d3 0x2ea4116845709ee 0x7742b147579642)) (q (w 0x131a437cb3f0afe 0x10fa438c45709ee 0x205438880850e5e 0x1eac0cb81c7072e) (w 0x1fc4437857f0ac6 0x21c41e383e5167e 0xee45d5831710ca 0x8b45d4845709ee))) (q (q (w 0x14223f8cb391642 0x289c4dd48158302 0x13dc562486f90ca 0x289e59c887188ae) (w 0x2ea2515c1971375 0x8b43f88b21144e 0x7740f3886e944f 0x113c3d5857f032e)) (q (w 0x18dc43e8a270886 0x115c27b87570cf6 0x1d5e5908ba9045a 0x26ec1a8858910c5) (w 0x58c0ef816d10ca 0x1eae0cb822d1752 0x2c8411688711751 0x27243d58563164a)))) (q (q (q (w 0x19ec31b887308ba 0x2eac3ab88770b6e 0x2ea422b84f70772 0x1d5e43e8b21045a) (w 0x21f44368b370fe1 0x8b422b84f70eae 0x11723d5cb211752 0x1eaa22ec45709ee)) (q (w 0x147c22e887716b6 0x2ea422b84f70eae 0x131a22ecb21045a 0x1eae33d875787d2) (w 0x115c27b845d0c8a 0x2c945908ba9045a 0xd645d8422d90e6 0xeec3278aa088bb))) (q (q (w 0x218e2f9868e8fe3 0xf12432cbc70789 0x184a436c5431792 0x307428d486f8f02) (w 0x21ce1dd855c90e3 0x21de15882b50d4d 0x1e1c2da487d872e 0xbd424a87878df2)) (q (w 0x289e0a38b1e85eb 0x18ba590c47d0985 0xbd43404b258c8e 0x25743ad42f58d0e) (w 0x2cde1748346965b 0x18c254bc425152d 0x126c2434b3985aa 0x2d6e1df85fe967b)))))) (q (q (q (q (q (w 0x11542b087810c29 0x2dfe4c9834296df 0x27825c5c9d50665 0x2ea62bf857d09ee) (w 0x19625d5c72d0ed5 0x21bc2b04bb1894a 0x454284486f88aa 0x2f1e4e08b16976f)) (q (w 0x15c2235c52508d5 0xd3c6014bc9965a 0x2fae11f828a9797 0x2cc25f7c4eb098d) (w 0xa1404f4b318a6a 0x311e507843e97e7 0x283c5c8cb91098d 0x314e03081fa98a3))) (q (q (w 0x271629289c51871 0x142a62ac3590d0d 0x9741a34c578802 0x316e3548a7a98b3) (w 0x3002135c26b0d0d 0x25c41454c5d89ba 0x45c08d86a292e3 0x31861ae839298bf)) (q (w 0x318e15082a50d41 0x31961a88a651871 0x319e08c811d0805 0x31a62a9854f0789) (w 0x2f6a635c41d0bd1 0xd2c1c94bdb8a4e 0xa84152820a98db 0x31c609c834498df)))) (q (q (q (w 0x18ba639c5271615 0xd1263ac4a50936 0xaac4e24c7786ea 0x31342b54c79837e) (w 0x126c2414c4d823e 0x33e067858698f7 0x64253ec4a314f9 0x10042e54c7d838e)) (q (w 0x32064e9850698ff 0x284421e4c838ada 0x2c02643c56d190b 0xba41a14b01858a) (w 0x5e4069817c9913 0x8f41fb8b0681a7 0x9ec349423d8176 0x192431843f784ee))) (q (q (w 0xb42634c8b85c2 0xd02647c193191b 0x1e82648c34501ae 0x4440c24c93822a) (w 0x41411c8044992b 0x4162a18518808b 0x2a82619cc330cf5 0x25e254cca99188a)) (q (w 0xe524bcca7b0492 0xbec1c54c4594ca 0x326659e84c6992f 0x130c64dc3e707ad) (w 0x327e23d8c9d8992 0x18d2650c4790c69 0x328e23c862f05fa 0x329615c8c5b1871))))) (q (q (q (q (w 0xe52653c1bd0fb5 0x180a654c34f0366 0x1bf419746038862 0x32ae5518c268dfb) (w 0x1a4434784310ab9 0x32be265867a995b 0x296e1d3858d14b5 0x2dd2658c3f30ead)) (q (w 0x1a246204b758baa 0x9d414080669883 0x130c0168c9a9967 0x19e430e4c9b8992) (w 0x32ac0158c26996b 0x1bf637e828e996f 0xd0a65cc2ab1871 0x127428d4c0b9816))) (q (q (w 0x12125bbcb77090a 0x8845484cbb893a 0x19145be88689523 0x32f62ee868296fb) (w 0x37e08980df02b9 0x22a2089c645161d 0x330644f8cbf8cce 0x330e4738667124d)) (q (w 0x3316043808d0f4d 0x18521e6c3cd087d 0x113c3dc4cc7889e 0x321664285709993) (w 0x1eba665c3610ffd 0x333645188190352 0x333e40f86671051 0x101e203853d0a35)))) (q (q (q (w 0x2022668c12d031d 0x334e449882d021e 0x158a66ac5350ad9 0x335e2bc857f02c6) (w 0x206266cc44b0879 0x2438b4cdb811a 0x2266ec91b001e 0x20e266fc2c10576)) (q (w 0x3386446800f0012 0x64a671c143068d 0x4f40c74ce58136 0x33a63c7843c99cf) (w 0xd12670c01319c1 0x12742434ceb827e 0x3c3834ced8a22 0x10f2677c8270012))) (q (q (w 0x1c9e2008a7b0e4e 0x33be413801319dd 0x6cc2958ae114ed 0x12a432b4ae186c2) (w 0x4c41d4cf18d1e 0x33ce4538009001e 0x267267ac22b0615 0x20ea67bc6310bea)) (q (w 0x64a67cc0990136 0x33f62618cfb8206 0x33fe09d813f1075 0xdcc2f98cf11875) (w 0x34060e48bbc99e3 0x104a681c49d0905 0x195a682c51d15ae 0xec0834a6b94d6))))))))) (q (q (q (q (q (q (q (q (w 0x341e06b830a8077 0xa72684c09f0329 0x343611b8d0b8466 0x203a32aca6b0ca9) (w 0x131a535c5250a4e 0xc2c017802b19f6 0x18409d833d03f6 0x11e40a84cfb9412)) (q (w 0x26c17581c119fa 0xc3c0038cf519ca 0x7bc27483289a1f 0x344e22585709a23) (w 0x1f2268ac74d0c61 0x1f6a68bc80d09ba 0x16fa68cc8fd09ba 0x13b40224d1b9962))) (q (q (w 0x18ba68ec4c70062 0x1fca68fc4c30cee 0x10f2690c8890a4e 0x1d7c1124d23941e) (w 0x100421d4d258d4e 0x34a6200843c9a4f 0x5f2695c129031d 0x34b62a9857d085e)) (q (w 0x5a697c47d1939 0x34c604d80970132 0x34ce540802f1931 0x341269ac09b0329) (w 0x29b469a81fb08f6 0x34de12c82570286 0x141c1e38bad0e89 0x1d14395843a975b)))) (q (q (q (w 0x22b4200850d089e 0xc8419280089a73 0x1161fa80449a77 0x2a1a69ec44d0ae1) (w 0x24c5164d3f884e 0x326464d4d41811e 0x50c1a24c99805a 0x351601681949a87)) (q (w 0x23fa6a3c5d70e65 0x29ae53587fd0a6a 0x4fc0c8805d0689 0x352e30287329a93) (w 0x35362bd8ab70ac5 0x1d826a7c6450d1d 0x17fa6a8c1f10db6 0xdbc1a04d538862))) (q (q (w 0x2d9631b8b649aab 0x355e1dc83bb0ac5 0x2aea521ca6b1485 0x3643194a6b9aae) (w 0x17744154c899912 0x1a3c6a986909ab3 0x147c265857a9aa7 0x13740dd886e9ab7)) (q (w 0x357604a829c90df 0x357e22c845f0789 0x10ac4f085430ab9 0x146a6b0c4a917c2) (w 0xc744fb4d63826e 0x359601f810693ef 0x1872638c37518e1 0x35843494d678b6e))))) (q (q (q (q (w 0x198c4144d618d1e 0x35ae03181489ad3 0x1a3a2dfc5bf0c39 0x15e26b6c65106de) (w 0x10044104d6f955e 0x35ce23083c49ae3 0xf5a6bac1390a31 0x35de24384c7000e)) (q (w 0xb6a6bcc3810d21 0x1b9437a81f1040e 0xccc00e80cb0806 0x1bec144828b065e) (w 0x9241c8870912d2 0xa2c0258332840f 0x81c38489690df6 0x171a103c2490722))) (q (q (w 0x149441045c78492 0x1bd628f86928dcb 0x35ee5f083830d2d 0x35f604d822b0061) (w 0x135626884d50fb9 0x13543f484d31215 0x237426e87d889ab 0x360626e87ca9aff)) (q (w 0xbaa6c1cd07031d 0xbf617e862b01b6 0x36161dd83bf08cd 0x18243038d391155) (w 0x13546bf88ea9a73 0x35fe200893489ab 0x24226c3ca2d1379 0x1a5a6c4c7e709a6)))) (q (q (q (w 0x362e1df854d0bfe 0x1026c6c3d7098d 0x2b744e44d8f87e2 0x197c4144d918772) (w 0x4fc09d8d869b27 0x13f433d4d95832a 0xef42cd83c30b2e 0x1e9c0df88229b2f)) (q (w 0x15044ba498f931e 0x366e543857e9b33 0x6126cec08d030d 0x194c1e24d9f811a) (w 0xd3c0db89c68ca7 0x29f62738a7c938f 0x1dc6d0c3850d25 0xefc27e4da3886a))) (q (q (w 0xebc3a644fd8772 0x31062548c408e9b 0x3332676c0d919d9 0xeb454b498f931e) (w 0x2c6622d8b18952f 0x30d23d4c0130f51 0x7dc52d4c35877a 0x296e10c8cf083ef)) (q (w 0x2b9a565c00b1595 0x28c45b54ae793d2 0x1cc61d2873096d7 0x1e1a3f8c3c30fe1) (w 0x86c6bd47878b26 0x33c60818d10999b 0x368a60dc9e91835 0x14051407980f2)))))) (q (q (q (q (q (w 0x87c3d440a18142 0xba61748c888147 0x317219dc5470675 0xae457047a9837a) (w 0x31760028d0e95c3 0x17fa03cc43300f1 0x67c4074c8984ea 0x22346704d0f921a)) (q (w 0x17d432d863099c3 0x35ee35581849a23 0x5226d1c22b184d 0x223a0a4c005000e) (w 0x369e4428da58cce 0x2e626d4c3611375 0x36ae0ca8b99800a 0x1f1a6d6c9c10ad9))) (q (q (w 0x11a464e4daf889a 0x1d444f98a769b63 0x36d609788a09b67 0x33626dbc1b10fe9) (w 0x16ac4a04db987f6 0x4ac0c84dbb925a 0x10044154dbd8132 0xefc24e8bba9b7f)) (q (w 0x25c4ca4bbb8776 0x3c0098712932b 0xb0616082bb19be 0x2400780130e39) (w 0xc3418b8cdf923e 0x65215dc2370576 0xa4614982911a0e 0xa4e0058a091379)))) (q (q (q (w 0x1a12683c49f0985 0xd0a6e0cbcf13b6 0x86451e88c99192 0xb9467b436586ca) (w 0x1da63b485ca947b 0x1b826e1c5f90d25 0x2a1a6e2c5f90caa 0xc241a04dc78aa6)) (q (w 0x4c0ff4dc9853a 0x372e2ca8009001e 0x7e26e6c2dd0145 0x127c32c4dcf8026) (w 0x374e22787c29ba3 0x18e649d8639126d 0x3756406852b11f9 0x52a35dc6bb0e05))) (q (q (w 0x1c0e648834500c6 0x18ba54cc4a91531 0x42c3514dd788f2 0x36cc58b410b821a) (w 0x1a8a6ecc5351b67 0x4e428d4ddb81e2 0x29dc34d8a7a9bbb 0xd141b88dcc8d37)) (q (w 0x162c2ec4ddf868e 0x378e17283409bc3 0x1c7a19fc131067d 0x19543474de590ee) (w 0x1d6467686908cab 0x28241f38a829bcf 0x296a541c4c30992 0x37a61b382531bc6))))) (q (q (q (q (w 0x354c32a8b5b0cad 0x144e289870296b7 0x20c2381c9c11a25 0x1a126f5c8290cbe) (w 0x20c25b2c50916ca 0xc6c6e54ded8cba 0x341c32c4def8622 0xdbc1a146599762)) (q (w 0x2d365a68b0e9763 0x37c6030806514f1 0x1f7c00780130f99 0x61a6f9c7df0012) (w 0x2b943484df58972 0x3c004872095cb 0x331a6fbc9130026 0x1b445c68a3f0b3e))) (q (q (w 0x2142278989023e 0x37ee1268c909bf3 0x37f6009800903f5 0xc5c1898dcb1a21) (w 0x21c2008c869bff 0x38063318712990f 0x23ec701c66311e9 0x381e08787fc9c0b)) (q (w 0x223a704c1851312 0x198c4714e0b8cc6 0x43c4034e0d91d2 0x275c19783310492) (w 0x321a707ce090d9a 0x222444387ad0a4e 0x23ba643c8910fe6 0x169c21f4e118802)))) (q (q (q (w 0x385633189249c27 0x47c7034e179262 0x38661b583409c0f 0x24a270dc6070459) (w 0x1c7270ec6650cce 0x244244e1f8cba 0x1e8a710c00f0026 0x242a711c1b50362)) (q (w 0x47c3f64e258cba 0x25fc4c44e27822a 0x3c00b497f8516 0x38864808e209c53) (w 0x1c4a715c9ff0515 0x244400780130012 0x33760098cdc9c5b 0x1bbe14586ef0879))) (q (q (w 0x321a717c08312fd 0x1eb40da8565089a 0x2a0c28c4c878fe6 0x250a56bc47915ae) (w 0x250a1f9c3e907e6 0x1102718c3e507da 0x73c1ce4e33811a 0x38de04688229c6b)) (q (w 0x163a71cc2ad0729 0x156a71dc5a10462 0x38f60bb817300ee 0xb6c2da86f70f11) (w 0x2b402046f785e2 0x165c33d404187e2 0x251445640ad8b36 0x8dc1684e3f94ea))))))) (q (q (q (q (q (q (w 0x390e2ee85c69c83 0x1fec2a988b715b9 0x2daa722c4eb11c2 0x391e1d783ad076e) (w 0x39261b382511bc5 0x37061b0852b1b81 0x26da725c2e50c65 0x86454949b7839a)) (q (w 0x39365c5850a9527 0x393e08f80830309 0x1be2728c71117d1 0xd741af4e538a5a) (w 0x39562258a7a86bf 0x395e298852d0e3d 0x394a59cc6371671 0x740f84e538a62))) (q (q (w 0x15c272cc2890516 0xf8e229860f07c6 0x39563868a3f1ca9 0x1a0272dc08d103d) (w 0x39541ca4e539ca6 0x1a8436d8e589cab 0x178429687229cbb 0x64272fc5ad0b3e)) (q (w 0x10842f34e61812e 0x398e292856e8bcf 0x207a732c6a31cad 0x4ac5594e67823e) (w 0x26ec3368c009567 0x39ae0158ab49cd3 0x357a736c11b0d31 0x39be2bf857b0a9e)))) (q (q (q (w 0x1ed43fd8b5d15ba 0x16d63c485b49ce3 0x69c0ce8e7111b9 0x22dc47081970356) (w 0x2b023c4c1a30fb2 0x331a63ec10918fa 0x34ac3fd4e718572 0x2643da89bd0366)) (q (w 0x39ce0cb80970136 0x120a65ec6371979 0x142a241c6350bea 0x64a73ac6870b86) (w 0x18dc5d24e77832e 0x28545b24ba588d2 0x32f44724b6593e6 0x181c3048d1511ce))) (q (q (w 0x1d3c58b4cbd916e 0x39ee22a8e629cf3 0x2fc00d83df0e29 0x1a1420f80490932) (w 0x6140c1856d0ade 0x27043ca815f02ba 0x1bfc37d86c90d56 0xd6408785350662)) (q (w 0xe041c186d28093 0x15bc2ed86f482bf 0x1c3c51f89c10c26 0x1d0c57b441f8e1a) (w 0x1c5622589c68deb 0xe54384894d171d 0x2f1c3874e7d8572 0x39fe4a68184978f))))) (q (q (q (q (w 0x236a740ca1517d9 0x3a0e084811f0a36 0xa0a742c527176d 0x43c198406980d2) (w 0x2a6e13f8a9a9d0f 0x345255fcabf0eb5 0x13cc2bd4d158c8a 0x129c0be4e89982a)) (q (w 0x3a2e22a8612894f 0x15ec2be84f51abd 0x345454d8b589d1b 0x345632286909537) (w 0x1872747c6d5171d 0x13ec2188433047a 0x118c2bf857d151e 0xaac47387b503a2))) (q (q (w 0x22dc470829f055a 0x171c60486829d23 0x39b608b8e6c9813 0x1a12749c53d151d) (w 0x2a3c4e44e958a4a 0x15fc2a98a8e9d2f 0x36b43b54e998afa 0xefc2f788649b5b)) (q (w 0x150c3484e9b8776 0x3a7e32586909d3b 0xab4750c60511cd 0x1ed40ee8c149d47) (w 0x238415682ab11ce 0x118c2be4ea5916e 0x15543fd4ea783a2 0x3aa61a4834f1a2a)))) (q (q (q (w 0x34c34b865101d5 0x13cc696842f085a 0x3a642bd8a8f09f6 0xd3c3fd8555038e) (w 0x34e45b88e10692 0x3aae292811f16c9 0x23aa756c4011c99 0x3aaa757c8e90cba)) (q (w 0xcca755c11f13d6 0x10045b34e759cea 0x18dc2d48cae9d63 0x27043418b1d0ae2) (w 0x1c3438789f3147e 0xe4c657c44b0e16 0x239c759c8e50bba 0x23b41a886070c12))) (q (q (w 0x23740d58987110a 0xc4418d86d29d6b 0x3ae618e87d89d6f 0x3aee36b873d09bd) (w 0x395275aceb5103d 0x35ca72ac351055a 0x260c1474ebd88b6 0x26bc38482d512d2)) (q (w 0x9240d583510726 0x21ac046860511ca 0x2374476881f1d6a 0x147c7414ebf910a) (w 0x27040c28db9162e 0x1c24387894d141e 0x3afc47382ad072a 0x6ac75a886b011a)))))) (q (q (q (q (q (w 0x23744768351103e 0x9241974db9910a 0x8241788bb91d07 0x1a1420e84950f0e) (w 0xf7c37d89f30d0e 0x271423587090e16 0xf7e2928351072a 0x1ed416682c90da5)) (q (w 0x107614f8a5f010e 0x172c29a8437138d 0xa240e185a50ff6 0x25a43b287b50322) (w 0x1c2403f80870212 0x23741ca8a5f18ca 0x187221bc24906a2 0x19d42ed8b191ae6))) (q (q (w 0xb542fa86311812 0x1bec3b289f3065e 0x3adc1c987090e16 0x9241a888b711c2) (w 0x10dc15587b5110a 0x238c4728249083a 0x352c3028b4910d6 0x221447683510c0e)) (q (w 0x3ae220ecdb9130e 0x237420e8437837a 0x1824759441d930e 0x2214476835111ba) (w 0x271e20e88e7130e 0x2c5c4e28e5f164d 0x2704471844b195e 0x3954384870f141e)))) (q (q (q (w 0x271c43582ad072a 0xd4446e88df116a 0x239c4c3888511da 0x261c46e8437083a) (w 0x2c5a20ec89f1c1a 0x21c21e44378a4a 0x17a65f285e8938f 0x21c5f2c4010ddd)) (q (w 0x1bec5c08a0a9813 0x2e061ca87091472 0x28e432286e11d6d 0x282c16a89ac995f) (w 0x35ce28f8b16935b 0x1ccc5c04db996b2 0x152c4344b8191c6 0x397e3228e9b1a2a))) (q (q (w 0x2e041a787fb1472 0x22dc47088e30e66 0x239412488e7055a 0x340402d89bc9703) (w 0x3ace695818f0326 0x23a275ac7670b95 0x198c4e085f31b72 0x36e61ca870f1d6e)) (q (w 0xd2420fc41f072d 0xab422589871b72 0x181443588e711c6 0xc6c0af4db98c12) (w 0x3ae66018b1682bf 0x57c51c8a9b0a3e 0x261c47188b70692 0x239c44f88dd083a))))) (q (q (q (q (w 0x238472f415f8c0e 0x2f2c58b4a9b916e 0x2a6c28f87fb1cbf 0x239c0af8e0d1a2a) (w 0x36e444286070e9a 0x227c20e898711ba 0x28e41a489ac82bf 0x9244c388e30e66)) (q (w 0x2394442815f10d6 0x227c46e841d1b72 0x238c6578b80935b 0x57c43589ad110a) (w 0x227c46e8db9130e 0x3acc3da415f883a 0x6fc40f87fb0fb2 0x65c0d581b7037a))) (q (q (w 0x57e44f88dd02be 0x1b5420ec08d1311 0x1bfc355841c935b 0x2632355c11f0666) (w 0x11dc3da8ea50106 0x15044ba851903ba 0xccc084810f0ff6 0x22dc47089690df6)) (q (w 0x126437b4a9b8492 0xcc406f815d0d0a 0x1c2c37d86c713e6 0x3ada06fc52b0e12) (w 0x1ccc5be44998bf2 0x23ac32f88e296fb 0x29a62008a689703 0x21a25bec60516f9)))) (q (q (q (w 0x191445b88e11d36 0x6440e887b4995f 0x297c084807f010e 0x31926dcc35118ca) (w 0x207a733cdb91cce 0x9247338e910d56 0x181c302886b11ca 0x167430846ab86a2)) (q (w 0x1c343b28a3f15e2 0x399e2ee8c390e12 0x3a6454786411abd 0xae43da81dd16ba) (w 0x177457587fb1cce 0x182447188e50802 0x1aac47388b711c2 0x1fec56080de9ccf))) (q (q (w 0x13ec0e380df8fb2 0x19a444285790afa 0x2a3c2bd4ac191b6 0x744752c4591d37) (w 0x168414680870f6a 0x23845608443164e 0x1c244b48351116e 0xab447186631872)) (q (w 0x236c4c386ab11ce 0x221444f815f11da 0x2a840e38d569583 0x154c06f4eb38afe) (w 0x22dc4708a8f09f6 0x37e46d8669110a 0x19ec55083ef1d65 0x147c342863701be)))))))) (q (q (q (q (q (q (q (w 0x207c47186631582 0x1c2c4a689f3083a 0x21ac1568c390e12 0x236c35588e71cce) (w 0x23b41a8815f11c2 0x37e4c3889f110a 0xd446dc8e5b14bd 0xd4454d8a388d57)) (q (w 0x1aac748881f14a6 0x21ac47188e50492 0xd440af86070c0a 0x227c47680df130e) (w 0x30c42204a9b910a 0x16842d386a3088e 0x61414680c50446 0x111e156808d136a))) (q (q (w 0x39c4560c5a10519 0x15fa618c2ad010e 0x15ea6dcc57d1d26 0x11646af8a8f0a76) (w 0x1ed40e88db99b72 0x28fc223881f1862 0x91c4a68969141e 0x30e435587090e1a)) (q (w 0x182443588e3055a 0x20fc47088b50b82 0x111e2818351116e 0xcc406386210ded) (w 0x74440f810f1606 0x113c2be85370f6a 0x125c20d844307c2 0x1a0c53d86110a3e)))) (q (q (q (w 0x1bec4f98a3f14ee 0x1c24385870d129a 0x159446f88b51872 0x1774281866906a2) (w 0x261c06f844711ca 0x23b4442889f02be 0x1fea1f0ca9b11ce 0x424087897503ba)) (q (w 0x29dc16a851f0662 0x1bec51c89f3197a 0x22dc47087090e16 0x1bcc16d441b91c6) (w 0x2c0c3508331018e 0x7743fd8c6d021e 0xd440af883f11be 0x1bec4a6889f110a))) (q (q (w 0x14de752857c85b7 0x1a0c43b84970b69 0xb6c3ca8c6d14ee 0x20fc46f841b0cc6) (w 0x23942ee866906a2 0xad44768885088e 0xab443588e30562 0x22dc4c380df1b72)) (q (w 0xf8415c87b511c2 0x57c54d88e7113e 0xb6c0e8881e85b7 0xf8415c87b51b72) (w 0x238406f8a9b11ce 0x261c0af889f116e 0x18246578e0c81bf 0xcca16dc6070e9a))))) (q (q (q (q (w 0x23440f80d318fa 0x1bc4356898d00fe 0x23a42c285cb0eda 0x23945be84010492) (w 0x227c302849911c6 0x221446d80df02be 0x14dc22f89e081a7 0x107440f81d11752)) (q (w 0x25a451f8c310f6a 0xe54384870d129a 0x28e21f0c8b711c2 0x239c47183e11d52) (w 0x261c16d886b01a6 0x37c0af889f110a 0x161475a40d391b6 0x100420e88e90d9a))) (q (q (w 0x126412488e316fa 0x3a4447388e5103e 0xb6c43582ad1d46 0x221446d80d3130e) (w 0x34e06f815f113e 0x3ada16dc1e31d19 0x238c51c864515ca 0x37c06989870a7e)) (q (w 0x6e43ec40d382be 0x153c5578e9881bf 0x13ec06f87b487c3 0x15ec45b88e10a6e) (w 0x357c4db40df832e 0x6bc0d987d90f6a 0x14ec29e87fb078a 0x207c45b88e10a82)))) (q (q (q (w 0x37c4c3441b8f12 0x37e44f815f01a6 0x15fc1e283f1020d 0x39142a7855302ca) (w 0x111e45b88e10ff6 0x54424bc007154d 0x2efc739844702aa 0x207c0cb818f1712)) (q (w 0x57c069841b0f12 0x3a644c3441b913e 0x1ed43fd854f1abe 0x106c3ec81b9035e) (w 0x57c45b88e101be 0x34e069889f032e 0x37e33086651279 0x30420afc24d1b99))) (q (q (w 0x9cc0bd441b84ae 0xd1c138838a888f 0x1b1409344998686 0x2d9436641278d3e) (w 0x1616331892a8a6f 0x25b22dac94f0309 0x12de585856d096e 0x12dc25884b5174d)) (q (w 0x188626589e2896f 0x1b545078df5087d 0x287a350c75b0e9e 0x1a842b884b50966) (w 0x1aae35d83628d43 0x2e8235dc0831369 0xaac35d46f38c6e 0x113422587c08d77)))))) (q (q (q (q (q (w 0x21ae22687bc907f 0x367246fc08d051d 0x3c6fe496d81e6 0x16643474975843e) (w 0x287e3228868936f 0x2a6e009800f0295 0x2f841e285f70d25 0xb2416680a296fb)) (q (w 0x2e9e3888a449743 0x3372464c8c90681 0x21c3e14ba99236 0xaac0438a5e9823) (w 0x31f61b98dc29863 0x174e03285d317f5 0x3872589c2ad1625 0x112c4564bfb9a9e))) (q (q (w 0x32f604387ae995f 0x2c5a66ec6631205 0x2c726dccb130f02 0x336a3c0cb170f02) (w 0x10045844dfd855a 0x1f1c29287b69c1b 0x1b9637288329c8b 0x396e40483611275)) (q (w 0x2c5c4e1c9c312f5 0x1bd637a8c949ccf 0x14ce299852f0e3d 0x240a739c51f0add) (w 0x3a464858e8d8cbe 0x22c4749c65f1151 0x3a9636a8c949d47 0x39fe38481091cfd)))) (q (q (q (w 0x31e225bc11f096d 0x1c3c1cb4c79889a 0x3ace33387bc9d53 0x370a75ac6671259) (w 0x2ecc0c24dc38706 0x3afe12488aa9d6f 0x3b064eb83511d55 0x3b0e3e2865f0f79)) (q (w 0x1bfc1ca82870665 0xd3c5d942878e1e 0x3b1e03a81789d8b 0x3b2600280070295) (w 0x396e1c9897b1cb5 0x3b2e0078dcd1761 0x38a2766c65d0f89 0x54a714c0090026))) (q (q (w 0xa0a767c005000e 0xe0c7634ed18692 0x151407481749d8f 0x3b4e33387128a8b) (w 0x3b560058011002a 0x24ca76bc525096d 0x141eb4a6794ce 0x16162c2893c9db3)) (q (w 0x3da76dc3731499 0x149473446bf8d7e 0x197432f89289dbb 0x17cc1c18d4e9dbf) (w 0x3b8e32f888e9dc3 0x492772c6671205 0x336066869f0d8a 0x1e92092c401100d))))) (q (q (q (q (w 0x238a362c1b7037e 0x33da773ca391c3a 0x3aba774c2e50e66 0x90c28440df81be) (w 0x149449642438a16 0x24009871a9d5f 0x4ac0c54eeb801e 0x2400987188317)) (q (w 0x148438f4eed801e 0x8d611a87929ddf 0x1e4e1c3827d02e9 0x3bc628f85db1b71) (w 0x48609081230805 0x1fd2091c667113d 0x9245a94ef3833e 0x3bd629387f496a7))) (q (q (w 0x227a77bc6bd1081 0x3bee4588ef98cc2 0x2d9a77ec52715ed 0x2bc23b4c2490ed2) (w 0x276c3404eff9756 0x3c0e2ae86929e03 0x3712782c26f12e9 0x43c0c24f0786fa)) (q (w 0x67c75287489e13 0x1432752c08d1dfa 0x4445cd4f0b93aa 0x393c3df4f0d8802) (w 0x3822787c8911056 0x20843fe808d033e 0xde46e54f11910e 0x273464a4f1386fa)))) (q (q (q (w 0xde466f4f158a4e 0x28c2414f1786fa 0xc1e18386309e33 0x25044068c9311f9) (w 0x1e82649c8971266 0x25044068831021e 0x32547884f1b912e 0x343e68788329e3b)) (q (w 0x3c7e4498249125d 0x1bf2790c08d102d 0x112c78a46fd8492 0x3c7678e87f29e47) (w 0x3acc3da4f259c12 0x3c3e78788f69e4f 0x1a1406084910ded 0x5743c88bcf08ba))) (q (q (w 0x1b1c4eb8a1513e6 0x20c0cd8c950d9a 0x6f445640c186b2 0x6943e9445d8fca) (w 0x6f43e544918356 0x10743e546c78356 0x337a5e7c7db0fa2 0xe7416282cb061a)) (q (w 0x4c6e58f188597 0x3c00488449e33 0x245c7764f298026 0x3cae33089389ddb) (w 0x37aa791c08d1e45 0x10743db4f2d862e 0x107447c4f2f8f5a 0x23cc7944f319126))))))) (q (q (q (q (q (q (w 0x3cce26e88969e53 0x2f3e68c8bcf083a 0x11343e284dd0f45 0x2dba79ac56d0ade) (w 0x198c4544f378b56 0x3cee18b89869e73 0x38666e689751c31 0x1eec7144f3d93ea)) (q (w 0x1f240dd87a49c53 0x13744a04e239c46 0x10746f54f3f8fd6 0x3c727a0c75b0daa) (w 0x1f4278ec8171e42 0x14946d74f339e66 0x20227a1c5710ada 0x1d6a7a2c93b0a6a))) (q (q (w 0x149479f49ad935a 0x23f279fcf431e6a 0x112c4ab4f47932e 0x3d262b2856d0ade) (w 0x3d2e46d866711e9 0x1f8275aceb511d9 0x21c3db4f4d89a6 0x3d4616a87909e9f)) (q (w 0x2022795cf2b11cd 0xd127a9c7e50362 0x1d0c62b4f55825a 0x12ac0754f57830a) (w 0x261a255c17302f2 0x282a7acc317095e 0x8647834f5b8146 0x3d766a58a3c9e0f)))) (q (q (q (w 0x26727afc3671499 0x375c23c8b7b96f6 0x1ccc18b89871ec3 0xa143054f638c0a) (w 0x17562ea85149ecb 0xf542808c1d18ea 0x13242618c9d0292 0x11e45188e4715ae)) (q (w 0x3d8c2b289870c16 0x2b9a7b1c317050a 0x3d9e4ce83bf0952 0x23927b1c0f91ec5) (w 0x1d3c62b8b171d42 0x1074366894d142a 0x23b4442811f0a4a 0x2564788488591b6))) (q (q (w 0x3d243ad86d51e3a 0x2a92750c5651486 0xabc7984f69850a 0x1bc436a828d1e5e) (w 0x331441f85710eb6 0x3c9440a8f109e5f 0x1d6c3a786d513a2 0x15945218ea11e92)) (q (w 0x3cbc0ed8e3c902b 0x88401784c70996 0xdec7b48ecf0616 0x3ac30285651bfe) (w 0x197c4884e3d861a 0x3b3e0518cdf1d43 0x1d3c2b88f3f1a31 0x331441f8185129a))))) (q (q (q (q (w 0x5ec0be810903b6 0x156c218840a9e4b 0x159403982551e4a 0x10442ec440b86f6) (w 0x3cc6139807b0502 0x20fc3a7850118a1 0x76c7a483b9198a 0x3c940b9851f0ab6)) (q (w 0xdec20581531e62 0x205471e862d1d9e 0x11f4239830d01d6 0x181407c856508d2) (w 0x3d8c7ac8885062e 0x20fc509440b834a 0x26b47884815998a 0x3d243ad86d51e3a))) (q (q (w 0xb1405a80751486 0x14041df8465102a 0xf1c1ea8af30996 0x327464d84c90986) (w 0xc345bd862f1b96 0x159430283170816 0x3d647b1888501f2 0x34f43db440b834a)) (q (w 0x6144a6874f1e86 0x7f42078cb30212 0x259401883b90c3a 0x132c02284bd0a02) (w 0x346469e40318aca 0x11679a8f3f1c8a 0x1cc1dc855b02f5 0xa0a039c1fd07ae)))) (q (q (q (w 0x98c1e285fb00f6 0x424039800507aa 0x1143ad86d5030a 0x33140508031098e) (w 0xa141bd839d03b6 0xc6163821b0aca 0x275c3a78b231925 0x159452186cd129a)) (q (w 0x3c4408f8b0a80e7 0x290c0398bcf1e3a 0x1ce0d280f90aca 0x3b3c0758d1b0061) (w 0x1ccc67b830d0612 0x11f423980730c16 0xc5c72380f908d2 0x6947ac88850816))) (q (q (w 0x37fa018c2851ec6 0x130a039c30d0146 0x1ccc03dcb6b18ea 0x221420583170062) (w 0xc60d28f591ec6 0x2864d189651b19 0x23fa018c3130061 0x24e2131c899023e)) (q (w 0x15c42b0896f0cbe 0x103e0ed8b008817 0x12f6447865f112d 0x10c57a83f5098d) (w 0x17ee1df85008ac3 0x20567af830d1bfd 0xc5c774488585ca 0xc60188885910a)))))) (q (q (q (q (q (w 0x1f124d6cf1b1265 0x15c4205896f0cbe 0x1f0a579c94d0e9e 0x1244064b01889a) (w 0x234c42d891d1282 0x92449a4049912e 0x92446f4b239132 0x161676f858491bf)) (q (w 0x2664613802f1955 0x32ce26184c71927 0xc469ec3170b09 0xd9616e83648063) (w 0x24dc6ffc663124d 0x1d3c2268d229c7b 0x18744d18d609a47 0x2a92163c5f9058e))) (q (q (w 0xb1a774c0a30012 0x352c5fc8ee906fa 0xb1e18b8d1b1412 0x375c347837f0ab9) (w 0x166c1e0859913da 0xa1479d8bf5058e 0xcca788cd4b0aca 0x225c533880d021e)) (q (w 0x3c461898f109e37 0x3c760b185111d91 0x3c10f80091b9d 0xc47888d3c9b9f) (w 0x3c4c2e686929e23 0x3c961be88629e27 0x24e447e8f231019 0x13241f385009e47)))) (q (q (q (w 0x150c6214f318986 0x2b5c77483e70292 0x28c464e84c30992 0x3c0a79aca0908f2) (w 0x3ba41be85f3081e 0x131c28083b9077a 0x2a94110802f1e5e 0x182c79a85650616)) (q (w 0xbf47924f03850a 0x3e42398f031d9e 0xa143058313061a 0x3c4418b8b810062) (w 0x1402767c1a51eb2 0x3ba41f385f3157a 0x3b3c51884c30992 0x1594142860b1702))) (q (q (w 0xc47888f5901f2 0x2af61898317061a 0x112c1e38a19179d 0x135479a84c7011a) (w 0xc3418b831312ae 0x132c2b282850c16 0xc40d280f9157a 0x221a26acd3d1e22)) (q (w 0x341c32b4a199a42 0xc4c4ba465792ee 0x182c7af85d717f2 0x2af61b58de313ea) (w 0x3c740fd4b81850a 0x2e025cfcb9f073a 0x2e0601884d51e22 0x296c18683131c31))))) (q (q (q (q (w 0xdac4fa82850c16 0xc4c7744a5b862e 0x13547888a5a979f 0x10fa018cb810062) (w 0x296e30a84d58b3e 0x2e7a5c0c44b1059 0xd0c137827501b2 0xb947248de315b6)) (q (w 0xc47964b9f86d6 0xb4e13d82d28063 0x203447e810f0181 0x3064a088970f8a) (w 0x1bc45078e130519 0x331c683c7830eee 0xabc30a4d21855e 0x1f8270cc5ab08aa))) (q (q (w 0x3ab2724c7e90cbe 0xc5c7244ecf9c4e 0x1f82018c031062a 0x250a781c7e70cc6) (w 0x15c41e388eb0996 0x1cac3a7843f079a 0x112c0c286d1129a 0x24e44958f23011a)) (q (w 0x23d21e6c80d033e 0xabc5b748eb88f2 0x26a64d4828a96df 0x24e2775c8031dd5) (w 0x26a2745c7c51d16 0x199c4724f11811a 0x9247564f1d924a 0x3c8e00281509d5b)))) (q (q (q (w 0x1eb43e387910f49 0x239a796c0871e9e 0x23e2473c7e509a6 0x199c3fd4f2f94ee) (w 0x17746114f35900a 0x3d0e32f89249e7f 0x25047a7c65f1259 0x1f1c5b7893a9ebf)) (q (w 0x3d8e32f892696df 0x36ec5b74f6b9272 0x5040c84b6f9276 0x35040c94dbb811e) (w 0x3dbe3308d869edb 0x34ac18b8f718e3a 0x63a7b9c031038a 0x3dde0e28f758256))) (q (q (w 0x241bd88750739 0x3ac1dc83bd0ab6 0x131c64d84730a02 0xc5418685651e76) (w 0x4bc6958313062e 0x7140c9802d031e 0x21d60188f771ee6 0x28dc18582e71ee1)) (q (w 0x3dce1898317050a 0x201a7bbc2e71549 0x23fa7bcc7fd14d2 0x3de462a893514d2) (w 0x1d444f9874f0eca 0x18143998f609ef3 0x176c050861c9ec3 0x32740228f7908e6)))))))))) (q (q (q (q (q (w 0x15945218d1b1c46 0xc4c302839b062a 0x21d418b8f3b1ec2 0x2b5a050c317097a) (w 0x3dee23c81411462 0x202440682af10dd 0x176c62a87c90f4a 0xef400782550bb2)) (q (w 0x131c265850116de 0x10fc21e83c707f6 0x1ab450789f31e5a 0x18b43ad874f0ea2) (w 0x20fc64e804508e6 0x12f44c382d51c46 0x3dec30585651486 0x28451b830b130e))) (q (q (w 0xc3401882851ee6 0xc5443a8313062e 0x259460b8f788143 0x13242658473190e) (w 0x5440228d45098e 0x261c7b08d1b1486 0x1471185650c0a 0x2dd463a4255800e)) (q (w 0x2dbe23c8ac51e62 0x2dd6406865f1009 0x11a45ba8e851e8d 0x35143a784c913a2) (w 0x15945b78151008a 0x12f400380051c46 0x11e47b38dd6808b 0x261c022860a982f)))) (q (q (q (w 0xa141cd80a104aa 0xc4c18b83150062 0x16c04f404590ea 0x1c51b8d828143) (w 0x321e02d815084ab 0x54468dc4791935 0x261c0c7819300b6 0xa1443a804504aa)) (q (w 0x11618983170062 0x2c405b83f10085 0x9547b689868087 0xc41428045039e) (w 0x286a022c313062e 0x32dc0c9487586f6 0x11469e4a1b84aa 0x1806300861c808b))) (q (q (w 0x1026c1c0870f89 0xa1471f4041804a 0xa4e00882929c47 0x3652160c9110581) (w 0xc5c7834d95895e 0x2ace0e18ab29c7f 0x2d321d9c3b31b21 0x15345664b4d85ba)) (q (w 0x2b261de8ac8959b 0x2eea6c8c2191b89 0x16445dc4bbb8936 0x179e2c885e69773) (w 0x3c3235dc1a70d75 0x16442f44dc58336 0x21c653688708bd3 0xa4a289c5130689))))) (q (q (q (q (w 0xef41d94293802a 0x2b363258acc8767 0x2cc21f6c3ed1591 0x67c78a4ac9836e) (w 0x1b4e33286d2833f 0x2dda598c44d0879 0xefc60c4b7780be 0x12166828485093a)) (q (w 0x6240a18d331b29 0x1144428d3c8313 0x221613a8974808b 0x3cda60cc11518e5) (w 0x223c44b87ad055e 0x351c2414c739126 0x378c1a181430276 0xfe2699c36b05ca))) (q (q (w 0x173439943f9878e 0x3524137825e8b9b 0x34f61b58de3073a 0x149c74289d31e91) (w 0x37a45e74d199a32 0x23e26a3c36b13ea 0x23d43db88fd1c32 0x326c6d58c9c9a93)) (q (w 0x2dd47428d489b57 0x1d3c3aa89d1147e 0x2dd641f8c730ae2 0x2dd468b8d191e65) (w 0x16145b78dab08d2 0xa141868f651a8e 0x65c79d80450aca 0xc40e581cf038a)))) (q (q (q (w 0xdac4fa8bce96df 0x84c1638d9096eb 0xdac4fa836516ea 0x26dc7744b758c0a) (w 0xc3432b83130732 0x166c65649b79c7e 0x11e41898399058e 0x1ccc4db8bf51e62)) (q (w 0x18140e581c50aca 0x11479d803116de 0x2f424dbc317050a 0x1b7c1ce827b1a82) (w 0x2dbe186836b0caa 0x2dbc50dc3131435 0x351c69e4b6f8326 0xb4c1ce4bcf861a))) (q (q (w 0x544315837f0d1e 0x326c01584790616 0x64c02d8d41145a 0x2f4612a8313031e) (w 0x2dbe1898b6f179e 0x375c34781690ab9 0x166c1e0859913da 0x372c50d82c717ea)) (q (w 0xc345b78a1d16ea 0x26dc18b8313031e 0x159401880451e76 0x17744824031850a) (w 0xb1e0068b76808b 0x146428a82e71ad5 0x9b78c6a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(24,12952805423),(29,7969898751338826858631),(32,114910240563337),(33,435805674616520401644369838214),(34,8634085101539662078048),(36,5111781294600513032167596247744543),(52,8707709976289488486413),(57,9298253513216344031400),(60,76472122120488911333630093),(61,9298276039463033037010),(80,783711556978466950),(81,1026919683100868776),(86,16711983320),(96,41875712444604633545805676750385307679),(102,1683603422718953213516427619811334),(103,34458075581659033186435112),(104,127242468005662085500534803),(105,117660630597718),(111,16644980950),(130,76472970792326687394119834),(133,123615100178952994481725446),(137,1139547611231699131),(144,122407096840672632358789126),(145,117660629917760),(146,1053928080819183644),(147,1825580289944514897476308764278790),(164,837756402579759239),(166,981886983952629915),(167,878304192523108507),(175,8412557569159909957800),(184,121508719665298),(196,599227965676762812595817373842),(197,716158662683533451),(207,3579078221848289452046),(248,1324114368224616454),(249,2170465435547780508135207559380998),(251,29922832695026112912244742),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(259,18943669410322359606202808424385077282),(261,14905419600110310195234),(262,873791246241448070),(263,873793445264703622),(264,873797843311214726),(271,107214464712872),(274,194621209362531),(278,1425454),(282,11678310537),(285,136905573990569),(286,70427603630808318149271692),(289,7017998479299053705291418459914246),(298,783718704877920403),(303,1053937981860438154),(304,1053944578930204810),(305,9298140900131283918875),(309,14020088496554242351149),(323,1059696320886729280101571313679),(328,97318524412051),(329,1597526),(340,13577348635934796931113),(349,106114751783032),(352,869293696008708198),(355,73148092724462484783751307),(357,9150454358652851724408),(361,8855504605810728960144),(365,8412728728487013326993),(372,1099011912359174291),(373,1089973376486105234),(378,517249969341432039186687935647780430217282),(379,15643361425051380760596),(382,134704335896755),(387,1094498966950027442),(413,9335110971468977643707),(415,6936818042713054355603),(431,123617277192009961460531234),(434,1053948428227616942),(436,851266649557827642),(452,1135011022429847708),(468,14027382918),(472,14794739153262386675778),(473,1085491218744606873),(486,5030639293106012061466551908556826),(489,12027736550504451858438),(491,13423403142),(495,11419319741546961422224856298497859665496098856992),(496,616566985757479887344309108893),(497,111234162421339913628229664),(502,1135044011537080521),(505,1094502817254269129),(507,139102986313901),(508,8560262142083443261511),(513,14942159955973048975366),(514,12175328519691929477130),(515,1058469622188712090),(517,871584749912809547596961153041),(519,106114483200145),(520,119860459298954),(521,128656552321162),(525,846779546028187787),(526,10551947470166701637663),(527,626454483561325360477209231392),(532,62871706699349633019265160),(539,12987070839973862924320),(547,66497856833793073716871316),(555,1094498417932353582),(558,8855301930079440609313),(565,309514329630174497402702397472),(567,12470512451469814947858),(575,1094498968963268755),(576,1089990970954121427),(577,8966135553199758000274),(578,73148646149317537614151818),(579,1089990970819895442),(584,864774697848676383),(587,95668250337427),(588,76169411027718040785748122),(595,66498926925102680015872140),(597,465519862336850895076083253388),(603,29319845736439718850330655),(606,16644522042),(618,1504260006815072270),(638,1008925627905581208),(649,66800641758581733673123996),(665,123314123386407213708361757),(667,710651031360953757292124667930),(668,2515266406971510306941989988876316),(673,9335079443522806939842),(674,66196547657538609962229900),(687,1135030266232520860),(688,968366289063059590),(706,2031858),(707,34458075442046894512341010),(708,133603280773274),(709,1982691),(711,13282196222757367775272),(730,1445673074652561422),(733,1121530462063894697),(734,131957033337000),(735,74962293209714411527602344),(739,13355929156955920621615),(742,1941731),(745,15906463915),(746,1058470721767563474),(753,4237577169922119083631047376055497164277121058),(754,13429734148749316948012),(755,307042076882487431396084695084),(756,307042983687456028022492430370),(758,626472924476817990714052501698),(759,133605831188693),(762,133605831123122),(765,9150593986187239162008),(767,1080994218401956012),(768,623994626214584615929455706284),(769,1135039063399309484),(781,9187577559523492823249),(784,65587804796810836253736992),(796,9298249016208954138736),(798,72846193360509896198996128),(799,10588994098295986184221),(800,1080987620124303517),(801,13724936101522781667380),(809,76473598022154291630325941),(810,9335169527061367193780),(811,1117027414004392116),(812,1135041812513874100),(813,1135043461982617780),(844,14351864145614343323654),(845,37783101309053563100954672),(846,14499438098204019736582),(847,14647012050793696149510),(848,3579060207449847095310),(849,15089733908562725388294),(850,14499591230488700059682),(851,15089887040847405711394),(852,3023169),(853,2515266397298923014271456770277404),(854,3547451),(855,37783101309053563839332412),(857,3219725),(859,3481873),(860,3514641),(861,2398346971400487747601),(862,3186967),(863,14462634676551925514246),(865,3547417),(866,702640713217089569),(867,711652310518341665),(868,3514653),(869,3023135),(873,963869287847886963),(874,3547423),(875,14499591248083033849922),(876,3187015),(877,3186983),(878,14647165200672710262850),(879,102815075917971),(880,1139544862318100653),(882,9298140884736309698590),(883,3350823),(884,91583030719768197303885838),(886,3481903),(887,2951812344557387202574),(888,3547439),(889,1878135743177261116),(890,32342160285446053338259470),(891,4427745561524495081490),(892,14942313105852063088706),(893,3383611),(894,32340979549720044529565710),(896,37783211994004011390222362),(897,1932106369059192864),(898,3350845),(899,711649014735487006),(904,3547457),(905,80273610948710),(906,34155733486830477644267549),(907,1089951383434608754),(908,1080944184179867760),(909,702641815480746012),(910,1116972981198831736),(911,15052993570294320398402),(912,1053922586415644778),(913,55497419007053436558229601451265015874),(915,37783101309053013345042446),(917,3481935),(918,3514703),(920,282280555275775397087943393298),(921,1917155),(923,2892119),(928,2842945),(929,2842911),(931,3514715),(933,118761685852295),(934,1859759),(939,128107601912009),(940,136355885244595),(946,3383659),(947,3416427),(948,264948790484262715057731133471),(954,136355885326525),(956,75264635363107906382389448),(958,1139544862318485724),(959,26296350451642499535708185),(960,4169450606599229636640),(963,297140974714950986839901093940),(964,963817603619627039),(965,436897544447148049),(966,3449209),(967,2842959),(968,11585118278274758623261),(969,41875144472763757057525538908229812372),(971,1715933586945441880),(972,11946549383),(976,94905289007684416478355482),(980,4464548965583463874585),(981,1121530462131118281),(985,1558304301049856026),(998,684627416971264024),(1015,1441187618846146589),(1016,1139547611030290645),(1033,8892393620597372199057),(1034,9298253517064634851506),(1050,2951812335760220307470),(1052,837749804301860922),(1053,864771402066083904),(1054,2730433392477196206094),(1055,131951059804241),(1056,14315123807345938333762),(1058,981864992377716826),(1060,1008886590141939808),(1061,64080595611984007657504902),(1063,87971601694747),(1065,2974049),(1066,1292583126337929242),(1068,9335151511563212128460),(1070,109411771653769707727052827),(1072,1135006073687965820),(1073,1139544861915447469),(1074,5132066196407620016681475903127746),(1076,9003105606939157643476),(1077,79171683098705),(1078,626472924218563573681246240962),(1079,36574175493945280184918033),(1080,8412701696994047139994),(1081,8265136760399987286172),(1082,1085473624679514269),(1083,123616834470152191827386402),(1086,1012731670370424791560173666336),(1090,1067478468093370536),(1124,8633923006042299809964),(1135,11142315338119445266463),(1139,8855401009271242760281),(1141,1094492921111822426),(1185,1094495120471548102),(1186,864786795631353905),(1187,1504264404458881094),(1188,100954456603869159950467142),(1189,1026942225639678146),(1190,3383583),(1191,2629919),(1192,1117015863091576921),(1193,190769629986848),(1194,1292568831210160160),(1195,9150666047626010296409),(1196,10551947470165694996502),(1197,5801383230797183359292692140400662),(1198,238048629882912),(1199,157784281055264),(1200,139104596893867),(1201,8264979067335235330075),(1202,9150593986187708997784),(1203,8412692696941886718105),(1204,3383599),(1205,981886980193509403),(1206,10551929449170115747865),(1207,1080943082252017745),(1208,1445681871819456526),(1209,1094495670428688586),(1210,1026919682631098536),(1211,1117027414004408500),(1212,309519165923712734181814820878),(1213,1441214007527989280),(1214,8855419025868775497821),(1215,225322920576877649162462814222),(1216,8855139778499468304443),(1217,1458215),(1218,1753209),(1219,2031830),(1220,10551947470165694996494),(1221,86441775180659589822799886),(1222,11142315338119512449038),(1223,1008911880251637793),(1224,226503757791264),(1225,8965991420966902775942),(1226,123706803478673),(1227,14630723674),(1228,14161395859),(1229,1441220604597854256),(1230,138555110105300),(1231,14020088512500382261301),(1232,109962371203209),(1233,14430118089),(1234,109413085282471),(1235,34156139261156903793066016),(1236,14508844018487257410519054),(1237,2629947),(1238,6369300612288459074867893543829551),(1239,37782510824073876090470431),(1240,123708011438222),(1241,8154325639884241059904),(1242,19647258394216945615552526),(1243,601707171519056836361146581148),(1244,3121505),(1245,4612208486566060326944),(1246,963850593868234838),(1247,14430126151),(1248,3514721),(1249,1589832795231215648),(1250,309514329630138468605683433504),(1251,1504246260973297681),(1252,1085491219751575712),(1253,2951794330158877687822),(1254,1292586425543950368),(1255,1445724207648047164),(1256,3383643),(1257,2892123),(1258,2842939),(1259,3416379),(1260,2580767),(1261,3121499),(1262,1134987379708313724),(1263,2028448957264014187371642338213922),(1264,9335079445721964413122),(1265,29319845722916825407553568),(1266,1445681871819423758),(1267,1139536612692541596),(1268,14765744323),(1269,1414228693312036890),(1271,1139516820342284448),(1272,3481963),(1273,3416445),(1274,16980418748),(1275,117658348625950),(1276,133606032556210),(1277,16309330098),(1278,842270997189091467),(1279,2892079),(1280,120409073901710),(1281,106662426919046),(1282,96217939001483),(1283,102816082550923),(1284,1761475),(1285,1139547611231699122),(1286,19647258394225192422604814),(1287,3383631),(1288,2892111),(1289,3579064711052024610830),(1290,3416411),(1291,2744607),(1292,8265123232005697019962),(1294,1139543209829310624),(1295,76473745663672971553325268),(1296,1134992872366907451),(1297,837755299443515453),(1298,8929061886975671803965),(1299,1094503916765667467),(1300,2398292919958622093326),(1301,5940414605465745891388),(1302,118207299010694),(1303,121508115734677),(1304,16309330130),(1305,118761685950611),(1306,118211795427475),(1307,95668787273862),(1308,16242098279),(1309,837756402579324955),(1310,1135043461848514747),(1311,3481969),(1312,1914091971019407408),(1313,1135030266030686301),(1314,1441187618040840209),(1315,2398292928205429145614),(1316,87421711761561),(1317,14497276099),(1318,1094503914685292717),(1319,7969930299079226892424),(1320,12550840474),(1321,226503757889568),(1322,1445688469694595098),(1323,2398346977998832664602),(1324,8633918497494601515146),(1325,111233498338550510164246542),(1326,11142315338119445266446),(1327,19647258394225192691040270),(1328,1711502556964683836),(1329,1053944579265749130),(1330,1445688469694529562),(1331,9150639005139001606187),(1332,13355929156955450859567),(1333,9298172442926029996188),(1334,14698438810),(1335,123708011438234),(1336,65591900464948588764602508),(1337,1080959577744744497),(1338,1080943079768596527),(1339,14020088508102268911676),(1340,1094495120404332698),(1341,13577366650333239574576),(1342,68917073748282960992985282),(1343,7084252354570109820987),(1344,118211594215559),(1345,1026942225505468620),(1346,9039931536143424225474),(1347,8412728726839155589314),(1348,7084401006900703273116),(1349,1013430876397363357),(1350,8043730777923791315082),(1351,9187505493132019597506),(1352,417831),(1353,136352328163480),(1354,8412728725738905714882),(1355,1026942225236975816),(1356,5111783788315420822728589188989128),(1357,564566551012904980684949651611),(1358,8412728729038447247554),(1359,874060931337305936670510252112),(1360,9187577558973133029576),(1361,11678310534),(1362,11946803334),(1363,783714306764202118),(1364,106115020226720),(1365,1053958323832209555),(1366,1013428677844312224),(1367,8892357587952331268290),(1368,9298280542513307254996),(1369,87421711687819),(1370,16308986022),(1371,123709555318944),(1372,133603213525146),(1373,123709823721632),(1374,9335147007960833024174),(1375,1589803657770450970),(1376,11142306355109513519118),(1377,1013397337668722827),(1378,133605361385687),(1379,783707158931955850),(1380,563003285641371677),(1381,8412683683694915035271),(1382,76473524289237686672859340),(1383,1094498968963555482),(1384,1013412731167121555),(1385,14430126281),(1386,8154384215269987958920),(1387,1094500068475199642),(1388,10551929440923711389721),(1389,133605831098555),(1390,8412728726838417309849),(1391,1292566082363932698),(1392,37783101309053012338253841),(1393,136904298914002),(1394,139104597278893),(1395,1053963273782313164),(1396,1441220604597633053),(1397,4612172457219889520669),(1398,2028456387322249135360833805762570),(1399,4169401060405654667278),(1400,13356005721448725102666),(1401,86749578223353285139169312),(1402,13355909257),(1403,12765628834750780399645),(1404,3948044635120968810538),(1405,134702725243050),(1406,29319698112917294823981078),(1407,29319698112917294823981070),(1408,1089950282312065105),(1409,10551803340134145040406),(1410,5756068777307792465944),(1411,515043509127709532471063355532),(1412,12765709902292852490266),(1413,29319845736440270149648410),(1414,87421443252366),(1415,134156727894203),(1416,13577312604388663763017),(1417,13577312604388260847663),(1418,986376289995956366),(1419,1585329197751697440),(1420,1085495067303846033),(1421,3579064711052293357600),(1422,1657386792527921249),(1423,1094503914617913483),(1424,133605160050835),(1425,9298212957725321977899),(1426,1121529913046376658),(1427,309519165813032273038830600224),(1428,1873550777474809888),(1429,37782916796576828725092377),(1430,194068164771872),(1431,1950127362490499101),(1432,1504255606821888014),(1433,12765709907790410276893),(1434,1022603762376592208827599511626),(1435,1094477525197996179),(1436,133605830336563),(1437,130306826453197),(1438,1089990971155439762),(1439,1121520017039089872),(1440,133597307232307),(1441,1562802403186180128),(1442,240188176272891670370858786847),(1443,130307229155533),(1444,136905506963637),(1445,37783212016548400826384464),(1446,1094498966815809690),(1447,1121523865061335251),(1448,1445708812606111776),(1449,94904624852840169098043423),(1450,12765561280203929632787),(1451,235299850911776),(1452,1139547611231781084),(1453,626472622208523650349258932396),(1454,123708816728209),(1455,62870046267194771252543623),(1456,1053937981860438159),(1457,1058469622188753101),(1458,1032515441575152628765896966170),(1459,12765561280205473407007),(1460,1058466873409683661),(1461,9298276039463033012434),(1462,1013428677173059743),(1464,3579082725450802528270),(1465,136903627808978),(1466,76473708761171575887585454),(1468,123709488275666),(1469,1135043461982642386),(1470,626470506071704371203474423965),(1471,73449401725068866288173190),(1472,1080950778497736734),(1473,1558330689396105298),(1474,123709354016928),(1475,1418702609883824188),(1476,10738720907),(1477,1562782060006162458),(1478,2951794321361710825489),(1479,1288047087694594065),(1480,1504321037226606606),(1481,134156726722611),(1482,1657386792527462417),(1483,2951812335760220307473),(1484,981886983818403975),(1485,4169297444625050714129),(1486,4612194984015260246045),(1487,626471110460746133581170319518),(1488,8892357563211104788625),(1489,238048629981216),(1490,74054491540395679445123098),(1491,1950094375933706257),(1492,1089970077414260850),(1493,2974031),(1494,7342218522535402225678),(1495,1558304301117038674),(1496,1139513522210095258),(1497,157784281153568),(1498,2398346963154150572054),(1499,12765561280206010277917),(1500,277331515939597768003812868140),(1501,1080987619922960528),(1502,87971601719431),(1503,123705729687694),(1504,10551803340134145040401),(1505,1878069771875745852),(1506,9187564034979104710865),(1507,1445717609303212064),(1508,3579064711051689197600),(1509,1589806406549372957),(1510,4169432579004432777248),(1512,42041764586507857577563713384513536159),(1513,9335169527061367455956),(1514,4462655056206179564921321405194380),(1515,544757697290793403921059741836),(1516,7383693401798483610300883088785451),(1517,29319808829428677921341469),(1518,1558361476728324187),(1519,1932097572630626384),(1520,9335079443521531822237),(1521,1558361475721683018),(1522,32342123342427107184951310),(1523,9335169527061367455961),(1524,1441205211435073561),(1525,1360181098931675150),(1526,1558361475721682970),(1527,123709488152729),(1528,1085473625686147217),(1529,648596970684858415),(1530,1139544311555875029),(1531,1139544311555596466),(1532,139104530219189),(1533,1139547610761625687),(1534,14497275975),(1535,37783211944482009621430304),(1536,3579082729848245288992),(1537,194068164870176),(1538,1589839392301080608),(1539,1058466873409495179),(1540,32342123342427107184951313),(1541,76473192009122789901680778),(1542,1135043461982617789),(1543,29319845686869884500394006),(1544,1089950282311655439),(1545,1058449279075721355),(1546,72846193360509895997669536),(1547,76171477315285565423968471),(1548,29319808829438023770046493),(1549,73148646153823890047664332),(1550,8412710713539151020189),(1551,623997044361353740367232049351),(1552,4169450593403546238990),(1553,37782916796570231252451357),(1554,1139544862318362829),(1555,133053390569618),(1556,1585386372356243488),(1557,12323397936965664063568),(1558,9187505488733838868674),(1559,12987070831177098764368),(1560,2398346971401226027025),(1561,76171514204269013838307544),(1562,9298280542513911234761),(1563,1441220604597854240),(1564,11806479192865622065184),(1565,1139539913106481325),(1566,100953275899650754803933258),(1567,12550717587),(1568,134706416558269),(1569,1139539913106366621),(1570,19647258443765338347929626),(1571,227054520418318),(1572,1139531665762648237),(1573,184172560121888),(1574,240188176272918691969226989599),(1575,1121529913046409394),(1576,1860105407788875790),(1577,873792346357121158),(1578,14020088505352482938909),(1579,1558304301117038618),(1580,1058448728715903115),(1581,11843372707404541722672),(1582,64986625781299094461030535),(1583,123615100291544634567647238),(1584,1441220604597805088),(1585,117269494144196338226946082),(1586,37781330205425513064038426),(1587,122407096840658888262115334),(1588,8412728729037172129949),(1589,13429788193594314203180),(1590,1441187618846318624),(1591,122105197422654854925770786),(1592,1139531114798727325),(1594,133605831155925),(1595,1139513521471725722),(1596,37782510941170765541007377),(1597,981904030141407378),(1598,1139543211641364653),(1599,1630361895557619754),(1600,1589821252104241226),(1601,29319845736440270149992480),(1602,3579064711052293046286),(1603,8043618171440365453455),(1604,1080994218401956011),(1605,1121529913046163637),(1606,118761685377159),(1607,972895727750733959),(1608,103366643761299),(1609,1089987121656578222),(1610,10551947455322220896270),(1611,9298023808193931870364),(1612,8929206034601488801927),(1613,14430126223),(1614,14430126214),(1615,120410952851590),(1616,1094498968963571890),(1617,1094498968963571893),(1618,309519165923712737481087778833),(1619,8043465016613079097377),(1620,11806208973588706598929),(1621,1089973376083181702),(1622,76473561110659443088392348),(1623,1080969470195408960),(1624,15638126793),(1625,1089989871509389486),(1626,9187564045974489399472),(1627,1089973376083181711),(1628,96718677547955175890878481),(1629,1089992620221554834),(1630,864770297587687439),(1631,12885614656),(1632,14362869824),(1633,16107880560),(1634,86871082655759),(1635,1657386792259026961),(1636,1008885488952279121),(1637,8264843975289668640829),(1638,76473561164692741804105885),(1639,14362591262),(1640,102815075917981),(1641,8855274911783164182555),(1642,12987070831177165439005),(1643,623989789920938291659305222299),(1644,1504264404458881038),(1645,864777994169081871),(1646,15033327712),(1647,1116991675178483832),(1648,837768498281513018),(1649,986391134678106271),(1650,96218006151303),(1651,120407261962387),(1652,190770636734478),(1653,846779545692659851),(1654,133055739748507),(1655,810742502202261534),(1656,537330963897019790231537418384),(1657,864790096045736000),(1658,11946811527),(1659,1135043461848514738),(1660,7084337941660231131200),(1661,7932942218844341231769),(1662,968389379277136014),(1663,7084391984856363483200),(1664,87421443252359),(1665,995415378779332754),(1666,1053962723422060682),(1667,13614161041142954975246),(1668,6420183094663736017030),(1669,792729753094529166),(1670,96218677321870),(1671,9298167906338033598497),(1672,9298276039463032750258),(1673,1585329197751664672),(1674,1139547611231649980),(1677,133605361377423),(1678,75263565262766356581957767),(1679,1121529913046393042),(1680,34155991790795351010713614),(1681,1589823999741927438),(1682,282281160255261575416230772770),(1683,1504261105521393734),(1684,1504261105521393678),(1685,87971601817747),(1686,8301958174457740894356),(1687,133605092384902),(1688,788217355763310608),(1689,9335146993667181863071),(1690,96217939001479),(1691,8080642281020750913695),(1692,475421868947870920659442024465),(1693,1121521664494239879),(1695,71637267540893617756922050),(1696,968361340858146959),(1697,986391685037899935),(1698,109412078534791),(1701,1974499),(1702,76170628652458287555674268),(1703,1139547611231781052),(1704,1625855543258439686),(1705,9335151511563211866284),(1706,1139513522210095274),(1707,1135028616763613340),(1708,8633787863964255625246),(1709,123705796304985),(1710,6494042137350181625991),(1711,8412728724089973784721),(1712,76473265980763713637466300),(1713,990912328102027403),(1714,7969898751338826858641),(1715,9187564045973885362352),(1716,10604142622),(1718,1139547610761617589),(1719,72846193360509896266252482),(1720,981871587366625310),(1721,1585388572453380128),(1722,990912328639144093),(1723,73148055839996933675049160),(1724,1139544860908757149),(1725,1932061834408574990),(1726,891808944158212231),(1727,1135035757280059467),(1728,5829855740962542395422),(1729,1116971880478531599),(1730,131955691233424),(1731,80273610948694),(1732,8929233021562488823895),(1733,626471413208890032881357258924),(1734,118761685844102),(1735,941344690761965702),(1736,9335169527061702738093),(1737,10604191774),(1738,968376734893326470),(1739,1121522216330772632),(1740,68917073739262014017216666),(1741,68917073721255315042222240),(1742,1288055334098952214),(1743,1288055334098952218),(1744,626468994619191868047584755868),(1745,1089973376150290567),(1746,12482961466),(1747,14362820666),(1748,4612208486566060097565),(1749,8043748805518453629084),(1750,1634859997224173600),(1751,1134986279256858705),(1752,14429503571),(1753,37783101309056312685330464),(1754,7084265882967285121088),(1755,7084252339176946802713),(1756,34156139337732941200875552),(1757,986376289995858059),(1758,788217906391654539),(1759,1053929180330811422),(1760,37783211917454912755327005),(1761,1139543211641249949),(1762,4169446095848346984465),(1763,68917073748281861346967709),(1764,6936818041613878378638),(1765,124806650757288),(1766,1026923531391565992),(1767,1026919682631073959),(1768,1135041812513841332),(1769,1089950282312196177),(1770,9150566931049000927325),(1771,1099011914909573335),(1772,37783101309056310537617437),(1773,1012654900665982928595003260938),(1774,990912328102273181),(1775,8412557564211637756058),(1776,1090000867967975594),(1777,133603280773290),(1778,18777373889419200718953653516160606242),(1779,76473708765672976156090523),(1781,16644292638),(1782,136350045986846),(1783,16711966892),(1784,1094495120404078731),(1785,810742502202212376),(1786,10551929462364255281166),(1787,1053941280395296874),(1788,279805582075924179012030816273),(1789,846779546028318867),(1790,7084261355171288047631),(1791,16107069552),(1792,80273610948723),(1793,14630674522),(1794,16242131034),(1795,981870484633411611),(1796,86446239585456102966550542),(1797,12483190842),(1798,12765709907790813421594),(1799,38884340828257813667862648739894386702),(1800,1008926170479853643),(1801,1504258905759604750),(1802,15704416362),(1803,16242262122),(1805,1974318),(1806,1982551),(1807,1116972981198831731),(1808,1008905284121591904),(1809,1080969473349263407),(1810,136354475171936),(1811,711654509138894875),(1812,810742502202146832),(1813,1589797059895312398),(1814,98967590600806),(1815,225322920576877649162462814225),(1816,1094495120404390089),(1817,1504242962169978911),(1818,869298093987979409),(1819,1008893184392421391),(1820,11806425149670160719904),(1821,1621361843598065703),(1822,16242311280),(1824,1080969475564880044),(1825,109412398870107956040917039),(1826,9298140877039728304144),(1827,138555110088899),(1828,16644243480),(1829,134156727763131),(1830,27808651491857247890653210),(1831,86441553675605619815735313),(1832,1950111969327939609),(1833,8215316761691995404733564278341698),(1834,309519165923789298674753200160),(1835,123315045737123898500644930),(1836,91284746525813397331984424),(1837,96723363809133160428855328),(1838,50180425894263872336332128754988285986),(1839,34155733486830477644136477),(1840,788217906391629969),(1841,12987070831177367158816),(1842,20771215915288153484462596383238602758),(1843,4169401060404110942240),(1844,37783396411922745173442592),(1845,133603213303943),(1846,117570471193471488694116358),(1847,68917073725751215135105169),(1848,1657386792259166225),(1849,1585388571379499040),(1850,63145348290970494991996903881989120026),(1851,10671472673),(1852,1855545175393927200),(1853,106390084321065885076029457),(1854,34154552751076428336021521),(1855,1445740694684819470),(1856,1878117049264988186),(1857,11585037196439035723823),(1858,12765583798204147130397),(1859,11584825526706189361181),(1860,75264524628598618993475744),(1861,911198831169941729039459557424),(1862,15033376864),(1863,1950076232918056977),(1864,16644833376),(1865,12885893184),(1866,14020088509750865256508),(1867,616566985757479877998930313376),(1868,75264044999732556069077149),(1869,75264044999739153810210976),(1870,76473561128674390548431036),(1871,1139544311153205436),(1872,1876089),(1873,16644571200),(1874,3948040130968632418333),(1875,1085491220019667089),(1876,235299850813472),(1877,8458542304514273450104985848602655),(1878,32342160285461448380243994),(1879,1134963187700703323),(1880,12765628834750780629023),(1881,9664389136),(1882,16913186940),(1883,2398346963154150572046),(1884,4169401060404111048736),(1885,2434136767347830231678982132613144),(1886,8892357580805304238225),(1887,8633940952812857188395),(1888,1032515439619671655611617468447),(1889,16644177936),(1890,1292568831142920221),(1891,76472675437228434505547921),(1892,981871590655615111),(1893,76472970648190606449524875),(1894,136349106462736),(1895,391236204469162750377305006122),(1896,8707655931444491026493),(1897,80273610948695),(1898,1597527),(1899,37782510941182860168790047),(1900,13423403147),(1901,1139544312159625389),(1902,37783396411922195417628704),(1903,1982585),(1904,9335174031210683146397),(1905,12483239994),(1906,15033172055),(1907,1982678),(1908,1026919682765324456),(1909,810742502202245148),(1910,1080962878159519856),(1911,1010189298781447905144931418178),(1912,71637008782007446792429600),(1913,7084252339176946802719),(1914,7084252339178893434944),(1915,10293733599277256081474),(1916,117660630065216),(1917,136353804714048),(1918,12765628837499559469085),(1919,12359881541468409315402),(1920,1562817797959811164),(1921,16241590296),(1922,1026919682966642856),(1924,10551803340134145040398),(1925,1418683915904303130),(1927,5801348568476083368658189708288032),(1928,1771099123350495289370),(1929,9335110972018800468136),(1931,9335169500120178032760),(1932,73450656238788712510881960),(1933,6369290704535133481699118665924639),(1934,15705227370),(1935,8855491099955487432747),(1936,837756396002205711),(1937,8043618171440365453447),(1938,1139544861915488429),(1939,14362476560),(1940,981883686357368922),(1941,136355549724784),(1943,940906973449409311594649436220),(1944,9150593985088197378200),(1946,14362574876),(1947,299615645461932316529529192465),(1948,12885844032),(1950,76471679380617293550944424),(1951,309519165923789306921090285597),(1952,106696853877670357468831776),(1953,15704465514),(1954,9298239962829606887517),(1955,16644784218),(1957,14631485530),(1958,684603224963620951),(1959,16912449657),(1960,11585361491348481859613),(1961,8855139800492855271457),(1962,846779545692659869),(1963,32342160285446053338234894),(1964,1581143),(1965,626472924476817994559859818664),(1966,1135043461848637627),(1967,16913465468),(1968,9298276039464039702743),(1969,16107118704),(1970,16108044335),(1972,11946475567),(1973,16644964464),(1974,968361891486384273),(1975,80273610948729),(1976,136349240868998),(1978,87971601817739),(1979,133602340921478),(1981,1094495120403980427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ba4f6c0f31605 0x2e1427f4a1b875a 0x10446f044ff8afe 0x2dbe08a880e9607) (w 0x2dde443852b0fe5 0x129e2a784a70af5 0x32525c2c1a10f49 0x23fc40780830336)) (q (w 0x1f2a5e7c8330f8e 0x6644074b05960a 0x6644044c739066 0x2b742bf4d17905a) (w 0x2c140cc8b849a33 0x15ec27a8c14970b 0x26c40508a6e89eb 0x239662b88e48143))) (q (q (w 0xaa44cf858d1a49 0x25e2537c5dd1c86 0x29c45834979889e 0x45447a4a718afe) (w 0xb8c0fe4c15900a 0x34f632f8e2c9a4b 0x1f8440289ed1051 0x15b24f6c8e3111e)) (q (w 0x345c3f24d478a4a 0x352624e84c29a2f 0x34426b5cbbb090d 0xd96172873306ca) (w 0x37a649382af0f79 0x1614172881506c9 0x1ccc51e8584902b 0x161240ac8150c12)))) (q (q (q (w 0x16b44ef4e1985ca 0x18dc6eb45af8b5e 0x14ac34188f513bf 0x240a71fc35918aa) (w 0x77c3f087bd10de 0xcd20ebc1d703b6 0x375c47a812116aa 0x230c42686370cfe)) (q (w 0x1a046ad86708243 0x1343ae84030242 0x1e342e385c9044a 0x1ddc3bd89d10eca) (w 0x7472e82a90b66 0x1bc4356898d0512 0x243c461884d0c3e 0xd5c2ee899f0492))) (q (q (w 0x1db43c18a6e803b 0x213430f8357003a 0xccc28285c8803b 0x1e0c3bb86ad0eca) (w 0x19ac6eb861111ea 0x7453b86830c6e 0x7612485dd0cbe 0x89472c86e70ebd)) (q (w 0x1d9451f85c70552 0x1e7c3ca879b0de2 0xc41248903003a 0x249416085dd045a) (w 0xe6c32f892d111e 0x20543998987053e 0x7618685850c3e 0x13671f89b919a9))))) (q (q (q (q (w 0x19ac2d88e530415 0x28fc4f9860f133e 0xacc15b87550ea2 0x76c3de896f0816) (w 0x2544026880503ae 0x243c461884d1206 0x1e7a026c1970cbe 0x28ec3de8e3f1d1e)) (q (w 0x74c0f388051052 0x223c0cb804d03be 0x315a026c5dd0cbe 0x305c47a8c150a56) (w 0x201471f879513a2 0x1341ce8e2d06f6 0x24b444789250bba 0x1ccc4c3801d0cbe))) (q (q (w 0xc541868585102a 0x375200ecf630626 0xd6462a868313be 0x305c47e404d901a) (w 0x65c0ef890b1cf6 0x103c3e28941130e 0x486186831319be 0x1f12024c0491215)) (q (w 0x74c0f388311782 0x8b42ce8e4283af 0x177414f82bb0c22 0x23f408a8c56844b) (w 0x1e544e88c171baa 0x225c4c3880d009a 0x250449c89330bba 0x18dc6eb88fc809b)))) (q (q (q (w 0x177453b86830a4a 0x142424786f88553 0x149408f83ff0d02 0xd5447e8af10416) (w 0xaa460b82b70b3a 0x27cc7458b110c1e 0x11544e88765147e 0x20c43a787550ea2)) (q (w 0x77c0e281211216 0x2474469885b130e 0x250449c89330bba 0x337c20787c504ca) (w 0x20c2090c30d0626 0xaa603f80831362 0x25a43b387770449 0x242c154898d0dd6))) (q (q (w 0xa7c15d822d0062 0x103c3e28121073a 0xc341898cdf06f6 0x24ac44b8933009a) (w 0x161400e89411272 0x1a200ec8150e66 0x1adc30980a90bb6 0x113c11f86d1147e)) (q (w 0x1ef46f489a9030a 0x79c6c98a3b198a 0x197c716890303a6 0x1360cb839b0732) (w 0x27441988b93176d 0x10cc58341218df6 0x15f43de8a87058a 0x2444221844f0afe)))))) (q (q (q (q (q (w 0xace23984c2844b 0x29c422c8d5f150e 0xa7c6f4839d04fa 0x89648882250c2a) (w 0x139c5358e310afd 0x2edc2348b7a856f 0x1a143ca89d10242 0xd6460a88f50a56)) (q (w 0x2a1c26142bb900a 0x892160c47916c6 0x18dc33581210eee 0x305447a82bb0a56) (w 0x38b41ac82b70582 0x3a3432f8911100a 0xc54186804d1dc6 0xc44c38e470626))) (q (q (w 0x742c28609045a 0x1367a78f63102a 0x2a52112c1df1d19 0x284075802d1a5a) (w 0x2860ef8d2b1362 0x61425f8e810d99 0x150408483e511ea 0x15ec25583c50a3e)) (q (w 0x24445908ab70afe 0x2f5469642bb894e 0x68415d8a870aa6 0x21c25380a11052) (w 0x103c1ce87bd04f2 0x24443f08e2d06f6 0xc341168e470cbe 0x261c3048313062a)))) (q (q (q (w 0xc40268e8d03be 0x742c28609045a 0x75e0cb81d6809b 0x1bb45c685a70519) (w 0x1b4408782af089e 0x75c4188cc50f8a 0x75e0cb81d303ce 0xaee0c78b8902a1)) (q (w 0x3d445b243ff84aa 0x66420e86cd13ae 0x23f408a83ff1062 0xc4c16087e91baa) (w 0x20341ac81d7062a 0x24ac49c88d5123e 0x242c4c38941112e 0x1614304822d0062))) (q (q (w 0xffe0268815003a 0x6846fc82c111f9 0x9e425380a11062 0x103c1ce87c5053e) (w 0xc4c03987e906f6 0xffc0ef830d062a 0x182411680311216 0x24e449588970b0a)) (q (w 0x74026891f11aa 0x25e200ec987102a 0x14ac5b2404d855e 0x357c5438aac80e7) (w 0x3a32050c4591412 0x325213cc22d0062 0x221c3f987ad0106 0x1e844ec8e4e87ff))))) (q (q (q (q (w 0x201451d87bd11ea 0x197c4968925111e 0x74c0cb8d930817 0x17bc5b5440f83ce) (w 0x103c247c479136e 0x1814399827903a6 0x747ae822d130e 0x8b401882250b0a)) (q (w 0x1bfc1548d7a844b 0x26b441887c5021e 0x77c0e981e7101a 0x65c11288971216) (w 0x3d7411680310c0a 0x321a112c585003a 0x63c0c982551ec2 0x364c5c2840a84ab))) (q (q (w 0x16fc13f83888817 0xe265f882cf08c6 0x9e415b83150816 0xc4c12a848f045a) (w 0x3d743028733044a 0x9e64c38585003a 0x375415b83890181 0x9e44a0890b1062)) (q (w 0x18143998255091e 0x3d741168031130e 0x7411283130b0a 0x95669e8cde8183) (w 0xc4c0608875061a 0x7c2060c01d044a 0x1a942c386e30002 0x16442e3400183ea)))) (q (q (q (w 0xbbc11780010b1a 0x2d4c199828f04d2 0x1bb40fac249131a 0x1b3436889d70ece) (w 0x181c0604225823e 0x2af42c2401d803a 0xc3479e40c1803a 0x9e61b583131b22)) (q (w 0xeb45cf8b751a65 0xd0c31a806104be 0x18141728de30e66 0x741b580c104f2) (w 0x9341898f3c8183 0xb946f1873317ee 0xdac06085850c12 0x14fc4db40c1803a))) (q (q (w 0x43c15489a884f3 0x8b4533880d0f8a 0xade16a8b528553 0x3a4213cc47904f1) (w 0x75c40643898062 0x75e0ef865f1272 0x18c2205c1d31d21 0x1a3c6e585990146)) (q (w 0x3c4c13c440f9e4a 0x8fc03445878a7e 0x38bc2f986b70152 0x23d471686d1089e) (w 0x382449387bd1bd2 0x161c6f584bd03ae 0x3a440ef81e7198a 0xc34189839b0816))))))) (q (q (q (q (q (q (w 0x8b44c380310c16 0x65c00e85850182 0x14fc2ea827880d3 0xe6403441d788f2) (w 0x1fb40d687a680d3 0x357a1cccb85160a 0x15f462182d3043e 0x33ba10fc5550d26)) (q (w 0xb146f98eeb0332 0x331c3e243998732 0x102e32f85a11272 0x23d45db84691505) (w 0x1bb4146840b100a 0x147c2a88a15147e 0x61434986cd0da2 0x381c14f8cc505a6))) (q (q (w 0xb1469e42d39bd6 0xe6425e82d30596 0x192c748821f03ae 0xc41ce840f0b36) (w 0x2f4418a860b061a 0x261c2c280690626 0x1a600e80c1045a 0x1a41be8d3d1e2d)) (q (w 0x1a600e830d0626 0x1e9a0ebcc1911e9 0x87e41888231e6e 0x2014234847903ad) (w 0x75e0cb81c51e62 0x3bf447a84791e61 0x42456b88f48597 0x1ef40428b8f1312)))) (q (q (q (w 0x37ac165880503b6 0x1b544e8831503ae 0x112c2b8875b0e9e 0x1ccc5fa8911124a) (w 0x1a430481970b0a 0x30425e801d130e 0x11e460c88fc83af 0x72c798880d08d2)) (q (w 0x3cc20e5c197038a 0x23f43e2847903c2 0x7860878efd0f16 0x26240848ad711f9) (w 0x76c3e28085171e 0x72c41881e1101a 0x1d6c3a786d513a2 0x247c499844b0ae2))) (q (q (w 0x1ccc5fa81d70cbe 0x1a430481970b0a 0x30425e801d130e 0x9520e5cf6b1d22) (w 0x75e18689ef0626 0x72e00e80690396 0x315a0f0c31512a1 0x149c58b82cb93a6)) (q (w 0x47c5cd42d3822a 0x76c0e287c51062 0x23f420082d3101a 0x12f432f89331216) (w 0x3042c281e1158a 0x132c03489870c12 0x255a0edc1970396 0x76c0eb41e1862a))))) (q (q (q (q (w 0x7403481cb03c2 0x1ef46e288f48397 0x76e4928829100a 0x20343e28dc511f9) (w 0x76c32f89331062 0x1ccc060858504f2 0x7403489870c12 0x72c0f381df03a6)) (q (w 0x3dac00e806903ae 0x72e1c4822c80d3 0x23d20ebc3ff102d 0x17a20edc92503ea) (w 0xa8c15383530842 0xaa478d8a6918ae 0x24cc40687c511fa 0x1bb40ed865f10b6))) (q (q (w 0x1b444eb8a150ece 0x37ac7048e070d9a 0x187c13c8cc5097a 0x74c0ef81e70b0a) (w 0x1ccc306867d032e 0x1a400e89870c0a 0x3060e580c1045a 0xc4c1868a1d04a9)) (q (w 0x181c034801d0182 0x89420e401d80d2 0x10744114069811a 0x18cc2528f308183) (w 0x72e23e8b2105ce 0x78624886c71031 0x2d20fac1bb0f5d 0xa3a0b5c0b902d6)))) (q (q (q (w 0x34c2112c2891bfa 0x1f4212accf9037e 0x28f213cc87f037a 0x2d3468842a38e9a) (w 0xa9e1728b1f0e66 0xa9a154caa31569 0x70c0c74313827e 0xe261718aa486fb)) (q (w 0x2a921ccc65f12a1 0xa8e2c282e50546 0x2fa41ffc7030e1d 0x22a449387e106a2) (w 0x7425e865f125a 0x2e24516440b8546 0x102c0cb81e1154e 0x375a205c987003a))) (q (q (w 0x1c2c47a89f314c2 0xd443d48be90a4a 0x249c3f089250bba 0x12f432f892d1152) (w 0x7420586090e66 0xe6415189870b0a 0x9540c943998aca 0x7fc51e4255832e)) (q (w 0x103e04b8b0c8817 0x161e18580db184d 0x163647a84791939 0x12f432f892d08d6) (w 0x7474982ad130a 0x2a9c559871288d7 0x197c40287bd1052 0x65c0db81bf0356)))))) (q (q (q (q (q (w 0x74749846b0b23 0x11ae1518585045a 0x197c73485250b19 0x16367718351130a) (w 0x16ce3de840f1051 0x171e0df81ab0cbe 0x3a4c2e3858d1e9d 0xe64151858508d6)) (q (w 0x26ea1cccf63003a 0x19b41a888f50a4a 0x16447a784bd0cbe 0x34c26184791d26) (w 0x16141cc84cb09a2 0x2d2a235c01d0546 0x14942ee8e690ad2 0x19bc1a888f5124a))) (q (q (w 0x15a625e865f0cda 0x3d3a2c6c44b1a4d 0x11ac3048e930ad2 0x134406984c308f2) (w 0xa8c2c283990996 0x146a151cf63003a 0x19458784830d12 0x2c7c1a183470e66)) (q (w 0xd141b98eca8733 0x15a604b81ee88d7 0x51c02d8d0d1535 0x378c1a3836f06e6) (w 0xe622c8c2e504ae 0x944765439985ca 0x341cc446b88d6 0x171e15485848733)))) (q (q (q (w 0x7ba2eac5db0d29 0x63c047805d18ee 0xb8c0fd45e9832a 0x1fb2307c3450686) (w 0x1c6a308c13f026a 0x25ea335c13b025a 0x114c777467f8e22 0x3bc2b8856d0d46)) (q (w 0x270c2b8468389ba 0x8b434ac44b0d13 0x1b8e354897a8d4b 0x1d76156866f0c2a) (w 0x3a4c352875f8896 0x364a352c22d003a 0x1db674981ab031e 0x7d43e9477b832e))) (q (q (w 0x743bd86a483eb 0x205602d8e768ef7 0x34a437cef31031 0x255e26584d10986) (w 0x37aa4bcc13d1459 0x1a940d581970326 0x1dec02d801d1d26 0x1c4c0948804933f)) (q (w 0x267c6c981b70cbe 0x1dec74986a50356 0x2814352cf63003a 0x95c70c83468ef7) (w 0x122407c8f30933f 0x1cd4360846f01ee 0x6c06486a30006 0x11a436a89591312))))) (q (q (q (q (w 0x15942b68b0b0eb6 0x31b443e401b823e 0x253422987090e3e 0x19c2229c18315fa) (w 0x1e342d88c6d0c86 0x1d4c3c288410e22 0x3c434186990eb6 0x114e08f845301de)) (q (w 0x3b1c058803d001d 0xae43de806f03aa 0xe5a244c911053e 0x197c03f848907fe) (w 0x12241cb43ff861e 0x253457987090122 0x1f8418783ff1312 0x149c290880508a6))) (q (q (w 0x23d400d851f0a46 0x19744c280470cfa 0x243c461884d0cc2 0x244456b43ff8cbe) (w 0x14244e88e7888a7 0x2443de45b1823e 0x20145e682b90912 0x16c428f85670a4e)) (q (w 0x2544187895708d2 0x114c47a83ff0cde 0x3b7c25e865f1bd6 0x159400e8e93130a) (w 0x1a94151877b133e 0x1ea42d987e087ff 0x23d45ed85270572 0x12f432f88051446)))) (q (q (q (w 0x15ba244c01d1d26 0x724293896f1796 0x223c4a8880511ea 0x12240c98e930cbe) (w 0x5fc09f812b0282 0x122602d8565003a 0x197c48885910b09 0x10e428645b1826a)) (q (w 0x16341e384c908d2 0x182464e892511d6 0x1b5450789d1030a 0x261476f875b0e9e) (w 0x2da21cc1090ae2 0x1ef40ea83d71346 0x2f340a6829f0572 0x131c76f866f08f2))) (q (q (w 0x13444a880d30986 0x20a422584390996 0x12242d88e930cbe 0x1a941518565003a) (w 0x5361ff805b00ae 0x372151c4730c65 0x11f459081cb0202 0x15944c38edf05ce)) (q (w 0xffe0a6865f0e26 0x228221cc2e3068d 0x32744c344899dea 0x5347b784d181b2) (w 0x6ac3f6414d87fe 0x14621ffc86f036e 0x6ac414458d8a96 0x16ce32f85b19152)))))))) (q (q (q (q (q (q (q (w 0x190e0cb801d0ed9 0x1ecc4504661829a 0x20542d946719156 0x6dc69588048d07) (w 0x65c32f88a90e26 0x740a686610d06 0x20ec0d587068cc3 0x7433085b28d07)) (q (w 0x1c520a6cf63029a 0x225c43d82ad0a4e 0x167c2d089ca8cc3 0x115438acd210d4b) (w 0x2acc0ca87c500fe 0x1d4e00e88b1055a 0x1b4451f872b14b5 0x1db6225841d011a))) (q (q (w 0x225c15687531062 0x1984406892b10f6 0x7445885c711fa 0x161456b814d1272) (w 0x171e0a6891f130e 0x1c74330cf770b09 0x267c2e3c14d0b8e 0x93411380128ea7)) (q (w 0x161459b8ab514a2 0x53448f87530e3a 0xd2c2d747538b8e 0x28fc1ca8615069a) (w 0x1d6c3aa8711069b 0x2fb464e45af8ae2 0x1dee58b874f13a2 0x1004033825b1265)))) (q (q (q (w 0x1bc234850d07f6 0x1d3c3e289d1193a 0x1b42033c5710f16 0x96e4a68709069a) (w 0xd3626d8c6d1bc9 0x75426383a9016d 0x1f14037834d0fd2 0x1c2412d829f0572)) (q (w 0x2474469885b129a 0xd36265844b1256 0x1cf435180ef09bd 0xf5c1ec86d70e3e) (w 0x256c4c4808b098e 0x216c03384cb069a 0x74458891d11a6 0x112c4958667008e))) (q (q (w 0x149c40685210a46 0x2814418811f0ef6 0x1d4c44b89870b8e 0x19e0a688fd1272) (w 0x26243e282b904b5 0x1484033807f0122 0x112c08f877b0a46 0x2474469885b11fa)) (q (w 0x74458892b1272 0x28144188753112e 0x2b5c0a685c7130e 0x53448f89870b0a) (w 0xd36173847e80cf 0x89c18081010651 0x11f4590830b01ba 0x261c2c283a985ce))))) (q (q (q (q (w 0x742e380670e3a 0xe641534067829a 0x149c3bd89868733 0x4d40a3880d11fa) (w 0x19c084814d1272 0x21ec156876c88ff 0x261c3bd88fc8b8f 0x53449c80670212)) (q (w 0x225c2e3892a8e7b 0x149c406812b1062 0x19c23f88fd0e7a 0x53449c801d1162) (w 0x1d4e3c78d268b8f 0x131c23483c70a1a 0x216c2d784cb0986 0x112c44b891d11a6))) (q (q (w 0x15822d7c8fd0802 0x268c05b80b503aa 0xe0c14185fd078a 0xa7c14e822719be) (w 0x10045cd87c50b5e 0x24cc5fc8bf50b8e 0x24ac46a891f0e66 0x18402d80570212)) (q (w 0x74458847f130e 0x20c429185211272 0x19c293880d0256 0x1cf429289410b0a) (w 0x10722d7c14d11fa 0x216c156844b04b6 0x23f444b891d11a6 0x182443d425b9062)))) (q (q (q (w 0x4ac2d7825b0b8f 0x14842938523101a 0x11fc49588fd0e7a 0x24e400e88b100ce) (w 0x151c541425b829a 0x11e424789b70a8f 0x16be48f87330b0a 0x16bc2e383cd0b09)) (q (w 0x96c0a081371062 0x4240a6847f130e 0x134438e425b80ce 0x19e0a6806704b6) (w 0x20c46958ab30e39 0x6fc0d5880d0f8a 0x22c40338197036e 0x3632033c01d029a))) (q (q (w 0x53624383bb0936 0x65450282a91936 0xf405a425b801a 0xd1c12b82a8807b) (w 0x28b21e6c58505ca 0x19c30389870712 0x53464e43cd879a 0x11fe1a88e68829b)) (q (w 0xaac37744d18a4a 0x2acc03f87bd089a 0x30644148805032a 0x3274234840100d2) (w 0x92400e88a90c3e 0x30542938e4c8b5f 0x20a452488051446 0x16bc4a8840100d2)))))) (q (q (q (q (q (w 0x197c45489250492 0x741168987097a 0x161430f83cd0aca 0x19c30280670c0e) (w 0x16be4cc8c9c879b 0x28b417389990c69 0xf343998585130a 0x17f669789868b8f)) (q (w 0x171e03386050b8d 0x28b2208c4250821 0xea62c289870752 0x265c00e83cd0b8e) (w 0x171e0fe8c0a879b 0x24b2153c2a70815 0x12f432f88a908fe 0x261432f84528817))) (q (q (w 0x1fd21e6c3cd0b0a 0x2a92229c8b30a6a 0x5044bc447f8c0e 0x19c172847e8e7b) (w 0x11a4785476d8b0a 0xb5464e83350802 0x197c4928249154a 0x261c1e68109097a)) (q (w 0x1db63b68997045a 0x197c2058eaf11e9 0x19c303876c8ef7 0x35c06c86348edb) (w 0x14542a3848e8f0b 0x28c40fe8063026e 0x11e4650873d15b6 0x1db43c289871412)))) (q (q (q (w 0xf361e685850e66 0xf34247c60500cd 0x151e25184c2879b 0x1db60df81bd0f45) (w 0xf323c5c197031d 0x2a9c7b846438c86 0xf323c6c197102a 0x190c3c6801d0b66)) (q (w 0x6d43d7478d879a 0x25c362c6c50fea 0x65c12a81290326 0xf3400e86430b66) (w 0x6ac45342558f1a 0x96c1cc43cd904e 0x360c2268be484b7 0x96c302893314ce))) (q (q (w 0x19c3e282ab0b0a 0x22c443d871d11fa 0x65212dc01d04aa 0x1c7412d8399811e) (w 0x95438e8a0504aa 0x341d4866104b7 0x65212dc01d04b6 0x261a1d4cd4300ba)) (q (w 0x247c2c2864395ae 0x203212dc25504b6 0x24cc1a183751d4a 0x1c741538b1f05ca) (w 0xa9417780ce854f 0xccc5a9850d04d2 0x24cc5338401131a 0x23444b811f123a))))) (q (q (q (q (w 0x2854376860510f6 0x107436686d113ae 0x19c47e82a7112e 0x22c412d88310356) (w 0x187c12a887b003a 0x247c32140cf8b0a 0x33e12a8585019e 0x33c12dc60700cd)) (q (w 0x33c2fe8584819f 0x9a60e38192819f 0x32a2153c2d51d05 0x131a177c24914ca) (w 0x1c64c45fd805e 0x198612b83468c87 0x1de2151c64b0545 0x11f431a46478c8e))) (q (q (w 0x288c10342e785ce 0x21344618925111e 0x192e6868328840f 0x2b23c6c2e31815) (w 0x102428a478f89d2 0x205625081068f53 0x146c23d805f1459 0x1cf464e819510b7)) (q (w 0x10240a3851a90df 0xfa61f483d690f7 0x21f64bd82ad13c9 0x27f23d4c7a915cd) (w 0x23ae6ca82e5027e 0x292a4a8c5db134d 0x2a64550495b89d2 0x25e62278ca492df)))) (q (q (q (w 0x1e8a026c0870099 0x6e43d2499f8366 0x267c3e449ad835e 0x1f040dc87e4933f) (w 0x26de1248c309363 0x130234dc2b90d35 0xae45ca49c387aa 0x277e0dc80169397)) (q (w 0x279633d86371375 0x1c624f7c47315c5 0x1a6a4fec13b027e 0x23341e24a1d86c2) (w 0x1aa41c84a5b922e 0x29a606a80ea94c3 0x3b2537c13f1585 0x3932076c1070602))) (q (q (w 0x26b44cf4a7186a2 0x23fc5918c08933f 0x315a54ac9350f8e 0x315c47f47538ea6) (w 0x2dbc47f4a99926a 0x1fcc57088929537 0x221c44887ad1132 0x2a9e79788f69547)) (q (w 0x1bbe20082490ddd 0x285454c8509154d 0x107447b4aad93e6 0x31943848249129a) (w 0x2e744594abd872a 0x22b43fa88a11156 0x1fb45ce882c95c3 0x1e92579c8211056))))))) (q (q (q (q (q (q (w 0x1f6a582c1a7033a 0x66468b87e3173a 0x47c2844b0d95e6 0x2146748c56966f) (w 0x244c3dd811f0802 0x2abc23188f3104e 0x32341eb4b4b8886 0x2d560ca8b4d898e)) (q (w 0x2d8e48281ab1155 0x1d4a5b7c1ab1141 0x332434d4753823e 0x241c48287b906a2) (w 0x6fc450469b9146 0x6fc3df4b758f6e 0x2d9c4ed8a7696f7 0x2414708882306a2))) (q (q (w 0x2e16451890711de 0x20aa5b7cb6f1041 0x1d0462b4b8d96c6 0x1f4c0cc88189727) (w 0x68c3e441998fea 0x2bce5868af3172b 0x2c3608a83591c99 0x329c4504b9d8802)) (q (w 0x2cb6596856c973f 0x177442e4bc18996 0x100461b88ad14ee 0x27443ad871118ae) (w 0x1d444f9874f0eca 0xd44553485d8ada 0x2f7c3ce4aa79142 0x23e43cb8aa69797)))) (q (q (q (w 0x22ac75888188f2f 0x1c444e88c391142 0x2f462b6875b0e9e 0x1c4442e8c371155) (w 0x29da5eac56d0eb6 0x6ac416844b1796 0x112c6264bcb86a2 0x10045e588ad1032)) (q (w 0x15943cb8bd5171a 0x23e4758882c971b 0x340409488389797 0x6fc3d6818f0316) (w 0x20e643f819704f2 0x27225eac1a31139 0x158a5efcc69038e 0x1e925f2cb6d1a92))) (q (q (w 0x10041248b0d1862 0x3d0c4994bf186a2 0x65c0e88bf11813 0x181c2f7822d1a9a) (w 0x1eda605c51f1a96 0x9240cb81d11862 0x181c2f7822d1a9a 0x118c3db4c179a96)) (q (w 0x305c47b4c198afe 0x386a605c3511816 0x22ac3fa8b9d0492 0x302e28f8c0b1142) (w 0x1efc5db87411971 0x2e725f8cbf1100e 0x22ac3fa8c178492 0xd446184bf197e2))))) (q (q (q (q (w 0x1edc626c2491887 0x2fc462ac8f71142 0x65c0e884c308d2 0x147c60589ef1a9a) (w 0x39325f8c607045a 0x2a6c59184011442 0x2fc449a88ff1166 0xcac303822d0a3e)) (q (w 0x1bf42d2891097e3 0x1eec16a8af9010e 0x3444124846906a2 0x28c405688a708c6) (w 0x165447989131246 0x71c5ef857f043a 0x181c116851f17e2 0x2b432f891e8dfb))) (q (q (w 0x1bf45f28bdf1222 0x18dc09046fd8c0a 0xd6461b89bb0e12 0x2f961248ece8f77) (w 0x383c20e82d50a6d 0x20ac403808d033a 0x14de1a88e2717ca 0x2fc637e851f1c36)) (q (w 0xd64605cbe51c35 0x1bf45f888ab0fea 0x27647044bf18a3e 0x2766703808d0f42) (w 0x22843fe819d1c36 0x1bf45f8882111ee 0x168c117800097e3 0x2344c68441051e)))) (q (q (q (w 0x20043f68b530b96 0x1bc4356872b13e2 0x1d14586835506ae 0x315c1248be50e92) (w 0x1fb2000ce270802 0x1ab4787841d0f42 0x11a428487490daa 0x35340cb81e70986)) (q (w 0xcac713801d13de 0x2fc4303822d0a3e 0x66c60c422f8dfa 0x23dc3fe89d9032e) (w 0x181c116822f1042 0x2884605422f8dfa 0xe721aac51f126a 0x2f3c1a4829f03ce))) (q (q (w 0x8b45f2808d131a 0x1b541aa88b30c0e 0x2a6c62b87490de2 0x8bc49a88ff1066) (w 0x8be30286fd0a3e 0x3934618811f0f4d 0xd56124840106a2 0x20644c4874316cd)) (q (w 0x2af21aac40106aa 0x1efc08f83510556 0x33141aa882b1156 0xaac4bf435598aa) (w 0x20cc4598b230f8e 0x774662835511fe 0x15fc116819703be 0xcac28f8b4b0c0e)))))) (q (q (q (q (q (w 0x27ac5b243558a9e 0x1bf43028354873b 0x13441ef422f845e 0xee41dd855a86ab) (w 0x157c0b18b5487bf 0x141a37ec22f07be 0x92474185cb1682 0x1d944e886fb0802)) (q (w 0x241446383549003 0x27cc34285931002 0x187c61c87090e16 0x323404f435586a2) (w 0x25fe0c98b890b27 0xa7c4bf8b4d016d 0x181c116860d06aa 0x2acc6478844816f))) (q (q (w 0x23dc1248c310f6e 0x156c2158433016e 0x147c37e8d4b0bde 0x8bc59083df0abe) (w 0x2de1a88607045a 0x2d5237ecb7b1209 0x924726897f8212 0x340439049d98802)) (q (w 0x1bf40de8ab30fc6 0x157c28f89d9120a 0x8b41178b2107be 0x1bf605b83510c0e) (w 0x1bf44778f6d16e9 0x8bc59080b7032e 0x21c691856e816f 0x70c7b646fd889a)))) (q (q (q (w 0x147c37e87af13b3 0x181c1168b210abe 0x228445584011146 0x130c50a8be293d7) (w 0x2af60438b310e52 0x2af4598cf6d0f5d 0x228c20089eb032e 0x8b405b88a11156)) (q (w 0x8bc590851f0c0e 0x1f740dc87b8816f 0x4ac2c9476d8eda 0x2da4f5c18f0326) (w 0x7044f540b78c0a 0x10040dd86fc93d7 0x3ca46fb8e21002e 0xc94004800f1be6))) (q (q (w 0x2c844f5801d0642 0x181c11681c510ea 0x5a40c743218c0a 0xf0419082cf1c6a) (w 0x181439985ef0ab6 0x157c28f80b7038a 0xaac54a40b7845e 0xc861958daf0f8e)) (q (w 0x2434590855f13b2 0x181c11688b3045e 0x1f1a4ecc605016e 0x21824e3cdaf138e) (w 0xb3c55480bb0472 0x10cc3a2872b138e 0x10042ad85070856 0x130c49a85ef08d2))))) (q (q (q (q (w 0x21d4302822d0e66 0x23fc4ec8607038a 0x157c28f80b7121a 0xa1c4c440b7845e) (w 0x2cdc3a487470daa 0x1c2461b41c5823e 0x11a40e2882b1002 0x147c30384c3045a)) (q (w 0x26ba167c351016e 0x112424a878705e2 0x1e7c2b7856d0d0a 0x30da178c3510eb6) (w 0x92417888758e22 0x156c20a8607045a 0x23dc73487330bde 0xb3c47788b91042))) (q (q (w 0x2dc30f851f06a2 0x107470d42cf845e 0x271e3a486d505e3 0x22ac4ecc11f18ae) (w 0x147c16788a11032 0xc740f042cf816e 0x2a564118deb13d7 0x2a545b1811f1d59)) (q (w 0x147c1a88607045a 0x2a5611780b7059e 0x336c3b485a30881 0x1cac30388a9045a) (w 0x47c2008c570e8a 0x147c54a88191156 0x2dbc4774a95816e 0x2dc11782cf152a)))) (q (q (q (w 0x1c2c37d839c859f 0x30142b7439d8e12 0x26ae4d58c36952b 0x315a167c605059d) (w 0x47c4828aa992a6 0x2d06046822c957b 0x2d2e08f8b8b166d 0x1d0e62b87430839)) (q (w 0xb3c5a6c3170039 0x6ac4e38a98859f 0x20cc47f811f1166 0x21824e3c51f121a) (w 0x18144e34a998636 0x2de16780b7045e 0x2da117c2cf1ebd 0xf5a05bc22f062e))) (q (q (w 0x131c6ab8b551e46 0x32340958a02845f 0x8bc0e38193031e 0xcc459c8684859f) (w 0x271c1a88ea2938f 0x1d244e886ad0f2a 0x2ce66f5811f166e 0xf5c5a9c163191d)) (q (w 0x30da5b1c4c716aa 0x364c3888b7b833a 0x11f45db82cf0e92 0x130c40288a908d2) (w 0x2e2e32f832b0a3e 0x14245e7c4690985 0x178c5f1c79513a2 0x47c42688c3121e))))))))) (q (q (q (q (q (q (q (q (w 0x364c08f839d1152 0x2c8463482cf07b2 0x249c195851f1222 0x178e05b865f1716) (w 0x197c2f183511151 0xb3c5bd88308bc7 0x130c08a847d073a 0xd44195851f101a)) (q (w 0xa0a5bdc5e31162 0x2a940b8816f057a 0x41c18783d519be 0x1fa401f8bef0632) (w 0x65c0d381a30f8a 0x1ab419882d5186e 0x2cdc5a58749047e 0x247c63484c308d2))) (q (q (w 0xd4408f839d1642 0x1a1a0b8c5db0a3e 0x20c408f817117c6 0xd445bd8b21059e) (w 0xcac28f85e31162 0x1ef45908f6c82e3 0x1dec0df81970b62 0xcac32f89031152)) (q (w 0x2d545a98066859f 0x1dee3a88b168bc7 0x178c4188ec10356 0xb3c48589391162) (w 0x147c0b8855f07be 0x5c67a3801d016e 0xfbc61b81971d31 0x178e2248730859f)))) (q (q (q (w 0x27444e085070ade 0x125461b87090e1e 0x1a142ef840110ba 0x11142f144958d0e) (w 0x2704283856f0916 0x12543ca879d13a2 0xcc224ac40110ba 0x256424a86ad018e)) (q (w 0x3b040d587490d9a 0x24544168bcb023e 0xe741c944958c3e 0x22ac415811f0356) (w 0x71c1f2857e8bbf 0x178e11784c718d2 0x2b448ac32b1642 0x1e544e34b4b82e2))) (q (q (w 0x2d4e3a489d10d5a 0x1abc4168bcb023e 0x47c5a98b3696f7 0x130c2348b7b1056) (w 0x2d2c05b851f0e66 0x2b4167867a96a7 0x27445e78b36859f 0x2dee31b86850f2a)) (q (w 0x389c5718ba51541 0x2e2e056851f1aae 0x7744168e710f4d 0xe7474c8a3f023e) (w 0xb3c2d483ef0e1a 0x3a62167c0ad0cf6 0x2b425f83e51456 0x8b41568390974b))))) (q (q (q (q (w 0x2cdc4168bcf8c12 0x1c444e88ba508d2 0x18dc342879f0f2a 0x2b4634851f059e) (w 0x32c45bd867a859f 0x2e2c63482cf1032 0x2b405b851f16a6 0x315a167cb4b02e2)) (q (w 0x15fa5a9c5dd1e02 0x2e2e0cb8b7b9346 0x1b54304822d083a 0x206408f85090e92) (w 0x2d4c45584c308d2 0x31a4658867b0c6e 0x22b440c87f5023e 0x2d2c167835106b2))) (q (q (w 0x5c405b851f015a 0x2d2e15c87bc859f 0xb3c1ef8b630abd 0x17142d185b096a7) (w 0x283c3b28b171a4e 0x17742258795153e 0x177c200849514ee 0x185224ac4af170a)) (q (w 0x8b411282ad0b42 0x208c304823f0896 0x2cdc2ec8829105a 0x89628f84690c52) (w 0x130a2efc9eb162d 0x1bc44e88a3f044a 0x1e543cd8431084a 0x12a4342855b0f3e)))) (q (q (q (w 0xb3c5a984950c6e 0x89628f80b702e2 0x89424ac0ad1541 0x2dc16783df02e2) (w 0x29dc4ed8c56844b 0x1e744e085de8f37 0x125428f86370d0a 0x5c411288ad1146)) (q (w 0x2dc1678b5307be 0xc742488b16844b 0x11a459b89d10e9e 0x2dc45684c30a3e) (w 0x8941a888191146 0x8960b882cf16a6 0xb3e36689d71d55 0x160c35682b70c61))) (q (q (w 0x100462b87690e92 0x36fc28342b7823e 0x1da66ac882c8bbf 0x8960b883170449) (w 0x191c31b8a2b1a99 0x23cc28f8d57092a 0x8944508351016e 0x167c623479d82e2)) (q (w 0x30e459389db8e12 0x1edc04282b9089e 0x65c0e381dd1042 0x18dc4e7839093d7) (w 0xfbc3db867b0572 0x31a44f5857f1abe 0x5c428f879d0a9e 0xd4405b88f911e6)))))) (q (q (q (q (q (w 0x1e7611288f51142 0x2d7a4f5ca951141 0x131c1eb8a2b991a 0x27ac0cb8b75173e) (w 0x12742ad842b0866 0x112c1ef851f0986 0x89447c879d11de 0x5c60b88317016e)) (q (w 0x8960d58b4316cd 0x7143ceccf50459 0x131c419819707ae 0xcc416a822f1a9a) (w 0x12745db87490d5a 0x2884261846908fa 0x147c6ab880f1536 0x5c445988ff0656))) (q (q (w 0x27ae32f8940838b 0x24560b889231229 0x7743e382b91bf1 0x69c6fc4a9f832e) (w 0x15fc6af87c70572 0x153c48a8833153e 0x22cc47f8923038a 0x5c449680b71276)) (q (w 0x2d8c5a28832838b 0x2434261844b08d2 0x147c0e2855f07be 0x5c449d88b311fe) (w 0x2e3c3e341c5816e 0x65c0f386d51066 0xf146a6874916da 0x130c234849d176e)))) (q (q (q (w 0x147c6ab880f1536 0x31a248ac8ff1246 0x248c48a81df16f6 0x1faa48ac1c502e2) (w 0x197c0d28941064e 0x2cdc4e8874f162e 0x130c2348b631066 0x24542af83df121a)) (q (w 0x24ec47f851f125a 0x2de0e28171016e 0xaec29b80011155 0x181c5b5822d08fa) (w 0xcac30f86050e66 0x4543dd400189d2 0x22b43f28809035e 0x7161958daa82e3))) (q (q (w 0xcac0e2847d0575 0x14de5798c36838b 0x8b23ddc19d1729 0x2a7e15689158c12) (w 0x37ac29b87bb1872 0xd440e28e27073a 0x13ac00081711d46 0x128c28f8f4709d2)) (q (w 0x605b84e90ae6 0x371c0b8cea1123d 0x7405b84e90002 0x2e12000c0b709d2) (w 0x6ac59441c5971a 0x22c448588311d82 0x11602289068a6f 0x23ba550c1bd1389))))) (q (q (q (q (w 0x25c42747978f2e 0x1a6c482879b0386 0xd4475f469b920e 0xb544e3822d066a) (w 0x33dc35687950136 0x14243a489d11406 0x63c0c981090256 0x2ce2427c7330382)) (q (w 0x11f47a3884f0e66 0x14043998b6b08d2 0x35040df87bc909f 0x102c32f81931a56) (w 0x271e7468e930656 0x1c4430489450721 0x1d6c0c98d2b1a82 0x242c22583510ad6))) (q (q (w 0x18144e389391162 0x1404265851f0382 0xcac20541c18946 0x70429b8e8d0b66) (w 0x213c7a384cb0a3e 0x128c1ef855f0a3e 0xa9a0e0c001016e 0x1d6c11686310d5a)) (q (w 0x2ffc2b686070c6e 0x102e1a881bd054f 0xb5428389d51d05 0x18dc317863108d2) (w 0x100440087950d0a 0x14de451890506a2 0x1db41738d410329 0x39343a781090ada)))) (q (q (q (w 0x16ce20088010492 0x18743df81c30479 0x6f41aa829f0556 0x18341a885b30fc6) (w 0x2cc211ec7330a6e 0x11a464181970376 0x22ac20082e71a3e 0x8b429b823d0fa6)) (q (w 0x8b211ec7330c0e 0x228c29b83510d36 0x1d6c72887e286ab 0x16ce1a8856d10ba) (w 0x1db4342c2e71ed9 0x147c2d9869b832e 0x16ce39984f10996 0x2bbc0cb807f0325))) (q (q (w 0x22ac456840110ba 0x157c11e83550b66 0x156c21984310856 0x70427887330946) (w 0x147c05b84cb0002 0x23dc2058796847b 0x8f43ed88a111de 0x13c400084cb0a3e)) (q (w 0x8f639980b70382 0x177a1aac5371c35 0x8b4317841d08d2 0x274430e86070ce6) (w 0x1d6c3a7829f0daa 0xd540f0856d17a2 0xa9a1aac51f0996 0x23bc47b8b6f06a2))))))) (q (q (q (q (q (q (w 0x8f40e283551142 0x10ac265851f0e66 0x4251855b0862 0x71605b81c109e2) (w 0x326c506862d1305 0xe74084819500fe 0x8f61a882ad1872 0x30c40ca8d410f71)) (q (w 0xe7411f82e70212 0xab411e8c390bb2 0x8f61a88609045a 0x1db4153cd2b1ed9) (w 0x241c11e8355832e 0x147c27888a30c0a 0x102e602856c847b 0x13c4265851f06aa))) (q (q (w 0x6540b1819286ab 0x35044a2828c8a6f 0x326c21f847d0b4e 0x1824116853700fe) (w 0x283c30288ad0896 0x15b43ad874f0de2 0x22a405b84cb0a3e 0x6ec15387ae8b67)) (q (w 0xd543e985b3032e 0x714278855f047a 0x156c21884250382 0x8f605b84a30002) (w 0x181411682ad11f1 0x6f41a889e30c12 0x8f43ed88a111de 0x13c400084cb0a3e)))) (q (q (q (w 0x8f60e280b70382 0x30e43028a9f120d 0xd4408f81a3073a 0x23bc45188230fba) (w 0x102a1aac4f10a3e 0x24521cec51f0996 0x228440c840b883a 0x15b43ad86d5073a)) (q (w 0x71411e835503c2 0x132c28f81c109e2 0x3882000c0b70002 0x1acc3b141c1864a) (w 0x2036ce3b00da 0x112c47c4001969a 0x8f65e5892e838b 0x23ba1aac40115e1))) (q (q (w 0x13a47af40c18182 0x3d7a1cec001016e 0x19cc30e45b38002 0x2f04399829f0c5e) (w 0x24d4200850708d2 0x15b43a789d111fe 0x132c27887eb037a 0x26fc4a345df8a3e)) (q (w 0x141c23485df1276 0x283c47f89350802 0x6f42b6874f13a2 0x147c26584f10fd6) (w 0xab456086148bbf 0x182429b822d00fe 0x18b420588328c5b 0x23fc302893b0896))))) (q (q (q (q (w 0x1d6c36a86f10abe 0x6f42b68755147e 0x132c28f84f10fd6 0x22cc2d985df125a) (w 0x2434251855b0862 0xe7405b89231296 0xc5c2d940018002 0x2a2434740018002)) (q (w 0xaac10340b78c3a 0xd3c61842078f7a 0x197c4068a670f8a 0x3a8c195822d040e) (w 0xe7632f880c840f 0x2d5c2d9ca23069e 0x34e43d745df8656 0x3d1c28487470bbe))) (q (q (w 0xf545018a050212 0x11a410384c7078e 0x187c0cb81d10986 0x278428f8b7b1642) (w 0x4195855513ce 0x315c20e882a840f 0x315c499462d9c4e 0x1bb40ed865f11fa)) (q (w 0x1b444eb8a150ece 0x8b40468e090d9a 0x76e6f586071c0e 0x14242efc7470bbd) (w 0x3d1c2ef8c568ce7 0x37ac7038ea31812 0x117c0f1857e8bbf 0x81c5c585de8d67)))) (q (q (q (w 0x15544f389e10a3e 0x2b2a103c0010656 0x3b6426345df87aa 0xee43cbcb5502a2) (w 0x2c843998bf50aba 0x1fc5d648018656 0x302429b8401098e 0x130c2348f470a3e)) (q (w 0x200610380011002 0x213e08a834f1c99 0x24143ff8e110492 0x1a263ae868890bb) (w 0x22ac3fa82d31159 0x228c42e8e1a8ebb 0x147c7a381db07fe 0x76e40082070c3e))) (q (q (w 0x1ffc411834f1579 0x1fbc40449239146 0x2744388874f162e 0x130c23485090e92) (w 0x1d7671389230eba 0x228c3ff819d1045 0x1d763ae892387fe 0x1ff44778e5f11f1)) (q (w 0x76c491875d1142 0x76e40082070a3e 0x37ac604811f0e85 0x200428f8607045a) (w 0x41c0b280ce8e87 0x2f84263803f07aa 0x263c74881e1079a 0x81c0008743032e)))))) (q (q (q (q (q (w 0x33e7a381db1002 0x197c4818947124d 0x131c39583c71292 0x47c2008c570e8a) (w 0x59628f8deb1812 0x37ac75181ab1d21 0x2004103816483b7 0x2aa2067cf47019e)) (q (w 0x1fb440c882b069e 0x39408341659c4e 0x37ac0d58ea2840f 0x4541ce8c148e87) (w 0x3a8c26184690ce6 0xcac2d9439d8a3e 0x1d762aa8e908b67 0xe767a3839d0002))) (q (q (w 0x1e5a400c3b910e5 0x200419587979642 0x3a8a439c39d0aca 0x21cc7a38e270ce6) (w 0x19ce28f84c308d2 0x14dc3028c8d00cd 0x2f843a5848e90e7 0x33c000867302e2)) (q (w 0xb5455f439d873a 0x3a444f389e0891f 0x2dec40046738656 0xe740cb80010ce6) (w 0x1e5a339c0010eba 0xcac1ce83ff1002 0x19cc43986730aca 0xe743398743019e)))) (q (q (q (w 0x2b465889e0819f 0x20aa1cec6450cf6 0x3314707882117ca 0x7ac1168277160e) (w 0xd2418e8607070a 0xb5417c842b0866 0x2fd4318855d195a 0x8ec28f8733092a)) (q (w 0xe7440087970c8a 0x248c1958001019e 0xe7419588010f2e 0x2f821ffc001019e) (w 0x2b41ff84339962 0x406786450cf6 0x2004302849487ff 0x228a339c645073a))) (q (q (w 0x19ca0fac76d03ea 0x19ec05683ff0866 0x33e00080cf0c8a 0x33a1ffc24915f1) (w 0x33e0678317003a 0x228a219c4e713c1 0x65c641467390ba 0xb9c20084690576)) (q (w 0xaee6a58c091b56 0x1d3c36a89d10c59 0xaec491856d0eb6 0x8b4265851f0ce6) (w 0x33c4f384330c0e 0x18147a3832b0002 0x18b6000875d0577 0x1004234869b1905))))) (q (q (q (q (w 0x5c47518c9b12ce 0x147c29b8d4b1812 0x19ce2aa85590996 0x259c0f08f410ad9) (w 0x8b42ac84cb0a3e 0x209a34dc6070ce6 0x1a6c2cd8913056e 0x18b4303822d0ce6)) (q (w 0xaec06780010a3e 0x10ca15bc6051e8e 0x33c74882bb93ce 0x36aa316c32b0002) (w 0x1d3c4e88c0917ba 0x132c207883f0ad6 0x224428801a8ce7 0x1b544e88e0918ae))) (q (q (w 0x5943ad874f074a 0x248c713856d1616 0xcac30f84af0ce6 0xb9c6a0401b8996) (w 0x4542c181950f4a 0x9242e586fd0212 0x2f6a0b2c40118ae 0x22ac403892f055a)) (q (w 0x27443b281648b07 0x22b20b2c56d0e9e 0x2bbc72685cb9302 0x64c0c7807f0212) (w 0x9242008165032e 0x389c165856c82cb 0x8b42c181651246 0x132c28f862d0036)))) (q (q (q (w 0x128c4008501056e 0x33c19580010576 0x1d6c3888bce8037 0x3dac2d9844b0ad6) (w 0x147c00d8e911d46 0x415d82b70996 0x300200dc0cf0656 0x23bc3fe81b7069e)) (q (w 0x147c15d801b1142 0x33c26580010656 0x596000875d0037 0x15ac4f1832d1c55) (w 0x388c41f876d1616 0x2a0c03f8d4108d2 0x259a165c51f0a6e 0x35f4116458382e2))) (q (q (w 0x274459b8deb0596 0x15ac541874f08d2 0x3dac0e580670896 0xef41fa83e71d46) (w 0x128c265851f0a02 0xadc06781650b06 0x400d85590aaa 0x282a00dc01d1e8e)) (q (w 0x1ab419882d50e66 0x1ffc08a8c570e92 0x2da0b2c4e9120a 0x1ccc50582fb0cf2) (w 0x43228cad0656 0x128c2ae84310856 0x2de067801b09d2 0x15b42b5844b08b9)))))))) (q (q (q (q (q (w 0x2edc09285068397 0x2744399862f08d2 0x132c05b81cb0e9e 0x32b41a4816509e2) (w 0x6c27486450946 0x2de28f8001019e 0x2da092c1150241 0x1d6a05bc01b062e)) (q (w 0x6c40b2c56d1ca2 0x23bc28f84cb0ffa 0x19142518cad0692 0x13c43ed84e90002) (w 0xade45080cf0036 0x132c28f81651141 0x19142518cad0692 0x1f6c3fe81b10002))) (q (q (w 0x13a405b88ef09e2 0x3ca205bc0cf0036 0xc5c05b4165864a 0x39443a440b78036) (w 0xd241bf8507114e 0x1f7c4fa84690802 0x24044798a311226 0x428f80b717c2)) (q (w 0x6c27684f109d2 0x48452940b7819e 0x1ffc4518115035e 0x13c432284e90fba) (w 0x6f44f141218692 0x1fd440481b1855a 0x182411681250f92 0x48430281cb0e9e)))) (q (q (q (w 0xd2427886450996 0x191479281c08243 0x4940188914824b 0x486274812106f2) (w 0x19142518cad056e 0x13a428f8001016e 0x592092c0cf0036 0x4840928f2506f2)) (q (w 0x13a4251851f195a 0x33c00d80010c8a 0x6c44534121816e 0x18241a4837f045a) (w 0x24043ef89f514b6 0x4842ac8be10c0a 0x13a427884ed016e 0x33c26584a30036))) (q (q (w 0x6504851f0002 0x1ccc00dc99d161d 0x352400080b7897a 0x33c25180b6819f) (w 0x29bc3d140b78002 0x33e0d781b30f9a 0x1c6c3088ac31359 0x33e0bf80cf0f92)) (q (w 0x4863e581af0fd9 0x4960c98093133d 0x482067c6df019e 0x2de2090c1990f76) (w 0x425e4165893a 0x2ad42fe82a88333 0x2ae476482a88363 0x6c20e0c01b0bae))))) (q (q (q (q (w 0x6642af85730c12 0x39ac50142b7816e 0x70436f83130326 0x2dc0b281990c12) (w 0x22ca0e0c2b70abe 0x1d2215bc80f033a 0x100428382cb965e 0x224444c87f310fe)) (q (w 0x181c0d84313910e 0x65c57184690626 0x427489ef1a9a 0xc4e2af81c10a3e) (w 0x1fcc40b863f03ad 0xc4a0ebc8871132 0x2872189c1c1062e 0x1bcc3854325889e))) (q (q (w 0x131c67a83d686f3 0x1254315860b09d2 0x7046ab8ae309d2 0x1814189c3130abe) (w 0x8be0d8822e86ff 0xd8441689cf1c71 0x52c24c43f59b82 0xfd444c457384ba)) (q (w 0x15cc44387f310fe 0x65c000851f045e 0x8be6ab855f08ae 0x9741298d3b03f5) (w 0x8bc5b681e703ae 0x18a42ec860908ae 0x125431b86490c56 0x3534218819706fe)))) (q (q (q (w 0x11a423e8a970ac6 0x2b41898ae302ca 0x355c2af81c109d2 0x100437e41658002) (w 0x224411687ad1112 0xb8412680a28383 0x79e20d8b7e83af 0x315c02580810199)) (q (w 0x283c4e8843d0a0e 0x1004226856f0e9e 0xd140eb83428097 0xb241668ce08103) (w 0x131c2348bac819b 0x4c40fd41d78986 0x8be6f1858900c2 0x22240d58839102d))) (q (q (w 0x3c840eb431390fe 0x223428f84e917be 0x7040e1868486ff 0x70628f83130e66) (w 0x347c26584691905 0x205c79081ab03ae 0x10041bf88890382 0x147c448887f045a)) (w 0x2dc39981650002 0x1c18c0e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393467),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,9298276039463033012411),(14,2031809),(24,12952805423),(29,7969898751338826858631),(30,62870636635067122243977356),(32,114910240563337),(33,435805674616520401644369838214),(34,8855491120847081283680),(36,5111781306086415285293226949607455),(37,145656971797817563039802907948494673379345),(38,4612194984013112664081),(51,136355549069409),(52,282282671486287045049010356255),(54,2434149142818697482735793425457162),(57,1032515441575152628214060523546),(60,76472122120488911333630093),(61,9298276039463033037010),(64,73450656103665879947215002),(80,8412728725739240947857),(81,1026919683100868776),(86,16711983320),(91,76171477315285565088415959),(96,708169410360627974135089586208),(102,8892168412026620747834),(103,557129540864162369318439886881),(104,127242468005662085500534803),(105,117660630597718),(111,16644980950),(118,65289816399338940839116936),(130,76472970792326687394119834),(133,123615100178952994481725446),(137,1139547611231699131),(144,864778000343957537),(145,117660629917760),(146,48362899551845720439398433),(147,1825580289944514897476308764278790),(164,837756402579759239),(166,1089990971020689542),(167,878304192523108507),(175,8412557569159909957800),(178,76171292748756839694876828),(181,62871116281940435107168392),(184,2031845),(196,599227965676762812595817373842),(197,716158662683533451),(204,9150679556780054995130),(207,3579078221848289452046),(216,1094493471136768174),(224,343045006045318075210354470075603388678235),(226,1080983763846643793),(229,106394327428017445808078936),(235,7969961764346053345294),(237,1117015865776390177),(240,864778000075071521),(243,601697498931764164178862096518),(248,1324114368224616454),(249,2170465435547780508135207559380998),(250,1008911879848984609),(251,29922832695026112912244742),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(259,7969714102104837218440),(261,14905419600110310195234),(262,873791246241448070),(263,873793445264703622),(264,873797843311214726),(271,41210611520316187947307356373102362654),(274,240188176272882659873069162527),(278,1425454),(279,8965991421517195616390),(282,11678310537),(285,136905573990569),(286,856727051368718126064448798779),(289,7017998479299053705291418459914246),(298,136348435423329),(301,136351186993249),(303,1053937981860438154),(304,1053944578930204810),(305,9298140900131283918875),(308,123705729720462),(309,14020088496554242351149),(316,7084387477404552478753),(323,1059696320886729280101571313679),(328,97318524412051),(329,1597526),(337,1139544310817661106),(339,968361891486474385),(340,133603213557894),(345,133605160050901),(347,9298023790048297885727),(349,5132006769542709427399196428157084),(352,73450914538247790649860290),(355,73148092724462484783751307),(357,1562817794536636445),(359,710651029405472784137509625887),(361,34156102444244243623182365),(365,8412728728487013326993),(371,133605831139475),(372,1099011912359174291),(373,1089973376486105234),(375,2170378777931900061016850704842769),(376,10552623027703798562847),(378,517249969341432039186687935647780430217282),(379,15643361425051380760596),(382,134704335896755),(387,1094498966950027442),(400,5111746641950376894593562957013039),(402,37783101309053562094067729),(413,9335110971468977643707),(415,6936818042713054355603),(422,133605831172243),(426,13356005721448725102683),(431,123617277192009961460531234),(434,76171477315285563209113774),(436,851266649557827642),(444,1445790178949693500),(446,87421711761553),(452,102816015343750),(460,87421510361227),(462,626472924476804481014614909122),(468,8080520683829738029195),(472,14794739153262386675778),(473,1085491218744606873),(486,1031429878388105249),(489,12027736550504451858438),(491,13423403142),(495,1135030266232520905),(496,616566985757479887344309108893),(497,111234162421339913628229664),(500,15637995654),(502,1135044011537080521),(505,1094502817254269129),(507,139102986313901),(508,8560262142083443261511),(511,32342381650910976496066607),(513,14942159955973048975366),(514,12175328519691929477130),(515,1058469622188712090),(517,10552596006106034339871),(519,96217938993297),(520,121510666264714),(521,128656552321162),(525,846779546028187787),(526,10551947470166701637663),(527,626454483561325360477209231392),(532,62871706699349633019265160),(537,76472970819354333613318338),(539,12987070839973862924320),(540,102815746965651),(547,66497856833793073716871316),(553,9298023790046486437952),(558,8855301930079440609313),(565,9335079424827686338699),(567,12470512451469814947858),(575,16174694534),(576,1089990970954121427),(577,8966135553199758000274),(578,73148646149317537614151818),(579,1089990970819895442),(580,8043645193034236928064),(583,1589869078779486234),(584,864774697848676383),(586,1121530463741739208),(587,95668250337427),(588,76169411027718040785748122),(595,8301994203254759858316),(597,465519862336850895076083253388),(603,29319845736439718850330655),(606,16644522042),(616,37783396411922195417620512),(618,1504260006815072270),(634,72846193360509894789431449),(638,1008925627905581208),(639,74961702814824861019668632),(649,66800641758581733673123996),(665,123314123386407213708361757),(667,121506706464910),(668,2515266406971510306941989988876316),(673,9335079443522806939842),(674,66196547657538609962229900),(675,121510465020114),(688,968366289063059590),(692,554655172496277458115187900559),(706,2031858),(707,133055068455078),(708,133603280773274),(709,1982691),(710,1139531116342124698),(711,13282196222757367775272),(712,626471110534501574781065986187),(713,7969961809429587419274),(727,118209178132614),(728,864777996719628321),(729,1116978473857425467),(730,1445673074652561422),(733,1121530462063894697),(734,131957033337000),(735,74962293209714411527602344),(739,5132029044302060292531397067882630),(741,8855301932278463569979),(742,1941731),(745,15906463915),(746,1139544860908814445),(751,8412683683695116361863),(753,343042513418275237486876477079794843115666),(754,13429734148749316948012),(755,307042076882487431396084695084),(756,626465366808692823189036925067),(758,626472924476817990714052501698),(759,133605831188693),(762,133605831123122),(765,9150593986187239162008),(767,1080994218401956012),(768,623994626214584615929455706284),(769,1135039063399309484),(775,7158183480143924772998),(781,9187577559523492823249),(784,65587804796810836253736992),(796,9298249016208954138736),(798,72846193360509896198996128),(800,1080987620124303517),(801,1089990971020664967),(803,616567590663125065427240788168),(805,74960485176575464903475342),(809,76473598022154291630325941),(810,9335169527061367193780),(811,1117027414004392116),(812,1135041812513874100),(813,1135043461982617780),(816,842270998598467723),(821,6899798441129537486876),(824,104580717454782197068726298),(831,1950120765420855328),(833,58034269170230913495998497),(836,36574175444396339576037408),(842,4169401058205087686688),(844,14351864145614343323654),(846,14499438098204019736582),(847,14647012050793696149510),(848,3579060207449847095310),(849,15089733908562725388294),(850,3874280170224311721998),(851,15089887040847405711394),(852,3023169),(853,2515266397298923014271456770277404),(854,3547451),(855,37783101309053563839332412),(857,1013428676904296593),(859,3481873),(860,3514641),(861,2398346971400487747601),(862,3186967),(863,14462634676551925514246),(865,3547417),(866,864776900026572833),(867,711652310518341665),(868,3514653),(869,3023135),(873,963869287847886963),(874,3547423),(875,14499591248083033849922),(876,3187015),(877,3186983),(878,14647165200672710262850),(879,102815075917971),(880,1139544862318100653),(881,1661890389269143584),(882,9298140884736309698590),(883,3350823),(884,91583030719768197303885838),(886,3481903),(887,32342123342433154566053902),(888,3547439),(890,32342160285446053338259470),(891,4427745561524495081490),(892,14942313105852063088706),(893,3383611),(894,3579082722150455705617),(896,37783211994004011390222362),(897,1932106369059192864),(898,3350845),(899,711649014735487006),(904,3547457),(905,80273610948710),(906,34155954793706819976044558),(907,1089951383434608754),(908,1080944184179867760),(909,702641815480746012),(910,1116972981198831736),(911,15052993570294320398402),(912,1053922586415644778),(913,55497419007053436558229601451265015874),(915,37783101309053013345042446),(917,3481935),(918,3514703),(920,282280555275775397087943393298),(921,1917155),(923,2892119),(926,986406526565703814),(928,2842945),(931,3514715),(933,118761685852295),(934,1859759),(937,32342160285472444234817567),(939,128107601912009),(940,136355885244595),(943,36574175444401287378362400),(946,3383659),(947,3416427),(948,8855491084563197567006),(950,1008889889078911009),(954,136355885326525),(956,75264635363107906382389448),(957,1873559573903409184),(958,1139544862318485724),(959,26296350451642499535708185),(960,4169450606599229636640),(962,133605830647955),(963,297140974714950986839901093940),(964,963817603619627039),(965,10671570977),(966,76473192009120589536190602),(967,136904567431383),(968,11585118278274758623261),(969,41875144472763757057525538908229812372),(972,11946549383),(973,37783101309053563839152154),(974,11946483758),(976,94905289007684416478355482),(980,1053963273782313099),(981,1121530462131118281),(985,1558304301049856026),(998,684627416971264024),(1015,1441187618846146589),(1016,1139547611030290645),(1024,1008927827197239452),(1033,8892393620597372199057),(1034,7969952822572371615880),(1050,2951812335760220307470),(1052,58035302246456279263821857),(1053,864771402066083904),(1054,2730433392477196206094),(1055,131951059804241),(1056,14315123807345938333762),(1058,981864992377716826),(1060,1008886590141939808),(1061,64080595611984007657504902),(1063,27808651491859996669722653),(1065,2974049),(1066,1292583126337929242),(1068,9335151511563212128460),(1069,66499000721098818089771142),(1072,1135006073687965820),(1073,1139544861915447469),(1074,5132066196407620016681475903127746),(1076,9003105606939157643476),(1077,79171683098705),(1078,626472924218563573681246240962),(1079,990912328974459014),(1080,8412701696994047139994),(1082,1950127362490720288),(1083,123616834470152191827386402),(1085,990912328303599755),(1086,4169256920475211399182),(1090,1067478468093370536),(1124,8633923006042299809964),(1135,11142315338119445266463),(1138,104580717436712823582015514),(1139,8855401009271242760281),(1141,8966085996557735387270),(1162,1925166),(1169,1008911880251736097),(1185,1094495120471548102),(1187,1504264404458881094),(1190,3383583),(1191,2629919),(1192,71633024136651145304473632),(1193,190769629986848),(1194,1292568831210160160),(1195,7748497304349169164377),(1196,10551947470165694996502),(1197,136904298913987),(1198,238048629882912),(1199,157784281055264),(1200,139104596893867),(1201,8264979067335235330075),(1202,9150593986187708997784),(1203,8412692696941886718105),(1204,3383599),(1205,981886980193509403),(1206,10551929449170115747865),(1207,623997044361407790160434364616),(1208,1445681871819456526),(1209,1094495670428688586),(1210,1026919682631098536),(1211,1117027414004408500),(1212,37783101309038718284464145),(1213,1441214007527989280),(1214,8855419025868775497821),(1215,972895730435088411),(1218,1753209),(1219,2031830),(1220,10551947470165694996494),(1221,86441775180659589822799886),(1222,11142315338119512449038),(1223,1008911880251637793),(1224,226503757791264),(1225,8965991420966902775942),(1226,123706803478673),(1227,14630723674),(1228,14161395859),(1229,1441220604597854256),(1231,702645114417717281),(1232,109962371203209),(1233,14430118089),(1234,109413085282471),(1235,34156139261156903793066016),(1236,14508844018487257410519054),(1237,1418702606461001760),(1239,37782510824073876090470431),(1240,8855121781696299016225),(1241,8154325639884241059904),(1242,19647258394216945615552526),(1243,32341164021669329054728209),(1244,3121505),(1245,4612208486566060326944),(1246,963850593868234838),(1247,14430126151),(1248,3514721),(1249,972895731106521223),(1250,309514329630138468605683433504),(1252,1085491219751575712),(1253,1657386792527601681),(1254,1292586425543950368),(1256,3383643),(1257,2892123),(1259,3416379),(1260,72841728649394379076927519),(1261,1445713211659255822),(1262,1134987379708313724),(1263,44131105699797613446176793),(1264,9335079445721964413122),(1265,29319845722916825407553568),(1266,616564265231213465769741877280),(1268,14765744323),(1269,138555109113959),(1270,708166386865487349836331925536),(1272,3481963),(1273,3416445),(1274,16980418748),(1275,117658348625950),(1276,133606032556210),(1277,16309330098),(1278,8855279415932480438384),(1279,2892079),(1280,120409073901710),(1281,106662426919046),(1282,96217939001483),(1283,102816082550923),(1284,1761475),(1285,1139547611231699122),(1286,19647258394225192422604814),(1287,3383631),(1288,2892111),(1289,3579064711052024610830),(1290,3416411),(1291,2744607),(1292,8265123232005697019962),(1293,134156727894211),(1295,76473745663672971553325268),(1296,1134992872366907451),(1297,837755299443515453),(1298,8929061886975671803965),(1299,1094503916765667467),(1300,2398292919958622093326),(1301,534855084408654759800486330503),(1302,118207299010694),(1303,121508115734677),(1305,118761685950611),(1306,118211795427475),(1307,95668787273862),(1308,16242098279),(1309,837756402579324955),(1310,1135043461848514747),(1311,3481969),(1312,1914091971019407408),(1313,1135030266030686301),(1314,1441187618040840209),(1315,2398292928205429145614),(1316,87421711761561),(1317,14497276099),(1318,1094503914685292717),(1319,7969930299079226892424),(1320,12550840474),(1322,1445688469694595098),(1323,2398346977998832664602),(1324,8633918497494601515146),(1326,11142315338119445266446),(1327,19647258394225192691040270),(1328,202864257892400),(1329,1053944579265749130),(1330,1445688469694529562),(1331,9150639005139001606187),(1332,954879131560116373),(1333,9298172442926029996188),(1334,14698438810),(1335,1013412731167056011),(1336,309512818472836928721450778650),(1337,1080959577744744497),(1338,1080943079768596527),(1339,14020088508102268911676),(1340,1094495120404332698),(1341,13577366650333239574576),(1342,68917073748282960992985282),(1343,7084252354570109820987),(1344,118211594215559),(1345,1026942225505468620),(1346,9039931536143424225474),(1347,8412728726839155589314),(1348,7084401006900703273116),(1349,1013430876397363357),(1350,8043730777923791315082),(1351,9187505493132019597506),(1352,417831),(1353,136352328163480),(1354,37782510945682611908337696),(1356,1135044007376027772),(1357,9298140883638609731611),(1358,8412728729038447247554),(1360,309514329630138468605683433497),(1361,5111761502069281994993905250607162),(1362,11946803334),(1363,7707909931336695836263705259753531),(1365,1053958323832209555),(1366,8458388799046729633384101302468634),(1367,8892357587952331268290),(1368,9298280542513307254996),(1369,87421711687819),(1370,16308986022),(1371,123709555318944),(1372,133603213525146),(1373,123709823721632),(1376,11142306355109513519118),(1377,1013397337668722827),(1378,133605361385687),(1379,783707158931955850),(1380,563003285641371677),(1382,76473524289237686672859340),(1383,1094498968963555482),(1384,1013412731167121555),(1385,14430126281),(1386,8154384215269987958920),(1387,1094500068475199642),(1388,10551929440923711389721),(1389,133605831098555),(1390,8412728726838417309849),(1391,1292566082363932698),(1392,623994323983066653078063677499),(1393,136904298914002),(1394,139104597278893),(1395,1053963273782313164),(1396,1441220604597633053),(1397,4612172457219889520669),(1398,2028456387322249135360833805762570),(1402,13355909257),(1403,12765628834750780399645),(1405,134702725243050),(1406,29319698112917294823981078),(1407,29319698112917294823981070),(1408,1089950282312065105),(1409,73148720008353628869181578),(1410,702640711069343775),(1412,12765709902292852490266),(1413,29319845736440270149648410),(1414,37782326473734976247775261),(1415,134156727894203),(1416,13577312604388663763017),(1417,13577312604388260847663),(1418,986376289995956366),(1419,1585329197751697440),(1420,1085495067303846033),(1421,3579064711052293357600),(1422,1657386792527921249),(1423,1094503914617913483),(1424,133605160050835),(1425,9298212957725321977899),(1426,1121529913046376658),(1429,37782916796576828725092377),(1430,3579082729848245190688),(1433,12765709907790410276893),(1434,1022603762376592208827599511626),(1435,12765561280206010277919),(1437,130306826453197),(1438,1089990971155439762),(1439,1121520017039089872),(1440,11677196303),(1443,130307229155533),(1444,136905506963637),(1445,648580475593957425),(1446,193),(1447,1121523865061335251),(1448,1445708812606111776),(1450,972895730435088538),(1451,235299850911776),(1452,1139547611231781084),(1453,626472622208523650349258932396),(1454,123708816728209),(1456,1053937981860438159),(1457,8154433776310056902813),(1458,1032515441575152628765896966170),(1460,1058466873409683661),(1461,9298276039463033012434),(1464,3579082725450802528270),(1465,136903627808978),(1466,8043645186437167136801),(1467,8043618171438351753274),(1470,626470506071704371203474423965),(1472,1080950778497736734),(1473,1558330689396105298),(1475,1418702609883824188),(1476,10738720907),(1480,1504321037226606606),(1481,1445714310432776218),(1483,2951812335760220307473),(1484,981886983818403975),(1485,4169297444625050714129),(1486,37782879880570133010530333),(1488,8892357563211104788625),(1489,238048629981216),(1491,1950094375933706257),(1492,1089970077414260850),(1493,2974031),(1495,1558304301117038674),(1496,1139513522210095258),(1497,157784281153568),(1498,2398346963154150572054),(1499,12765561280206010277917),(1500,277331515939597768003812868140),(1501,1080987619922960528),(1502,87971601719431),(1503,123705729687694),(1505,1878069771875745852),(1506,9187564034979104710865),(1507,1445717609303212064),(1508,3579064711051689197600),(1510,4169432579004432777248),(1513,9335169527061367455956),(1514,878307482668359705),(1515,544757697290793403921059741836),(1516,7383693401798483610300883088785451),(1520,9335079443521531822237),(1523,9335169527061367455961),(1524,1441205211435073561),(1525,1360181098931675150),(1526,1558361475721682970),(1529,648596970684858415),(1530,1139544311555875029),(1531,1139544311555596466),(1532,139104530219189),(1533,1139547610761625687),(1534,14497275975),(1535,37783211944482009621430304),(1536,3579082729848245288992),(1537,194068164870176),(1538,1589839392301080608),(1539,1058466873409495179),(1540,16644915306),(1542,1135043461982617789),(1543,29319845686869884500394006),(1544,1089950282311655439),(1545,1058449279075721355),(1546,981870487519322139),(1547,37782879880570133010571293),(1549,73148646153823890047664332),(1550,8412710713539151020189),(1551,623997044361353740367232049351),(1552,4169450593403546238990),(1553,37782916796570231252451357),(1554,1139544862318362829),(1555,133053390569618),(1556,1585386372356243488),(1557,12323397936965664063568),(1558,9187505488733838868674),(1559,12987070831177098764368),(1560,2398346971401226027025),(1561,76171514204269013838307544),(1562,9298280542513911234761),(1563,1441220604597854240),(1564,11806479192865622065184),(1565,1139539913106481325),(1566,100953275899650754803933258),(1567,12550717587),(1568,134706416558269),(1569,37781330205424963308224529),(1570,19647258443765338347929626),(1571,227054520418318),(1572,1139531665762648237),(1573,184172560121888),(1574,37782879758955350080094225),(1575,1121529913046409394),(1576,1860105407788875790),(1577,873792346357121158),(1579,1558304301117038618),(1580,1058448728715903115),(1581,11843372707404541722672),(1582,64986625781299094461030535),(1583,123615100291544634567647238),(1584,1441220604597805088),(1585,117269494144196338226946082),(1587,122407096840658888262115334),(1588,8412728729037172129949),(1589,13429788193594314203180),(1590,1441187618846318624),(1591,122105197422654854925770786),(1592,1139531114798727325),(1593,9297870667660967288857),(1594,133605831155925),(1596,37782510941170765541007377),(1597,981904030141407378),(1598,1139543211641364653),(1599,1630361895557619754),(1600,1589821252104241226),(1601,29319845736440270149992480),(1602,3579064711052293046286),(1604,1080994218401956011),(1605,1121529913046163637),(1606,118761685377159),(1608,103366643761299),(1609,1089987121656578222),(1610,10551947455322220896270),(1611,9298023808193931870364),(1613,14430126223),(1614,14430126214),(1615,120410952851590),(1616,1094498968963571890),(1617,1094498968963571893),(1618,309519165923712737481087778833),(1620,11806208973588706598929),(1621,1089973376083181702),(1622,76473561110659443088392348),(1623,1080969470195408960),(1624,15638126793),(1625,1089989871509389486),(1626,9187564045974489399472),(1627,1089973376083181711),(1628,96718677547955175890878481),(1629,1089992620221554834),(1630,864770297587687439),(1631,12885614656),(1632,14362869824),(1633,16107880560),(1634,86871082655759),(1635,1657386792259026961),(1636,1008885488952279121),(1637,8264843975289668640829),(1638,76473561164692741804105885),(1639,14362591262),(1640,102815075917981),(1641,8855274911783164182555),(1642,12987070831177165439005),(1643,623989789920938291659305222299),(1644,1504264404458881038),(1645,864777994169081871),(1646,15033327712),(1647,1116991675178483832),(1648,837768498281513018),(1649,986391134678106271),(1650,96218006151303),(1651,120407261962387),(1653,846779545692659851),(1654,133055739748507),(1655,810742502202261534),(1656,537330963897019790231537418384),(1657,864790096045736000),(1658,11946811527),(1659,1135043461848514738),(1660,7084337941660231131200),(1661,7932942218844341231769),(1662,968389379277136014),(1663,7084391984856363483200),(1664,87421443252359),(1665,995415378779332754),(1666,1053962723422060682),(1667,13614161041142954975246),(1668,6420183094663736017030),(1669,792729753094529166),(1670,96218677321870),(1671,9298167906338033598497),(1672,9298276039463032750258),(1673,1585329197751664672),(1674,1139547611231649980),(1675,8855148809893817745441),(1676,68917073689727917956006041),(1677,133605361377423),(1678,75263565262766356581957767),(1679,1121529913046393042),(1680,34155991790795351010713614),(1682,873801144060690566),(1683,1504261105521393734),(1684,1504261105521393678),(1685,87971601817747),(1686,8301958174457740894356),(1687,133605092384902),(1688,788217355763310608),(1690,96217939001479),(1691,8080642281020750913695),(1695,71637267540893617756922050),(1696,968361340858146959),(1697,986391685037899935),(1698,109412078534791),(1699,12987070831177367224352),(1701,1974499),(1702,76170628652458287555674268),(1703,1139547611231781052),(1704,1625855543258439686),(1705,9335151511563211866284),(1706,1139513522210095274),(1710,6494042137350181625991),(1711,8412728724089973784721),(1712,76473265980763713637466300),(1713,990912328102027403),(1714,7969898751338826858641),(1715,9187564045973885362352),(1716,10604142622),(1717,73148867537270222741454992),(1718,1139547610761617589),(1719,72846193360509896266252482),(1720,981871587366625310),(1721,1585388572453380128),(1722,990912328639144093),(1723,73148055839996933675049160),(1724,1139544860908757149),(1727,1135035757280059467),(1728,5829855740962542395422),(1729,1116971880478531599),(1730,131955691233424),(1731,80273610948694),(1732,8929233021562488823895),(1733,626471413208890032881357258924),(1735,941344690761965702),(1736,9335169527061702738093),(1738,968376734893326470),(1739,1121522216330772632),(1740,68917073739262014017216666),(1741,68917073721255315042222240),(1742,1288055334098952214),(1743,1288055334098952218),(1744,626468994619191868047584755868),(1745,1089973376150290567),(1746,12482961466),(1747,14362820666),(1748,4612208486566060097565),(1750,1634859997224173600),(1752,14429503571),(1753,37783101309056312685330464),(1754,7084265882967285121088),(1755,7084252339176946802713),(1756,34156139337732941200875552),(1757,986376289995858059),(1758,788217906391654539),(1761,1139543211641249949),(1763,68917073748281861346967709),(1764,6936818041613878378638),(1765,124806650757288),(1766,1026923531391565992),(1767,1026919682631073959),(1768,1135041812513841332),(1769,1089950282312196177),(1771,1099011914909573335),(1772,37783101309056310537617437),(1773,1012654900665982928595003260938),(1774,990912328102273181),(1775,8412557564211637756058),(1776,1090000867967975594),(1777,133603280773290),(1779,76473708765672976156090523),(1781,16644292638),(1782,136350045986846),(1783,16711966892),(1784,1094495120404078731),(1786,10551929462364255281166),(1788,279805582075924179012030816273),(1789,846779546028318867),(1791,16107069552),(1792,80273610948723),(1793,14630674522),(1794,16242131034),(1797,12483190842),(1798,12765709907790813421594),(1800,1008926170479853643),(1801,1504258905759604750),(1802,15704416362),(1803,16242262122),(1805,1974318),(1806,1982551),(1807,1116972981198831731),(1808,1008905284121591904),(1809,1080969473349263407),(1810,136354475171936),(1812,810742502202146832),(1814,98967590600806),(1816,1094495120404390089),(1817,1504242962169978911),(1819,1008893184392421391),(1820,11806425149670160719904),(1821,1621361843598065703),(1822,16242311280),(1824,1080969475564880044),(1826,9298140877039728304144),(1827,138555110088899),(1828,16644243480),(1829,134156727763131),(1830,27808651491857247890653210),(1834,309519165923789298674753200160),(1835,123315045737123898500644930),(1837,96723363809133160428855328),(1840,788217906391629969),(1841,12987070831177367158816),(1842,20771215915288153484462596383238602758),(1843,4169401060404110942240),(1845,133603213303943),(1846,117570471193471488694116358),(1847,68917073725751215135105169),(1848,1657386792259166225),(1849,1585388571379499040),(1850,63145348290970494991996903881989120026),(1853,106390084321065885076029457),(1854,34154552751076428336021521),(1855,1445740694684819470),(1857,11585037196439035723823),(1858,12765583798204147130397),(1859,11584825526706189361181),(1860,75264524628598618993475744),(1862,15033376864),(1864,16644833376),(1865,12885893184),(1866,14020088509750865256508),(1867,616566985757479877998930313376),(1868,75264044999732556069077149),(1869,75264044999739153810210976),(1870,76473561128674390548431036),(1871,1139544311153205436),(1873,16644571200),(1875,1085491220019667089),(1876,235299850813472),(1881,9664389136),(1882,16913186940),(1883,2398346963154150572046),(1884,4169401060404111048736),(1885,2434136767347830231678982132613144),(1886,8892357580805304238225),(1889,16644177936),(1890,1292568831142920221),(1891,76472675437228434505547921),(1894,136349106462736),(1896,8707655931444491026493),(1897,80273610948695),(1898,1597527),(1899,37782510941182860168790047),(1901,1139544312159625389),(1902,37783396411922195417628704),(1904,9335174031210683146397),(1906,15033172055),(1907,1982678),(1908,1026919682765324456),(1910,1080962878159519856),(1912,71637008782007446792429600),(1915,10293733599277256081474),(1916,117660630065216),(1917,136353804714048),(1918,12765628837499559469085),(1919,12359881541468409315402),(1921,16241590296),(1922,1026919682966642856),(1924,10551803340134145040398),(1928,1771099123350495289370),(1932,73450656238788712510881960),(1934,15705227370),(1935,8855491099955487432747),(1936,837756396002205711),(1939,14362476560),(1940,981883686357368922),(1941,136355549724784),(1944,9150593985088197378200),(1946,14362574876),(1948,12885844032),(1951,309519165923789306921090285597),(1954,9298239962829606887517),(1955,16644784218),(1957,14631485530),(1958,684603224963620951),(1959,16912449657),(1961,8855139800492855271457),(1962,846779545692659869),(1963,32342160285446053338234894),(1964,1581143),(1965,626472924476817994559859818664),(1967,16913465468),(1970,16108044335),(1972,11946475567),(1973,16644964464),(1974,968361891486384273),(1978,87971601817739),(1981,1094495120403980427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272466b816d0b11 0x13a40568c69155e 0xb9462743138aa6 0xb9462781b086ff) (w 0x1ccc05b86070382 0xfd60968a488383 0x19d41a0826f0c39 0x2c3c18d8f2906e2)) (q (w 0x156c215843105ca 0x221c7a38c8b0626 0x439985ef0382 0xd940cc41c182ca) (w 0x70418b81c10c0e 0xc4e09881fe8383 0x24ba1b2cab30f99 0xe3c53d442b8896))) (q (q (w 0x1d944e08777162e 0xd021c7c44b0ed6 0x79c4c9813103f6 0x4d418941e78836) (w 0x10fc200842a8627 0x114486441b8882 0x9e42788b34808b 0x177453d8db90eee)) (q (w 0x8b420082ad0896 0x226443f88931112 0x4b40ca442b9122 0x157e0968d3488af) (w 0x1e5434086370f55 0x130c234850713a2 0x158e28f84e918d2 0x14dc41c804b1a61)))) (q (q (q (w 0x20dc0aa851f02fe 0x168c1aa404b9102 0x1d3c5078765128e 0x12c40b81ab162e) (w 0x147c43f842b05ce 0x226444988910802 0x17742b183171112 0x2264449888f0802)) (q (w 0x12e399888d1122 0xd1c12bc25703f5 0xb9467a822f02d2 0x1ccc173860b0857) (w 0x5940e080b70096 0xb9c215404b8002 0x4025888702ca 0x12e0e0860b0e66))) (q (q (w 0x2de24e84a91c95 0x34420e0c49d0a8d 0xd0c1a3836d0bae 0xf041e1855a8857) (w 0x175c0b48de28a6f 0x5940e0801b0856 0x6e0cc82e50096 0x1eb4215c44f0e29)) (q (w 0x268c74c82ad03ba 0x223c43f86051126 0x18241168f2118d2 0x59405685e30096) (w 0x400d84e91642 0x2ae458f81fa8a8f 0xc5c2a3822f02d2 0x2b46348b210e96))))) (q (q (q (q (w 0x6c025816509d2 0x130c31484948a8f 0x12a625484948ac7 0x14dc1ef855b185a) (w 0x156e302804a8a6f 0x6ac14589ff162d 0x176440b8f21047e 0xab428f856316c6)) (q (w 0x158e4498609045a 0x158c27882791ccd 0x21fc28f8609045a 0x14dc21884251126) (w 0x59400088890ab6 0x151c02583df0036 0x378c0b48ab884f3 0x5940d8837f0bae))) (q (q (w 0x9e4025801b0c12 0x15fa00dc01b062e 0x1e9a025c45f03a2 0x241a0b2c7ed0366) (w 0x20c20b4c809036e 0x20aa13cc90b0356 0x13a41ce437f9ae2 0x63c2b48194873b)) (q (w 0x10966e58f5a87bf 0x16246f1874b18a5 0x166c3ba89e10866 0x2a4a218c2e7161e) (w 0x18412f814b19f6 0x2c3c3ba85891bc6 0x14de3038d4b05ce 0x151e2c480611bc5)))) (q (q (q (w 0x2c3c67a87751b0e 0xb9425787330c16 0x34ba29bc1990a6e 0x14de29b855b800e) (w 0xf1412f85df1525 0x378c4fa854719ea 0x14dc2ac8375045e 0x6c0cc82e5016e)) (q (w 0x165421981b08a6f 0x14dc00d84310c12 0x14040d844318332 0xc6400482a88ac7) (w 0xf043048563061e 0x2dc21888010aba 0x66429b801b1db6 0x20a410f882c816f))) (q (q (w 0x263c6628e231352 0x9c01584cb0162 0x8b455a81b11c82 0x4b40b18167047e) (w 0x16241178de30212 0x2dc2aa83750c12 0x14dc0cc8edb0c0a 0x141a00ec01d0036)) (q (w 0x32b4234834912a6 0x6dc39981c10c5e 0x21fc322851f0fe6 0x222444388910802) (w 0x400d801d073a 0x2f8461687aa816f 0x7432280b70ab2 0x2de000888d0036)))))) (q (q (q (q (q (w 0x191415d87ab13c1 0xab43104167911a 0xd243028893092a 0x20040db81c1195a) (w 0x147c3f981671112 0x8b4000887f0c8a 0x6c00e80b70c12 0x16ec1888ce082cf)) (q (w 0x22343228ee117c2 0x7400080b702ce 0x3b6c6f740b78036 0x2da0b3c1130e66) (w 0x6c00e8167062e 0x761d68ada8037 0x400d8883075e 0x6e58281648003))) (q (q (w 0x426181c11aed 0x1260248830816f 0x59618582d514ad 0x1434484846915c5) (w 0x23ec20081111dfa 0x4462c289291472 0x31041c983431449 0x121c65880db0cf6)) (q (w 0x15e424e80b719da 0x130c1e38d270886 0x59e47d84e9098e 0x2c5c0ccc607126d) (w 0x59c48441b18a4e 0x3254046822d0362 0x1c4436a872b0e9e 0x4443a4874513a2)))) (q (q (q (w 0x24a40aa8a390b0a 0x2ea2088c8fb033a 0x193c11d869105fe 0x246c2fb85f9078a) (w 0x2a7405b416791a2 0x13a459f8c350363 0x87e468891b11d2 0x13cc32781670d19)) (q (w 0xebc50d41678776 0xaee0e387f4845f 0x1004124852b1619 0xe7608a8e4c8687) (w 0x153429f8d4b10d1 0x16dc4f044318c8a 0x10c427480ad0cf6 0x1fca218c645045e))) (q (q (w 0x127644388910dea 0xefc30c8b4f15cd 0x18140568d6f0af2 0x53c536453793d2) (w 0x157604281868ab3 0x5d22b1c24d0505 0x149447d456980de 0x15fc4d189e08ae7)) (q (w 0x160e468891b0af6 0x176626b84db0e3d 0x202c47d81c31629 0x75a29ac5350a4a) (w 0x100416488791822 0x23ec498861d0c0e 0x278429f86050b6e 0x17e448d8b3f0a3e))))) (q (q (q (q (w 0xc6c46883111752 0x59a2f1cee709d2 0x160c2f18aaf0aea 0x3b9c27488d11236) (w 0x15d64a78c3682cf 0x246c5578bc515c5 0x87c77384e911a2 0x59e494866702ce)) (q (w 0x25ba10fc53f167d 0x160e468891b13c2 0xf1c41e80531351 0x3bc263810b0d46) (w 0x14e0468a2901e2 0x3b9c2748cb10b05 0x253c64a458382ce 0x182443c808d12f6))) (q (q (w 0x23ec40581111262 0x160c619853f0aaa 0x13a40b389371236 0xc743f381a31dce) (w 0x44618b88af105e 0xae41cb89db1799 0x127c6af87c3010a 0x110c4d18ae30ef2)) (q (w 0x1f9c0d18111167e 0x3b9c18b88af063a 0x234448d882f1252 0x309a088c167126e) (w 0x36401784870286 0x1de424f8b5507ae 0x131c0b3891b1346 0x3b9c27481110986)))) (q (q (q (w 0xae46258c2a8b07 0x74445787c31ba6 0x15fc676819703a6 0x13a42618583167e) (w 0x4440b389371dce 0x59e21686928223 0x32a2088c1110b09 0x22ba2c1c10f0b6a)) (q (w 0x4444848031055a 0xa7418d815e8b6b 0x1c1158cf5184e 0x1c42b080b482bf) (w 0x57c188831d1752 0x1d40f5415f9236 0x12c439845e3816a 0x130c474448b8916))) (q (q (w 0x12c626584690962 0x27443a78b010add 0x44448484b10a12 0x108430945fd814e) (w 0x11443a787770ade 0x7c06280f68c23 0x18660c3828d030a 0x18444a68969011a)) (q (w 0x1cec39f86bd0762 0x233c48c80f909be 0xc445781ab1c3a 0x19a40888909105e) (w 0x137e046882e8763 0x22bc308c70912f5 0x188608889090062 0x1c3471d84511481))))))) (q (q (q (q (q (q (w 0x1a641cb87611082 0xa2c07780f1009e 0x137c0c3828d030a 0x1f9c310894d12d2) (w 0x233c48c86690762 0xc445781ab10ae 0xec60888909105e 0x6ac1d8875f1279)) (q (w 0x24244178031115e 0x105c77b43b18222 0x234220861918a2 0x25344b48a0f078e) (w 0x13741cb8709098e 0x132c4678919127a 0x22bc0d58e1d11d2 0x444484882f0062))) (q (q (w 0x2342228c50882f 0x22bc0d583970e12 0x114608889090062 0x283c26fc08d087d) (w 0x20bc47484c7078e 0x2c0230cce1d0996 0x37442fc861d0592 0x202a310c4430cea)) (q (w 0x23442fc8ccd00a6 0x20bc0d58857119e 0x4444848031115e 0x14e49b867b0b6e) (w 0x23422085c30515 0x14c49f82f50bca 0xc445d482650c42 0x283c30c89f30ace)))) (q (q (q (w 0xe5c384870b12d2 0x114437c871f0ee2 0x6ac26184c7078e 0x24244178031115e) (w 0x1f9c265831b0cd2 0xec449b8417063a 0x233c0888e1d11d2 0x148c2b740319232)) (q (w 0xc470d4053888a 0xc5e18b88ae8763 0x158a20bc4550155 0x2254405837100ea) (w 0x210438f8e6d0216 0x15bc30985db0842 0x242442b88cf1232 0x1f0c22582bd0222))) (q (q (w 0x1adc4e08185082e 0x3c407e894d147e 0x1f9c384870d0e1e 0xc741cb8a291752) (w 0x44448481ab0622 0x8b41d889370b0a 0x161207ec82f0062 0x21407e410b862e)) (q (w 0x3f6417810b0572 0x336218bc6511aa5 0x161c64e43b1942e 0xc4417580070612) (w 0x32c42de44179dce 0x1a4c140817a88a3 0x20bc40582250a3e 0x23ec0ca82d30802))))) (q (q (q (q (w 0x36406a89310896 0x3274304829b193e 0x7e47738607126e 0x234420b830b0456) (w 0x6f418d83111752 0x444484831d0fce 0x23ea14dc8950216 0x11fc64f893705a6)) (q (w 0x24c477381111212 0xe0c40581bd0c12 0x1f9c18d83111752 0x42c0888909063a) (w 0x2344115830903f2 0x3b9a14dc29b112a 0xbac2c38007193a 0xa6e188829b0616))) (q (q (w 0xae46e480950f85 0x24dc225841f053e 0xdcc6fd86070e2e 0xc445d4829b049a) (w 0xc743f381bd0636 0xa6e08581111212 0x11ac0a3814d1dcd 0xc6c00680051236)) (q (w 0x10b44d18464882f 0x244038815f0506 0x107c14f82b90f86 0x6f430389370896) (w 0x444484831d0fce 0x2ea414d824f0216 0x107e773831b0622 0x1fc04c8f09105d)))) (q (q (q (w 0x3f405887c288ff 0x14bc26d886f03d6 0x112c58b85710a3e 0x1f9c0de838d029a) (w 0x202c08581111212 0x181c49b85611dce 0x25344e0847f1dce 0x2fa440587090e1e)) (q (w 0xd2413b838304fa 0x3420b8895083e 0xc445d4829b000a 0xc743f381bd0636) (w 0x3f608581111212 0x57a14dc0a71601 0x110c14d87c3057a 0x2ea477381111212))) (q (q (w 0x307a0afc31b0622 0x132c26383d70776 0x24240de891b0ae2 0x3b9c002810b0222) (w 0x57c18e87e701fa 0x22541a48dc882bf 0xe5c61b8393053e 0x6f40af875b0e22)) (q (w 0x444484831d0fce 0x93c07e893f0216 0x57e18d83111752 0xe4c40583490955) (w 0x24243f381bd15d2 0x3992127c10b0222 0x15bc07780f109b6 0x25344e0855d0ae2)))))) (q (q (q (q (q (w 0x20bc12787090e1e 0x2643e181ed1602 0x57c048805b00aa 0x233c48c800d008e) (w 0x6f4188838d10ae 0x444484831d0fce 0x15607e893f0216 0x395c0afc0ef0d45)) (q (w 0x6140c3805109b6 0x20bc21e85710ade 0x6404d80951602 0x6f442b88cf1232) (w 0x1fc08581111212 0x27043848a0f129a 0xae449b40198e1e 0x362461588e883db))) (q (q (w 0x27458085710996 0x242418e87e7037a 0x1c24507810b0222 0x1a8a127c70f1382) (w 0x15bc21e8e5700a2 0xa6c22581988537 0x215c467891909b6 0x242418e87e7037a)) (q (w 0x3f449f810b0222 0xa6e64f88fa8333 0x3c40cc856d0a4a 0x3b9c4178185030e) (w 0x44448481bd012e 0x283c4a6807f0216 0x2f438789c10e12 0x3f449f80190e2e)))) (q (q (q (w 0x2f602a831d0fce 0x2c040ccca430add 0x2741278129027a 0x270400c8717017a) (w 0xc743f381bd0e1e 0x24fc08581111212 0xcfa00cc05501fa 0x7b43e1409d85c6)) (q (w 0x27438b80950c0e 0x202c44a8349049a 0xe5c5748c370726 0xc6c1888ba90032) (w 0x242418e87e7037a 0x3f449f810b0222 0x2c0462d401980aa 0xafc15e8397126e))) (q (q (w 0x18246e48931053e 0xc6c1888ba9049a 0x242418e87e7037a 0x3f449f810b0222) (w 0xbac185409d8032 0x2f638b822b0622 0x93404e82770539 0x2ea438b822b017a)) (q (w 0x6402a831b0622 0x327c2b98a7680ab 0x3b9c49b893113e6 0x2fa430386090e16) (w 0x42c08889090692 0x3f449f831d0fce 0x2c5a04ec055000e 0x4444848c9f0ae6))))) (q (q (q (q (w 0x1f9c0de8ee7000e 0x42c0888909063a 0x270402a80fd127e 0x372444a40bd8e1e) (w 0x2f41cb8c37053e 0x1f9c0de8607126e 0x42c0888909063a 0x27400c80fd127e)) (q (w 0x20bc08f829a813b 0xccc0848ee7032a 0xd4461b87090df6 0x27411f824d112a) (w 0x24fc00c8055000e 0xc6c1888ba901fa 0x242418e87e7037a 0x377a00cc10b0222))) (q (q (w 0x642c240558272 0x136c26b80308033 0x6443c81111212 0x2761cb810a8063) (w 0x24242b8875b0e22 0xf7401a40bd8222 0x3dc1c982f301fe 0xc3588c630d82)) (q (w 0x37d401080510d32 0x137c21e8185018a 0xaac152808d1b3a 0x1b543618a0f017a) (w 0x15c43ad874f0e22 0x242442b88cf1232 0x6443c810b0222 0x14846d685c88007)))) (q (q (q (w 0x1dcc38f840118d6 0x111422486a3024e 0x2584310858c8043 0x47412f88fb1b22) (w 0xa3c00f8021008e 0x18141a28931047e 0xd6c44a893f1016 0x2464176834b06ba)) (q (w 0x4444848857119e 0xa8404680030c1a 0x31437881090216 0x6443c86d51b3a) (w 0x284422040218692 0x7c472b85a70ada 0x434028828f0d56 0x2347368403009e))) (q (q (w 0x1b546ce80c50de2 0x225201ac6db0d4e 0xa3c11f832d068a 0x31bc6318035003e) (w 0x24641c983490042 0x11240468857119e 0xa9408889090006 0x1bc4084810b0542)) (q (w 0x6443c86d51b3a 0x1d41888ba88043 0x28dc013802b016a 0xb405a40278032) (w 0x1d426383d70052 0x202c18886791752 0x16dc2dc839302b2 0xd614f8ee70216)))))))) (q (q (q (q (q (q (q (w 0x9fc61683451965 0x246c4428ee91632 0xc44773801911a2 0x2f630e80518636) (w 0x1614084829f006a 0x110c010875b0ada 0x44448480031602 0x110433c8bfc8043)) (q (w 0x18742db887107f6 0xd614f8ee71236 0x23ec01a861700a1 0x15b466a85251016) (w 0x1a3201ac1111212 0x2f4028c6170cea 0x147c2c28035127e 0x1c3c50789c10ada))) (q (q (w 0x110c08480210e12 0x6443c808d1602 0xa7c08889090006 0x3de1af83928043) (w 0x4e461340fd9cae 0x202c47d8133004e 0x24fc66a8525006a 0x15b428f85b900a2)) (q (w 0x9e14f81111212 0x24fc2fc831b1751 0x9c30e831101fa 0x1c243a7856d0b0a) (w 0x614368894d0e56 0x246414f82a50042 0x110c0858857119e 0x6443c808d1602)))) (q (q (q (w 0x44448480030892 0x7c02786a28043 0x614146828b018a 0x2344a689691b3a) (w 0x26343028930804f 0x7c0278521024e 0xa2c38f8533018a 0x9c6ce8185051a)) (q (w 0x274384894d12d2 0x23442b88cf1232 0x1114224801910f2 0x8408889090006) (w 0x4444848021165a 0x2e2001c82f0216 0x16dc05e401f8bc6 0x323405283d700b6))) (q (q (w 0xc745d48af5003e 0xe3408884c70622 0x1f0c14f85850636 0x42c00c88790556) (w 0xc2658e1d11d2 0xc418e87e6803f 0x7e0018585003e 0x132c0858c511321)) (q (w 0x21e40468e1d11d2 0x23ea010c82f0032 0x3144238874f1cc6 0x23408889090986) (w 0x202a018c01910f2 0x2ea447d8ccd033e 0x193c30d831110da 0x44448488d11236))))) (q (q (q (q (w 0x24fa01ac31b0886 0x3af42c280350062 0xaac3e1846108b6 0x23400f84430042) (w 0xc2658e1d11d2 0x42c468891b105e 0x1422001c01910f2 0x70c084880b0596)) (q (w 0x42c6a08f6d032a 0x7e08889090a4a 0x7c3e1897f0bf9 0x28cc23888fb0a4a) (w 0x4444848ee70986 0xeec00184b10996 0x121c0a18b54803f 0x131c2618c931332))) (q (q (w 0x7c7738585186a 0x132c00180190cfa 0x3514235860e803f 0x17e41b9869319da) (w 0x2694649830b1b9a 0x161418d84c70986 0x64468891b1dce 0x132c00f893f0043)) (q (w 0x84001401f8006 0x202c0968b548043 0x131c2618c931592 0x24fc7738585186a) (w 0x42c08889090042 0x8600f80030032 0x202a018c0070b5d 0x2d5c09789c119aa)))) (q (q (q (w 0x309c0ca8a81090e 0x22541a88cab196e 0x7c08581111212 0xc42c2802109c6) (w 0xd600c80031dce 0x2c04027cb511489 0x4444848d410f86 0xc00c88790216)) (q (w 0x2b244054051803e 0x444484805108ae 0xd4001801f0216 0x7e77380190062) (w 0x32ac38b813f0bd1 0x64085838d0222 0x3af45d08cb4806b 0x115c0c481ef0616))) (q (q (w 0x35b402881950326 0x138c085838d0222 0x234448d8c2d0bee 0x1614278801f127e) (w 0x1460018ee70042 0x2a0467686771849 0x14465b8c27032a 0x13c40018019006a)) (q (w 0x8448d8585185a 0x7c49f8ee711a2 0xe00c8ee70062 0x179a00fc12d06f9) (w 0x20bc2e184d70a6a 0x2c4c2b8807f1822 0x291c144894709be 0x25a45078a3f1382)))))) (q (q (q (q (q (w 0x1c3c2d685a104ca 0x2f345d487090e1a 0xc4418d897b1cce 0x42c46784c7078e) (w 0x112c49488790b6a 0xc743f389371212 0x640018ee70b0a 0x132c5e440218222)) (q (w 0x24dc2da844b0042 0x42c08889090006 0x1c5a001c01910f2 0x62c52481291a02) (w 0x20bc3f3880b0f86 0x6ac0de81b7037e 0x444484810b0006 0x15ec51781068007))) (q (q (w 0x8609f8c588033 0x284a01ac08d1079 0xd242ea40518896 0x1c4451f83951626) (w 0xab42b8875b0eaa 0x2b742c0409d8896 0x2e61b08e38814b 0x334205ec5131bc1)) (q (w 0x50c28d40fd838e 0x42e292850681ff 0x22c2086c7991549 0x14ac15d411184aa) (w 0xd52093c5251146 0x2143e0413d90a6 0x35bc5e2857882b3 0xcd20c4c4c30362)))) (q (q (q (w 0xcca0c5c24905aa 0x306a0f6c26d04ce 0x357c2be424f8a7e 0x68c4b6426783a2) (w 0x15540ee857a84db 0xa6e28f8c568517 0x1202150ca4b116d 0x14fc00042bb9aee)) (q (w 0xfec084883c857f 0x47c42a89888597 0x15e4221843c85d7 0x3d5c368851f0e56) (w 0x652176c401030a 0x1c04f8aa501ae 0x4fc23542f3801a 0xcfe0038c26865b))) (q (q (w 0xd6e0d9867f0e5d 0x26f21aec31501a5 0x207c5688d0114de 0x6dc0ce87d911ba) (w 0x2d3444f80d3035e 0x2d3400f80d2872b 0x207a00fc3950ff6 0x2d3444f801f0f12)) (q (w 0xc5618a889e803f 0x65c0c7812d06b9 0x207c0d3831486bb 0xd7600f87b506ba) (w 0xd743fd81b30629 0x227a18ac01f0f6a 0xc543ec81b9169a 0x127200fc01f0f6a))))) (q (q (q (q (w 0x86416843159432 0x2344b84215842a 0x15ba168c2ad12f6 0x13e4359435d88aa) (w 0xf7616d89e1072b 0xc5a201c5270a15 0xc1c46443178432 0xb8410c86051a96)) (q (w 0xc1e54e857a85c3 0x105e26684cf0e3d 0x2f4a20fc43317cd 0x146c2388413084e) (w 0x100a209c53f1a0a 0x12340ad4403822a 0x2b5c55840e381c6 0x6743f7415b9962))) (q (q (w 0x10ce6f18e3c884f 0x9344ba83171ed5 0x89c48b843304b2 0xdbc1b98eec84b3) (w 0x3bb212cc22704b2 0x330a18bc22705fe 0x2ccc47c8e3d1942 0x2744304874d125e)) (q (w 0x20b40ce8ae90e12 0x24ec115833913fa 0x20241b388ad04b2 0x38f21b3c31706e2) (w 0xc5c13883671572 0xc5c2c48e3c862f 0x4c409a871886cf 0xc5c126843288b7)))) (q (q (q (w 0x10ce030843288ff 0xba449c86391b51 0xc0c1888d17115a 0x202449d830f061a) (w 0x1c640a288f90a56 0x89c23f8eed0866 0x27f418b82591276 0x8ac1b3845b1012)) (q (w 0x96455a8e3c84b3 0xc3c18c8eec84b3 0x22c40ce880c85d3 0x23e408f8892861b) (w 0xd9e24888a2862f 0xa144c2ad0511 0xd2c43b44338cc6 0x11fe234850c88b7))) (q (q (w 0x10a2240c6a91625 0x2aac68244298846 0x38e2246c00d028a 0x7546b244818902) (w 0x119632084648923 0x5ca24ec3751ea9 0x97467541738262 0x12c62278d208957)) (q (w 0x1f7441181a306cd 0x199444f41e183c2 0x2d740ee8e9a86cf 0xdcc62444f998d2) (w 0x239c48345138aa2 0x14ce24f84868a5f 0xa0a05ec25d0179 0x2344da425184a2))))))) (q (q (q (q (q (q (w 0x157637288228a6b 0x24022b1cccb1145 0x332448343cd879a 0x4d45214573907e) (w 0x1aec3de45a1828e 0x10a2d6c8a91052 0x365a021c00500e2 0x167c0284071863a)) (q (w 0x1b343b38c7e8b5f 0x16e620088348b6b 0x24144868c170ffd 0x16f6521888911de) (w 0x8b22e4c1d11ed9 0x113c21f4035806a 0x8cc52889748bab 0x47c2ba8ad88bc7))) (q (q (w 0x179418e87e08bcb 0x3d6445484af130e 0x24b433388290cce 0x3a522f2c6671e96) (w 0x27cc1988b370c46 0x47c36689d7142a 0x2ad22f4c5251312 0x372c4fc45fd805e)) (q (w 0xb9455c82710bc6 0x72307c2ff0466 0x162200ec1fb03fe 0x183e172830b0c1e) (w 0x183c3c2874d0551 0x1d641a34617800e 0x146c43d806510b2 0x18660a3853f0a32)))) (q (q (q (w 0x186e1dd864f1d39 0x18861dd84710209 0x1d2a311c1431a69 0x367a314c3c5185a) (w 0x2143e2462d929a 0x234374828e8c73 0x19063998ca08c7f 0x248a324c2ad1e3d)) (q (w 0x66c3d746518b1a 0x6e00d87f51032 0x18ba335c13f0cd5 0x181c17046738c8a) (w 0x19e61df8acc85c3 0xdf21c4c0070711 0x1c64f437d8252 0x1a062aa8a8a8cff))) (q (q (w 0x23aa30dc3c30c35 0x14ac5ce4685800a 0x177e1dc85de8d37 0x10a354c00d0f19) (w 0xf0c31040438426 0x1aae0568c328c43 0x1582358c9f51ac1 0xeec32345618472)) (q (w 0x33e0cb80ce8c8f 0xea22c1c19d0b05 0xeec23243a9827e 0x1196056896e8777) (w 0x2f20d8ca4b0361 0x13b40ad40bd9826 0x12c604384b082b7 0x9521dbc3b70c35))))) (q (q (q (q (w 0xef42ef42558cd2 0x186e1e186468bbf 0xeea163c147058d 0x12ac05e43bb877e) (w 0xaac4aa8184817b 0x13c456240838106 0xc8c18f80088c8f 0x1ace0978a48863f)) (q (w 0xdbe1b9836f1b95 0x61a330c1470cc1 0x39c78243b18762 0x754058817d0586) (w 0x174646820e8d77 0x34fc28d46bd96c2 0x15ea20fc53f083e 0x434641df83be))) (q (q (w 0x1b062cd85991236 0xa6a1cec4010739 0x110c375857d142a 0x2cfa14dc6ef131a) (w 0x1ef2361c4e90362 0x17946d246e9936e 0x1f8407985ac8de7 0x1c5615586ee8deb)) (q (w 0xb3e1a882cf1315 0x1eda38bc79302ed 0x1eb43d787c7138a 0x1cee08f87b28e63) (w 0xbaa39fc05b02a5 0x35fc47f47438802 0x2d6413f80a28eab 0x22c23aeca0b1a2a)))) (q (q (q (w 0x94c399427984f2 0x1296252865a8ebf 0x196e68a827f16b1 0x1cc63dc883f0e61) (w 0x17162e28bab0879 0x20b23b0c967040d 0xd8444c4765811a 0x35e23b5ca210fe6)) (q (w 0x70c5de464d8c9a 0x146c65d851c8ee3 0x1dd63a5820e8ee7 0x1ee2069cb4d01a5) (w 0x1b143ff88a30366 0x12a625184a88d8b 0x395a3c4c44b1125 0x1e362b685710892))) (q (q (w 0x1e4e2a3825f1bc5 0x1e561b583750241 0x13e674c845f09f1 0xeea0b9c0e502e5) (w 0x366c5438d5f08c6 0x2aec54243bb96ba 0x6c2145c5550516 0x37ac4138ccf09d2)) (q (w 0x22a4333801e88c7 0x1e6633188c48f2f 0x1eae13b827b17f5 0x142c1fd8de111c9) (w 0x7c1cb870913a2 0xd140848b4d113e 0xa7c3d580d311b6 0x14fc6a7851f04de)))))) (q (q (q (q (q (w 0x142e1fb827b04ee 0x20a41cb874115ed 0x1d0621988051152 0x1544581800d0299) (w 0x1d0470b47ab8a7e 0x38142aa851f0f56 0xa444cc47418a7e 0xe6c3a08a83029a)) (q (w 0xf941ea857f032e 0x12bc15084c713c2 0x86c14f8d4f0a16 0x1544137827704f6) (w 0x1612137c3f70a7e 0xcc1fc42918002 0x39c405585d50b52 0x113c51f86b70e56))) (q (q (w 0xc0408340338572 0x8ee322823a8157 0x34a180c66501a5 0xd241c9439b8cce) (w 0xfe60d38e7c87ef 0x3b9a285ca610c25 0x3244572853315c6 0x14ce1b9869304ea)) (q (w 0x93c4328a8f0ee9 0x193c29989e9028e 0x30ec57285130436 0x9d41a28c910bf2) (w 0x37c127c3730d26 0x93c3ac89770986 0x9d41a08ae50432 0x2c0a127c3730d26)))) (q (q (q (w 0x144c2f98253017a 0x2f6127853f06e6 0x15c547826f04a1 0xdcc289821b0022) (w 0xa0c33b826e84a3 0x9440a5899500fa 0x182c6fd824d068a 0x144c10c86550d1e)) (q (w 0x93c29f855506e6 0x1004610407d817a 0xae42278721108a 0x1fc67c8d310136) (w 0x2d3430582591b92 0xd14648814b1922 0x16c6e4860a84a3 0x9ec13a8251068a))) (q (q (w 0x14fc05e807d0bb6 0x1f61b9824f0aaa 0x15344f08aaf1acd 0x2f45258ee6817b) (w 0x17e4370867704de 0x86c127807d1b22 0x2efc0a5407d86e6 0x39ac2aa853f1526)) (q (w 0x9d400e86931a9e 0x378c2a385890c2e 0x765a6837300fa 0x1f613e82731bc5) (w 0x1f1205eca790001 0x30d20a5c90b037e 0xc743d1424f8c3e 0x3b0c3d78ba3035e))))) (q (q (q (q (w 0x14ac08a8c570e92 0x9465a687af06c2 0x27041ae81570151 0x10920abc4550d72) (w 0x345411d80ad05fe 0x146416585148477 0xd3c532842684df 0x11cc27284c284f7)) (q (w 0xa0e5088d2684fb 0x1f4a165c5571d3d 0xd763e487dd036e 0xe1222ac1af0ffd) (w 0x2fe432d8d150226 0x14ce5c3833289cb 0x31fa2a6c2530bc5 0x28543b385070c4a))) (q (q (w 0xa3c09386eb0802 0x153445586a91166 0x30fc1108295045a 0x229c11f805d03f6) (w 0x190c03f818f113a 0x155e0ca85030c3e 0x13a42d4c65d1161 0x49c37e81d71146)) (q (w 0x65c45788a10802 0x84c51b41279156 0x65421c8cf90056 0x16ec08889b28bc7) (w 0x325c6e6867d0a86 0xea41a3816d1882 0x2274453850301fe 0x17c015818f0c1e)))) (q (q (q (w 0x178c0a68111832a 0x183c01584391076 0xc6c2d44439832a 0x20ec459832d0b77) (w 0x1fc4538643024e 0x1ebc67c822d115e 0x35bc30c41279a82 0x7bc29f8413083e)) (q (w 0xdcc6e6831b0632 0x229c45983690c42 0x2a72196c32b113a 0x22c418e81ef02b6) (w 0x20ec02f80ff0cba 0x33c42618c8d08e2 0xcb433e85bb00aa 0x350416e81271a86))) (q (q (w 0x229c21c8c3f0616 0x22bc0c78195113a 0x17c41d41278c1e 0x9fc6788de1191a) (w 0x3734129834500aa 0x63c2dd82dd114e 0x3504185860f115e 0x532196c195187e)) (q (w 0x65461f832d0c86 0xb8c0a6432d8c1e 0x22bc4508557068e 0x654196802b0c1e) (w 0x12ac13f8de086d3 0x65402e805f0222 0x4461b4832d0c1e 0x20ec171854d068d))))))))) (q (q (q (q (q (q (q (q (w 0x229c196802b0222 0x15240bd4111832a 0x126c54980eb0c52 0x1af464d810319e2) (w 0x84c1398d411076 0x2d8417182dd066e 0x155c4508d3714b2 0x22bc088812700ba)) (q (w 0x229c0ca860f031e 0x6ec2d74111913a 0x13a427888a30fa6 0x22b474984b11162) (w 0x8b4454807f0c0a 0x26c01684c70996 0x22a409180930f5e 0x131c2748ea2824f))) (q (q (w 0x3a8a0ddc02d1982 0x32ba196c1e109e2 0x47c1968aff0c0a 0x206403f8e6b10fe) (w 0x131c26588a1024e 0xb40dd88a31982 0x49c68d8122824f 0xe5454e41239152)) (q (w 0x8ee32d823a8377 0x1ef41ca84a91abd 0x23140d781b30fc2 0x1ef20d9c60d1222) (w 0x23404388290096 0x238c084815a865b 0x1f84414826d030a 0xcc3de81e303a2)))) (q (q (q (w 0x2e4384870d129a 0x2014496857f032e 0x24444628a8f065a 0x2e41bc867a8067) (w 0x147c01981b307de 0x14fc49683610a76 0x14f45478541100a 0xce48888c5153a)) (q (w 0x27242db819713c9 0x2a3c1b08033124e 0x14f454e892d100a 0x2444462853f0a82) (w 0xc140bc40338a3e 0x2e6006806f01d6 0x14320adc12f031d 0x1bcc06941b3823e))) (q (q (w 0x30dc4a7895883c7 0xcb60038da2860b 0xe5c1c9829f1da1 0x5f4140869686c3) (w 0x2b941c242818706 0x36430743698d22 0xde61728adb0906 0x2d34090831d1bd9)) (q (w 0x2b4050857e87df 0x104e0ce8802815b 0x15ec0508463114e 0x6c0cb83950afe) (w 0x10e6491812109d6 0x104e4538413104d 0xc1f7865d0619 0x117c22c83c504fa))))) (q (q (q (q (w 0x65c00d80ad1412 0x104c090892309d6 0x2d3421c40ad969a 0x20ec0ce871a861b) (w 0xc1e1ca830687df 0x1e021cac0990459 0x1974406445f8bba 0x12a65c98ae88937)) (q (w 0x12ae2218b3f0ae5 0x2aba29dc4e90afd 0xaca2a6c4e90566 0x32943d144e389c6) (w 0x15cc65287b88aaf 0x1edc12887a48b5f 0xddc1bd801284a3 0xdee7a6890286ef))) (q (q (w 0x39822ddc1c71a55 0x7340c745e383a2 0x18661ba8de28c17 0x10045cd86071271) (w 0x69c44b88fd023e 0x16c3e28ab914f2 0xb9c38e805f0122 0x20c439989331162)) (q (w 0x7741dd4091969a 0x246048893c8777 0x24404c855b0e39 0x69c3a14091927a) (w 0x1f1444b846911fa 0x39ac64d8d1b1062 0x1fc048809b012a 0x24cc49e8b4d1162)))) (q (q (q (w 0x307423c826e8123 0x2f3440688fd0b3e 0x9be22785831bf2 0xaf43e28085034e) (w 0xa7c19480a30bbe 0x247c46a829d1a1a 0x188617c88311162 0x2140d382b904dd)) (q (w 0x20c4458891f11aa 0x1aec0cb804884df 0x2b54058869305b6 0xf1413787c5006e) (w 0x9cc54985df04fa 0x298c130827104ea 0x225c30389390c42 0x8ac67a8ab505aa))) (q (q (w 0x2d3448f88d5000a 0x9be39d88fc8093 0x9ce5a68bb31161 0x1d1c234847904dd) (w 0x8b40248b57193a 0x20c449588b1011a 0x61403f8933169a 0x9be2c2883104e6)) (q (w 0x96c48583bb0c71 0x247c46a834f101a 0x2daa139cb4d1162 0x23f423c8acf0b1a) (w 0x424087811f101a 0x1f142ed89ca84eb 0x28fc2aa83bb0d26 0x181c368890b1272)))))) (q (q (q (q (q (w 0x2354139818504b6 0x20341a48831123e 0x22c41a88941069e 0xa64048425b969a) (w 0x24ac30f825b0092 0x20c4399827504de 0x129c03a8d8a8093 0x15f45ae8d5f0516)) (q (w 0x2a7427a40918aaa 0x3a5c54e425b8766 0x3772137ce890a7a 0x19d437042738a96) (w 0x13a13ac5f90c3a 0x2dc2027c1bd09ba 0x147428c83fb0a3e 0x1d3c73985148517))) (q (q (w 0x61441a894d07f6 0x1a4a145c28b0212 0xc6c5ad42998ba6 0x354c1a08afb1b9a) (w 0x57e0af85d88767 0x15ea0f2c1e51a31 0x33fc08844a78a82 0x14fc28d44f5969a)) (q (w 0x14f608a87f48a3b 0x35ba2e9c4e91c91 0x1f7c21986218566 0x18e63f085d30fae) (w 0x30d4327cac50001 0x174c3ef86390362 0xafc31041b19c92 0x174c3eb87df0362)))) (q (q (q (w 0x17f46b541b19e06 0x131c0d887cd0c46 0x265450385d30986 0xafc5908432857f) (w 0x131a15fc5d30fc2 0x1f343f084330bfa 0x652219c5d30276 0xafc0538433158e)) (q (w 0x18e464687cc8c73 0x10ce2e98433032a 0x7445de86df0f99 0x63a219c4330f46) (w 0x19562198639827e 0x113c3e9835b1855 0x19540e387c9027e 0x10cc09f8ac30f46))) (q (q (w 0x1f942e982bf0f9e 0x38c454e42bf8362 0x1824552435b8002 0x110c4d385c30fc6) (w 0x2edc16a851f0af2 0x1bec4e883310a1a 0x32a41a78709188a 0x11a43ed87c90572)) (q (w 0x50409587a3032e 0x17240c984c30212 0xafc3e887d3032a 0x6c43f28005001a) (w 0x65c62544338ba6 0x29cc227818f1856 0x23c04c805b0f46 0x6c43f285d30866))))) (q (q (q (q (w 0x74404f44338fa6 0x10cc2e98c8d031e 0x283c615409f850a 0x113c3e48ca90e12) (w 0x178c0c787a3038e 0x1f942e9809f045a 0xafc3e887d30362 0x1f9415c8195013f)) (q (w 0x27a32ac7d30362 0x7443e7818d055a 0x1f9432a87a3132a 0x130a04fc7d30362) (w 0x3c0a0c6c7cd01b2 0x130c06c8151158a 0xafc2198193038e 0x63215fc09f0ba6))) (q (q (w 0x10cc04f82bf191a 0x1f5c1dd409f8ba6 0x1f2c0d387a30fbe 0x6363e9809f0242) (w 0xafe20e8ac50fb5 0x1fac2218d5f0aad 0x1f8c327823b0af2 0x186c15f822d0c12)) (q (w 0x1f7c4a6865f0fd2 0x27c3e587d30fae 0x6c43f2818d0fa2 0xafe78187e10ba6) (w 0x357c1a883f90f45 0x186c11d8b3f0fd6 0x2b143ed811f1c92 0x1f942e987d70fbe)))) (q (q (q (w 0x27c3e587d30362 0x1faa219cf030fa2 0x10cc000853f186e 0x3c0c0c682bf0e12) (w 0x2b120c6c7d30fa2 0xafe78180010ba6 0x1a4c5a385cf1911 0x357c0f483750c32)) (q (w 0x1f5c3ef82e50546 0x15e40c6809f0362 0x10ce15f85d30af6 0x304c3a583890f99) (w 0x2d1c2ff84670c12 0x357c0f483750d26 0x27c0d887d70fbe 0xafc2e9857b0af2))) (q (q (w 0x16122abc18d003a 0x174c0d885570fe2 0xacc6af44338866 0x174c2bc87d70fbe) (w 0x1cbc26a42b3857e 0x1f3c3f08ba70962 0xacc3d180850c12 0x1f9404f87cb0fa6)) (q (w 0x15ec0cb84430362 0x13562e982bf0af2 0xfec2008ddd0fb5 0x7a415c80851842) (w 0x1f8c2ee82b30f46 0x1f4c0d887e509aa 0x1fac0c6809f0f96 0x10cc2bc84430af6))))))) (q (q (q (q (q (q (w 0x27e78185d3057e 0x27a0c6c0851721 0x149453841b1969a 0x148429188408567) (w 0x2ef46958364857f 0xe341ae86c7032e 0xa1aec76d0fba 0x14fc28c43659942)) (q (w 0x10ce31a8002871b 0xcc226ac53f13d1 0x2a7216bc35305ae 0xa1a9c00107e6) (w 0x416d43f38ab6 0x27dc183c4eb060e 0x3cd22abc197103a 0x155c0ce87f9060e))) (q (q (w 0x48400d8413032e 0xc1c3cb419d9246 0x104c0cb819d113a 0x67649181210036) (w 0x21fa183c35d0fa5 0x68c3d1441395c2 0x69c3e545578f4e 0x372a2abc5570372)) (q (w 0x3604418455b86da 0x11e623c80028b9f 0xa16fc2df0005 0x18bc00145ff8c62) (w 0x18be31980028c33 0xa243c61f090d 0x11cc00146318c8a 0x11de23b800288e7)))) (q (q (q (w 0xa23ec47d0005 0xb94001462b8c56 0x162e30f858a85cb 0x2ac2319c61f12ed) (w 0x2b6c00146358c3e 0x193e5b580028c8b 0xa32acb590005 0x19e4001465b956a)) (q (w 0x19e65fa80028ceb 0xa2f7c5ef0005 0x250c00145f58bea 0x17b62f680028d1f) (w 0xa1f6c61f07d9 0x313c00146a990d2 0x1aee63a80028d73 0xa35ec61f1955))) (q (q (w 0x187c61346c79946 0x44e08980028dc3 0x1aaa375c61f196d 0x347c00146ab8c3e) (w 0x1c6e30f8cec8de7 0xa3a0ccf70005 0x28f400147439416 0x1db668880028eb3)) (q (w 0xa3bacac50005 0x2c3c00147819bae 0x1e8e6f180028f2f 0xa3d2cd4f0005) (w 0x391c00147ab97ee 0x196630f86588f67 0x379a3dac61f16b5 0x392c00147bb8c3e))))) (q (q (q (q (w 0x1f266f880028f87 0xa3e7ca4d0005 0x187c6f047d995ae 0x1f9668a80028fbb) (w 0xa3f3cbf90005 0x120c00147e99692 0x1fb65b280028907 0x3b9a06fc61f01bd)) (q (w 0x187c2c247ef8c3e 0x195e30f86568b0b 0xa160c2c10005 0x187c16347fb9ef6) (w 0xaa61548002858f 0xa30dc61b0005 0xd3400142e785ce 0xa8e1518002869b))) (q (q (w 0x161a321c61f0c85 0x187c0a645878c3e 0x16462c88002829b 0xa342c6850005) (w 0x400147858f0a 0x79e0f380028003 0xa3fec9730005 0x20400145478a8e)) (q (w 0x200677080028103 0x1192403cedb0005 0x187c19f44658c3e 0x202e55c8002867f) (w 0xa242c61f0909 0x187c15d48279e32 0x20be50f80028577 0xa339c6730005)))) (q (q (q (w 0x10c4001422f845e 0x16262c480028863 0xa170c2e10005 0x187c20f407380e6) (w 0x183e3078002883f 0xa41cc61f1679 0x191c00146418c82 0x185e30b80028c8f)) (q (w 0xa41fce6b0005 0x17f4001484593f6 0x214659280028bfb 0xa3b9c61f0ee5) (w 0x2f40014425884a 0x19363268002817b 0xa3aec75d0005 0x1f400147938f26))) (q (q (w 0xb3e167800280fb 0xa165c2cb0005 0x1240014127824e 0x15362a680028093) (w 0xa196c61f0659 0x289c001423b8476 0x9f613e800290a7 0xa03dc07b0005)) (q (w 0x138c00144e589ca 0xde61bc800289c7 0xa091c1230005 0x187c1d948579a36) (w 0x187e31080028767 0xa1adc35b0005 0x674001435386a6 0x6760dd82da8007)))))) (q (q (q (q (q (w 0x23720ddc5cb1125 0x240c333866307e6 0xcf44fa83b285b7 0x196c67a801d0672) (w 0x8ac30486071a6a 0x33c433d83288767 0xcf432c8d0d08a2 0x34d432d8cf505f2)) (q (w 0x74c11586070abe 0x26c0c981d1177e 0x2eec24341d38766 0x2d3418e81ee8767) (w 0x74c04d81930abe 0x74c2c2865a83a7 0xcf432541d38456 0x103c69a8cf505f2))) (q (q (w 0x26c0c981d3039e 0x157e3318e2c839f 0xc4419e829d057a 0x73c32d8cf50636) (w 0x26c69a822b03a6 0x74e2348670839f 0x4fc0e7813b1459 0x30fc14a83468b97)) (q (w 0x73c516819505c6 0x73e2e58a050b96 0x45429583591ce9 0xb0c15e800e852b) (w 0xd660958a048587 0x34d45048a0503f1 0x1a442fb86528b97 0x1fd2310c21d0d26)))) (q (q (q (w 0x1cea325c8ab0d36 0x198c402465388d2 0xd760de835c8d37 0x2c6a42eccf31c42) (w 0xee42fd48658896 0x21a613b83868bf7 0x31a403b80af0149 0x4bc6cc40a5807e)) (q (w 0x21b60ee8e6e815f 0x632057c1c7015d 0x2f0c385418d941e 0x21e62a0800090e7) (w 0x15ea43dc4e90c3e 0x1184409488589d6 0x52e0a588b088c3 0x370a409c5b708c1))) (q (q (w 0x17e410d881317c2 0x14f629e88a0912b 0x229e406811511f9 0x2ea3b0c0150ec1) (w 0x1152457c2c900ea 0x36dc4514455837a 0x190a22ac30708aa 0x196c1b381110286)) (q (w 0xd9c40541118056 0x20ec02e8cff09ea 0xe34328405d8222 0xd9e33b86328223) (w 0x391429281bf1165 0x6fc41d438d96ea 0x22ca319c0171092 0x36d4328c76b14fe))))) (q (q (q (q (w 0x212a45bc67d06a2 0x1e3c470484b9566 0x87471681710cce 0x130a3c7c21b042e) (w 0x15046ba48c989d6 0x166c2ca8796919f 0x87410d82170abe 0x86c10b855e91a3)) (q (w 0x2fa43ef48db843a 0x5c437d831d0e12 0x240442282d51d06 0x85c67983510f1e) (w 0x198c446821b043a 0x8b430289131c5a 0x85c43088d10c0e 0x1aa2422c21b043a))) (q (q (w 0x27d41c2854b0d82 0xcac46d86a98d1a 0x86c2cd8595043a 0x1b0642285990786) (w 0x1b0636088d11119 0x166c2ca821d0d51 0x16662cc83c30436 0xf3442e840f1c51)) (q (w 0x87410b8cf3037e 0x1aa63c789010436 0x23ca2ccc8db0b31 0x13c43c087df1542) (w 0x5c4225849500e2 0x24042cd83bd0b2a 0x1664430888d0f1e 0x85c679822d055a)))) (q (q (q (w 0x1b0448b821b043a 0x1c3c0de870280e3 0xc7426583910fbe 0x1c432e891f0c6a) (w 0x165c1e1822d055a 0x1b0448b878f1202 0x33cc2cc886106a2 0x223410d821d042e)) (q (w 0x21d43cf40718c12 0x23cc29286a914ee 0x38b433388e10f02 0x1e3c480859b0b2a) (w 0x21841a886c1122e 0x87410b8cf30b32 0x1c4489888d0436 0x2ef4425417191b6))) (q (q (w 0xf344018e291a56 0x39540cb81b7037e 0x1c44898171045a 0xef4446859910c2) (w 0x33cc46083c30782 0x240410d821d042e 0x234436089170f1e 0x15044f44071969a)) (q (w 0x774253414f829e 0x6fe341884882e3 0x215210bcc810add 0x5d210dc959023e) (w 0x15a2031c05900c6 0x1dac43f41d583aa 0x86c44c421d8ca2 0x18c491421b91fe)))))))) (q (q (q (q (q (q (q (w 0x3cfc4594063832e 0x228c45588ad10fe 0x1cdc25d43918fea 0xa7411643bd8ae2) (w 0xf062438000853b 0xf021ddc0710775 0xf121dfc3bf0a92 0x1c44b343c380e2)) (q (w 0xf360388542878b 0x2aba253c071150d 0x1c43bc454380e2 0x16560388a8e8ad3) (w 0x3a009c0710025 0x1c4004400f80e2 0x165e0388c2c8013 0x17b22ccc0710c79))) (q (q (w 0x1c460e459b80e2 0x18f60388be08bdb 0x412051c0710145 0x1c46af410580e2) (w 0x1a0e0388d6e8ca3 0x1f62354c0711b99 0x1c474c46c180e2 0x1dae03889748e6f)) (q (w 0xb02050c0710141 0x1c443842c180e2 0x11ae038846a8ef3 0x2e82040c0710101) (w 0x1c454e478f80e2 0x1f7e0388dc68fb3 0x3af2401c07118d1 0x1c4413484580e2)))) (q (q (q (w 0x99e0388266904f 0x1520c4c0710311 0x1c46cd405580e2 0xf7603883dc9097) (w 0x107a42ac0711b9d 0x1c4361441f80e2 0xc7e038831e8d87 0x1092314c0710c51)) (q (w 0x1c43ae442580e2 0x21760388b7c8ebb 0xdda27cc07109f1 0x1c42a6437780e2) (w 0x96e038825a8a9b 0x9ba048c0710121 0x1c4744426f80e2 0x676038819c90e3))) (q (q (w 0xd4a30fc0710c3d 0x1c41ad435380e2 0x1646038859086b7 0x7921f0c07107c1) (w 0x1c416141e580e2 0x29603880a48587 0x2ba436c07110d9 0x1c443d40af80e2)) (q (w 0x1d86038876090eb 0x6ca038c07114f9 0x42a0d9c3a50746 0x2b8a085c3a50746) (w 0x199c45a887b88f2 0x2236461865f11a6 0x230a460c65f11a5 0x11dc42848d18cbe))))) (q (q (q (q (w 0x22d433388c288ef 0x1f540de886490a3 0xe843ba86470996 0x22f45a6889b0746) (w 0x191e4658851111a 0x191c46dc8d111a5 0x23430388668c8f 0xe8c1d08109107a)) (q (w 0x226c40d81ab0c8e 0x1b0444688bd169a 0xf3403c8ae691bb 0x235c22180b50c0a) (w 0x7bc5648b1b0f1e 0x64c17c8103036e 0xa401687f70616 0x4bc26583e7005e))) (q (q (w 0x1dd4264873d0286 0xe8423c88dd0d82 0x2d3444d839f0746 0x1e6323888d117a) (w 0x21421f3c1430c1d 0xe8c10b407980f2 0x30942cb4217874a 0x191e00086310476)) (q (w 0x1e41cf865f11a6 0x131a446c8511186 0xb9415485fd0d72 0x352c46383ff1102) (w 0xe9c30388670c0a 0x22e42928851074a 0x235c46888d300f2 0x187a1ffc8bd111a)))) (q (q (q (w 0x1e41cf84e90002 0x230c46083ff10a2 0x235c77f843a873f 0x13a459f823b0886) (w 0x232c1d383a30742 0xe9e03c8001073e 0x132c292823b11ad 0x112c1ae8b1b042e)) (q (w 0xc7400083a7117a 0x2d3444d83a30742 0x231c1cf88cb1172 0x4242c4421780f2) (w 0x1ccc1bc43a78692 0x22f210bc079042e 0x1fdc26584e91592 0x1f3c1b884c711ae))) (q (q (w 0x28dc0178855100e 0x2d3410b86091136 0xc2c188831b10a2 0x2cfa10bc8db05ca) (w 0x199c46988b50002 0x22f422188c30cbe 0x1d1439589470876 0x22e41d183a10366)) (q (w 0x232c10b888100f2 0x1c4465443ff873e 0x1fdc3d887490572 0x4240e381d10a1a) (w 0xe941d181950326 0xe7c4658b4d1136 0x1e445c82171102 0x65221dc3ff1036)))))) (q (q (q (q (q (w 0x1ca450a850d0212 0xe8421d88bd128e 0x1e445c83a50746 0xffc40d839f1196) (w 0x4240e3818e87ff 0xe9428681150fee 0x1ca450a81b31036 0xe841ff807f0882)) (q (w 0x220403c88b90746 0x8ec469443b842e 0xd7443284cb09ba 0x42c46b8a490faa) (w 0x206c3fb843b117a 0x6cc28f8109022a 0x1ca450a85070a1a 0x22041ff807f0882))) (q (q (w 0x22e41cf88cb042e 0xe941d183a100f2 0x3a1a03ccb4d1136 0x198c461410b869e) (w 0x4740c2407980f2 0x3bc6ed411d8112 0x156c04041b380f2 0x32f40e18192842f)) (q (w 0x168c63f435d80fe 0x1d1439589f11c66 0x21d4751439f8802 0x22743258b091146) (w 0x3a8a1d0c819023e 0x9241d088b30ce6 0x170433884690e66 0xe8640c811f0a06)))) (q (q (q (w 0x1ebc1d1c651167d 0x22cc584804d1146 0x22b4751867309c6 0x19c400083a108d2) (w 0x206408f839f1982 0x1ccc4548503113a 0x10041248f390b82 0xe7e2e08f64809b)) (q (w 0xe863b88ab31075 0x3a8c333864701a5 0x22a4281832b113a 0x7d21d2c39f1e72) (w 0x149437e81d709e2 0xd741d088a30f5e 0x199c069803110ea 0x22a4142889d1d46))) (q (q (w 0xe861be83a086bb 0xe94459835d0c95 0x3ce42e0832b073e 0x13602684010492) (w 0x221aec3b50775 0x8a432d439f8636 0x28b424143a58012 0x4d409c81310626)) (q (w 0xdb41b883a505ca 0xaf46ae41318f46 0xe964af8184857b 0x70623881c10a31) (w 0x6521dac4710785 0xeec2ab43ff8126 0xa9a21dc1e10242 0x128c79842a78386))))) (q (q (q (q (w 0x68440c44418986 0x120e2ab87d30f5e 0x128e40e8bd50fad 0x22fc48681e70ac5) (w 0x1aec41741e78692 0x1c1be8d088aaf 0x1f1a094c129001a 0x6940d0890d0776)) (q (w 0x68646c883318e6 0xdf43b88ab313b9 0x192e2928b0a8ab7 0x19d43ae853f105d) (w 0x1ae6188839e8ce3 0x238a35dc3730689 0x3b94069437b86f6 0x1d1603c8aec8e53))) (q (q (w 0x1ec600486a91aa9 0x13ac0ec8239040d 0x23e4325893a83b3 0x11a423c8807120e) (w 0xe7c08484cb09d2 0xc4430784c70992 0x1c6211ccdff0bfa 0x2d021cfc145028e)) (q (w 0x1c7b4464b8c12 0xd343a6822d01ae 0x1b0206bc9270cc6 0x35e06b8cc31bfe) (w 0x72e483852f0395 0x1f564be8f530ad9 0x2a520e1c1c31cc1 0x65c69547f78a4a)))) (q (q (q (w 0x241c29787d49037 0x330c6ff83f28fab 0x1d0c3d5832890a3 0x219e2748f6a8f57) (w 0x154642585510af9 0x21d62008bd918fd 0x22060c1811d0365 0x1a7a0f9c07903e5)) (q (w 0x1e4351469f80f2 0x14e603c85388d47 0x1be236ec0790db9 0x1e442046f980f2) (w 0x1c7e03c871e9083 0x1a6236bc0790dad 0x1e434e469980f2 0xbd603c82f48d3b))) (q (q (w 0x1c8a3c3c0790f0d 0x1e4633472380f2 0x226e03c8c5e911b 0x395a45ac0791771) (w 0x1e473648b980f2 0x179e03c85e6917b 0x9a2ecc0790bb1 0x1e475d402780f2)) (q (w 0x105e03c84169183 0xafa3c6c0790f19 0x1e40af42bf80f2 0x25f460088ac80f3) (w 0x57e1a4837506d6 0x1f9428180011985 0x57e281893b02be 0x8e639982390551))))))) (q (w 0x18dc28483a71d29 0x1494322879708d2 0x27cc3a789d10472 0x330c0af8d470ea2) (w 0x15f84b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666362994),(1,864778000343646241),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,68010047157498637863559304),(13,864778000343892001),(14,139103321940141),(15,14362001441),(16,1058448728715944075),(19,124836680528061379620634655),(24,14429831315),(25,75263934301259756441444399),(26,6419800242508404088858),(29,7969898751338826858631),(30,62870636635067122243977356),(32,114910240563337),(33,53199119357152700186869899),(34,9298240005718076661856),(36,5030617002630219699454407065690144),(37,1013428676904345745),(38,7084031659496670978095),(39,36573585072016539659739153),(40,4169401058205423108110),(41,1585320401255899168),(42,986391134141218973),(46,7084391984855759577152),(49,554663636010172039685301428257),(51,136355549069409),(52,282282671486287045049010356255),(54,2434149142818697482735793425457162),(56,8302030249098034733250),(57,1032495794575179479080858001434),(60,16617317561419300461217300369379508230),(61,9298276030116445962354),(62,102815948185714),(64,6936818041063652671602),(65,19647258389713345988214801),(72,5132043911673191955881274715119761),(78,5132053810958133362695615044509728),(79,1013428126544494616),(80,1013428127685410961),(81,98968060395688),(82,557131656484337686070504300681),(85,972877036053012616),(86,968388829454237729),(87,1013430325702025373),(91,995415378913583304),(92,4462655047742850250367179798225035),(94,995413728706117746),(96,708169410360627974135089586208),(102,8892168412026620747834),(103,68008977151764571309482017),(104,127242468005662085500534803),(105,14362820694),(107,131956093378672),(111,16644751475),(113,703175635050066454381190127628),(118,65289816399338940839116936),(123,1012731670813146649328397598752),(126,123707608785053),(127,990912328102273183),(130,9335038905077571535002),(133,11584848044704326213661),(134,11946803343),(136,76472638710391065552306209),(137,1139547610090528882),(142,1288079523354763275),(144,864778000343957537),(145,8670834484396086411328),(146,48362899551845720439398433),(147,71032435547545353975644224),(148,95668183212179),(152,842266599344005234),(158,13023964328121953173595),(164,837756402579759239),(165,9150593972439249518625),(166,981902926065746035),(167,8302021228702559617179),(171,8701433523733667265032464413892622),(172,1080943082922565647),(173,120407261962397),(175,5050914259049611347184027532197920),(178,6124611799436658737178),(179,1139531666031222972),(180,8855446047466539458593),(181,62871116281940435107168392),(184,1013430327178403985),(185,56826413324833400894414988),(196,75264524615082871973544130),(197,11585361481450729627674),(198,15237983500606470610961),(204,871585958248666650676053016608),(206,1013430325701976209),(207,3579078221848289452046),(208,9298127373939239034905),(216,123709487775768),(217,15089589791725851959306),(221,8855301948774091194429),(223,67706930159792552986853409),(224,120410953392282),(225,788217356501598353),(226,1080983763846643793),(229,871582331471189812184919965788),(231,118210050777247),(233,104580717454792649811165210),(234,66496713050082214595928203),(235,7969961764346053345294),(236,8302003200008452776083),(237,1117015865776390177),(239,1013430876934512797),(240,1008911880251703329),(241,9298140915528608497696),(242,8301971694054998024345),(243,5111721875293160009187239610023997),(246,1414190210337841178),(248,1324114368224616454),(249,264949393471234821048244518918),(250,1008911879848984609),(251,29922832695026112912244742),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(259,7969714102104837218440),(261,14905419600110310195234),(262,873791246241448070),(263,873793445264703622),(264,873797843311214726),(266,1080969475833340078),(267,562081301574764766021884788850),(269,5111707018196975146580953457221654),(270,1135012671697158205),(271,9335174021314005098704),(274,240188176272882659873069162527),(278,1425454),(279,16376160370),(282,11678310537),(285,1139547609688113266),(286,856727051368718126064448798779),(289,7017998479299053705291418459914246),(295,9298280541962477576307),(296,65892213201735360400810000),(298,8993579105),(299,7158178969948368552070),(300,131953946124400),(301,8892344073853705912473),(303,1053937981860438154),(304,1053944578930204810),(305,9298140900131283918875),(307,8302025741648572702865),(308,123705729720462),(309,14020088496554242351149),(310,10551929459066727030809),(311,9187564039927309549728),(313,1139531115805499549),(314,76473745654655874680357037),(316,9150593972440189042721),(317,2398342465052081365018),(318,118211795427442),(320,76473561092620302077370516),(321,1589829498441433158),(323,1059696320886729280101571313679),(324,11142342363015744405542),(325,66196436693305051794628622),(328,136354274689239),(329,1597526),(330,940939013525403961419945697309),(332,1139531665628430507),(333,4563938333976320414927614269145102),(334,792727004046802990),(336,14497112150),(337,1139528917520367730),(339,118208171581585),(340,102816015237234),(345,309514329630111447007919161370),(347,9298023790048297885727),(349,8043753310219270684787),(350,6457139642003507781767),(351,14315123814493904920648),(352,8670983144970600857714),(353,810745251450986635),(355,8080637777418975797363),(357,1139527816330846322),(359,309519467786282299260091490318),(360,4169256920475479834655),(361,34156102444244243623182365),(363,11585073224685896048666),(365,15033589856),(367,12148170866),(368,132503701987442),(370,12550824050),(371,124259243548786),(372,131952939311216),(373,27506087995559712257204238),(374,557138303620693390614241427470),(375,2170378777931900061016850704842769),(376,10552623027703798562847),(377,95668183130256),(378,63140865398124028221031242144504447048),(379,15643361425051380760596),(382,134704335896755),(384,14362820723),(386,37782289463144990367801366),(387,1008911879848075288),(390,118208104464417),(393,1022419930287661190),(394,4746638510285410789952951438008334),(395,8855419042361449373723),(399,106114416058503),(400,5111746641950376894593562957013039),(402,37783101309053562094067729),(406,102266326540403),(413,9335110971468977643707),(415,102265722560627),(417,4612167953619255418909),(422,124259511984242),(425,8597196169775274279026),(426,13356005721448725102683),(428,96217939026059),(429,8302030246898474434674),(430,1013428127416950929),(431,123617277192009961460531234),(432,96722773211589328304087072),(434,1017933926738837618),(435,134704738500723),(436,76473561092630749182853276),(439,1139535512979595432),(443,869298643206906003),(444,1017933376915988594),(445,1008923974476546137),(446,87421711704209),(447,1053962170175938590),(452,12550783123),(454,76170370280908075173650465),(455,898782251622495135889449558077),(456,41875550224953371713215537228148113440),(458,87420772114478),(460,87421510361227),(461,14362820711),(462,32342160285461448380203037),(463,8855423546513719083120),(464,864778550166822976),(465,75263934296753965173850257),(466,2398292919958622126094),(468,986391685037809803),(472,34155733405747540530479118),(473,72543851193611646823170163),(474,8080642294216836841666),(475,1139547609620979900),(477,1013428126678753425),(478,240186967199498103152342990870),(479,8154429270511741804690),(480,8154442783510117376146),(481,116561924391106),(482,977399330331181209),(486,1139532216458084546),(489,12027736550504451858438),(491,13423403142),(494,1139534413803233425),(495,67706930236360894685855896),(496,75264524615085619342999709),(497,111234162421339913628229664),(499,120409073901682),(500,15637995654),(502,1135044009322422387),(503,58034195383254618657267743),(505,14429610098),(506,102815008792729),(507,175934544551968),(508,4169256927621567168529),(511,87421510361223),(513,12765583798203610259485),(514,12175328519691929477130),(515,1058469622188712090),(517,10552596006106034339871),(519,96217938993297),(520,121510666264714),(521,623994323983066653080077697088),(523,15052993577442018517068),(525,100954161428872561898864654),(526,10551947470166701637663),(527,5132063715993516170501510061572211),(530,9335173996571838972018),(531,1441187618846138397),(532,7564079388915934544008),(533,4169428057811411148814),(536,9335174030110500823154),(537,124258908258418),(539,12987070839973862924320),(540,968379483605401633),(541,64986921005764917521293345),(544,9150593988386933588120),(547,66497856833793073716871316),(552,131957033459880),(553,9298023790046486437952),(554,1008911880117485601),(555,102815008792718),(557,1012669107979486760398422941730),(558,8855301930079440609313),(559,37783101309060161311834144),(560,8892393620596902437009),(561,1013431425616298014),(562,76171514195255766464135283),(565,1139513521337483403),(567,12470512451469814947858),(569,118211795902578),(571,1121520566727778418),(572,120410953375858),(574,118211661160562),(575,1558361475654434842),(576,34156139337718097458356256),(577,864778000075456545),(578,70730241085215083955568755),(579,981901281160478835),(580,8043645193034236928064),(581,34458075608697675058839570),(582,1053962721878720659),(583,1589869078779486234),(584,7969898749689559416977),(586,1121530463741739208),(587,95668250337427),(588,76169411027718040785748122),(589,136349911769116),(590,1139513521471742109),(593,878307491057958945),(594,1135043461982658740),(595,1013429227600052418),(596,309517351981630532920128282650),(597,9187559533578634264657),(600,508963939410108433),(603,29319845736439718850330655),(606,16644522042),(616,37783396411922195417620512),(618,139103322202307),(623,1504246260704862239),(625,136903627808882),(626,76473745587108477607837810),(634,968376734893260864),(636,9187491965286881665169),(638,1008925627905581208),(639,74961702814824861019668632),(645,4169450593402942357552),(649,1139534414541709485),(654,1139534415481356442),(663,8855446079355061403737),(665,37783211921946417352228890),(666,19647258394225192019943446),(667,9187564039927376863448),(668,307039356319764441765379637276),(669,1121520016703488160),(670,8043645193032022056987),(673,1085491219483205826),(674,66196547657538609962229900),(675,103366643507314),(678,75264524615082321815027826),(680,9335065929424651698336),(683,76473745587107379774406770),(684,986395533261389980),(685,1134994527809052796),(686,9298167939323516395550),(687,98967590600819),(688,118207701655686),(689,8265006121920630620221),(692,9187577558972931694792),(697,131956428898385),(698,1292601816894627872),(705,19647221500728248306376718),(706,2031731),(707,116010960339059),(708,103366643630194),(709,1859699),(710,1139531116342124698),(711,13282196222757367775272),(712,76471457961125669351022706),(713,7969961809429587419274),(714,1121520016837673154),(715,1121515618656944322),(716,8892344074404871291040),(717,76473745555581632492617842),(720,9298167922280885215325),(724,136352327688256),(726,58034269161203918065491990),(727,39881383489863208576787750924763750432),(728,864777996719628321),(729,1116978473857425467),(730,1292591923504832554),(732,32342123342418310018056206),(733,123705729720467),(734,623992510225402346361575964719),(735,74962293209714411527602344),(738,3984978658962830868494),(739,5132029044302060292531397067882630),(740,1013428124329853073),(741,7932888173449789522066),(742,1941731),(743,9150296712870456139806),(745,1013429227599626264),(746,1504264402646474766),(748,15052993577442018426905),(751,118210990121095),(753,1013406134097363089),(754,76170370379994962885828640),(755,37480722275694266527842348),(756,2535585955985303143781221217329166),(758,995415927595483293),(759,124259646742642),(762,124259109585010),(765,1117015867454496920),(766,109413957427314),(767,134155586650226),(768,623994626214584615929455706284),(769,1135039063399309484),(773,123705729695897),(775,12550619250),(776,1855545173246074912),(779,12550561906),(780,134155586912370),(781,9187559536327413899378),(783,72846082657525256781578354),(784,76473450412170705508991157),(785,986391134476689543),(788,9187446939189165703303),(789,134704335839346),(790,1860012486775005210),(791,134154512908402),(792,139104933027954),(793,67706930105748257946779681),(794,9298280537014675341427),(796,102815075917963),(798,1139532215182966941),(799,463043374289993495667569590303),(800,1053962723757801586),(801,981902925864427635),(802,124258908332146),(803,76473745654661374050582642),(804,72544183090809514660061227),(805,15770837007),(806,1139531664151781490),(807,9298276030116244635762),(808,1013426478418247825),(809,12766097217358364368927),(810,1139547610761887858),(811,1117027412192166003),(812,1135041810701647987),(813,12550717554),(816,986391134678147211),(821,842260551895662620),(824,42041886280971223102890197797936889970),(825,1139547610090717298),(826,9335133493865563725938),(828,1139534964968824946),(831,14698602643),(832,1139534414742806685),(833,8892344074404938547394),(834,968376734893301874),(836,36574175444396339576037408),(839,986407080079966322),(842,4169401058205087686688),(844,1751918947952836614),(845,10469924892),(846,1769933346462318598),(847,1787947744971800582),(848,3579060207449847095310),(849,1841990940500246534),(850,3874280170224311721998),(851,15089887040847405711394),(852,102816351092904),(853,9298280537015010918515),(854,3547451),(855,37783101309053563839332412),(856,9335115465721481019580),(857,120407194837145),(859,3481873),(860,16711516295),(861,1139513521673158810),(862,837765198001520755),(863,14462634676551925514246),(864,120410952908914),(865,1121520016703488200),(866,1008911880117420065),(867,1017933926738862194),(868,3514653),(869,3023135),(873,963869287847886963),(874,3547423),(875,1769969634775760968),(876,3187015),(877,3186983),(878,1787984033285242952),(879,102815075917971),(880,102265722650739),(881,1661890389269143584),(882,9298140884736309698590),(883,3350823),(884,356559073843292768503207419936),(885,837765198001594483),(886,3481903),(887,32342123342433154566053902),(888,3547439),(889,1121520566459318386),(890,3894613878898029168628872134385695),(891,4427745561524495081490),(892,1824012830304206920),(893,3383611),(894,3579082722150455705617),(896,37783211994004011390222362),(897,1932106369059192864),(898,3350845),(899,711649014735487006),(904,3547457),(905,80273610948710),(906,264946674421239429850191765518),(907,5111711971772808855189187672096916),(908,1080944184179867760),(909,121510196109427),(910,1116972981198831736),(911,1837523629186318408),(912,1053922586415644778),(913,6774587281134452704862011895906374),(915,37783101309053013345042446),(916,123159665131616),(917,3481935),(918,3514703),(920,41875550200192757538778503187186057232),(921,1917155),(923,9187491972985744785565),(925,12765628834200420835359),(926,986406526565703814),(927,8043618172539877081231),(928,1135043460707270770),(929,1139547610090455154),(930,247614305093047990154204168202),(931,3514715),(933,118761685852295),(934,1859759),(937,32342160285472444234817567),(938,1135035763588563019),(939,128107601912009),(940,1135043460707344498),(942,76473745587108476802629746),(943,124807120527531),(944,64987289796530653948436616),(946,1080950779504091151),(947,3416427),(948,8855491084563197567006),(949,98967590625448),(950,9298276030114096889970),(952,87421711687815),(953,8080637785666051260531),(954,120411020517490),(956,986399382491603098),(957,1873559573903409184),(958,1139544862318485724),(959,26296350451642499535708185),(960,1099002568590942322),(962,124255217016946),(963,36272091640008665385730100),(964,1080966171660525626),(965,10671570977),(966,123323420671525002857349152),(967,1085466478256726161),(968,11585118278274758623261),(969,8633923006042031358066),(970,9334903784441547784225),(971,134155586723954),(972,1597555),(973,37783101309053563839152154),(974,11946483758),(976,94905289007684416478355482),(977,103366643761266),(978,1139547610761625714),(980,1053963273782313099),(981,76472896883735608283037810),(984,9334894768996761272455),(985,138555109695602),(986,626472622134709627167352127603),(989,76473708626048742719709299),(993,134154512982130),(996,986406527370879090),(998,684627416971264024),(999,1058449279075852402),(1002,871582331471207838678326116464),(1004,1013431426891710658),(1006,1062978718233084019),(1007,8302030247998388715677),(1010,1139547609687883890),(1011,139103388999794),(1012,136904365744242),(1014,1032495794575179479632694444058),(1015,1753203),(1016,1139547611030290645),(1019,37782510941179012280967200),(1021,986406526565572722),(1022,990912328974811250),(1024,9335174026808475754610),(1025,1013431425616593053),(1027,1139539910891774066),(1029,102815746965618),(1033,9187564045973415370897),(1034,7969952822572371615880),(1037,87421711704097),(1043,8043744285425212391538),(1047,76473745587107379573063794),(1050,2951812335760220307470),(1052,981904029939548275),(1053,864771402066083904),(1054,2730433392477196206094),(1055,102813934870642),(1056,1747451636638908488),(1058,1085484072456175761),(1060,1008886590141939808),(1061,8302003221452083970208),(1063,27808651491859996669722653),(1064,16107331696),(1065,1058466321505804402),(1066,98967590600871),(1067,120410952818802),(1068,9335151511563212128460),(1069,66499000721098818089771142),(1070,76473450376141908490027165),(1072,1135006073687965820),(1073,1139544861915447469),(1074,4169401058205691854880),(1075,1080987620191428720),(1076,9298023808194401697969),(1077,79171683098705),(1078,1013428676434567313),(1079,990912328974459014),(1080,9187564039927376658592),(1081,1445724207648178236),(1082,901329760961728956335557140556),(1083,123616834470152191827386402),(1084,1013431426622922866),(1085,1121520016971980914),(1086,4169256920475211399182),(1088,1012721393689004072250210730009),(1090,1013430876867133593),(1094,14942272545964605792262),(1098,76473745654648177092173969),(1101,15089702383366206349318),(1107,9150566931048664883227),(1111,72845455256526777952116872),(1114,33853944816845430664527916),(1115,475425196002960847925284413499),(1116,15053106169082507141192),(1118,14351832620417824284678),(1120,297135835857889432578000748568),(1124,123709488251033),(1127,1013430326775996573),(1135,11142315338119445266463),(1162,1925166),(1169,1008911880251736097),(1187,1504264404458881094),(1190,3383583),(1191,2629919),(1192,71633024136651145304473632),(1193,190769629986848),(1195,7748497304349169164377),(1196,10551947470165694996502),(1197,136904298913987),(1198,238048629882912),(1201,8264979067335235330075),(1202,9150593986187708997784),(1204,3383599),(1205,981886980193509403),(1212,37783101309038718284464145),(1213,1441214007527989280),(1218,1753209),(1219,2031830),(1220,10551947470165694996494),(1222,11142315338119512449038),(1223,1008911880251637793),(1224,226503757791264),(1226,123706803478673),(1227,14630723674),(1229,1441220604597854256),(1231,702645114417717281),(1232,109962371203209),(1233,14430118089),(1234,109413085282471),(1235,34156139261156903793066016),(1237,1418702606461001760),(1239,37782510824073876090470431),(1240,8855121781696299016225),(1242,19647258394216945615552526),(1243,32341164021669329054728209),(1244,3121505),(1245,4612208486566060326944),(1246,963850593868234838),(1247,14430126151),(1248,3514721),(1249,972895731106521223),(1250,309514329630138468605683433504),(1254,1292586425543950368),(1256,3383643),(1257,2892123),(1259,3416379),(1260,72841728649394379076927519),(1262,1134987379708313724),(1263,44131105699797613446176793),(1265,29319845722916825407553568),(1268,14765744323),(1269,138555109113959),(1270,708166386865487349836331925536),(1273,3416445),(1280,120409073901710),(1281,106662426919046),(1282,96217939001483),(1283,102816082550923),(1284,1761475),(1286,19647258394225192422604814),(1287,3383631),(1290,3416411),(1297,837755299443515453),(1301,534855084408654759800486330503),(1302,118207299010694),(1305,118761685950611),(1306,118211795427475),(1309,837756402579324955),(1311,3481969),(1313,1135030266030686301),(1314,1441187618040840209),(1316,87421711761561),(1317,14497276099),(1319,7969930299079226892424),(1322,1445688469694595098),(1323,2398346977998832664602),(1324,8633918497494601515146),(1326,11142315338119445266446),(1327,19647258394225192691040270),(1331,9150639005139001606187),(1332,954879131560116373),(1333,9298172442926029996188),(1334,14698438810),(1338,1080943079768596527),(1344,118211594215559),(1348,7084401006900703273116),(1350,8043730777923791315082),(1352,417831),(1353,136352328163480),(1356,1135044007376027772),(1357,9298140883638609731611),(1361,5111761502069281994993905250607162),(1362,11946803334),(1363,7707909931336695836263705259753531),(1366,8458388799046729633384101302468634),(1369,87421711687819),(1371,123709555318944),(1373,123709823721632),(1376,11142306355109513519118),(1385,14430126281),(1386,8154384215269987958920),(1388,10551929440923711389721),(1391,1292566082363932698),(1393,136904298914002),(1396,1441220604597633053),(1397,4612172457219889520669),(1406,29319698112917294823981078),(1413,29319845736440270149648410),(1416,13577312604388663763017),(1417,13577312604388260847663),(1419,1585329197751697440),(1422,1657386792527921249),(1425,9298212957725321977899),(1429,37782916796576828725092377),(1435,12765561280206010277919),(1437,130306826453197),(1439,1121520017039089872),(1445,648580475593957425),(1446,193),(1450,972895730435088538),(1451,235299850911776),(1454,123708816728209),(1456,1053937981860438159),(1460,1058466873409683661),(1465,136903627808978),(1466,8043645186437167136801),(1467,8043618171438351753274),(1472,1080950778497736734),(1473,1558330689396105298),(1476,10738720907),(1483,2951812335760220307473),(1484,981886983818403975),(1485,4169297444625050714129),(1489,238048629981216),(1495,1558304301117038674),(1496,1139513522210095258),(1497,157784281153568),(1498,2398346963154150572054),(1502,87971601719431),(1503,123705729687694),(1507,1445717609303212064),(1510,4169432579004432777248),(1515,544757697290793403921059741836),(1525,1360181098931675150),(1526,1558361475721682970),(1529,648596970684858415),(1534,14497275975),(1535,37783211944482009621430304),(1537,194068164870176),(1538,1589839392301080608),(1539,1058466873409495179),(1540,16644915306),(1542,1135043461982617789),(1543,29319845686869884500394006),(1546,981870487519322139),(1552,4169450593403546238990),(1553,37782916796570231252451357),(1554,1139544862318362829),(1556,1585386372356243488),(1557,12323397936965664063568),(1559,12987070831177098764368),(1560,2398346971401226027025),(1563,1441220604597854240),(1564,11806479192865622065184),(1565,1139539913106481325),(1566,100953275899650754803933258),(1569,37781330205424963308224529),(1571,227054520418318),(1574,37782879758955350080094225),(1576,1860105407788875790),(1582,64986625781299094461030535),(1584,1441220604597805088),(1585,117269494144196338226946082),(1590,1441187618846318624),(1591,122105197422654854925770786),(1592,1139531114798727325),(1596,37782510941170765541007377),(1597,981904030141407378),(1598,1139543211641364653),(1599,1630361895557619754),(1601,29319845736440270149992480),(1602,3579064711052293046286),(1606,118761685377159),(1611,9298023808193931870364),(1613,14430126223),(1614,14430126214),(1618,309519165923712737481087778833),(1623,1080969470195408960),(1624,15638126793),(1628,96718677547955175890878481),(1630,864770297587687439),(1631,12885614656),(1632,14362869824),(1633,16107880560),(1634,86871082655759),(1635,1657386792259026961),(1639,14362591262),(1641,8855274911783164182555),(1642,12987070831177165439005),(1644,1504264404458881038),(1645,864777994169081871),(1646,15033327712),(1647,1116991675178483832),(1649,986391134678106271),(1650,96218006151303),(1651,120407261962387),(1655,810742502202261534),(1658,11946811527),(1660,7084337941660231131200),(1662,968389379277136014),(1663,7084391984856363483200),(1664,87421443252359),(1665,995415378779332754),(1666,1053962723422060682),(1667,13614161041142954975246),(1669,792729753094529166),(1670,96218677321870),(1671,9298167906338033598497),(1673,1585329197751664672),(1678,75263565262766356581957767),(1682,873801144060690566),(1683,1504261105521393734),(1684,1504261105521393678),(1685,87971601817747),(1686,8301958174457740894356),(1690,96217939001479),(1696,968361340858146959),(1698,109412078534791),(1699,12987070831177367224352),(1701,1974499),(1702,76170628652458287555674268),(1704,1625855543258439686),(1713,990912328102027403),(1716,10604142622),(1721,1585388572453380128),(1729,1116971880478531599),(1730,131955691233424),(1731,80273610948694),(1735,941344690761965702),(1738,968376734893326470),(1742,1288055334098952214),(1744,626468994619191868047584755868),(1746,12482961466),(1747,14362820666),(1752,14429503571),(1753,37783101309056312685330464),(1757,986376289995858059),(1758,788217906391654539),(1761,1139543211641249949),(1765,124806650757288),(1772,37783101309056310537617437),(1781,16644292638),(1788,279805582075924179012030816273),(1789,846779546028318867),(1791,16107069552),(1792,80273610948723),(1793,14630674522),(1797,12483190842),(1798,12765709907790813421594),(1800,1008926170479853643),(1801,1504258905759604750),(1802,15704416362),(1805,1974318),(1807,1116972981198831731),(1808,1008905284121591904),(1809,1080969473349263407),(1810,136354475171936),(1814,98967590600806),(1817,1504242962169978911),(1819,1008893184392421391),(1820,11806425149670160719904),(1821,1621361843598065703),(1830,27808651491857247890653210),(1834,309519165923789298674753200160),(1837,96723363809133160428855328),(1843,4169401060404110942240),(1853,106390084321065885076029457),(1855,1445740694684819470),(1857,11585037196439035723823),(1858,12765583798204147130397),(1862,15033376864),(1864,16644833376),(1873,16644571200),(1875,1085491220019667089),(1876,235299850813472),(1881,9664389136),(1882,16913186940),(1883,2398346963154150572046),(1884,4169401060404111048736),(1889,16644177936),(1890,1292568831142920221),(1891,76472675437228434505547921),(1894,136349106462736),(1897,80273610948695),(1898,1597527),(1899,37782510941182860168790047),(1902,37783396411922195417628704),(1912,71637008782007446792429600),(1916,117660630065216),(1917,136353804714048),(1924,10551803340134145040398),(1928,1771099123350495289370),(1934,15705227370),(1936,837756396002205711),(1939,14362476560),(1941,136355549724784),(1944,9150593985088197378200),(1946,14362574876),(1948,12885844032),(1951,309519165923789306921090285597),(1954,9298239962829606887517),(1955,16644784218),(1957,14631485530),(1959,16912449657),(1963,32342160285446053338234894),(1967,16913465468),(1970,16108044335),(1972,11946475567),(1973,16644964464),(1974,968361891486384273),(1978,87971601817739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2692098c1311015 0xc2c2638aa50452 0x196a11cc25905ca 0x202a1b5c4791502) (w 0xe7c06b87190f92 0x2cfc7b5436b86d6 0xdac00083d71346 0x131c2fe8867098e)) (q (w 0xfd4416439f90ce 0x22b40b4845d0356 0x57c7b54169920e 0xdac47c82390996) (w 0x2d341cf8169120e 0x5a619580d282bf 0xc3211cc30306cd 0xf04681436782fe))) (q (q (w 0xe7e5a683a086d7 0x21c21d0cb4d09c9 0xcac45b43a787c2 0xf060e78c5c8657) (w 0x5a21f0cb4d12ad 0x135420f41698bca 0x55e0da8156883f 0x43c1a780831d65)) (q (w 0x333c0698f351b4a 0x6d60698003197e 0x24b222ec4790a31 0xdc21444d58cc6) (w 0x1f1c3fe89dd0853 0x343c0d485ed0266 0x2b4c1e284eb121a 0x11e442b86c10eea)))) (q (q (q (w 0x1fac419819711b2 0xb1418f44e58342 0x22cc01b80770162 0x343c0d481ab0f8e) (w 0xb164198197121a 0xb1418fc4eb156d 0x23644ee85df0786 0x6843f5827d032e)) (q (w 0x5f41918376858b 0x22cc03b800101ca 0x343c0d481ab0f8e 0x130c1e184eb121a) (w 0xb140bec47d15a6 0x9f4419819711b2 0xb1627281a10fd6 0x20cc0cb88d902f9))) (q (q (w 0x5f60d087eb04fa 0x24340d58b4d1165 0x5f44ee8c8d09d6 0x6843f584e5058a) (w 0xc7c3f5417d9066 0x250213ec1970342 0x1fac193817d0cba 0x24340d581a51166)) (q (w 0x27720d2c83304fa 0x3a406a83c307aa 0x28d44ee40d591b2 0x124408383c30052) (w 0x343c26384c301aa 0x23640d283c5032e 0x35405081e481ab 0x2860d2819711b2))))) (q (q (q (q (w 0xadc0d5886d1219 0xf1441980a11166 0x23640d281a10fd6 0x81c24384c08143) (w 0x200c2a783f107ca 0x24340ef81e50a82 0x69c0d4880f1166 0xf1405087c70336)) (q (w 0x5f40d281a10fd6 0x286419819711b2 0x5fc0b486630001 0xad463686a681ab) (w 0x1d6c5e6871f0e22 0x344c290859f0796 0x6f42258c8310ca 0x15a424a890d0996))) (q (q (w 0x217c49086071276 0x1d54496865f1282 0xee420a826511fe 0x28c23484790c56) (w 0xc6c37986290fd6 0x197c4a084e3063a 0x22cc16f8733125a 0x226446c8b4d19ea)) (q (w 0x98c41e40a38c12 0x1a9430a417d8eaa 0x1d7c430419b9a0e 0xc7418783190eda) (w 0x68c00187eb0262 0x2d3445982e502fe 0x69632581848343 0x110c0e881991219)))) (q (q (q (w 0x28320ccc0b50162 0x6643e382ab010e 0x196c11682350442 0x4ec4ee883f0c12) (w 0x22cc172802119c6 0x666098880b169a 0x27040cc81a51065 0xe4c384870f129a)) (q (w 0x202c1a482770212 0x2d3445982530f9e 0x18b4384419980fa 0x8b45a688b30726) (w 0x8641b884990212 0x6a61a48b4d05ca 0x6a47af82ff1531 0x196c110863e8353))) (q (q (w 0x8b40d487a3047e 0x6a65a688b305ca 0x327447f875508fd 0x196c476822b0c82) (w 0x2ed438480f313a2 0x202c1a481090726 0x1fac12681990682 0xc4418e831b10c2)) (q (w 0x2d3445982e51ebe 0x19dc26341a98352 0x17f43cb837903bf 0x4fc09d89dd0e66) (w 0x6640d488330c1e 0x3d7c18d831110c2 0x6660d4883307ce 0x20fc3f58bbf1219)))))) (q (q (q (q (q (w 0x203c4ee81af036e 0x183c096813f0276 0x22cc0cc81a11066 0x199c4764199969a) (w 0x4fc095821c8343 0x26604c81928353 0x14342348c9d0341 0x65c3aa8b570e8e)) (q (w 0x42400286090132 0x6a4459814111fe 0x96a04cc92d169a 0x153459f41cd839a) (w 0x35432f81691282 0x35641988d9125a 0x20cc0d381991132 0x6820f2cb4d1166))) (q (q (w 0x236406a82b70776 0x20cc4968899169a 0x3560f287c70332 0x203c10e8a9b05dd) (w 0x68645982ab1132 0x6840e383a713d5 0x8741ce41a191b2 0x3a9c2ad851f101e)) (q (w 0x2c8c06a81a10f8e 0x181449a8607045a 0x66444c8b4d125a 0x7b434340d591fe) (w 0x6ac45941a186ae 0xb543f641ab9066 0x7b6225828a83cb 0x86638986671b0d)))) (q (q (q (w 0x96e29289cd1311 0x197c4de8ae311a9 0x99638983ad0cce 0x15620a7c14f14d9) (w 0x188213ec9e90a96 0xd8a15bc3810c7a 0x176403c87050406 0x80e07885250a46)) (q (w 0xf4c1fe86d91081 0x1d3c507843f087a 0xe4c15882030ade 0x26240c380f1072e) (w 0x135c38886d5023a 0x67e225819f09b6 0xac42c785e71639 0x6144a68991056a))) (q (q (w 0x1b5c29285050ec6 0x10f469480530ade 0x67c397875b0f06 0x67e22584db09ae) (w 0x1e0c69385e70c25 0x60a101c95d0e5e 0x163c08c86150d96 0x80410281b30d46)) (q (w 0x1b643b183d30406 0x148c15f85d90dae 0x112c26d84d70a4a 0x4660cf808b0112) (w 0x8062b789d30485 0x34607080d10d9d 0xd7c105826b1369 0x27cc4a6870918c2))))) (q (q (q (q (w 0x10fa070c1870d9a 0x21fa101c41b038a 0x1afa102c8a1023e 0x2564045820b8d3a) (w 0x2aa121c11d1312 0x197413c40ab806e 0xc7413c426b89e2 0xbbe6a5876c858b)) (q (w 0xbe618182f90c5d 0x130a17fc9a31005 0xea076c0ed102a 0x10243bc403b89de) (w 0x11e459d83c4863f 0x13ac00c43238eea 0x1d3c435856a864f 0xe34284865f13a2))) (q (q (w 0x52c746846916ea 0x323464d84cb09e2 0x1acc0cb818f0212 0x52e5a680930d8a) (w 0x18ac239836b0501 0xcfc64681010012 0x52c18c830b1936 0xc9c36286b307ea)) (q (w 0x940498007169a 0xc3c0cb818f0056 0x131c41c84c8804b 0x65c01281928203) (w 0x4b4067805c804b 0x2ef40c9818f03ea 0x940038b4d032e 0x22ac22786ee819f)))) (q (q (q (w 0x21fc3d788ad1142 0x1efa0a5ce2300fe 0x6e43d687b70536 0x16641168e230296) (w 0x403f809b0362 0x65c5de819303ea 0x33c012800b169a 0xa0638d818e8297)) (q (w 0x161214dc4c50af6 0xb40fa829b09d2 0x945a681970126 0x1ebc0d687f48537) (w 0xa6c0c941ad933e 0x65c5de429b832e 0x1a345498386864f 0x18ac5cc84e917ae))) (q (q (w 0x63c6468c9b05be 0x10bc6c28193021a 0x108c3fe80cf085a 0x268c0cb859908ce) (w 0xc9c0fa800b06b6 0x33e14d8b4d004a 0x52c09381b91d85 0x63c0008109167e)) (q (w 0x33c14d81b10326 0x9419381f519ca 0x193a093c197169a 0xb0427484e10e66) (w 0x1544093877508f2 0xc9c0fa8ce5019e 0x2d340cb80250536 0xd7424140258016))))))) (q (q (q (q (q (q (w 0x1dd400584eb094e 0x33e0128b4d0006 0x7844c784290789 0x2d340cb87fd019e) (w 0x215c3ba80250016 0x17b427781e0819f 0xc3ba80cf0fbe 0x33e012800b169a)) (q (w 0x78449185df0bd9 0x49e012800b169a 0x65c09380710afd 0xd7425341278016) (w 0x4840a5c4830016 0x65c093858109d6 0x33a093c025169a 0x9409381e104d6))) (q (q (w 0x9dc00440cf969a 0x9ae05d8179046e 0xf0c00483d5149d 0x1d6005807700ea) (w 0x1d414dcc8d0165 0x33c055810701d2 0x784491898f006e 0x945a68197024e)) (q (w 0x49e0cb8a2a819f 0x263c2c085df1005 0x2c5a68197024e 0xe414d4127804a) (w 0x78424185811006 0x2c5a68197024e 0x1d2c4014039804a 0x2d340cb81e10b02)))) (q (q (q (w 0xea093c0250016 0x2c2c0880302de 0x41c07480748077 0xec4c780370156) (w 0x2d340cb8039024e 0xdc0764039804a 0x65c01c81210036 0xe60128007169a)) (q (w 0x2201dc5b11205 0x2ec45782cd061e 0xf1403b8197006e 0x13ac4c789230016) (w 0x1d65a680250072 0x1441f815304d5 0x25405d8215000e 0x248c03b81970166))) (q (q (w 0x190c1df8075131e 0x2cc06780071936 0xf1403b8197006e 0x2d344c789230016) (w 0x1d6012803909d6 0x4840f0814b0071 0xe60128b4d00ea 0x6c27588030af5)) (q (w 0x2d340cb8483131e 0xe41f880250016 0x194427084c680eb 0xa403a803703c2) (w 0xe4012800b169a 0x130c2c28472806f 0x120c27c865109c2 0x2c5a681970242))))) (q (q (q (q (w 0x270a01cc039004a 0x15ec2a0880306d6 0x41c005800701d2 0xdc0cb803909d6) (w 0x65c01c84eb01da 0xb1201bc037000e 0xe601d81e10cbe 0x9401b8075969a)) (q (w 0x13c432f8278804b 0x4cc28b40378076 0x358c0df409588f6 0x2d344918025012a) (w 0x2f4331803a812b 0x248c01281bf026e 0x1242055c095169a 0x5407285ed078a))) (q (q (w 0x78404a85490156 0x2565a6898f1246 0x11ec09981110141 0x2865a68923001a) (w 0x2c2055c1ab1219 0xf0c007803f046e 0x102407380e91d8e 0x1bc031813700be)) (q (w 0x28405581bf0a96 0x248c0f08025032e 0x2541d58b4d131e 0x5e4073886880c7) (w 0x12fa050c06f03aa 0x2c41f280a10a1e 0xf141e1803f0166 0x1bc02f84090a8a)))) (q (q (q (w 0x263c49181e1032e 0x2ae33e83ab169a 0x15242f6803f0ec1 0x5dc17d8716817b) (w 0x39423d80dd017a 0x940cb80ab037e 0x2d344c7892303c2 0x6fa055c67d0756)) (q (w 0x18c05581370266 0x945a68923012a 0x27c275817080c7 0x1c1c0d381a3002e) (w 0x2560128b4d1076 0x18c2a081971109 0x2ac1dd84828157 0x18c5a680950022))) (q (q (w 0x6c008819c812b 0x1c1a055cb4d0242 0x2d3404a80ab07de 0x48204ac063004a) (w 0x2ae23d8b4d1192 0xeec2bd84eb0905 0x25400a80ab0a82 0x18e5a6819700c6)) (q (w 0x18c012873d0f15 0x16a40db880c80c7 0x36426184f10cba 0x2d3422a806302a2) (w 0x256031815107e6 0x130c2788e2507e5 0x18c0a880d9012a 0x65c0c78b4d08aa)))))) (q (q (q (q (q (w 0x23e0478192812b 0x65c5a686c5012a 0x282456983c2812b 0x2f615380948157) (w 0x2d34012881b0c65 0x25405e81971eea 0x2f617f857a812b 0x6b40d840cf894e)) (q (w 0x1eb40dc887e81bb 0x3a60cb884a81cf 0x174c7ba89df1075 0x154c695858109d6) (w 0x3b60128b4d032e 0x2a3206ecb4d01b9 0x23245df818f00b6 0x41e0cb80dd81ba))) (q (q (w 0x282408380ed01d1 0x2efc020801881d3 0x6e404f84eb1492 0x20ec00b8211041a) (w 0x34ac5048025169a 0x3a40cb8f75032e 0x254031819701ba 0x130c23a8f6c8033)) (q (w 0x13ac52581970ca2 0x414088c88083 0x65c27580410b02 0x3760cb857e8083) (w 0x3a60cb80010af9 0x126a076c1970af9 0x3b43ef85a9035e 0x387c2748b4d002a)))) (q (q (q (w 0x9406e84e901d2 0x862020c0410362 0x292c01286511466 0x129c00a8f6c81bb) (w 0x65c020845901ba 0x10600c809500c6 0x1040cb800d1ed9 0xeec09040198032)) (q (w 0x25600883ba8083 0x361a056c019015a 0x12bc32884a71466 0x292a06ec459004a) (w 0x2d3406e84a309d6 0x363a056c019015a 0x940cb820703b2 0x69c41d40dd89d6))) (q (q (w 0x2f200bc707002e 0x5c00884eb032e 0x120c00d802501ba 0x2b65a68019015a) (w 0x3a61c18381001d 0x3b61f2802507ad 0x782083c0d9090d 0x640568b4d006e)) (q (w 0x120a01bc0ed098e 0x1060f084a30082 0x5d2056cb4d0032 0x2d340ed40b98172) (w 0x13ac2c040ed8032 0x2b42c2800101da 0x2b601b8063032e 0xee401f87610299))))) (q (q (q (q (w 0x248c0128001016e 0x14ec0f084f1131e 0x53201fcb4d032e 0x124415d40b7804a) (w 0x2dc0728a35193a 0x13c44c78923004a 0x65c29d8b4d03c2 0x18c00c8037015a)) (q (w 0x2cc39f80a0816f 0x131c1eb83eb0176 0x8ec1f981bf00de 0x18c012803f016e) (w 0x784278898f1246 0x640cb80370a76 0x29200cc0ad169a 0x84201bc4eb1496))) (q (q (w 0xdc3b0803f9496 0x13ac012819700ee 0x5cc01f403780ea 0x940cb836d006e) (w 0x10e403a84eb0032 0x19442bf4037969a 0x12bc1508197146a 0x19743b6403f89d6)) (q (w 0x7f41f784f919be 0xfc107870703fe 0x65c25782a107ba 0x1d42758025169a) (w 0xfc1064037806e 0x9425780370542 0x15fa01bc07509d6 0xdc00d801701ba)))) (q (q (q (w 0x945a6819709d6 0x5e5a6804100ea 0x4427087df0171 0x1284328403780de) (w 0xdaa01fc58102ea 0xfe01f85410a9e 0xfc46784f90521 0x3409a806f006e)) (q (w 0x442418019032e 0x2d3407c8121002e 0x16a43e1404180ea 0x16040ba8651095a) (w 0x13e401b803f0082 0x484241813500de 0x1d400c819701f2 0x2d3400b800d0022))) (q (q (w 0x1d404a8016806f 0xfe5a6881906ce 0x6c27580bd0afd 0x1d401b809f007e) (w 0x2d340cb80170022 0x2adc067830c8037 0x65c21d84eb0afe 0x5c0088075169a)) (q (w 0x18e400c40178036 0x28b200dc017032e 0x6401281970dbe 0x195200bc01b002e) (w 0x132c5fe40198be2 0x964468c6e8037 0x11aa01bc24d0459 0x2d3465f403f828e)))))))) (q (q (q (q (q (q (q (w 0x18e6028d468083 0x20610b83710101 0x1c6204ac96311dd 0x199c01d409f81ae) (w 0x28620e88a08077 0x29614786490519 0x20f2056c01104c9 0x383444840b3878e)) (q (w 0x270414340b79112 0x2ed422d871e8173 0x148429184d91322 0x25646078afd129a) (w 0x1cac17b40bb823e 0x2fc43b89470696 0x90c38f83c7018e 0x137426c84c7179a))) (q (q (w 0x2ec265866f0cda 0x112c11285230a42 0x274432984c88177 0x344c432874f078e) (w 0x14c42b740bb8176 0x17643c640bd888a 0x33e03c878c817f 0xae41d281571d51)) (q (w 0xd4404140d7810a 0x39646f893281bb 0x4dc28c831f0769 0x44620b878c81db) (w 0x159c20b86f901c1 0x3c22070c4b5099a 0x112c40481279d8a 0x1eca099c08d0516)))) (q (q (q (w 0x39444b413584fa 0x52e293884e81cb 0x23143de81dd0121 0x54e43983928123) (w 0x2aec27f41578bb6 0xf741dd81dd0ca2 0x47c7a3416f8aaa 0x261a0bac4bd02e7)) (q (w 0x2504406854b08ba 0x28ea0bbc10f0212 0x197c23c892d0b1a 0x12f40bb8109130a) (w 0x5d62c2817f02ea 0x299c07285a518fd 0x1d9c37686051812 0x24ac20e86cd0da2))) (q (q (w 0x396303822d11fa 0x5de156808d0335 0x182402441799272 0x112c0bc81a3845a) (w 0x5e649c892b02fe 0x1c241dd85b31c71 0x10746fc894d0f8a 0x24e449588d5055a)) (q (w 0x5fc0bc890b0346 0x16144c380e511fa 0x1a447a40e5897a 0x8b4302865f1812) (w 0xf743de41798c0e 0x5e20d1c9030fc2 0x25ec7b541798b0a 0x6944a68709122a))))) (q (q (q (q (w 0x20f423489be834b 0x344a0d3c40105d6 0x20141dd890307c2 0x11a421982d50216) (w 0x275c50a874f0e76 0x6ae46286cd129a 0x2ee20084af0175 0x1ac39d80e308dd)) (q (w 0x1ad412286c90e8e 0x1a7c13d8b57082a 0x20142d984a70e6a 0x19442bc888101de) (w 0x2ec48181a302de 0x22404581ab0306 0x10045cd87bd034e 0x243c42688c511ea))) (q (q (w 0x12bc32f8f6b1812 0x5e439986790002 0x3940bc81a50b0a 0x1ae4c38175097a) (w 0x2ee23786a30e69 0x1ae072806b1e9d 0x1ccc604818b06c9 0x61436689d70c0a)) (q (w 0x181c1168987011a 0x299c1568f1081c7 0x3960bf8049045a 0x1ff41fd80b30991) (w 0x275c08588050a96 0xb5423c81850d9a 0x3cc2059c73306ca 0x152c04886930646)))) (q (q (q (w 0x42c19888050692 0xd9416a867908f2 0x344c48140918e66 0x2ac265814916ba) (w 0x27043608775193a 0x2143de80910dfe 0x19e4072865f0166 0x5fc09a81a50e66)) (q (w 0x261c23c80e31ed6 0x5d42c284bd1ebe 0x132c3ba406b80d6 0x102a059cd130123) (w 0x23f403583511766 0x47c4cb40e3912e 0x3b7474640e5897a 0x253c71c40ef86a2))) (q (q (w 0x2347b581850217 0x12f41a88605122a 0x38e03580e301ca 0x12411685750839) (w 0x2012024c17f11fa 0xfe457587bd0776 0x8b43038f6b0bba 0x23141a8840100d2)) (q (w 0x23d4077865f11ea 0x5cc60480490cbe 0x1614071806b097a 0x4243604049930e) (w 0x38e0248585130e 0xd2072c3511769 0x1ccc3fe860907f6 0x1ec0a485ed078e)))))) (q (q (q (q (q (w 0x1b0464e8ad30992 0x11e40bf81350cfa 0xd941608732806b 0x1ee4eb833105aa) (w 0x16140718035130d 0x61201ac04900d6 0xd475140499d8a 0x1ae00b8986806b)) (q (w 0x2340be4035806a 0x11b416c80d081c7 0x1e434c888110ee 0x46429182bf0e3e) (w 0x135c044808b0402 0x2a9a068c4db033e 0x386a077c56f1372 0x189443a4119811a))) (q (q (w 0x4d650a87670e76 0x1dbc09a86cd05e1 0x243c4ec85210dba 0x112430686631c2a) (w 0x46441a4135888a 0x4d408f8e150802 0x4d633e86051c16 0x13541a881190bd1)) (q (w 0x155a08cc1351c16 0x147c11d877d0e66 0x191c0698da5096e 0x5aa09ac631045e) (w 0x327464d84c90052 0x3ac03b846902f6 0x132c27885971906 0x3d5c08483f303ae)))) (q (q (q (w 0x181c1168f21062a 0xc4444880cd0802 0x110c22687ad0c0a 0x444c85251106) (w 0x5fc09a81e309c6 0x6141e8802481d7 0x5fc79084df12ba 0x386c36a88371116)) (q (w 0x1d3c3888a0f18c2 0x223c075856f0eb6 0x9609a88990a4a 0x38c20e85a30b69) (w 0x24d4303822d1646 0x38e09a8605125a 0x181c116808d059d 0xd408c802501c6))) (q (q (w 0x3d2a071ce03004b 0x384a075c8bb0c8e 0x2344ae8a0d0e5e 0x82c44d80ce8233) (w 0x2974063811b0446 0x25344b48d9d030a 0x2f461b89af0e12 0x2341248ba30eb6)) (q (w 0x23d42578607045a 0x23fc1a888f11086 0x181447b888701d6 0x78c012803501c6) (w 0x5fc01280e301d6 0xf641eb4025806a 0x1e4063c4c71182 0x25343088dfe819f))))) (q (q (q (q (w 0x382c48a80e3883a 0x27446d8873a81d7 0x132c06880c6826b 0x148c09a874f1a26) (w 0x112c20082250a42 0x37fc70a890f109a 0x47c25786690cc6 0x31e19680351c16)) (q (w 0x382c06380e30459 0x380c3f7802501d6 0x346628874e818f 0x5fc79082ad0335) (w 0x1e2448a80e39126 0x165c11d40eb911e 0x233449d80198032 0x2344a682cf0c22))) (q (q (w 0x4304822d083a 0x5ae76b8eb48293 0x8b4265809d1985 0x5ac31886090476) (w 0x52406984b70a3e 0x31c012803501d6 0x3ae18d875c813b 0x117c2b7859d0279)) (q (w 0x407588990a4a 0x1e24448866701a6 0x1ccc188888f1126 0x11a43958c3c827b) (w 0x33c4ac821b0da2 0x4d43a78d130996 0x28c42f8921095e 0x148429180890116)))) (q (q (q (w 0x24ec2258225106a 0x33e08f89350eaa 0x3ae40bf89530479 0x3ac06783510a4a) (w 0x4f439983110cd2 0x1a449240cf8002 0x1cac052841b0b4e 0x107404686d10dda)) (q (w 0x1a609e80cf045a 0x5ac052c5570475 0x1a406984b70a3e 0xd404e8733027a) (w 0x2452034c0c7004a 0x23d40e288f902ee 0x33e2ba8186813b 0x21045888ba30f05))) (q (q (w 0xf8c4604135917a 0x33c068877701e2 0x80c02884cb141e 0x146257808b07a2) (w 0x344c03c831d0fb5 0x2d5c0c289c10112 0x14409a80e51766 0x3bc2ee85310a5a)) (q (w 0x407588ff06a2 0x71447c88870cd2 0x23dc47a884311e2 0xd404e87330622) (w 0x9406380691e96 0x15d40608914804b 0x34c0008019121a 0xd40bf86630cce))))))) (q (q (q (q (q (q (w 0x9448188bf1112 0x8b42ba80c080a3 0x5fc323890d0c0e 0xd41cd88bf1112) (w 0x32405d40699206 0x4743a3808b0e76 0xc142ba8b571312 0x24341a8879b0a52)) (q (w 0x4257884701d6 0x241c1cd831111de 0x1ccc4828cdd00d2 0x2224481809500a2) (w 0x1952012c035004a 0x28ec02440518bd6 0x198c024c17f100a 0xedc42e40698a96))) (q (q (w 0x38b203cc3491446 0x25615b88950636 0x201451d8adf1e11 0x1e461887bd012a) (w 0x924331808d02fe 0x181c11686051c2a 0x288c61887bc80f3 0x38b42fc8dc308c2)) (q (w 0x1e42db831b0622 0x8b43318e150492 0x382c03486070c0a 0xd4303822d011a) (w 0x1e62388b7280d3 0x2d204ac4ed049d 0x211437586e1046a 0x1ef414f83c300ee)))) (q (q (q (w 0xd440248c3114be 0x198c70a892d0492 0x25403c86050cfe 0xd4303822d011a) (w 0x1a601280691c16 0x1de48781111259 0x122034c0690fdd 0x13b4076409d8a96)) (q (w 0x112c58b804901a2 0x1c2421340bb813a 0x3b409388048183 0xbdc0fb40c7813a) (w 0xd2415a82b10c4e 0x171439580f101f6 0x33641d8817b1842 0x14e41fd80590842))) (q (q (w 0x43c08b8a3b0a36 0x243c281817f0212 0x124c023844b0cc6 0x14e416b8876808f) (w 0x10644eb89910e3e 0x61441a86cd129a 0x18dc6898493008e 0xf64276885901a2)) (q (w 0x27405d80c70772 0x11c418e87e114d2 0x140c33e83110516 0x37fc225884d121e) (w 0xcb438986091c2a 0x13b406840478cc6 0x112c28f85ed162e 0x21dc31d815280b3))))) (q (q (q (q (w 0x2ee07683d91172 0x1244d380591b66 0x11c49683510bba 0x37fc225884d121e) (w 0xcb438986091c2a 0x300a023c67f0cc6 0x147c2a58b171446 0x19468580e88093)) (q (w 0x4dc037851b02f6 0x10c2388a6903d6 0xb0c00787a9063a 0x18246ff83110092) (w 0xc6c331832d0e26 0x201428f80ba801f 0x177479f8db3134e 0x1ef4007892d06a2))) (q (q (w 0x3854023807f010a 0x5fc19687130c12 0x9433f8e0b006a 0x112c331884d121e) (w 0x1012007c0691bfe 0x1c9458b811b0832 0x1d6c0c2898d19b2 0x25344b48a0f004e)) (q (w 0x234156899112ba 0x37fc426800f045a 0x1a470585030cc6 0x3e3cc87ef004a) (w 0x1bca021c74d0ce5 0x11e430480478e66 0x223c33380d300b3 0x19dc3ba4065806a)))) (q (q (q (w 0x1be39980698f02 0x9400780590069 0x13f411b803c80b3 0x21643ae8435085a) (w 0x12434687330476 0x181c31883110c12 0x18dc0848700807b 0x10cc30c851905aa)) (q (w 0x1d1420b83bc8093 0x22c08b81811136 0x1c0c5ab40898112 0x11a40448bb5096a) (w 0x147c29685310092 0x1ccc49285dd1b66 0xf475a83510c12 0x1a8403f80850f7a))) (q (q (w 0x199c225890f109a 0x19402c80d31986 0xd4012800f0c0e 0x224c302806e807b) (w 0x223c1cd847903da 0x166c2614059811a 0xd44591406588f2 0x10cc16a8331066a)) (q (w 0x11e403286050e66 0x1ff41fd8e3280df 0x18a42648549078e 0x4cc09b809f0113) (w 0x1b444eb872b00de 0x1b0408481850d9a 0x23423c84e303da 0xe04075406f80b2)))))) (q (q (q (q (q (w 0x27434887330742 0x382045c6310c0a 0x18dc52f8bff054a 0x352c49286190492) (w 0x2134487851f0c0a 0x2ed204ec3510cce 0xfec084883d0972 0x111404e85150a32)) (q (w 0xd4404686a10892 0xf3c07a84ba813b 0x1ce43ad80771136 0x297c15280e11746) (w 0x243c30289250492 0x1a842248445109a 0x3adc1a88667011a 0x3ad41a8809d08d2))) (q (q (w 0x1a842258cc30116 0x34c02c808d0cce 0xd44299405980de 0x18dc084851f0492) (w 0x27c302872113ba 0x29b44f4827d03da 0x4400a8883045e 0x23402c800b075a)) (q (w 0xd40bf803d045a 0x3374007c025001e 0x22fc032839a807b 0x924302890480b3) (w 0x61436689d70666 0x5fc71b86c10212 0x8b402c890d06a2 0x9401e89030c0e)))) (q (q (q (w 0xe6c0078889006a 0x54a02cc00f1206 0x1ccc02287810c6e 0x19448683510c12) (w 0x38e2037c889117e 0x8b471b86c11cfe 0x194486835100de 0x241c45f888902fe)) (q (w 0xf448180590736 0x3e0128035001e 0x962b88d470389 0xf62be8abb08cd) (w 0x22ec3fc85410a2d 0xeb4084811f021e 0x39ec49640598756 0x1e1c10488b480df))) (q (q (w 0xabc0438ac080ef 0x29ac231408b8962 0x2761d3887104de 0x8b204fc2270459) (w 0x26c11640bb8456 0x31e142825e8137 0x8b204bc0970459 0x1d3411640c9852e)) (q (w 0x34614286bc819f 0x8b2070c2850dd5 0xf0411640e599f2 0x3b6686822c81d3) (w 0x8b2077c9950459 0xa145b040f59bf6 0x43e14282a881f7 0xe22088c285092d))))) (q (q (q (q (w 0x28141164117850a 0x47614285c68237 0x8b2093ca070459 0xa1452c413387be) (w 0x436142810c826b 0xbca018c2850061 0x964116413d850a 0x54e142848c8293)) (q (w 0x8b20b5c6610459 0x103c11641738c46 0x5de142879282eb 0x8b20bccdbd0459) (w 0x34d4116417b8bc6 0x5fe2c8822c82fb 0x8b20c0c2850b25 0x172c116418384ae))) (q (q (w 0x62e161822c830f 0x8b20cfc1cf0459 0x20411641a586b2 0x69e15e822c8103) (w 0x4a20d5c1e70459 0x70c1164129850a 0x26604c822c8363 0x8b2051c0a30459)) (q (w 0x10c11641b799ca 0x6fe196822c8087 0x1c4a00fc017003d 0x70e6dd8ce71a02) (w 0x16620e2c0870335 0x19400041cf8002 0x77427c40198032 0x15ec1f6846483ab)))) (q (q (q (w 0xbd20ecc4e90a76 0x1e41e141db916a 0x14203cc597049e 0x8cc42a40518862) (w 0x70e0e481c283cf 0x176c4e08d730ca9 0x72671c84810e1e 0xd243f28ef10f49)) (q (w 0x4bc0d841c98392 0x208c0e4882c8363 0x1d545cb41eb9032 0x20cc13188330f8e) (w 0x1f1c0dc87ea83ef 0x1a040b3803c83fb 0x39c3e8403d8aaa 0x59e032864681cf))) (q (q (w 0x272100c1c7074d 0x369400f409d903a 0x1efc0dc87e28407 0x2d3401a8dea8373) (w 0xffc3b88b98840f 0x212455987fe8413 0x340c11d420b83ea 0x3c6b4420d98f6)) (q (w 0x85e5a68f38842b 0x85610b8b4d0429 0x8665a6889d0031 0x96c450847903d9) (w 0x1a8406982191166 0x228c6578cdb006a 0x2d3443f88ad1032 0x2ca0f6c215122a))))))))) (q (q (q (q (q (q (q (q (w 0x271438788211382 0x7ac4198ccf1872 0x208c22582ad040e 0x7b40078817105a) (w 0x7b65a68915042a 0x2d3410285b91141 0x19400080ea8437 0x22743f3866701a6)) (q (w 0xd2111cb4d1152 0x1d4a112cb4d00d2 0x2284292845f0b3e 0x22cc33380d3044a) (w 0x32bc45487330446 0x21fc45688a31156 0x7b45a68035001e 0x8966f58223842a))) (q (q (w 0x333c07587810001 0x89e31880cf0622 0xd4423c87330091 0x36cc28f855d199e) (w 0x89c419876906a2 0x20b4411882b044a 0x2d3411188171032 0x20c2024c21503da)) (q (w 0x3954344883303d6 0x20b4411882b0896 0x12411188171032 0x1265a681ed042a) (w 0x283c1538b4b1321 0x7b61698d270d36 0x1fc0f6801b1909 0x53420080d9032a)))) (q (q (q (w 0x61a00dcc9d11ea 0x223a0c3c67f0e7a 0x15cc3318e150036 0x53406c8195012e) (w 0x85c64e8587030e 0xc0402481bf122a 0x1b840c3814c8037 0x21441808097837e)) (q (w 0x25a00dc0490036 0x12400d830105b6 0x344c51180b88037 0x25a4265812f051a) (w 0x88426381010212 0x1b8401781951322 0xc406880e1111e 0x41205cc2ad0cc6))) (q (q (w 0x38e2082c3cd10b6 0x2d34521821d178e 0x6c05c8216830f 0x257200dc3010092) (w 0x37fa05ccd411c46 0x3a8a00dccdd0036 0xf1c14141ed969a 0x28c68e88ab1cf6)) (q (w 0x1f9445080bb122a 0x58409787af145a 0x6541cf81a502c6 0x2d341f980e50326) (w 0x19448a839082c3 0x58e5a6801b113a 0x11a43a789d11d09 0x2e642448c9d162e))))) (q (q (q (q (w 0x5843fa81631142 0xfcc072819503da 0x2d34657887f0092 0x2d34454839b0036) (w 0xca413080ec81cb 0xb7c07480ed9526 0x26c0be89150f3a 0x26e5a68067000a)) (q (w 0x2454188873301d5 0x11e406786f281d3 0x11a45c1811a82c3 0x58e2578c9d1b0e) (w 0x5f448a8109016d 0x2c5c3a789d102c6 0xfcc44c88870a4a 0x6a45218eb8816f))) (q (q (w 0x2d346c3811b034a 0xd4452b4163895e 0x1e74051810905aa 0x3a405b816302fa) (w 0x3941f981610002 0x28e024801b0136 0x144409940b7930e 0xc7418d875d0a96)) (q (w 0x1ccc2ff80db041a 0x245431883110086 0x3cd40d887bc81b7 0x17742258c23194a) (w 0x199c78e8eb5111e 0x2dc06d80d301ca 0x2d34024801b0146 0x14946d94133922a)))) (q (q (q (w 0x3ad47a5888f06a2 0x245409986671e3a 0x2dc06d80d301ca 0x2d34024801b0146) (w 0x1dd426586948147 0x6541538b98816f 0x24ac0cd807f1b06 0xab405b844b0d12)) (q (w 0x12400d806703da 0x123c689407f8146 0x132c084832b0616 0x1b044598c9d1502) (w 0x140c03284790eea 0x2d3443f84af0526 0x8740f28790816f 0x1ebc1cf87f50a7a))) (q (q (w 0x1d4437886ad0116 0x22cc2928b170eb6 0x228402688ab0432 0x2d3443f88a9016e) (w 0x1fc00d80a30092 0x87428f89e2816f 0x132c097873316d2 0x1dd436086f30156)) (q (w 0xa4c5a6806508f2 0x3d9206dc4e3095e 0x1bc47a40198032 0x21c4ae819b0eb6) (w 0x61c15385730e62 0x2dc15680db0032 0x2d34257829300fe 0x1be051801b0092)))))) (q (q (q (q (q (w 0x104069407f930e 0x12cc391404180de 0x27046898c2f099e 0x283c240870f0bc2) (w 0x27144c883511872 0x3ad4447890f1caa 0xab422581c90cce 0x1bc069807f0082)) (q (w 0x21fa020c0a30036 0x3caa037cb4d009a 0x124020801b0136 0x20244a9840280ff) (w 0xd443fb8573054e 0x23e407484011276 0x22b466181610002 0x6c0248893169a))) (q (q (w 0x10448a892f00fe 0x26e0208f6a80ff 0x29d40148ad516d1 0x327464d80ab053e) (w 0x22b423c80db0992 0x104024807f169a 0xa604d801b09c6 0x22b42b98e231389)) (q (w 0x1fc0208893169a 0x32743a38bec8147 0x65408a8b9916ae 0x28c1538d411012) (w 0xd4442888f90a4a 0x12404d80191276 0x224c00d807f119a 0x1fe5a68041115a)))) (q (q (q (w 0x1fc23c8029008d 0xe62014c09b0036 0xa466140478282 0x10639480298082) (w 0x2bac3ff82a70b5d 0x245448280451c22 0x447780e9121a 0x3a440208161120e)) (q (w 0x1245a688a31112 0x3a42020c01b0052 0x11e45cc40458052 0xb541858f691502) (w 0x35040ca81090662 0x1bec04587b9054e 0xd4461c870912d2 0x222400c8031121a))) (q (q (w 0x240c00d8049117e 0x228c4838041055a 0x34c0228b4d0052 0x6601489030cce) (w 0xf5c1f2821f0c69 0x2b8c22884c708e2 0x16140df831b09d2 0x288c4a9401b8032)) (q (w 0x2cfc28f8555166e 0x11d415d83e50c6a 0x11440a684c708d2 0x22a400c84e915c6) (w 0x20a447a888f169a 0xc6c0df801b0cc6 0x2b643eb401b8b0a 0x13e427d881d00b2))))) (q (q (q (q (w 0x27b2014c1dd02e2 0x23140698029033a 0x6c3f74029911e 0x1060e3815a8037) (w 0x2d5c227872d1855 0x2b8c51187bd01b2 0x13a404b85bb01de 0x2d3433188a90fde)) (q (w 0x37fc00d85850032 0x11629f83a08037 0x6c10381610735 0x25340608f348093) (w 0x223c454802903aa 0xa65a68829006a 0x1f9432a834912a1 0x3294402892d0a82))) (q (q (w 0xae4042844f0b06 0x245449280290f7a 0x22a4447803502c2 0x53c5a680491052) (w 0x330a014c0190036 0x20b401a804982c2 0xa600d8b4d0052 0x16630d80010745)) (q (w 0x1ebc45580850435 0x1c9a03fcb4d1032 0x1eb444882b9010a 0x1cea042c817110e) (w 0x1e9c3db87bf12a6 0x634384409786a2 0xae46528c391056 0x11a403f8085012e)))) (q (q (q (w 0x3ac25581f70986 0x13a4000895b00b2 0x6448a87330622 0x20ba03fc0290036) (w 0x1fc1cd40858cea 0x5641764097840e 0x23e446684e900b2 0x20b449783171986)) (q (w 0x641038915012e 0x5a204bc0290036 0x1fc48a8733010a 0x20a4493888f006a) (w 0x645a68029012e 0xbe407640298036 0x232464d82c10ff6 0x2d3425784790526))) (q (q (w 0xa400d8019130e 0x3bc4bc87bc806b 0x199c75a88a9111e 0x2bc0698f1d008a) (w 0x33c48a8b4d02c2 0x1fc00580ac80ff 0xd402480cf069a 0xd6014801b0032)) (q (w 0x16ec0bc81b71405 0x5440be4049838e 0x1fe25782931406 0xbf4185809f0f55) (w 0x25e5a687e706d2 0x26204dc97904a1 0x32745df809b012e 0x1fc00283950236))))))) (q (q (q (q (q (q (w 0x12448a87331812 0x41f9829301de 0x3a8c7b584bd095e 0x6c00c8b4d130e) (w 0xdaa024c0350052 0x19d41d0808505ce 0x10e48a87330086 0x29ac05889a10539)) (q (w 0x7440ba805700c2 0x1c4a030c39502f6 0x6dc03fca2d0736 0x2160e385bb02f2) (w 0x25e5a68aa30825 0x3ad204cc17d1459 0x3d2c78e8f35052a 0x27444f980970132))) (q (q (w 0xe4c384870b0df6 0x104c10e815102f6 0xa401a80850086 0x12400d8915169a) (w 0x1643d640978032 0x2ddc333832501a6 0x223c44887f31132 0x2665a684131126)) (q (w 0xf5a030c18b00c1 0x459f84c71346 0x26c66140a389d2 0x1840518f1d1d6a) (w 0x2d342098311000a 0xa404280430132 0x6c01a8049122a 0x3bc04d40618032)))) (q (q (q (w 0xfcc4288f1d1d6a 0x104c04c8061012e 0xa45a680850086 0x12400d8915006a) (w 0x54132401b8032 0x6c014c00b0022 0x634308401b8032 0x110c23886510f7a)) (q (w 0xcc2748b3f0986 0x37fc3f788291152 0x645a685850cc6 0x21ec06940358036) (w 0x2d3445480438cce 0x113c0714049840e 0x224c40b888f0f5a 0x199c37a40618036))) (q (q (w 0x1f9418e80d30692 0x7542a08b4d00ca 0x12e46234065840e 0xd4461c85ad0e12) (w 0x19449640978cce 0x1ef42278097199e 0x21ec0698cc30cce 0x7547118cc500c2)) (q (w 0xd40248207169a 0x223a04bc0190036 0x6401a82070086 0xd3c08589ec8087) (w 0x21ec0698f350cce 0x1ec3664099840e 0x20246618cd31e12 0x645a687650376))))) (q (q (q (q (w 0x10c04b80350036 0x2640ce81b480f7 0x81c5a6807b10f6 0x6400d80350092) (w 0x333a021c043012e 0xd4103804310f6 0x28440c40358032 0x1eba021cb4d10fe)) (q (w 0x34c37680590116 0x10c33186670da2 0x645a688ad1152 0x12610380350036) (w 0x25ac156808d0749 0x1ee00d86631bfe 0x184333805901a5 0x81c01a8019111e))) (q (q (w 0x3cc29a40618092 0x199c15681a3069e 0x34c66181691e6a 0x1594053805903aa) (w 0x1ec030801b0032 0x25e01a82070092 0x25ac3de80dd1259 0x4255823b0336)) (q (w 0x1ec030801909d2 0x388c01a82070092 0x6c04b8cc5169a 0x1a441a480828133) (w 0x47c31885550f7a 0x34c7a581690cce 0xd4408c4083840e 0x26411d89271276)))) (q (q (q (w 0x6427480010956 0x81c024807b00c2 0x6c04b8e23006a 0x20c0da4099969a) (w 0x1ec03080970132 0xd400d8019169a 0x33140cd40618092 0xab400080590956)) (q (w 0x20a44168ccf0cc6 0xd4103804900c2 0x64014801b0032 0x1261608f64806b) (w 0x4040a6802f0dc1 0xd2469640618062 0x129c275833114d2 0x280c3848c8d0df6))) (q (q (w 0xb5416f8473072e 0x43464d81090256 0x640e38269031e 0x16144c383f3097a) (w 0x6c7b582ad006a 0x1f1203dcb4d1d46 0x2832041c65f0116 0x305404383311522)) (q (w 0x25a437d80830f7a 0x1ec2d98e390e12 0xfcc02482ad0b92 0x261c7518f6b097a) (w 0x6c00c8b4d0b0a 0x23c3894049806a 0x4447b680d30cce 0xd400d81d1177a)))))) (q (q (q (q (q (w 0x32f4215407b8032 0x22b445480838f5e 0x712047cb4d1c46 0x25e44787ad089e) (w 0x35142bd81c71731 0x1dd426380010146 0x198c33380d309d2 0x18603087ee8133)) (q (w 0x26e27488790af5 0x2a41e483fd00d9 0x1adc2ea843d198e 0x9041238a0f147e) (w 0x30c450687090e1a 0x1b622780871c72 0xd241a8803d1259 0x18404d80d300da))) (q (q (w 0x5540e3804111ea 0x388c04b808f0cd2 0x1ec3de801b169a 0x6401a80490132) (w 0x38ec1188d50807b 0x175466383db0046 0x1c243868a0f147e 0xf45118e39141a)) (q (w 0x23c5a68e230cd2 0x26403d87bd010e 0x6c00c80350092 0x640248099124e) (w 0x6600c8029006a 0x2d341a487e50439 0x12c3ec857a8037 0x1f64133402383a2)))) (q (q (q (w 0x8e01184f309ee 0x2d34450806f1155 0xd603580188053 0x6401ec665003d) (w 0x12e03a80188093 0x12c27c831d0241 0x6401a8197169a 0x2d3418e84828097)) (q (w 0x12e0258019006a 0xdf41cf81bd0415 0xc74183845502aa 0x7d2036c197177a) (w 0x1b65a6806d063a 0x64c02d811102a1 0x13e401180ef031e 0x65c01a804b00da))) (q (q (w 0x26c4456405b8032 0x209c5c4820e80df 0x16ec188831b002e 0x1b402081970092) (w 0x1d600c80350096 0x6e41a885dd0a15 0x19c4014820303fa 0x1cdc22180170e66)) (q (w 0x21471183110636 0x65c18e806f0092 0xd4025806d0082 0xa65a6805b0032) (w 0x266a037cb4d01cd 0xb540fe835114aa 0x64c084810d0246 0x388c4138801031e))))) (q (q (q (q (w 0x124014808500ea 0xc740378b4d002e 0x16c188831b0082 0xd40cb804b00da) (w 0x6b43e940298032 0x16c18e8029133e 0xa600c8b4d006a 0xa400c8ed5003d)) (q (w 0x3a014ce1b0033 0xc74103400f969a 0x1062db86aa806b 0x2cfc36188790aaa) (w 0x20ea024c4e90032 0x12e23c81370112 0x1fd43d086051155 0x1b444eb872b0096))) (q (q (w 0x1b0408481850d9a 0xfcc2718cdb10fe 0x22a433181671166 0xa40078b4d0032) (w 0x135c0ed404b840e 0x15b40d084450892 0x96c4eb89f30e9e 0x1b344a6804d0a4a)) (q (w 0x12c02182051142 0x183433181671166 0x229443f86690032 0xd43e98cdb1146) (w 0x81c014800f1152 0x3c454839b169a 0x14fc020400f969a 0x11c42a186830d86)))) (q (q (q (w 0x13a426184e90032 0x10e30289248083 0x10447a896b05da 0x13a400c8663011a) (w 0x187c3ba80008097 0x6410384e90096 0x1fbc025c00f0052 0x1ef465c8eb480b7)) (q (w 0x16c10381d500ca 0x9b44a68709111e 0x3c33388a90fc2 0x12c06980350052) (w 0x9240214065969a 0x19479a801b0efe 0x16c00c82070066 0x1f844478b4d1152))) (q (q (w 0x34c014800f0cce 0x29200dc0350096 0x78c02884310e66 0x3c025805b0036) (w 0x1f2a007c2070032 0x181400c401b863a 0xb544d5832e8067 0x1ccc41583650492)) (q (w 0x20cc1a880290066 0x64414866302ce 0x3c40c8817040e 0x111403b4033969a) (w 0x2cac4dd84db09ae 0x17041a880630fee 0x135c37b40358c1a 0x32c1a880631376)))))))) (q (q (q (q (q (w 0xdfc1248e831c9a 0x1b944d580351056 0x20cc1a880331042 0x19a4411866302ce) (w 0x20a45a68819102e 0x81c00780290036 0x18dc0ab40338032 0xd440f4867b1026)) (q (w 0x1b0c024835319de 0x187c188809d1066 0xc6c6b481670a9a 0x6c07c803309d2) (w 0x2d3440c88170032 0x3c6678207001e 0x6e05e80be801f 0xea019c03d001d))) (q (q (w 0x7c0198003074e 0x2d34103800f032e 0x954424400f8032 0x6540978060803f) (w 0x3c014812901c2 0x270466a892c8067 0x165c11c8b57184a 0x65426385110996)) (q (w 0x1b84070802f1502 0x288c402890301a2 0x198c03080311152 0xcc00c8b4d0fde) (w 0xce00785850052 0xcc3f7804100c1 0xce01e80290b0a 0xcc09786c1130d)))) (q (q (q (w 0x4240b24035801e 0x11e43608c9d1502 0x3a8c25e89870b66 0xd60198b4d006a) (w 0xc64226804f0fc1 0x95432f80090f7a 0x23f422687148077 0x302401d87c51b06)) (q (w 0x18143268e1b1b86 0x12f45a68ea30032 0xee01989870002 0x197c49684d111e9) (w 0x250463c88fc8083 0x3a8c01d80410f8a 0xa415384bd169a 0xee0078035130e))) (q (q (w 0x10e64e862b1ed1 0x30c402182091d85 0x30243f3824906d2 0x643028e1b1a96) (w 0xec2d989870002 0xd475184bd1d22 0x10e5a68033001e 0x351c06184490915)) (q (w 0x57474280530ade 0x2d5c36487471382 0x250440688fd114e 0x10c5218041123a) (w 0x12f4748803b0b66 0xcc5a680351d46 0x17dc5498da0806b 0x1b1c03884a7094a))))) (q (q (q (w 0x2bc0e687750f02 0xcc3028733169a 0x16fa01dc00f0032 0x1a4c1c28a890426) (w 0x645a687e70bee 0x9444db80288083 0x139c2d9804101aa 0x187c0e38577094e)) (q (w 0x172401d8001039e 0x3a8c25e898707e6 0xd430287331812 0xcc0078019169a) (w 0xd66018cd48003 0x1eb420085250df9 0xee44388911132 0x24343dc8c4d1209))) (w 0x1d54591814a8083 0x21c80f11fe 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352462487584),(1,864778000343646241),(4,98967590600839),(7,13020643486),(9,98967590600851),(11,1761313),(12,1966266),(13,123323420671525002856890393),(14,139103321940141),(15,1008886590141939833),(16,1058448728715944075),(17,9187491979033058730129),(18,106394327545096192712704032),(19,124836680528061379620634655),(20,1523758),(24,14429610031),(25,13020643443),(26,37782510927659966725881885),(27,102815948431406),(28,123158188507169),(29,5111746641951926511167746636898336),(30,942113),(31,1139531114798710923),(32,5111746643763765497897124563902496),(33,41875428490870182422329656850124333103),(34,76473745587111228198846578),(35,120407194738827),(38,7084031659496670978095),(42,986391134141218973),(44,616566683415312990748831522930),(46,7084391984855759577152),(51,136355549069409),(52,1121520566727794802),(53,2031649),(54,136904231346209),(57,1032495794575179479080858001434),(60,623997044324419719272873869427),(62,102815948185714),(63,102264380407942),(64,68613440102104832433602606),(65,58033752512758815773818927),(69,1360149216785457169),(72,120410952581209),(74,9298280541962410467443),(76,1121520014756929639),(79,11342766126),(87,1013430325702025373),(89,106393552768328251789287456),(92,71949333582535699220597544489668960288),(93,11208286254),(99,1053936882281431087),(100,11476983854),(102,8892168412026620747834),(105,14362820694),(106,9298244504369499177074),(107,34155733365215143884202001),(111,16644751475),(117,9335174021863827734642),(122,846779545893888046),(123,1012731670813146649328397598752),(125,1053936882281472047),(126,123707608785053),(127,990912328102273183),(128,981902929555505267),(130,626463856500027098329817145478),(131,981901281160552563),(134,11946549295),(135,102813330718767),(136,87971601735727),(137,1139547610090528882),(139,12550561839),(142,5132029044302060202455005937057839),(146,48362899551845720439398433),(147,102815008645166),(148,87421711704111),(152,102815746990194),(154,8633918497493259206703),(158,87421040590895),(164,131953945608238),(166,981902926065746035),(169,1053962721878499375),(175,1080982120619196528),(179,9335174030109829513330),(181,986391134677852206),(183,76473708689112332649078929),(185,986391133402751022),(187,8633923006041896665135),(191,76471457884563375033040942),(192,7969961792936845852719),(193,7158178967747667476526),(196,75264524615082871973544130),(204,138551015473266),(207,118210050646062),(211,6383339152709354840110),(213,5111721875293159824528658563309614),(217,15089589791725851959306),(224,120410953392282),(225,986375739837390950),(229,871582331471189812184919965788),(233,104580717454792649811165210),(234,1121520015293784209),(235,7969961764346053345294),(236,76171514195257965419954291),(239,136905641091270),(240,1008911880251703329),(243,12081004711),(245,42041886280968199533660768053208809502),(248,1324114368224616454),(249,264949393471234821048244518918),(252,873790146729820294),(253,873792345753075846),(255,124804368777350),(256,9187564039925631541405),(260,981886984019648647),(262,76473745551076383328977010),(263,873793445264703622),(264,873797843311214726),(267,942144),(270,1135012671697158205),(285,1139547609688113266),(311,9187564039927309549728),(313,1139531115805499549),(314,76473745654655874680357037),(324,11142342363015744405542),(332,1139531665628430507),(334,792727004046802990),(337,1139528917520367730),(339,118208171581585),(345,309514329630111447007919161370),(349,8043753310219270684787),(352,8670983144970600857714),(355,8080637777418975797363),(357,1139527816330846322),(360,4169256920475479834655),(368,132503701987442),(370,12550824050),(372,131952939311216),(375,9298276038360434098290),(380,14094344306),(393,1022419930287661190),(400,5111746641950376894593562957013039),(413,9335110971468977643707),(417,4612167953619255418909),(422,124259511984242),(426,13356005721448725102683),(432,96722773211589328304087072),(434,1017933926738837618),(436,76473561092630749182853276),(437,995415378645115026),(439,1139535512979595432),(444,1017933376915988594),(445,1008923974476546137),(447,1053962170175938590),(455,898782251622495135889449558077),(461,14362820711),(464,9335174021863827538034),(466,2398292919958622126094),(468,986391685037809803),(473,72543851193611646823170163),(486,1139532216458084546),(494,1139534413803233425),(500,15637995654),(505,14429610098),(507,175934544551968),(511,87421510361223),(515,1058469622188712090),(520,121510666264714),(527,626472621581239766906922287219),(530,9335173996571838972018),(536,9335174030110500823154),(539,12987070839973862924320),(544,9150593988386933588120),(547,66497856833793073716871316),(552,131957033459880),(553,9298023790046486437952),(554,1008911880117485601),(555,102815008792718),(571,1121520566727778418),(577,864778000075456545),(578,70730241085215083955568755),(580,8043645193034236928064),(588,76169411027718040785748122),(590,1139513521471742109),(595,1013429227600052418),(596,309517351981630532920128282650),(623,1504246260704862239),(625,136903627808882),(634,968376734893260864),(636,9187491965286881665169),(649,1139534414541709485),(654,1139534415481356442),(663,8855446079355061403737),(667,9187564039927376863448),(673,1085491219483205826),(675,103366643507314),(686,9298167939323516395550),(687,98967590600819),(688,118207701655686),(689,8265006121920630620221),(692,9187577558972931694792),(706,2031731),(708,103366643630194),(709,1859699),(714,1121520016837673154),(715,1121515618656944322),(720,9298167922280885215325),(734,623992510225402346361575964719),(740,1013428124329853073),(742,1941731),(743,9150296712870456139806),(759,124259646742642),(762,124259109585010),(765,1117015867454496920),(766,109413957427314),(767,134155586650226),(768,623994626214584615929455706284),(769,1135039063399309484),(773,123705729695897),(775,12550619250),(779,12550561906),(783,72846082657525256781578354),(788,9187446939189165703303),(792,139104933027954),(794,9298280537014675341427),(800,1053962723757801586),(801,981902925864427635),(802,124258908332146),(811,1117027412192166003),(812,1135041810701647987),(813,12550717554),(821,842260551895662620),(825,1139547610090717298),(834,968376734893301874),(839,986407080079966322),(842,4169401058205087686688),(852,102816351092904),(853,9298280537015010918515),(855,37783101309053563839332412),(856,9335115465721481019580),(860,16711516295),(861,1139513521673158810),(865,1121520016703488200),(873,963869287847886963),(877,3186983),(879,102815075917971),(881,1661890389269143584),(883,3350823),(884,356559073843292768503207419936),(886,3481903),(894,3579082722150455705617),(904,3547457),(905,80273610948710),(910,1116972981198831736),(917,3481935),(921,1917155),(928,1135043460707270770),(929,1139547610090455154),(933,118761685852295),(939,128107601912009),(940,1135043460707344498),(948,8855491084563197567006),(949,98967590625448),(950,9298276030114096889970),(952,87421711687815),(953,8080637785666051260531),(957,1873559573903409184),(962,124255217016946),(965,10671570977),(967,1085466478256726161),(970,9334903784441547784225),(971,134155586723954),(974,11946483758),(977,103366643761266),(981,76472896883735608283037810),(984,9334894768996761272455),(986,626472622134709627167352127603),(989,76473708626048742719709299),(998,684627416971264024),(999,1058449279075852402),(1002,871582331471207838678326116464),(1006,1062978718233084019),(1012,136904365744242),(1015,1753203),(1016,1139547611030290645),(1027,1139539910891774066),(1029,102815746965618),(1033,9187564045973415370897),(1047,76473745587107379573063794),(1055,102813934870642),(1058,1085484072456175761),(1065,1058466321505804402),(1066,98967590600871),(1073,1139544861915447469),(1079,990912328974459014),(1085,1121520016971980914),(1086,4169256920475211399182),(1162,1925166),(1169,1008911880251736097),(1190,3383583),(1198,238048629882912),(1202,9150593986187708997784),(1204,3383599),(1213,1441214007527989280),(1219,2031830),(1224,226503757791264),(1233,14430118089),(1237,1418702606461001760),(1248,3514721),(1256,3383643),(1280,120409073901710),(1281,106662426919046),(1290,3416411),(1297,837755299443515453),(1302,118207299010694),(1313,1135030266030686301),(1314,1441187618040840209),(1332,954879131560116373),(1344,118211594215559),(1353,136352328163480),(1366,8458388799046729633384101302468634),(1369,87421711687819),(1393,136904298914002),(1396,1441220604597633053),(1413,29319845736440270149648410),(1417,13577312604388260847663),(1419,1585329197751697440),(1439,1121520017039089872),(1446,193),(1450,972895730435088538),(1472,1080950778497736734),(1483,2951812335760220307473),(1495,1558304301117038674),(1496,1139513522210095258),(1502,87971601719431),(1510,4169432579004432777248),(1525,1360181098931675150),(1529,648596970684858415),(1539,1058466873409495179),(1542,1135043461982617789),(1554,1139544862318362829),(1556,1585386372356243488),(1557,12323397936965664063568),(1560,2398346971401226027025),(1565,1139539913106481325),(1569,37781330205424963308224529),(1584,1441220604597805088),(1585,117269494144196338226946082),(1592,1139531114798727325),(1596,37782510941170765541007377),(1598,1139543211641364653),(1606,118761685377159),(1611,9298023808193931870364),(1623,1080969470195408960),(1624,15638126793),(1632,14362869824),(1634,86871082655759),(1639,14362591262),(1646,15033327712),(1649,986391134678106271),(1662,968389379277136014),(1663,7084391984856363483200),(1665,995415378779332754),(1666,1053962723422060682),(1682,873801144060690566),(1684,1504261105521393678),(1696,968361340858146959),(1701,1974499),(1702,76170628652458287555674268),(1716,10604142622),(1730,131955691233424),(1731,80273610948694),(1738,968376734893326470),(1742,1288055334098952214),(1747,14362820666),(1753,37783101309056312685330464),(1765,124806650757288),(1772,37783101309056310537617437),(1781,16644292638),(1791,16107069552),(1792,80273610948723),(1802,15704416362),(1805,1974318),(1808,1008905284121591904),(1809,1080969473349263407),(1810,136354475171936),(1814,98967590600806),(1837,96723363809133160428855328),(1843,4169401060404110942240),(1857,11585037196439035723823),(1864,16644833376),(1873,16644571200),(1882,16913186940),(1889,16644177936),(1894,136349106462736),(1897,80273610948695),(1916,117660630065216),(1917,136353804714048),(1934,15705227370),(1939,14362476560),(1941,136355549724784),(1946,14362574876),(1948,12885844032),(1954,9298239962829606887517),(1957,14631485530),(1970,16108044335),(1972,11946475567),(1973,16644964464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe6a000c06b0001 0x2d346a588a900d2 0x12601980010032 0xa4024804d1141) (w 0x18145a6887f1156 0x152c075404b8032 0x2acc769404d8fd2 0x310c3de404f8ee2)) (q (w 0xd34027804d1d6a 0x17e4212404d80d2 0x1e3c2db831b0c3a 0x1fa41d08743079a) (w 0xd2028c477108a 0x14475a81c306f6 0x3cd45118c310f7a 0x223c4818249009a))) (q (q (w 0x1a40698f1d0cce 0xcc3028e1b1a96 0x4007806d0032 0xa9c01d40358096) (w 0xd4036860502ce 0xcc00c8001001e 0x19ca026cda71112 0x17bc4174051841a)) (q (w 0x59c31883691a96 0x40198311169a 0x13401440538032 0x59c6a58050809b) (w 0x14600080330032 0x42416a810d0329 0x10044d582b31d06 0xd4461887bf0f6e)))) (q (q (q (w 0x23dc63c87be80b7 0xc8402dc05b0492 0x134025806d0c0a 0xa9c01a812900a2) (w 0x640008029001e 0x6430282a70082 0x134025800100da 0x3c014812900a2)) (q (w 0x13c3de4041806a 0x199c12483511862 0x1040698f1d1d6a 0x403680190c0a) (w 0x4a4028804d0096 0x10601a800f0052 0x15c026c5610169 0x3344228d87032a))) (q (q (w 0x1b401d82091a82 0xd402985bd0622 0x138c25786050082 0x3c18e803307e6) (w 0xee00c80010052 0x65402b878f0099 0x35044228d871ed2 0xec021805b0412)) (q (w 0x12bc27183f3063a 0x16f4188804b00da 0x10401a80530052 0xcc000800f0c0a) (w 0xd0c447403b8032 0x3c7475a8f350cce 0x181401d80d31e96 0xd402080530032))))) (q (q (q (q (w 0x26444740358052 0xee000800f006a 0x12404c86e91e39 0x114034821d0076) (w 0x9bc01181971a96 0xd41008605169a 0x64000800f0052 0xd0c40240238066)) (q (w 0xec04c88f5124a 0xcc014860501aa 0xd4100802300a6 0x600c8001001e) (w 0x2c008801500fd 0x2e16e80018002 0x2007c36d0001 0x974000401184a6))) (q (q (w 0x660a38000802b 0x2011c1450001 0x50c00040298272 0xd609f80008067) (w 0x201dc33d0001 0x4b400040418672 0x11609d80008087 0x2024c3410001)) (q (w 0xdd4000404b868a 0x13e1a38000809b 0x2028c2e50001 0xb8c0004037806e) (w 0x15e19b800080a7 0x202dc3730001 0x1914000406186e2 0x19632d800080c7)))) (q (q (q (w 0x2034cc070001 0x30ec000406d8676 0x1c6089800080df 0x203accff0001) (w 0x1b7c000407798e2 0x1fe3ac800080f7 0x2042c6a90001 0x1e5c00040899b2a)) (q (w 0x25e3d18000811f 0x204ccbb10001 0x3d4000409b8f9e 0x2861638000813b) (w 0x2051c10f0001 0x47400040a5822e 0x2a60938000814f 0x2055c66b0001))) (q (q (w 0xc4c00040ad88ae 0x2d62a380008163 0x205bc4990001 0x202c00040bd826a) (w 0x860108000817f 0x202ac0550001 0x127400040c181fe 0x32e0a480008187)) (q (w 0x2066c5890001 0xb8400040cf82a6 0x34e289800081a3 0x206ac16b0001) (w 0x5cc00040d986de 0x376307800081b7 0x2070c5a10001 0x20fc00040e38c2e)))))) (q (q (q (q (q (w 0x39e2fe800081cb 0x200ec01d0001 0x1e5400040e982ee 0x1f603e800081d7) (w 0x2076c8530001 0xde400040ef98fa 0x3d6342800081e7 0x207cc4f50001)) (q (w 0x5fc00040ff900e 0x43e67180008217 0x2089c3a90001 0x67c00041158306) (w 0x3f607e8000822f 0x202ec05d0001 0x20400041199a4a 0x46e09880008103))) (q (q (w 0x208eca010001 0x6ac000411f84e6 0x48e35d80008243 0x2093c7b10001) (w 0x57c00041298332 0x601f80008257 0x13408f854b0531 0x13602d8126807f)) (q (w 0x16140288365130d 0x1daa08fc9150e66 0x4b618d80370622 0x1e74389412f823e) (w 0x13c06a80230cc6 0x37644964131825e 0x4ce02581230692 0x2ec0d380d70f79)))) (q (q (q (w 0x201409980190232 0x198c70a88a91052 0x2d3448a8131010a 0x4bc18d80550196) (w 0x2ec0d340d7823e 0x35e06b8cdc8263 0x9dc05d80e50539 0x3541c580bb841e)) (q (w 0x1c41a680970fd2 0x4bc02a80d700a2 0x2454399811f0636 0x386c5a68039169a) (w 0x7e00f871c81af 0x41a08fc489162d 0x3032083c4c30fe2 0x45405a811b0216))) (q (q (w 0x17d43ce83f3003e 0x161402880f3011e 0x45606b89150e66 0x4e009805b0139) (w 0x2e5c3de81310299 0x112c20081230212 0x385441488f51c5a 0x4b406589150cc6)) (q (w 0x1fbc18d83110026 0x274431285068027 0x2c5c1c7874f06aa 0x22a420085251b66) (w 0x198c70a88f5125a 0x35c5a680cb0026 0x337470d8115122a 0x2ab43bd4013807a))))) (q (q (q (q (w 0x46c08483491486 0x11a409680bf012e 0x2454399874300c6 0x386c065805101ae) (w 0x1aba04ec1150026 0x83c09080bf01c2 0xfcc3ce8469006e 0x3cc0318e210252)) (q (w 0x1ccc48287e90e86 0x35c04e88ef122a 0x32c028831b169a 0x27608a80131c36) (w 0x3cc3ce80b10101 0x14404e80171246 0x2d3408a831b0026 0x45c4c3401381ae))) (q (q (w 0x1da04ec0130103 0x1843b5403f807e 0x462007c055001e 0x36c096810f0152) (w 0x1ccc3f780f280ef 0x1dc08b80a9922a 0x1ed2009c013013a 0x30342ff409d80ae)) (q (w 0x12202bc0570163 0xaec26140498162 0x127c2b440b19346 0x13a44d184c30162) (w 0x2cfc3ab86aa8163 0x2c627480b10d86 0x276005809d00a1 0x2643b5809f0615)))) (q (q (q (w 0xde01b8915013a 0x14406685f500ad 0xdc48a87330b0a 0xdc2c280be806f) (w 0x7042288634806f 0xc2414e405789d2 0x15c3b9848500be 0x14c042801d04ee)) (q (w 0x2fc18d804b009e 0x74042804e80a7 0x15e05887ee809f 0x4b405f8053009e) (w 0x245400980370636 0x32418540379c36 0xc2a01dc0370076 0x1e14085879d03f2))) (q (q (w 0x1ccc2c280510236 0x13e48a803b006e 0x161402885f50091 0xec48a8733009e) (w 0x157a024c12d0077 0x13e18d801d0622 0x2c401180190e25 0x13c3f786630f3a)) (q (w 0x8e01d80370026 0x3532029c0bb012d 0x13a418e805903d2 0xe2c02980d501e6) (w 0x1d0c2fa811b0f0a 0x2d3401180970fd2 0x4c01b89150e66 0x1fba011c0490076))))))) (q (q (q (q (q (q (w 0x4640d381e903b2 0x1245a680290032 0x74184831d006e 0xec028831b010a) (w 0x7402b80230026 0x4c0118051010a 0x4e70d803b0636 0x1dc05440238102)) (q (w 0x4e00981170046 0x8e20680150fb9 0x180a01bc1f3051d 0x54011804b04fe) (w 0x200cc0690032 0x1fc43148e010636 0xc42c5806d0b2e 0x10443ee40238026))) (q (q (w 0x1ae4008806f0be6 0x53201dc0311c02 0xc4011803b000a 0x1a5448140238026) (w 0x114433d84cb0cc6 0x3ce418d83110cb2 0x37fc0098b4d0046 0x19642b440238b0a)) (q (w 0x380427483110e96 0xc402780b10032 0x1fbc01185850026 0x4a00cc0131eca) (w 0x204c35840239eca 0x38b402d85f904ea 0xaac3de831b0622 0x6410b8663053e)))) (q (q (q (w 0x25a45f5403b8026 0x38b408487090246 0xc6c18883a5072e 0x85c04686630076) (w 0xa9407b403b8026 0x1d3c1cb80498036 0x1c243a78048809f 0x7c4125828e8093)) (q (w 0x14e07886e70366 0x318c36d81f1006d 0x1d6c3888c61054a 0x3c415280530036) (w 0x25340c28d9d018a 0x1244b4808d0092 0x6c0138990806f 0x1f8401b895d0eb6))) (q (q (w 0x243c4968903063a 0x181470a8663109a 0x13a40c4401b842e 0xec00d87ef012a) (w 0x35a42c280190026 0x47c4514019807a 0x19dc02d88628037 0x22408e81070d72)) (q (w 0x1fbc0188d41032a 0x9e00c80131eca 0xfc00a864303f5 0x6540c781ef0186) (w 0x3d9400c813d063a 0x190c0c940158026 0xcc0218a2d03de 0x1fbc18e8015006a))))) (q (q (q (q (w 0x640098027027a 0x6e00d88ac802b 0x1cbc3ad8c291855 0x112c01881950172) (w 0x1fbc6ff88a91206 0x9e00c80130cc6 0x37fc4548e671205 0xcc0218a430cc6)) (q (w 0x640098015004e 0x1e200ac585007a 0x52013c03f0a92 0x32c430e40378c0a) (w 0x41411b868b1346 0x43f7819510de 0x4c06780a70226 0x40c0f740018032))) (q (q (w 0x12140ca818f0302 0xfc000800507fe 0x4c01b80cf002a 0x1e7c34340018032) (w 0xaac61885c312ba 0x3b344a089330dfa 0x7bc18e8e250cba 0x3041a4851f02da)) (q (w 0x63c023805f0226 0x33c0ca80f9145a 0x121405081948077 0x15201dc0cf0076) (w 0x1ae4013800f088e 0x8dc300400f8636 0x14041948a931962 0x29a400785fb12ca)))) (q (q (q (w 0x11c4005810303de 0x2f40ca818f0302 0x141ff8d05090a 0x4c06780010076) (w 0x601b80150032 0x65401681010fdd 0x4c018814c801f 0x3a013c7ef0002)) (q (w 0x640008027000e 0x3e063804a8003 0x1ae42fc86b104e9 0x1a4467e8440804f) (w 0x10432186570f76 0x404017830b0016 0x11401a8a2d0066 0x9c16481ee8017))) (q (q (w 0x5400586b9063a 0x190c0c983d50086 0x404017830b0082 0x11401a8a2d0066) (w 0x12a4496400b8032 0x198c70a88f5100a 0x4240058a431e72 0x6400080330086)) (q (w 0x2d3401e87ef006e 0x2e04981908003 0x2cfa00acbf30329 0x13a435586351b0a) (w 0x1ec0e88014804f 0x14740a6400d801a 0x6540068a2d00be 0x9e1f48026802b)))))) (q (q (q (q (q (w 0x131c013809516a9 0x16140ca8d4109d2 0x43f7800d002a 0x3232006c0130032) (w 0x744005401589d2 0x65400a87ee8017 0x40420384a6802b 0x65400080130302)) (q (w 0x1c00280df0032 0x540ca802d0016 0x9e00c8001001a 0x107c5498c97001d) (w 0x140c081010616 0xb407e800b000e 0x9c06f81950056 0x64009800d002a))) (q (q (w 0x182c00040058002 0x165a680050032 0x1402280351405 0x40e88bbd0032) (w 0x6bc3e640078032 0x11401a80ab00ea 0xecc57187ee8017 0xcc02280010c0a)) (q (w 0x16140038019000a 0x84451686d2801b 0x418d801d0d72 0x640028045006a) (w 0x21c29581d6801f 0x1ef449684e90802 0x1fbc70a88f5100a 0x4003800f0cc6)))) (q (q (q (w 0x6400280330086 0x62c28013001a 0x4c07f86b90145 0xb2c0b740058002) (w 0x4001848301d6 0x208c2e78694800f 0x8fc08480be801b 0x3404682d1074a)) (q (w 0x3dac00982ad0002 0x372006c1e11d46 0x3e00081850212 0x3a00ac0051d45) (w 0x37ac007c013011a 0x25ec3848019929a 0x4ac00a80070026 0x140008605001a))) (q (q (w 0x2282003c005130e 0x227c09580b3086e 0x25343a786670c0a 0x206445188a9001e) (w 0x78400380010252 0x561108064801b 0xd2404b823f051e 0x253437687090726)) (q (w 0x4046800f0da2 0x1814416401d8026 0x9e00984d30d2a 0x399c34a80910ab9) (w 0x9c40f86050256 0x208c3e580010026 0x1c0f0800d003a 0x16400082c0801b))))) (q (q (q (q (w 0x199c045889f0f5e 0x3c36886ed1d46 0x4c40c88a9115a 0x76000800d0c0a) (w 0x4ac3e081d5130d 0x1c244bd8a451cb6 0x4009800f129a 0x1e9c43d8058804f)) (q (w 0x25a46f58ccf0116 0x20a4009897b0e12 0x9c0008605105a 0x343028007003a) (w 0x120c27c8986800f 0x1c0cb80170006 0x2282003c001001a 0x34a41e384cb0d1e))) (q (q (w 0x400984df0ae2 0x4c0b381ea801b 0x1b8c589401d8002 0x400987690256) (w 0x32bc0b38ea2804f 0x4009808d001a 0x25343a786d10e56 0x228c4558cc1001e)) (q (w 0xae0f08007001b 0x4016c73300e1 0xde4bd8012805f 0xdac07783f701d1) (w 0x38c6a5806306ca 0x14400982a30256 0xb44c3403b8002 0x1c2401580370076)))) (q (q (q (w 0x4003800f129a 0x746f5402b83c2 0xac667802b03c2 0x22842928bae803b) (w 0x144031836508d2 0x1c45188ab0e66 0x2854000801d0252 0xae0f0800f0d9a)) (q (w 0x2d40fd80e7098d 0x19dc1c98349012e 0x40718d4b011e 0xb6007894d0e12) (w 0x4ac01687330e81 0x144003802b006e 0x25343848001003a 0x3304015c1e1001e))) (q (q (w 0x3d1401480dc805b 0x14bc48381cb004a 0xac3a7801d0252 0x2534384802d006e) (w 0x960f08001001e 0x3cd41a480290199 0x352c0798ae90726 0x400e8129004a)) (q (w 0x784007894d0e12 0x13a012c02d0056 0x141c3a489d10e22 0x11a4410855d06fe) (w 0x4c6a5806306ca 0x9c412881100a2 0x1f2c00081291046 0x740128819199e)))))))) (q (q (q (q (q (q (w 0x215200ec00703c2 0x34c03280a30452 0x187c59f84a705de 0xd942fa836b0a86) (w 0x38c6a580d100c6 0x9600080510026 0x3c4a68709006d 0x4c0128f64804f)) (q (w 0xb600e80070057 0x14da01bc00101b9 0x23c07985110cee 0x740118d4b00c6) (w 0x4003802d006e 0x8ea003c02d130e 0x18c42188c250b2a 0x2c2c450401d8002))) (q (q (w 0xcc23484890996 0x2a0405684c70212 0x19406e80e501ce 0x4003801701f2) (w 0xcc06e402d9146 0xb466040378002 0x1ccc3d58740805b 0x14407c80650452)) (q (w 0x388c041403d9df2 0x174454819303a2 0x38c0098605115a 0xae015803f8002) (w 0x2da011c03f0045 0x352c06880f30066 0xac0118201003a 0xf200ec00100a2)))) (q (q (q (w 0xb400e88b1007e 0x1a00ec0070002 0x8fc1444023806e 0x8a4384812712d2) (w 0x28b4032897b0442 0x8400980310256 0xae00080ff00a2 0xbe42e88d030d2d)) (q (w 0xca409380d90606 0x19c03280a50452 0x1401580f31d22 0x74003801301fe) (w 0x1eaa002c0230002 0x14403287330466 0x16002802d8002 0x1ffc477856300e5))) (q (q (w 0x290c3858e67007b 0xab40848043072e 0x144009812b01ba 0xf201fc0010252) (w 0x1c3c4e087d5162e 0x10c5218e5b0e16 0x14400980dd0212 0x1401f80010252)) (q (w 0x16003801d0046 0x1422a80430f15 0xdc0794005800e 0x1814016403d8e66) (w 0x23c0ef8740805b 0x1140fc873301ce 0x4c07a80bd00ca 0x3ca01fc00100a2))))) (q (q (q (q (w 0x181401f80231a96 0x4002802d000e 0x25c114804c800b 0x280c07985d700ca) (w 0x144010802b006e 0x1c7b2800101c6 0x3b0a011c013003a 0x21f4263808709d2)) (q (w 0x361c2e4822101ce 0x12bc095803100ca 0x3c9a015c0010026 0x388c4b4828d010e) (w 0x64c72d81d10e12 0x19407e810d0442 0x4c02880210056 0xfc01e402b8002))) (q (q (w 0x1c00080230056 0x2da011c005003a 0x3440798033015e 0x1c012802d1a96) (w 0x16002800100a2 0x3cc0ff80e50325 0x4c01080370222 0x3ea010c00100a2)) (q (w 0x2fc066819104e2 0x2a015c0010026 0x840158043024a 0x140118197002e) (w 0x165a68007003a 0x114c58b4007863a 0x1d3c1c988a3115a 0x26c1a480190e12)))) (q (q (q (w 0x374004802901fe 0x181400f8319061e 0x400380ed01c6 0x9c7514009800a) (w 0x5e17480048017 0xab400cc5ab1799 0x208c41488311702 0x1c00b800b1032)) (q (w 0x2e009800101fe 0x26c03083610035 0x372c2e685d700fa 0x1d3c18c830f00fe) (w 0x14007894d0e12 0x1c6f58001000e 0x2630280090016 0x1b4437680150519))) (q (q (w 0x388c0008cc5001e 0x64418400b8026 0x20b43d3844f000e 0x388c00588191052) (w 0x24302800507ba 0xd8475140098026 0x1f4008809b04fe 0xc64187807f1b96)) (q (w 0x14007894d0e12 0x1c6f580070002 0xc3c0f340098012 0x408d801100ca) (w 0x40048003000a 0x9c01d89868007 0x2534384802f001a 0x1902004c003001e)))))) (q (q (q (w 0x1db2005c00100a2 0x144002830f0e66 0xc00480070002 0x240038dea8013) (w 0x9c79540098072 0x74a006c0071df6 0x37426180270212 0x34275800b0256)) (q (w 0x1400786cd142a 0xe00080030012 0x1c0018025130d 0x37ac003806b0012) (w 0x131c4c34003800e 0x39407381930206 0xc7401a80451406 0x14000800301ba))) (q (w 0xe1d78001969a 0x18a002c3ad0001 0x231400180050cc6 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h39 h59 h75 h91 h92 h95 h111 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3953,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z886 18),(R u39 Z1866 39),Z2804⟩,⟨⟨(R u39 Z307 39),Z4051,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1121 82),Z2111,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u92 Z607 92),Z4134,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 (R u82 Z1328 82) 92),Z2275,Z3596⟩,⟨Z735,Z1545,(R Z2487 u128 128),Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,(R u34 Z1922 34),(R u59 Z2916 59)⟩,⟨⟨(R Z350 u103 103),Z4069,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1184,(R u98 Z2152 98),Z3323⟩,⟨⟨Z637,Z4151,Z637,Z637⟩,(R u92 Z1433 92),Z2330,Z3642⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),(R u59 Z2603 59),Z3881⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3996,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1025,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2989⟩,⟨⟨(R u1 Z414 1),Z4090,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1213,(R (R Z2218 u75 75) u111 111),Z3427⟩,⟨⟨Z659,Z4167,Z659,Z659⟩,(R (R Z1495 u95 95) u125 125),Z2359,Z3733⟩,⟨Z804,(R u98 Z1740 98),Z2700,Z3914⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4016,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1074,Z2056,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z462,Z4117,Z462,Z462⟩,Z1268,Z2250,Z3498⟩,⟨Z700,Z1516,Z2379,Z3793⟩,⟨Z820,(R u34 Z1811 34),Z2767,(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z894 18),Z1887,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R u39 Z315 39),Z4056,(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3222⟩,⟨⟨Z618,Z4138,Z618,Z618⟩,(R u92 (R u91 Z1369 91) 92),(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨Z752,Z1551,(R Z2537 u115 115),Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3975 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z951 91),(R u98 Z1938 98),Z2946⟩,⟨⟨Z377,(R Z4073 u115 115),Z377,Z377⟩,Z1189,(R u98 Z2160 98),Z3335⟩,⟨⟨Z645,(R Z4155 u115 115),Z645,Z645⟩,(R u92 Z1446 92),Z2335,Z3682⟩,⟨Z786,(R u98 (R u65 Z1689 65) 98),Z2647,Z3899⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4000,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1038,(R u39 Z2016 39),Z2995⟩,⟨⟨(R u1 Z421 1),Z4094,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1224,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3456⟩,⟨Z665,Z1500,Z2364,Z3741⟩,⟨Z808,(R u39 Z1751 39),(R (R Z2724 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z247,Z4021,Z247,Z247⟩,(R u18 Z1087 18),Z2064,Z3071⟩,⟨⟨Z498,Z4121,Z498,Z498⟩,Z1280,Z2255,Z3536⟩,⟨Z707,Z1529,Z2453,Z3806⟩,⟨Z824,(R u98 Z1828 98),Z2779,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3961,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z903 82),(R Z1900 u103 103),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z329,Z4060,Z329,Z329⟩,(R u119 Z1162 119),(R u34 Z2126 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z622,(R Z4142 u115 115),Z622,Z622⟩,(R u92 (R u91 Z1424 91) 92),Z2309,Z3619⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R Z1628 u28 28) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3866⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3979,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u18 Z974 18),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z400,Z4077,Z400,Z400⟩,Z1197,(R u59 Z2173 59),Z3351⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3697⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z2664,Z3904⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4007,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1057,Z2025,Z3004⟩,⟨⟨Z429,Z4098,Z429,Z429⟩,Z1230,Z2229,Z3464⟩,⟨Z669,Z1504,Z2369,Z3759⟩,⟨Z812,(R u39 Z1765 39),Z2733,Z3924⟩⟩,⟨⟨⟨Z276,Z4027,Z276,Z276⟩,(R u82 Z1107 82),Z2091,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z517,Z4125,Z517,Z517⟩,(R u18 Z1297 18),Z2259,Z3543⟩,⟨Z716,Z1534,(R (R Z2460 u47 47) u64 64),Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),Z2787,Z3943⟩⟩⟩,⟨⟨⟨⟨Z88,Z3966,Z88,Z88⟩,(R u82 Z910 82),(R u34 Z1910 34),(R u119 Z2891 119)⟩,⟨⟨Z340,Z4064,Z340,Z340⟩,(R u119 Z1171 119),(R u34 Z2137 34),Z3317⟩,⟨⟨Z631,Z4147,Z631,Z631⟩,(R u92 (R u91 Z1428 91) 92),(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨Z778,(R u92 Z1644 92),(R u98 (R u82 Z2586 82) 98),Z3875⟩⟩,⟨⟨⟨Z174,Z3986,Z174,Z174⟩,(R u92 (R u82 Z1010 82) 92),(R u39 Z1971 39),Z2966⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,Z1202,(R u59 Z2190 59),Z3397⟩,⟨⟨Z654,Z4163,Z654,Z654⟩,Z1479,Z2354,Z3724⟩,⟨Z794,(R u98 Z1735 98),Z2691,Z3909⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4012,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1064,Z2052,Z3016⟩,⟨⟨(R u65 Z450 65),Z4102,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1254,Z2240,Z3489⟩,⟨Z681,Z1510,Z2375,Z3763⟩,⟨Z816,Z1799,(R Z2751 u125 125),Z3929⟩⟩,⟨⟨⟨Z289,Z4031,Z289,Z289⟩,(R u82 Z1114 82),Z2102,(R u92 Z3117 92)⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,(R u92 (R u82 Z1316 82) 92),Z2267,Z3568⟩,⟨Z721,Z1539,(R (R Z2482 u111 111) u128 128),Z3827⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,Z2794,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3954,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z887 18),(R u39 Z1867 39),Z2805⟩,⟨⟨Z308,Z4052,Z308,Z308⟩,Z1126,Z2112,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u92 Z610 92),(R Z4135 u115 115),(R u92 Z610 92),(R u92 Z610 92)⟩,(R u92 (R u82 Z1329 82) 92),Z2276,Z3602⟩,⟨(R (R Z747 u31 31) u47 47),Z1546,Z2488,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3972,(R u1 Z104 1),(R u1 Z104 1)⟩,Z936,(R u98 Z1932 98),Z2922⟩,⟨⟨(R Z351 u103 103),Z4070,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1185,(R u98 Z2154 98),Z3325⟩,⟨⟨Z638,Z4152,Z638,Z638⟩,(R u92 Z1437 92),Z2331,Z3661⟩,⟨Z783,(R u34 (R u1 Z1666 1) 34),(R u59 Z2608 59),Z3895⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3997,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1027,Z2011,Z2990⟩,⟨⟨(R u1 Z415 1),(R Z4091 u115 115),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1214,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3439⟩,⟨Z660,(R (R Z1496 u95 95) u125 125),Z2361,Z3735⟩,⟨Z805,(R u98 Z1742 98),Z2710,Z3915⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4018,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1075,Z2057,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z472,(R Z4118 u115 115),Z472,Z472⟩,(R u91 Z1273 91),Z2252,Z3500⟩,⟨Z701,Z1525,Z2380,Z3794⟩,⟨Z821,(R u34 Z1813 34),Z2768,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3958,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R Z900 u2 2) 18),Z1888,(R u119 (R (R Z2855 u103 103) u115 115) 119)⟩,⟨⟨(R u39 Z318 39),Z4057,(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z3223⟩,⟨⟨Z619,Z4139,Z619,Z619⟩,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨(R (R Z771 u75 75) u95 95),Z1552,(R Z2538 u115 115),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z960 91),(R u98 Z1942 98),Z2948⟩,⟨⟨Z378,Z4074,Z378,Z378⟩,Z1190,(R u98 Z2161 98),Z3337⟩,⟨⟨Z646,(R Z4156 u115 115),Z646,Z646⟩,Z1447,Z2339,Z3684⟩,⟨Z787,(R u98 (R u65 Z1692 65) 98),Z2652,Z3900⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4004,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1039,(R u39 Z2019 39),Z2997⟩,⟨⟨(R u1 Z423 1),Z4095,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1225,Z2223,Z3460⟩,⟨Z666,Z1501,Z2365,Z3745⟩,⟨Z809,(R u39 Z1752 39),(R (R Z2726 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4023,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1089 18),Z2070,(R u59 Z3073 59)⟩,⟨⟨(R Z509 u66 66),Z4122,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1286,Z2256,Z3538⟩,⟨Z711,Z1530,(R (R Z2456 u47 47) u64 64),Z3808⟩,⟨Z826,(R u98 Z1829 98),Z2781,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z906 82),(R Z1901 u103 103),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z331,Z4061,Z331,Z331⟩,(R u119 Z1165 119),(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z625,Z4144,Z625,Z625⟩,(R u92 (R u91 Z1425 91) 92),Z2311,Z3620⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R (R (R Z1629 u28 28) u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3868⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,(R u92 (R u82 Z998 82) 92),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z401,Z4078,Z401,Z401⟩,Z1198,(R u59 Z2178 59),Z3373⟩,⟨⟨Z651,Z4160,Z651,Z651⟩,(R (R Z1471 u31 31) u61 61),Z2344,Z3704⟩,⟨Z791,(R u98 Z1730 98),Z2665,Z3905⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4008,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1058,Z2028,Z3010⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,Z2230,Z3465⟩,⟨Z670,Z1506,Z2370,Z3760⟩,⟨Z813,Z1770,Z2736,Z3925⟩⟩,⟨⟨⟨Z281,(R Z4028 u115 115),Z281,Z281⟩,(R u82 Z1108 82),Z2093,Z3111⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,(R u18 Z1305 18),Z2261,Z3553⟩,⟨Z718,Z1535,Z2474,Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2788,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3967,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z912 82),(R u34 Z1916 34),Z2897⟩,⟨⟨Z343,Z4065,Z343,Z343⟩,(R u119 Z1174 119),(R u98 Z2145 98),Z3318⟩,⟨⟨Z632,Z4148,Z632,Z632⟩,(R u92 (R u91 Z1429 91) 92),(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨Z779,(R u92 Z1649 92),(R u98 (R u82 Z2587 82) 98),Z3877⟩⟩,⟨⟨⟨Z176,Z3988,Z176,Z176⟩,(R u92 (R u82 Z1011 82) 92),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2972⟩,⟨⟨Z405,Z4084,Z405,Z405⟩,Z1210,(R Z2192 u47 47),Z3405⟩,⟨⟨Z656,Z4164,Z656,Z656⟩,Z1481,Z2356,Z3725⟩,⟨Z795,(R u98 Z1736 98),Z2693,Z3911⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4013,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1065,Z2053,Z3017⟩,⟨⟨(R u65 Z452 65),Z4114,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1259 u27 27),Z2241,Z3493⟩,⟨Z693,Z1512,Z2376,Z3764⟩,⟨Z817,(R u34 Z1802 34),Z2753,Z3930⟩⟩,⟨⟨⟨Z293,Z4032,Z293,Z293⟩,(R u82 Z1115 82),Z2103,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z569,Z4130,Z569,Z569⟩,(R u82 Z1319 82),Z2268,Z3589⟩,⟨Z722,Z1540,(R (R Z2484 u111 111) u128 128),Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2795,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3955 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z890 18),Z1877,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u39 Z309 39),Z4054,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1129,Z2114,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u92 Z611 92),Z4136,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u82 Z1331 82),Z2285,Z3604⟩,⟨(R (R Z748 u31 31) u47 47),Z1547,Z2499,Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3973,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z941 u27 27),(R u98 Z1936 98),(R u59 Z2926 59)⟩,⟨⟨(R Z352 u103 103),Z4071,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1187,(R u98 Z2157 98),Z3327⟩,⟨⟨Z639,(R Z4153 u115 115),Z639,Z639⟩,(R u92 Z1438 92),Z2332,Z3670⟩,⟨Z784,(R u34 (R u1 Z1668 1) 34),(R u59 Z2609 59),Z3896⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3998,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1032,(R u39 Z2013 39),Z2992⟩,⟨⟨(R u1 Z417 1),(R Z4092 u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,(R (R Z2220 u75 75) u123 123),Z3445⟩,⟨Z663,(R (R Z1497 u95 95) u125 125),Z2362,Z3738⟩,⟨Z806,(R u98 (R Z1745 u66 66) 98),(R (R Z2721 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4019,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,(R Z2058 u103 103),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z486,Z4119,Z486,Z486⟩,(R u91 Z1274 91),Z2253,Z3505⟩,⟨Z704,Z1527,Z2435,Z3801⟩,⟨Z822,(R u98 Z1826 98),Z2776,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z901 82),Z1898,Z2859⟩,⟨⟨(R u39 Z320 39),Z4058,(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z620,Z4140,Z620,Z620⟩,(R u92 (R u91 Z1421 91) 92),(R (R Z2302 u47 47) u61 61),Z3617⟩,⟨(R (R Z772 u75 75) u111 111),Z1606,(R u34 (R u18 Z2551 18) 34),Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3977,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z966 u115 115),(R u98 Z1943 98),Z2958⟩,⟨⟨Z386,Z4075,Z386,Z386⟩,Z1191,(R u98 Z2163 98),Z3339⟩,⟨⟨Z647,(R Z4157 u115 115),Z647,Z647⟩,Z1455,Z2341,Z3686⟩,⟨Z788,(R u98 (R u65 Z1694 65) 98),Z2653,Z3902⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4005 u115 115),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1051,(R u39 Z2020 39),Z2998⟩,⟨⟨(R u1 Z424 1),Z4096,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,Z2224,Z3462⟩,⟨Z667,Z1502,Z2367,Z3756⟩,⟨Z810,(R u39 Z1763 39),(R u119 Z2727 119),Z3921⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4024,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1094 18),Z2083,(R u59 Z3074 59)⟩,⟨⟨(R Z510 u66 66),Z4123,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1288,Z2257,Z3540⟩,⟨Z713,Z1532,(R (R Z2458 u47 47) u64 64),Z3809⟩,⟨Z828,(R u98 Z1836 98),Z2782,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z907 82),Z1905,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,Z1167,(R u34 Z2131 34),(R Z3228 u125 125)⟩,⟨⟨Z628,Z4145,Z628,Z628⟩,(R u92 (R u91 Z1426 91) 92),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3873⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3982,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z999 82),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,Z1200,(R u59 Z2180 59),Z3375⟩,⟨⟨Z652,Z4161,Z652,Z652⟩,(R (R Z1473 u31 31) u61 61),Z2345,Z3706⟩,⟨Z792,(R u98 Z1731 98),Z2671,Z3907⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1059,Z2031,Z3013⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2233,Z3467⟩,⟨Z671,Z1507,Z2371,Z3761⟩,⟨Z814,Z1781,(R u119 Z2738 119),Z3926⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,(R u82 Z1109 82),Z2094,(R u92 Z3112 92)⟩,⟨⟨Z530,(R Z4127 u115 115),Z530,Z530⟩,(R u18 Z1306 18),Z2262,Z3560⟩,⟨Z719,Z1536,Z2476,Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z2789,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3968,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z914 82),(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨(R Z348 u103 103),Z4066,(R Z348 u103 103),(R Z348 u103 103)⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3319⟩,⟨⟨Z633,Z4149,Z633,Z633⟩,(R u92 (R u91 Z1430 91) 92),(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨Z780,(R (R Z1656 u95 95) u128 128),(R u59 Z2596 59),Z3878⟩⟩,⟨⟨⟨Z184,Z3992,Z184,Z184⟩,(R u82 Z1012 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2977⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,Z1211,Z2198,Z3422⟩,⟨⟨Z657,Z4165,Z657,Z657⟩,Z1490,Z2357,Z3726⟩,⟨Z796,(R u98 Z1737 98),(R Z2696 u115 115),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4014,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1069,Z2054,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R Z455 u75 75),Z4115,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u91 Z1262 91),Z2242,Z3495⟩,⟨Z694,Z1513,Z2377,Z3773⟩,⟨Z818,(R u34 Z1803 34),Z2755,Z3931⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4033,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1119 82),Z2106,Z3177⟩,⟨⟨Z574,Z4131,Z574,Z574⟩,(R u82 Z1323 82),Z2271,Z3591⟩,⟨Z723,Z1541,(R (R Z2485 u111 111) u128 128),Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1854 39),Z2799,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z891 18),Z1886,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u39 Z310 39),Z4055,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1132,Z2115,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z613 u75 75),Z4137,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u82 Z1332 82),(R (R Z2297 u47 47) u61 61),Z3613⟩,⟨(R (R Z749 u31 31) u47 47),Z1548,Z2512,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z948 91),(R u98 Z1937 98),(R u59 Z2927 59)⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,Z1188,(R u98 Z2158 98),Z3328⟩,⟨⟨Z643,(R Z4154 u115 115),Z643,Z643⟩,(R u92 Z1439 92),Z2333,Z3680⟩,⟨Z785,(R u34 (R u1 Z1669 1) 34),(R u59 Z2614 59),Z3897⟩⟩,⟨⟨⟨Z194,Z3999,Z194,Z194⟩,Z1037,(R u39 Z2014 39),Z2994⟩,⟨⟨(R u1 Z420 1),Z4093,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1223,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3452⟩,⟨Z664,(R (R Z1499 u95 95) u125 125),Z2363,Z3739⟩,⟨Z807,Z1746,(R (R Z2722 u55 55) u61 61),Z3917⟩⟩,⟨⟨⟨Z244,Z4020,Z244,Z244⟩,(R u18 Z1083 18),(R Z2060 u103 103),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,(R u91 Z1277 91),Z2254,Z3506⟩,⟨Z706,Z1528,Z2446,Z3803⟩,⟨Z823,(R u98 Z1827 98),Z2778,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3960,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z902 82),(R Z1899 u103 103),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z328,(R Z4059 u115 115),Z328,Z328⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z621,(R Z4141 u115 115),Z621,Z621⟩,(R u92 (R u91 Z1423 91) 92),Z2307,Z3618⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1620,(R u34 (R u18 Z2557 18) 34),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z392,Z4076,Z392,Z392⟩,Z1192,Z2170,Z3341⟩,⟨⟨Z648,Z4158,Z648,Z648⟩,(R (R Z1469 u31 31) u61 61),Z2342,Z3688⟩,⟨Z789,(R u98 (R u65 Z1695 65) 98),Z2654,Z3903⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4006 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1052,(R u39 Z2021 39),Z3003⟩,⟨⟨(R u1 Z426 1),Z4097,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1228,Z2228,Z3463⟩,⟨Z668,Z1503,Z2368,Z3758⟩,⟨Z811,(R u39 Z1764 39),(R u119 Z2730 119),Z3922⟩⟩,⟨⟨⟨Z275,Z4025,Z275,Z275⟩,(R u82 Z1103 82),Z2088,(R u59 Z3079 59)⟩,⟨⟨Z513,Z4124,Z513,Z513⟩,(R u18 Z1293 18),Z2258,Z3542⟩,⟨Z715,Z1533,(R (R Z2459 u47 47) u64 64),Z3813⟩,⟨Z829,(R u98 Z1837 98),Z2783,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3965,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z909 82),(R u34 Z1906 34),(R u119 Z2886 119)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R u119 Z1168 119),(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨⟨Z630,Z4146,Z630,Z630⟩,(R u92 (R u91 Z1427 91) 92),(R Z2324 u111 111),Z3633⟩,⟨Z777,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3874⟩⟩,⟨⟨⟨Z172,Z3985,Z172,Z172⟩,(R u92 (R u82 Z1007 82) 92),(R u39 Z1962 39),Z2965⟩,⟨⟨Z403,Z4082,Z403,Z403⟩,Z1201,(R u59 Z2186 59),Z3395⟩,⟨⟨Z653,Z4162,Z653,Z653⟩,Z1478,Z2351,Z3716⟩,⟨Z793,(R u98 Z1732 98),Z2690,Z3908⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4011,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1063,Z2051,Z3015⟩,⟨⟨(R u65 Z449 65),Z4101,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1242,Z2236,Z3488⟩,⟨Z680,Z1509,Z2374,Z3762⟩,⟨Z815,(R (R Z1795 u103 103) u115 115),(R u119 Z2739 119),Z3927⟩⟩,⟨⟨⟨Z288,Z4030,Z288,Z288⟩,(R u82 Z1113 82),Z2096,(R u92 Z3113 92)⟩,⟨⟨(R Z536 u27 27),Z4128,(R Z536 u27 27),(R Z536 u27 27)⟩,(R Z1311 u28 28),Z2266,Z3561⟩,⟨Z720,Z1538,Z2479,Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2793,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3970,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1918 34),Z2912⟩,⟨⟨(R Z349 u103 103),Z4068,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1182,(R u98 Z2151 98),Z3321⟩,⟨⟨Z634,Z4150,Z634,Z634⟩,(R u92 Z1432 92),Z2329,Z3641⟩,⟨Z781,Z1659,(R u59 Z2602 59),Z3879⟩⟩,⟨⟨⟨Z185,Z3995,Z185,Z185⟩,Z1023,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2978⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1212,(R (R Z2217 u111 111) u123 123),Z3424⟩,⟨⟨Z658,Z4166,Z658,Z658⟩,(R Z1494 u95 95),Z2358,Z3729⟩,⟨Z797,(R u98 Z1739 98),(R Z2697 u115 115),Z3913⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4015,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1072,Z2055,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z460,Z4116,Z460,Z460⟩,(R u91 Z1265 91),Z2247,Z3496⟩,⟨Z695,Z1515,Z2378,Z3774⟩,⟨Z819,(R u34 Z1810 34),Z2761,Z3933⟩⟩,⟨⟨⟨Z300,Z4050,Z300,Z300⟩,(R u82 Z1120 82),Z2109,Z3196⟩,⟨⟨(R Z591 u28 28),Z4132,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u92 (R u82 Z1325 82) 92),Z2273,Z3595⟩,⟨Z724,Z1542,(R (R Z2486 u111 111) u128 128),Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,Z2802,Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
