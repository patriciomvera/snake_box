import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 97318524526737) (lf 16443449557) (lf 3227941)) (node (lf 117110136316053) (lf 106115288719529) (lf 120410617757850) (lf 10469269532)) (node (lf 52229017165851) (lf 35738356162593) (lf 1892455) (lf 123157516910646)) (node (lf 12282355879) (lf 128657491869899) (lf 133605831098546) (lf 123159932829786))) (node (node (lf 13490135177) (lf 102266796671155) (lf 118761685926086) (lf 3342663)) (node (lf 3246879176145877778452) (lf 67624059232299) (lf 121510733389981) (lf 136349911810076)) (node (lf 35736342749201) (lf 614467) (lf 66528037642281) (lf 15369453626)) (node (lf 58827831894059) (lf 423382350740144198) (lf 16712114409) (lf 15033401440))) (node (node (lf 43432789811215) (lf 16443154581) (lf 119311441764505) (lf 102264245534736)) (node (lf 50029859676187) (lf 35738222026781) (lf 6376054815) (lf 917534)) (node (lf 123705863938201) (lf 127007486189767) (lf 129207851638955) (lf 133053792796736)) (node (lf 15906218155) (lf 53331750412305) (lf 8255266907) (lf 136355146301546))) (node (node (lf 114910844559501) (lf 1515577) (lf 9150593986187843141784) (lf 95667712540696)) (node (lf 103914386186389) (lf 106115557138589) (lf 1013430876934635680) (lf 119858445107246)) (node (lf 1417385) (lf 14564335817) (lf 62129655578704) (lf 126457662455886)) (node (lf 792729753094504590) (lf 102158438020455122562727954) (lf 778303) (lf 792729753094504590)))) (node (node (node (lf 1630345) (lf 106114751766673) (lf 16443416725) (lf 3244331)) (node (lf 30238650343447) (lf 136901614297257) (lf 68725987057755) (lf 105563585773596)) (node (lf 3468267126628559306774) (lf 292768064666468384) (lf 56631426072614) (lf 128655075131446)) (node (lf 1384489) (lf 14832738507) (lf 68727597867061) (lf 128657491050586))) (node (node (lf 2885804043) (lf 1482805) (lf 118211594469526) (lf 3318163)) (node (lf 101715094446217) (lf 4501284810151336230954) (lf 1008927827197329564) (lf 12214255646)) (node (lf 35736342732825) (lf 1679561) (lf 1117020816129425576) (lf 133053390143546)) (node (lf 129204361732267) (lf 114912858300615) (lf 16712016089) (lf 1876080))) (node (node (lf 43433863667727) (lf 279253966913945622) (lf 136903762043081) (lf 117657408552976)) (node (lf 50029859659787) (lf 35738221977629) (lf 53332287299617) (lf 12482723875)) (node (lf 106113677861009) (lf 15503794375) (lf 1062978719843958954) (lf 14362001475)) (node (lf 12684992653) (lf 114912858316945) (lf 68727732084797) (lf 1015920))) (node (node (lf 7674566190327676371080) (lf 35737953558553) (lf 51133398212635) (lf 113259898847256)) (node (lf 121508719730843) (lf 864795044384964764) (lf 106994141352965631956762658) (lf 126455514972206)) (node (lf 1876141) (lf 15638012041) (lf 1990771) (lf 136353267253326)) (node (lf 96218677297294) (lf 133605361377491) (lf 1843393) (lf 96218677297294)))) (node (node (node (lf 1368215) (lf 864788446778294416) (lf 52232641470487) (lf 3326259)) (node (lf 47832446984211) (lf 136901614280857) (lf 53332555767837) (lf 119857237147676)) (node (lf 1318945) (lf 106115557105825) (lf 1044962122311188646) (lf 12214829110)) (node (lf 12416589993) (lf 15906513101) (lf 1117027414004498644) (lf 14630748250))) (node (node (lf 95118293082253) (lf 12685058227) (lf 66526963769431) (lf 3285391)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 6510338139) (lf 13825064990)) (node (lf 53330676293661) (lf 1876173) (lf 67627280851019) (lf 113262583201856)) (node (lf 128654538801323) (lf 114363102478478) (lf 1121530463204868280) (lf 1876092))) (node (node (lf 13892968591) (lf 101717107957911) (lf 123709622493337) (lf 126453501706256)) (node (lf 14631010459) (lf 68723839311901) (lf 436900846807679008) (lf 15704342563)) (node (lf 1008894837687255184) (lf 15503909063) (lf 68727060930637) (lf 15704342595)) (node (lf 1433647) (lf 123709085556881) (lf 68727329366109) (lf 1433647))) (node (node (lf 7674638256168252833928) (lf 66524816023605) (lf 4501428942933745811482) (lf 15369175064)) (node (lf 121508719730829) (lf 4362592287) (lf 133056343867619) (lf 136351119769646)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 549502933931802674) (lf 14362124374)) (node (lf 62125695688745) (lf 133055538446547) (lf 3227907) (lf 62125695688745)))) (node (node (node (lf 10268844169) (lf 102816619602099) (lf 423386199232135190) (lf 3227973)) (node (lf 118209782161559) (lf 9150449853405433594024) (lf 123709890978005) (lf 126454307012636)) (node (lf 53328528793629) (lf 12953526433) (lf 66528037642343) (lf 117660227125306)) (node (lf 15637881001) (lf 15906480269) (lf 66528238960728) (lf 128657893703776))) (node (node (lf 112161729937549) (lf 12416622741) (lf 53332287234073) (lf 85771570872336)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 6376087639) (lf 827422)) (node (lf 53330676293649) (lf 56630151028807) (lf 549497984988561450) (lf 15369502784)) (node (lf 7315365933) (lf 53331750412365) (lf 8389615675) (lf 136354877866086))) (node (node (lf 97316511015049) (lf 101167352135830) (lf 136904298930329) (lf 136349106503696)) (node (lf 88521223397525) (lf 106115557187757) (lf 15101304993) (lf 105564793733166)) (node (lf 417827) (lf 14027399367) (lf 130307833233612) (lf 117661569302606)) (node (lf 279249018239107086) (lf 1008921229322158224) (lf 563017031415988284) (lf 279249018239107086))) (node (node (lf 3422773267) (lf 66524279021593) (lf 120410684874907) (lf 133051108442136)) (node (lf 8117414157133615939724) (lf 4228309039) (lf 1876195) (lf 12214362166)) (node (lf 127005338443943) (lf 129207314800843) (lf 133605898215603) (lf 14362214486)) (node (lf 62126769446957) (lf 14832804051) (lf 3350935) (lf 62126769446957))))) (node (node (node (node (lf 1171593) (lf 106114751783081) (lf 14564368533) (lf 3260709)) (node (lf 116560313385109) (lf 106115288719513) (lf 1810525) (lf 95667980976156)) (node (lf 52229017165839) (lf 35737953509409) (lf 57181517660230) (lf 12214640694)) (node (lf 127005875364007) (lf 5436448843) (lf 2007157) (lf 14630559834))) (node (node (lf 92919001391241) (lf 133053122248883) (lf 972895731106496662) (lf 3162443)) (node (lf 84122774184073) (lf 67624059232283) (lf 123709890928797) (lf 10469998620)) (node (lf 53328528793617) (lf 680003) (lf 136904835915977) (lf 126456320278586)) (node (lf 90068884478223274941366282) (lf 423382350740144142) (lf 16712114361) (lf 15436914790))) (node (node (lf 43433863553039) (lf 9002857885867424759956) (lf 123709622509769) (lf 105562780467216)) (node (lf 32437673615379) (lf 68723839311931) (lf 6375989279) (lf 16241279006)) (node (lf 106113677893777) (lf 13893181639) (lf 129758144512202) (lf 136352327729216)) (node (lf 12685025453) (lf 62127843434513) (lf 8255266875) (lf 15704490090))) (node (node (lf 114910844559497) (lf 35737953558581) (lf 9150593986187708924056) (lf 100065759117336)) (node (lf 121506572230805) (lf 106115557073053) (lf 1859683) (lf 123156980039726)) (node (lf 1482921) (lf 15638077641) (lf 62129655578672) (lf 128656685744206)) (node (lf 96768768688294) (lf 120410953392339) (lf 8188051518) (lf 96768768688294)))) (node (node (node (lf 1237135) (lf 106114751733905) (lf 9003002018649834406036) (lf 3326251)) (node (lf 47830836387863) (lf 136901614297241) (lf 53332555816989) (lf 10469531676)) (node (lf 3468267126628559306766) (lf 292768064398032928) (lf 127558852821190) (lf 12214730806)) (node (lf 11879653543) (lf 15906480331) (lf 136905641320661) (lf 14630649946))) (node (node (lf 5033287691) (lf 3825639475) (lf 1777753) (lf 3162467)) (node (lf 119307280490633) (lf 4501284810151336230938) (lf 1008927827197264028) (lf 12482723870)) (node (lf 53328528777241) (lf 1745097) (lf 1049465172316979368) (lf 136351925076026)) (node (lf 129205167038635) (lf 113813078204559) (lf 16712016057) (lf 16242221170))) (node (node (lf 11745239183) (lf 279253966913847318) (lf 119311441666201) (lf 119856431841296)) (node (lf 50031738740763) (lf 68723839311925) (lf 436900847076180048) (lf 14362001443)) (node (lf 123705863905425) (lf 127008023109831) (lf 129207784521898) (lf 14630469699)) (node (lf 15906349229) (lf 123709085573321) (lf 68727732019293) (lf 136355683172466))) (node (node (lf 7674638247921714299016) (lf 66524816023607) (lf 67626206978075) (lf 117657945423896)) (node (lf 103914386137229) (lf 4362592315) (lf 106994141370980030466244642) (lf 128654538260526)) (node (lf 1876149) (lf 8560262142083443769480) (lf 67627817787443) (lf 13825441870)) (node (lf 1450033) (lf 119861130461395) (lf 16644833472) (lf 1450033)))) (node (node (node (lf 1630359) (lf 1466419) (lf 423386749323591750) (lf 3309885)) (node (lf 47832447049751) (lf 106115288604825) (lf 68725987057741) (lf 123155772080156)) (node (lf 18144022470681) (lf 12953559217) (lf 127558852591782) (lf 105565599039546)) (node (lf 11879653513) (lf 14027432077) (lf 1117027414004498612) (lf 15033213024))) (node (node (lf 112710479126669) (lf 12148170901) (lf 53332287348761) (lf 3252619)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 6510338135) (lf 14362001438)) (node (lf 35736342700049) (lf 1876181) (lf 549498535348551754) (lf 117660629778496)) (node (lf 128655344107691) (lf 114363102445710) (lf 8389615731) (lf 128658296356966))) (node (node (lf 1187857) (lf 101717107859607) (lf 136903762026649) (lf 128652524994576)) (node (lf 14631256219) (lf 68723570745373) (lf 123709890961617) (lf 1015843)) (node (lf 1008911880453062800) (lf 1646665) (lf 68727060930605) (lf 917571)) (node (lf 279249568330498086) (lf 123709085524113) (lf 68726792364093) (lf 279249568330498086))) (node (node (lf 1812127763) (lf 35737953443865) (lf 4501428942383386017818) (lf 126454038577176)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 133056612303075) (lf 11677958190)) (node (lf 10846928735012546469922) (lf 120410416455883) (lf 549502383035138098) (lf 15369683030)) (node (lf 35737416622097) (lf 1744981) (lf 3285391) (lf 35737416622097)))) (node (node (node (lf 11342585993) (lf 133602945179827) (lf 119311441748167) (lf 3260741)) (node (lf 14429905047) (lf 9150418326558640242840) (lf 123709890977997) (lf 128653330300956)) (node (lf 18144022437905) (lf 12953460897) (lf 62129454243881) (lf 119859250413626)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 66528238960696) (lf 15033303136))) (node (node (lf 112161730035853) (lf 16443187381) (lf 66526963769369) (lf 9663922192)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 6376087631) (lf 1875998)) (node (lf 87046201075363972785569808) (lf 56630687948871) (lf 130307900334283) (lf 126456722931776)) (node (lf 11879686315) (lf 62127843434573) (lf 8255332459) (lf 15436054630))) (node (node (lf 114910844559503) (lf 828762948696850582) (lf 136903761928345) (lf 9664692240)) (node (lf 103914654638235) (lf 106115557187741) (lf 15101272273) (lf 11677491246)) (node (lf 811043) (lf 14564270279) (lf 130307833233580) (lf 119860592590926)) (node (lf 97318524510375) (lf 1008921229187940496) (lf 563017030879117372) (lf 97318524510375))) (node (node (lf 10182981059645553156114) (lf 106115288719541) (lf 120960977617098) (lf 136349643374616)) (node (lf 8117414155484147122316) (lf 4228309023) (lf 1908965) (lf 113261912113206)) (node (lf 12282306727) (lf 119860593524939) (lf 134156727894226) (lf 133055269191766)) (node (lf 62126769446953) (lf 16443416787) (lf 3178773) (lf 62126769446953))))) (node (node (node (node (lf 1237129) (lf 97318524493969) (lf 16443482325) (lf 3326245)) (node (lf 116560313417877) (lf 136902151184567) (lf 53332555817045) (lf 100066027552796)) (node (lf 17044242358287) (lf 292768064666533936) (lf 57181517660198) (lf 15369420854)) (node (lf 15503581351) (lf 6241787981) (lf 68727597867123) (lf 15369715802))) (node (node (lf 110511187435657) (lf 133053390684339) (lf 118761685926038) (lf 3244363)) (node (lf 101715094462613) (lf 67623924949019) (lf 123709890863261) (lf 286750)) (node (lf 53330676293663) (lf 811075) (lf 136904835915945) (lf 128655343566906)) (node (lf 90068884532266470469812234) (lf 423382350740111374) (lf 136905641238745) (lf 15704342629))) (node (node (lf 43432789794827) (lf 1499191) (lf 136904298930391) (lf 9664225296)) (node (lf 50029859659795) (lf 68723570860085) (lf 1843297) (lf 16643981342)) (node (lf 123705863938193) (lf 127008023060679) (lf 129758144512170) (lf 12885917760)) (node (lf 11879686285) (lf 62128917192721) (lf 8255135803) (lf 16241279088))) (node (node (lf 114910844690577) (lf 66524279136309) (lf 1794139) (lf 102264782405656)) (node (lf 103914386186381) (lf 864795044787683500) (lf 63229100089443) (lf 11677769774)) (node (lf 1876137) (lf 15638143177) (lf 62129655382064) (lf 13825343566)) (node (lf 96768768688270) (lf 133605092925651) (lf 2040033) (lf 96768768688270)))) (node (node (node (lf 1368207) (lf 864788446912544936) (lf 1761367) (lf 3277107)) (node (lf 47832447000599) (lf 106115288703129) (lf 68725718605853) (lf 113260167282716)) (node (lf 3468267126628559273998) (lf 292766964886405152) (lf 127558852821158) (lf 133053121708086)) (node (lf 12416524455) (lf 13758980237) (lf 136905641320629) (lf 133055537627226))) (node (node (lf 2885902347) (lf 7852171315) (lf 53332287348821) (lf 3342691)) (node (lf 119309428007061) (lf 4501284810151336165402) (lf 995415378645057692) (lf 12885426206)) (node (lf 35736342732817) (lf 1876169) (lf 1117020815994978472) (lf 12483264570)) (node (lf 129205167055019) (lf 114363102478534) (lf 16711884985) (lf 16644874360))) (node (node (lf 13892722831) (lf 279253416822489110) (lf 136903762043033) (lf 123154966773776)) (node (lf 120409073885339) (lf 35738221912093) (lf 436900847076180000) (lf 14630469667)) (node (lf 123708011454617) (lf 14430101703) (lf 1941613) (lf 15033172035)) (node (lf 15906218125) (lf 114912858284177) (lf 68727732019261) (lf 16241361010))) (node (node (lf 7674638256168252850316) (lf 66524279136297) (lf 4501428942933745877066) (lf 119856968712216)) (node (lf 121506572181645) (lf 4362592311) (lf 133606435250403) (lf 11677859886)) (node (lf 125356406571176) (lf 1663051) (lf 549502933931933778) (lf 119861129461846)) (node (lf 35737416622125) (lf 133055269994707) (lf 3162371) (lf 35737416622125)))) (node (node (node (lf 1630375) (lf 63225878470707) (lf 423386749323591702) (lf 3350935)) (node (lf 12282175639) (lf 136902151184537) (lf 53332555702301) (lf 10469810204)) (node (lf 18144022470673) (lf 12953559201) (lf 127008761233574) (lf 12482797626)) (node (lf 15637815465) (lf 15906611405) (lf 1117027413064843444) (lf 15369764960))) (node (node (lf 112711552868493) (lf 16443154611) (lf 66526426882073) (lf 3187075)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 6510338127) (lf 14630469662)) (node (lf 53328528744465) (lf 125358554317000) (lf 549498535348551722) (lf 119859653066816)) (node (lf 1417261) (lf 113813011087502) (lf 8389615723) (lf 15435956326))) (node (node (lf 44532435656719) (lf 100617327796375) (lf 136904298930377) (lf 9664593936)) (node (lf 1286173) (lf 95507501207548606221221916) (lf 15101305049) (lf 100067235512366)) (node (lf 319523) (lf 5973286983) (lf 110016382146554406048989228) (lf 16643981379)) (node (lf 279249568330498062) (lf 1008921229322191048) (lf 563017031416119388) (lf 279249568330498062))) (node (node (lf 3422740499) (lf 66524816023593) (lf 121510733439179) (lf 128653061865496)) (node (lf 8117288054694580748428) (lf 4228341807) (lf 827491) (lf 102266795671606)) (node (lf 100617059377319) (lf 129206509478091) (lf 134706483716307) (lf 126458199326806)) (node (lf 62126769446959) (lf 7852499029) (lf 3293443) (lf 62126769446959)))) (node (node (node (lf 13490069641) (lf 133603213615283) (lf 119311441748119) (lf 3293509)) (node (lf 117659959230615) (lf 9150449853405299277976) (lf 123709890977949) (lf 10469900316)) (node (lf 35736342749209) (lf 869298094524989600) (lf 66527500754985) (lf 123157785346106)) (node (lf 8560118009301034123400) (lf 1695823) (lf 66528238829624) (lf 133055940280416))) (node (node (lf 1171471) (lf 12685058197) (lf 123709622509781) (lf 95667175669776)) (node (lf 1269787) (lf 102816283967642) (lf 6376087583) (lf 15435874334)) (node (lf 88521223381137) (lf 12027664488512367419458) (lf 130307900334251) (lf 128655746220096)) (node (lf 12684992683) (lf 53331750412361) (lf 8255332443) (lf 15704391786))) (node (node (lf 97316510998665) (lf 101167352037526) (lf 9150593986187843240136) (lf 85772107743256)) (node (lf 121506840682651) (lf 103916399665309) (lf 15101272225) (lf 113261375242286)) (node (lf 434221) (lf 15638012103) (lf 130307430383788) (lf 123159127523406)) (node (lf 97318524510351) (lf 1728595) (lf 1007711) (lf 97318524510351))) (node (node (lf 99516339658901) (lf 101717107974297) (lf 120960977617050) (lf 10201563160)) (node (lf 8117414157133615890572) (lf 4228243487) (lf 1941733) (lf 117659958689846)) (node (lf 127005875314855) (lf 128656686547147) (lf 134156727894194) (lf 136353804124246)) (node (lf 62126769446929) (lf 14295916693) (lf 3178785) (lf 62126769446929))))) (node (node (node (node (lf 1368201) (lf 106114751783057) (lf 14832803989) (lf 3162407)) (node (lf 1237015) (lf 101717107875993) (lf 53332555817037) (lf 102265050841116)) (node (lf 34636696870935) (lf 292768064666533920) (lf 57181517430822) (lf 126456051843126)) (node (lf 15503646887) (lf 14027432139) (lf 68727597867093) (lf 126458467762266))) (node (node (lf 1812062219) (lf 133053390700723) (lf 118761685827734) (lf 3277139)) (node (lf 119309428007063) (lf 67623924883483) (lf 1008927827197329612) (lf 11677319198)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 1117020816129425608) (lf 12483166266)) (node (lf 102816082665643) (lf 423381800648753166) (lf 136905641107641) (lf 15705350250))) (node (node (lf 43433863536651) (lf 279253966913945638) (lf 123709622509721) (lf 113259361976336)) (node (lf 32437673615371) (lf 68723570860061) (lf 53332555800657) (lf 1015838)) (node (lf 123708011454621) (lf 14430052551) (lf 129758144315562) (lf 13825065027)) (node (lf 15906250925) (lf 123709085573325) (lf 68727732084829) (lf 16643981424))) (node (node (lf 6493974569610265067656) (lf 35737953558569) (lf 67626206978123) (lf 105563317338136)) (node (lf 121506572230797) (lf 851282596235411612) (lf 106993846205060452603936802) (lf 15369355310)) (node (lf 1482925) (lf 14564270217) (lf 62129386946608) (lf 133054732320846)) (node (lf 96768768655502) (lf 133605361361107) (lf 2040001) (lf 96768768655502)))) (node (node (node (lf 1630351) (lf 797232803100295312) (lf 52232775721031) (lf 3309875)) (node (lf 30238650327059) (lf 136902151184565) (lf 68725987057749) (lf 117658213859356)) (node (lf 3468267126078467915790) (lf 12953559225) (lf 1044962122311188646) (lf 136351656640566)) (node (lf 15637749927) (lf 14832771277) (lf 134706483601589) (lf 136354072559706))) (node (node (lf 5033385995) (lf 12416622771) (lf 53332287348809) (lf 3309933)) (node (lf 119309428007049) (lf 103916399648939) (lf 1008927826794610844) (lf 548894)) (node (lf 53328528777233) (lf 1745101) (lf 1925227) (lf 12885450816)) (node (lf 102266259734699) (lf 936862535504150670) (lf 136904835801273) (lf 1015909))) (node (node (lf 113811198713999) (lf 101717107957927) (lf 136904298930389) (lf 15369109520)) (node (lf 12483526811) (lf 68723839311917) (lf 436900847076114464) (lf 15033172003)) (node (lf 123708011454609) (lf 15503843527) (lf 68727060930667) (lf 15435874371)) (node (lf 8707709976289488486540) (lf 123709085573265) (lf 68727731888189) (lf 16644014200))) (node (node (lf 7674638256168252850312) (lf 66524279136281) (lf 4501428942933745877018) (lf 123155503644696)) (node (lf 121508719730837) (lf 4362592303) (lf 128658297356515) (lf 133052584837166)) (node (lf 1368103) (lf 58829979639883) (lf 549502933931933746) (lf 123159664394326)) (node (lf 62125695688749) (lf 133055538430163) (lf 3187075) (lf 62125695688749)))) (node (node (node (lf 891803995751956616) (lf 92487031319405306755432466) (lf 423386749323493398) (lf 3178821)) (node (lf 14429659287) (lf 136901614182553) (lf 68725987057693) (lf 15369207836)) (node (lf 35736342749213) (lf 12953526449) (lf 1908841) (lf 113262180548666)) (node (lf 12416524425) (lf 14832738445) (lf 2039929) (lf 126458870415456))) (node (node (lf 112711552966797) (lf 12685090997) (lf 53332287332377) (lf 83572547584016)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 6510338079) (lf 15033171998)) (node (lf 53330676293657) (lf 1630279) (lf 549498535348355114) (lf 123158187999296)) (node (lf 4094042157) (lf 1712209) (lf 8389615707) (lf 133056342933606))) (node (node (lf 114908697059469) (lf 101167352135846) (lf 123709622395033) (lf 133050571571216)) (node (lf 33537319477275) (lf 106115557187765) (lf 15101305041) (lf 102266258800686)) (node (lf 352291) (lf 7047094345) (lf 130307900154029) (lf 1015875)) (node (lf 279249568330465294) (lf 1008921229322190992) (lf 563017031416119356) (lf 279249568330465294))) (node (node (lf 5570224147) (lf 66524816023577) (lf 121510733439131) (lf 10201464856)) (node (lf 8117414157133615939732) (lf 4228341791) (lf 958565) (lf 105565330604086)) (node (lf 11745435815) (lf 129207314784459) (lf 134706483585203) (lf 128657222615126)) (node (lf 62125695688721) (lf 14564368595) (lf 3326211) (lf 62125695688721)))) (node (node (node (lf 11342651529) (lf 133603213631667) (lf 118211661586583) (lf 3342661)) (node (lf 1253401) (lf 1531963) (lf 121510733455517) (lf 133051376877596)) (node (lf 53328528793625) (lf 581699) (lf 66528037642313) (lf 12483076154)) (node (lf 1400875) (lf 52232238784583) (lf 66527433523256) (lf 136354475212896))) (node (node (lf 25840603766799) (lf 16443220149) (lf 136903762043093) (lf 100065222246416)) (node (lf 32437673631771) (lf 1548349) (lf 6376054863) (lf 15704342558)) (node (lf 106113677893785) (lf 118211393167559) (lf 130307900137643) (lf 12885819456)) (node (lf 11611234445) (lf 62128917192783) (lf 8255332411) (lf 133056611369066))) (node (node (lf 114908697043081) (lf 100617260679318) (lf 8265118743802991411352) (lf 10200793112)) (node (lf 86322065875085) (lf 103916399599773) (lf 15101206689) (lf 117659421818926)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 62129722695729) (lf 15369617486)) (node (lf 97318524477583) (lf 63228026216531) (lf 1007679) (lf 97318524477583))) (node (node (lf 117108525703317) (lf 136901614297269) (lf 120960977551514) (lf 10469228572)) (node (lf 18144022454287) (lf 1581121) (lf 2007269) (lf 119858981978166)) (node (lf 15503532199) (lf 128657491853515) (lf 134156727763122) (lf 14362312790)) (node (lf 106114751783085) (lf 14832836821) (lf 3178789) (lf 106114751783085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8a3e8c3e90841 0x1b623e9c64d03ee 0x190a3eac1f703fa 0x1f563ea863d03ea) (w 0x1f5e1df84b50741 0xec23ecc3610669 0x109a3edc3b506b2 0x1f542b347dd812e)) (q (w 0x1f8601f81d48fbf 0x19da3f1c1710a11 0x1f963e3879b0876 0x13c3f3c3c90761) (w 0x1fae0fe830a8fd3 0x118a3f6c26b0b35 0x13b428547ef86c2 0x1fce00584268fe3))) (q (q (w 0x25c21447f58766 0x1fe622583348fef 0x1b523fdc5190b31 0xc2a3fec2ef05da) (w 0x12dc26847ff84ee 0x17142f14801824a 0x2016178810c9007 0x201e36083c50c75)) (q (w 0x91a404c00d0765 0x1412405c2ed04d6 0x2c1da480d82de 0x20461bc847a901f) (w 0x11ea409c18f0a59 0x2c1d9481587d2 0x20661c387d8902f 0xf3419a481b8766)))) (q (q (q (w 0x6b40f4481d8792 0x74a410c181103f 0x87c12c482382e2 0x209e0c0825c904b) (w 0x7d41854829812a 0x20b60fa88229057 0x20be35381ad0d55 0x1672418c4310ff5)) (q (w 0x145c2cc483384c2 0xf1409a84d0906b 0x1bdc17d86ac906f 0x17042e1871a9073) (w 0xbac17686f49077 0x20fe065810a907b 0x95a40dc81b0769 0x21060be85130332))) (q (q (w 0x1ad23efc5190fbd 0x1ada421c4b1096e 0x210e4218781097a 0x1aac422c1a103a9) (w 0x48432648478d4e 0xbac36b4849824a 0x10c4268484b85de 0x213e0c28512909b)) (q (w 0x15ea428c3cf0765 0x214e1f284250802 0x165242ac2c30609 0x7d40e948578476) (w 0x162416285d690b3 0xd641b08426858b 0x217628c850690b7 0x43242fc5190b3d))))) (q (q (q (q (w 0xbec08f88618112 0x2196117822090c7 0x1a4434683790d35 0x21a60c1850c90cf) (w 0x1cb2435c2f10611 0x5b2436c74505b6 0xa1c058486f851a 0x21ce175830890e3)) (q (w 0x1aaa43ac4b90d69 0x16dc396487785e6 0xf2c19a48798e36 0x21f61a583ac90f7) (w 0x21ba43dc49b10f5 0x11043fc486f8526 0x1cdc25987328ff3 0x22061e3833490ff))) (q (q (w 0x1dfa441c7390e62 0x1d62442c6c70982 0x1cca443c6b10982 0x1aca444c6ad0982) (w 0x221c445c4c3097e 0xbac17b86ac910f 0x1bf4135877c911b 0x60c12f488f8e66)) (q (w 0x1bf4218870e9123 0x9ac3cf48938e02 0x5b244ac7010e6e 0x1ec4379889783fe) (w 0x226e2d985d89133 0x180c10b85f30c19 0x226410186f28be7 0x18363b9816c8c07)))) (q (q (q (w 0x5b244cc617064d 0x17e4302489d8f62 0xbb435445f982be 0x130425986b68c0b) (w 0x228627f857c913f 0x6b40f148a389f2 0x229e17c86d8914b 0x1512454c1ad0a8d)) (q (w 0x12cc26748ab89da 0x101c0778084915b 0x43435348af847a 0x1a9c26086de9163) (w 0x1aec26087729167 0x1c942e28788916b 0xbdc36b483b9076 0xbd435548b78d4e))) (q (q (w 0x1a9a17ac8b705fa 0x1aca45cc6dd0986 0x12f43b6487590ea 0x144a43ac8750982) (w 0x60c0f448bb8306 0x1b0c10f86aa917b 0x22fe36385b30b72 0x230616182c10d45)) (q (w 0x1bca461c5b30bc5 0x1a9a462c68305a2 0x1b62463c6ad05de 0x231e46382f105fa) (w 0x232636284bd0f1d 0x232e36284c30ed1 0x233636284c10ef9 0x233e20380e30109)))))) (q (q (q (q (q (w 0x227c3b784b70d65 0x1e5c25b86bc913f 0x1b0c27286be91a3 0x1e74272879891a7) (w 0x21246ac8d3096e 0x12dc3ca48d78466 0x128407a48d98d76 0x1a4c060878091b7)) (q (w 0x13e427f857a91bb 0x238617e81d691bf 0x238e16b8219056d 0xed41b0838707b5) (w 0x10c437848e58766 0x12343c048e78dbe 0x151a474c6930f42 0x1572475c1bd0396))) (q (q (w 0xf6a476c4fd0722 0x1672477c32b065e 0xd3c1d948f18b0a 0x23d6168830691e7) (w 0x23de0b081670535 0x23e61b683dd0901 0xaaa47dc4350b39 0x14642b048fd842a)) (q (w 0x5840b3829891ff 0x240e1a680169203 0x241637f81710f0d 0x1752483c43b0b39) (w 0x8542b749098a9e 0x243610982b69217 0xdaa487c34d0769 0xedc1d949118332)))) (q (q (q (w 0x8bc11b82b89227 0x245e0cf81d8922b 0x1b1248cc5170b35 0x1044124491b8b0a) (w 0x10462f085dd0ae2 0x1cf248ec4030109 0x1b1a48fc7c104d6 0x17b4000491b9236)) (q (w 0xf142b245ed8bde 0x241e13789068bdf 0xeca490c54f0bb5 0x16142b849238026) (w 0x249e137824a924b 0x12ba494c1bb0365 0x7ac184492b87f2 0x24be1098248925b))) (q (q (w 0x92a498c2bf060d 0x9ac33d493382de 0x139429c493584d2 0x1b5413586d8926f) (w 0x24ee137859c9273 0xed2278c4f909e1 0x1614208493d86f2 0xf140fb85668823)) (q (w 0x12d425b86b0927f 0x1d7426186b69283 0x210c1bc89419282 0x251600a81e69287) (w 0x15924a3c1ad03c9 0x12dc337494983ea 0x9ac356494b8cbe 0x1c0425b86a8929b))))) (q (q (q (q (w 0x254610a8572929f 0x7524a9c54d0ac9 0x25562f086e30fa6 0x9224abc17103ad) (w 0x256e13789598112 0x257637184b70d4d 0x257e3cc84b70d7d 0x25860de81c303c9)) (q (w 0x11ea4b1c18b03c9 0x82c033496587ce 0x25a6102806a92cf 0x188a4b5c213048d) (w 0x126443d46238c6a 0x25b61bc848090f7 0xae24b7c5170b3d 0x17843f549319262))) (q (q (w 0x1bb40f986548fd7 0x25ce21a859e92e3 0x25d60e881f512e1 0xeca4b8c7d512e1) (w 0x9bc3a1497789be 0xcfc21e833492f3 0x109a4bdc429084a 0x2064404497d867e)) (q (w 0x54213842907ee 0x202639c80111112 0x1cc240cc4c30d59 0x341da88191012) (w 0x20643984809802a 0x1202404c80912ff 0x153c2b2498187d2 0x1cc41e588829307)))) (q (q (q (w 0x261e24d847e930b 0x11ea4c4c49b0669 0xb1c344498b8936 0x263e28c859a931b) (w 0x444c8c0150851 0x26561ff83349327 0x265e1c7885b084a 0x26660068015075d)) (q (w 0x10924cdc015084d 0x26141d9499d86b6 0x59c108499f8e62 0x268e21e84269343) (w 0x269621e84430669 0x984137825d0ded 0x26a61a68428934f 0x26ae39a84bd0d59))) (q (q (w 0x240a4d6c5150e75 0xd3419a842706ce 0x26be1b9873907c6 0x26c639b84b70d59) (w 0x202439c89af12f6 0x206640c873106e6 0x222222ac4550669 0x1cea40cc9ab1032)) (q (w 0xdcc4d54937926e 0x1ce44448427134a 0xeae4d888190756 0x25fa40cc1610539) (w 0x23c43a243ab8756 0x26ce1c4847c935f 0x199c3a189a7135d 0x109c2158447088a))))))) (q (q (q (q (q (q (w 0x10a440483e90e82 0x20264d589b11112 0xec24d3c3f90669 0x20241d589b5801e) (w 0x12644c443ab92fe 0x26de2c2859a92ff 0x25ea4dcc21103cd 0x1cc44c283c707c6)) (q (w 0x222425e84c30e6a 0xeae1d587390d5a 0x1cdc25a834d0e61 0xeae1d5887f1012) (w 0xaf2404c1710a09 0xdcc1d7487f8426 0x110c21e89a51106 0x1ce400580130842))) (q (q (w 0xea421048838e62 0x1ab4261888292f7 0x267a441c9b10756 0xf8c356800b0986) (w 0xeac4d88883083e 0x220e28c85628757 0x1cda1d5c3ab1355 0x138c29949858bca)) (q (w 0x26ae2ee85da933f 0x15821d5c3ab1111 0xf2c44048898a9e 0x21162f088449103) (w 0x16524d8c5191011 0x87c12f49bb847e 0x26fe28c8566937b 0xaea4e0c21f0579)))) (q (q (q (w 0x12fc36f49c385b2 0x12e437049c58dba 0x12e433649c78dbe 0x5c433949c98cd6) (w 0x13be27c84ee9397 0x273636e84b50dc5 0x12a6254832f0955 0x1092255c3c509a1)) (q (w 0x1fe43ee49cf87d2 0x2746202857a8fbb 0xc1a4e9c3e708fa 0xde41d649d58bbe) (w 0x1b744ecc88113af 0x1b9c27686e90676 0x10cc26649db866e 0x267421449dd8bba))) (q (q (w 0x15ac2f9815e933b 0x1774084422d845a 0x17ce4d984808ad7 0x26ce260808b0211) (w 0xaaa4efc21f0b01 0x144a4f0c2f70586 0x11ea4f1c36306b2 0x1ff42f149e586fa)) (q (w 0x27a61df83a293cf 0x27ae2da854f0a65 0x27b606582f70211 0x114622b84510669) (w 0x11c222ac44f08a9 0x27be2e0836f0182 0x27c611a823f056d 0x167a4f9c0410215))))) (q (q (q (q (w 0x19724fac5190876 0x1b24fbc637022a 0x10a24fcc0710006 0x122423849fb8696) (w 0x258c0f449fd8b6e 0x26d64da83ac92c7 0x1b824ffc21f0af9 0x16cc2db86ef07d2)) (q (w 0x280e2c5852c9403 0x105a502c3bf0ac1 0x24bc2bf4a07811a 0x2826020810c925f) (w 0x105a505c0411009 0x47c4d94a0d8126 0x28460498108941f 0x16dc3794a1385f6))) (q (q (w 0x133250bc5e3142b 0x12242664a198876 0x133250ec6f31437 0x4643414a1f8906) (w 0x288e08f86609443 0x1332512c4890ba9 0x28a608c8a27892e 0x28ae2c18a250de5)) (q (w 0x28b60bd828704b9 0x2da515ca151455 0x187c19340818102 0x28be2dc85e28c3f) (w 0x422518c0190161 0x288605e80cd1442 0x1b52519ca0d0d4d 0x542864a3585f6)))) (q (q (q (w 0x280c51cc50b146f 0x13b42bd855d02c2 0x5842954a03865e 0x1fec3764a3b8aba) (w 0x28fe28c8502947b 0x2643304a418dda 0x291652086e89487 0x132a4acc2fb12b1)) (q (w 0x14645024a478912 0x292e2db85e29493 0x179c36c884b0bc5 0x1b5c2e284bb149b) (w 0x29462f286e2949f 0x294e36c87fd142d 0x29562a68a490dd9 0x1b7425d85e914a5))) (q (q (w 0x295e2f486d894a7 0x15ec52cc4e31489 0x2976271850294b7 0x157428c81c10a96) (w 0x297e19786e70dda 0x295a51eca3d0dd1 0x295e10f85e31096 0x2752530ca490db9)) (q (w 0x47c35349d5822e 0x198424484cd14c7 0x26942208a658dc6 0xcbc373809b084a) (w 0x1084009842494cf 0x9bc4ac86a694d3 0x11043308a670daa 0x15fc109843f0de2)))))) (q (q (q (q (q (w 0x10ac2588a690802 0x1b9c53489a50dc6 0x160c51e4a67865e 0x1332535c58b0de2) (w 0x179c36c4a6d826e 0x114c3308a6d14df 0x26640a483da94e3 0x17ac141825d063a)) (q (w 0x28b40b681c70396 0x29c42308a73812a 0x1186371832f0dce 0x1984538c28b0b61) (w 0x1b640b08a6d0a56 0x29b637385e70aba 0x29cc3308a631439 0xcbc373846114da))) (q (q (w 0x1b844e386e30912 0x295452786f088c3 0x1ba437184610dba 0x29ac2bf821f0436) (w 0x2782230c6e114ce 0x17a436c86a70196 0x87c36b84610b6e 0x1b84535857f0426)) (q (w 0x26d41db84ca88c3 0x28764f386d893c3 0x29543788a4f8bce 0x16dc24489e10dba) (w 0x17a43ef86f094ab 0xedc1e786ed0bca 0x1b8c5298a63936a 0x299c4e3846114aa)))) (q (q (q (w 0x293a230c6e90dc2 0x28ec2d84a538b6e 0x162c3308a530516 0xcbc37388e70866) (w 0x28ee2158a670dbe 0x298c36e833b14bd 0x1bc2529c58b0de2 0x1b7419d85e51482)) (q (w 0x294c2bd84e314c6 0x1b8c3748a670dbe 0x299c4e384611476 0xd3440744618dc2) (w 0x29243784a3b9352 0x294e51f86f09483 0xed452ac3370a05 0x14644da83db009a))) (q (q (w 0x118623086f294bf 0x28962db85831449 0x287652b85e91439 0x16dc53588e70dc6) (w 0x162c53486f3138e 0x14ec2bd85810802 0x1332230c6e108c2 0x1a0c2f386d90262)) (q (w 0x1bb452f8a6094af 0x295c378854d0dc6 0x295e37184b30dd2 0x1ff412480930d4d) (w 0x16c4130828b0daa 0x157436c81610a56 0x198410986e70bce 0x138c52b88e70866))))) (q (q (q (q (w 0x29a42bd857f0dbe 0x12641ff84050dc6 0xcbc23d8483093e 0x28bc36b4a5788c2) (w 0x1bc44738a3c94bf 0x166a51ec5830b16 0x212c5174a619272 0x1464530821f0dae)) (q (w 0x1b8c2f486ed0db2 0x1bc437989c5147a 0x160c200858b14d2 0x14ec1bc857b0b02) (w 0x1186374846114ae 0x167a51ec3b70ac1 0xad40d74a5784de 0x298e15b86d694c3))) (q (q (w 0x11863738a0308c1 0x15ec501c5830ba9 0x1ff45374a678de6 0xcdc5278a5294d7) (w 0x294e37486ed075a 0x294c36e8a4f1481 0x972520c6e90dda 0x29b600a8a538026)) (q (w 0x1b745248a4d0de1 0x1bb4520821f136a 0x138c25885b70dd2 0x1b5c4f885949483) (w 0x1b542f182f314d6 0x280c2bf42f38dce 0xe2c2a68a671482 0x1bcc24485b70722)))) (q (q (q (w 0x280e3738461066a 0x132a520c3bf0ac9 0x16dc50e4a4d8856 0x26d436e84bb0de6) (w 0xe2c1c88a030dc6 0x287623086e7066a 0x95c533c01104b1 0x179442b82f314e7)) (q (w 0x28742bf85810a7a 0xe2c4da86dd0976 0xcd437985b70722 0x280c37186e708c2) (w 0xbec10f86d485e7 0x11ec3704a0385ea 0xcd41ca838b05e6 0x28e2179c6e708c2))) (q (q (w 0x5b42ca8a1d8a4a 0x13b42bd8581046a 0x118419a855705e6 0xb0c15442f38dce) (w 0x179c0cf86d905d6 0x15e410f854b0dae 0x1a9a230c2f30426 0xb0c5314a75824a)) (q (w 0x15f429e85db057e 0x11842f386d9144a 0x1bcc2db8489149e 0x1b72230c4b10a9a) (w 0x26d229ec9b5140a 0x146450286dd147a 0x153437684610de2 0x1a0a230c6e30dd2)))))))) (q (q (q (q (q (q (q (w 0xafc05e80d701ee 0xcec20940d78222 0x298e10f884a944b 0x1bcc2db848908d9) (w 0xf74258846106da 0x104a230c6e305e6 0x2545274a778966 0x7c0668085016e)) (q (w 0x152c0b68297035e 0x11fc25985750b1a 0x10cc330842b072a 0x26d436e833b14ee) (w 0xcd41c8838b0aae 0xf7437486e707ce 0x118437083e90dbe 0x279a527c6e305e6))) (q (q (w 0x1b7c2f386d90966 0x1b8437183e913cf 0x293c53882f308c2 0x145c21986610856) (w 0xcec1ee8a770ac2 0xe444da86dd077e 0xcd437686e30716 0xfa436f86e707ce)) (q (w 0x1ba417984610dc2 0x4642674a4f8a9a 0x3343538683092e 0xefc52785b90dae) (w 0x1b7c25989b50dba 0x11fc376839107d2 0xcd437983950716 0xbcc23086e107ce)))) (q (q (q (w 0x14f2527c6e30dce 0x1bb452786f10a32 0xf9c19a838b0722 0x1b9c37184610dc2) (w 0x118637482f30a9a 0x295c36a453d8bca 0x295e0a58660949f 0x29c62f488c70bc5)) (q (w 0x1b844da86dd0976 0x185a500c3e91402 0x185e193862b0c6a 0x18f453bc3c30ac1) (w 0x10d427086610296 0x1b744e28a250856 0x1bcc50086df136a 0x15341c583950722))) (q (q (w 0x146423082f307ba 0x1ba429e86f10dda 0x10d410f8a4e9403 0x50407d866101a6) (w 0x11b42be848d0d06 0x14644da836d0a76 0x1b7c1fd83fd0dda 0x14f437883e5138e)) (q (w 0x16dc27083dd0dd2 0x72c1f386e10de6 0xfdc1fc855d039a 0x280423082f3066a) (w 0xdb4236453b8dce 0x138c341854b091a 0x10d43308a3f0282 0x14ec36e833b0826))))) (q (q (q (q (w 0x1bcc2ae85b70382 0x271c36f86ed09c2 0xfe41f386e107ca 0x2804373833507ee) (w 0x1ba4230853d0de2 0x146451e82f307ba 0x14f4378854d0dda 0x52c31e44618dd2)) (q (w 0x14f60c8825c8a77 0x132a500c28104ad 0xdb42a54a4f877e 0xcbc2ae846d0382) (w 0xcd42ab816c94f3 0x143253dc3fb0b1a 0x287453d4a7d82fa 0x118427682f30dce))) (q (q (w 0x145c1a8850a94f7 0x21f436e83bf0ac2 0xcd41f5838b0722 0x1184276854d0dce) (w 0x16dc2448a7905e6 0xf7437384650962 0x1bb423084ed05e6 0x152c530847e94f3)) (q (w 0xcd41c583950aae 0x1b84530c4ed07ce 0x13b453d8a790afa 0x1b9c17986f308c2) (w 0x18641934a7994a2 0x5842968a388c33 0x29fe28b8a3894f7 0x1452540c34f0a29)))) (q (q (q (w 0xbca409c50b1026 0x204c1a8846507d6 0x29e423086e709da 0xcbc53d855c9507) (w 0x118437384ed1506 0x14b451b4a8394f2 0x29842be859502c6 0x204c54186e107ce)) (q (w 0x13b417986e714f2 0x2f423742f388c2 0xefc5268a6888c3 0x291e2588a46949b) (w 0xdd451d4a61877e 0x288e51186a694f3 0x292a537c13914dd 0x298436e4a838962))) (q (q (w 0x1bcc534842b0dda 0x2986373833514f2 0x2932542c2fb0d4d 0x120c51d86dd139a) (w 0x2984370837708f6 0x1bb43738335098a 0x169c12c4a4d94a2 0x2986145825c8b4f)) (q (w 0x132a543c0890211 0x279a544c3bf0966 0x6403449e78b6e 0x1a9c0498a209517) (w 0x2a142f185b90dae 0x12cc4f386e10be6 0x1b5436f86e7066a 0x28861ba89b493cf)))))) (q (q (q (q (q (w 0x2942542c3351102 0x262a4f3ca4d13ce 0x2a36370898b86ee 0x231a4f3c9e70de5) (w 0x12cc2f18a8f8bce 0x962548c5b70dbe 0x2a561458a93812a 0x1a9c08c89b30cc2)) (q (w 0x178c2dc86d7043e 0x2f436f84b3151e 0x1a0c37383350be6 0x1b841bb847b0942) (w 0x293437383351522 0x279e3798a5113ce 0x15fc04d885704b1 0xcd2526c2f5043e))) (q (q (w 0xc9a528c6e714f2 0xddc23d4a798c3a 0x120c24486e1151f 0x2734534842b149e) (w 0xcd43718a510dba 0x1982528c6ed0dce 0x12f42f14a9184ee 0x2a6617d8a978b6e)) (q (w 0x1a9c54c8a4d0da9 0x8d42ca4a4d8dce 0x1bc254cc57b0b02 0x293454b4a9b948a) (w 0xcd45288a8d0d4e 0x2782526c9e70dce 0x122452786dd06ea 0x278636f84b911ce)))) (q (q (q (w 0x1b74528c33b0a05 0xcd44f086e3150a 0x1ba437686f10a32 0x1b9c4f38a9909c6) (w 0x293a4f0ca4d0dbe 0x1b8c36e89c511ce 0x120c1c7849b136a 0x2784370837708f6)) (q (w 0x1bb43738335149a 0x4a418349e193ce 0x278437949e784ee 0x293602083a293c3) (w 0x29a2546c489099d 0x29bc2674a9d887e 0x298e5318a6a94df 0x1bcc36c85b70bc6))) (q (q (w 0x2a7423289c70bce 0x29ae4f0858b0afe 0x151c24082b514bd 0x2a8619d87d6953f) (w 0x2a7c1b683790dba 0x162c2bf8a630de6 0x1b6454e86df0966 0x17942f386e30dda)) (q (w 0x1ba41798a6b0dc2 0x12245444a6393c2 0x2a2621a859894d7 0x231a2a8c5510ac1) (w 0x280c3534a9d829a 0x294628c8a509407 0x29a2205c07f0815 0x27344e28aa3887a))))) (q (q (q (q (w 0x212c10f87fc939b 0x2a9636c85e31097 0x2a9e2bf8a031495 0x1bca554c3b71369) (w 0xdec2a14aa7954e 0x1bcc2db8a709557 0x15540dc85d8955b 0xc9c30e86290c5e)) (q (w 0x29ac26583bd0772 0x14bc37286db0dba 0x17620dcc4890b6e 0x16dc26689fd01ae) (w 0xdb455440d78912 0x6e424480d70996 0x2ab437188e71456 0x160c20484050de6))) (q (q (w 0x298c4f083f3154e 0x2a8c4f040d78dbe 0x10ac3fc8a648373 0x278419786e714d2) (w 0x1a9a06bc0d70372 0x9dc52141b9946a 0x29a21dcc6d91272 0x35c37943bd8802)) (q (w 0x1b7419d8a5a81af 0x1ba424c83f39022 0x29242e887fa8aab 0x280c54f45d1949e) (w 0xbcc2e886dd06f2 0x1b8c473857f0dd2 0x35c37086df0aaa 0x1bb453189e10de2)))) (q (q (q (w 0x14ec27045558de6 0xc1a29dc3b70786 0x51413b88c5118e 0x138431e86610222) (w 0xe841db83c30a76 0xcec2f486ed0db2 0x1f5c376453b8dd2 0x1b7419d853b0dc6)) (q (w 0x101423d881106da 0x298c37889e10aaa 0x1b7c06b86e10dd2 0x10041ff83f28a77) (w 0x278437486df0a76 0x35c3708a630de2 0x280c08f810887e7 0xcdc21480870d4e))) (q (q (w 0x11f433080bd148a 0x1b9c53483ff0ff2 0x1b8c53186f1065e 0x35c37083f31546) (w 0x15ec271857f13c2 0x14ee1bc8a3a81af 0x35a2aac3ff14d1 0x35e4f083f3077a)) (q (w 0x12cc40884990dc5 0x2a8c1f9c6df138e 0x14ec37045d1939a 0xfcc2e886e30962) (w 0x35e4f080d7139a 0xae21f9c4991021 0x29ec0d745d185b6 0xd3c1bd847d056a))))))) (q (q (q (q (q (q (w 0xcbc202858b1026 0x187637385810af6 0x1b9c30e85e51531 0x35c45584ed0a86) (w 0x239c41a461d85e6 0x160c53486f11472 0x1b8c2bd858b0802 0x20d61a584208c5f)) (q (w 0x187406b84ed0c5d 0x204c19b87d68c5f 0x273636e86ed0dce 0x15ec4e685a11471) (w 0x1b8c317833506ea 0x150c1b686e70c3a 0x35e17980d709da 0xc1a30ec14f118d))) (q (q (w 0x9a4185462f84ee 0x27862f488c6939b 0x1b842db89c70bc5 0x1642501c9e10de6) (w 0x13fc2c9459189fe 0x215e27f88568b27 0x14a22cac4ff0b29 0x13ec293452989f6)) (q (w 0x14ae27d852a8a4f 0x1572296c4fb0a59 0x13f42ac455d89fa 0x156e27e855a8ab3) (w 0x26ea4b8c2ff12e1 0xbfc46349bb880a 0x68e0ab81a29457 0xdc2162c5b90589)))) (q (q (q (w 0x55c0d243718642 0x6960ac821682af 0xf820aac15502e5 0xc7c19e41738646) (w 0xcf60ad84e8842f 0x13aa1f0c15b09cd 0x12dc43144e782b6 0x13ae25e89ec89d3)) (q (w 0x27f2431c0951459 0xbac42a49ed8962 0x8b627b822c90ab 0x256a27bc2f5108d) (w 0xbec124484785f6 0x256e25984168493 0x13424fec5b708d9 0x130c4f94a2d896a))) (q (q (w 0x286e2588a1a93e7 0x11ba51ac4b70211 0x10cc50344b18962 0x22c645c88b0940f) (w 0x22fac5f50001 0x17c400045f78bee 0x17c62ff815e8003 0xc9a0afc60102bd)) (q (w 0x18d431543278c36 0x180631a86068bff 0x57a000c6330001 0x18cc30c415f8c66) (w 0xc9e31883268c0f 0x29e22fac6290be9 0x185430546198c52 0x184630a86108c17))))) (q (q (q (q (w 0xcf22fbc6150bed 0xc941f0433d864a 0x139e19284e687c3 0xf8219ec4f50679) (w 0x13d427343e189ea 0x13ce27c84f289cf 0x284a27ac4ff1375 0x12d44f446158982)) (q (w 0x8b60ac822c8c37 0x2832314c12313e5 0xf9c501462b8982 0x1b9c06b833507ca) (w 0x18ce25e86a68c63 0x18d61db83d10fbd 0x26ee37086331559 0x150c27185e51535))) (q (q (w 0x1b7c2a189db06ee 0xbcc4dd83e906ee 0x18c6318832f01ae 0xdec1a785e51025) (w 0x8824ddc33507ce 0xd441f549db830e 0xddc2f2881313d3 0x35c37389bb065e)) (q (w 0x18c417984ed0a86 0x214c1dc859a8c63 0x212c28c85e3138e 0x1b6437686f10b06) (w 0x17a42f285810af6 0x1b9c19a86e909de 0x18c437586e10b82 0x17a4552857c8773)))) (q (q (q (w 0xee41f283fb138e 0x1bac27786e10b82 0xee637383350c62 0x1b6442588b30bc5) (w 0x1bcc2da8a690bd2 0xf9c2c0857b0802 0x13bc37383350772 0x178a1dcc6310dd6)) (q (w 0xdbc236484b8b82 0xae40de81b088db 0xb0c4394853857a 0x280e1b784729377) (w 0x178a2fac5f50c1d 0x1b842e089e10c66 0x1052307c6310dd6 0x290e3538a0d8126))) (q (q (w 0x178a524c3731369 0x18d45158a49138a 0x1bb437885b507d2 0x179436c86f31532) (w 0xee4197860f0bd2 0x1bac37484ef0dce 0xfe44e843b98c62 0x15f41fd85808c1f)) (q (w 0x274604982488c6b 0xeb2515c36f13d5 0x27943704a5b86fe 0x1b744e284bb07ca) (w 0xf9c1f289c6938b 0x128c46285da938f 0x1bcc2a785b50906 0x298e27189ea8bb7)))))) (q (q (q (q (q (w 0xc22532c2cf0bf1 0x29c2535c7d5118a 0x18c437586f30b6a 0x1bac2ed89c494e3) (w 0x22cc21e88348bb7 0x1bb453889c70bb6 0xee431885e90db2 0x27ba1dcc6e7066a)) (q (w 0x1f543ff448d891a 0xf0c52645db8cc2 0x27160c3825c8c63 0x15fa4e3c1990a59) (w 0x44c4d949ef87ba 0x26ce08e89b2949b 0x178a53cc0930219 0x18cc3704a7b8b6a))) (q (q (w 0x2a6e1a884288c67 0xfa423d83731171 0x29c4319849b1166 0x13942b643b98772) (w 0x2a7e137859a94e3 0x27f2552c4e30ad9 0x15342b049fd86de 0x5042ed86d8954f)) (q (w 0x7042ae45db828e 0x150c556c54b1553 0x2ac651286e8955f 0x11fa512c3df1449) (w 0x16143fd4ab386f2 0x2ade1ee8412956b 0x1bca55cc5bb0bc5 0x9841854abb9186)))) (q (q (q (w 0x2afe00983b4957b 0xee437789e11575 0x2b061f18a6893c3 0x178a561c4791369) (w 0x153c2eb4ac58b7e 0x18cc56088b2958f 0x18cc21e88b28c67 0x22c086463393c2)) (q (w 0x2b0605e847e93c3 0x2b261ee836d08f5 0x1852565c379155d 0x21c0844acd817a) (w 0x51408885da959f 0x2b4604180fc8bb7 0x5b2569c00f0851 0xd444094ad58dce))) (q (q (w 0x2b660cf88aa95af 0x96256dc4e30add 0x13b454c4add84fa 0x2b86276854295bf) (w 0x5ca571c3450a25 0x1de209841700ee 0x189c06b8353064d 0x1b94209807707ba)) (q (w 0x35a03bc6ef0db6 0x5ce373833507ce 0x1fda193c3490fe1 0xac1b8462786a2) (w 0x1a2015c3a50742 0x25c51147f7871a 0x2b9604d8a9a9447 0xfa45344ae787d2))))) (q (q (q (q (w 0x2bae1bb817295d3 0x35a576c3450841 0x2bbe3738adf0656 0xd143f883650841) (w 0x10ac5344af181ae 0x2bd62c2890895e7 0x178c37785b30de5 0x704194855c95ef)) (q (w 0x13b4570854b05e6 0x61c52186d495f3 0xddc0b983490a2a 0x1b7c57783dd15f2) (w 0x290e57b84ed11ce 0x271a577c3490a29 0x1454286825d0692 0x2bf61df84d095f7))) (q (q (w 0xc1a57fc96f0a25 0x16d43794b0184c2 0x178c5218b038dd6 0x1b5c2dc86f29487) (w 0x35c1958594960b 0x15fc277854113e2 0x1b524f8c21f13be 0x1a9c08c89f11426)) (q (w 0x11ec05e80cd0d06 0x2bdc5218b0508fa 0x29ca4f8c5e30dbe 0x33415c4a1390ae) (w 0xcac2bf84af09ea 0x1b5c06b821f0652 0x1bcc2da85b90dd6 0x28ca583c4c5160b)))) (q (q (q (w 0x1ba458386d50676 0x2bdc36f88e71486 0x16524f8c5e313e2 0x2adc4f84a33847e) (w 0x1b7c52186e90676 0x285437049f191ce 0x27c62f189f1142b 0x13b457083891555)) (q (w 0x2c1e1a884269487 0xaec584c2310445 0xd1c19a4b0b857a 0x288c51a86a6961b) (w 0x35c1ad8429010e 0x288e05e85c30dd6 0x35c1ad8acf0851 0x1a0c08c80bd15d2))) (q (q (w 0xfa423e86a7019a 0x11f451186d71606 0x178c57b83e915d2 0x9bc4fa46d793e2) (w 0x108422586611447 0x2a642718a45066e 0x35c578832b0dd2 0x2c142da86d50dd6)) (q (w 0x131437886e70de6 0x1b5c57b86ed07d2 0x15f236bc9f10bc6 0x1b5c50a49f1843a) (w 0xfb44c546d78bc6 0x9d442a4a15865e 0x157c2cd4a4583f6 0x29ae53586d88abf))))))))) (q (q (q (q (q (q (q (q (w 0x231634188c513cd 0x1a0c36c812d14d5 0x231452b49e78c7a 0x1baa52bc6d913ce) (w 0x1fc43744a6b8a9e 0x15943f88a6a959f 0xd643ef87d50dd2 0xee41db83d306c6)) (q (w 0x29ae0d5855c8fbf 0x167a2edc5db14ad 0x115c5488a578856 0xd941b184e09523) (w 0x2a443ef84e095e3 0x2bc419386e90a32 0x1b6437683b90de2 0x16cc37785b50dd6))) (q (q (w 0x1b5c37185e30de6 0x24e404a80b8864f 0x45c35347df84c2 0x198401287df11ea) (w 0xee437988c513ce 0x1b6424e868309aa 0x152c53585428fbf 0x1bc43ef8326918b)) (q (w 0x16cc37785b70dc2 0x1b5c37186f30bc6 0x6ac15d43278dda 0x17a4193493985b2) (w 0x1542193c6d70dc6 0x176c37843bb8776 0xc9c37686d70dc6 0x22c02088b08aa3)))) (q (q (q (w 0x53c35386610c7a 0xc9c0888551029a 0x1b5c371839d0dbe 0xcdc1a28a58864f) (w 0x1b9c1f487d11532 0xee4221832b0de2 0x176e52586e08aa3 0x1b8c1938af70aa2)) (q (w 0x15c2193c6f30dae 0x21c086455187ba 0x22c61be847e8daf 0x133a4f3c21f04ad) (w 0x124c30f4a59892e 0x128424f833494d7 0x152c1ca8aa89523 0xefc2674af18a86))) (q (q (w 0xac31188989607 0x2c161a384268c47 0x97c12e822f0449 0x112421f8334961f) (w 0x152c2ab81ae9623 0x148c2854b138a86 0x2c5e04d8b06962b 0x2c6622d84530669)) (q (w 0x1f62507c0bd141d 0x11ea3ecc3ff071e 0xdb45504b1b87da 0x2c7e11182b6963b) (w 0x2e2590c08b12b5 0xcac3194b238046 0x2c962768a388c67 0x10822d3c5a70af9))))) (q (q (q (q (w 0x2c9e1f480d706ba 0x2bae2918aeb15f1 0x11ea57cc3bf1111 0xcf2594c3950716) (w 0x2544e246178c2e 0x2cb60c382569657 0xae2597c38f0669 0x29ec3754b31843e)) (q (w 0xfa422480d71667 0x2bdc52586e1064e 0xddc5708ab0966b 0x35c179817307ba) (w 0x10ac1b28b330dc2 0x2cd436f8af71496 0x198459086a685e7 0x2adc21580d708b6))) (q (q (w 0x1ba419d842b0dc6 0x2bdc19382f3164a 0x15fa06bcb350dbe 0x2cca179c58d043a) (w 0x2b3a06bc6f301ae 0x181a22dc3370676 0xac03b8625085e 0x1b6c372852f08b6)) (q (w 0x131c03b402b8ad2 0xae2b4845b0056 0x10bc21683bb0c45 0x2bac374833b149e) (w 0x1bcc36d86e5077e 0x1b8459386df0a2e 0x172c2b040778dd6 0x1bb41df80770777)))) (q (q (q (w 0x1de37985b50a2e 0x133a216c03100cd 0x179c36c83bf14ea 0x116e37683270dc6) (w 0x1b7c249848f0055 0x1bac370845b15d2 0x178c03b86f30b6a 0xc9c37180d7142e)) (q (w 0x87c539402b95ee 0x139c2ff85f080ef 0xc9c2f2802a81af 0x2bc41978b1a8057) (w 0xfdc58d43279596 0xd2c285445b9022 0x181e1ef8412898f 0x2c6a311c3f71021))) (q (q (w 0x7040d746e586e6 0x1fd61a687f4942f 0x29d621380110a29 0x133a558c04d0761) (w 0xc9a55bc3c5025e 0x2ac431e432786f2 0x2405b4ab1878a 0x2a4423f4acf8026)) (q (w 0x188e1ff862295d7 0x26d2593c3410759 0x2b0c23f4b3586f2 0x226a561c3791022) (w 0xea423d489b8b0a 0x2ce61ee8428966f 0x2cee0fc81fb0bf1 0xd3c59ec04d0765)))))) (q (q (q (q (q (w 0x2d061a68426967f 0x26525a1c44d0132 0xfa429d4b458712 0x132c1db8ab08a77) (w 0x1bb401586dd06f2 0x1bcc5258b330dc2 0x162c2bd4ab18dc6 0x176a5a4c3e5168f)) (q (w 0xac36e86df0a76 0xeca2edc6f315ee 0x1341e68b4b8686 0xec41e48172969b) (w 0x5ce1bc804d169a 0x5cc31e83c514dd 0x1bb42f185b70dc2 0x1b8c57b86f30de2))) (q (q (w 0x1bcc599802b0dba 0x5cc21885da82e7 0x1bcc59986e31562 0x176e1ba87e682e7) (w 0x11723f3c41b0759 0x1172537c329065e 0xcfc52d4ab186ca 0x8c41104a5b8652)) (q (w 0x269e1c489a695ef 0x144a5a7c1871501 0x297a5a8c187069e 0xde45994a5f819a) (w 0xac36e86f308fe 0x125c370868314be 0x120c37186f30912 0xfdc1f7417382e6)))) (q (q (q (w 0x142c1b2881294bf 0x2c561a08b149667 0x18f25a9c3910669 0xcfc3e84b558956) (w 0x2b0c26c87de96af 0x16d42db86eb0dc2 0x179437686f10bc6 0x220455d86ef0bd2)) (q (w 0xac36e81730c66 0x2c6a015c6f30dce 0x5ce22a84450936 0x1a0a319c3c514b1) (w 0x50c5aa47df944e 0x14123efc7df0222 0x2b407e4a5989c6 0x2b0e0cf85349577))) (q (q (w 0x2d561b281950a59 0x167a5acc38d0071 0x133a13cc52104f2 0x4d42674521878a) (w 0x13b44094b5b878a 0x79c0c284ee96bb 0xde43844b5f835a 0x2d862db85b50dfe)) (q (w 0x1aa250fca1f08fd 0x67c0ea4b63824a 0x2d9e223842696cb 0x13425b4c2770e1d) (w 0x12d42128b6b8856 0x2dbe0d682bc96db 0x152a5b8c01103cd 0xf241bf4b7389da))))) (q (q (q (q (w 0x179c37b4b75876a 0x109c1fb881a96ef 0x12aa5bcc9a9069a 0x7f41844b7b8876) (w 0x10cc25984d096fb 0x2e062dc86f496ff 0xc22490c5b51241 0x31c2fb4b8383ea)) (q (w 0x128c19a4b858186 0xdd43f44b87894a 0x2e2e08b83089713 0x2e3615d82310579) (w 0x12aa5c7c0cd0575 0xfdc2bd4b918246 0x12c0f34b938802 0x2e5e0d682ba972b))) (q (q (w 0x2e4a5ccc4f10a95 0xfdc1f54b9b89da 0x2e7e00a81e8973b 0x7a24c4c3ff1311) (w 0x79a494c1e71252 0xe1c1bf4ba1801e 0x2e9610e82b69747 0x2e9e2a2838b06f5)) (q (w 0x1c140b64ba98a96 0x2eb600480689757 0x2eaa5d7c04f03cd 0x132a5d8c2e305c2) (w 0x13b45564bb38bba 0xd9419a4aad95c2 0x2e6e2768b9b1472 0x2ed610e858d0af9)))) (q (q (q (w 0x2eaa5dbc17903c5 0x78a5dcc2d905ae 0xe25ddc1e5001a 0x2ef607a80f70392) (w 0x2efe38583c30c7d 0x2eaa238c36f08e1 0x42a5e0c28d0526 0xcd2060c0c1097a)) (q (w 0x87c3ce4bc38682 0x2f162dc85b30e3a 0x2f1e12e85ad084d 0x2f264a0834d113d) (w 0x19ba5e5c5e1060d 0x22561348895089a 0x2c44362891b120d 0x25041b987f91296))) (q (q (w 0x12dc46c889f1086 0x15ec2c18906979b 0x14042778bcd0d86 0x2c4436284791286) (w 0x25041b987f91296 0x12dc46c889f1086 0xd2c4c98afe979b 0x252c1378bcd0d7a)) (q (w 0x11e458887f90d8a 0x250444f88d906e6 0x2f3621584b71086 0x257428b893f0d81) (w 0x13402885130c76 0x227c1a583b5001a 0x2d4a49fc4b71282 0x216e4eb854310b6))))))) (q (q (q (q (q (q (w 0x1fbc41582830755 0x4bc12e8bc704c2 0x3340b8867f129e 0x1b040fb84f703ae) (w 0x134028863b12ba 0x26d41da803d001a 0x257c21388d10bc2 0x24fc1f484f110b6)) (q (w 0x12dc1a689a907c6 0x236444f89411086 0x24fe097867e89ef 0x26d43ec84f708fd) (w 0x227c46c834d084e 0x13de35b88431282 0x265e2148997166d 0xcd41f1855508f5))) (q (q (w 0x2cde46c889f1086 0x11f45e6809b129d 0x2cdc1d484210fb2 0xf8c35b8941132e) (w 0x210c44f88d9066a 0xea64a083c9079a 0xeba4cbc1a10a69 0x2cf259bc34d009a)) (q (w 0x227c1d48b3d869a 0x5bc0eb43a99282 0x2f4604d889e979f 0x10842148bcd129e) (w 0x205c2144bcd913e 0x227a40bc941113e 0x11f25e9c9411476 0x205c3ec8bd3179a)))) (q (q (q (w 0x227c21086b71086 0x250444f834d11b2 0x177448d856c902f 0x2f5e0fe898297ab) (w 0x2f661e285e70756 0x1ada27bc00b09ed 0x1b1c1d4863b17b2 0x23544af8bd50d82)) (q (w 0x227c42183e90d86 0x275a1d4c81707ba 0x152c0e08bc911da 0x227c1f484f10a86) (w 0x205e4a188431282 0x20444eb87d90841 0x250c40b8a3a91db 0x14044a0889f0752))) (q (q (w 0x21fe43f85728753 0x206a5eac19f0a71 0x13dc1da4bd98016 0x25041d486bd0696) (w 0x2f6e008842689ef 0x2c44362891b0b31 0x145428b8bdb0856 0x236436184f30a16)) (q (w 0x227c1d486bd0696 0x250442183731286 0xd94499851297bb 0xffc4a7833504de) (w 0x21c5e886c51296 0x2f3458887f908fa 0x2f741f487d113f6 0x210c46c85e106e6))))) (q (q (q (q (w 0xea435e834b0d6e 0x227c27b889f1282 0x13de49985148753 0x9bc27b892f09e5) (w 0x100421f894b0f3e 0x21c47685e10882 0xd2c41a8bd1129e 0x236442183a9096e)) (q (w 0x2f644a0889f13f6 0x27ec46c834b106a 0x1e8221fc941113e 0x23443cd892f956a) (w 0x2c443cf842b087e 0x210c4a08bd306e6 0x10841d484b711b2 0xea425b879d113e))) (q (q (w 0x252c5c98bd89297 0x23b4210842909de 0x210c4a0889f11b2 0x227c4a0834d087e) (w 0x23b60d08538887f 0x260c1d484b70f41 0x1404278885b12be 0xeb41db841d07d2)) (q (w 0x14402687d308f2 0x236442183e31036 0x250421f889f0836 0x159a42dc3a9096e) (w 0x216c3cb85130a2e 0x144006804d0fa6 0x11e440d83ad076e 0xea425b894111b2)))) (q (q (q (w 0x227c20d884307c6 0x250c23f485b887e 0x3428a494b9086 0xf8c4a088d91036) (w 0x10fc44f841b1086 0x2364028881a979b 0x106c42183e31282 0x1e825e9c43f113e)) (q (w 0x216c4a5895f1306 0xea425b8bd30fa6 0x2c44497879e97a7 0x2f4c1db83ad06e6) (w 0x1e744a088d9009a 0x2f34468841b0856 0xfa41d484b709e6 0x252c44f8843087e))) (q (q (w 0x250446c881b10b6 0x227c20d884307c6 0xea425b879b087e 0x227c407842690b7) (w 0x25041a6894110b6 0x17742b9480f913e 0x234446a879d07ba 0xcd419f8bdb13c6)) (q (w 0x250446c83e306e6 0xfa41d484b710b6 0x250c44f8843087e 0x2f5415e492f901e) (w 0x24bc10982150e3a 0x17744f188d111aa 0x11e41b683e90f3a 0x253c5ed894312be)))))) (q (q (q (q (q (w 0xcd419f842717a2 0x236421f83e306e6 0x216c44f83a9096e 0x1fd44a08843101e) (w 0x203e44f894110b6 0x1c7242dc04d1281 0x25540cf81a110fe 0x11dc3ce83dd0bba)) (q (w 0x205c46a895f101e 0x10fc1f483a9096e 0x2574468889f1086 0xeb20d0c85b007a) (w 0x203c23a89411792 0x1e6a40bc843087e 0x250423a87db0342 0xf8c407838f066a))) (q (q (w 0x205c1d484b711b2 0x68644f8843087e 0x17840d08bcf13c5 0x257401f879b0fa6) (w 0xe3c19a83cd0c9a 0x227c21f83e3101e 0x250440b88d91086 0xed20d0c3a9096e)) (q (w 0xcfc0d083a980a2 0x11d440b838f066a 0x210c21f83e3101e 0x68646c889f1282) (w 0x70c21fc23105d1 0x203e52f8426896f 0x120423f83f9165d 0x882421c359102f)))) (q (q (q (w 0x216e2c0857b046a 0x160243fcba30765 0x8d42c0489f87d2 0x1602468c3e90af6) (w 0x23561f488d10442 0x1c6246cc18304b9 0x24be15f82c30572 0x19b24a0c1371399)) (q (w 0x22543804943826e 0x26a41fb8426912b 0x1784184494b869a 0xaf416b8222929f) (w 0x285c2a149558576 0xd94289495d8a96 0x285e1a5851492bf 0x142252fc29b0639))) (q (q (w 0x210c1d84b2f866e 0xd1419a4843876a 0x2f2627185089747 0x27325e6c5170ac5) (w 0x131c3d14bcf83ea 0x206a5e8c4f909f6 0x141a5e9c3f70836 0xd74213450782e2)) (q (w 0x7ac4dd4bd586ca 0x2f7629585b097b3 0xddc23f83950a91 0x2f860e5855c97bf) (w 0x14525f1c00d161d 0x7525f2c00d001e 0x2d942a34be783ea 0x2fa60b88b2e96cb))))) (q (q (q (q (w 0x10425f5c0130a29 0xfe41f64bed842a 0x2fc60b8879697df 0x257a493c08d124d) (w 0x17745384bf38682 0x2fd62f281a094e3 0x1ffa5fbc2b504bd 0x13942b747ff8bc2)) (q (w 0x15141c5854a97f3 0x10c024863a8717 0x1ac401f864697f7 0xf0c2b34bfd97f6) (w 0x1ff445386f697ff 0xbf417c86a88ffb 0x3006024810c914f 0x20125f8cbf10e01))) (q (q (w 0x7d44704c038112 0x301e0198070980b 0x1cdc35681230c85 0x261e1bb89869813) (w 0xe2c2a5847906f5 0x2f8415d4c0b856a 0x16c25f0c38b0a8a 0x1ab2606c36106c6)) (q (w 0x2f82607c7310092 0x302e2be857b1816 0x304632b82070e81 0x225a609c7ab02d9) (w 0x1c840b648978406 0x21de43b86a8982b 0x1bd260bc5e1099d 0x6e260cc2fb05ee)))) (q (q (q (w 0x306443b41b9914e 0x306e0d38bba914f 0x2f0260ec6bb02da 0x229c60e82fb1836) (w 0xa3414983170372 0xbc43024c1f8506 0x307446346059072 0x2234355828704fa)) (q (w 0xc3241ccc1f0c0a 0x15c2186c2d1025a 0x19fc06686b507be 0xc362ef8585061a) (w 0x1aca2b8c3f907dd 0x1b1c2f5830d16ce 0x87c0f486c3001e 0x60404a863b0426))) (q (q (w 0x9840dd8201056e 0x7ac356828b0d8a 0x181444686ab1072 0x5b2186cc1f118e) (w 0xc3415d4c218d76 0x20e461081bb0386 0x1aac302828704fa 0x260a186cc1f111a)) (q (w 0x17fc27348398786 0x1b0c48d859a8bff 0x5b2611c6c5043e 0x309e39c8c25834e) (w 0x1cec0f48adb17c9 0x1ce40b64c29931e 0x1614614873e9857 0x84c10f824f0e82)))))))) (q (q (q (q (q (q (q (w 0x1d0c13085df056e 0x22343898c270516 0x181413e8287118e 0xc341788c1f0e8a) (w 0x15f431a88569853 0x30be0e18bba985b 0x1c4c6138c2b1852 0x9f4143830d05e2)) (q (w 0x307c44688c70c0a 0x307e2448920861b 0x634117824f0531 0x30a61e084ce984f) (w 0x1452618c34f002d 0xcec3994c3389da 0x13b42864c358e76 0x30e611b82b6986f))) (q (q (w 0x30ee0c8818d03c5 0x2ca61ec3f907d5 0x6a44944c3f8042 0x258415d4c4183d2) (w 0x8bc61c4c43834e 0x6440c681e09873 0xf041e28764988b 0x122424586a2988f)) (q (w 0x31260c081e88917 0x19b2625c85f0e7d 0x97a626c78f0876 0x10ec41b4c4f845e) (w 0x17e4316833c98a3 0x12042f9837c98a7 0x315e0c0825e98ab 0x203e007880f15a5)))) (q (q (q (w 0x316637082f90dfd 0x1e4250cc4971431 0x122e2458691092e 0x1b7a62dc42b0b39) (w 0x1bea62ec6fd05f2 0xe4c01d4c5f8676 0x2c2630c06700de 0xada48ec0b9123a)) (q (w 0x1c0ed80b10466 0x79c005891c98c7 0x2ee448ec01f02ee 0x2ee60dc831d05ae) (w 0x2ee410385210c7d 0x1c443808119092e 0x1aa418685e90e16 0x6e42f086850cc6))) (q (q (w 0x125c55b45218c0a 0x18ec2f486c70d6e 0x30825dcc2070d82 0xc7416c82d7123a) (w 0x19fc32f830d1772 0x1784302852105f6 0x6340f345218372 0x198c17d865e923b)) (q (w 0x308417d8baa9773 0xc058823318cb 0x7fc10182b70016 0x181416d831d03ba) (w 0x2ee418685210372 0x318e0088c6298cf 0x7a441789830d7d 0x18ec61083c518c6))))) (q (q (q (q (w 0xa7c36086c70d6e 0x2a32631c1eb03a2 0x1c2c3888123078a 0xbec31f87010dfe) (w 0x319c2f080cd18c6 0x80c0ff82070bd2 0xc3429082db063a 0x2a3630281b91772)) (q (w 0x3cc07b83970071 0x319403e8207151a 0xb6c18e81ff0406 0x2ee430281b9061a) (w 0x6b45d445218a42 0x2ea60d6854a951b 0x1cd24f7c58313dd 0x12b25dcc6ff05da))) (q (q (w 0x23a2631c3290656 0x24843b5448b8916 0x319e490878a91d3 0x31a635b82fb0e01) (w 0x31ae38582fb0d81 0x1672636c8370c75 0x1b0c21d8c6f9236 0x138c29a4c718d8a)) (q (w 0x31d62a786be98e7 0x17a43628c5118d1 0x47c5bd4c518bce 0x31ac3878c690c7e) (w 0xc742f385e9040e 0x181429081b90bc2 0xb5c18b8b7b85f6 0x177c6394c778c0a)))) (q (q (q (w 0x23c43864c73833e 0x1c242a78c730afa 0x1c4463481ad0876 0x31dc2f48bbb18d6) (w 0xa3c117823b0e1e 0x6e416b8b7b04c2 0xa3e17d86050a42 0x3c28989f50e0d)) (q (w 0x31a40c6819903ce 0x17a4635829b0e1e 0xbec302809f0bce 0x178450c429b84c2) (w 0x148414d81b896f7 0x47c50c429b851e 0xb6c3878c690d0a 0xa6c18e85e70bd2))) (q (q (w 0xbec30285210bc2 0x319214dc2fb0e22 0xa3c14d81ff0406 0x31aa147c6050372) (w 0x1784103863b18a2 0xa3c30285210372 0x28660c281e68537 0x31cc35e8c5197ca)) (q (w 0x31ce0d686bf13ea 0x31ca63bc5190a09 0x30e40d686bf0a9e 0x179c36282d7063a) (w 0x5dc5ca4c738d8e 0x31ee0d38c2118f3 0x31ee63d804b03c9 0x9bc21d8c7318da)))))) (q (q (q (q (q (w 0x17a463586c518d2 0x14840dc85e10bce 0xa6c14786a90c0a 0x5dc02581e08537) (w 0xf4c19a4521840a 0x2c5b84c6d87a2 0x5840b38c1c96e3 0x30bc15b4c73838e)) (q (w 0xca41ec4c7d843e 0x7d444143d787ae 0x31fe2ee84d087b3 0x752640c8d30add) (w 0x33423e4c8397fa 0x6641b2852c990b 0xd6c3f845af8b5e 0x14942864c8786ca))) (q (q (w 0x322e0cc825c9913 0xdec19789e91531 0x13b41a786bb191b 0x6a417a85e2991f) (w 0x88445f8c8b1842 0xcd41f3857b0b1e 0x28e44438c8f06ee 0xd441a480150026)) (q (w 0x322e1a784ed0d76 0x323e1bb89d30669 0xd2464684ed0d76 0x13b435d8c8b056a) (w 0xddc1f54c8b869e 0x18d41a88349066a 0x13b435d8c8b0b02 0x28e40b0852c9917)))) (q (q (q (w 0xe2c1a485450aba 0x962645c4ed1916 0xcbc2ae4c8d985a 0x1ac53b863a9923) (w 0xe44360852d032a 0x2464883350732 0x1aec51c851717ca 0x7042a6834f0d62)) (q (w 0x13b4645854b15c2 0x149451b4a778692 0x13b457081c11842 0x1f5c35b4a3794ee) (w 0x1b0435883370bca 0xcd41c58a3706da 0x16342c5834f0d76 0x28de1a484ed14ee))) (q (q (w 0x86c3558877145d 0x322e276857d176a 0x884648c5ab04b9 0x324e2768a390afa) (w 0x308464981ab1815 0x4c51c85251916 0x28dc1a88887002a 0x29dc1a784ed0d8e)) (q (w 0x14b41948aac946f 0x302e0c281ae94ef 0x8746054c8b976a 0x322c53b4c0b8afa) (w 0x63c0e0853f1842 0x28dc3f884ed0a2a 0x61c54f86a894ef 0x2dc32f4a9f8d8a))))) (q (q (q (q (w 0x145c0038b33153e 0x4412085830fe2 0x322c605823b0d76 0x13b451b851502ce) (w 0x2f6c1fd83ea953f 0x148c2d2833506ee 0x276c2be86350b2a 0x6ac53b8ae10d76)) (q (w 0x14540c78a9f1842 0x169651b87f109da 0x16024edc9db0a29 0x30840d589db0b4a) (w 0x13b428a818f153e 0x8822d2ca370fe2 0x29de0b3818318e6 0x2a7e31d81f70ac5))) (q (q (w 0x29dc3538be500d6 0xd8c1b485950afa 0x63c28b852d0656 0x153451b87f10a2a) (w 0x7340e381670d82 0x16942a2838b0aba 0x2a0c35b406b89da 0xf9c35a81b90bca)) (q (w 0x148c19a858b0af6 0x16941c58a370fe2 0x276a605c6bb09da 0x18d453b8c0b043e) (w 0x59c0358523066a 0x14543f886bb0aba 0x16941c58545146e 0xec2035c6c709da)))) (q (q (q (w 0x221c2f145a586f2 0xf3c02783b093b7 0x1aac2dc86c6946f 0x239e47386e294ef) (w 0x229a605c3630a59 0x10d43374c8b853e 0x10cc3cf4c938862 0x19aa649cc930cf6)) (q (w 0x197a64ac76f0876 0x32543be4c978876 0xdbc3e14c959926 0x19a421987589933) (w 0x327611282569937 0x17a4362843b0d6d 0x327e356865f0bce 0x19fa650c2f705d6))) (q (q (w 0x52409f863b0c66 0x217435e46338222 0x97419b816f0306 0x10c43598099084e) (w 0x179c35b86c50d82 0x21dc35682f50bd2 0xbac17b8ca1061a 0x308243bc29f0856)) (q (w 0x2e2650c2e305c2 0x329600f8ca3812e 0x79a653c06b0d85 0x2a1a654c195031e) (w 0xcec4ad4a878226 0x13bc0bc816c9957 0x172c2f14cad89f2 0xefc25a85650996))))))) (q (q (q (q (q (q (w 0x18ec09c86b68b97 0xefc37d48499092 0xe3407c4caf8e16 0x8241058baa9963) (w 0x32d61c885469967 0x32de16380bf0555 0x1bea65cc07d0175 0xa4465c4cbb8092)) (q (w 0x110c4c44cbd9632 0x107620e8b9c9313 0x2f02147c28f1831 0x21246044bc18506) (w 0x28362608a0c9813 0x123260cc09b18ad 0x12f441f448d8976 0x289625d8a24907f))) (q (q (w 0x225253cc4c114f1 0x170c4cb489585fe 0x15ae2ef856a932f 0x281a54cc8df1531) (w 0x16ec57a44b38966 0x2bd62198b20940f 0x2f9a590c2ed179d 0x4c45134bcf85de)) (q (w 0x32fe0058ad297cf 0x18c265ec16b1979 0xbb44e646318986 0xbae1758a2e85db) (w 0x104a4e6c4c113c1 0x113c0b949e1897e 0x113e177882a82e7 0x181a41fc2f7107d)))) (q (q (q (w 0xbec53c44b98972 0x2c0e25a8b028c0f 0x178a660c4b515f9 0x12ec42544b5896a) (w 0x18be09b862e9097 0x330e3d081190d45 0x331631a85950af9 0x28da663c181161d)) (q (w 0xde44214a3786f2 0x2efe1038bbe9993 0x332e3b583c10cb5 0x333631c83c10d19) (w 0x333e140827b02d9 0x2aaa668c18103cd 0xcec4f04cd389fa 0x1dac19d87ba93c3))) (q (q (w 0x335e2f3888c99ab 0x33662868aef0a59 0x3c45d896f0d89 0x21dc17b825d04c2) (w 0x2c0f38c8b19ae 0x2c12e4cdb83ce 0x1af266fc1e719bb 0xbdc36086c510be)) (q (w 0x337c1308cd710ee 0x18ea66bcc8b19b6 0xefc1e186b7029e 0x1eec28c87ce829f) (w 0x322c0c08cd699b7 0x337e2f486b699af 0x335c17ac29f05e9 0x33860d7854499af))))) (q (q (q (q (w 0xbdc44682070c75 0x338e1e282f519ae 0x339632683c30eb9 0xbdc6718cdf1119) (w 0xcec45d86bc99bf 0x179c3624ce3866e 0x17a44464ce78a32 0x33ae4df86bc99d3)) (q (w 0x178441b80950cbd 0x1adc645863b10ee 0x335c446820705ee 0x33aa43bcce905ea) (w 0x337c0f5887711b2 0x80c0ff8c2104f6 0x223417b86c51916 0x22342f382f519ae))) (q (q (w 0x15141c5855c85eb 0x1edc28c87ca90ef 0x322e3d6816c911b 0x335e3bd85850efd) (w 0x1b0266fc96f1175 0x238a17ac2f705ea 0x96217bc1670362 0x87c6164ce98132)) (q (w 0x33140be84ee99d7 0x33be3ec847c99db 0x10c432f8a9d0d6d 0x12944d24a9d886a) (w 0x33ce2a7856299e3 0x1ec267ac4f9199d 0x33de3d687ab0b0a 0x13e40b64cf982da)))) (q (q (q (w 0x33f610c816c99f7 0x33fe32b83c30ecd 0x1f12680c4e50ae5 0x1a12681c7c90b0a) (w 0x18ea682c67f05f6 0x31a40a18c6b0bde 0x229c14d8605028e 0xbec2f7863e9a0f)) (q (w 0x50c0a38c691a0e 0x6dc2a982d31a0a 0x181463588a70536 0xb541148222836f) (w 0x321430982b907d2 0x1bf437f8619019a 0x10dc24184890926 0x20dc26784330872))) (q (q (w 0xa6c08882f50bc2 0xf1438186f9057e 0x31ac17f863f0cc6 0x31a409f8143036e) (w 0xa6c3028d05028e 0x44460b41b7914e 0x6dc17d863b078a 0x34140a38c690286)) (q (w 0x181463588a70536 0xb5602881e685a7 0x3084197817706fa 0x2d6407d82330106) (w 0x69c68381eb08fe 0x33415d82b9035a 0x120c24485d30d6a 0x31a40db82fb05a6)))))) (q (q (q (q (q (w 0x34140a1813f028e 0x229c14d81b90c0a 0xbec37f40fb857e 0x17a463441b78d6a) (w 0x18141bec49705a7 0x1614387443781f6 0x246c36144398e1a 0x1bea21cc43905f6)) (q (w 0x53c3584553977e 0xa6c0dc855305f6 0x53e3028c6b114e 0x18122a9c0d10575) (w 0xbec35845d38bd2 0x6b45dd45ef8df6 0xa6c0888b028c27 0x31a421b8c6b114e))) (q (q (w 0x27c463246198ba6 0x79c5af81a702ee 0x6e4453805103ca 0x20de2f386048e07) (w 0x20dc2c187030871 0x177c2ea86190bde 0x18cc0a84439886e 0x6e42f08439040e)) (q (w 0x181463588a70536 0x174c63480fb01aa 0x10ec2f3870e82a3 0x18fc0a486630873) (w 0xbec26684cf078a 0xa6c08885e102a2 0x10dc3028c6b114e 0x1c220a8c5d318d2)))) (q (q (q (w 0x154a21bc6bf05f6 0x10dc0d688a906f2 0x17bc0a8854d0a9e 0xafc07d80d50c32) (w 0x3ee63581b9114e 0x7a40a8c18509e1 0x2eec44b8051043a 0x6e430288a7056e)) (q (w 0x5dc0f1455389f2 0x175618d8bba8ba7 0x6e42a78437035a 0x181463588a70536) (w 0x7ac0a785648bdf 0x6e20a7c5ef18d6 0x21da0a7c14f1776 0xa6c0ff83110aa6))) (q (q (w 0x2eec45386050372 0x24820a7c1b9029e 0x31ac0a7843701f6 0x33460f81b68623) (w 0xb6c0a382bb18d2 0x181463588a70536 0x53e0a7843701f6 0x10dc07d892118d5)) (q (w 0x154e1f4857a836f 0x53c682837d0621 0x6b40db414f8c0a 0x6de0dc88a7029e) (w 0xf1426884390c09 0x50c09f863f0cc6 0x17840db84971a0a 0x1814635829b0222))))) (q (q (q (q (w 0x6de30282d3114e 0x31a2169c0cd08fd 0xa6c2f0814d0c66 0xbec3028c6b114e) (w 0x327c2554311836e 0x50c0a3863b18d2 0xa6c08882ff0bc2 0xbec453860518d6)) (q (w 0x248221cc09f036e 0x31ac21c8d0506fa 0x6b421b80fb0c0a 0x3ee0dc88a7029e) (w 0xbec07d83110cbd 0xbdc61040fb836e 0x53e103820b0412 0x2e20dbc5e1156d))) (q (q (w 0x10c401186b30132 0xb6416b86c51842 0x53c215831d0bce 0x44409886ad0623) (w 0x1aac2f084cf0996 0x30821bec30d05ea 0xb6416b806f0046 0x1ab40a7831d009a)) (q (w 0xc420a7c1110262 0x1aac07d85e10c66 0x2482188c30d05ea 0xc44356843785a2) (w 0xefc358814f099a 0x6dc31d837d076e 0x1aac07d85e10a5e 0x3ea0a7c30d05ea)))) (q (w 0x34449c41b7812a 0x344638cfd127a 0x1aec0c08863002a 0x974188c2f50d56) (w 0xc3407d81b704b2 0x36f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652362),(21,95663820357678),(53,133606435250206),(59,133603213639863),(64,65289853400927223210492040),(96,3357586662186302021646),(107,282282369181081190045405478946),(125,12214837311),(167,3103518188524629364177447875231773),(168,133056142106791),(170,1324087980348211239),(171,10994736881380184383498),(175,14647165183078376472610),(185,75264561522086766345658570),(208,1835103),(209,10994736874783114616842),(210,11289920815357093109778),(219,71032029557051642666803230),(220,12215238719),(267,1468220762757857351),(278,37178785752499914044407826),(292,252231819058208790),(316,544997683224715289),(327,100066296061983),(333,102816552321087),(354,563016481123033141),(361,990912328102273181),(362,113811266068646),(373,68725785501755),(374,292764215570333721),(377,1121529911972421813),(378,516155),(379,8633945524040772264110),(390,12416393279),(392,4766878819349367630995994997940254),(403,8929282601847367581903),(414,194621209362531),(440,12175328519691929477130),(453,129207784546474),(468,113813011087535),(469,12885680192),(476,1094498417932353582),(477,4612240023310941528144),(478,134704604553426),(491,123159329751184),(492,4464621031976145002543),(496,194620672491619),(505,8670983144970466771151),(517,73752592536779443454320793),(520,309521584070567438007627341874),(526,119861331779735),(534,53199119357155448965939336),(539,4612194984015327404061),(543,864795044317855900),(551,508942495779250208),(552,1026944424662892697),(554,1121521666642092236),(557,599234011523580212577161568458),(560,5719040153687721467986),(566,36876185524866912287866959),(568,36876185524866912287842330),(581,123159933321309),(582,4612167953620597465117),(596,123160135155868),(597,4169401061505165950993),(600,4501442453732627988506),(601,436896997308817433),(602,67076719501374),(603,864795044317896860),(604,517963990832963654),(611,1044962122311327951),(627,194621209395299),(628,436879402505281550),(629,409860003831472150),(631,15705358563),(632,16242229475),(633,16242262243),(634,136355885326525),(635,69823804902812966394978326),(643,468430990793433135),(656,96218677321873),(659,136355080093896),(660,136355080093864),(661,128108541313192),(662,136355079848104),(669,1094503916765896911),(670,824256049930616982),(680,950326599370039346),(681,1099011914909573335),(682,121510465020114),(684,15906717900),(685,15906717868),(686,15906472108),(687,4464634545524208762929),(693,553960348433203222),(696,133055739805907),(712,136355885498580),(713,136355885498548),(714,136355885252788),(722,1058466322915647630),(723,75264598406563314047271062),(727,15638143161),(741,37783101264015367736901680),(744,869297544366366874),(745,96768768688297),(746,106114617524385),(749,1058459725644046478),(758,1751936541212688394),(760,14315123789751604543522),(761,120410617782426),(762,1382641371768307722),(763,1842008533760098314),(764,15089887040847405711394),(767,213862662881379),(768,3186983),(769,869293696008290350),(770,12886392895),(771,391843406298734606),(773,3350827),(774,963869287847886934),(775,133605831188693),(776,3350835),(777,129205167063215),(778,391843406298734618),(779,282281160255261593010564563010),(781,508960089509019662),(782,1013405584475693119),(783,15052993570294320398402),(785,1058466323519676623),(787,127008023134361),(788,3579024168757156331537),(789,396364600662482975),(791,4464548950739855573017),(792,508950193568473105),(794,133605831123122),(875,5571340082712265613326),(882,73148129640483477639520461),(1000,1094495120471548102),(1001,8264925050529462878257),(1002,864786795631353905),(1003,508960089509019718),(1004,125359158403281),(1005,113813011112078),(1006,1026938926232289433),(1007,32071154936236606575614579335380713504),(1008,2287612463763440263185),(1009,463924642386993199),(1010,1117015863091658841),(1011,8006855317922267128010),(1012,932357836364963985),(1013,4169392038360845123601),(1014,544999333566095415),(1015,9150593986187708997784),(1016,1094503917638443206),(1017,118761685827727),(1018,118761685909711),(1019,62871706699349633019265160),(1020,1026940026482163865),(1021,544999334170386520),(1022,105565331505215),(1023,4464539943539661078553),(1024,436897547735801887),(1025,51683153920059),(1026,3468280637427441385486),(1027,79171347423262),(1028,468430992672481327),(1029,544971292731129894),(1030,91816201085026),(1031,1089990971020722319),(1032,1058466873409683663),(1033,9150625517433353994438),(1034,1094495670428688586),(1035,8412701700842472407194),(1036,9150449853405299318936),(1037,8412692695292820635790),(1038,1026937277300465809),(1039,1058448728514674830),(1040,1058448729051619470),(1041,3800308532600855978026),(1042,1094477526137757846),(1043,101167352111254),(1044,101167352111257),(1045,4169256928722756689952),(1046,34155954726160522683998250),(1047,1058439924568932382),(1048,4464634545523806445655),(1049,101712946692184),(1050,1040450275608510671),(1052,4612194984014454849553),(1053,128657491705979),(1054,102266795728959),(1055,409860003831472142),(1056,1040440377856114857),(1057,8412701699742960402574),(1058,3948031106177258872846),(1059,544965794837291033),(1060,123154966519841),(1061,58829979639870),(1062,4464548966684452061216),(1063,127558852591791),(1064,1013423728900579470),(1065,1053945129088696474),(1066,562985691509096496),(1067,136355885252793),(1068,4169256928722152669222),(1069,1094498968359354550),(1070,544997684231585830),(1071,544997684231733304),(1072,28412044404924499361996814),(1073,12282306713),(1074,102266998014131),(1075,7490080713748104462364),(1076,1044962122311065775),(1077,292766964349403167),(1078,851266649557827642),(1079,1026926830329102489),(1080,55314591967526261657600136),(1081,292766965087731744),(1082,14631485535),(1083,129207784276138),(1084,119859250683962),(1085,8412728729038447321295),(1086,1040449725382910154),(1087,8634058125027915120782),(1088,1026944424327389391),(1089,544997684567400496),(1090,14362312799),(1091,14362984543),(1092,563012083009781840),(1093,14362075215),(1094,9150675058121249792105),(1095,9150548936445525671993),(1096,1040432131183337622),(1097,9150593984536427307062),(1098,67707852753721205614714937),(1099,1026926829993599151),(1100,14315123807345938333762),(1101,563016481593065532),(1102,98967590600828),(1103,1094498968963571890),(1104,133606032556210),(1105,16309330098),(1106,1058448728581857446),(1108,1062978718233223343),(1109,1094504467595583658),(1110,436899747228942368),(1111,14832607381),(1112,8634067138824441004186),(1113,117659421892654),(1114,15369683039),(1115,102266258841646),(1116,113261375381550),(1117,1044962120432017583),(1118,1040432130981970062),(1119,100617327435806),(1120,85766269542459),(1121,68727195025470),(1122,1058470170937868475),(1123,12886327359),(1124,136354072559711),(1125,136353267253343),(1126,136353804124255),(1127,121508115734677),(1128,1094498968963571893),(1129,1089999759597133854),(1130,8966135553749580988598),(1131,116560246309013),(1132,1040432681274695830),(1133,66196252509633430609363084),(1134,8265123215508995563547),(1135,16309330130),(1136,216198623187427342),(1137,869297544702107818),(1138,8265118739953760731278),(1139,9150593984535890436142),(1140,7600567523956274872380),(1141,129206173802669),(1142,4501487493026295537711),(1143,123159598211216),(1144,563016481593032760),(1145,127007553347726),(1146,4611978786491785805853),(1147,1116994424628682904),(1148,120406858686539),(1149,544999332425170969),(1150,36876480528639309231087642),(1151,544997684567400528),(1152,1116998273120780461),(1153,7933032288087505485960),(1154,8486484158686758821927),(1155,544999333096251417),(1156,4612235521361185693788),(1157,4501528034770401321015),(1158,103366643761203),(1159,118211393175694),(1160,65289669010057027776749704),(1161,113812742193233),(1162,102816753819802),(1163,770149624295243790),(1164,128101225758776),(1165,136347294523422),(1166,833262699832221838),(1167,9150639008432972570679),(1168,563012083009683516),(1169,114363102060686),(1170,4612235524110098776114),(1171,4464503913093844484121),(1172,1053944579131490446),(1173,1008927826727501980),(1174,797172872333721632),(1175,64684099083895969310842941),(1176,56523849801464235422056480),(1177,752135226389880854),(1178,1116976274834137143),(1179,569510451012139955425099907114),(1180,1058452027854921882),(1181,544999332492271641),(1182,1058466322848465038),(1183,702614870398582801),(1184,3578961118363983937561),(1185,8043465016613079097377),(1186,109413219557518),(1187,1058448728581857422),(1188,508966136890007599),(1189,118211795869846),(1190,864757652734271518),(1191,427877702755024928),(1192,4501523521823851372599),(1193,130299711848496),(1194,8929093429220057890970),(1195,3800308532600855977998),(1196,252231819058208793),(1197,436897548205604886),(1198,1058470170803519662),(1199,1040450824424702118),(1200,103915594293390),(1201,96218677321870),(1202,1094495670428672202),(1203,58336906516558436010918024),(1204,62870599741574576577020040),(1205,806178421918326822),(1206,1058466323049865370),(1207,128101225529400),(1208,95667175825457),(1209,544992735355404313),(1210,79169199677487),(1211,1013423728900710542),(1212,9150449786876590481433),(1213,7969961829225159319755),(1214,972895730905194646),(1215,1026944424931451080),(1216,1094495120404332698),(1217,563012083009585200),(1218,136902083346496),(1219,1058469622188712090),(1220,8412728729038447386839),(1221,1058469622188753101),(1222,7084252354570109820987),(1223,544999334170386488),(1224,118211594215574),(1225,14430126247),(1226,1026942225639637192),(1227,486447590205251631),(1228,114363102478503),(1229,118761685573782),(1230,118211594494102),(1231,1022384192871030858),(1232,864790646137094288),(1233,1013428127954157718),(1234,1026944424662982860),(1235,1026942225236975816),(1236,118211594543254),(1237,563009333425307708),(1238,8338820139607193862208),(1239,7084094723087204352056),(1240,4464621029227030306863),(1241,3210026236888182112281),(1242,13960339658),(1243,563016481593163832),(1244,58034896476639504754671758),(1245,562985691509030944),(1246,1094477526070509718),(1247,544997684231667760),(1248,1094477526070542490),(1249,869297544030929050),(1250,127005942538390),(1251,136355079848121),(1252,981902376712265752),(1253,8486186851289478258712),(1254,3210012709596625575950),(1255,1094495120471548054),(1256,391843957598208031),(1257,1094498968963555482),(1258,4538191809097435963421),(1259,1058466322915647686),(1260,71032804631087402479902918),(1261,117661569597502),(1262,4538335941879778246681),(1263,1094498968359362743),(1264,463919145969926223),(1265,127007620407462),(1266,8634067138824709456076),(1267,1094477526137757862),(1268,1040451374918820039),(1269,563012083009732682),(1270,563003285842771994),(1271,133602609111123),(1273,2914864804417272758289),(1274,4464621029226963206169),(1275,5756068777307792465944),(1276,936845490254913676),(1277,1040449725517127830),(1278,37782879889577884168896591),(1279,1099011914909311159),(1280,869295345343209638),(1281,36876185524866361928048666),(1282,508966138500882511),(1283,4612231017211802509404),(1284,28412671625748202878320657),(1285,28412671639259001760432145),(1286,396364601467789343),(1287,5718927559846732750873),(1288,28412966773666026682048538),(1289,1117027411990864050),(1290,8929282601297611768013),(1291,1040455773166624934),(1292,127005405601934),(1293,563003285842886688),(1294,136904701657257),(1295,66196141802114401211973664),(1296,129206576603341),(1297,4464621029226963197977),(1298,4243215057748501389391),(1299,4612122919274195189789),(1300,4612122919274195181597),(1301,4612194984015730270287),(1302,436897547735916576),(1303,68725785477179),(1304,6789122479188201341073),(1305,136355885252797),(1306,3578947591070816616470),(1307,8670983144970063831185),(1308,15571149026),(1309,118211594543306),(1310,114906549289064),(1311,544997684231815238),(1312,508966138030972976),(1313,73450951463264434129682638),(1314,4612231016109069262889),(1315,563003285842886736),(1316,120410483581133),(1317,68725785714750),(1318,3210012709046735552537),(1319,4169401061505434845263),(1320,4464621029227030569039),(1321,109413756493990),(1322,109408387129442),(1323,119305132638264),(1324,124801549918246),(1325,8634058129426297249993),(1326,124801549918278),(1327,5030515483387007369400132094394520),(1328,1121496923670519958),(1329,1022385842474016842),(1330,1012672734756945604285477224482),(1331,101167352135847),(1332,14497276114),(1333,1010196854678518976518088622146),(1334,13356171447),(1335,1117015867454570701),(1336,4280162597888548659282),(1337,12349530290),(1338,1040455773233799366),(1339,12483256350),(1340,3210012722241076453390),(1341,68726658154558),(1342,1044962122311065769),(1343,15503999081),(1344,127008761307302),(1345,68725987041342),(1346,8670996659067816632520),(1347,28412044404923949471973401),(1348,544999333566275609),(1349,7674566194725924225164),(1350,8670987648019868377263),(1351,1058466873409683661),(1352,1026942225773822109),(1353,101167352135833),(1354,136901480038553),(1355,68725584150559),(1356,1117026313418997970),(1357,127008023134358),(1358,52594213549812592593592350),(1359,5313171259366851338270),(1360,4169428084752130891850),(1361,123709488275666),(1362,1022384193407967314),(1363,130299712045136),(1364,15906472107),(1365,8707921672962785788108),(1366,1094503917571113162),(1367,129207784538314),(1368,9150634522432981614804),(1369,1058466873409659034),(1370,4612231017211802476632),(1372,63229100015678),(1373,544759208448090440205664985228),(1374,833201669352587296),(1375,113813010702478),(1376,120960977551387),(1377,770182613738283106),(1378,63228227338299),(1379,4612235521361185693756),(1380,120960976576587),(1381,1058470171944542412),(1382,698105774689484831),(1383,972886933268275348),(1384,544757697290793403921059741836),(1385,118211594076303),(1386,810743601982406702),(1387,9150625517433354117320),(1388,1094504467595583531),(1389,1022384193407967282),(1390,824258249557745814),(1391,74962366992199753001500882),(1392,1094504467595583690),(1393,1044962121573015718),(1394,127008023134391),(1395,1094501717742641335),(1396,133605361385687),(1397,8412701696994047139994),(1398,1040450275608510665),(1399,127008761258150),(1400,129207784677578),(1401,14430126169),(1402,436896997308620825),(1403,103916332564659),(1404,4612194984016132972623),(1405,9150625516330956406934),(1406,4169401061505166336032),(1407,8523287566047618203704),(1408,833201669352685600),(1409,508960090381475872),(1410,118761685852310),(1411,127008090284182),(1412,133053592027315),(1413,1089973926376063130),(1414,1026938926769209543),(1415,1089973376687325334),(1416,1121521666105204940),(1417,8670987640872774353070),(1418,1121523315976560841),(1419,127008090284215),(1420,1121521666105114777),(1421,8929215044004330766538),(1422,7489887057315329925199),(1423,8929070911221921120426),(1424,4169256924873861890073),(1425,65288783422205408773849233),(1426,133606435258599),(1427,1040445877025063113),(1428,130306826453197),(1429,127005942538393),(1430,127005942538418),(1431,109408319979558),(1432,1094478076094898330),(1433,9150625517433354133702),(1434,129207314809039),(1435,968388282987135121),(1436,118210788769875),(1437,123616834470152191827386402),(1438,118211460325521),(1439,127007553347729),(1440,118761685901462),(1441,1121514518608273561),(1442,1026942225639629000),(1443,1121529913046376658),(1444,1121529913046393045),(1445,114363102470286),(1446,13893181585),(1447,127008761307319),(1448,127558852665527),(1449,1067478470241165512),(1450,136355079987377),(1451,8966104026902922125513),(1452,111611974123661),(1453,4169401061505434329105),(1454,74962366992199753001402566),(1456,7637866377304058322998),(1457,819708462857895969),(1458,71335294236738977607835662),(1459,1013428126947156118),(1460,9150404751430072582169),(1461,977334451762233376),(1462,64987511112390551941013536),(1463,1058448728716075162),(1464,11812593815),(1465,1094503917571096746),(1466,70730204169238078947467406),(1467,136901411995702),(1468,1026938926433222798),(1469,37783396411906800039993369),(1470,4169256928723025002513),(1471,436896997979717657),(1472,837769594638655542),(1473,4169256928723025125408),(1474,15089733922307694649371),(1475,1026944424931295389),(1476,1058459725644292241),(1477,2398355985747708993565),(1478,102816485294234),(1479,986391685037899933),(1480,4169401061505165942801),(1481,133605831155925),(1482,96768768655505),(1483,1058449279075868826),(1484,1090000317876617386),(1485,8966176092744169758924),(1486,119861331804371),(1487,109413152407694),(1488,109413219557542),(1489,8523422700980582056135),(1490,1094478076094881962),(1491,8670987648019868508330),(1492,1058470170803527855),(1493,819754099772031030),(1494,7674741838959682371724),(1495,932341891634348177),(1496,7121294492848293650486),(1497,553996086655254608),(1498,1121529913046163637),(1499,1040428282691272873),(1500,981890284097585215),(1501,11812593834),(1502,66498447071048940483936400),(1504,869296444452053046),(1505,8523422699330979070151),(1506,8264965602168368226400),(1507,9187446931491174793366),(1508,124801482539046),(1509,427877702755090464),(1510,128100688822320),(1511,508942495175229454),(1512,125908511481958),(1513,8412692696942356586638),(1514,128107534688406),(1515,4612194984014522097681),(1516,797205857883873312),(1517,118761685827751),(1518,75264635318065311360942248),(1519,8670987648569556943002),(1520,1058470169796755610),(1521,1089973376687194255),(1522,15503999119),(1523,4612122919274195460125),(1524,896272957272678447),(1525,127008760971415),(1526,309521584070567438007828676663),(1527,133055739773139),(1528,8486511180284925698087),(1529,1040450824827379878),(1530,2039903),(1531,6899906536318566621334),(1532,4501528034771005661234),(1533,79170139185167),(1534,113259361722383),(1535,508963937799503889),(1536,28412671625756449282711574),(1537,28412155085388941619306510),(1538,4169256920475211390990),(1539,62871706577752443885592712),(1540,123158188392481),(1541,136355079921832),(1542,1121530461661241528),(1543,927847080649941007),(1544,8929021365024385925136),(1545,1089970077414260850),(1546,837768498281513018),(1548,118209782366383),(1549,102816149790893),(1550,6899893028269067665438),(1552,98967590600734),(1553,74960300722647721283354654),(1554,8412557569709665771688),(1555,1116998273120755879),(1556,3579091739247462580241),(1557,864790096045736000),(1558,1117026313418776754),(1559,103915594293418),(1560,8523328098446211137672),(1561,1094503917571063974),(1562,8486466149785069477952),(1563,1094503917638443174),(1564,102816753819818),(1565,101716571013289),(1566,121510666354899),(1567,7969898751338826875028),(1568,837765749569536142),(1569,842269349196808334),(1570,833262149740863630),(1571,113256207884305),(1572,100617059385486),(1573,7084094716490134585400),(1574,9150566928848098377817),(1575,833266548525547670),(1576,127008761053359),(1577,282281160255261575416230772770),(1578,1053962723422486682),(1579,100617260753046),(1580,981884786002575423),(1581,119305132736568),(1582,963870387493060671),(1583,7600878270131204579382),(1584,53199082463666751791022216),(1585,121510666248348),(1587,8043343424920832655420),(1590,1026944424327389329),(1591,9150130059342674067486),(1592,9150674984999833550873),(1593,1067455927769473054),(1594,1053911039865626654),(1595,544997684231815206),(1596,96768768680081),(1597,6899893028269067477022),(1598,8965959893570219778218),(1599,553996086386753568),(1600,599233705676099543628633227294),(1601,7600707110802758688810),(1602,990912328639144093),(1603,1094503917571219657),(1604,1121523315976249510),(1605,1116991675178483832),(1606,9150679559526484951190),(1607,601709891897330404602477609114),(1608,1121524412602171542),(1609,1117015863091470423),(1610,1117015867252736089),(1611,684613670324084766),(1612,1053910488633172043),(1613,7896134288640320413774),(1614,8929061902373466046630),(1615,83568856924190),(1616,869298643206905886),(1617,7969961814928219381896),(1618,7969961814928823419033),(1619,129208119345182),(1620,128104850071694),(1621,3800466176732373311510),(1622,8634098642579275219111),(1623,927841585306673206),(1624,66498484158208914712928410),(1625,7121262966551994310710),(1626,1058460825156141226),(1627,37783433147766762685849629),(1628,65288783476248604570755208),(1629,7600878243190485016591),(1630,75263159357832243644145800),(1631,14430126223),(1632,508960090113040416),(1633,1008892086759727135),(1634,1117026313418735794),(1635,1089973376687399062),(1636,8670996655768945770638),(1637,927820696397815889),(1638,7600761199081552486428),(1639,1026926830329192620),(1640,100617126535310),(1641,8671001163217602461900),(1642,1035941172315086919),(1643,1089988765688963158),(1644,1117019716348870822),(1645,1117019159747502185),(1646,101167352037519),(1647,69822771817652971018846264),(1648,8707921672960638042284),(1649,70124449834157238676676638),(1650,8265069165717538734161),(1651,869256857536749598),(1652,968375087236792473),(1653,9150679559526753444023),(1654,614091710362990689268201234599),(1655,8412701705241055862938),(1656,8412728729038313152669),(1657,563012083009781808),(1658,1022423230701822124),(1659,136355684065397),(1660,9150675030637351862389),(1661,124806650757288),(1662,8412557571359201657000),(1663,8929151952371149840465),(1664,4501523526773063172146),(1665,133049028092016),(1666,100066027626524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179c3598a9d0d89 0x1c46384270172 0x10ac1868181002a 0xdf632f80fb04aa) (w 0x179c3568131099d 0x26435984310d8a 0x3ec2f0837d04ba 0x6dc35883bf061a)) (q (w 0x197c06a814f0d7e 0xc3407d8a930d6e 0x2a4c07d41b78cbe 0x1ac21bec65f061a) (w 0x25412e8311149e 0x1afc06a830d0bc2 0x3ec1be865f029e 0x9720a7c6b7036e))) (q (q (w 0xc4604c81b79336 0x33f20a7c14f0d81 0xdf615e82bb05be 0x3ea21cc04b03d1) (w 0x17be32f830d1052 0x239435f8af90d61 0x1af405c854519ce 0x8240e381bb09e2)) (q (w 0x540068187000e 0x96412e8cfd043e 0x1b0418e809510c6 0x17bc46382db027e) (w 0x197c186814f0cfe 0x1aec17a86ab01f6 0x17845ad414f8d6e 0x82c67e45ef8d82)))) (q (q (q (w 0x50c18e86198412 0x1aec16d85ef0c76 0xbd435580fb118e 0x178464f84cc8bdf) (w 0x4ac319c09f05fe 0x17bc0a786b70cfe 0x17be463814f0d6e 0x17bc130828518e1)) (q (w 0xbd435580fb043e 0x17be463814f0d6e 0x1c0e140817b04ad 0xadc16b82d902da) (w 0x1aec17a86ab01f6 0xada2f7c8c70bde 0xedc4fc4837843e 0x10ec0dd81bf0996))) (q (q (w 0xa1414086c51842 0x44407d85e104f6 0x29ca453c1350c76 0xb6c453831d0c32) (w 0x4d4095863b0cfe 0xbd435580fb0222 0x29ca453c8c70d76 0x18cc46349f199fa)) (q (w 0x1adc0a785ef114e 0x61c5298512829f 0x1fec2cc86bd0a2e 0x17be53389e68b33) (w 0x440bd8cfd04b1 0x236400588bc8c67 0x31cc2a28c7d09e2 0x229e17a86ab035a))))) (q (q (q (q (w 0x308467e827f04ad 0x3c2894a4f8d76 0x294e0c181a7117a 0x80431d81eb17fd) (w 0x1aac0d3818303c6 0x1443584a9385ea 0x1b0452985171526 0x9fc61081a7117a)) (q (w 0x294e17a86ab0512 0x69c549c05103d1 0x1afc41c86c6953b 0x2a74358863b0a8a) (w 0x234c29a4839834e 0x2a7635f854f0bbe 0x231c3028b711379 0x97a55bc2f50d56))) (q (q (w 0x69c35d8cfd16e2 0x231c17a86ab0c0a 0x1ad41ee8c5496b7 0x17846718a250826) (w 0x1aac46381ad0c0a 0x15ca512c6b105ea 0x79c109800f1672 0x177c5b881811832)) (q (w 0x31ba59cc605118e 0x15f25afc6c504c2 0x60c61084ef0476 0x181410f8ab702ea) (w 0x1aac46381a7035a 0x9fc5af4ab785ea 0x18140d381751842 0x2efe46382f50d56)))) (q (q (q (w 0x2efc2158b2f084d 0x60c12986bd11a6 0xbd435581ad02de 0x2cbe3028569118e) (w 0x2f9435e88d31671 0x6b459784f303ce 0x15a446382f50d56 0x1aac1448a4e965f)) (q (w 0xad45124a4f85ea 0x6640288b7104be 0x293c3628b5b086a 0x18140f38be50d7a) (w 0x13cc186865f034e 0xbd435581ad0ad2 0x289659786b3118e 0x9fc362843516bd))) (q (q (w 0x181451281751842 0x231c17a86ab034e 0x2cbc359830d0cbe 0x293e42f86c0944b) (w 0x98448d8c9f0b39 0xa1436282ff061a 0x308416c88370d86 0x2cbe17a86ab04f6)) (q (w 0x16240a785f914d5 0x17a435b86c70b0e 0x16742cf82790a3e 0x98435c86a50d5e) (w 0x327c0da86c10cbe 0x1b1417a86ab034e 0x2cbc18682ff050a 0x265213cc27b1842)))))) (q (q (q (q (q (w 0x147e212842906b6 0x19fa47dc8fb0d65 0x125c35b4a6b819a 0x18760a1861d0cfe) (w 0x30ba597c2bf056d 0x1aac11b8c21034e 0x2ce613c88c705ea 0x80412788390d81)) (q (w 0x307415b81eb038e 0xa7441b8a5309e2 0xbd43558167034e 0x2ce413c88c7061a) (w 0x246c60c88fa9073 0x9842778ceb0d86 0x6b4362830d0cbe 0x23ee46382f50d56))) (q (q (w 0x1acc45d843512dd 0x60c12f8c190026 0xbd435582b711f6 0x231c186865f04c2) (w 0x246428648fb8d8a 0x308413f88fa92df 0x1aec59c883919fa 0x9e613c82f50d56)) (q (w 0x78c55b8a250d85 0xa044638191031a 0xd44289427984f2 0xc6414d483989de) (w 0xbd435582790c0a 0x23ee07d86c684f3 0x231a512c00d19b9 0x9e451285e71892)))) (q (q (q (w 0x29cc47d4a5391f6 0x28944b14ab784f2 0x2d6e0e181e29673 0x1aac2ef8adb17c1) (w 0x294c361891b05ea 0x2d7c56386be96bf 0x1b0c363891b0d82 0x2adc109821f0562)) (q (w 0x23ec17a86ab0bbe 0x1b02563c2bf14a6 0x2d7e52986c50a32 0xbd43558ac7056d) (w 0x1b0c2ef8c80977f 0x1aac47d8ac7106e 0x2ffe5df821305ea 0x151260bc54d0ac5))) (q (q (w 0x18ea60fc877038e 0x187454f4c2f83ee 0x2eec0a7854d0d4e 0x9e418e85e90a8a) (w 0x2ffc3638c1f158e 0x20dc28084f10d5a 0xbd435588fb158e 0x33f20a7cb5f0d82)) (q (w 0x9e435d88a71672 0x231c17a86ab11f6 0x84c0a782ff1902 0x20dc36185df177e) (w 0xbd435588fb158e 0x197c28b8a88829f 0x4c04a86b30a22 0x9e40c3825d0136))))) (q (q (q (q (w 0x53c35e8a530d8a 0x327c2cc414f91f6 0x144647d8279012a 0xadc1098adb029d) (w 0x2b1c41b86c30bbe 0x246c17a86ab11f6 0x2b1c52988370d86 0x53e17a86ab11f6)) (q (w 0xbd435582b514e5 0x16660a788fb04f2 0x289412b8ca919f9 0x23ec13c86bb0302) (w 0xbd435588c7034e 0x239462a461d829e 0xf7c2d886b50bca 0x15bc2b9858307ba))) (q (q (w 0x1aac0d682790bbe 0x15ce2cc814f05ea 0x1b1428c82771845 0x81435986c10ae6) (w 0x84c67e809b0026 0x289412b825d03ce 0x21a435e88d30302 0x1aec414865f0c3a)) (q (w 0x69c35688fb04f2 0x231c0d684f30d86 0x15ce0a782f50d56 0x95a2ccc18104ad) (w 0x1dc2b9461d8306 0x23ec13c82f50d56 0x1af40c38cd88ae7 0x13cc2f386c7153a)))) (q (q (q (w 0x67c35d8cfd1272 0x53c15a85730d82 0x1aac47d8ab7043e 0x144412e414f85ea) (w 0x9e42f3891b0d8a 0x1b0c2b986c105fe 0x23ec55b817b043e 0x53e0a782f50d56)) (q (w 0x96412e817d19f9 0x11bc4f785d884f3 0x14462f481a088df 0x2eda2b9c09b04b9) (w 0xcec35845d98406 0x1ad41db8b349053 0x16d42db8bb30d7e 0x178c21886c7114f))) (q (q (w 0x229c2f149ef829e 0x329464f48a7829e 0x27bc35988a70856 0xb6416b8c2105fe) (w 0x179c3628315061e 0x1b1c16d867f092e 0x10c465286b2914f 0x178c5d9842b193e)) (q (w 0x1b1445386b1077e 0x53c18785e7062a 0xb6416b8c2105fe 0x1b1c35b84970342) (w 0x229e36082db0cfe 0x27be361806b0d7d 0x1762529c5b30b6a 0x16cc2b74a89835a))))))) (q (q (q (q (q (q (w 0x30e461d8cfa953b 0x9fc1448cfa953f 0x6640098278956f 0x2b1e0be850d0a2a) (w 0x2b6e17a829b0cc9 0x2ce633584c10cbd 0x269421084750759 0x126419a8b39067e)) (q (w 0x2ce60d0849b0ce2 0x2ce426a87f51391 0x12f432f49c98342 0x272443d8b398cda) (w 0x197a4e4c1a10ce2 0x27245afc6690986 0x2efe338816c9393 0x33125ffc7a702d9))) (q (q (w 0x308e142828119f6 0x1bea632c75f02d9 0xaa634c76102e2 0xfc47048b7916e) (w 0xbd417c86f498d7 0x23f62df88fc98df 0x31c62df85bb0e49 0x31ce04980890cd5)) (q (w 0x1ac263ec03901f9 0x1c62640c4bb097a 0x327e33286ab0116 0x31cc331808b0df9) (w 0x46c08f864c994b 0x338e3ca816c99bb 0x2382673c7a302d9 0x5c43dc4d0782e2)))) (q (q (q (w 0x6842f14d098e1e 0x17cc28f847c9a17 0xd943e84d0d87d2 0xd843e84d0f86ba) (w 0x130c1d34d1186b2 0x345617a8a2e9a27 0x345e19d8049074d 0xaaa68cc0930495)) (q (w 0x16e43d04d1b85ea 0x310c0c58ce29a3b 0xaec11881e503d2 0x168c4ff4d1f857a) (w 0x4744024d2199d6 0x34960d588369a47 0x349e187827b1846 0x1e645e280770bd6))) (q (q (w 0x1e842d9879d0b6a 0x23aa694cd1d0e3a 0x6ac15b82bd08f2 0x34a42d18ab70afe) (w 0x1c745e280771a42 0x1e742db87811a3a 0x1e842da87990b66 0x34a60b88926978b)) (q (w 0x34ae0248cc90eb9 0x21aa5adcb5b153d 0x78c35b884903d6 0xaec006804b057e) (w 0xb445c54d1f9a3e 0x2eec34986b703d6 0x207a5c5cd1f019a 0x347e1f48cbf1326))))) (q (q (q (q (w 0xc1a5c5c1ad1715 0x1a4c35b82d1022e 0x1246914d2d819a 0x25c3ae866f0d6e) (w 0x26046868379010e 0x68457488951a5a 0x1cdc5c586e30f2a 0x45c5084d238f42)) (q (w 0x2f406686930d6e 0x284639b87010342 0x34ae3ca803d1a55 0x34ac04981a10219) (w 0x1b8c691876f1422 0x2f1438087371716 0x347438e85b30f3a 0x1e042da87990bbe))) (q (q (w 0x3462696c7a10b6e 0x2e2c37181710606 0x348c3b787010e6e 0x1e742da8799178a) (w 0x1e842db87810b66 0x34b42ef8d1d0e3a 0x5c435b8d2b03ae 0x1b8c691876f1422)) (q (w 0x1e6438087371716 0x2f142d9879d0b6a 0x1c743d085b70f02 0x28f2181c5df1a3a) (w 0xde42a383b10a9a 0x67c01e80490eba 0x1e042ef81d303ae 0x1e842da87990b6e)))) (q (q (q (w 0x179c3cf879b0a32 0x1c040b886b70606 0x23c1164a11978a 0x177c2cd824b048e) (w 0x18b42738504811f 0x23c1328a3d8bf2 0x5c450881ef03e2 0x16cc68e86cf0f26)) (q (w 0x2f1438087a10b6a 0x179c3cf879b0a32 0x2eea047c6b70606 0x1e4e0d682b70626) (w 0x1e4c10e88971775 0xc0c04786e3035a 0x1e7468e871d0f2a 0x1e842da87990b66))) (q (q (w 0xc0e08e8306811f 0x68a508c63304b9 0xbd415482ab005a 0x68e1cc855c805b) (w 0x23825c5c0490eb9 0xcc2534bc58092 0x201268ec0f701e6 0xbc40a74d23807e)) (q (w 0x34b617e814e9a57 0x1f564ba87d50e7d 0x265a4bac1910419 0x64c10649978a9e) (w 0x1af2697c06d00d2 0x78a698c673023a 0x15fa699c2b7049e 0xcec1d24d35843e)))))) (q (q (q (q (q (w 0x20660b388189a6f 0x1ee2fd807b0141 0x2860e681c700d9 0x143a2fdcc9509a1) (w 0x5dc0f3450f830a 0x34ee6168a729a73 0xefc3ac8a491595 0x1cca69ec779076e)) (q (w 0x31742f3877910b2 0x34fe37e817103a2 0x5c40e88c5d03a5 0x25ac6624d418dfa) (w 0x7bc2fc822904ca 0x1b2c3b88d4103e2 0x1bf40b881d118ba 0x16242cd496b8efa))) (q (q (w 0x139c31685f918bb 0x335c2cd4d418ad2 0x1df436587711a82 0x87c69d4d418efe) (w 0x16e43bd87191a77 0x35163bf8d438b66 0x35a6a3c1250d65 0x1c6206bc5850b12)) (q (w 0x352e2dc8d498c26 0x17242cd4d4d8efe 0x29926a8c3051a9f 0xf445244a658596) (w 0x221c0908acb0c92 0x2eea6a9c6b310ea 0x1c646aac1ad183e 0x6b460f4d578586)))) (q (q (q (w 0x35662dc8d4d0e32 0xbfc2f18d530bd5 0x356e27187770612 0x17ac1858d530bc5) (w 0xe2c2284d5385fe 0x284400381ab0172 0x19ac0a0809504ba 0x354c130888f04ee)) (q (w 0xb442f587190d1e 0x1dcc6ad877f0586 0xbfc3be877709c6 0x351444783049aa7) (w 0x356e6a982ff09c6 0x1de428c8d4f0efd 0x356e6ad8d530efa 0x354c6ad8d45111d))) (q (q (w 0x221a6a9c2ff09c6 0x178c6adc875064e 0x15a43bb84e31abb 0x9c459d862d09ce) (w 0x14640fc81fb1a82 0x1de43b886cb0efa 0x7d436f8d4d1aa6 0x1de43bb8d5303d6)) (q (w 0x35362f48d0a9a83 0x357e6a08d538e66 0x15126accd590efd 0x35144b5819f154e) (w 0x18b469e8d590dbe 0x16dc3bd84e70eda 0x1dbc3bf8d5f0b66 0x138c6a087330bd2))))) (q (q (q (q (w 0x1df43bc85190eee 0x160c4ff8cd692d7 0x350669686de9a7b 0x25ac17a87191aaa) (w 0x1aca4b5c4e30eee 0x84c15581018202 0x175c2c1857d0557 0xeca6afc2c31376)) (q (w 0x178c443804d128a 0x146444485b5076e 0x7ac0fe86490efe 0x153c3be85190ac6) (w 0xf6436f4d618efe 0x1dfc2a7877d1ac2 0x1dfc2da8d5312d6 0x351c1854d5392d6))) (q (q (w 0x354e6a987789ac3 0x3ea6b1cd3d01f5 0xbd438c826100ee 0x358c2cd4d658efe) (w 0x1dfc17a87190efa 0x354c3bc85191aca 0x1df44b584e50ef6 0x230c3bd496b89c6)) (q (w 0xa601481569aa7 0x55e3bf8d471375 0x1dfc2f281a11aa5 0x6d443b4d6392d6) (w 0x98c133819f0bf2 0x18b403b86fd1a7e 0x1dc46b1856909ce 0x1b7c6b082610d96)))) (q (q (q (w 0x1ccc0ab87191aaa 0x25ac2f2876f0bce 0x342a0abc4e30eee 0x17946aa87190b72) (w 0x1de40ab81f50dbe 0x25ac2f387330efe 0xb20abc4e30eee 0x179468542638456)) (q (w 0x1dfc6b1c5b51a7f 0x55e0ab896b1acb 0x123e249848f0c3d 0x55a249c01113cd) (w 0x25ac2f387331a56 0x6d40cf887682af 0x359e04a866a92d7 0x984447827711b2))) (q (q (w 0x55c17f877510aa 0x35a638c85e50efa 0x17e40da81af10ed 0x35a442a8a4504e2) (w 0x138c36587710e32 0x55c1f0862d0eee 0x35a62f2877d0ef2 0x17e40da809504f1)) (q (w 0x223c13b82710cd6 0x1dcc3b8826104ea 0x18b417f87750d96 0x17943be815707c2) (w 0x74c01481d69ad7 0x62466c816f0053 0xc1416582cf0bf2 0xa7c6aa86df1ad6)))))))) (q (q (q (q (q (q (q (w 0x138c36587711ad2 0x18b430587770eea 0x6262f2815707c2 0x8840cf816710ed) (w 0x35a62be82130552 0x1bf4335cb2b0cd5 0xb3c2fc826704e6 0x358413083090596)) (q (w 0x1dbc6a386cb0ee2 0xf8431687750312 0x7d436f418982ae 0xc1a139c7791aaa) (w 0x7e459d8d4704c6 0x17943b7877903ea 0x16e430586cb0ee2 0x157c3bc42638586))) (q (q (w 0x2cec06b8271058a 0x1dc43bc8a4503f2 0x624131877d0d96 0x98e0ab83e10c5a) (w 0x138c13182730e31 0x185a0c4c1890eee 0xd5c1c283f50b0a 0x260c49085d70ac6)) (q (w 0x314a131c5b50a9e 0x7ec2eb85850b12 0x9ce2da854f03f2 0x138c2a78a7f0ac5) (w 0xb3e0c28a80858b 0x55c3b8874904c5 0x6246b1877d0586 0x358c139877c84c7)))) (q (q (q (w 0x1b2c3b8877904c6 0x1c64161818902ae 0x223c69e85d684c7 0x16d417f84e3060a) (w 0x153c1318d630efa 0x58456343578312 0xd5a1c2c18319b2 0x1b2c3b8877904e6)) (q (w 0x6246b1877d02ae 0xd5e5b888d884e7 0x6243ba82c50ef1 0x127416942c582ae) (w 0x178c29b887506da 0x7d436f8bbb033e 0xbfc3bc85eb0a9e 0xb443478d630b6a))) (q (q (w 0xb140f5818904c6 0x6641ab418984e6 0x21a40c18cd9032a 0x6260c4877e84c7) (w 0x9ce2868ca919b1 0x1ccc3bf85b91a99 0x9942fc42c58312 0x124359426584da)) (q (w 0x7541fac75904db 0x58443b819f069e 0x55c3ba851519b2 0x138c6aa86df0bce) (w 0x69229bc1890e66 0x91c125815d00ea 0x1bf429b816f0052 0x178c2d9877b1a76))))) (q (q (q (q (w 0x1dfc2f481a10bce 0xf8431686110c16 0x1ddc6aa86df02ae 0x1ccc27182c50e32) (w 0x68453d40298312 0x1ccc0aec77f0bd2 0x25ac0e9455f8312 0x14dc37e816f04ca)) (q (w 0x178c2d9877b1a76 0x17a40d086cb0ee2 0xa42f3877d0efe 0x1b7c0ab83e10c5a) (w 0x1c642af87771aaa 0x62439984e3058a 0x91c0b7896e8053 0x35c1148cc50426))) (q (q (w 0x1bf40f881ef0bf2 0x35543168d3b0dbe 0x1c643bb83e10ef6 0x178c16285b50b66) (w 0x1dd427186cb0ee2 0x1dfc2f481a102ae 0x1ccc2f3877d0ef2 0x99206bc0290312)) (q (w 0x18b436f86fd03de 0xf843bd8d551a76 0x16d42d987190eee 0x1dc42f182c501ae) (w 0x6840ab84e30d96 0x1df43bc877f0bd2 0xa40c487330bce 0x179c69587328053)))) (q (q (q (w 0xe146a040d78052 0x1dd4271877301f6 0xa417a871902ae 0xc22014c77f01ae) (w 0x1dbc6a3877f1aae 0x29ec3bb40d78bca 0x6843bf80d702af 0x30b46ad40d78bca)) (q (w 0x1414109816f04ae 0x67c01485e30552 0x98c3ba85190a8a 0x35c6ac8d570efa) (w 0x146460b8d550e32 0x35c3be82630eea 0x62467987768313 0x1df413187750a32))) (q (q (w 0x6263bf873301ae 0x1c642c18d6919ad 0x7c66ab830483df 0x67c15d80cd10e9) (w 0xb4434785e30a6a 0x1c641828229857e 0x16d42a7826590aa 0x1dfc01481f10eee)) (q (w 0x1ccc0c480d7111e 0x5bc4f38d5281af 0x27b43b6418983a6 0x2f841b680bd019a) (w 0x7c62f2876f0a96 0x6840f8819f0311 0x1c6434782610bca 0x358418489bb05a2)))))) (q (q (q (q (q (w 0x1b7c2f2876f1a8e 0x9dc6b3825c8313 0x74c0b7830504c2 0x1df42a68545033e) (w 0x175c6af8cd68553 0x1df42dc85e30b72 0x16cc6ae42a98552 0xaa438c8d3b0ef6)) (q (w 0x3572154c1890dbe 0xaa416187191a76 0x35c39981891a86 0x1dbc6a383088313) (w 0x28743ba42a98bca 0x74c5da81710c1a 0x16cc0cf81ab0ef6 0x1bf436f85e303e2))) (q (q (w 0xb0c38c85e50342 0x1ddc15482d10d1e 0xaa60668ab283e3 0xb1643a8887093a) (w 0x145c28c8a390ee9 0x1a3c16285e31a9e 0xc1442a82d10e32 0x7c43be888f0bd6)) (q (w 0x35c39987770312 0x153c2da85d68313 0x265c38c8d3d0452 0x153c69f877d0052) (w 0x35c36f87330b6a 0x223c13240d78312 0x16d439980291ac6 0x1dfc06b81890a9e)))) (q (q (q (w 0x6264d8877481af 0xc120f8c051103d 0x84c12b822984c2 0x1da1c2ccd70ade) (w 0x20dc5dd81c3156e 0x16e43bd8719035a 0x17940d085e30b66 0x60c1c2877a87c3)) (q (w 0xb0c2dc802909da 0x275c43a43858efe 0xcdc1db839f0eb2 0x9841558256873f) (w 0xe7c2b342ab860a 0xe7e3ba8519147e 0xa42dc85e3070a 0xe163bf83e10efa))) (q (q (w 0x60c0f8c1f1110d 0x14140b781f08a6f 0x178c29b87750a32 0x1dfc1f0877d0052) (w 0x70c54f807683e3 0x16cc3bd88371776 0xe1438c81ad03e2 0x7c636f87770efe)) (q (w 0xadc1c2c2bf0609 0xf8666b856f0426 0x16e43bd8cd71215 0x223c42a45378efe) (w 0x16e42f181a10bca 0x16922afc77f0e66 0xf143ac8649009e 0x1a3a2b1c3b7077e))))) (q (q (q (q (w 0xb4415d860b819a 0x16dc3b68309057e 0x6843b785e31a8e 0xf843bd4611835a) (w 0xb1434743e18052 0x13b41cf42c585a2 0x6b401485e307c2 0x1dfc30885e50efa)) (q (w 0x1dd428c8d50873f 0xe7c2d9877b09da 0x18442f2877d111e 0x1ccc3bf855f0e32) (w 0x1ccc36f81f101ae 0x1aca0f8c77701ae 0x95c0b781d70206 0x84c4dd830504c2))) (q (q (w 0xa43bd8cd70ade 0x178c0d085e50efa 0x26ea081c77f0586 0x1464282816f0556) (w 0xb0c08184ed0eea 0x17943be877f0052 0x2cb2081c5e30342 0xb140d042ab84c2)) (q (w 0x84c1558304858b 0x1dec2788cd70ade 0x6842f2877d0052 0xaae3bf8719058a) (w 0x14140b7822913cd 0xaac27687750a32 0x1df40818719058a 0xa42f181a10bca)))) (q (q (q (w 0x182c49741038efe 0x98403b42ab85a2 0x1c6410f82ab060a 0x16dc2dc877b0eda) (w 0x40e3bf81030b66 0x14dc38c82c50609 0x17943be877f0052 0x13b40c442ab8342)) (q (w 0x17943be888f0556 0x1bf401485e30342 0x62639980d70206 0xcdc01e893d07e9) (w 0x1dd40b8850903ae 0x16dc3bd876d09da 0x40c37e81890b66 0x35c39980290efe))) (q (q (w 0x992081c77703e2 0x6262da854f0052 0x98444782770cd5 0x16d469f877d0312) (w 0x40c29784ef0e66 0x345206bc77f01ae 0x35242f2877f0342 0x35c0fa86df03d6)) (q (w 0x1bf2081c7770e66 0x6263be80290a6e 0x34520f8c59b0ef9 0x1c62132c77f1ab6) (w 0x2b62155c77f145e 0x4042eb82ad0a9a 0x16e4155830703de 0x4063bf87190586))))))) (q (q (q (q (q (q (w 0x1c6416185b903dd 0x223c08041ef8efe 0x35c0fa86df04c6 0x1c6413287330efa) (w 0x5560aa85048203 0x57c10986090059 0x16e42c185890afa 0x180428c8154805b)) (q (w 0x57e13881558be2 0x1dc4122802d03e2 0x7ec0fc80290d96 0x1ccc16180d703ea) (w 0x14643bb82650efe 0x166a016c1030efa 0x1464016888f03de 0x1df43bb81010eea))) (q (q (w 0xb639987190206 0x60c0f3804f13b5 0x5543be41018b72 0x7e40fa81fb0206) (w 0x1b2c014873301ae 0x1df428c8c5d0ee2 0x4043ba815f0206 0xa43658771048a)) (q (w 0x1b7c0fd81f903d6 0x35c0fe864903ea 0x1ccc38c81030efa 0x2ebc3ac41018efe) (w 0x28fc282833902de 0x85a0aac5190052 0xa451f81551116 0x7ac2c48b3b0c42)))) (q (q (q (w 0x7f432481f50dbe 0x62427687751a2a 0x1c64080802d0eee 0x35c081877d0efe) (w 0x166c3b886cb0e66 0x62427687750a32 0x1c640168101111e 0xb6081877d0eee)) (q (w 0x1dfc080c4ed1aa5 0x55463b877482ab 0x7940b7804f110e 0xb46aa81ad03c6) (w 0x7d436f81eb0052 0x1ccc06b81fd0c92 0xb6081877d0eee 0x1ccc0fa8c510dbd))) (q (q (w 0xb2081c0d703d6 0x335c2eb41559aca 0x14644068b9482bf 0x7ac01481030eea) (w 0x7f432481f50dbe 0x5543be873301ae 0x5560c28b948207 0x1b7c0f5810309de)) (q (w 0x35c0fe864903ea 0xb6016852f0e66 0x1dda06bc54f1585 0x40e3bf85b51ab2) (w 0x342a0c4cd4d0059 0x40e01685e90206 0x1dfc2f481a10201 0x6840ab8103005a))))) (q (q (q (q (w 0x406016877f0bd2 0x16dc3b685630acd 0x1dd427785190312 0x17a43b781030202) (w 0xb42f3877d0efe 0x1dfc6a581888203 0x1dda080c10103d6 0x406016810102ba)) (q (w 0x17a43b7826d0c35 0x150c1c889b48207 0x40a0abc3791596 0x1d642a6854306da) (w 0x16cc3bd84ed02ae 0x40e3bf85b70eda 0x40c59285171409 0x1db427681570eb2))) (q (q (w 0x6242d985b70ef6 0xb43bf85e90ede 0x1bf2081c1010dbe 0xa40c48d451012) (w 0x1dd428c81010dbe 0x7be01685e70efa 0x1bf410f8d2713cd 0x1c64282816f02e2)) (q (w 0x7bc27881890b72 0xa408187750a32 0xb42f3877d0efe 0xb2080c1010dbe) (w 0x4043bb402d82ba 0x144494402d805a 0x40e5128cd08203 0x34ac016c02d0ef1)))) (q (q (q (w 0x62610f879282bb 0x184c54481ff19f5 0xa6c471818909e2 0x35040d68d550baa) (w 0x1ccc01682f50e32 0x32b40f1418982ba 0x20dc662831305b2 0x2b0c10f85e711c6)) (q (w 0xbd438c85df0052 0x6243bb80fb0a9e 0xb40ae87330ef2 0x1ddc2a785df02be) (w 0x1de42f3877d0312 0x3504016815d0e66 0x3ec016415f805a 0x333c2cc41898efe))) (q (q (w 0x1c643b982b7034e 0x57c15f802d05ea 0x57439981890efe 0x1dec66b856e82bf) (w 0x1df40af8213043e 0xa40ae87330bce 0xb417a87190bbe 0xa60168d410312)) (q (w 0x3222063c0c70bd9 0x57e276815d82f2 0x62616182f5060d 0x21d20f7c2f50bc5) (w 0x11f20f8c88706f2 0x18d41f541f987ce 0xf1c52441fb8b02 0x9962dc8d1a842f)))))) (q (q (q (q (q (w 0x9b6197849b0dc9 0x32da132c2c304c9 0x200a155c5b905ea 0xbd447e42ad85ea) (w 0xce62e181ee858b 0x31a1cfc1f51375 0x2fc16240c78186 0xf860028066817f)) (q (w 0x1aca1fac04903b1 0x71c2a34509994a 0xbd456245378376 0x158e0cc8a7c8abf) (w 0x8c6118823704ad 0x17563ac8049107d 0x17c644083e71021 0x1e22300c26b060d))) (q (q (w 0x1a12304c5b50b6e 0xf04456460b84d6 0x184626684310ed2 0x69230bc5b30f19) (w 0x286c37f41a58bea 0x188601f86068beb 0x1c3231ac48b0999 0x6f4174466b8c2a)) (q (w 0x1a7a365c2b9057a 0x16dc23746df8b66 0x1b961ee8a0c88df 0x1dbe18f83230831) (w 0x1e60ac80790349 0x28620acc1f310d5 0x34ac2f141a580a2 0x1dce1e287c88ee3)))) (q (q (q (w 0x151a3c9c42b1419 0x16dc30b48038aae 0x16d42d987be8c2f 0x2156168868c907f) (w 0x1f8a445c4ed0d35 0x6b421c488f8676 0x22b610989d08873 0x200a471c0490c0d)) (q (w 0x303c08648fd8356 0x181a485c6ad0056 0x10c432c492f807a 0x2132308c611099a) (w 0x21324b5c6a1199a 0x25ac24b87cf1996 0xefc32a46118c22 0x1c42426cc470c8e))) (q (q (w 0x23ee07d88fb05f6 0x185c3c885bd0f99 0x185e2da87988b7b 0x1c424b5c5250a25) (w 0x12ac3c5496f8b6a 0x12241e0875a9363 0x7924ddc4cd09a2 0x27b60d389db8402)) (q (w 0x28163548b210d81 0x198a50cccbb0d51 0x199a50ec93516d2 0x197a49ac93512f2) (w 0x25e62068ca5011a 0x19b22fac5f50e21 0x22c6004a459436 0x8140ba81e69493))))) (q (q (q (q (w 0x29f60bf8aee94f7 0x1e6253fc26b1055 0x181c3854a818b82 0x29060fa8a409567) (w 0x1afa562c84d09a1 0x12243254ac79096 0xb443e44ad98cb6 0x9ac47a4b2d8d3a)) (q (w 0x1254248861e96d3 0x1aa430086c48923 0x141e19d8506892b 0x327230fc5b90f21) (w 0x98412e4b9582fa 0x1334235856a975f 0x311e2db8710982f 0xc2a597c19f165d))) (q (q (w 0x30c2178c12505e2 0x6404a804d030e 0x314e01880f89863 0x2cb262ec02300cd) (w 0x123a415c3071056 0x16e43934c8994ca 0xcc07a4c9d8f92 0x127c03f80f4996f)) (q (w 0x333603e80b09977 0x2c8a30fc5c50c3d 0x86c6744b23850e 0xbbc2f14ccf84fa) (w 0x33ce1cb806899a3 0x4e609881390c71 0x342e3e485b50f79 0x18243c885c10f85)))) (q (q (q (w 0xffc20380b28c13 0x34f610e82b89a37 0x34fe3e485b70f15 0x350616f82dd1841) (w 0x1da2305c60b0d41 0x2ea6a1c6fb04d6 0x84c54e4d4580fe 0xc2254ec4e31236)) (q (w 0xefc4df4d4785de 0x352e08c86889a93 0x1a1a6a6c1bb02d9 0x170c3df4d4f8232) (w 0x1f0a638cc710e52 0xb6c34d45bb8b76 0xcec218895a9aa3 0x1cac2e187c09aa7))) (q (q (w 0x46409186389aaf 0x1f042e0878e9ab3 0x357600880b29ab7 0x1c92617cc2f0d81) (w 0x16d43964d5f8b72 0x330c3634d618b86 0x1bd42e187089ac7 0x1afc2da86c69acb)) (q (w 0x356449f863a9acf 0x35661df8982927f 0x35a638b80490d55 0x5b230fc61f10f1) (w 0xdb4318487989fa 0x30542dc889c8c63 0x16fc2dc87cc9ad7 0x1cb42d987289adb))))))))) (q (q (q (q (q (q (q (q (w 0x941ea4d6d9ada 0x35be0368067070e 0x35c635881230c8d 0x1e1a6b9c5b70c95) (w 0x35cc32d4d758b6e 0x35de08a86929ae7 0x35e6092811f0ccd 0x35ee09281370cbd)) (q (w 0x35f637f85c50de9 0x22c2f18433182d 0x18dc1048bbe982f 0x19726bfc123023e) (w 0x19fa6c0c11f0232 0x360e6c0865f0256 0x27326c2c7a902d9 0x10ec3b44d878092))) (q (q (w 0x17042384d898cd2 0x362e3c2816c88e3 0x18da6c6c43b0e55 0x36241e086590876) (w 0x2b826c7c4cd099e 0x1f3a6c8cb730382 0x19926c9c67d0876 0x125c3504d8d9b1a)) (q (w 0x1a3424b876a9b2b 0x13342448cca9b2f 0x12246c94ccb89a2 0x10cc3bf4d999b1e) (w 0x36543e74d9b8cfa 0x332e6cc8cca9b2b 0x133c6c483bf0fc9 0x197a6c4c4c5099a)))) (q (q (q (w 0x18da09ac123026a 0x366609a863b023e 0x1d826cec8c31825 0x19a43b4876513ea) (w 0x3e420380829b3f 0x28bc38b4da181e6 0x29243604da39a5a 0x13446d183bf1a5a)) (q (w 0x3696104831c9b47 0xb846094da78286 0x357e6b08d5e9b53 0xedc69685e3166a) (w 0xde44ae4da39b46 0x36b669685e29b57 0x1aaa6d1cda309a1 0x368e6d1811f1a2a))) (q (q (w 0x1daa6d7c2090859 0x36c6045811f1802 0x178c6b08b350f85 0x36c408f84d1076e) (w 0x368e6968da30d8e 0x36ce17182e11b15 0x13ae38b84eb0eb5 0x34b46dac61f0bc5)) (q (w 0x2b626d1cda31b6f 0x1d9a4d8c4891362 0x13aa6dcc11f1492 0x292438b44eb9802) (w 0x368e2198da29493 0x1da6ddc4ed1a75 0x26f26dec21f1a4e 0x2f451a4dbf8016))))) (q (q (q (q (w 0x33ec16c82b91b83 0x34b46de82f7198a 0x179c10f808b023e 0x36e26e1c1d11b46) (w 0x1f326dccdb11186 0x178c2ddc83f0b76 0x27c627c89f0907f 0x24e26e2c3b7167d)) (q (w 0x27c64f88dc19b82 0x27c413d8dc119f5 0x34b46dc883f064e 0x368c045840d023e) (w 0x16f42f149f19b86 0x34b46e189f11b47 0x178c2dc8a4893e3 0x2bc2524c11f1b62))) (q (q (w 0x36c623f84810af2 0x1c0e1bc8703141e 0x283e6b08d5f0f85 0x29243818d618bc6) (w 0x34b46da89f11a5a 0x58c5ca84f08e07 0xc9c63885e29493 0x29242068d2d1b72)) (q (w 0x36d44f882810e06 0xa0403b47039a5a 0x24f2381c70313e2 0xc9c278834f144a) (w 0x368c140840d107e 0x27c469687031b72 0x26464c8825c8e07 0x34b401683e90136)))) (q (q (q (w 0x2e4c54c49f18e06 0x154c1de8a989493 0x215a573cae709de 0x2db46cf4857877a) (w 0x100c07e8031109a 0x33c1a384631522 0x9444e78d0d0852 0x215c2bd857f19f6)) (q (w 0xfa446f8261098a 0xc6418783e915ca 0x27c413d8285005a 0x1c0c08f809f1a5a) (w 0x100c14089f08807 0x27c61e289828807 0x2db61e281f71305 0xfa429d85e715cd))) (q (q (w 0x100e38184030052 0x14ee3b685d50e31 0x36222eac4891605 0x26ea573c4c50916) (w 0x332c56c8791189a 0x32c25849bb9b1e 0x362c44e8c150912 0xb8c6d344b18c3e)) (q (w 0x179c57389bb172b 0x12c2638c16d189b 0x313608f809f189a 0x31341ee88df18e1) (w 0x100c04f8a730436 0x27c4dd4c4d823e 0x34c68e49bb823e 0x2b9c04189bb18e3)))))) (q (q (q (q (q (w 0x14ec04f84c507ca 0x179c08f87030806 0x3134187831904f6 0xcbc1ea806e9377) (w 0xd1c2158463158a 0x2b4c21484250012 0x26ec42b857f04a2 0x179c6268319062e)) (q (w 0x100c29d809f098a 0x13aa29dc11f0e06 0x972275cd2d010e 0xa04275885782f6) (w 0x13ae201811f0a76 0x133456c89b10ee5 0x32c3c8453b89a2 0x2db432c47738e5a))) (q (q (w 0x364c21d87e50f82 0x47c04f84c50a76 0x1c0c04d80288a77 0x26c659984268fcb) (w 0x252c5ed87ef0765 0x9742f3834d144a 0x27c26280290fca 0x14ea4ddc4eb0e06)) (q (w 0xf7446f453b8806 0x2de2258c16d0962 0x323427c8ac5801a 0x2ef431a4ad384be) (w 0x25742158375094e 0x252c2bc84270106 0x2b4c4d4834d01a6 0x14ec08f809f098a)))) (q (q (q (w 0x26c18c828504f6 0x13ac4dd8703005a 0x14ee0e88d2d0806 0x5a431ac04d16f1) (w 0xb404d853b0962 0x1c0c69689bb04f6 0xb2201c4eb0806 0x1f9442b44b18136)) (q (w 0x2802201c4030502 0x308a275c16319da 0x61c4de453b84f6 0x331427787e58136) (w 0x36f417b802d0bce 0x7442018857843e 0x2272201c7031a5a 0xf0432b49bb9b3a))) (q (q (w 0xaac3504a018ece 0x1f12569c72b0f9e 0x1daa56cc7c91186 0x26c2573c7671186) (w 0xeca4d8c34b17a2 0x4466c4b6d9816 0x1fbc4eb83ee97a3 0x14044d847ef87ee)) (q (w 0x100c6b68dac9363 0x313627d850a9847 0x34b45738afd15b1 0x13ca573c11f0806) (w 0x26c44fd84270fde 0x2b9c258802d0696 0x27c69684c50bce 0x2312258c4030e06))))) (q (q (q (q (w 0x1e8a3f7c93908f2 0x322c67e8cf90ff6 0x97257ec2191b0a 0x2bf40b4809b158a) (w 0xfba562c5e714e6 0x252c4d4854b06f2 0x26ec04d883f0356 0x2b9c0168ac504f6)) (q (w 0x1c0c69684b109e2 0xc72258cc230806 0x1daa41fc2db0286 0x2842562c7670b66) (w 0x594140802d0136 0x1c0c69684b102c2 0xd2c21344b19846 0x2b9e46187ca8e07))) (q (q (w 0x27c69685e71b26 0x100e258843b0806 0x12c638b85c50eb5 0x1094214835b08c5) (w 0x308e1a5881a95fb 0x36b2665c14301ed 0x33b635586c70b72 0x34b44614d1d8806)) (q (w 0x347403b86c31b13 0x1afa6c7c4030d8e 0x36ec41b84e301ae 0x1b0446186c31a42) (w 0x9ec61082d91a5a 0x363c1428d1d0502 0x35e20186c714a6 0x33ae69284ef19d5)))) (q (q (q (w 0xb6406b88c30d86 0x9ec14282811842 0x100c69686c71b1e 0x345433e40d79a3a) (w 0x1a72201c0d70cca 0x12ac3e487270556 0xfc36b82590426 0x1b5e173831c8557)) (q (w 0x19e268ecb2b0805 0x21e46704d8f9186 0xb84171887999f6 0x1994517867c9b3b) (w 0x2644c84d9f9a5a 0x1dac6a487ba9323 0x368e2dc87c90f9e 0x1cac38b8d490e45))) (q (q (w 0x187c1bc8da30e4e 0x7ac10785370bc6 0x4fc0e88d9d063a 0x179c2018d2d10c6) (w 0x125c31c4d1d9a3a 0x24fc15584cd0cb6 0xb2155cd1d1a5a 0x84c56984310622)) (q (w 0x3474155842b14e6 0xaae2f384031a5a 0xc46539821b10f1 0x21e60e88b9510c6) (w 0x58c0b0820b0dad 0xde45128d6e8daf 0xc746db81c911d6 0x21e436b83110412))))))) (q (q (q (q (q (q (w 0x100c0a484c503a2 0x35b42f141c98556 0x35820e4cd2d0392 0x2fe20e4c1c91a5a) (w 0xaae3e287bd1a06 0x367a0e4c1c919d9 0x72606b81c90506 0xc4606b85e70cf5)) (q (w 0x2caa201c5bb1b59 0xa0c03b46d78506 0x179c3e78ae710f3 0xc460e48d2d0622) (w 0x34b40e480771b1d 0x324c26648eb81ae 0x34b426281d110ae 0x215e18885970392))) (q (q (w 0x2b4e06b88eb0cf9 0x125c33680cd0cb9 0x87c42b82b90912 0xa045df82d90cfa) (w 0x72406b8ad304f6 0x35c33e8d2d1b1e 0x33ac4db867890af 0x26f400583e0936f)) (q (w 0x35fc5df8031030e 0x87c6dd82f709d6 0x360409186370222 0x9e4008825687c3) (w 0xb6c18e8b950c32 0x165c1f08d8e8c33 0x26dc5df43e18cfa 0x23ac130827b0502)))) (q (q (q (w 0x19dc1f086730a32 0x19f442b8d8105b6 0x72406b8d2d03a2 0x14321f0c3110b2e) (w 0xf820bec17d032a 0x16cc44e46d78dae 0x5b2475cc1310af 0x165c30849b78d2e)) (q (w 0x18462d9877e8b2f 0x2b4e60f81ab041d 0x2b9e16d813f0639 0x1fbc2cb89910059) (w 0x23ac0d5838b1596 0x29cc569821915ce 0x16ec2de84f10506 0xf8436b88791b5a))) (q (q (w 0x74469681c90622 0xc4616c8da4805b 0xb410c814911d6 0x21e46d6886314e6) (w 0xb61f082830392 0x34b432d88c30cad 0xf8401688790246 0x8644dd45978392)) (q (w 0x4441888d2d14e6 0x21e42cb88630392 0x7241f08283005a 0x1b0c6c486c6805b) (w 0x35c32f828300ee 0x1a72016c02d0392 0x213206bc639078a 0x2820e4c3b70766))))) (q (q (q (q (w 0x2862ad85590722 0x68a1f0c3e9197d 0x7443ea41a3839a 0x9161228978839b) (w 0x2a1a2acc4bf1a6d 0x12fc68b455b85f6 0x165e6bf8d78897f 0x255a36bc21f1a4d)) (q (w 0x4840ac47d585f2 0x1fbe0908d2282b3 0xc1243cc2f914fd 0x130c60048eb85de) (w 0x25e617c824c92af 0x15ea24ac14f0929 0xbec68c499189da 0x11c625d84709377))) (q (q (w 0x255a25dc2fd1b0d 0x342c1554a7385fa 0x22c2155c7c70f6a 0x31541f683f9065e) (w 0x29fe0dd81b09163 0x5b2543c8830f15 0x230c3ce4ad38382 0x17a40168d2d0f42)) (q (w 0x2fe606685d0977f 0x36ec600c08f0f2d 0x16d42dc87990e3a 0x2efc69685e30f42) (w 0x20a435e4bbf805a 0x1c8c19d87169053 0x340e2da865299db 0x17a45df4d178cb6)))) (q (q (q (w 0x346619b893c977f 0x238268ec0430ab1 0x2efa691c03f03ee 0x153c4414bbf8bce) (w 0x192c08d866c9a4f 0x46c31c4d378d6a 0x27de4fb865e9a93 0x358636381130d45)) (q (w 0x35be16c82d71915 0x35fe16c82d71825 0x338a5c7c2db171d 0xb8418e4d8185c2) (w 0x27dc0898d489b1f 0x36761e185589a93 0x14ea3b7c76f0e91 0x5d44524d9f85b2))) (q (q (w 0x22960e484d082eb 0x368e38c84310e39 0x1c8a6d2c5850cf9 0x1c9439687271a4e) (w 0xb640d688769b4f 0xb5c16c8ad49b5b 0x35dc35b4ad5916e 0x1dfa6bbc93f0c9a)) (q (w 0x1f226dac7a10862 0x16cc3e74db78b66 0x1a4a6dec7cb1b73 0xbdc6624dc18226) (w 0x339a6e1c21f09de 0x361467c859b0a32 0x33e617a8da68b37 0xfa44c589a514d1)))))) (q (q (q (q (q (w 0x26c40c78bd09b0b 0x15ba0c7c4c7142e 0x7dc3f044c78b0a 0x26c657683348fc3) (w 0x2bb6379802d0f41 0x1e3a5e8c60f1531 0x1fec35e4a87950e 0x18ea6d3c6c10d8a)) (q (w 0x35244fb867f024e 0x6ce0d981e2824f 0x1e6a4fbca7b1829 0x35263e387790862) (w 0x1e626d1cda30e55 0x1bba6e3c71d0b86 0x1bc437486ed156a 0x2bb45df88e7156b))) (q (q (w 0x2dec3304dc98bd2 0x18f40a181490d06 0x14642a78561078a 0x1ba437686e30dd6) (w 0x2bb420186f10056 0x23c2f141438222 0x17a40168d2d0f2e 0x2640d58a10811f)) (q (w 0x10ec2a686610a8a 0xc6408884d10ac2 0x17a437186ed0dce 0x1b7459e863c8807) (w 0x100c1db83bf078a 0x1ba437686e30a32 0x37240a1808f0de2 0x1b8a0a1c5e909e2)))) (q (q (q (w 0x2efc47386ed0fbe 0x100e08885e915da 0x100c18c809b1389 0x50e18c80770286) (w 0x2e4431e88330c31 0x28a434185850dce 0x1a9c37886ed0dde 0x2efc47386e31b92)) (q (w 0x100e0a185e915da 0x198404c8283036d 0x1b8c55a842b0876 0x17a4576808f0de2) (w 0x36243ce408f8806 0x6de2f48aed005a 0x1b9c30c8b910c79 0x1a9c2f486e30dda))) (q (q (w 0x1b8c51486831066 0x17a457686ef0b0a 0x10ac58b46198d4e 0x23c0db86f10c32) (w 0x2032047c1430806 0x14644f3814389c6 0x370c37486d71a76 0x2b0a0dbc6ed0de2)) (q (w 0x153c41b840389c6 0xbdc3758ad5198a 0x177c0db8dbb09d6 0x2bb45df802b0dda) (w 0x23e047821f0bd2 0xb40dbcd150e39 0x17a4576808f116e 0xbde105831c811f))))) (q (q (q (q (w 0x1b0c48d84311b4d 0xc6408144eb8d8a 0x307c18e46198636 0xada31ecdad035a) (w 0x322a330c25703b6 0xc3c69981a70b36 0x98413d83170502 0xc3c675853a8b37)) (q (w 0x1e9a29dc21f00ee 0x193c3d887a913e2 0x80c330863d19fa 0x7ac18d81ff040e) (w 0x18f618e853b09e2 0x18f4353c3130205 0x166a30cc08f0c32 0x33f4330453b8a76))) (q (q (w 0x1a9c08181ff0406 0x17a429d86190f2a 0x86444b453b811e 0x166e0c1825706ae) (w 0xc3c67a81a71a65 0x98c27c859b062e 0x1caa29dc08f0a76 0x166e2f182f519f2)) (q (w 0x186629d8d6d03d6 0x134408f81350c6d 0x2540098c950392 0x186460f81dd09d6) (w 0x13c404782070bd2 0x21dc2cd41358052 0x7fc0f5825d03b6 0x13c429d8d6d011e)))) (q (q (q (w 0x35b42cd4135826a 0x307c0ed857283bb 0x4d427881eb03ba 0x180a09ac08f0a76) (w 0x74410d8c151a2a 0x4d42cc820303fe 0x23c081808f0a76 0x1e8429d81b6826b)) (q (w 0x229209ac5e9026a 0x26c0098d99192a 0x81c2f48b2b144a 0x4d4047835711b2) (w 0x1e7c263879c836f 0x86c6b681b70f42 0x84c27184f9112e 0x60c12b826306ae))) (q (q (w 0x14ec04785e9026a 0x6de1df8558826b 0x109a0edcd990bf5 0x2dc42f481db16d6) (w 0x1444268d99001e 0xc5c0c081e70096 0x4d609a8283011e 0x1c7417a8a2f0f41)) (q (w 0x4d62f4853b026a 0x1ab20edc277089d 0x19920eecd791af6 0x1ab2263c713026e) (w 0x171439a44eb9a96 0x49433f453b8e26 0x1ac2275c4eb0262 0x1af22b9c731024a)))))))) (q (q (q (q (q (q (w 0x1cc22ccc73b024a 0x166e39e87351406 0x1cc22fdc04903a9 0x16e46764619986a) (w 0x34ac389463d99aa 0x125c344466185ea 0x19842f146a78e8a 0x1b5e2dc876a8cc3)) (q (w 0x1b7653b8d690092 0x129a373c5b90e89 0x4bc32146e98c1e 0x1ce2097c1390d12) (w 0x7ba09cc6bb024a 0xdb468946eb8c3e 0x1bc61f388808ddb 0x1f7e35f84c10eed))) (q (q (w 0x20361bc881713ad 0x320435a84c30eb5 0x17c62f885a49067 0x22960fa8d271109) (w 0x832473c1f5129d 0x218c0378069038a 0x4a431d865f0032 0x22044738111025a)) (q (w 0xb0466484ef13a6 0x22d40d080cf0cfe 0x1b0435583ab1166 0xb0601484c1110e) (w 0x12742f888a50fbd 0x22d40d086bd0582 0x221c3608bf5119a 0xeac45980290982)))) (q (q (q (w 0x1f7c4cb88848583 0xd3c28a806b09c6 0x221c36082c1030e 0xa426086ab1166) (w 0xb061a784f080d7 0x17c61bc893d12ba 0x139436089970d8d 0x1f7c26086c30d7a)) (q (w 0x1ac2f884f3169e 0x221c01484c10d56 0x1ae0d085e91166 0x257426b85791021) (w 0x17c60d0837913ae 0x1aac2f888450fbd 0x144401481cd0982 0x2c0078b0f04be))) (q (q (w 0x1ac01e800d009a 0x14f2035c8871166 0x28dc49e82110026 0x79c62089290bd2) (w 0x684035818100a2 0x103c281406b910e 0xf662a783d8881f 0x221426086c10d7a)) (q (w 0x1f7c5fa88cd0052 0x17c645985110756 0x13cc605821f1081 0xd3c28a851311e6) (w 0x349c35e4845830e 0x7ac44284c10d82 0x17c40c081e70052 0x1f7c5fa88cd108a))))) (q (q (q (q (w 0x217a2f8c88700d6 0x1af428c88d3081e 0x233401484c10d82 0x26f4512826117ea) (w 0x1ac2f8800d0016 0x2c4de84f317ca 0x1ae03585f1001a 0x24f460581991449)) (q (w 0x13c40c3834f0a26 0x220440883e71596 0xde44da83c710f6 0x68445a888700d6) (w 0x10f42ca406b97ea 0x68457488d10aa6 0xeba2f8c06b17ea 0x1fea422c37317c6))) (q (q (w 0x22963d187a919ee 0x10ac0d089a50f5a 0x23441e3884491a3 0x68427785f117ea) (w 0x1ac04d834d084e 0x1aec261875e908b 0x109c1f18b0c91cf 0x253e0d089a514d2)) (q (w 0x265e36081db0cbd 0x1d8c3b283d90ed5 0x1d824cbc9970986 0x1b1a4e2c6bd0986) (w 0xf6636086bf07b2 0xf64261811d0cd1 0x545b383d9932e 0x22e42f48b0f0756)))) (q (q (q (w 0x2fd4465809b0342 0x26c4228cc7138a 0x211627785f100d6 0x217c3db88f10f75) (w 0x34043e547b78556 0x84c3db87b90f82 0x2664512825f04c2 0x23441e38373075e)) (q (w 0x13bc2f88bf50bba 0x10ac4d483dd0342 0x1ac04d834d084e 0x17a41ec83aa875f) (w 0x271446581a11172 0x98442f82aa87b3 0x60460c825d0426 0x684215844707b2))) (q (q (w 0x27145fa88cb0136 0x1b0426187648557 0x49c46b80b287b3 0xe1c6368817019a) (w 0xcbc194811109c2 0xeaa093c1a10936 0x22e422787b78bd2 0x3092478c3d90342)) (q (w 0x265e0f381e90322 0x864130812711e2 0x3c004825f04ba 0x253c1558427002a) (w 0x26c42283af11ce 0x49e27785f100d6 0xd441f484f30a29 0x1ac093818715ca)))))) (q (q (q (q (q (w 0x262c46f894e824f 0x1522155c1a107d2 0x13f447381af06f2 0xddc58943af82d2) (w 0x13c41d7894f0a93 0x1ac04d81270556 0x253c56588e6875f 0x68444089b48be3)) (q (w 0x18cc15a8802908b 0x23c6198809b04b2 0x23f412f82b510ed 0x109c1308a569333) (w 0x14644cc801511e2 0x21144e283d91196 0xcc4197898706ee 0x2fd40d083af0be2))) (q (q (w 0x26c09382ab09e2 0x6b41c543af80d6 0xebc0c085f1161e 0x26c09382ab09e2) (w 0x9e411243af80d6 0x16bc0b1816104b6 0x144c22184fb0a5a 0xebc0c38b1706a2)) (q (w 0x1ac04d81270556 0x21d4035cbf50342 0x109c1f28b0c824f 0x8960d089a514d2) (w 0x9e63c384bd0d79 0xaae3c884bd0d8d 0x12f43c58d37089d 0x65c481804d149e)))) (q (q (q (w 0x97410d8261053a 0x2fd403588c904be 0xd34213842b16ce 0x89419481a10772) (w 0x8961d581270136 0x1444112800d17a5 0x109c4d4806b04f2 0x896093809b069a)) (q (w 0x109c112805117a5 0x49c04d834d1352 0x20cc4a589a907de 0x896093809b00d6) (w 0xebe35d84bd0f09 0x26a2112c06b044a 0x96a288c94b07de 0x285c2bc85130b5e))) (q (q (w 0xd440c3809b1066 0x68458b843d07de 0x49c1128ae500d6 0x1b1c261876a80d7) (w 0x1e2c25e86c0824f 0x1dd426086bc844b 0x1de426086c084b7 0x246c20787fa8b5f)) (q (w 0x130428c86c311a6 0x25ec23d440f919a 0x1e2425e86be8be3 0x1de626187668eeb) (w 0x211635f84c30ec5 0x2ca3bcc7790d85 0x12f436148d387fa 0xcdc51f48f18f1a))))) (q (q (q (q (w 0x14ce2ee85329207 0x1aaa4bdcc4d1665 0x2bc24ccc7170986 0x130c31d49e7954a) (w 0xf8c44049f18c8e 0x30bc26086489407 0x1aaa508c5af03ee 0x2a9238cc7190982)) (q (w 0x130c37d4a2987ba 0x2d7a261c06b0d52 0x221c0d084471276 0x232c2c2842b0986) (w 0x28de5348886945f 0x239c443832915ad 0x295e5ed8aee949f 0x293c19a8ab5868a))) (q (q (w 0x239c5178a3707c6 0x28be44381a10bca 0x28bc527c98f1389 0x49c2c283d909e6) (w 0x17a41d5826b0ef2 0x130c0d085e51196 0x13840888bca945f 0x16140d082c318b6)) (q (w 0x316c4654ac384d6 0x207c59088b895ab 0x25c008800b16be 0x2b542708111160e) (w 0x1794465826b07b2 0x293c26188870342 0x9ac5178ac31332 0x49c1ec83ab0b0a)))) (q (q (q (w 0x6842f288cb0bd2 0xeaa45cc4c30ef2 0x2a942a1414d829a 0x1de42ee83870722) (w 0x2d7c09987fe9333 0x7f44cc894f012e 0xf741f18c6d13e2 0xf641d58a370b0a)) (q (w 0x17942f484db1196 0x1de447388870342 0x1ffe0938a2f1172 0x197a45cc3731349) (w 0x2fb4137826b029a 0x1ac26086a90342 0x63c1b988d0829b 0x1f9c23d48d189e6))) (q (w 0x1ffc0d085e511a2 0x275c20d88108fcf 0x1ffc3fa87ff0fce 0x1aa426086fc8fcf) (w 0x130436146fd80d6 0x13040a686c291a3 0xa6c0290e32 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231652362),(20,1753174),(21,95663820357678),(22,869295339906777135),(53,1499231),(59,133603213639863),(60,34456821090472030252523530),(61,64469342855604394662855955021918552082),(64,65289853400927223210492040),(71,1116998822742311006),(80,1067481765285863566),(95,4243021385370123362333),(96,3357586662186302021646),(99,14351864159359312584731),(107,702640713217220636),(125,12214837311),(128,1053956124741853350),(129,101167352119471),(147,13825441887),(151,864776900026572833),(154,136352395354206),(156,125906967076897),(161,124805777784935),(166,73147908130906662524362847),(167,516126),(168,133056142106791),(170,127005405601937),(171,129207784661199),(172,292766964282286097),(174,1121523315976298665),(175,9187573052624927580329),(185,75264561522086766345658570),(186,8670811988390934077609),(190,1040455771018895529),(196,562985691509096480),(199,1117019716349255887),(208,1835103),(209,1941645),(210,127007485984943),(217,8633913992795529773222),(219,4169428084752130891790),(220,12215238719),(228,891791900586811473),(230,105562780344367),(237,4464621008332886638617),(238,105563317608481),(247,8188051515),(248,129206979223647),(252,1094495670428672154),(253,1094498968896454834),(267,123709756661965),(274,14630649951),(276,833201669352685616),(278,37178785752499914044407826),(280,103916131229862),(290,83568722632727),(292,252231819058208790),(301,126458199326815),(305,1117019716348993711),(306,562985691509047322),(310,8929237562002467578061),(313,9150625516330419536014),(316,126458467762271),(327,100066296061983),(333,102816552321087),(340,8670960626971927077021),(341,14630748255),(342,6308978747),(352,133056142368967),(354,517946946456313882),(359,127008761307311),(361,990912328102273181),(362,113811266068646),(373,68725785501755),(374,292764215570333721),(376,436884901741330463),(377,1121529911972421813),(378,516155),(379,7121289990348245041297),(385,2398355985748245864473),(390,12416393279),(392,7121285486748886106257),(403,8929282601847367581903),(412,7181418555),(414,194621209362531),(427,1040432681274704047),(440,12175328519691929477130),(446,68915671624569631903293594),(450,851216067862134832),(453,129207784546474),(463,4612194960923368480800),(468,113813011087535),(469,12885680192),(471,15369715807),(476,1094498417932353582),(477,4612240023310941528144),(478,134704604553426),(491,123159329751184),(492,13825343583),(496,133605361377423),(505,8670983144970466771151),(506,2914864812664348262431),(513,1022411131845443691),(517,73752592536779443454320793),(519,614091408131675360360682741847),(520,309521584070567438007627341874),(526,119861331779735),(534,53199119357155448965939336),(539,4612194984015327404061),(540,1058448728514674833),(543,864795044317855900),(551,508942495779250208),(552,1026944424662892697),(554,1121521666642092236),(557,599234011523580212577161568458),(560,5719040153687721467986),(566,36876185524866912287866959),(567,601692660903777071975251804186),(568,481935743771074586),(581,123159933321309),(582,4612167953620597465117),(583,123315045737123898500644930),(584,123314123386407213708361757),(585,1094477526137757847),(586,9150404751430273728542),(596,123160135155868),(597,4169401061505165950993),(600,981897980947685454),(601,436896997308817433),(602,67076719501374),(603,864795044317896860),(604,517963990832963654),(605,3210089279036695240729),(607,3800421135787424604191),(609,13825204278),(611,7084387477404552478753),(627,194621209395299),(628,436879402505281550),(629,105563586043937),(631,15705358563),(632,16242229475),(633,16242262243),(634,136355885326525),(635,69823804902812966394978326),(643,3837386685927263756335),(644,963870386016665623),(647,1044962122311188655),(648,1089990971021189270),(655,8412710711340798935190),(656,96218677321873),(659,136355080093896),(660,136355080093864),(661,128108541313192),(662,136355079848104),(665,486447590205546570),(667,129206173704365),(669,981890284366291008),(670,824256049930616982),(676,8670987648569557074094),(680,950326599370039346),(681,1099011914909573335),(682,121510465020114),(684,463918595744325646),(685,3468235600881277681689),(686,15906472108),(687,7718289467),(689,1040455771153162409),(693,553960348433203222),(696,133055739805907),(697,927847082864787489),(712,136355885498580),(713,136355885498548),(714,136355885252788),(715,54408192786748712834834463),(716,1035933474257379361),(717,4746623651378383114372056873435162),(722,1058466322915647630),(723,75264598406563314047271062),(727,14362214495),(733,16242262139),(734,16242131067),(741,37783101264015367736901680),(744,869297544366366874),(745,96768768688297),(746,4612194978517702271008),(748,1040437628540108969),(749,1058459725644046478),(758,1751936541212688394),(759,1094477526137757874),(760,66499000725604620499034319),(761,120410617782426),(762,8043600124601765904416),(763,1842008533760098314),(764,15089887040847405711394),(765,2914864813214439653407),(767,213862662881379),(768,4464404833902378016800),(769,869293696008290350),(770,12886392895),(771,391843406298734606),(772,15705260155),(773,9150404801458388541468),(774,963869287847886934),(775,133605831188693),(776,117655999504470),(777,129205167063215),(778,391843406298734618),(779,1053965466496622688),(780,8486466157489234174016),(781,508960089509019662),(782,1040432681274720431),(783,14631256187),(784,3209981192645638348817),(785,1058466323519676623),(787,127008023134361),(788,3579024168757156331537),(789,396364600662482975),(791,4464548950739855573017),(792,914292852065034257),(793,8412557571909225906343),(794,1026938926433222801),(798,8486430117692468551751),(816,105565599514718),(821,73146727214986083770294298),(851,864776896872423488),(869,7084391996402779259034),(875,113257952690235),(878,927843786074480655),(879,1089956880120242204),(882,950307905725718559),(883,105561371181115),(884,8966135556498762973388),(885,119859250446395),(886,914274159763382286),(888,73450656270316660762222799),(894,14362075190),(897,1040450275608486038),(951,117654052954134),(952,8188051521),(953,981886981669904411),(954,128657491050591),(956,133054732320863),(969,977328953398583327),(987,15100272704),(1000,1094495120471548102),(1001,8264925050529462878257),(1002,463901001410535438),(1003,508960089509019718),(1004,125359158403281),(1005,113813011112078),(1006,1026938926232289433),(1007,128657222615135),(1008,4169243409676597714961),(1009,463924642386993199),(1010,1094501717473976503),(1011,8929215044004397842527),(1012,932357836364963985),(1013,4169392038360845123601),(1014,544999333566095415),(1015,3468280645673778593809),(1016,1094503917638443206),(1017,118761685827727),(1018,118761685909711),(1019,62871706699349633019265160),(1020,1026940026482163865),(1021,544999334170386520),(1022,105565331505215),(1023,1089992070801244255),(1024,436897547735801887),(1025,1058458625931321514),(1026,3468280637427441385486),(1027,79171347423262),(1028,468430992672481327),(1029,544971292731129894),(1030,71032804604059206840533146),(1031,1089990971020722319),(1032,1058466873409683663),(1033,9150625517433353994438),(1034,1094495670428688586),(1035,8412701700842472407194),(1036,1116998273120706712),(1037,8412692695292820635790),(1038,1026937277300465809),(1039,1058448728514674830),(1040,1058448729051619470),(1041,3800308532600855978026),(1042,1094477526137757846),(1043,101167352111254),(1044,1035941169831927838),(1045,5755676919061778128928),(1046,34155954726160522683998250),(1047,1058439924568932382),(1048,4464634545523806445655),(1049,14631419999),(1050,1040450275608510671),(1051,1094478076094898346),(1052,1053969871388991654),(1053,128657491705979),(1054,102266795728959),(1055,7121285486749087408273),(1056,1040440377856114857),(1057,8412701699742960402574),(1058,128656685744223),(1059,544965794837291033),(1060,123154966519841),(1061,58829979639870),(1062,113259362132049),(1063,127558852591791),(1064,1013423728900579470),(1065,1053945129088696474),(1066,7600761188634916823101),(1067,810742502201974899),(1068,4169256928722152669222),(1069,1094498968359354550),(1070,544997684231585830),(1071,544997684231733304),(1072,28412044404924499361996814),(1073,12282306713),(1074,102266998014131),(1075,7490080713748104462364),(1076,1044962122311065775),(1077,292766964349403167),(1078,851266649557827642),(1079,1026926830329102489),(1080,55314591967526261657600136),(1081,292766965087731744),(1082,14631485535),(1083,129207784276138),(1084,4464621008333423632416),(1085,8412728729038447321295),(1086,1040449725382910154),(1087,8634058125027915120782),(1088,1026944424327389391),(1089,544997684567400496),(1090,14362312799),(1091,14362984543),(1092,563012083009781840),(1093,8966158076141804273692),(1094,9150675058121249792105),(1095,3800470679781707800623),(1096,1040432131183337622),(1097,9150593984536427307062),(1098,67707852753721205614714937),(1099,1026926829993599151),(1100,14315123807345938333762),(1101,563016481593065532),(1102,98967590600828),(1103,1094498968963571890),(1104,133606032556210),(1105,16309330098),(1106,9150675058128967376984),(1107,1008912432088178718),(1108,1062978718233223343),(1109,1094504467595583658),(1110,806192165813674015),(1111,14832607381),(1112,8929278094399113904282),(1113,117659421892654),(1114,15369683039),(1115,102266259095598),(1116,68917073739274662092333259),(1117,1044962120432017583),(1118,1040432130981970062),(1119,100617327435806),(1120,85766269542459),(1121,68727195025470),(1122,1058470170937868475),(1123,12886327359),(1124,136354072559711),(1125,136353267253343),(1126,136353804124255),(1127,121508115734677),(1128,133048558149719),(1129,65289853522512868277403784),(1130,8966135553749580988598),(1131,116560246309013),(1132,1040432681274695830),(1133,66196252509633430609363084),(1134,8265123215508995563547),(1135,16309330130),(1136,216198623187427342),(1137,3210089283435748392991),(1138,8265118739953760731278),(1139,15369617503),(1140,7600567523956274872380),(1141,292766964886405167),(1142,4501487493026295537711),(1143,123159598211216),(1144,133055537627231),(1145,127007553347726),(1146,4611978786491785805853),(1147,1116994424628682904),(1148,120406858686539),(1149,1491007),(1150,1058458625931436205),(1151,544997684567400528),(1152,1116998273120780461),(1153,896282853884354658),(1154,8486484158686758821927),(1155,544999333096251417),(1156,4612235521361185693788),(1157,510089331044808486663254966294),(1158,103366643761203),(1159,118211393175694),(1160,65289669010057027776749704),(1161,113812742193233),(1162,102816753819802),(1163,770149624295243790),(1164,128101225758776),(1165,136347294523422),(1166,833262699832221838),(1167,9150639008432972570679),(1168,563012083009683516),(1169,114363102060686),(1170,4612235524110098776114),(1171,4464503913093844484121),(1172,1053944579131490446),(1173,1008927826727501980),(1174,797172872333721632),(1175,644062579161038879),(1176,56523849801464235422056480),(1177,752135226389880854),(1178,1116998270905163831),(1179,569510451012139955425099907114),(1180,1058452027854921882),(1181,544999332492271641),(1182,1058466322848465038),(1183,85771571437601),(1184,3578961118363983937561),(1185,8043465016613079097377),(1186,109413219557518),(1187,1058448728581857422),(1188,508966136890007599),(1189,118211795869846),(1190,864757652734271518),(1192,4501523521823851372599),(1193,130299711848496),(1194,8929093429220057890970),(1195,2914864812663677116438),(1196,252231819058208793),(1197,436897548205604886),(1198,1058470170803519662),(1199,1040450824424702118),(1200,103915594293390),(1201,96218677321870),(1202,1094495670428672202),(1203,58336906516558436010918024),(1204,62870599741574576577020040),(1205,1121523314097201318),(1206,1058466323049865370),(1207,100063813394486),(1208,95667175825457),(1209,544992735355404313),(1210,864792845160399020),(1211,1013423728900710542),(1212,247725470450499606),(1213,1117019716349272262),(1214,972895730905194646),(1215,1026944424931451080),(1216,1094495120404332698),(1217,563012083009585200),(1218,136902083346496),(1219,1058469622188712090),(1220,8412728729038447386839),(1221,1058469622188753101),(1222,7084252354570109820987),(1223,544999334170386488),(1224,1099011915513651410),(1225,14430126247),(1226,1026942225639637192),(1227,68915671633582329186009230),(1229,118761685573782),(1230,118211594494102),(1231,1022384192871030858),(1232,864790646137094288),(1233,1013428127954157718),(1234,1026944424662982860),(1235,1026942225236975816),(1236,118211594543254),(1237,563009333425307708),(1238,8338820139607193862208),(1239,7084094723087204352056),(1240,69823878770938177635631308),(1241,3210026236888182112281),(1242,13960339658),(1243,810742502202245148),(1244,58034896476639504754671758),(1245,391843957598109727),(1246,1094477526070509718),(1247,544997684231667760),(1248,1094477526070542490),(1249,869297544030929050),(1250,126457662455903),(1251,136355079848121),(1252,121506236194840),(1253,8486186851289478258712),(1254,3210012709596625575950),(1255,1094495120471548054),(1256,391843957598208031),(1257,1094498968963555482),(1258,4538191809097435963421),(1259,1058466322915647686),(1260,71032804631087402479902918),(1261,788225053955334286),(1262,4538335941879778246681),(1263,1094498968359362743),(1264,463919145969926223),(1265,127007620407462),(1266,8634067138824709456076),(1267,71032546273034246359507026),(1268,1040451374918820039),(1269,563012083009732682),(1270,842269349196734606),(1271,127001244287006),(1273,2914864804417272758289),(1274,4464621029226963206169),(1275,460569009612024922585177374778),(1276,936845490254913676),(1277,1040449725517127830),(1278,37782879889577884168896591),(1279,1099011914909311159),(1280,8929151952371149709393),(1281,68917073739273562312286415),(1282,6714907602646726852633),(1283,4612231017211802509404),(1284,28412671625748202878320657),(1285,28412671639259001760432145),(1286,396364601467789343),(1287,15704998011),(1288,963849491470229551),(1289,1117027411990864050),(1290,8929282601297611768013),(1291,1040455773166624934),(1292,927841582420713487),(1293,563003285842886688),(1294,1116992773347090489),(1295,66196141802114401211973664),(1296,129206576603341),(1297,4464621029226963197977),(1298,12349530255),(1299,4612122919274195189789),(1300,1022433122078064755),(1301,4612194984015730270287),(1302,436897547735916576),(1303,1089999767382638687),(1304,6789122479188201341073),(1305,136355885252797),(1306,3578947591070816616470),(1307,118761350348895),(1308,15571149026),(1309,118211594543306),(1310,18943649132875699966741389012371816482),(1311,544997684231815238),(1312,4169450602749730758703),(1313,73450951463264434129682638),(1314,65892065542198983366279192),(1315,563003285842886736),(1316,1117026313419038930),(1317,68725785714750),(1318,3210012709046735552537),(1319,69520835231398880051191864),(1320,4464621029227030569039),(1321,127001982623774),(1322,109408387129442),(1323,8523413694331284431046),(1324,124801549918246),(1325,8634058129426297249993),(1326,124801549918278),(1327,5030515483387007369400132094394520),(1328,1121496923670519958),(1329,1022385842474016842),(1330,123617277192009961460531234),(1331,101167352135847),(1332,14497276114),(1333,986391133133455388),(1334,13356171447),(1335,1117015867454570701),(1336,4280162597888548659282),(1337,355810211233259542),(1338,1040455773233799366),(1339,12483256350),(1340,3210012722241076453390),(1341,824254950418817166),(1342,127008761258153),(1343,128654740144299),(1344,1053965466362183771),(1345,68725987041342),(1346,8670996659067816632520),(1347,9150566904659245219888),(1348,8671010152272834715817),(1349,7674566194725924225164),(1350,8670987648019868377263),(1351,1058466873409683661),(1352,1026942225773822109),(1353,113811198918822),(1354,136901480038553),(1355,68725584150559),(1356,1117026313418997970),(1357,127008023134358),(1358,9150607476090030940190),(1359,8375664084311025746090),(1360,4169428084752130891850),(1361,123709488275666),(1363,130299712045136),(1364,15906472107),(1365,8707921672962785788108),(1366,1094503917571113162),(1367,129207784538314),(1368,9150634522432981614804),(1369,6715119293819445829646),(1370,1040455773233799369),(1371,1121521114201645228),(1372,63229100015678),(1373,544759208448090440205664985228),(1374,833201669352587296),(1375,113813010702478),(1376,120960977551387),(1378,133054732394574),(1379,1053892345885868062),(1380,120960976576587),(1381,1058470171944542412),(1382,698105774689484831),(1383,972886933268275348),(1384,544757697290793403921059741836),(1385,1067478468093370536),(1388,133048423923774),(1389,819743103312715800),(1390,824258249557745814),(1391,74962366992199753001500882),(1392,1094504467595583690),(1393,1044962121573015718),(1395,7121285486749087408281),(1396,133605361385687),(1397,8412701696994047139994),(1399,127008761258150),(1400,129207784677578),(1401,14430126169),(1402,436896997308620825),(1403,103916332564659),(1404,4612194984016132972623),(1405,9150625516330956406934),(1406,74961665925842512922214550),(1407,8523287566047618203704),(1408,833201669352685600),(1409,508960090381475872),(1410,118761685852310),(1411,127008090284182),(1412,133053592027315),(1413,1089973926376063130),(1415,1089973376687325334),(1416,1121521666105204940),(1417,8670987640872774353070),(1418,1121523315976560841),(1419,127008090284215),(1420,1121521666105114777),(1421,8929215044004330766538),(1422,7489887057315329925199),(1423,8929070911221921120426),(1424,4169256924873861890073),(1425,65288746528717261354746001),(1426,133606435258599),(1427,1040445877025063113),(1428,130306826453197),(1429,127005942538393),(1430,85769423691837),(1431,102816283074603),(1432,1094478076094898330),(1434,129207314809039),(1435,968388282987135121),(1436,119856968753176),(1437,123616834470152191827386402),(1438,118211460325521),(1439,127007553347729),(1440,118761685901462),(1441,1121514518608273561),(1442,1026942225639629000),(1443,1121529913046376658),(1444,1121529913046393045),(1445,114363102470286),(1446,13893181585),(1448,127558852665527),(1449,1067478470241165512),(1450,136355079987377),(1451,8966104026902922125513),(1452,111611974123661),(1453,68613513974664914764382374),(1454,74962366992199753001402566),(1456,7637866377304058322998),(1457,819708462857895969),(1458,71335294236738977607835662),(1459,1013428126947156118),(1460,37783396267791063751852061),(1462,9150634513085857333390),(1463,1058448728716075162),(1464,11812593815),(1465,1094503917571096746),(1466,70730204169238078947467406),(1467,136901411995702),(1468,1026938926433222798),(1470,4169256928723025002513),(1471,436896997979717657),(1472,837769594638655542),(1473,4169256928723025125408),(1474,15089733922307694649371),(1475,1026944424931295389),(1476,1058459725644292241),(1477,8265069139324829949967),(1478,102816485294234),(1479,986394433816969373),(1481,133605831155925),(1482,869295894763380881),(1483,1058449279075868826),(1484,1090000317876617386),(1485,8966176092744169758924),(1486,119861331804371),(1487,109413152407694),(1488,109413219557542),(1489,8523422700980582056135),(1490,1094478076094881962),(1491,8670987648019868508330),(1492,1058470170803527855),(1493,819754099772031030),(1494,7674741838959682371724),(1495,100616455241785),(1496,7121294492848293650486),(1497,553996086655254608),(1498,1121529913046163637),(1499,1040428282691272873),(1500,981890284097585215),(1501,11812593834),(1502,66498447071048940483936400),(1504,869296444452053046),(1505,8523422699330979070151),(1506,355810761995763743),(1507,9187446931491174793366),(1508,124801482539046),(1510,128100688822320),(1511,508942495175229454),(1512,1117026313419071698),(1514,128107534688406),(1515,4612194984014522097681),(1516,797205857883873312),(1517,118761685827751),(1518,75264635318065311360942248),(1519,8670987648569556943002),(1520,1058470169796755610),(1522,15503999119),(1523,4612122919274195460125),(1524,896272957272678447),(1525,127008760971415),(1527,133055739773139),(1528,8486511180284925698087),(1529,1040450824827379878),(1531,6899906536318566621334),(1532,986394433817034909),(1533,79170139185167),(1534,113259361722383),(1535,1053941280395296874),(1536,126458870587488),(1537,28412155085388941619306510),(1538,4169256920475211390990),(1539,62871706577752443885592712),(1540,123158188392481),(1541,136355079921832),(1542,1121530461661241528),(1543,927847080649941007),(1544,8929021365024385925136),(1545,1089970077414260850),(1546,837768498281513018),(1547,240188780735823985785763520537),(1548,118209782366383),(1549,102816149790893),(1550,6899893028269067665438),(1551,129207784317098),(1552,98967590600734),(1553,69823878775441777262977166),(1554,8412557569709665771688),(1555,1116998273120755879),(1556,3579091739247462580241),(1557,864790096045736000),(1558,1117026313418776754),(1560,1040445325658235025),(1561,1094503917571063974),(1562,8486466149785069477952),(1563,1094503917638443174),(1564,102816753819818),(1565,101716571013289),(1566,121510666354899),(1567,7969898751338826875028),(1568,837765749569536142),(1569,842269349196808334),(1570,833262149740863630),(1571,100063813263414),(1572,100617059385486),(1573,7084094716490134585400),(1575,833266548525547670),(1576,127008761053359),(1577,66497856833787026402918545),(1578,1053962723422486682),(1579,100617260753046),(1580,981884786002575423),(1582,53198971783200660266270860),(1583,7600878270131204579382),(1584,53199082463666751791022216),(1585,121510666248348),(1586,927840490828922958),(1587,8043343424920832655420),(1588,8486430115490425069607),(1589,216198623187427345),(1590,1026944424327389329),(1591,102266795712559),(1592,4543799557155107853868603515502737),(1593,963853886832238615),(1594,1053911039865626654),(1595,544997684231815206),(1596,96768768680081),(1597,6899893028269067477022),(1598,544755279439118145865691332752),(1599,553996086386753568),(1601,7600707110802758688810),(1602,990912328639144093),(1603,1094503917571219657),(1604,20771215915288153484462613428554760226),(1605,1116991675178483832),(1606,9150679559526484951190),(1607,601709891897330404602477609114),(1608,1121524412602171542),(1609,1117015863091470423),(1610,1117015867252736089),(1611,684613670324084766),(1612,1053910488633172043),(1613,7896134288640320413774),(1614,12483256432),(1615,963872585039691799),(1616,869298643206905886),(1617,7969961814928219381896),(1618,963870386016215063),(1619,129208119345182),(1620,128104850071694),(1621,3800466176732373311510),(1622,8634098642579275219111),(1623,927841585306673206),(1624,66498484158208914712928410),(1625,7121262966551994310710),(1626,1058460825156141226),(1627,66498483964537087903039633),(1628,65288783476248604570755208),(1629,66196547657538609962229900),(1630,75263159357832243644145800),(1631,14430126223),(1632,508960090113040416),(1633,1008892086759727135),(1634,1117026313418735794),(1636,8670996655768945770638),(1637,66498041368780108440174737),(1638,55617266144289887205113992),(1639,1094492919233421465),(1640,67076518060079),(1641,8671001163217602461900),(1642,1035941172315086919),(1643,1089988765688963158),(1644,1117019716348870822),(1645,1117019159747502185),(1646,1008885483583037465),(1647,69822771817652971018846264),(1648,8707921672960638042284),(1649,1008905284121591904),(1650,8265069165717538734161),(1651,1035926881885814886),(1652,968375087236792473),(1653,614091710215439258525422248109),(1655,8412701705241055862938),(1656,8412728729038313152669),(1657,66800826302568819349110920),(1659,136355684065397),(1661,124806650757288),(1662,8412557571359201657000),(1663,8929151952371149840465),(1665,1053921486031511568),(1666,100066027626524),(1667,3800277003555106447374),(1668,9150620988537844391975),(1669,15704481904),(1670,8966144560948835467414),(1671,1094502817254269129),(1672,1094495120404390089),(1673,355825057190371342),(1674,8389378107),(1675,128652525133840),(1676,1058466322848006215),(1677,8154420235271450837128),(1678,3800421136337515962385),(1679,8966176086146227331247),(1680,1094498966815842487),(1681,508932598966509585),(1682,8966176069101918019757),(1684,36573806464468972835561497),(1685,532543),(1686,516143),(1687,515041091202301341315915432076),(1688,1035911484024561697),(1690,1099011913835569335),(1692,96768768680078),(1693,1117026313418793143),(1694,1094478076094881946),(1695,14630740080),(1696,851283145185796126),(1697,9150512902143969075257),(1698,65289853400915678606860424),(1699,292766964349526048),(1700,1117015867252408409),(1702,1026919682966642856),(1703,6862891410292029530143),(1704,8633945525140551712796),(1705,4464575989931483717654),(1706,129207784399023),(1707,1117021362931589240),(1708,4612194984015663063088),(1709,1117021365079072888),(1710,7969745628951496261768),(1711,128655343722619),(1712,85770228736025),(1713,123155772309537),(1714,1053944579600900150),(1715,15704481822),(1716,927843781712404495),(1717,837768498281513083),(1718,16241868923),(1719,9150454359204419666040),(1720,927820694585720865),(1721,119856432111632),(1722,1035947769452257382),(1723,123155772473377),(1724,864774697848676383),(1725,83569393803297),(1726,981886985562972214),(1727,8929093430319905046642),(1728,67706967192906584519057504),(1729,85772108308513),(1730,8966176091094701007063),(1731,26297051441430848226975769),(1733,981883686357368922),(1734,9150422813660022513722),(1735,7121271974300937879709),(1736,1094503917571096749),(1737,1116976278793887833),(1738,1116978477548707933),(1739,927827291655610446),(1740,83572548182049),(1741,963853891463290969),(1742,4169428079254035374094),(1743,73449364836084320577183922),(1744,56826155070416369027842188),(1745,9150593984536695742522),(1746,684613671666475032),(1748,73147133381172415805235314),(1749,8670987648569691291822),(1751,58337054090517622958440584),(1752,8966176086145354850458),(1753,8043649714780571410522),(1754,1008923972597653593),(1755,8255332464),(1756,136347697217651),(1758,136355683197048),(1759,1094477526070509711),(1760,8264843959342521901081),(1762,127007485730897),(1763,1053965470590263392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c35e834f12f5 0x13cc01485af0982 0x6843ff826d08aa 0x116a22ac7e7116a) (w 0x1f9c22a87ff03e2 0xb4453582b888ab 0x10441098307057e 0x13040a6826b0d86)) (q (w 0x44444288cd0756 0x13842f285e90052 0x17843f386fd08aa 0x63c452414d8342) (w 0x11144d284f90f5a 0x14ca208c1a10856 0x1e8a22ac54f09ca 0x1eac67b87a714e2))) (q (q (w 0x116e1ee83e31102 0x2b2c1f184f91101 0x17c2299c3c71022 0x13cc2f2818f08b6) (w 0x5341e384110a66 0x22ca208c1a10ffe 0x158450885170a1e 0x116e2d7854f1306)) (q (w 0x221466b858511a1 0xedc1a7845a8a1f 0x5343ef84f3079e 0x5363ff84110342) (w 0x1dec22a8ac914e1 0x143c44285af081e 0x103e20887df119a 0x96a22ac26b0755)))) (q (q (q (w 0x1044442840f029a 0x13042b686c2829b 0xc9c1ee84e30052 0x2334287814d1022) (w 0x53620887ff0bba 0x103e32484c10c75 0x5360d085e50299 0x1ac35484bd0dfd)) (q (w 0x17a43f683aa80d7 0x63c208c2790a32 0x20cc43a81a1044a 0x23c4464858500d6) (w 0x9e222dc4f3029a 0x269225ec54f11fe 0x21f43fa853386ea 0x7ac0f145618342))) (q (q (w 0x15862b084108adb 0x20cc43a81a1044a 0x23242c2806b075e 0x534155845b11e2) (w 0x21d44d281a088b7 0x28a441a45f1875e 0x23c443a85dd031e 0x10440a685f11066)) (q (w 0x161422d83c7044a 0x23c441981a11192 0x17940a682ab00d6 0x27ac1ec414d8342) (w 0x5341f4847b06da 0x27941978a9909c6 0x5341f48845024e 0x63c45c8ae8831f))))) (q (q (q (q (w 0xfa423d88df0342 0x267c5c9418f829a 0x116e4da88868823 0x19262f0893317e5) (w 0x96a208c5dd0821 0x104419a864910be 0xdb41b98451048a 0xeac2a7826b08b6)) (q (w 0x6842f480290b5e 0x1bf445a8887029a 0x63c44288cd0fbe 0x10460d084db0856) (w 0x23d420781450cfd 0x4440d085e10fd6 0x130444285af09c2 0x17a41d5826b0052))) (q (q (w 0x178637e88cd0342 0xedc1e78bd7081d 0x16bc2f483ab0bc2 0x221c3ef88850822) (w 0x14220c7c1a1031e 0x17940c743ab848a 0x269451b418f8342 0xfa446f88111316)) (q (w 0x103e0c7814d0342 0x7c440886f108b5 0x63c2078887116a 0x298a0c7c14d0342) (w 0x21f41a5897b06da 0x103e42f827883e3 0x9bc155822503e2 0x20cc21584471672)))) (q (q (q (w 0x1794464877500d6 0x1fd40c788750342 0x7c60c788751066 0x2322208c26b0f6d) (w 0x9e42f2854f11fe 0x26941f288350556 0xedc1e38881044a 0x20cc0d0877503e2)) (q (w 0x5340c78875075e 0x21f4137840e83e3 0x111c2998b39081f 0x894464806b0856) (w 0x20cc1d785e503e2 0x1fd40c781a110ea 0x7c60c7883310ea 0x22042f883e514d1))) (q (q (w 0x20cc1d781f1078e 0x6840a6818f10ea 0x17a422a88ca829b 0x63e26181a10bca) (w 0x10841ee847513cd 0x126c47389a50bba 0x5340d081270b0a 0x7c41a28a4e83e3)) (q (w 0x179446583d90b0a 0x49c19a8a2f031e 0x126424d88e70ef2 0x1fd2093c1a1029a) (w 0x53409381a109aa 0xf6428c8a5c824f 0x27142f288cb1532 0xcd43e88337068a)))))) (q (q (q (q (q (w 0x68424d8499134a 0x49c1f488df029a 0x26945ab8334831f 0x49c0c783e911be) (w 0x6840a684990936 0x68426b814c824f 0x130433f4127824e 0x5340d0849d0d1e)) (q (w 0x104437e418f824e 0x96a0f8c1a1024e 0x49c2d7850f131e 0x13cc48c850a878f) (w 0x7c41e3834113ae 0xcd4443887b0a1e 0x53424c849b116a 0x23320f8c1270342))) (q (q (w 0x49c0d081f10bca 0x68426a814c83e3 0x26ac16887b6878f 0x16bc2a7818f0906) (w 0x5340d08127110a 0x96a0c7c1270fbe 0x2ab42718337147e 0x63c1bc8acb13ae)) (q (w 0x22d443d849b0b5e 0x7c40d08887029a 0x6842f28127119a 0x1dd45038224824f) (w 0xaac47888c90906 0x1aa0c7c127029a 0xebc15585850ac2 0x20cc0c782251192)))) (q (q (q (w 0x49c47881a110ea 0x63e0a681a109ae 0x111c5a2840f1391 0x232403588330856) (w 0x5341d7822510ea 0x20cc3fa81270342 0x21d452d812710ea 0x12f2035c1271066)) (q (w 0x8941f282ab106a 0x1ac1db84d31102 0x20cc0a681a10eea 0x21d40c788c9075e) (w 0x269c578406b824e 0x1fd20f8c60f1532 0x49c4198875078e 0x1084481827884b7))) (q (q (w 0x7c41f284e309da 0x134c1e58881044a 0x23240c7806b04b6 0x20cc43a814d0342) (w 0x6842f28127075e 0xcbc1f389e480d7 0x536088844e824f 0x1a403781c50075)) (q (w 0x6865d187d0831f 0x1c9439384370e59 0x1ea419a42258d0e 0x9e61a7893c84b7) (w 0xaae27c84fd0a85 0x2cc05c82390109 0xf1e03585e2875f 0x1e221e5c9350ded))))) (q (q (q (q (w 0x3c3f943d998ce 0x48408b8638881f 0x1ad456386b08823 0x1156020865a886f) (w 0x199432080891415 0x51c0a081450e26 0x1ada22dc06b0222 0x12f66cc866f19ba)) (q (w 0x1cf2260c5730eb9 0x1cd2261c799024a 0x1afa269c6b5024a 0x45c34845098986) (w 0x44c356450f8d6a 0x1972089c6890cce 0x1ac0f74533823a 0x15860358d1483df))) (q (q (w 0x13322b9c9430e69 0x49458145af80d6 0x13de13784f68bbb 0x178603582f51495) (w 0x129a2f8c4f919a5 0x30a2324c3290656 0x212c3b546f180d6 0x1c6626987808dfb)) (q (w 0x290c27683950dd1 0x1ac14f86ea8dd3 0x1dd62718bd08dd7 0x11c63ae84710f31) (w 0x26c23bcc21312b1 0x1ac4fe47a391be 0x5ac27c8cc48f6f 0x1f9e0fb87d48fbf)))) (q (q (q (w 0x2c0a3f5c28b19d1 0x31d436047ed823e 0x133e03584ce8fe7 0x14ca3ffc40f1515) (w 0x7742664533822e 0x1ac409086469067 0xd1c3ee48458e62 0x13e427d8a3890eb)) (q (w 0x1a4c08b86b6910b 0x422275c4eb0e6e 0x1ac156410980d6 0x1ac41df86c0855b) (w 0x229604d8b04910f 0x1af2459c4ed1569 0x87c50948b5947e 0x89438948c993fe))) (q (q (w 0x197c094867e844b 0x1daa089c1130a66 0xa6c1e3412990aa 0x8943048b170a67) (w 0x135426c84830dd6 0x34ec29948558952 0x894304885509de 0x12a426c84830dd6)) (q (w 0x215626c84a8844b 0x1c943968a2b0e4d 0xfe455148cb8e2e 0x187c0358660919b) (w 0x23464cd89bc8cc3 0x34bc5fe81cd03a9 0x151c47e819f081e 0x21541dc8397071e))))))) (q (q (q (q (q (q (w 0xe2433088a9118e 0x12a446684ad072a 0x12a426a822518c6 0x1a8c08b8744844b) (w 0x12b61778b828773 0x89625485e90449 0x300a37ec6fd0f85 0x179411248558092)) (q (w 0x87461242258952 0x233609286aa8953 0xae2378c6f10c75 0x3062254c2bb0952) (w 0x1ac08548df843e 0x239e01881b08217 0x1c72478c06b19a1 0x169a466c713119a))) (q (q (w 0x334439a441d883a 0x33c43d145a780d6 0x28aa3d1c4a3094a 0x1c9c3db83dd0eea) (w 0x120c38b87250e5a 0x135455a8b868eeb 0x237c26c853291ff 0x14ce3fe83c689b3)) (q (w 0x1dd42f584d90fca 0x260a26cc6eb0c12 0x27ac19e862d1676 0xdbc49083bf0596) (w 0x1cb438987270e3a 0x1b2438b87250e3e 0x28ac3cd42cb8a02 0x33ea3bac7a10f32)))) (q (q (q (w 0x69c2d585250486 0xadc1a8884f01c6 0x240e2ba85790572 0x5b40c285251071) (w 0x13e448182dd05be 0x15a42f282cb14d2 0xd4442742cb8906 0xb2e16585a91207)) (q (w 0x25aa378c10b0de1 0x61428a491982f2 0xb2c4a1c3511267 0xb2e11284d90dd6) (w 0x19a44a7c1371641 0x1d7439887650df6 0x444266877492d7 0x1bc43ba44cd9b42))) (q (q (w 0x3740348c0917fa 0x25ac2668483017a 0x10a43fe80050056 0xe5c1a887e5197e) (w 0x10ac2268b110fb2 0x232c27c82f314d2 0x13642f282cb09c6 0x1ac24186eb044a)) (q (w 0x1ac2418460899b 0x13341ee85790572 0x1bac27188cb0c12 0xd440bf8512899b) (w 0xb7416f8cfb0a4a 0x1bac27188cb099a 0x3562266c22509b2 0x1c9c38e88b703ea))))) (q (q (q (q (w 0x1c5c392872d0e26 0xd4453a46f180d6 0x1adc42a866e8eeb 0x47403587370e02) (w 0x20cc39b86b70cde 0xac035842b12d6 0x179424187e50ffa 0x277a419c06b089a)) (q (w 0x1dd220ec21f083a 0xb2c26686f11066 0xb2e37584d90bca 0x15e429a8b2f07b1) (w 0x182424188ff09c6 0x1e2c3c887890a9e 0x12d21ecc7850f46 0x1e043f284cd9772))) (q (q (w 0x1d6c38d860907b2 0xb2e11286eb0596 0x1c9445b8c6f1095 0x250a1ecc06b0e2e) (w 0x1c9c1b789eb09c6 0xdbe38b87250e5a 0x37415c8579197d 0x80c6548199063a)) (q (w 0x6144a185130a5a 0x3761b782db06a2 0x1c7445b802d07b1 0x25c231436f80d6) (w 0xf66534842907fe 0xf74241860908c1 0x1ac324835107b2 0xae42bc881288c3)))) (q (q (q (w 0x1bac1b782db08c2 0xcc4324835107b2 0x3741ec83f9094e 0xb2c11285e90c92) (w 0x2eea06ec3510dd6 0x14b429a8203033e 0x6144a1883909c6 0xb462c84b486df)) (q (w 0x19243c0836f0dc2 0x1e243c5854f0bd2 0x182406e875b0f22 0x42a06ec06b0596) (w 0x179c06e436f817a 0x1edc39640dd8596 0xb2e24187170e4a 0x178a230c29315cd))) (q (q (w 0x1bac16588c911f6 0x183c54c83dd0c12 0xb2e03580dd09de 0x136603586090ee1) (w 0x1e0229ac5e90e6a 0x1e1c28c853515f2 0x1e443c4878b0f1e 0xb2e06e82cb0eb6)) (q (w 0x120c38985dd0d55 0x14d638e87270e2e 0xb2a307c5e50bce 0x2a5c21b46f18bca) (w 0x234221bc6050dfa 0x183c21b841d0136 0x37427786eb0596 0x133206ec2cb0bce)))))) (q (q (q (q (q (w 0x179c378878111be 0x37438d875b0c12 0x1e0220ec2cb0dd6 0x1d6c39a85e51482) (w 0x1b842f387910a9e 0x3743c4878b083a 0x20f42f140dd8596 0xb2e37587130c3e)) (q (w 0x1cb435580fb152d 0x1ac3758661026a 0x10760f58bba81f7 0xadc53485791519) (w 0x15e45344437835a 0x10dc0748be1057a 0x89425285f1134a 0x22a2074c0dd035a))) (q (q (w 0x155221bc3950712 0x153e25384cd87f2 0x3ec06e80e9086e 0x7c467888b28aab) (w 0x178a2f8c4ed110a 0x183e03585550ffa 0x75c330c0490d8d 0x1eec38881f502e2)) (q (w 0x16dc69f876b0e8a 0x17c43fe802b0c1e 0x1ac11280dd0aaa 0x22945c345f18bd2) (w 0x87c3ef860f99e2 0x17c607d82250be2 0x5c43b583f50d8d 0xf1c2db87bb0e22)))) (q (q (q (w 0xe541c48547033e 0x1ff401584cd094e 0x3742f886e90aaa 0x7ac64146f180d6) (w 0x2409f846100d2 0x29a465f83d908c6 0x151c0cf857902da 0xe3c26681f111fa)) (q (w 0x8741c48397072a 0x1ac0dc85e2872f 0x12448b82b687b3 0x1dc60918d728dfb) (w 0x1b1c0b883970df9 0x16dc3b587bb0e22 0x192426684a707b2 0xb6c06e85f10dd2))) (q (q (w 0x3ec37881b90056 0x6e60358555044a 0xcce1988333094d 0x118c0bd8ccf19f5) (w 0x23f404d88d1137a 0x133425388c90712 0x34d21cbc0dd0c92 0x6e21ecc3f9080a)) (q (w 0x3ec2f88333072e 0x6e609089f281f7 0xb2a199c5e501f5 0x20b438842cb80d6) (w 0x16dc69f87450f76 0xac2a3819f0a66 0xe5416584370ffa 0x1ba426684a70712))))) (q (q (q (q (w 0x179c035833301ba 0x1bac29a42cb81f6 0x26c41244638666 0x150c23188fd156e) (w 0x133425383950712 0xb2c06e833301f6 0x2a1a07dc0fb0bce 0x7d42f183050b9a)) (q (w 0x22cc370878b0f0e 0x8946788b8701d2 0x1bac38d878501ba 0x1cd41358bb90f22) (w 0x1ac07d878f0dfe 0x5c41fa86b481d3 0x10dc2a386e1033e 0x133425383950712))) (q (q (w 0x2ee407486e90f0e 0x1bac38d875b01ba 0x1b82074c0fb0dfe 0x138c25384371012) (w 0x7c43c384cd0a32 0x17a432486e90f16 0x1e1406e878f01d2 0x3ec37f86eb0e36)) (q (w 0x351a0f8c5e501d3 0x134c52082cb8b9a 0x169c3c5873503ea 0x153c38d84370dc2) (w 0x1d6c06e81f10f02 0x7c607d86eb0f22 0x3a60f885e701d1 0x1e2a0f8c7850c1d)))) (q (q (q (w 0xe5c3f585731606 0x1d6c3c0821f0906 0x1c6c074822503e2 0x1b8401680fb0dd6) (w 0x7c43c084a7086e 0x3ec38d80e907b2 0x1ac375822501ba 0x376035855a805b)) (q (w 0x282a074c0490215 0x1ac43040fb80d6 0x1ac6ad85e283e3 0x19fc096863a844b) (w 0xe5e22787648667 0x1b121ecc41d0615 0x1c0220ec79f024a 0x1704236446396c6))) (q (q (w 0x4c4581446d80d6 0xcce2088332894f 0x104a086c06b0219 0x1ac268441180d6) (w 0x43e035810e8827 0x105a265c06b0995 0x1ac20c441780d6 0x105603584148833)) (q (w 0xe8a239c06b08e5 0x1ac1d243a380d6 0xe8603583a0874b 0x20121d3c06b074d) (w 0x1ac46144cd80d6 0x12ae03584aa89a3 0xaa299c06b0abd 0x1ac175402b80d6)))))))) (q (q (q (q (q (q (q (w 0x14d60358be685d7 0xce22a7c06b1571 0x1ac525433980d6 0x11be035846e8aab) (w 0x1fba2adc06b1215 0x1ac504455f80d6 0x169e0358c168ae7 0x289a2e0c06b15b1)) (q (w 0x1ac3b745e380d6 0x4d603581348be3 0x23a2cdc06b0b35 0x1ac50f408f80d6) (w 0x95400581e880d7 0x19260058c488c1f 0x1aa2370c1e50055 0x10421d5cca50756))) (q (q (w 0x23420b46e987ba 0x1bc60b889788dd7 0x106237ec1e70055 0x2744358476f8676) (w 0xe8a3acc7590df6 0xcec20b477586da 0xac01f810c8f47 0x1f7e1b9887c8f6f)) (q (w 0x13323f5c00b101d 0x120c26747ef8112 0x20160fe886a8ffb 0x1332404c5e50f39) (w 0x624394480f8092 0x209605e81088313 0x9840f583570055 0x20b601e810c86af)))) (q (q (q (w 0xc242568357060d 0x1bbc0fa87c486af 0x158c0ba84f29067 0x97c40c8cfd0322) (w 0x1d9a0bac18311b2 0x26c5a0456393e6 0x20e602483a49033 0xf5241ec3b7099d)) (q (w 0x3341be43d5870e 0x21561db84129097 0x1b0a430c42b0825 0x259c609486b824a) (w 0x21f617182e101ca 0x19c5ca820b1825 0x28e05180a500fa 0x2ec442c28d1825))) (q (q (w 0x3f43ec82090416 0x1eac051806900ce 0x22de25a87669167 0x230e23283b30b7a) (w 0x89c12184010b21 0x2ec461878d019a 0x184609828d197a 0x21f4361828f0416)) (q (w 0x1a7c06f80330062 0x90e1498884844f 0x22cc0188227063a 0x254002801310fa) (w 0x195c33c87410016 0x291c3c642278d3e 0xd8422e83f708fa 0xedc05d842b1632))))) (q (q (q (q (w 0x1eac002809700de 0x3ac07887cd098a 0xc41218033063a 0x206c2e5876681e3) (w 0xffc19a835b0f9a 0xb8465c8ccb0856 0x1f1460982fd00fa 0x81c105805d0dde)) (q (w 0xcc12180f103d6 0x1a7c36187ab0062 0x304c1058c5c81e3 0x28c07982e305c2) (w 0x89c005869f01e2 0x48c08c86790cae 0x1d0408886c3023e 0x35b41e340a390d6))) (q (q (w 0xc3414182230572 0x3c60b382e3172a 0x35b419a83c9116d 0x2e403882f506c2) (w 0x82c23080230e52 0x1eac03f807d1826 0x36a2113c0f10486 0x89c05880f30046)) (q (w 0x304a079c0f10486 0x1f4075822785ee 0x363c60942838486 0xa0c058802300ba) (w 0x1a7c078824301e6 0x1b0c09181190cae 0x28c43587410222 0xc7402e80b081e3)))) (q (q (q (w 0x12d202ec0e501be 0x23c2de8767051e 0x18c5488b450762 0x3f42f3820700b2) (w 0x9460982e1063a 0x1eac05880b50046 0x1f411340598486 0x90c02e805901c2)) (q (w 0x10c4446859e80b3 0x3c006877b0a26 0x19c0388c0b081e 0x1f1413080a9015a) (w 0x1f64038405d8f96 0x16f41e340638166 0x18c0128a91011f 0x179c186805d01fa))) (q (q (w 0x82401882e3172a 0x1a7c3d5805902c2 0x44409181190cae 0x3c4051886b0e82) (w 0x47c36140598d86 0x3f202cc0590cf2 0x124087405d80c2 0x37e2f4879c8147)) (q (w 0x15843e640f180b2 0x48436140f38e52 0x34ac1e342278cae 0x1a7c24e85bd0487) (w 0x3c43a086c3022e 0x16f2141c0590f3a 0xf1c147c5bb142a 0x111c3d582f788a2)))))) (q (q (q (q (q (w 0x3c469587408803 0xa0c08884e10802 0x3ca200c0590f3a 0x302a2c8caab019a) (w 0x164427885130332 0x2ec05980110026 0x2ea2c8c07f0032 0x3d415f805f0452)) (q (w 0x8a603f874101ee 0x15740d181cb01f9 0x1fc11485910397 0x45c4c1869f0f7e) (w 0x31b41e786c31a56 0x10041db84db07a2 0x179407887410222 0x1eac14187cd0f8a))) (q (q (w 0x2232114c0590f3a 0x16443df888902aa 0x45c34f807f0396 0xf4463683cf0d86) (w 0x179408883b709b6 0x1f140fa802b0f9a 0x7ac07887410602 0xa0c02c879d0452)) (q (w 0x111c17b41cb8f56 0xa0c08881cb09c2 0xc0402c879d0f56 0x72e07887410452) (w 0x2ae07a80ab00e1 0xbde27084510066 0x8dc60980571239 0x3dc02f80310176)))) (q (q (q (w 0x136c636807f01ea 0x1b0c08b869f05ee 0xc040fa802b0396 0x1eac3e2822903d6) (w 0x1d0402c879d0222 0x1d04113828301e2 0x474361405781e2 0x3c43a080570cf2)) (q (w 0x1660b8885c80af 0xdb42988b650f7d 0xbf41e3854d05fa 0x12b2078c3a30aca) (w 0x11d457840f585a2 0xd841ad89d68397 0x8a669685a6844f 0x166a141cd2d0fc1))) (q (q (w 0x10641ce85df020e 0xcec29784650d5a 0x10cc4c28742820f 0x337c39d42f7886a) (w 0x10d412f801310be 0x1cfc60c87430e66 0x29ec4cb8cfd04fe 0x231c302873913da)) (q (w 0x1c4c186866704c2 0x984625430185ea 0x1cec302827f0e86 0xbd43898739132e) (w 0x9fc4cb4401918e 0x1ce420084350e86 0x181446382f50e26 0x105a200c30d0cce))))) (q (q (q (q (w 0x21fc1da4531886a 0x166e15a88b08b23 0x231a083c3df020d 0x26b21efc6050302) (w 0x207c39e84f3020e 0xbd4389800b0026 0x26c3998741118e 0xbd4389807707be)) (q (w 0xf7c12e41078c0a 0x41e302810707bf 0x19221efc3df0c09 0x604005881f0b36) (w 0x1c4c4638605073a 0x14c43a1459b85ea 0x6042cd82568a63 0x1cd41ef80770136))) (q (q (w 0x231c17a8713020e 0xdb449b41078c0a 0x4c0cf83b50a2a 0x177c0c08a9300a2) (w 0x1cf43a081070e62 0x231c302807709e6 0x1922083c2f50e26 0xbd43898107035a)) (q (w 0x231c4138605118e 0x315c46341078c0a 0x3c45d43df8c0a 0x5d60ba89971922) (w 0x1ab42f28af50e6d 0x14c4083830d0cce 0x41c18686670116 0x100402886190d5a)))) (q (q (q (w 0x1814083824f118e 0x8641278175081a 0x41c18683df043e 0xbd438988c70c0a) (w 0x9844d741758e72 0x265a186c743020e 0x41c1ef8219049e 0xbd438988c70c0a)) (q (w 0x16b4083424f8e72 0x93c207842b061a 0x87c3a081750e66 0x181417a871307be) (w 0x5d432488c682eb 0x2c0ba424f8c0a 0x6441808210861b 0x93c0d3830d03ce))) (q (q (w 0x94c46382f50e26 0x41e083860502ea 0x14520bac3c30745 0x3a4015424f8306) (w 0xa5c148816c81d3 0xc360a980b48603 0x190a1e5ca1d0795 0xedc1d1417582ea)) (q (w 0x100601f810a87bf 0x79a298cd2b020d 0x474176459b905a 0x18166ba87ba8b4f) (w 0x14a23c6c1ad07b1 0x350c3984529832a 0x1f860d489da8f7f 0xf1a416c1170d19))))))) (q (q (q (q (q (q (w 0x8740a8486b8a62 0x129465b41518872 0x21fe24185ae90fb 0x21c600f809510e1) (w 0x832442c2db0575 0x133a446c16302ce 0x7fc5dd48b1878a 0x16d41e348b3834e)) (q (w 0x230e0fa85a6916f 0x2f0a463c5691731 0x20741d883b306e6 0x42c01e881e9193) (w 0x23460c28a929197 0xada154ca910551 0xa6c37a48df8362 0xfa4111429b85ea))) (q (q (w 0x178e2f1871091ff 0x4d2142c2850269 0x48418441358bce 0x24765f288bc9217) (w 0x1cd249bc11d0219 0x45c39e450f8a1e 0x114427049438d36 0x1cac135871292cf)) (q (w 0xf3c5d683b292d7 0xe36228838d009a 0xd0c0e28b870075 0x13400c83b300d2) (w 0xe342708389079e 0xf3c4da403b879e 0x45c350403b8076 0x15c303438d8e86)))) (q (q (q (w 0x1cda4c2c70d0d86 0xf43ea49999af2 0x1bae21a86ea8fab 0x16ba3f3c03f0fcd) (w 0x209423f499b8862 0x269e0498418933f 0x1240ea82a110e5 0x21ce17d814e8543)) (q (w 0xa824a9c9530a85 0x1fda150c2f503ea 0x120c3f647f7870e 0x26b62188cc09357) (w 0x2ca4d7c021016d 0xde43ed49b18032 0x119e23383a2938b 0x207a078c04901e1))) (q (q (w 0x27260d681e50316 0x91a4edc1eb0c25 0x9a44ac49e784d2 0x2d41b3899492b3) (w 0x19402e40b58162 0x1962ef810c80bb 0x1bf21b3c42b1981 0x1c237ec1eb03ea)) (q (w 0x186c3b549958292 0x24ac24049f18f42 0x34ac184492b88fe 0xafc503c1fd13fb) (w 0x201609088049413 0x2662505c2fd0219 0x77433786b7023a 0x1dfc6c3867c9333))))) (q (q (q (q (w 0x1ac2508cd2d0d8e 0x10cc66084131226 0x260a509c65f0d82 0x16cc33c4a1583ea) (w 0x255c5624a1f8cfa 0x284c1e385bb127a 0x87c2f3802903ba 0x2541288a25010e)) (q (w 0x77669680130136 0x1e7469684d10f41 0xf1a0eec1dd043e 0x289e40f8a138b76) (w 0x77409a85310056 0x9445128255043e 0x946298808e83bb 0x94212ac3b716fd))) (q (q (w 0x179409a821f03ba 0x9461c38cb483bb 0xf1c514c2ef020d 0x1cfc59683089457) (w 0x1f240fa8744945f 0x290e02486bc946f 0x1e6a09cc1390f29 0xf52426c84d19ca)) (q (w 0x56432843d586c6 0x15120acc73b0d7a 0x16e43dd4545835a 0x17943804a478e46) (w 0x293e10f81fa9497 0x296e0c6891502d9 0x133a531c873021d 0x2d2c5424a6b8916)))) (q (q (q (w 0x4d42984a719102 0xf1c542c8fb14eb 0xed41c383b2950f 0x1f4c47086b69517) (w 0x77412e47d38f36 0x5400989bc83bb 0x2a9642a83b29547 0xa455ac4310825)) (q (w 0x278c2d5852c9573 0x3482561c8410a26 0x17aa562c07709de 0xaf406882df156e) (w 0x24f40fd8541106e 0xecc1da8ac3158a 0x87c008809b0016 0x342563caa300ee))) (q (q (w 0x30e4564ccfb05be 0x1dc2a08837057a 0x97c006893d02f6 0x2b146908aa3043e) (w 0x97c0068187076a 0x2a8c03b821f158e 0x97c0bd8ac8958f 0x7341824ac9843e)) (q (w 0x26fc39f4ad58056 0x7340ac8ad50e86 0xafc56486490056 0x150441b82bd1872) (w 0x2a8c10f893d09da 0x2b0a0acc07704c2 0xedc0ac8ac5030e 0x87c1d983b510a2)))))) (q (q (q (q (q (w 0x2b1c69085e51546 0x346df415980ee 0xa744128914937f 0x13bc42085130b56) (w 0x21c10f8a851a42 0x4d4398811d137a 0x113c015429d8cd2 0x1ac408e829d103e)) (q (w 0x2a144de80950cd2 0x26fc03b82611546 0xa7609a87310eca 0x209661c819f10b1) (w 0x2094632838519d5 0x1cc40fa8261150a 0xb7c3464385826a 0x1dac64d85351a4a))) (q (q (w 0xa2c3ae8c6517b6 0xe142f2827f0b5a 0x1cc43b280771546 0x604015817b02de) (w 0x26fc0ac829d030e 0x1da21c2ca85026a 0x15f42c185a3131e 0x61c3b0838509de)) (q (w 0x26fc0ac8765053a 0x4d4542807704c2 0x33ec4504159843e 0x27040de8a5b053b) (w 0x2cc411b818d043e 0xe1610f825904be 0x168e1458b19135d 0x195a412c5df1b0d)))) (q (q (q (w 0xacc5dd48418802 0x263e1db85589143 0x113a52dc09312ad 0x77412b4ac3975e) (w 0x2b1619d86e883bb 0x772563c5df0c01 0x1afa564c17b0512 0x1f9456ac0291366)) (q (w 0x1cf433a89ff09de 0x17bc13d827d0476 0x16ec2ef8b31017a 0x9ec11b807684f7) (w 0xacc429427b8b76 0x27546cf873c8fcb 0x1a6c35f807704c2 0x1f944e082bf019a))) (q (q (w 0x16ea3f2c6090b76 0x70c5ff49d580ee 0x26fc0c08c4503c2 0x9ec2dd82b313aa) (w 0xc0c33a41e18fca 0xa0414386bf0e7a 0x69c2498bff04c2 0x1f940f083851382)) (q (w 0x9ec2dd85df057e 0x306456a867483c3 0x2ffc14082870e7a 0x9ec2ef81a70bde) (w 0x78459880bd106e 0x26cc39e427b8b76 0x4d433a80bd0bbe 0x1afc04d80950eee))))) (q (q (q (q (w 0x1822140c5bb1662 0xfd40ac42b3819a 0xa044de816f033e 0x177c13d802b106e) (w 0x78635f85bb03c2 0x1a8c3bf8a4d0cf9 0x7842da85df1ace 0x2f404d80950566)) (q (w 0xa062dd89c104f7 0x79c0c8829d132d 0xace27e8ad2853b 0x245442981bd0539) (w 0x16ec4df827b1662 0x94e14089d504a6 0x227c1458a1102b1 0x45c01584ef191a))) (q (q (w 0x359c3a28181030e 0x182406682850d46 0x27540f085b50bbe 0x16ec1298385137a) (w 0x170c39e41e1941e 0x10ac20a42538e26 0x82c149831c84f7 0x1ab408a86428503)) (q (w 0x1e02142c3330d12 0x16d45ff429d9502 0xc0e0e886030406 0x16d434d81190f31) (w 0x334199cd671ac6 0x17a450786090572 0xfd416d833287eb 0x1b1a199ca0f0bd2)))) (q (q (q (w 0x8140aa43f5822e 0x1794662885309de 0x4843d0865b0927 0xb7c44e8d67024a) (w 0xfd435180cd05ba 0x182450785bb0e8a 0x124c32943f58666 0x2ffc6b384c30242)) (q (w 0x16ec06682dd05be 0x16d439e8609141e 0x359a249c33307ea 0x1cf4249869b022e) (w 0xfd619983f50b6a 0x16d43a281250f41 0x52414044938986 0x130e17c88228503))) (q (q (w 0x21d22e1c14510f9 0x52c01d45ef8652 0x180e08e87ee8077 0x7523f2c2ef10b1) (w 0xbec08442fd85fa 0x183e15a860e8fdf 0x752411c2fb12ad 0xbbc415485985ea)) (q (w 0x156e083855a85df 0x17ba415c5b31249 0x48407d432d865a 0x8a608f822881f7) (w 0xf1a2d1c0950b45 0xfd415c45ef820e 0x16d44a143f5941e 0x359c1fa80cd0772))))))))) (q (q (q (q (q (q (q (q (w 0xcce50783330c12 0x13ba1fac44715d1 0xfa444f842906a2 0x18540848029010e) (w 0x21d619985bb0bbe 0x1c2243ec44d15d1 0x182405e81e110ea 0x16d443a8710924b)) (q (w 0x182405e81e1124a 0x21d605e8874924b 0x11f24a1c96f0e11 0x24c227ac2b909ea) (w 0x15fa498c74504d6 0x182450785bb09ea 0x17a42ef893089eb 0xf742068a0d1b6a))) (q (q (w 0x283c19987cf09ea 0x13d60f08943124a 0x4f40118b710171 0x28240f586f30cb6) (w 0x1b2c15f8309095a 0x1d142c68d0b113a 0x366c18085e70b62 0x1ec420683330bbe)) (q (w 0x6f421585bb09ea 0x283c49282bd0572 0x12b42f287a0895b 0x55442944ad89ea) (w 0x12401546f3941e 0x255e49286f29263 0x5746568ba11231 0x1ede2ef889d0f6e)))) (q (q (q (w 0x1d14402c8051a15 0x255c32d87b705ae 0xafc27a80930666 0x249415e82b9037a) (w 0x1ede50781e11286 0x177c16b83090e89 0x255e0f582bf141e 0x8143a288050cb5)) (q (w 0x249442948058406 0x201444e496f941e 0x25bc0de82bf12ae 0xaf415c83330f6e) (w 0x32a23dbca0f124a 0x283466a84ad00a2 0xf7444e896f0832 0x1edc2778581176a))) (q (q (w 0x6f42dd84f50126 0x250c49282bd0572 0x1daa256ca0f03c2 0x214c50744f591c6) (w 0x20160e8896e8f6f 0xb743e08b690d35 0x16d42dd85df176a 0xf44968d3892af)) (q (w 0xafc032895702da 0xae40de83330126 0x177c402802b057a 0x283c0f08943124a) (w 0x13bc25685b50f4e 0x25be25685b50e7a 0xd0419a8a9103f1 0x32a40bc86cb0a26))))) (q (q (q (q (w 0x7e6421837302c6 0xcd40c289e311e5 0x2ffc11f857f07ce 0x210c1b9896f03f2) (w 0x19401e80410ec6 0x24c30483330b76 0xaf415c81bd0f4e 0x283c0f08943124a)) (q (w 0x16d42ef88050056 0x24b43794065895a 0x249415c82bf0666 0x194c39e85df141e) (w 0x7e625685b500ca 0x34e211fc76f0ec5 0x2ffa365c04b040a 0x7e427786cb12ae))) (q (q (w 0xccc39e80650ca6 0xae40de84ad0b6a 0x7844a18925057a 0x177c402802b141e) (w 0x7e60288d3880cb 0x1ecc2c083dd047e 0x5b404985bb09de 0xc0c25685b50f4e)) (q (w 0xaf415c81bd05ae 0x283c0f08943124a 0x1942ef88050056 0x8fc0bc859a847f) (w 0x19416b816d0606 0xac15c82bd037a 0x12b42da87a7100a 0xccc2ef89250126)))) (q (q (q (w 0x1960f08943141e 0x2ba44818b5503cd 0xfa42f38185197e 0x16ec304889f09de) (w 0x250c0bcc8750f6e 0x78403280290c12 0x8fe49a859c837b 0x10ac3fc8b110f82)) (q (w 0x17cc23e84050342 0x228c4a181bd124a 0x15fc2c1889f09de 0x194014860907d2) (w 0x1f3a0dec5bb03c2 0x10ac3fc8b11047e 0x17cc23e84050342 0x13bc4518943124a))) (q (q (w 0xfa42bf8583113e 0x78403280290c12 0x5e40de85b50b76 0x250c30480650052) (w 0x185c3d0406583c2 0x1f042da87ce82f3 0x1960328d66837b 0x2db211fc6150e1d)) (q (w 0x213c0d2819500a2 0x36404241a5869e 0xcce4a686a88607 0x10163858cc10e01) (w 0x2a6a256c1530171 0xfc17e459b87d2 0x36405b461783e6 0x1b2e40e8b3c81b3)))))) (q (q (q (q (q (w 0x2f941a58c2317b5 0x2d4c1d846f3942e 0x16e41e3476f8fb6 0x78410f883a8f6f) (w 0x1af4414885c83c3 0x201635986c50d82 0x1b1a43ac087021d 0x10c6ce445588aa)) (q (w 0x1c742f087808087 0x16e438e45e18f42 0x10cc51648a38f42 0x131e263871c924b) (w 0x24d66c18dc10cdd 0x7924a6c55d1555 0x311c37f41e5983e 0x19b404486fe92af))) (q (q (w 0x7345fe82fc92df 0x27560d48bba9367 0x282639a85b70e89 0x1cc229ec18b0a79) (w 0x23ec1e34a119606 0x27c464c8790942f 0x29ca4f8c76b0f92 0x10743a14a2d8112)) (q (w 0xcce19986c4883b 0xf1a4b5c96b0de9 0x1941e34a4d8a76 0x2a6e30f83c69503) (w 0x1ad436385b7142d 0x14c4199830a942f 0x2e2c35b4ad38d5a 0x1bdc044866695ab)))) (q (q (q (w 0x2b5e29886ad021a 0x2b6636080490ec9 0x2b963c085b70f41 0x230434382d10e59) (w 0x5c462389049183 0x16dc3634aed8c0a 0x34c07b4af98d6a 0x11fc5f78480960b)) (q (w 0x220443d8964961b 0x152a4b2c9d706f2 0x207a159c5430566 0x23bc1f54b2d802a) (w 0x1c1c04986bc965f 0x1bd42df870c9667 0x2cee08f84ba9673 0x7c25a2c3ab14e5))) (q (q (w 0x2e043884b4f807a 0x2d7e31e841096a7 0x2d8e3c285c50e41 0x1054383808d0ce5) (w 0xfa428f408d93c2 0x1cdc096864c8a3f 0x15ea096c12f0d26 0x16e4332412f8396)) (q (w 0x297409741cb8cfa 0x275c31e8a470a2e 0xa41ae8a0f06c6 0x148c30f8d6d1a1e) (w 0x140c523412f8b42 0xd7650784e309da 0x72c26381370dcd 0xa422487d0898f))))) (q (q (q (q (w 0x35b419b87f10c7a 0x1c5a281ca0f0c3e 0x49453b46d78dae 0x1c4c5b2cb0314bb) (w 0x1d125b4c4830e4e 0x2da42dc87c916ca 0x179c2f288a30906 0x91451a4b658dae)) (q (w 0x2c5a98c09135e 0x233c53b8a25169a 0x179c2c6896d017a 0x1f6c2d885750052) (w 0xde41138acb16ae 0x4bc2f288a316ca 0x187c6b685df0652 0x33c495412f941e))) (q (q (w 0xde457884f91522 0x9141c78a20848b 0x9160978a0f0c3e 0x1a8c2f384a70e89) (w 0x120c2dc87b11522 0x228c64e812f0c3e 0x3272253c2450dae 0x24ae36b88a31606)) (q (w 0x24ac09885e70e25 0x129c3908a910d0e 0x187c24188a3048a 0x23041834245825e) (w 0x177c2f387450262 0x9844518a910d46 0x1ec430f897f048a 0x129e14a81ca8263)))) (q (q (q (w 0x1d12098c5b90261 0x24ae45185e714ba 0x228c2dc8c9d1606 0xa24d7c6d70906) (w 0x187c19b863d0fa2 0x26be2f289ae94bb 0xac0fe804f0cb5 0x2d362ef844f0616)) (q (w 0x1d1414a89dd0395 0xa413085b9169a 0x2d5c2f288a31256 0x26bc1bc82270fb6) (w 0x35b42dc8131025e 0x3274507861f0906 0x47c2538712825f 0xedc2d24131824a))) (q (q (w 0xf458184cf0e2e 0xa4043851e894f 0x260228fc607021a 0x181c28f802906ee) (w 0x327a28fc10b017a 0x147c6868b530516 0x42c08680bd010e 0x283c30f8d6d0bbe)) (q (w 0x91453b81310e42 0x4c4253812f1146 0x120c451824514ee 0x4bc64e8a0f0c3e) (w 0x5a46b5412f8bca 0x1b9a122c16b02ca 0x24c2b58131024a 0x4c614a828b16a6))))))) (q (q (q (q (q (q (w 0x1d146b18b950cb5 0x1a1c5ca8640894f 0x48c25385b90e26 0x129e4518119024a) (w 0xedc1cd8037019d 0x228c09884a718fe 0x4bc23f80bd0aae 0x29dc30f8a0f06ee)) (q (w 0x116422680290856 0x1b5a098c2451632 0xcdc208445993c2 0x2d7c02883b5094f) (w 0x4bc1bb847b07ba 0x283c6b6815f0c3e 0x11620afcd6b0052 0x6bc5b98a471442))) (q (q (w 0x187c50783770052 0xddc23d83dd1ada 0x116630f812f141e 0x6be0d78547141d) (w 0x4c40af84590722 0x2c641bb844d0856 0x4c630f8a0f048a 0xed400a85e71371)) (q (w 0xf745af80510fd2 0x2b840b1812f08f6 0x59c1c881af1ada 0x57e507861f06ee) (w 0x291a0d7c51706b9 0xddc23d83dd13c2 0x1b5c30f812f141e 0xd742d48b2486bb)))) (q (q (q (w 0x10ac22680291ada 0x26d450782451632 0xa41bb813102be 0x283c30f844d1632) (w 0x2d7a098c42b048a 0x330436b415f87ba 0x228c2638c9d0856 0xd7609885e50bce)) (q (w 0xd74113862308bd 0x4c4507861f0bca 0x47c4124131881a 0x19042dc865a86bb) (w 0x20541bb8b1088b3 0x4bc6b681310052 0x4c61228a0f0c3e 0x2e222fcaa11145))) (q (q (w 0x117a010c0210606 0xdb457480290bca 0xde42768a470dae 0x187c5078d6d0262) (w 0x131c4924303993a 0x1f5c451445f8396 0x1b5c1b685e5193a 0x131e30f8a0f06f2)) (q (w 0x283c1bc845f0dad 0x8222fc8a30c3e 0x862d180950516 0xa431e85230a05) (w 0x35b430f813115d2 0x228c1df845e8a07 0x4d401085e5193a 0x15ec42d83350b1a))))) (q (q (q (q (w 0xa41228303168e 0xddc6b6813115d2 0x11f450783790dae 0x131a010c61f025e) (w 0x841f383350a06 0xde412283771ada 0x11ea010c61f141e 0x228c21980210dd2)) (q (w 0x187c0988ae90052 0xc0e0e58d6d025e 0x117e34385b90d45 0x2c4a181c5e50605) (w 0x131e2768aad1266 0xf425e810b14ed 0x29744eb83b5103a 0x11ec05e83e7098e))) (q (q (w 0x8412285df08fe 0x4c418185e5066e 0x35b4097861f141e 0x29dc09184008607) (w 0x140e02884590056 0x29744eb83b5103a 0x11ec05e83e7098e 0xcdc2f288a308fe)) (q (w 0x283c09882450bbe 0x846b6812f0c3e 0x207428188a28a3f 0x177c4eb83b512ca) (w 0x140e50782450c3e 0x29dc6048093133d 0x97c5a9861f0bbe 0x1dbc2a185790bce)))) (q (q (q (w 0x540098881103a 0xa412289b5001e 0x283c0988ae90a06 0x11fc05e847b07ce) (w 0x35b4010812f0c3e 0x1634119857c8ad7 0x2400980b71ad6 0x131c4ae830102ba)) (q (w 0x283c6b684ed1b22 0x841818131048a 0x14ac2c685b0898f 0x16360988d6d1ad6) (w 0xf4020896908b1 0x21c06c80b88b47 0x29dc06785a3021e 0xe441cc858d003e))) (q (q (w 0x70455483010652 0x9142ef854312ba 0x2f41818a0f0262 0x187c097802108fe) (w 0x366263856b0dae 0x147c09881af0b61 0x4bc010847b0aea 0xaa0d7cd6d0c3e)) (q (w 0xc045a981a9111e 0x36427181af0516 0x2ba401482450bbe 0xc0c6b68a0f0262) (w 0x291c2b586d70c3e 0x14dc5dd40d9898e 0x35ac5a9888f0056 0x177c0d782910516)))))) (q (q (q (q (q (w 0x283c0988ae90052 0x291c2b586d70606 0x187c01084e3098e 0xefc55341af9ada) (w 0x16c445185170a8e 0x6bc14b8c9d0bca 0x4c45078d6d0aea 0x4bc010847b0606)) (q (w 0x152c2b586d70c3e 0x860108a0f01b2 0x10445068c5f1665 0x3662088829082a) (w 0x4be32f82770d89 0x4c610082051841 0x229c14041af98f6 0xb6c6c141c18bd2))) (q (q (w 0xf1a148c6b71332 0xb740d74303829e 0xa4614885e90226 0x279a181cd670605) (w 0x86421c86a902de 0x4c415b86ad0426 0xc0c4178613040e 0x197c14f814f03a2)) (q (w 0xa3460e414f8522 0xb646104291863a 0x81c0e0829105ae 0xa4630983028383) (w 0xada0d7c163035d 0x1b0c10e857d0806 0x17942eb85831236 0x1afc6b387f30d8e)))) (q (q (q (w 0x70435686c705a2 0x15bc2f2891a8723 0x84c10e86c30b66 0x20bc43b82b709c6) (w 0xa7c0e886c70722 0x2c21c8c1310402 0xc0c21c80190022 0x4c41c8823d046e)) (q (w 0x70433f84eb0522 0x307a0a7c111029e 0x184c09882b702a2 0xc0c14f81d1105e) (w 0x4c60a781af1a82 0x141a0a8c0190859 0x8e405941af8a32 0x29443c741c18172))) (q (q (w 0x841e342918f0e 0x1bdc090863e8723 0x1cd4090864a8807 0xcdc5ae8618898f) (w 0x1b1441488b48a3f 0x45c34e456b8d82 0x45c199456f8d82 0x10d432f45758c16)) (q (w 0x4d434445838d8a 0x163613782770d0a 0x133c400842f0921 0x16362c6865c8923) (w 0x168e2dd821d00c9 0x175e1f284410849 0x13b41a28c8714ad 0x1ba600a8590868b))))) (q (q (q (q (w 0x188e31182270669 0x1342390c5690fd5 0x1d123b7c745020e 0x10c420a47878aaa) (w 0x1fa637385ee8fb7 0x1e1c39a47eb8e26 0x1edc3a24787820e 0x181c37b89bd0e26)) (q (w 0x1ab40058107007a 0x343c383e10e66 0x44c22b83ae8fe7 0x1ce424c849d12fe) (w 0x263c27048018222 0x1144562898a904b 0x10ac20b808b0cce 0x1cc430c8801104a))) (q (q (w 0x1ccc356873912ca 0x20060888c330e76 0x1562412c9bd0fd5 0x1bdc04984170992) (w 0x1343988619104a 0x1fcc40087371812 0x1ab43c383e10e66 0xc0078c330e76)) (q (w 0x132601e800b001a 0x2e923f9c2d71a79 0x100c354480185ae 0x142c2d4897a8807) (w 0x22d600c8d5c904b 0x3e2236c48908d9 0x2a142a7491b847a 0x1cf41bc808e924b)))) (q (q (q (w 0x4d43a08a85124a 0x23a492c04d076a 0x24ae0268a850b4a 0x4d42188a610e85) (w 0x199c19387350972 0x24ac1e7873715ea 0x4d427887410e66 0xcdc1a780150026)) (q (w 0x1ab454289251426 0x4d44cc44b9826a 0x94e12981ee924b 0xe740ac83390e25) (w 0xde454d492b826a 0x2a144da892b0e7a 0x1cdc1e7839d02b2 0x162c2d84933826a))) (q (q (w 0x10ac21887430516 0x188c526428b826a 0x25400c807f0166 0x2a14088899909d6) (w 0x25a626281350e72 0x30c4431852b0515 0xa2e09a82f70cce 0xe740ac89690825)) (q (w 0x2a44408428b8516 0x24ac145873c85ef 0xedc1e683c9103a 0x2932145c1350e72) (w 0xe745428159166a 0x4d439989330516 0x56438982530972 0xa2e09a84b9073a)))))))) (q (q (q (q (q (q (w 0x33a129c2530e25 0xcac66483e705ee 0xf26065847285ef 0x2a1a239c1350fd5) (w 0x56404744b98a76 0x11cc295c39d150a 0x208602888208a77 0x33414284010d59)) (q (w 0xde40ac8b0d017a 0x2a14410802b0a76 0xa2c2398643073a 0xe740ac428b826a) (w 0x24ae0ac8a128a77 0xe7454284730516 0x11ce2dd8a868517 0x20861ce81591042))) (q (q (w 0x24ae1ce8a851255 0x24ce5428a2b0055 0x185c32b85b30cb5 0xac278854b033e) (w 0x289464889c68c2f 0x2d444f1893d0016 0xde44da8187069e 0x2a1430b893292d3)) (q (w 0x1344363461786f2 0x24ac4b486170d86 0xa2c09a8a851042 0x152a30bc39d02b2) (w 0x13c400a801317ee 0xde44b4893d161a 0x152e026839d02b2 0x11ca410c3f70165)))) (q (q (q (w 0x185c1ce81590a96 0x185e2d581dc8a97 0x14aa495c5bd150d 0x10c4208452b8a96) (w 0x24ce09a8c088a97 0x1b02263c4c70d69 0x16f24b4c655007e 0x66467e41e183c2)) (q (w 0x263e27d825d04be 0x267e33d811d0d89 0x68e5ac81a30a85 0xe261c783891369) (w 0x14ac4d7ca850721 0x248e00589229373 0xe46542853b0721 0xcd412d83c50c9d))) (q (q (w 0x26d41c8851106e6 0x112404d894b076e 0x10ac20989b91032 0x206212dc9b91032) (w 0x18d21c8c9b90b5a 0x29b455244498136 0x13fc27d85b10856 0xe4612d8391009a)) (q (w 0x96c1c884491371 0x96c3ca844884b7 0xd34472425b8bca 0x96e12d85e51032) (w 0xd3412d800d178d 0x26e212dc9b90136 0x179412d89251686 0x20743fb8b3684b7))))) (q (q (q (q (w 0x64026834d0fba 0x252c08881350272 0x9f46664391812a 0x2cc1ff805c84fb) (w 0x70c034881d00fe 0x1172224c42d0062 0x2c8c00b807f0686 0x11240b6817b10e2)) (q (w 0xe44275813904fa 0x444499804d0032 0x4e604a825b026a 0x216413ec2a70801) (w 0xe461fe8820854f 0x1964395827d0d89 0x1c7213ec1d51336 0xa9e35b864d054e))) (q (q (w 0x283a224c3e116f1 0x11762dd8065043e 0x26a229dc04d1035 0x4e449245ad8136) (w 0xfbc4ec85ea8273 0xd344d4894b02b2 0x4d41ce852b0136 0x26c224464f84b6)) (q (w 0x120c56085028893 0x484153827d11de 0x25c453b802b12ca 0x134028800f08b2) (w 0xde46b68a85007a 0x17aa13ec61f166a 0xa2c014827d14e2 0x4d412d8d6d0892)))) (q (q (q (w 0x9f622e864f0c3e 0x9f41f383f30bd5 0x4d43278d6d0c3e 0x2d8a12dc45d04b6) (w 0xaac1bc85bd13fe 0x117412d84f909fe 0x19b42db867c84b7 0x1aec08b869684fb)) (q (w 0x241c8428b8e72 0x2d9c1e983d1066a 0x44404c8425050a 0xa2c08984eb088e) (w 0x15c421242a7826a 0xa2c270809912fe 0x4440898447054e 0xb2155c13509d6))) (q (q (w 0xa2c4bf82ab0fea 0x44c22382a709c2 0xaae09a84eb0222 0xfe4155835f075d) (w 0x2d9c22384e1084a 0x13ac08882a70132 0x1ba04cc1350226 0xf3c02680190076)) (q (w 0x98403b8574854f 0x306a155c4eb0bca 0xc2c460802b03d6 0x14c21afc30705de) (w 0x60401543d18bce 0x87c34f85b311e2 0x7742f386890d46 0x11260ee8a6707a2)))))) (q (q (q (q (q (w 0xe7c0158bd90205 0x1794224868709d6 0x179c34486a30d3a 0x1584351410387a2) (w 0x112619b84b2873f 0x2e5a281c3b30d19 0x1a7a21fcb6f087e 0x1a441f4857189a2)) (q (w 0x113432e81371436 0x1a8c2f286930856 0x15d61e885e70d12 0x7ac0fa8b710055) (w 0x25c32e82690616 0x1a2434e842709d6 0x40c34283d10bce 0x9045ee464f8bca))) (q (q (w 0x1f761fe808502c6 0x1f7405b89410cb9 0x4c1a380090dfa 0x1a2434e864f002a) (w 0x40c34283d10bce 0x17943498575081e 0x20641a8864e9033 0x30cc2b845758aea)) (q (w 0x2cfc3464571830a 0x1a741db83bf01ae 0x145c44488668c9f 0xfee1fd85b11506) (w 0x2cfc026881d076a 0x1a741e886a30d2e 0x1a342f286930c9e 0x24f40068c329033)))) (q (q (q (w 0xc321f6c3eb07da 0xfb447783fd1246 0xc2c34d82690cba 0x4b431c81fd1306) (w 0x1a24351868d1032 0x15d408186850bce 0x1a4c327869d07a2 0x1734520430d8bca)) (q (w 0x1a6c2b8802b078e 0x18e40fe8b7d1306 0x1a2434e8693025a 0xf4452d867e87db) (w 0x1a6a40cc1030d0a 0x15c402586fd1306 0x13ac40c802b030a 0x1a4c327830d07da))) (q (q (w 0x1a24351869d0bca 0x15d434783d10bce 0xf744d3867e861b 0x1a3c08186850676) (w 0x24f459743ed8aea 0x12b22b8c5e50766 0x19742b8800b0006 0x260c185869b04d2)) (q (w 0x4b431c80d703fa 0x1a2435185e50d26 0x40c34283d10bce 0xfb4346869d0aea) (w 0x2072096c30d0d32 0xecc1da83b707f6 0xfb4346812d009a 0x1a4c34b830d0d32))))) (q (q (q (q (w 0xf44351869d0bca 0xd3c1a187dc825b 0x206432e868d016e 0x1a6c21c802b0966) (w 0x179434984eb116e 0xe7c34386850d46 0xcdc2ba868f0206 0x4b400a80090026)) (q (w 0x1972186c5e707a2 0x2418684b3095a 0x1a4c09683370026 0x40c34285e70bca) (w 0x129a096c5750d1e 0x4b4215868f07ba 0x14ec346430d8aea 0x1a4c34b83bf01ae))) (q (q (w 0xc34209869d0bca 0x13ac096842b07ee 0x4b62f285e70d26 0x179c34984eb10c1) (w 0x24c433f430d8bca 0xdb423d84af086e 0x179434985591542 0x1a6c2db86910d3a)) (q (w 0x26421f6c6a30b6a 0xfb434c87f10b42 0x16cc2da869f0d36 0xf441e343ed8d46) (w 0x145c1dd8b0287f7 0x1a4c275858b0b62 0x16cc34f85e50bce 0xeee351869d07f6)))) (q (q (w 0x1a1c1e883fb07da 0xc34534868f073e 0x22dc43343ed825a 0x1a4c1e886a30912) (w 0x1a341da84cf0bca 0x179c34984eb07da 0x2e432e43ed8bca 0x13433f81530c06)) (w 0xc005803d0d12 0x2a7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787965338231652362),(16,16711630971),(20,1753174),(21,11677450286),(22,1094496220117393614),(29,8412728721339046895761),(33,4169428079254035619857),(43,16241279009),(44,4464621029225151258671),(46,66498631664601462463430801),(49,37887480728195765903539943364824760456),(50,15704932475),(53,8080583716078418067488),(59,133603213639863),(60,34456821090472030252523530),(61,64469342855604394662855955021918552082),(64,65289853400927223210492040),(70,69519949927279535533473871),(71,16242131006),(76,118209782186017),(80,1067481765285863566),(81,2914864812663609966614),(85,36558171682005433899783182154179158156),(90,564567458592767445992035500180),(95,4243021385370123362333),(96,3357586662186302021646),(99,14351864159359312584731),(107,702640713217220636),(108,8486430115491096485970),(110,247715023881977881),(111,133053859905632),(116,6419822756108494430234),(120,599197437569307562045134463007),(121,16241868914),(122,4612194960922563051549),(125,355820106770726929),(128,1053956124741853350),(129,1121497474567208988),(131,12885426239),(132,279240771163602966),(133,279240771163602958),(134,279240771163570190),(135,279240221072211982),(137,105563586494497),(147,8966171583096624423118),(148,927827290380312637),(150,1121512318041292828),(151,1116976274834137118),(152,842269347316768798),(154,1581239),(156,123159195344929),(161,124805777784935),(166,725141666776154159),(167,6899870499273800163358),(168,53199119357155449502834830),(169,4543794603883941002772407908753436),(170,127005405601937),(171,129207784661199),(172,133603213631566),(174,1121523315976298665),(175,69521020081684069051203671),(185,75264561522086766345658570),(186,58033752512745622305505294),(188,128657893843040),(190,1040455771018895529),(196,73146874838493114969554976),(199,62871669612204502599975048),(208,601708682971479263127449272524),(209,1058470168789909645),(210,136354945687727),(215,36574175471421786570547247),(217,8633913992795529773222),(219,4169428084752130891790),(220,2914878331708829286417),(222,136355146326136),(224,7969808679346279465096),(228,891791900586811473),(229,102264782938136),(230,105562780344367),(237,4464621008332886638617),(238,1121499123901980838),(240,128657491681403),(242,1058470168991449230),(247,999483),(248,2287643980713756401678),(252,113811266068649),(253,1094498968896454834),(267,123709756661965),(274,1117021365079048254),(275,1058466323519627465),(276,3579078225697653907481),(278,37178785752499914044407826),(280,103916131229862),(287,74960115971429625296576538),(289,999489),(290,15369453691),(292,252231819058208790),(295,1040455772025577647),(296,129206643695786),(297,128655746875456),(298,941305654273114137),(301,13893034107),(305,1117019716348993711),(306,562985691509047322),(310,8929237562002467578061),(313,9150625516330419536014),(316,1058472920723611790),(317,119302850756630),(318,119856968982552),(320,869298093518168209),(321,508932599234945041),(322,105563586428961),(325,125906967560225),(327,1089994819244761211),(328,614087780763465834304878862415),(333,100066296062006),(334,1053965472737747040),(336,304567404733485990960005644319),(339,8412728721337906045073),(340,71032804604059206840443037),(341,73449327933571923419013153),(342,745531),(345,1058470170803470504),(352,133056142368967),(354,517946946456313882),(357,37783470252927390992162848),(359,127008761307311),(361,990912328102273181),(362,113811266068646),(373,8389140539),(374,292764215570333721),(375,702597279756181536),(376,436884901741330463),(377,1121529911972421813),(378,516155),(379,601709891897298876106819453070),(382,216198623455862798),(384,1121521663957368985),(385,1916958),(390,1121515614696505372),(392,7121285486748886106257),(403,8929282601847367581903),(406,14430052505),(409,1116998272918429726),(412,876603),(414,194621209362531),(418,1094503917571203273),(427,69822218100018308717183008),(430,37178048013356748220129305),(431,6383276046783663767584),(435,977343248056573984),(439,698092029250625550),(440,12175328519691929477130),(446,68915671624569631903293594),(450,1094477526070411414),(452,14832754893),(453,129207784546474),(454,9150449837458353037343),(456,7859263322892843270280),(459,7600409874877156548640),(463,10469466140),(464,43985767317574),(465,43985767317518),(466,43985767284750),(467,43435675926542),(468,113813011087535),(469,117659959230487),(471,65289816399338940839149704),(476,864776898683871263),(477,616559429417520290374179479580),(478,134704604553426),(483,999486),(484,4501415426636164587551),(485,1116998272919207993),(488,2039871),(490,1049461872507076811),(491,123159329751184),(492,6457126073473285160992),(495,114904267309070),(496,133605361377423),(502,75262938010411957981151260),(505,8670983144970466771151),(506,1094498419207757977),(509,2039930),(512,2287607951916737445905),(513,864791193677381665),(514,8264961048537874219040),(517,73752592536779443454320793),(519,14497276047),(520,48384350765126),(521,53332220182560),(522,48384350765078),(523,48384350666774),(524,47834259308566),(526,1117015865776078881),(534,53199119357155448965939336),(540,1058448728514674833),(543,71031476294353117611524250),(548,896269657999597593),(551,508942495779250208),(552,1026944424662892697),(554,79173159346191),(556,102264246067216),(557,557129238669591904271804588063),(558,15704973435),(559,102265051373596),(560,7121285482350571135129),(561,1008906376451637281),(563,4538317926931043573774),(566,4612167956919938072655),(567,73448811145479500027363354),(568,70730425516595134570651674),(569,1982698),(581,123159933321309),(582,4612167953620597465117),(583,123315045737123898500644930),(584,67792656266177739394853271419616485405),(585,8634085138373972074527),(586,9150404751430273728542),(596,73450656103665879947215002),(597,508960090112655377),(600,981897980947685454),(601,436896997308817433),(602,67076719501374),(603,864795044317896860),(604,119859653853248),(605,3210089279036695240729),(606,123155504037921),(607,3800421135787424604191),(608,1008919579114192929),(609,463901001410535466),(611,981890281547448353),(612,1094503914953367616),(613,53332488683600),(614,292751570045681678),(615,53332488618016),(616,8389550142),(617,981890278393331745),(620,15705260097),(627,194621209395299),(628,436879402505281550),(629,123158188490785),(631,15705358563),(632,16242229475),(633,16242262243),(634,62264254894527089771544607),(635,571996609764109536384212213782),(641,7674737333160829894684),(643,3837386685927263756335),(644,1053965470992777249),(647,981890282352754721),(648,1089990971021189270),(655,41210997076766814547912116151274496064),(656,96218677321873),(659,136355080093896),(660,136355080093873),(661,117661637238967),(662,136355079848104),(664,1572927),(665,942139),(666,563003285641371677),(667,129206173704365),(670,100617193595030),(674,1062978719843836079),(676,8670987648569557074094),(677,544988887064920134),(679,7718395966),(680,950326599370039346),(681,1099011914909573335),(682,8389353534),(684,463918595744325646),(685,7600923345158597246998),(686,15906472108),(687,292759816382890001),(688,1024059),(689,599225242899971096030614863889),(693,9150621001730507857950),(694,96218677297201),(695,85769423691809),(697,2914864804417272725521),(705,1116976276444995614),(710,702645112874147868),(712,1053962173465280654),(713,136355885498548),(714,136355885252788),(715,54408192786748712834834463),(716,1035933474257379361),(717,1094501717742641302),(721,128655411290235),(722,1058466322915647630),(723,292764215570325529),(726,118211594543287),(727,53332488683552),(733,16242262139),(734,16242131067),(736,16241262654),(737,8301958157414907936913),(741,37783101264015367736901680),(744,869297544366366874),(745,96768768688297),(746,4612194978517702271008),(747,1094492921246458006),(748,1040437628540108969),(749,1058459725644046478),(750,4169401060405050613791),(752,123159933567072),(753,6715051740376267489309),(758,1751936541212688394),(759,12885901376),(760,14361845782),(761,120410617782426),(762,8043600124601765904416),(763,1842008533760098314),(764,15089887040847405711394),(765,2914864813214439653407),(767,213862662881379),(768,4464404833902378016800),(769,292764214429425678),(770,126458467934310),(771,391843406298734606),(772,15705260155),(773,9150404801458388541468),(774,963869287847886934),(775,6899906540717217112215),(776,117655999504470),(777,129205167063215),(778,391843406298734618),(779,1121524412870746278),(780,8486466157489234174016),(781,508960089509019662),(782,1040432681274720431),(783,14631256187),(784,3209981192645638348817),(785,8670996655769617293516),(787,127008023134361),(788,3579024168757156331537),(789,396364600662482975),(791,4464548950739855573017),(792,914292852065034257),(793,8412557571909225906343),(794,1026938926433222801),(798,8486430117692468551751),(804,100617059385495),(807,1040417282339774492),(816,68175022907407),(821,73146727214986083770294298),(851,864776896872423488),(869,1026938926769234065),(875,113262180917326),(878,927843786074480655),(879,1089956880120242204),(880,792727002435534894),(882,950307905725718559),(883,105561371181115),(884,1053962173465026702),(885,544983388365709337),(886,914274159763382286),(888,463901001544753174),(889,8523422707028097401039),(894,6124958605745427300401),(897,1040450275608486038),(908,1008926176184057889),(912,119861197004915),(940,7896134305131719491634),(951,12885844032),(952,8043429002110180794399),(953,981886981669904411),(954,111605799575566),(956,806175123316138009),(963,14631305280),(966,71031291772808704465240096),(969,977328953398583327),(977,463919145969901590),(987,8389115963),(991,9150512907648506642489),(1000,1094495120471548102),(1001,67706266013928010761420814),(1002,644071375254192175),(1003,508960089509019718),(1004,125359158403281),(1005,544988887064920086),(1007,8523382168583667310797),(1008,1058442131310518414),(1009,463924642386993199),(1010,508942495175229478),(1011,4169428061659701960721),(1012,12885426235),(1013,12886425664),(1014,4169401060405050335257),(1015,247715573772009494),(1016,1094503917638443206),(1017,1094480824873951386),(1018,118761685909711),(1019,7564079388915934544008),(1020,1026940026482163865),(1021,544999334170386520),(1022,121502545084448),(1023,65289927295978364233457804),(1024,1094480824873951402),(1025,1058458625931321514),(1026,9150621006135801724958),(1027,79171347423262),(1028,136905438937184),(1029,544971292731129894),(1030,71032804604059206840533146),(1031,2914878323462559227926),(1032,1058466873409683663),(1033,9150625517433353994438),(1034,1094495670428688586),(1035,8412701700842472407194),(1037,8412692695292820635790),(1038,1026937277300465809),(1039,1058448728514674830),(1041,2914833287466285522966),(1042,127008761389254),(1043,101167352111254),(1044,1035941169831927838),(1045,563016481592983602),(1046,7600761162795520892959),(1047,1058439924568932382),(1048,4464634545523806445655),(1049,1089966774986219569),(1050,1040450275608510671),(1051,1094478076094898346),(1052,360331405596942367),(1053,128657491705979),(1054,114905475416096),(1055,7121285486749087408273),(1056,599206504549767077524811276314),(1057,8412701699742960402574),(1058,927847086018904097),(1059,544965794837291033),(1060,123154966519841),(1061,68916852234211894783967389),(1062,123159127916625),(1063,127558852591791),(1064,1013423728900579470),(1065,1053945129088696474),(1066,114905475383328),(1067,810742502201974899),(1069,1094498968359354550),(1070,544997684231585830),(1071,544997684231733304),(1073,12282306713),(1074,102266998014131),(1075,7490080713748104462364),(1076,1044962122311065775),(1077,1572986),(1078,851266649557827642),(1079,1026926830329102489),(1081,516151),(1082,680077630673993742),(1083,129207784276138),(1084,4464621008333423632416),(1085,8412728729038447321295),(1086,1121529912576630937),(1087,121502545149984),(1088,1026944424327389391),(1089,544997684567400496),(1090,869297543829495962),(1091,113256207884318),(1092,563012083009781840),(1093,8966158076141804273692),(1094,105565264421038),(1095,3800470679781707800623),(1096,1040432131183337622),(1097,9150593984536427307062),(1098,67707852753721205614714937),(1099,1026926829993599151),(1100,14315123807345938333762),(1101,563016481593065532),(1102,98967590600828),(1103,1094498968963571890),(1104,851283145722814619),(1105,123157785567328),(1106,118761685852343),(1107,1008912432088178718),(1108,1062978718233223343),(1109,1094504467595583658),(1110,806192165813674015),(1111,14832607381),(1112,508960090381090833),(1113,106115422871725),(1114,7969745628951496261777),(1115,8389484606),(1116,68917073739274662092333259),(1117,1044962120432017583),(1118,1040432130981970062),(1119,100617327435806),(1120,102265050898493),(1121,4169256924873861881881),(1122,1058470170937868475),(1123,1058472369826644083),(1124,69823878784447326914224270),(1125,581888342203303770540000665626),(1126,1008911882129981473),(1127,121508115734677),(1128,127007485976746),(1129,65289853522512868277403784),(1130,8966135553749580988598),(1131,116560246309013),(1132,1040432681274695830),(1133,66196252509633430609363084),(1134,8265123215508995563547),(1135,8633923006042299809964),(1136,216198623187427342),(1137,3210089283435748392991),(1139,8633859946850014077069),(1140,7600567523956274872380),(1141,292766964886405167),(1142,4501487493026295537711),(1143,123159598211216),(1144,8187813935),(1145,127007553347726),(1146,4611978786491785805853),(1147,1116994424628682904),(1148,120406858686539),(1149,1491007),(1150,1058458625931436205),(1151,8080642294215360282803),(1152,1116998273120780461),(1153,127558852731055),(1154,8486484158686758821927),(1155,544999333096251417),(1156,4612235521361185693788),(1157,2398355985747708993553),(1158,103366643761203),(1159,118211393175694),(1160,65289669010057027776749704),(1161,113812742193233),(1162,102816753819802),(1163,770149624295243790),(1164,1121523314097250473),(1165,66497598520821549844570252),(1166,1040455771018879146),(1167,9150639008432972570679),(1168,563012083009683516),(1169,13960339607),(1171,4464503913093844484121),(1172,1053944579131490446),(1173,1982682),(1174,797172872333721632),(1175,644062579161038879),(1178,1008892088638775327),(1179,2398355969803246813198),(1180,1058452027854921882),(1181,544999332492271641),(1182,1058466322848465038),(1183,85771571437601),(1185,128655075270710),(1186,109413219557518),(1187,1058448728581857422),(1188,508966136890007599),(1190,8670987648019868516524),(1191,4169401045560032878617),(1192,4501523521823851372599),(1193,8670987639217533354032),(1194,8929093429220057890970),(1195,119858982248502),(1196,292764215704543257),(1197,436897548205604886),(1198,1058470170803519662),(1199,1040450824424702118),(1200,103915594293390),(1201,96218677321870),(1202,73450914538247790649794758),(1203,68917073743773313178796185),(1204,79172353777679),(1205,9150449853955188408377),(1206,1058466323049865370),(1207,8043600154838469697559),(1209,544992735355404313),(1210,864792845160399020),(1211,1013423728900710542),(1212,247725470450499606),(1213,1117019716349272262),(1214,972895730905194646),(1215,1026944424931451080),(1216,1094495120404332698),(1217,563012083009585200),(1218,1089971173032910862),(1219,1058469622188712090),(1220,8412728729038447386839),(1221,1058469622188753101),(1222,7084252354570109820987),(1223,8597025012095827361942),(1225,14430126247),(1226,62871263855890825760309384),(1227,68915671633582329186009230),(1228,123158188458017),(1230,118211594494102),(1231,1116976278525190177),(1232,864790646137094288),(1233,1013428127954157718),(1234,1026944424662982860),(1235,391858252256043039),(1236,118211594543254),(1237,8153969840669130481689),(1238,4464621025927757422624),(1239,2039994),(1240,7969714099905612644497),(1241,7600923328664782061599),(1242,13960339658),(1243,810742502202245148),(1245,391843957598109727),(1246,1094477526070509718),(1247,133603213631631),(1248,1094477526070542490),(1249,869297544030929050),(1250,1058466322848489614),(1252,1058448728514699406),(1253,8486186851289478258712),(1254,3210012709596625575950),(1255,1094495120471548054),(1256,391843957598208031),(1257,1094498968963555482),(1258,129204428857517),(1261,129205167054897),(1262,4538335941879778246681),(1263,1094498968359362743),(1264,463919145969926223),(1265,127007620407462),(1266,8634067138824709456076),(1268,1040451374918820039),(1269,563012083009732682),(1270,842269349196734606),(1271,127001244287006),(1272,8634085152673194016782),(1273,2914864804417272758289),(1274,4464621029226963206169),(1275,460569009612024922585177374778),(1276,936845490254913676),(1277,1040449725517127830),(1278,35738154827808),(1279,1099011914909311159),(1280,8929151952371149709393),(1281,68917073739273562312286415),(1282,6714907602646726852633),(1283,508942496047562769),(1284,119859653337152),(1285,211686776753012750),(1286,396364601467789343),(1287,15704998011),(1288,62266763768837797346541600),(1289,16242262078),(1290,4612194984014522097711),(1291,14631223326),(1292,927841582420713487),(1293,563003285842886688),(1294,1116992773347090489),(1295,133051108515864),(1297,4464621029226963197977),(1298,12349530255),(1299,8929066401024149930046),(1300,12885418031),(1301,12885901359),(1302,2914833287466285522969),(1303,7084252347423149916192),(1304,6789122479188201341073),(1305,136355885252797),(1306,3578947591070816616470),(1307,105561438167087),(1308,15571149026),(1309,118211594543306),(1310,18943649132875699966741389012371816482),(1311,544997684231815238),(1313,1035883994690215951),(1314,65892065542198983366279192),(1315,126456320450662),(1316,1117026313419038930),(1317,136901412257846),(1319,8966135553199758074039),(1321,127001982623774),(1322,109408387129442),(1324,124801549918246),(1327,5030515483387007369400132094394520),(1329,247715023680618510),(1330,123617277192009961460531234),(1332,14497276114),(1333,8265123215509063073824),(1334,13356171447),(1335,1117015867454570701),(1336,8670996659067816632462),(1337,355810211233259542),(1338,1499199),(1339,12483256350),(1340,3210012722241076453390),(1341,824254950418817166),(1342,127008761258153),(1343,128654740144299),(1344,15704932414),(1345,68725987041342),(1346,63),(1347,122),(1348,8671010152272834715817),(1349,113813212414094),(1350,8670987648019868377263),(1351,1058466873409683661),(1352,1026942225773822109),(1353,113811198918822),(1354,136901480038553),(1355,68725584150559),(1356,1117026313418997970),(1357,14631256126),(1358,9150607476090030940190),(1359,8375664084311025746090),(1360,4169428084752130891850),(1361,133604018970807),(1365,8707921672962785788108),(1366,1094503917571113162),(1367,129207784538314),(1368,9150634522432981614804),(1369,6715119293819445829646),(1370,544988887064903712),(1371,1121521114201645228),(1372,963836847220981792),(1373,544759208448090440205664985228),(1374,833201669352587296),(1375,113813010702478),(1377,55314481242003827188949024),(1378,950316152130297935),(1379,4538444013425616412704),(1380,136901748514985),(1381,1058470171944542412),(1382,698105774689484831),(1383,972886933268275348),(1384,544757697290793403921059741836),(1385,9150449851747172352030),(1386,1008919572671488015),(1387,7084369463003828191246),(1388,113257214238735),(1389,819743103312715800),(1390,824258249557745814),(1391,74962366992199753001500882),(1393,1044962121573015718),(1394,123159933050976),(1395,7121285486749087408281),(1396,133605361385687),(1397,8412701696994047139994),(1398,8486484158688973414439),(1399,127008761258150),(1400,129207784677578),(1401,14430126169),(1402,436896997308620825),(1403,103916332564659),(1404,14630739998),(1405,9150625516330956406934),(1406,74961665925842512922214550),(1407,8523287566047618203704),(1408,833201669352685600),(1409,508960090381475872),(1410,66498963705999737239085204),(1411,127008090284182),(1412,133053592027315),(1413,1089973926376063130),(1414,1089991520709853338),(1415,1089973376687325334),(1416,1121521666105204940),(1418,1121523315976560841),(1419,127008090284215),(1420,1121521666105114777),(1421,8929215044004330766538),(1422,7489887057315329925199),(1423,8929070911221921120426),(1424,4169256924873861890073),(1426,133606435258599),(1427,1040445877025063113),(1428,130306826453197),(1429,127005942538393),(1430,1058455326389821582),(1432,1094478076094898330),(1433,1035927976699158551),(1434,129207314809039),(1436,1089973376619864118),(1437,3579060206901097914393),(1438,118211460325521),(1439,127007553347729),(1440,118761685901462),(1442,64684246648816068347559967),(1443,1121529913046376658),(1444,1121529913046393045),(1445,114363102470286),(1447,5276048058496546234393),(1449,102266796204086),(1450,136355079987377),(1452,111611974123661),(1453,68613513974664914764382374),(1454,74962366992199753001402566),(1456,7637866377304058322998),(1459,1013428126947156118),(1463,1058448728716075162),(1464,11812593815),(1465,1094503917571096746),(1466,70730204169238078947467406),(1467,136901411995702),(1468,1026938926433222798),(1474,15089733922307694649371),(1475,1026944424931295389),(1476,1058459725644292241),(1478,102816485294234),(1479,986394433816969373),(1481,133605831155925),(1482,869295894763380881),(1483,1058449279075868826),(1485,8966176092744169758924),(1486,119861331804371),(1487,109413152407694),(1491,8670987648019868508330),(1492,1058470170803527855),(1493,819754099772031030),(1496,7121294492848293650486),(1497,553996086655254608),(1498,1121529913046163637),(1499,1040428282691272873),(1501,11812593834),(1502,66498447071048940483936400),(1504,869296444452053046),(1506,355810761995763743),(1508,124801482539046),(1510,128100688822320),(1511,508942495175229454),(1514,128107534688406),(1517,118761685827751),(1519,8670987648569556943002),(1520,1058470169796755610),(1522,15503999119),(1524,896272957272678447),(1525,127008760971415),(1528,8486511180284925698087),(1532,986394433817034909),(1533,79170139185167),(1534,113259361722383),(1535,1053941280395296874),(1536,126458870587488),(1538,4169256920475211390990),(1539,62871706577752443885592712),(1540,123158188392481),(1541,136355079921832),(1542,1121530461661241528),(1543,927847080649941007),(1544,8929021365024385925136),(1545,1089970077414260850),(1546,837768498281513018),(1548,118209782366383),(1550,6899893028269067665438),(1551,129207784317098),(1552,98967590600734),(1555,1116998273120755879),(1557,864790096045736000),(1558,1117026313418776754),(1561,1094503917571063974),(1562,8486466149785069477952),(1563,1094503917638443174),(1564,102816753819818),(1565,101716571013289),(1566,121510666354899),(1567,7969898751338826875028),(1568,837765749569536142),(1569,842269349196808334),(1571,100063813263414),(1575,833266548525547670),(1576,127008761053359),(1577,66497856833787026402918545),(1578,1053962723422486682),(1584,53199082463666751791022216),(1588,8486430115490425069607),(1589,216198623187427345),(1590,1026944424327389329),(1592,4543799557155107853868603515502737),(1593,963853886832238615),(1595,544997684231815206),(1596,96768768680081),(1598,544755279439118145865691332752),(1602,990912328639144093),(1603,1094503917571219657),(1604,20771215915288153484462613428554760226),(1605,1116991675178483832),(1607,601709891897330404602477609114),(1609,1117015863091470423),(1610,1117015867252736089),(1611,684613670324084766),(1614,12483256432),(1615,963872585039691799),(1616,869298643206905886),(1617,7969961814928219381896),(1619,129208119345182),(1620,128104850071694),(1621,3800466176732373311510),(1622,8634098642579275219111),(1623,927841585306673206),(1624,66498484158208914712928410),(1625,7121262966551994310710),(1629,66196547657538609962229900),(1631,14430126223),(1632,508960090113040416),(1633,1008892086759727135),(1634,1117026313418735794),(1636,8670996655768945770638),(1637,66498041368780108440174737),(1638,55617266144289887205113992),(1642,1035941172315086919),(1644,1117019716348870822),(1645,1117019159747502185),(1648,8707921672960638042284),(1649,1008905284121591904),(1651,1035926881885814886),(1655,8412701705241055862938),(1656,8412728729038313152669),(1657,66800826302568819349110920),(1661,124806650757288),(1662,8412557571359201657000),(1663,8929151952371149840465),(1665,1053921486031511568),(1666,100066027626524),(1667,3800277003555106447374),(1668,9150620988537844391975),(1669,15704481904),(1670,8966144560948835467414),(1671,1094502817254269129),(1672,1094495120404390089),(1673,355825057190371342),(1675,128652525133840),(1676,1058466322848006215),(1677,8154420235271450837128),(1678,3800421136337515962385),(1679,8966176086146227331247),(1680,1094498966815842487),(1681,508932598966509585),(1684,36573806464468972835561497),(1687,515041091202301341315915432076),(1688,1035911484024561697),(1692,96768768680078),(1695,14630740080),(1698,65289853400915678606860424),(1699,292766964349526048),(1700,1117015867252408409),(1702,1026919682966642856),(1703,6862891410292029530143),(1704,8633945525140551712796),(1705,4464575989931483717654),(1706,129207784399023),(1707,1117021362931589240),(1709,1117021365079072888),(1711,128655343722619),(1712,85770228736025),(1713,123155772309537),(1714,1053944579600900150),(1715,15704481822),(1716,927843781712404495),(1718,16241868923),(1719,9150454359204419666040),(1720,927820694585720865),(1721,119856432111632),(1723,123155772473377),(1725,83569393803297),(1726,981886985562972214),(1727,8929093430319905046642),(1728,67706967192906584519057504),(1729,85772108308513),(1730,8966176091094701007063),(1733,981883686357368922),(1734,9150422813660022513722),(1737,1116976278793887833),(1738,1116978477548707933),(1739,927827291655610446),(1740,83572548182049),(1742,4169428079254035374094),(1744,56826155070416369027842188),(1745,9150593984536695742522),(1746,684613671666475032),(1749,8670987648569691291822),(1751,58337054090517622958440584),(1752,8966176086145354850458),(1753,8043649714780571410522),(1754,1008923972597653593),(1755,8255332464),(1756,136347697217651),(1758,136355683197048),(1762,127007485730897),(1763,1053965470590263392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d45f2888b0d3d 0x15641fd86990b66 0xfb401e81530d1a 0x1a8c1868a690d1e) (w 0x17942f381030d0a 0xbcc36f4153825a 0x2dc1dd808507f6 0x19740048013025a)) (q (w 0x5437e830b04d2 0x1a742758153001e 0x1a8c2f2839f0d0e 0x1a24081868507a2) (w 0x1a7427583670bce 0xc362f385e50d26 0x169446787d9016d 0x219c179896d08f6))) (q (q (w 0x16cc2db869f0d22 0x1974186868d07f6 0x260c34d830b04d2 0x4c00780090dfa) (w 0x1a7434b8153002a 0x1a1c34283d10d46 0x1a242758103073e 0x40e09685e50bce)) (q (w 0x4b62db85b510cd 0x1a3402683b1078e 0x40c1db83bf01ae 0x1a8c34e85e50d26) (w 0x7d4370410387a2 0xd7c344415383d6 0x8bc0d68a8085e7 0xc361e881031872)))) (q (q (q (w 0xf44081826105e5 0xbce2f385e509d6 0x1a1432e8b4f132d 0x26dc1448297031a) (w 0x19fc275830d05e6 0x40c2f385e50d2e 0x13ac185428987a2 0x7d408182610bca)) (q (w 0xa2401585e70d12 0x40a144c69d07a2 0x1a2446083d11602 0x23aa081c2890bce) (w 0xa5e015828983ea 0x179c2f284eb0205 0xbce0b189a08207 0xc3615f82bb1181))) (q (q (w 0x28f21afca4914d1 0x86c4db8339036a 0x1a6412c816f0a32 0x254431825d0d0e) (w 0x9d430580771656 0x1a54130858d04e2 0x15a408186a10d02 0x445f541b58d3a)) (q (w 0x19c0df8c6084e3 0x7ac0fe81530c72 0x1c18383050222 0x54e34e81b5001a) (w 0x7d431c804b0d05 0x54c18286fd03fa 0x19720a9c1b50d3a 0x9ca0dac58d13ea))))) (q (q (q (q (w 0x220a139cbe5030a 0x16d42e6869b13b6 0x1a7408186a1078e 0x230413986990d46) (w 0xbfc29881530206 0xf1c2e6888284eb 0xac0fa81530d46 0x1a7417f853104ea)) (q (w 0x2bea0a9c1030d42 0x66466c4367830e 0x309c616439f8a1a 0x9042be439f873e) (w 0x197405b808511ae 0xcac583868f124e 0x1c00a881312f6 0x14c4350869702de))) (q (q (w 0x9c41b3839f0d0a 0x40c17f81530d32 0x19740a680b88777 0x1a3c2cf842b086a) (w 0x143400483510a2e 0x182c1cf83bb0a2a 0x54c34c827106ce 0xbfc29882750056)) (q (w 0x53634e81030d42 0x88415a8c8f1b61 0x155466288770d22 0xd2466c816302c2) (w 0xbe43518697002a 0x53434481350d0a 0x54e08182730d06 0xebc33f811111c5)))) (q (q (q (w 0x1a3c493868d0cba 0xd8c5ea816f11e6 0x204c4bd85150656 0x145c444869b02a6) (w 0x1a8c34e86a10d2e 0x1a4c327827117ca 0x9cc34182f90bd2 0x1a2409a86850206)) (q (w 0x19fa0a9ca39029a 0x1a8421884170126 0x1a4c08181350d0a 0x155434842758bd2) (w 0xa41af83e90693 0x53434486a304ea 0x9d654283370206 0x40c35080970369))) (q (q (w 0xefc28141b58d3a 0x1e8c3464367876e 0x10c42aa8691127a 0x1a8c1b388890d36) (w 0xe7e08186a10a32 0x21c1cf81b50051 0xd220dac69d002e 0x2a140da86a307c2)) (q (w 0x1a4c0a9869904ea 0xd260a686890bd2 0xf1c5d985c71061 0x1a84218869d0d32) (w 0x134346439f8206 0x1a3c1cf83bf01ae 0x1a7454281b50692 0x1a242f486930d46)))))) (q (q (q (q (q (w 0x9d40a98699029a 0x1a8c542839e81af 0x132a0dac5e90d26 0x109c1f4842b0916) (w 0xd9c0da802906be 0x9d406b800d0022 0x1a4c34e810302a6 0x35e0a686890bd2)) (q (w 0x1a3434885b70969 0xa41af8b7907d2 0xd9c28a8a85073e 0x240018007000a) (w 0x17a4351869301ae 0x1a5c34e814d0d12 0x66c29640d78206 0xfa451d414d86d2))) (q (q (w 0x26d41db839f0052 0xf1c2db812d0d22 0x1a3445b869b09da 0x10ac5d9412d81ae) (w 0x1a4440a848315d2 0x16342cf41538b6e 0x1a5c574842b0ff2 0x54c1bb81030d42)) (q (w 0x1a6428c85b70d22 0xe7c01481030d42 0x4b41df80d709da 0x22dc34d412d878e) (w 0x262c4d2412d825a 0xcec01483e90fa2 0x1a5c19b89650d1a 0x28fc06b84ed0d32)))) (q (q (q (w 0x1a6c34884ed0d32 0x1a4c1e385b50b6e 0x138c08186a1025a 0x341206bc6a301ae) (w 0x2a1406b4103826a 0x134435140d78d3a 0x14c206bc0d70d3e 0x1b0206bc0d70206)) (q (w 0x2de2081c6c71112 0x2004278412d8022 0x6b44a3889703ca 0x66e2f387c082a7) (w 0x1c0433789270f3d 0x7961378778836b 0x195c3618a850371 0x23440c284390ece))) (q (q (w 0xaec05e84f1035a 0x15c4f94275835a 0x23443b386c3150a 0x184c15d8c11017a) (w 0x6b417f8a891afe 0x1d021a4cd5509e2 0x33243b343678612 0xf42dd85bd06d3)) (q (w 0x15c50583c714e6 0x1c340448a850f56 0xe7e37786c3026a 0x282c01e804906d1) (w 0xda63d585bb0b7a 0x2c2c0cf82830f89 0x1b0c09a81490cae 0xda40438a308777))))) (q (q (q (q (w 0xeec18e820f078e 0x2a141cf867900ae 0x58c58486c30dde 0x88c119822f02ce) (w 0x5244204369826a 0x2d54289439f8cf2 0x2c405d80130022 0x37433c43bb8032)) (q (w 0x83c60f84f10776 0x1b0c38685e70636 0x8cc117816702c6 0xad405e81350446) (w 0x16f4066869f0b76 0xe7a18dc369150e 0x15c18d831d01ba 0x2a1c2de80cd0d3e))) (q (q (w 0x88c1178369017a 0x1bbc54286c31612 0x100218dc1350e1a 0x18d43b34115822a) (w 0x424024877b010e 0x195c02b810b0c2a 0x1bbc54287ab022a 0x1d9a1b4c1350e1a)) (q (w 0x1243bd80870a22 0x42c30a8109019a 0x1c3454280570ba2 0x1bbc1b4869f026a) (w 0x110404243698636 0x1dec04380b90162 0x15c5428985021a 0x195c0118c61007a)))) (q (q (q (w 0xc3c189819f0506 0xb646bf82d7062a 0x174415c82bd0f8a 0x4d43778369017a) (w 0x7c2187c6c30636 0x19e409a870d150a 0x7c602b830f0d86 0x176c49e82c11595)) (q (w 0x24ac54283c70b76 0x1d9c01f8657007a 0x1bbc0f886c30092 0x2cd43b340f381e6) (w 0x133c1db87c51606 0x1d0433c81370b76 0x1f320f8ca8701e6 0x7d409b8d470b9e))) (q (q (w 0x1f1437780f30e82 0x24ac33c81f1150e 0x7c612d83c6826f 0x15c377844f0f89) (w 0x2022160c0f30e82 0xb0413b87cb026e 0x4de07987410cf2 0x9de07988330e81)) (q (w 0xb062288447051d 0xc3e24e80f50d3d 0x33fa165c2cb1291 0x1bbc16583b7166a) (w 0x1f3402b80f30e82 0x16f42dd82770f8a 0x173418442cb950e 0x13841db89490627))))))) (q (q (q (q (q (q (w 0x1bbc54282cb0296 0xb0402b80f30e82 0x1f143e687ab026e 0x1f141878a8704ee) (w 0x2a1c2de80570f9a 0x9de07987410dde 0x9dc3ce83bf01e1 0x1bbc079874103ea)) (q (w 0x15c41e879c81e3 0xbc2160c48304ee 0x20441fe8acf04c2 0xec431183350582) (w 0x1eac4e285db127a 0x7d409b82770f3a 0xde437780f30e82 0x3c43b385bb0b7a))) (q (q (w 0x3c60788767009a 0xf1a160c0ed0175 0x2aa078ca8501e2 0x1dd424040ab827a) (w 0x1f12187c36f0597 0x173c6a340f181e2 0x1c0a18ac1f3099e 0x10ac2418b1b012e)) (q (w 0x254c27884ab1162 0x1f141eb88ef06f2 0x9dc02b879d076e 0x3cc3a081f3026e) (w 0x11cc37780f10cae 0xf1c18a87cc826f 0x15c0788657150a 0x3cc3a082770f3a)))) (q (q (q (w 0x2cd450040f38dde 0x3c413b879d01e6 0x2a14047813708e6 0x2c40f40f18d86) (w 0x3c423980f38022 0x7ce5428628826f 0x3c410082051825 0x2a143c6818884ef)) (q (w 0x626135805701e2 0x16ec6b6861301e1 0xc246084315950e 0x15c0788a8500a6) (w 0xc6e15f831503d6 0x70c0b182d70421 0x304c101836686d3 0x15c0788a8506d2))) (q (q (w 0xc6c0e182bf03d6 0x14ac2b1431b862a 0x2a1413b8b1f0cae 0x2e5c05e831500ae) (w 0x16ec0d6831b0d86 0x19aa1b3ca8701e2 0x15c20683670432 0x6b436182b7017a)) (q (w 0x3c42dd831b172e 0x2f40f94367950e 0x16ec18d8b970d86 0x2da1cfca8701e2) (w 0x202c33c87cb089a 0x10e40b780070b4e 0x16ec07886571822 0xea21d8c13703d6))))) (q (q (q (q (w 0x1c321d4c379069a 0x86461c82330762 0x1d9c1cf865704ee 0x1b0c1b3877b0752) (w 0x6b418d82b70426 0x2a1c2de85bb01e2 0x8665438d6d062a 0x2d5213bca850215)) (q (w 0x62c28943158b52 0x61421c418b832a 0x37e10c80de8637 0xd5a1b3c2191011) (w 0x1c3202bc057150a 0x1d0416180570312 0x1f2c39487cd01be 0x1f2a02bc7c506ce))) (q (q (w 0x1e7438685e50312 0xd243a087cd0432 0x2a7a06fc05701e2 0x2d6c46c41898386) (w 0x6b409b80df0306 0x9d407880571aaa 0x15c1a48d550e82 0x35b202bc47301e2)) (q (w 0x13c407885bb1aaa 0xada02bca8700ae 0x60c0f1861d0312 0x8041b6817481bf) (w 0x1ce40c88cfd0a6e 0x1cc40f1881f007a 0x6b439f81831526 0x60c40f8a25026a)))) (q (q (q (w 0x3c4324889081e3 0x25cc3a140f1835a 0x199c3998517156e 0x306462085130a2a) (w 0x984009800b012a 0x60c09a88910c3a 0x14cc389413781e2 0x1b6409a80f100ae)) (q (w 0x71c45540f1826a 0x31440ca8d4d1856 0x1ce461b84ed0436 0x3c409b8183026a) (w 0x2f92078c1350db2 0x60c49480f109e6 0x4de09a86d901e2 0x33f44c7817d16e1))) (q (q (w 0x60c39c8137034e 0x1b6407884f310d2 0x4c4484137826a 0x3c4279824f026e) (w 0x247209bc1350db2 0x1b6409b80f109e6 0x26f41294137826a 0x60c09b80f10016)) (q (w 0x22ea0bac1350db2 0x8440ca819114da 0x5d40f388bd0376 0x5d609a86d90306) (w 0x814615821b1501 0x3c436c81070402 0x5540ba8137026a 0x3c609a86d902ea)))))) (q (q (q (q (q (w 0x1fea083c1d10361 0x155433e41379b4a 0x22dc33e41758cda 0x2a1a0bec675150a) (w 0x4dc02b41898c12 0x2a140ba41378cf6 0x10ac09b8d8502eb 0x19dc22286730ce2)) (q (w 0x6ee2688056826f 0x6ec5ae841b15bd 0x10f422184450ce2 0x14c209bc67d026e) (w 0x4de09b81bb8bd2 0x19f40dd88b70ce9 0x287c1e34137826e 0x21cc53a8662838f))) (q (q (w 0x93e0e583c68433 0x9f2129c3ef14d1 0xf1a13aca1f15d2 0x86609b82750432) (w 0x226213acc3300ad 0xf1a161c485090e 0x35ec337434995b6 0x127c58881a086af)) (q (w 0x227c02b43678942 0x4442cb8a5e873f 0x158433243b1826a 0x8d633e823517f2) (w 0x164c2ca83e90779 0xd5c33385e7046a 0x12d459e8668846b 0x34442bf821d0396)))) (q (q (q (w 0xeee09a8adb07d2 0x89e11384b50cd1 0x8541dec55114d1 0x2a4411380570cca) (w 0xf4633786630ce2 0x33415c82130779 0x242433a822707a2 0xeec02b8a1f0b0a)) (q (w 0x19dc337867d15b6 0x2a4424181350cf6 0x4441a442278ce2 0xd5c3338a1f026a) (w 0xfa4642824e8693 0x4d456d82270692 0xd5c3338111046a 0x89e1ab86670bce))) (q (q (w 0x1ba1a4cc8510c9 0x29a41a487d907c2 0x71c33883e90afe 0xec4105831d032e) (w 0x4d456d82270bce 0xd5c33381110cbe 0x93a0e3c2350cde 0x4d456d81c705b6)) (q (w 0x12f41ab86670222 0x1bea0e3c66f1b06 0x1e7a113c63f0082 0x8d636286590246) (w 0x1e5c3268d1d0eb9 0x6d2127c84d0dc6 0xfc3e941b597e2 0x8621a4cbf10c9a))))) (q (q (q (q (w 0xec61d583578112 0x1f243dd81f71a0d 0x160402b43bb807e 0xf462728056877b) (w 0x25fa1ebc4c30f2d 0x31ca1f6c02d1a1e 0x1046ce435786ae 0x100630a802887f7)) (q (w 0x19444f83d10a71 0xad43e084ef0b22 0xdb43dc819f035a 0xf461a68051076a) (w 0x1eb41e8812d1525 0x24f4069412d80a2 0xf1a1e8c34d00a2 0x4b41e88a851aae))) (q (q (w 0x4642f4879e825b 0x13321e8c6a1071a 0x14ac11f441b8126 0x4b43be80bd081a) (w 0x1444b1412d91a2 0x322c0288960847f 0x103611f8b8d0576 0x322c16e83d10259)) (q (w 0xf465dd823f0386 0x46c3a182070cb1 0x1c058867b133e 0x8cc09681110022) (w 0x2eec11f8c8b045e 0x10341e882b71526 0x1964090812c847f 0x8fc45982010e86)))) (q (q (q (w 0x4b6362840d1776 0x78c00689470379 0x21cc15f83c7125a 0x8fe4e082bb0e1e) (w 0xb7c32c85211915 0x1d0c11f838d0242 0x8fe36282bb171a 0x8fc44b85d31add)) (q (w 0x8fe15d8b8d0f5a 0x4d42988181144d 0x12c4858658871b 0x15b43628531071a) (w 0x2c2409a81810e86 0xaf415d823f057e 0x2af21c6c1ad047f 0x3c446c85310242))) (q (q (w 0xf4636281d1026a 0x1c3c17d8dbd078d 0x484085440d9866 0xf4420644358e86) (w 0x1b14079861303d6 0x13c46aa43d18cb2 0x225c0dc8742881b 0x1c3c17d840d043a)) (q (w 0x184c3b480bd0f5a 0x4b432c86c5071a 0x18c45d441b9835a 0x6e441b84f10f8e) (w 0x3c362865907a2 0xac430981df0096 0x6b40968769071a 0xda444b84348373)))))))) (q (q (q (q (q (q (q (w 0x1eb401e86c51776 0x6e415b838d017a 0x2a140258659035a 0x14c409a870e8373) (w 0x153c02b41df90e6 0x4842f4874285f7 0xda632c86c5046a 0x6e40ef83e11425)) (q (w 0x77c17d87c0871b 0xe1438742fb8372 0xdbc2b980870126 0xda41c6877d05f6) (w 0x77c01e804b0cb2 0x89217dc7690d8a 0x14417d81b903be 0x77e2f284ea8373))) (q (q (w 0x2ea112caf9078d 0xbee0a6852d0332 0x16921b4c82d0e61 0x61c61a436f879e) (w 0x1bdc0438159137a 0x10ac5068411082a 0xfa4636802909c2 0xe3608883dd07ce)) (q (w 0xf4c1d0851f024d 0x11ec1b683b718da 0xdbc2708c6d07ce 0x940c741278992) (w 0x63e26b849b12fe 0x49c228838d1315 0xdbc1b4818f07ea 0x16dc39e850f0992)))) (q (q (q (w 0x1fa4389886b0b6a 0xa2c08881170772 0x13ac06b8113050a 0xaac14b412783be) (w 0x14c41e38a77029e 0x1ab416886c1050a 0x49e06b81270d8e 0x53e33a85b50cf9)) (q (w 0x63e3b585b50ec5 0x16d43d941df94e6 0x63c19d8cd50517 0xaae2ac8604852f) (w 0xda632881210e75 0x3ea1b7cbfd0749 0x70c568408b8116 0x47431b41c5838a))) (q (q (w 0x48432f438d8c76 0x1db2099c38d0266 0x335451f42918522 0xa442db877f0f9e) (w 0xb7467d42918c0a 0xf464558056871b 0x196a206c5b70ed5 0x325c36244119306)) (q (w 0xfa61f48056886b 0x15a10dc21b00ad 0x163c02b421d843a 0x110e2be8056886f) (w 0x15a239c57b00ad 0x13b402b44858afe 0x129e2b484f2890f 0x88a256c57900ad))))) (q (q (q (q (w 0x15a41f742238ad2 0xf961f2805687df 0xfc21f3c3e700ad 0x15dc02b43f18ad2) (w 0x87e10f8056895f 0x15a265c58b00ad 0x15a427844e59302 0x13c64ef805689db)) (q (w 0x15a279c9d300ad 0x26f402b45039532 0x143e56f80568a1b 0x15a288c7f100ad) (w 0x1f4402b451f9692 0x14e65ae80568a43 0x5ca29dcb9300ad 0x15a419341738ad2))) (q (q (w 0x153e46a8056864f 0x15a2a8c569161d 0x2ed402b4563955a 0x15c62b489548adb) (w 0x15a2b9cb9b00ad 0x30b402b4575990e 0x15e666280568aef 0x15a2bdcb2500ad)) (q (w 0x154c02b457d95d2 0x1de03b80568aa7 0x15a2bfc9ff00ad 0x216c02b4581906e) (w 0x162e68f80568b0b 0x15a2c6c9cf00ad 0x343402b458f9a22 0x165669080568b27)))) (q (q (q (w 0x15a0fdc1fb00ad 0x15a4136446f88de 0x165e5b9805684db 0x35b22d0c5690b81) (w 0x361402b45a78ad2 0x171e6d880568b83 0x15a016c02d00ad 0x12a402b45cd902a)) (q (w 0x6860d080568953 0x15a147c569051d 0x15a458f45d39382 0x187661b80568c17) (w 0x15a311cb3100ad 0xe1402b415982b2 0x18c62b48b0a870b 0x16f231bc5691425))) (q (q (w 0x15a42dd45bd8ad2 0x18e643e80568b77 0x15a324c569143d 0x2a8c02b464f937e) (w 0x195e5a380568ca3 0x2ce2335c5691619 0x15a404746718ad2 0xd161a28056811f)) (q (w 0x15a339c7f300ad 0x166c02b46799002 0x132626480568b37 0x15a1fac3f500ad) (w 0xd7c02b45d78bae 0x19ee527805686bf 0x15a17bc2f700ad 0x15a412943e187c2)))))) (q (q (q (q (q (w 0xd9e1b3805684a7 0x15a1f6c3ed00ad 0x12b415b4057824e 0x15a66c987a0824f) (w 0xaa340c3e918a9 0x34c07c4683950a 0x1a3601e89128d13 0x1a3e34d81190d7d)) (q (w 0x21fa34ac4d10e21 0x16bc38046978856 0x1a7e54286948d33 0x7ba361c5e90ded) (w 0x1c42338c6f50ce2 0xa6c1e346d98b66 0x47c35446d98db2 0x2ecc2be88928dbf))) (q (q (w 0x1f6424184c5076e 0x255c38885b30e0a 0x1b8e23184ce8dc3 0x1c0437085e70dee) (w 0x120c1db870510f6 0xedc37146ef92ae 0x1b845bb84c50906 0xa46ce87068dc3)) (q (w 0x18fc2d9858f0a22 0xd6438587111286 0x1c044bf83d306c6 0x1bbc37d8a190dc2) (w 0x1aa21e9c70512ae 0x1aa2370c7010246 0x1a142f487010232 0xcbc20380b48dc7)))) (q (q (q (w 0x1bdc08b86a8816b 0x1382203c6850dc6 0x1bea160c4510582 0x10ac38589230b96) (w 0x44414d80bb0162 0x1b8e38081eb0e22 0x32cc377c4630ded 0xb04371870d80fa)) (q (w 0x1c14034806f0066 0x1bba371c4070222 0x101c08880eb063a 0xc740728cee8e53) (w 0x15541fb86f70dfe 0x2ec1b0833508c6 0x44414d87050e52 0x18420383930e22))) (q (q (w 0x11446a28c6c86c3 0x444382839306c2 0x136c6a24361880e 0xb8465943f798da) (w 0x2ec3ec805d0dde 0x1c3420381110e0a 0x1b8c1b0806707ee 0xd8620381110e0a)) (q (w 0x1bfc1ee846d0e11 0x149c2e684290a72 0xd8c1ea8ab10db2 0x3c005819d0172) (w 0x1c043888705001a 0xc742038bb10df6 0x3bc08884630dee 0x118c37b831d0bce))))) (q (q (q (q (w 0xd8402d807f103a 0x1c14088840707ee 0x3be00580b080b7 0x16e1b0811100b6) (w 0x3be1b0811101dd 0x1bfa1eac00b06c1 0x1c44088829b0aaa 0xfdc56285f287ef)) (q (w 0x11445aa85130e0e 0x32cc37b84630bca 0x11b6014842b0e0a 0x1c401982c10e51) (w 0x16c20381110e0a 0xbac37a405b81de 0x11b41fb80cd0583 0x1f465986f70e22))) (q (q (w 0x1bdc2318447080e 0x34007805b1966 0x13437d83d50172 0x4441b080ef00fa) (w 0x18c07e405b880e 0xa341498cb31762 0x29c20381110e0a 0x8dc5d54063815a)) (q (w 0x240403880fd0322 0x1c142f28c6d094a 0x118c19784070222 0x29e37b805b015a) (w 0x118a077cb53078d 0x1c14053836188a2 0xcc1b040a78dee 0x101c38286f7014e)))) (q (q (q (w 0x2f040188062814f 0x18e02d8407014e 0x1fc0768c6d09c1 0x2eac48a86f4814f) (w 0x2c037819105d6 0x2f0437b87110222 0xc463684e101ce 0x1c1420380a70166)) (q (w 0x28642ac40e78222 0x144c01486d50e0e 0x4c008809716e2 0xedc03083cf0df6) (w 0xcac25182fb09c2 0x179405380b301ce 0xc45e086f708c6 0x16c20381110e0a))) (q (q (w 0x2c033406180c6 0x8dc5d5819101cf 0x1794251890101fa 0xbfc23184070222) (w 0xbee02d80a500c2 0x4441468cb301cd 0x1a4636846281cf 0x39c37b82fb0016)) (q (w 0x18402d81110e0a 0xa640c8807081cf 0xbfc23185e518da 0x704030805b0e0a) (w 0x44407380b300fe 0x3ba17dc40700c6 0x12d21b0c1110536 0xd8406689391286))))))) (q (q (q (q (q (q (w 0x1c4414d85550dfe 0x31b4380805b1782 0x32cc038881d0df6 0x1840e082fb0dee) (w 0x39c059807f0e0a 0x6420380630222 0x18611b829880b7 0x2e1c019805f12cd)) (q (w 0x17a4370405f804a 0x16c201805b0c7e 0x114405380b280b7 0x47436140638066) (w 0x29e02d86630d52 0x198c05386df0e01 0xddc2e6405b80b6 0xa6c0a38530814f))) (q (q (w 0xf1a0a3c69501cf 0xb04388423781ce 0x255a14dc5e90dee 0xb4c37f42c1893a) (w 0x159217dc5b716c2 0xf0c02d83c70626 0x39c2f486f703fa 0xb4a0fec70b0e22)) (q (w 0xb0411b431386ee 0xf0e2438d5486c3 0x7f437d82fb0e21 0x39c1e3829b06c2) (w 0x115c2b9808c81cf 0x31b419a84e10856 0xfa41f386fb0052 0x32141bb8b6107ba)))) (q (q (q (w 0x16dc4a186ff05a6 0x18fc0a282370582 0x51c14d871101ce 0x2f4162408d8e0a) (w 0x51e303802881cf 0x2ea0fec2f9078d 0x257a11bc86f0032 0x360c35b429b86b6)) (q (w 0x1a4408c87808583 0x1024120808485f7 0xfa4222850286b7 0x178c34243618a76) (w 0x10ac1f4805b190a 0x153c29083610e02 0x10ac1b0869887ab 0xfde241805b0afa))) (q (q (w 0xd84201c4050df5 0xf542be834d0856 0x28d21eac05b07ee 0x1aa402d83f7950a) (w 0x6ec02d8108880b 0x10a404384050e02 0xf541bb84ef06a2 0x1aa423e80bd0b9a)) (q (w 0x23ec51a41bb87d2 0x16c043847d017a 0x269438083e90d52 0xf562be87050376) (w 0x207c36a8a191a25 0x26a419b86fb13ca 0x1aa40dd83d50852 0x264c1f085cd06da))))) (q (q (q (q (w 0xbd407741bb87d2 0x6ee0dd80ef8dea 0x16c38289890d31 0x15f40dd84830856) (w 0x3dc11982228377 0x16c20142b98572 0x7c05843d59126 0x23044c68744803f)) (q (w 0x10162db8a868807 0x5ac0b48165113a 0x32c16244078f0a 0x102624e8c84858b) (w 0x1d7c2bd81af19cd 0x1eb401587a91596 0x183438285e50a8a 0x16d42a9857f0f4e))) (q (q (w 0x22745438857048a 0xcc427f84f9080e 0x5ac0b284fd09f6 0x1aea0d7ca8502d2) (w 0xefc67385590092 0x1d7c2bd860d0056 0x91456585530a8a 0xcc427f84f910ae)) (q (w 0x5ac0b284fd09f6 0x6bc3ca8a8502d2 0x16dc3d841658f52 0x1ec20b2c1650f0a) (w 0x2a1c0b287a70b6a 0x5a612d8a8682cb 0xcd20b5c5e5025d 0x2a2c25389e307ce)))) (q (q (q (w 0x2c28a893d1246 0x52c27041af82ca 0x18dc1f34245879e 0x2a1449188810663) (w 0x5940058013127a 0x115e5428636880f 0x118e009800b127a 0x25a2236ca0f078d)) (q (w 0x1046086803f0822 0x196a252cd67078d 0x1f9c3de43bb8776 0x104438486530f66) (w 0x302401581cd094a 0x12bc4cb8c0c8823 0xf1c0328a0f0b46 0xcd440e85e70822))) (q (q (w 0x21c542846307ce 0x2a2c203893d0022 0x2c0098923076e 0x1f3a208c16502d2) (w 0x10442f544639b6a 0x230438944a5880e 0x1f6c3cc44038806 0x40401544f98f82)) (q (w 0x406542810d007e 0x4fc07c81bf0071 0x4046ca888505b6 0x1b1432c879f099e) (w 0x7ac4c18d488203 0x43401f802b16e2 0x1adc326808708c6 0x40420a8a850862)))))) (q (q (q (q (q (w 0xa41ee808709f2 0x101c49e8011013a 0x11e449183b71516 0x2c00983b508ea) (w 0x406252841102d2 0x2214573889714fd 0x1f4052846d02ca 0x4040888d77177a)) (q (w 0x101c04e8a85094a 0xed423a84791516 0x5a40058013127a 0x294198881c814b) (w 0x4c491893d150a 0x440d781650016 0xf1435b40a58026 0x1afc31d86c10206))) (q (q (w 0x40e1dd87108203 0x31aa0d7c1711375 0x35cc079802b15da 0x4c00882750c3e) (w 0x73416a802a8663 0x44542833103d6 0xdfc11283c70bd2 0x4c00583b5065e)) (q (w 0x5a405283f107d6 0xf6c49142d5950a 0xfac197832b05aa 0x20f449142d5814a) (w 0x1ad454186c68663 0x1f6c3c043bb8d6e 0x30041e343c58f1e 0x1e042aa87a0880f)))) (q (q (q (w 0x2a0c23184148823 0x10440148087078a 0x12240928330878b 0x10463c587c90e7e) (w 0x98405d813d14d5 0x1d1409286fd05e2 0x2c00280111506 0x3224267413d8bce)) (q (w 0x10bc18582670612 0x134c39a84150dfa 0x1b343c186ff0f22 0x2a14208813d0e96) (w 0x248c1db8011010e 0xf1420385e70016 0xed41bf82750776 0x4401483dd150a))) (q (q (w 0xcbc1f8800b0026 0x30f412283eb07fa 0x27405282d5173a 0xf94365409d82d2) (w 0x348a052c165013a 0x1ad4325878b120a 0x91604b809c827b 0x4f408184890661)) (q (w 0xac25e8a170692 0x4413a80a5150a 0x2740b48245083e 0x40e5428a9a814b) (w 0x2a1a052c0a501e6 0x296052813d8b7a 0x916355811f0cc9 0x107c052800b1279))))) (q (q (q (q (w 0x115c1f440a5813a 0xf1a16ac09d014a 0x2a1405282d50c12 0x164450183b2814b) (w 0x29404e841f0016 0x23c1f242d582ca 0x2c49e83b31102 0x27420f8a8505aa)) (q (w 0x30f2047c165014a 0xdcc1f5409d88ea 0x125435640a5865e 0xbc6047842085ab) (w 0xb2184c85d0e55 0x169c1e3433187de 0xcbc250833086ff 0xf162fa87008777))) (q (q (w 0xcd21f8c5a3141d 0x5943fc433582ca 0x10460b28880880f 0x204a20ac1651349) (w 0x59440d441f82ca 0x11460b28450885f 0x5b2236c1650a1d 0x594588416d82ca)) (q (w 0x12960b287d8892b 0x2c62269c1651521 0x59429c44f982ca 0x5ce0b2817289f7) (w 0x205a27ec16516f1 0x59442144ff82ca 0x14860b288968a1f 0x31b229cc1650ae5)))) (q (q (q (w 0x59443d454582ca 0x15560b28cfc8aa7 0x18ca1bec16506f9 0x5942c9456582ca) (w 0x15fe0b285c08ae7 0x20322c9c16515d5 0x59445c45c182ca 0x12a60b284a88bc7)) (q (w 0x25fa0d0c1650341 0x59467845f382ca 0x18360b28b868beb 0x212a180c1650601) (w 0x594154463382ca 0xee0b2803a8553 0x207231bc1651a99 0x594365464b82ca))) (q (q (w 0x18d60b286348c9b 0x29c2348c1650de5 0x594437469582ca 0x1ad60b288c88d33) (w 0xa9a35dc1651991 0x5940a942a782ca 0xbde0b282f682a7 0xd9a1f6c16507d9)) (q (w 0x59405a436782ca 0x17e0b2805e816b 0x8da031c16500c5 0x5944c4423782ca) (w 0xbd46e383c682cb 0x2fc38e46c38e3a 0x21cc0bc83c6817f 0xada365c1350e02))))))))) (q (q (q (q (q (q (q (q (w 0x20bc6aa8679153a 0x74436389830d7e 0x308435582d70d82 0x80c10381ff100e) (w 0x1b362f386b703d6 0x77236ac1311091 0x1b660b3827f0aca 0xc9419089eb0ead)) (q (w 0x1d2404985f08dbf 0x20d404787028be3 0x1b8e2da87568dc3 0x180a24ac4950dc1) (w 0x17c435746ef807a 0xc942df89508be3 0xc841e446f38646 0x2bbc19a43c98646))) (q (q (w 0x1c0e1f4835e8dfb 0xc8e191831f0a95 0x1c521e4c5c50791 0xc7c3f1454b8de6) (w 0x1d52379c74f064a 0x24344054705947e 0x4942f2874c8e1b 0x27aa394c72f0d5e)) (q (w 0x1d5c3a983250642 0xbe426887568e67 0x1d062d987568e73 0x1d1a39cc7390db5) (w 0x2f8435d819f0bf6 0x33407a868a8bf7 0x1d4c0fa82f90bf6 0x1ca45f284870eae)))) (q (q (q (w 0x1d4424386af0e5e 0x1d2c39c86db0e66 0x1b6c37987570b6e 0xc9418f8a3e8bf7) (w 0x2f3430e468b8ea6 0x1534386875302de 0x1d4c0fa819f07a2 0x1b6c3a8868b0e9e)) (q (w 0x1bc322454d857e 0x6542b383b700aa 0x187466c8517029a 0x74c0ea816f007a) (w 0x1d4c0fa82f90a9a 0x1d54345874f090e 0xc1408887510db6 0x9ac3a981f505f2))) (q (q (w 0x9ac18586db0eaa 0x7d417c85fb0eaa 0x1b6c39987530e5e 0x7f436d40558e72) (w 0x1d4202ac055032b 0xfa451d41d393d6 0x1d2c182c37905f3 0x16d42d985b70ea2)) (q (w 0x1d320fec75703fa 0x1d54191854d8bd2 0x1b6c0fe87490bce 0xc7c3eb41fd80aa) (w 0x1d1c2a683238642 0x15602a875303fa 0x1d5a0fec7d70e99 0x1c540ca854d8b72))))) (q (q (q (q (w 0x121c6d5405580aa 0x159e22286e0832b 0x121c370853b0d21 0x2a143db87568bf7) (w 0x3cc5a046458e2a 0x1642322c0550c8a 0x1914207834d0afa 0x1441a6842e8b23)) (q (w 0x164402a84ef0a76 0x14ee02884fc885f 0x1d2a2c8c05501e6 0x164438a83c90752) (w 0x17c43578055085e 0x16f41bc8ba88793 0x2a1402a83c70b76 0xf261e484ed0a96))) (q (q (w 0xc9418f85e50e09 0x7f4217c74f0ea6 0x1d1c3a98321063e 0x153438a41fd8792) (w 0x1d4202ac0550786 0x7f43a080550dc6 0x15443983c680ab 0x2f4132875680ab)) (q (w 0xef423e87150426 0x121c09a872f09e2 0xcd20fec0550df2 0x9d457786510a92) (w 0x15437c8487030e 0x7f60fe83e704cb 0x7f60fe849904c9 0x1d4c0fe86df0ea1)))) (q (q (q (w 0x98c24381d283fb 0x7f43a985e50eae 0x15437c83250642 0xc8c0ac41d3885e) (w 0x74c3a680550df2 0xc8c0f8874683fb 0x1be40fe871505ea 0x1d4c0e9874d00aa)) (q (w 0x7c62db8a2a83a7 0x1d5c0e984050e95 0x7f609a886a83a7 0x74c3a080550df2) (w 0x74e564816c80ab 0xfac23642658db2 0x13ec5ed832b05eb 0x9d424385e5104a))) (q (q (w 0x58400a8cd8863f 0xf44190c4870aba 0x1794243831f0716 0x17944f4846c8647) (w 0xd3c5554325863e 0xc7c2438325065e 0x14fc1978562863f 0xc7e1928323063e)) (q (w 0x11602280c90215 0x832064c38d0951 0x892191c9f90386 0x144c27784c90c06) (w 0x193c038808d16aa 0x34001800f0af2 0x334158803d0e42 0x58c0b082e51a5e)))))) (q (q (q (q (q (w 0xcc51481d10646 0x4de0a28137088a 0x4dc568888d13f1 0xcc19781d1028a) (w 0x6ac13285ea826f 0x26ca112c13503c2 0x137426d8af900de 0x97c2138975000e)) (q (w 0x67c10f825b0136 0x16f432880770c9e 0x7840d6802b0356 0x34fa158c1350a62) (w 0xc7c12d81590522 0x16f433d84e303c2 0x6ac13282250562 0x157c504422583c2))) (q (q (w 0x14340158d73010e 0x27240c8819700ce 0x5b4327807702f6 0x39416e82df15f2) (w 0x784112858101b6 0x4d429880cd0b7a 0x232a072c1fd01b7 0x60446541978306)) (q (w 0x42a0fec5a70b76 0x261c18980bd1ac2 0x16f42ef85690936 0x16cc36385a70b76) (w 0x13a43d042258c92 0x16cc36382250bca 0x127427042258c92 0x4340888d610523)))) (q (q (q (w 0xcd429189e30ad2 0xac3248049044a 0x21c07980970a26 0xf8c00886c70e22) (w 0x29a41a88b17160e 0x16ec2d385bd0bbe 0x16cc21586e10ed6 0x1b1c4d58648844b)) (q (w 0x261c04b847f0f42 0x16f41f1833506ee 0x1084158c5b30b76 0x16f400985c10ed6) (w 0x16ec6db842b0b66 0x17a408f87a08647 0x12446187451416 0x1c4404b86c70c92))) (q (q (w 0x1dac0438db70b66 0x16f419183291596 0x16ec2768d550056 0x16cc11285df0b4e) (w 0xc9621584248647 0xd1c19a891717bd 0x10ac3638049084e 0xac0b8832507c6)) (q (w 0x169c2dd84ed1aaa 0x1c4411287bb0bbe 0x1daa192c5bd0b66 0x10ac19183251682) (w 0x641d743238b66 0x45433e81110cb6 0x42e35180dd0216 0x16cc21585df065e))))) (q (q (q (q (w 0x55c3b58049118a 0x355401585b30b7a 0x169c2dd822509da 0xcdc68941158bbe) (w 0x4541b684790846 0x12406680bd0856 0x355401581570ed6 0x177c2dd822509da)) (q (w 0x16cc2de85a70d8e 0x55c3b5804910ea 0xac19180bd0d8e 0x16ec2de85df1aaa) (w 0x1c4411284ed0b4e 0xa1c2b441158b66 0x261c47e816d03a6 0x29b419a891506ee))) (q (q (w 0x2294534842707c6 0x169c2d985bb0136 0x74e2de842b022a 0x1b1c08b81fd01d1) (w 0x3a605e80db0d46 0x96c3a2876b03a6 0x169c2ef8115026a 0x177c07441158b66)) (q (w 0x1dac09a87450b4e 0x1592074c5b304b6 0x28dc6a341d38356 0x74c09a8745061a) (w 0x16cc130809b04ba 0x7f62d380e90b76 0x74c0fe817b0c65 0x16f4130809b04ba)))) (q (q (q (w 0x36da0bdc5a70b76 0x5ec09a8745089e 0x1514270417b8b66 0x102424e83e303a7) (w 0x19f432d87a1088e 0x26408e8121024a 0x169c2de817b0222 0x1b1c2d981350e8a)) (q (w 0x70c10840998b66 0x10e441381e31876 0x6b45cb809b0302 0x4d407480990056) (w 0x2662d385bb0bbe 0x3a604c86310b4d 0x1e846b18cc11b6d 0xddc08a8a69082a))) (q (q (w 0x16ec2de83790ed6 0x3a406684790b66 0x1d12074c5bd0b4e 0x16cc2ef8571126e) (w 0x28a0bdc6490b4e 0x1b1c024817b017a 0x1dac04380f30056 0xd1c19689c5084e)) (q (w 0x29a420783e3066a 0x16ec2d980990bbe 0x1b1a051c5bd0b4e 0x2f406686a301ba) (w 0x5ee2d385b30b7a 0x28c20386490c62 0x169c2d980990e22 0x7f66b18cc08147))))))) (q (q (q (q (q (q (w 0x2c1c46342258f42 0x5ec33e8447012e 0x11fc59a876b044a 0x9441ca8db70626) (w 0x16cc04c8711022a 0x169c07485bb0a8e 0x16ba051c0a30b7a 0x28b43b540e9823e)) (q (w 0x12742078d61076a 0x45407487a1082a 0x120c2ef81ad0056 0xcb4324834708fe) (w 0x16f424083e3066a 0x1c4405185bb0b4e 0x3a62d986c70132 0xcb453483e30669))) (q (q (w 0x3a40bd867d080e 0x16cc2de80990e22 0x19246b08a7281d3 0x6b40158087012e) (w 0x28c2dd85a70bbe 0x12408585b30d8e 0x6b401580990e22 0x28c2dd85a70bbe)) (q (w 0x16cc36380e9065e 0x243c3b580bd019a 0x16cc2d385bd081e 0x150a085c5bd08fe) (w 0x36dc1588b0709da 0x103c487876b0652 0x16cc2de8a6908ee 0x3a408583950b76)))) (q (q (q (w 0x179c4a787448217 0x6b401580990e22 0x1e842dd85a70bbe 0x19242d985bd02e6) (w 0x28c6db810b089a 0x5ce14186c68217 0x1daa0bdc64d0cb6 0x88c5fc817b03fa)) (q (w 0x14b46db87a102c6 0x1eec1a885130bd2 0x1c4408a816f02e2 0x6b4015819f0132) (w 0x16ec2d985bd0bbe 0x3a419783290146 0x1daa0bdc5a70216 0x76401e890f0cc2))) (q (q (w 0x6b4015819f02f6 0x16ec2d385b30bbe 0x177c0ec417b8146 0xac0cf866103b3) (w 0x16ec2d380a3035a 0x2bfa0fec5b30bbe 0x5bc0b887bb06a2 0x6b4015811503fa)) (q (w 0x28c2dd85a70bbe 0x1c440bd874504d6 0x42c6dc85b30132 0x196c0b98db68217) (w 0xcbc085876b0c9a 0xac0cf85b301d2 0x16ec2d380a3035a 0x14543dd40e98bbe))))) (q (q (q (q (w 0xcdc0ec816f02e2 0x67c04c8711074e 0xac024854106da 0x177c2d380a3035a) (w 0x16f407483790ed6 0x1d12015c5b30b76 0x28e08e80998bd2 0xae2d9802b0d8d)) (q (w 0x31a2074c0cf08fd 0x2e340b6410b9486 0x4560d689c91886 0x2bf20b9c37909c9) (w 0x1ab20bdc42507fe 0x4cc33386430236 0x4ce50d87008237 0xcdc1a5862b0051))) (q (q (w 0x47404c87a083b3 0x18220fec6c7023e 0x166c3044223863e 0x14442d484fa844b) (w 0x9465838351068a 0xd4441284ad0851 0x11ac2d74283960e 0xac62438272850f)) (q (w 0x185401e80bd0229 0x2f54571430d8c0e 0x30654280c08647 0x944008835104e9) (w 0x1e6c2f4873e864b 0x2a1469f83c6868b 0x134c65885928717 0xb6c09f838b019a)))) (q (q (q (w 0x1d921c6c4070896 0x18a404b840f09fa 0xe5654286c1017a 0x70454b88ff0f15) (w 0x25c53484270012 0x4fc36085d1150a 0xe543e4838d026a 0xe3432a85e90f36)) (q (w 0xb7c0d5860a871b 0x15bc08c8344872b 0x1e6a1a2c69d0d82 0x1b041a2811f093a) (w 0xf1e54285a0877b 0x2a143608ad914f1 0xf4656c8ab28793 0x18a1ffc92f0d75))) (q (q (w 0x2a14694406380be 0x10be54286008847 0xec037805f00d9 0x2a14084403b879e) (w 0x1b654281d680bf 0xc2a084ca8503a9 0x2a1408641d5950a 0x43e542810e821b)) (q (w 0xc1a0ebca850495 0x2a14123424b950a 0x936542824c848f 0x23d2183ca8509a1) (w 0x2a1425a430b950a 0x602a8000879f 0x17b2222c0550bed 0x2a144f9446b80aa)))))) (q (q (q (q (q (w 0x1206542862e88ef 0x273225ac0551709 0x2a142e544d1950a 0x1396542892689bb) (w 0x31a247c055091d 0x15403c40c780aa 0xf6654283d880f3 0x22da274ca8509ed)) (q (w 0x2a1451744f1950a 0x124602a849089ef 0xb0a187ca85061d 0x2a140da405580aa) (w 0xb0e542837e836b 0x65a022ca850089 0x29cc3414197950a 0x39607285d286ff))) (q (q (w 0x173428ac38f19e5 0x7cc32a81490fee 0xf841fa84070f36 0x244d487650afa) (w 0x19da0f9c3e90852 0x4d438581f301ba 0x374043805e81bb 0x2f434e80d1068a)) (q (w 0x374066838a81bb 0xef42d740dd8d82 0x120c0b286770f36 0x15cc23e842b012e) (w 0x3741c583e90afa 0xfa443f847c81bb 0x7ce092857d0856 0x33434e85350f91)))) (q (q (q (w 0x1e6c06e873f03e6 0x7ce360857d0856 0xd1623e81650af9 0x17a1dec3e903e6) (w 0x45c1de8523817a 0x102434e80dd0e7e 0x1b0404383e903e6 0xd442bf84ee81bb)) (q (w 0x3742c6842906c2 0x3761c583e903e6 0x7ce39f81250d81 0xcdc5e443618f36) (w 0xb0649a82c0877b 0x712198c3311879 0x59c1ca41c582ce 0x14c61d5805e872b))) (q (q (w 0xd2634183490d6d 0x228a29fca0f150d 0x150e22c8a770246 0x2a1a2a3c8b10c75) (w 0x33043b5454b94ee 0x157e1f4847c8a9b 0x17342b1c0190fed 0x358c09184d30cb6)) (q (w 0x267420384470f42 0x4441f483e10b1a 0x15960fe867d0d8e 0x82444e86991999) (w 0x6401980670416 0x48c092865b0e8a 0x1b1c08887a11ac6 0x4842a2865a8ad3))))) (q (q (q (q (w 0x17a4198874509c2 0x111c5b38a69069a 0x44419683350ad2 0x7f433e85d70d8e) (w 0x2aec41f45698aca 0x2a1c2e2861f10da 0x1eec0b8806d03d6 0xb438889f1064a)) (q (w 0xcc02681350d06 0x49432d87450096 0x111c3d08d630246 0x15a401e840f080e) (w 0x7f433e85650f22 0x2a1a2b2c6c70222 0x15962b285698056 0x26c22b7c1210131))) (q (q (w 0x1b1c08883b900fe 0x196a2b8c4510bd2 0x1b1c2b8856f8ade 0x15be2b786c68ae3) (w 0x18dc14c837d0205 0x18c07180710322 0x138405981c10172 0x941dc82910bca)) (q (w 0xcd42b785e90a8a 0x15c422886c70222 0x18c051867c80c7 0x11542ac40638d8e) (w 0x14e3bf83c100a6 0x9da051c0bd07ed 0x7ac0ea40e3807a 0xca41bd437d83c6)))) (q (q (q (w 0x263c2f285370a5a 0x78c27685130a7a 0x60454681ad0c9e 0x40c028800b001e) (w 0x190464f80fa8653 0x22c33e437b8e2e 0xdec175876b0cb6 0x6a41be408b8052)) (q (w 0xdf645f8a8686f7 0xdec0b688630116 0x1382045c2610302 0xdb41bb845107be) (w 0x5b40d481e30a6e 0x21141428863093a 0x86c04581110236 0xf842648a2504be))) (q (q (w 0x2c01e8181026a 0x154419480510096 0xdf2045c00b0302 0xaec27680bd032e) (w 0x70c1428d5504be 0x193c61d816d0c66 0x4d4005832905e6 0x22c0d681e30096)) (q (w 0x5b2045ca250302 0x313c0f3825d0322 0x207c12e81811882 0xb0a0cbc1810116) (w 0x6a60c0808b103e 0xbcc01c82e51b41 0x2144545897701a6 0xfec22c4039927a)))))))) (q (q (q (q (q (q (w 0x1b5c64e88bf148e 0x5b42bc8a7b150e 0x179401481811882 0x86c2bb825684bf) (w 0x97e2f2818104be 0xf7402e827b09c1 0x8e40818485093a 0x86c0a282570476)) (q (w 0x11ea02ec13505e6 0x2a1c256861f093a 0x6040f3819104ae 0x5b4118805c828b) (w 0xe412f8541028a 0x31040f381e9026a 0x207c0148095010e 0x4c0d482750116))) (q (q (w 0xe60cb809b0302 0x135c26a836b0be5 0x2a1c2a0861f01d2 0x140f4881f04be) (w 0x22c0f385290136 0x60400982750bca 0x5a40d481970072 0x17604d84fc8073)) (q (w 0x3662045c27d079d 0x48c36040e998f2 0x121c2c241458caa 0x1b1c0928744832f) (w 0x8c6049824c8353 0x12412bc3bf061d 0x556103815484bf 0x1cac6c6893b0cc9)))) (q (q (q (w 0xb9645d868284f7 0xe841aa846b00a9 0x11602280c508d2 0x15604b80190381) (w 0x7f2062cd4f0d55 0x15041af41fd860e 0x33415d83e90b8e 0x29dc57c8d6717f2)) (q (w 0x47c0fe8d83150e 0x7f416d854a83fb 0x75a0fec11f1b06 0x179c0fe430f82e2) (w 0x4d447b8b9483fb 0x7f40e381748653 0x8bc24241c7898a 0x69434141fd8476))) (q (q (w 0x86610c866e834b 0x31e211dc3070e59 0xfa46384355840e 0xc7411c81fd07ca) (w 0x179c1948ce305c2 0x14cc36582070c26 0x81c309871d06aa 0x17a425e82c10d96)) (q (w 0x2a1a0fec1c70222 0x10143c042399146 0x8bc3d0823917f2 0xc740e3832919c6) (w 0x179c1948ce305c2 0x2a1a117c1c70222 0x2e546c0435580ca 0x5e4543435f863a))))) (q (q (q (q (w 0x8e21bec1c706f7 0x75a1d0c1c7107e 0x187460043c197e2 0x6343d08a870b66) (w 0x8bc1be83a10332 0xf5a0ccc5e9038e 0x19e40cf81b1064a 0x17a467181eb0ad2)) (q (w 0x8be104820b0d06 0xdf634181350781 0x14cc1be83250d85 0x179c3cf437d8e3a) (w 0x1adc044837d04de 0x7f40cc85e9045e 0x4d402d81c70432 0x6642f482c08333))) (q (q (w 0x6642f484bc8333 0xe1c27f81028333 0x3ac055844b080e 0x2c407080b9115e) (w 0x8c1498461012e 0x4440cc820b0502 0xa34018889c8157 0x2272075c31d01f2)) (q (w 0x3aa0e3c2e105c6 0x66405581c701a6 0xc434440eb8222 0xc741468d8b03fb) (w 0xb8c0fe422f9b66 0x12241af828d19c6 0x6642f480eb045e 0x3ae24180ab0222)))) (q (q (q (w 0xc407e80ad081d 0x8be18e869903fb 0x8bc0a886990331 0x664088831d0906) (w 0x8544158c8a82a3 0x11f210ac3dd0bce 0x30542a7821501ce 0xb8417181c719f6)) (q (w 0x120c0758151057e 0x39e055813500b6 0x153c2f3889b1915 0xb8417181c719f6) (w 0x39c0558135057e 0xa34055816c81d7 0x66408880eb063a 0x10b426981fc82a3))) (q (q (w 0x54410ac019065a 0x444075831d0332 0x10941fc8c7081d7 0x12946034151960a) (w 0x2c140a88407015e 0xcc43258070815f 0x314c67d415181da 0xfbc0a8857901a6)) (q (w 0x1fc05680a9084a 0xa344328295015e 0x17a404b8135063a 0x3ac05581110332) (w 0x32c162846e8153 0x36cc57b81c7182a 0xafc17082e31942 0x16c07380eb0152)))))) (q (q (q (q (q (w 0x10b2054c0ab026a 0x7f2056c0190e42 0x6431a842d005a 0xb6c57380ad012e) (w 0xb6c146816d042a 0x4440cc80a915ce 0x25c51840a98156 0x5b4146807d015b)) (q (w 0x2a410480ab0222 0x46467140a98332 0x1092055c9b71842 0x11c2057c3af11a6) (w 0x178446e848b11fa 0x1c41f0838705f6 0x101c183803500ce 0x25c00c8635015e))) (q (q (w 0x46410481990222 0x2a414080ab1ac6 0x35a01ac5e90332 0x1afa01ac0350152) (w 0x314163892113aa 0x31633f8497183a 0x6ac15b8213048d 0x1af40b885610d56)) (q (w 0x13c434740cb994e 0x31434185690196 0x1adc13086c11ac6 0x82418e813500b6) (w 0xa040558111006a 0xd62f480a90332 0x31601a82d90a95 0x17a406288a705cd)))) (q (q (q (w 0x2b2062c0350152 0x8c6518441010a 0x2ac0cc82930222 0x1e62065c5e90152) (w 0x2fc34940e78d1e 0x3ae08c80d6817f 0xb6405f80c50152 0x17a409a805b0196)) (q (w 0x31401a82bf0152 0x3ac2f48238817f 0x2c2062c0c50152 0x8c04b85d7010a) (w 0x2ac08881990526 0x17a405480c505b2 0x2b2011c0bf006a 0x46453b40358482))) (q (q (w 0x2a4543845f1146 0xd424240858bd2 0xac57c821d07d2 0x2140888a87051a) (w 0x2a1a01ac1990046 0x25c12880ab9802 0x4642b4821d11be 0xc7410380d7006a)) (q (w 0x59c146808505ae 0x66408880a90046 0x58c10740238bd2 0xa34170831d02ce) (w 0x17a40118d770222 0x2421440358332 0x2c405a84d30662 0x21604b832d0a76))))) (q (q (w 0x260c36581230ca5 0xa7c1c688a90d9a 0x21342b2831d03d6 0xe645ac80970a76) (w 0xd40428c7d01fa 0x59c0cc807d051a 0x8c6bb82e10222 0x13b40d140a98bd2)) (q (w 0x2a406989290b9a 0x1c001890316b2 0x2c429680f701fa 0x179c04b832d010a) (w 0xa3403e82e1006a 0x664088816302ce 0xd62f480231aee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,218255339962378),(15,6789163015433339715732),(16,16711630971),(17,118210453184545),(20,1753174),(21,14429413491),(22,995415378846400626),(26,118210453479457),(28,129207717257391),(29,68009715026031669142495374),(33,4169428079254035619857),(34,136129065544313702618615411550796267118619),(41,7895764966532841070609),(42,7969961813278951940241),(43,105563586183201),(44,4464621029225151258671),(45,12214255649),(46,118211393020046),(47,17594266632214),(48,9150449855604658192552),(49,1013422076411740193),(50,15704932475),(53,8080583716078418067488),(54,26391433494542),(59,102816686727282),(60,4206118886174890352650),(61,64469342855604394662855955021918552082),(64,65289853400927223210492040),(69,981868288160686104),(70,123707273224246),(71,14161666199),(76,15100510272),(78,121510397894859),(80,1067481765285863566),(81,698111270704111638),(82,963886332627230923),(83,8670960626972464095346),(85,15436873824),(87,65289927079803383096459400),(96,409845160357371918),(99,1751932692922097691),(100,562081301574764766021884788850),(107,1277980),(108,8486430115491096485970),(109,842273746169585787),(110,118210050277488),(111,69823841746828046554751146),(113,78617229123610),(114,842273747042017394),(115,1053965468576858145),(116,6494042136799485894689),(119,12483739702),(120,127005874454574),(121,129205167054999),(122,4612194960922563051549),(125,355820106770726929),(128,1053965467771535390),(129,1786042),(131,128654404575279),(132,26391433527310),(133,69520835506110756309753871),(134,17594266599438),(135,17044175241230),(137,105563586494497),(138,1058448728514576526),(141,105563317993505),(147,8375772172352155369586),(148,927827290380312637),(150,9150517408498885935224),(151,1116976274834137118),(152,842269347316768798),(153,67706561076262051166732320),(154,1581239),(155,2509133319377256148046265112214714566136963119),(156,123159195344929),(158,1785971),(161,124805777784935),(162,79172354187297),(163,963800558974787598),(166,16644907145),(167,128653062004760),(169,8671005648673207345294),(170,127006546452625),(171,129207784661199),(172,102816619053134),(174,1121523315976298665),(175,69521020081684069051203671),(178,1013431426891849943),(180,1695927),(181,1013393483404615710),(182,12081004712),(185,8670956121173276180594),(186,14630977560),(188,128657893843040),(189,74961665952865759953879190),(190,15704719384),(196,1917146),(197,127006882013353),(199,128656685883470),(202,71032915284523648158122098),(203,8671010161618616500338),(204,118210453241889),(205,128655813443690),(208,69823546729544850863652978),(210,136354945687598),(212,105561438560289),(215,3800421123141765816351),(217,8633913992795529773222),(218,614087780985137541250898649135),(219,4169428084752130891790),(220,1116995523670302840),(221,986406528108871734),(222,136355146326136),(224,7969808679346279465096),(226,66498742295524109997809816),(228,891791900586811473),(229,102264782938136),(230,105562780344367),(233,8302025743848803926161),(234,35737886392352),(235,30790016876566),(236,8523328116583991533599),(237,4464621008332886638617),(238,1121499123901980838),(239,70729761059982769893138454),(240,128657491681403),(242,806210857444040729),(247,999483),(248,105561505620015),(249,105560633253921),(252,113811266068649),(253,1017933376915914866),(267,123709756661965),(268,118207701319704),(269,100617462112370),(270,102816485367922),(271,102816619585650),(273,1040455223611449458),(274,8634116676217560064114),(275,7600878292668978028559),(276,3579078225697653907481),(278,37178785752499914044407826),(280,391843407506751519),(282,1117015862554853409),(283,65289115477109534427873425),(284,15033909344),(285,12483190842),(287,9150427329908933083256),(289,999489),(290,837753100084658209),(292,252231819058208790),(293,35738154893344),(294,30239925518358),(295,69521499697023389839130711),(296,1058472920454709362),(297,981903480452710515),(298,941305654273114137),(299,542281209981927381692559122446),(301,13893034107),(303,542281209981927381693565763615),(305,1117019716348993711),(306,136901748514988),(310,8302021239149329752179),(312,15503999127),(313,136354945843375),(314,1058472919313989746),(315,17594266632206),(316,1058472920723611790),(317,74960263689513350329745463),(318,119856968982552),(320,869298093518168209),(321,1040449723436286066),(322,105563586428961),(323,4538335941330089541659),(324,508942496047759407),(325,1053968765031506022),(327,1013427577660858483),(328,8302021240248908120221),(331,8634112167668318134343),(333,127008157278374),(334,1053965472737747040),(336,304567404733485990960005644319),(339,1013423726350508177),(340,8670956116774760177821),(341,69521277962247903201845262),(342,745531),(344,1117021915707727986),(345,1058470170803470504),(348,544750443698991235197847158899),(352,123155772538913),(353,1523827),(357,8080619744874296107022),(359,127008761307311),(361,990912328102273181),(362,9150449851747977658398),(370,1044962120432017454),(373,8389140539),(374,292764215570333721),(375,702597279756181536),(376,972895730905170071),(377,105565264421008),(378,74962071826273027374088306),(379,71032472535644281364398194),(380,986406529787314290),(382,216198623455862798),(384,136901614207129),(385,1916958),(386,1058466323385409650),(387,1024115),(388,74960263513865816224776230),(389,562985691307573277),(390,71031291772820798623186975),(391,463901551636111382),(392,7121285486748886106257),(393,8670960626971792859293),(394,15638143153),(397,1058472918575866001),(399,1058472921126355058),(400,74962145631270866876162162),(401,1040449724912812182),(402,129208120172658),(403,8670987648570161225843),(404,9150454350406313246865),(406,14430052505),(409,1116998272918429726),(410,14228750536),(412,876603),(414,194621209362531),(418,8302021239699286474866),(420,8486511180290160984160),(426,1917106),(427,1013393482733314071),(429,16442949781),(430,37178048013356748220129305),(432,123158188130337),(435,75264155662188648540119154),(436,8486367044206531452959),(439,7600707120700443901999),(440,12175328519691929477130),(445,15705309280),(447,783669768019501078),(450,842273745968218226),(452,14832754893),(453,1785968),(456,7859263322892843270280),(458,8670811987840976789619),(459,7600409874877156548640),(463,1017933926738837618),(465,43985767317518),(466,43985767284750),(467,43435675926542),(468,1058466323385409711),(469,117659959230487),(472,8301854571868054609943),(476,864776898683871263),(477,8154429270511809306781),(478,124807925260326),(481,1058472918575865970),(482,8265123229802110042144),(483,942192),(484,7600563009359047942176),(485,1116998272919207993),(488,62266394829447222949838879),(489,8154402232965555208239),(490,9150593984538038681654),(492,788223397640732704),(496,120410952818802),(498,118211795902578),(499,120410819158130),(500,120410953375858),(502,8597196169775274377330),(504,15704957051),(505,8670983144970466771151),(506,1013430327111262322),(507,436866758121570326),(511,581898014790398278840720031775),(512,963800558974787610),(513,105565599793213),(514,1024091),(515,119311441690777),(516,1013430326775996573),(517,73752592536779443454320793),(518,113257952796750),(519,14497276047),(520,123709286916303),(521,53332220182560),(522,123709622509772),(523,48384350666774),(524,47834259308566),(525,3210026233039958564878),(526,1117015865776078881),(527,1117019716349132998),(529,4464575984431777832985),(534,53199119357155448965939336),(535,544971293066715168),(538,1116976276981882910),(539,134704470073458),(540,1058448728514674833),(543,71031476294353117611524250),(545,134155586650226),(546,224852409729034),(548,896269657999597593),(551,508942495779250208),(552,123709622419609),(554,79173159346191),(555,1917043),(556,102264246067216),(557,557129238669591904271804588063),(558,15704973435),(560,7121285482350571135129),(561,1117015867252506713),(563,4538317926931043573774),(566,9150643533480191475826),(569,134155586912370),(571,355801964828901393),(576,544988885588344857),(579,129208120270962),(581,123159933321309),(582,4612167953620597465117),(583,15053106169082507141192),(584,8275470735617399828472747763425309),(585,8634085138373972074527),(586,1121523315238363340),(595,15705333875),(596,6936818041063652671602),(597,508960090112655377),(598,124808731189362),(599,134704335839346),(600,981897980947685454),(601,436896997308817433),(602,1842004685469507611),(603,864795044317896860),(604,119859653853248),(605,3210089279036695240729),(606,123155504037921),(607,3800421135787424604191),(608,1008919579114192929),(609,463901001410535466),(611,981890281547448353),(612,1058451475145834560),(613,136905641074802),(614,292751570045681678),(615,53332488618016),(616,391830761847857166),(617,121510733349021),(620,15705260097),(622,4612194978517500944432),(626,544983387358937113),(627,194621209395299),(628,69823804902845401920643094),(629,123158188490785),(630,15436898419),(631,15705358563),(632,1024107),(633,1017933926604423282),(634,62264254894527089771544607),(635,864776897878687776),(636,136903761952921),(637,9150643533479386071154),(641,1117016966630621298),(643,3837386685927263756335),(644,1053965470992777249),(646,842273746773524594),(647,986402131404865678),(648,1058473471284658290),(650,8154384206473894936712),(655,1121520566459342962),(656,106114953126063),(657,85214298890262),(659,136355080093896),(661,117661637238967),(662,136355079848104),(664,7896026202244900970522),(666,563003285641371677),(667,129206173704365),(668,1058472920589369458),(669,118211392954518),(671,1917114),(673,1008908580777058337),(674,123709286916241),(675,5313171253318731956254),(676,8670987648569557074094),(677,1523742),(678,7600617066851046457376),(679,8338914727845095194738),(681,1013431426891784399),(682,842273747646120104),(684,463918595744325646),(685,7600923345158597246998),(686,15906472108),(687,990912328974418034),(688,1024059),(689,7564079388916471439502),(690,118207567331361),(691,1121523315909517519),(692,1761395),(693,9150621001730507857950),(694,1121520564580032626),(697,986406526230118514),(698,1058472920589344882),(699,1117016964818419826),(700,1117016964482875506),(701,129208187412594),(702,120411020517490),(703,1058469622188793970),(704,846779546565165170),(705,1116976276444995614),(709,8670956121171934175346),(710,986407080079573106),(711,986406529921523826),(713,986399382491603098),(714,1017916332539568242),(715,1058472919582457970),(716,1035933474257379361),(717,1040451924875460722),(721,128655411290235),(722,1058466322915647630),(723,12483256435),(726,118211594543287),(727,53332488683552),(733,15704481907),(734,14630740083),(737,8301958157414907936913),(739,8670956114024571551858),(742,990912328974811250),(745,842273747041992818),(746,4612194978517702271008),(747,968391028141899890),(748,1040437628540108969),(749,1058459725644046478),(750,4169401060405050613791),(753,8302021240799134081227),(759,12885901376),(761,123709890977992),(762,1013431426757615773),(764,15089887040847405711394),(765,1058472920455176306),(767,213862662881379),(769,292764214429425678),(770,126458467934310),(771,391843406298734606),(772,15705260155),(773,6936818044912748806259),(774,123709890822301),(775,6899906540717217112215),(776,117655999504470),(777,129205167063215),(778,391843406298734618),(779,1121524412870746278),(780,8486466157489234174016),(781,508960089509019662),(783,14631256187),(784,3209981192645638348817),(785,846779546565034098),(787,127008023134361),(789,396364600662482975),(792,842273197286178931),(794,118211392749713),(795,98967926169768),(796,1121516718168154226),(798,8486430117692468551751),(804,83571139043352),(805,116562259992721),(807,102816619290738),(811,1121520566325100658),(821,986405979695562867),(824,102266796138550),(825,869297544567668850),(828,869297544567799922),(832,8634062633025789968498),(833,1425454),(838,113812741693455),(839,1053928081825996833),(842,1058469621718966414),(843,121510598287392),(844,106115288629401),(847,12214755382),(851,864776896872423488),(858,8523382166934332252302),(861,1058466322848104590),(865,128657894359136),(869,128657894416480),(874,8264983614363827183646),(875,113262180917326),(878,927843786074480655),(880,127008090284239),(882,950307905725718559),(883,105561371181115),(884,1053962173465026702),(885,544983388365709337),(886,914274159763382286),(887,644050484533125145),(888,463901001544753174),(894,1040455772965273766),(897,1117016967100424306),(908,1008926176184057889),(912,119861197004915),(940,7896134305131719491634),(951,12885844032),(952,8043429002110180794399),(953,981886981669904411),(963,14631305280),(969,977328953398583327),(991,9150512907648506642489),(1002,644071375254192175),(1003,508960089509019718),(1007,8523382168583667310797),(1008,1058442131310518414),(1009,463924642386993199),(1010,508942495175229478),(1011,4169428061659701960721),(1013,12886425664),(1014,4169401060405050335257),(1015,247715573772009494),(1018,118761685909711),(1019,7564079388915934544008),(1022,121502545084448),(1023,65289927295978364233457804),(1025,1058458625931321514),(1026,9150621006135801724958),(1029,544971292731129894),(1031,2914878323462559227926),(1032,1058466873409683663),(1039,1058448728514674830),(1041,2914833287466285522966),(1044,1035941169831927838),(1052,360331405596942367),(1053,128657491705979),(1055,7121285486749087408273),(1058,927847086018904097),(1059,544965794837291033),(1062,123159127916625),(1063,127558852591791),(1064,1013423728900579470),(1065,1053945129088696474),(1066,114905475383328),(1067,810742502201974899),(1070,544997684231585830),(1071,544997684231733304),(1077,1572986),(1084,4464621008333423632416),(1087,121502545149984),(1091,113256207884318),(1094,105565264421038),(1095,3800470679781707800623),(1097,9150593984536427307062),(1098,67707852753721205614714937),(1104,851283145722814619),(1105,123157785567328),(1108,1062978718233223343),(1110,806192165813674015),(1112,508960090381090833),(1113,106115422871725),(1114,7969745628951496261777),(1121,4169256924873861881881),(1126,1008911882129981473),(1128,127007485976746),(1131,116560246309013),(1133,66196252509633430609363084),(1135,8633923006042299809964),(1136,216198623187427342),(1137,3210089283435748392991),(1139,8633859946850014077069),(1140,7600567523956274872380),(1142,4501487493026295537711),(1144,8187813935),(1145,127007553347726),(1148,120406858686539),(1152,1116998273120780461),(1155,544999333096251417),(1160,65289669010057027776749704),(1164,1121523314097250473),(1165,66497598520821549844570252),(1167,9150639008432972570679),(1172,1053944579131490446),(1180,1058452027854921882),(1182,1058466322848465038),(1183,85771571437601),(1185,128655075270710),(1186,109413219557518),(1190,8670987648019868516524),(1196,292764215704543257),(1197,436897548205604886),(1198,1058470170803519662),(1200,103915594293390),(1201,96218677321870),(1204,79172353777679),(1205,9150449853955188408377),(1207,8043600154838469697559),(1210,864792845160399020),(1212,247725470450499606),(1214,972895730905194646),(1217,563012083009585200),(1221,1058469622188753101),(1225,14430126247),(1226,62871263855890825760309384),(1228,123158188458017),(1230,118211594494102),(1231,1116976278525190177),(1233,1013428127954157718),(1235,391858252256043039),(1236,118211594543254),(1238,4464621025927757422624),(1239,2039994),(1242,13960339658),(1249,869297544030929050),(1250,1058466322848489614),(1253,8486186851289478258712),(1256,391843957598208031),(1258,129204428857517),(1262,4538335941879778246681),(1264,463919145969926223),(1265,127007620407462),(1269,563012083009732682),(1270,842269349196734606),(1271,127001244287006),(1275,460569009612024922585177374778),(1276,936845490254913676),(1277,1040449725517127830),(1278,35738154827808),(1282,6714907602646726852633),(1283,508942496047562769),(1287,15704998011),(1288,62266763768837797346541600),(1290,4612194984014522097711),(1291,14631223326),(1292,927841582420713487),(1293,563003285842886688),(1294,1116992773347090489),(1297,4464621029226963197977),(1298,12349530255),(1301,12885901359),(1302,2914833287466285522969),(1305,136355885252797),(1307,105561438167087),(1308,15571149026),(1314,65892065542198983366279192),(1315,126456320450662),(1317,136901412257846),(1321,127001982623774),(1322,109408387129442),(1324,124801549918246),(1329,247715023680618510),(1330,123617277192009961460531234),(1332,14497276114),(1335,1117015867454570701),(1337,355810211233259542),(1339,12483256350),(1342,127008761258153),(1343,128654740144299),(1347,122),(1349,113813212414094),(1350,8670987648019868377263),(1351,1058466873409683661),(1353,113811198918822),(1354,136901480038553),(1359,8375664084311025746090),(1360,4169428084752130891850),(1367,129207784538314),(1370,544988887064903712),(1372,963836847220981792),(1375,113813010702478),(1377,55314481242003827188949024),(1379,4538444013425616412704),(1382,698105774689484831),(1385,9150449851747172352030),(1386,1008919572671488015),(1387,7084369463003828191246),(1390,824258249557745814),(1394,123159933050976),(1398,8486484158688973414439),(1399,127008761258150),(1400,129207784677578),(1401,14430126169),(1402,436896997308620825),(1403,103916332564659),(1404,14630739998),(1409,508960090381475872),(1418,1121523315976560841),(1422,7489887057315329925199),(1424,4169256924873861890073),(1427,1040445877025063113),(1428,130306826453197),(1430,1058455326389821582),(1433,1035927976699158551),(1434,129207314809039),(1437,3579060206901097914393),(1438,118211460325521),(1439,127007553347729),(1442,64684246648816068347559967),(1445,114363102470286),(1449,102266796204086),(1459,1013428126947156118),(1463,1058448728716075162),(1464,11812593815),(1466,70730204169238078947467406),(1476,1058459725644292241),(1478,102816485294234),(1479,986394433816969373),(1483,1058449279075868826),(1487,109413152407694),(1491,8670987648019868508330),(1497,553996086655254608),(1499,1040428282691272873),(1501,11812593834),(1506,355810761995763743),(1511,508942495175229454),(1520,1058470169796755610),(1522,15503999119),(1524,896272957272678447),(1528,8486511180284925698087),(1532,986394433817034909),(1533,79170139185167),(1534,113259361722383),(1535,1053941280395296874),(1536,126458870587488),(1538,4169256920475211390990),(1540,123158188392481),(1541,136355079921832),(1543,927847080649941007),(1548,118209782366383),(1551,129207784317098),(1564,102816753819818),(1567,7969898751338826875028),(1569,842269349196808334),(1571,100063813263414),(1578,1053962723422486682),(1584,53199082463666751791022216),(1588,8486430115490425069607),(1595,544997684231815206),(1596,96768768680081),(1602,990912328639144093),(1609,1117015863091470423),(1610,1117015867252736089),(1614,12483256432),(1615,963872585039691799),(1619,129208119345182),(1620,128104850071694),(1621,3800466176732373311510),(1622,8634098642579275219111),(1623,927841585306673206),(1629,66196547657538609962229900),(1631,14430126223),(1632,508960090113040416),(1633,1008892086759727135),(1637,66498041368780108440174737),(1644,1117019716348870822),(1645,1117019159747502185),(1648,8707921672960638042284),(1661,124806650757288),(1665,1053921486031511568),(1668,9150620988537844391975),(1669,15704481904),(1675,128652525133840),(1676,1058466322848006215),(1677,8154420235271450837128),(1688,1035911484024561697),(1692,96768768680078),(1695,14630740080),(1699,292766964349526048),(1704,8633945525140551712796),(1705,4464575989931483717654),(1706,129207784399023),(1709,1117021365079072888),(1711,128655343722619),(1713,123155772309537),(1714,1053944579600900150),(1715,15704481822),(1716,927843781712404495),(1720,927820694585720865),(1721,119856432111632),(1723,123155772473377),(1726,981886985562972214),(1738,1116978477548707933),(1739,927827291655610446),(1742,4169428079254035374094),(1745,9150593984536695742522),(1749,8670987648569691291822),(1751,58337054090517622958440584),(1755,8255332464),(1762,127007485730897),(1763,1053965470590263392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c34c801f02d9 0x2cc0048426803f 0x25c00f8037080e 0x35dc0cc811101fa) (w 0xde01a85e90046 0x44401b82e3003d 0x17a40118d770332 0x25c61f401f806a)) (q (w 0x44426980358896 0x17a40118d770332 0xc1c0164037803e 0xe242038426810b) (w 0xdc0428097069a 0x66404b801f0aca 0x196c09186c6803f 0x25c0cc40378f42))) (q (q (w 0x2a62a18a86810b 0x2be4053c4d3014d 0x194a056c02b1ace 0x2b40918d73014e) (w 0xcd4543802b0b6a 0x17a46bb807f065a 0x7e0cc801f0046 0x2a1c01582511801)) (q (w 0x1b2c2f4801f010a 0x8c01b85e9003e 0xe4c033401f8bd2 0x944112402380de) (w 0x4dc4948682810b 0x111c20a857f0236 0x157c4c983e10afa 0xfa400f8057190a)))) (q (q (q (w 0x30242b18406814f 0x4442e680a71332 0x29e1f0857d003e 0x17d4269844b1331) (w 0x7c02b857d014e 0x13ac19684d2814f 0x2d9a056c01f1332 0x17cc0898347012e)) (q (w 0x2b600f80ad093a 0x1a0c041813711b5 0x1a4038804b111a 0x46c20a8033087a) (w 0x2b427084470226 0x170a05ac01f0222 0x8ea05fc0331236 0x2fc066802b03de))) (q (q (w 0x6c4fc81c502da 0x44c08d8033016a 0x1384223843d082a 0x2b4053801f0222) (w 0x14242788564816b 0x266404b84eb0626 0x29c20382c3003e 0x7c05a8999015a)) (q (w 0x6440e1816c814f 0x2442056c07101f2 0xc419a816d068e 0x103c03440318066) (w 0x2e403f8031018b 0x6405380550166 0x26642758c09012e 0x29e00f8111016a))))) (q (q (q (q (w 0x183205ac1110ffd 0x2d460484e1065a 0x31205ac01f0222 0x46c270860d003a) (w 0x7c08880b51332 0x1fd412983ec816b 0x18341a3801d06d6 0x266408d84e10946)) (q (w 0x76053801f0222 0x138430680ed0069 0x2cc03f8030806b 0x302400c80550172) (w 0x2d400e8097006a 0x2ba00ec01f0222 0x44c14280970032 0x7600f8111003a))) (q (q (w 0x2892018c5990f2d 0x223432780d3015a 0x444034804b00e2 0xd660484eb0066) (w 0x1f540188085150d 0x1c841dd803500b6 0x7ac04b80a7197e 0x134025868300e2)) (q (w 0xcc088801900d2 0x7c60484eb080e 0x170a01ac01d088e 0x1a0c44681370106) (w 0x10f403480710096 0x105408d80330bea 0x44c0888999003a 0xe6a034c01f006a)))) (q (q (q (w 0x34c40f83810142 0x714106816d017e 0x6c003800313f2 0x17d40198b3d00d2) (w 0x44c08d843d082a 0x29c00e80351332 0x302200dc01f0222 0x2400f811b16ce)) (q (w 0x268c2a2401d800a 0x1400e80191332 0x1600d801f0012 0x29a41f1813d07c9) (w 0x7c08d8545087a 0x64431b40098036 0x1a0a00ec1e703d2 0xcdc00a801d06de))) (q (q (w 0x2e41db8b67081e 0x151420888450382 0x111c04b80b300fe 0x2400d80050222) (w 0x25c22380af003e 0x2600281110012 0x14242b2898306c1 0x6444ba86371006)) (q (w 0x54011801d03d6 0x103c21383350fee 0x2e4059807f065a 0x6c1db811100aa) (w 0x25c60484eb000a 0x1600f80091332 0x17aa00dc83b150d 0x244cc8005089a)))))) (q (q (q (q (q (w 0x6a43d04005803e 0x7e1dc86c68013 0x1d0a011c3e50841 0x11843474035933e) (w 0x168c4598bff0a42 0x4ac6a84055941e 0x1542908675063a 0x4445438a0f0b46)) (q (w 0x2ffc14980e880ab 0x283c1f883171166 0x156262850900aa 0xa5a034c4c50a11) (w 0x134c006895b13c6 0x265407c80670c96 0x239c00c8a7f1976 0xb6c06686530576))) (q (q (w 0x1afc07380930246 0x1c2402a8111098a 0x179c3e08431026a 0x283c30480050052) (w 0x47c35f405580d2 0xfaa02ac0550cea 0x1a600281110722 0x1c659f834f16e9)) (q (w 0x66a02ac055150d 0x18941b840858862 0x25c4d440018002 0x2bcc20940a187d2) (w 0xfa40508763077e 0x115c02a8a870c12 0x286c3e140a78f7a 0x2143c480ad80aa)))) (q (q (q (w 0x16ba057c0a70eee 0x80c23040b580aa 0x3e40df8bff0362 0xb6c066821d0576) (w 0xc7205fc13f17f2 0x2eea062c2930406 0x3145ff81ff037e 0x12d430a40c5827e)) (q (w 0x29419a8353091e 0x11f423f8763014b 0x1fc062868314e6 0x1b4407b80f900fa) (w 0x1ddc04980550f4a 0x1afc09a8709014e 0x1a6c05f8725027e 0x2bc22b8483092e))) (q (q (w 0x1d8c1f380a4818b 0x1a0c539847d08fe 0x24c02a87a50da2 0x15e2052c4830eee) (w 0x179c0d98cad15ee 0xb845ff80a50406 0x4d438480c505c6 0x2fc39280a70d7e)) (q (w 0x115c24184970d36 0x24c02a80a3015e 0x4d438480a70eee 0x21405a87c30d7e) (w 0x2b2042c0a70eee 0x19d42f387c10876 0x2241fb40a5810a 0x179c48387c0814f))))) (q (q (q (q (w 0x21433a81350e12 0x1b44063807a815b 0x1f0421d826f00aa 0x4d438480890bce) (w 0x161c06180850cea 0x29c3e180ad0b12 0x1c2435f85e70f82 0x1540428675026a)) (q (w 0x1c940f28bf880f7 0x4d438486bf00f6 0x21433a85e70f82 0x1ee05287890d36) (w 0x16bc03d84970f85 0x19d42f387c10876 0x19a203dc055010a 0x22cc341408594e6))) (q (q (w 0x29e0d38682814b 0x1a0a056c4050f41 0x246434140af9886 0x2fe1868682816b) (w 0x2be454340c394e6 0x31e13789d0818b 0x13a2065c2730d05 0x1a0a069c4870892)) (q (w 0x22b403240e787b2 0x3ae08a868281d3 0x12a2076c8290965 0x1a0a064c0c905be) (w 0xf9c32b40f78786 0x2b605687808227 0x2752076c0ed0d6d 0x88c543411583fe)))) (q (q (q (w 0x4de04983f68257 0x1c220a8c20113a9 0x24c077416389e2 0x139c222862c82cf) (w 0x666206875a8323 0x35cc2db81210e89 0x24c12880288337 0x224c09941a3810e)) (q (w 0x10ac3708da28267 0x6a601c8682834f 0x1c9a0d8c6e10051 0x98a0d9c78b055a) (w 0x119c2ee41c5890e 0x20ec0e286831ad2 0xab438e83bf150e 0x79e0e28682838f))) (q (q (w 0x71e0e384b1150d 0x2a1c41d82a103cd 0x71e0e3875b0e36 0x17c58180451981) (w 0xefc543883b0346 0x1c7c36486f50e3a 0x6cc0e382ad027a 0xab438b4045827a)) (q (w 0xa8c02f4045808a 0x2a1c41d81a3085e 0x79e38d878f0dfe 0x6cc09e81c7008a) (w 0x6ce18f801a808b 0x5a4022c13d008a 0x68c143805e838f 0x1bd438e81a7150e))))))) (q (q (q (q (q (q (w 0x4f418f81c7008a 0x121c16780448347 0x23c43414045827a 0x6c0d185c5008a) (w 0x12e409e81c703ce 0x4f40d988cc8037 0x1c62022c2ad0036 0x6c09e80450366)) (q (w 0x11637586668037 0x68e21782a30c29 0x10c40d9c8551669 0x1ae051806a838f) (w 0x11b20f3c403085d 0x121c24c8af1013a 0xc840b08ce0813b 0xddc0c3827519b2))) (q (q (w 0x7160e2848712ba 0x65a0f7c2c30036 0x1e4c27041fd87ce 0x1514217840308b6) (w 0x1cac37a80fb0c82 0xbac3e740fb8e2e 0x100c21780ee83ff 0x68c54340ef83fe)) (q (w 0x3ec0ff80ef011a 0x7f423683dd013a 0x121c2a7802902ce 0x17ac00d82c303de) (w 0x17cc2a98b26813b 0x2f407183b481df 0xde4077847f069e 0x1fac00d85eb013a)))) (q (q (q (w 0xd041e683ac813b 0x23c00c839081df 0x274092823881f7 0x196c2b0864082cf) (w 0x15220d1c09d0242 0x1514270853904e6 0x4440e281fd0346 0x45c0b380d7093a)) (q (w 0xb0c243801b013a 0x28c2af401b8fd6 0xfa44fd80870d2e 0x6c29f409d8dc2) (w 0x28e2b980288037 0x126424d81650341 0x5942f185cc82cb 0x14c32d41658dc2))) (q (q (w 0x59e04d857280a7 0xa8434180390bd5 0x96c3e48a0f0dae 0x28a0d0c72d150e) (w 0x2d4a051c0870126 0x2ad20d1c7cf158e 0x6840d141c5995e 0x68e543872d0546)) (q (w 0x306412e821b0039 0x606341809b0302 0x1a0a0f7c21b15b9 0xfa42d641ff8a76) (w 0xcdc37685cc841b 0x33c4ce842909a6 0x26e1f481670136 0x33e660842b0af9))))) (q (q (q (q (w 0x1002107c1c70e01 0x8562778d650a9e 0x1e841bb887f0b99 0x16342158447080e) (w 0x24c04480290cfa 0x854388805f010e 0x68c0818a870342 0x1a0a0d0c2c30036)) (q (w 0x35a40c0404b8096 0x27820c0c03d041a 0x354c08283a711f2 0x1c8c39588a31b46) (w 0x59c014863d0e2e 0x357a0d1c25b017a 0x96c38b837f0072 0xe0c01780008073))) (q (q (w 0x1cc0828559074e 0xa431e81a30072 0x1b2423280bd02ce 0x96c38b85b50e46) (w 0x1c5c0c0809a8003 0xb0c0818a8704b6 0x7bc3f089f6805f 0xf436e84590d06)) (q (w 0x21c64f827708ee 0x1c5c000802f00be 0x6c5438d5f04b6 0x158408182c30342) (w 0x172424040018342 0x2a1c04b81cb04f6 0xbe37a872b0e3a 0x157c017849d03cd)))) (q (q (q (w 0xb0c08181a10ae6 0x2f400086f50e56 0x16742e4842e805f 0xe63958da3150e) (w 0xf741bc863d0831 0x24c24e847d08fe 0xe45438d5f03ce 0x68405e802f0052)) (q (w 0x1bd400d872b0206 0x17c017c00112d6 0x173425086868073 0x101c38e83770a6a) (w 0x1634332842b088e 0x13bc01c80870112 0x684161801b0a9e 0x100400086f50206))) (q (q (w 0x158400086f5005e 0x25f419a40018342 0x42f7402f880e 0x600087130dce) (w 0x6c00081250155 0x1cac2dc87ce8073 0x11440af898a80e7 0x26e50782910856)) (q (w 0x7404685070d05 0x2ec21b80950016 0x1fc20588b50166 0x26c26d854507ce) (w 0x1b5c00c80730a32 0x44422c81cb193a 0x15c24e80050052 0x40c01c8a470b4e)))))) (q (q (q (q (q (w 0x4090811d150e 0xa9c22c401b8036 0x2a1c01c801b0396 0x408e81210222) (w 0x2bc423f40018fd6 0x40c043859a8037 0xe604980290586 0x283a04dc2b10d95)) (q (w 0x2a1c1bf80bb8562 0x2a1a01cc0390586 0xe62f380390dae 0xf52082c1350ce2) (w 0xe408281bb0bd2 0xe62f381350206 0x764086868d0825 0x359405d8194820b))) (q (q (w 0xb0c54381351afa 0x1ea05dc5e70072 0x2f435d815f8672 0xe43038615007a) (w 0x283a0b3c0290176 0x69c543806b06f2 0x24c01c84c502ce 0x23b20b3c0bb0052)) (q (w 0x18b46e38799067a 0x143c25a86bb06da 0x181c30a803d017a 0x140404d86830d9e) (w 0xa416180bb0072 0x59c2f4871d02ce 0x57e0af86c28137 0x4d42a7848702ca)))) (q (q (q (w 0x1c7404d80390586 0xe404d8165013a 0x10c4082409b8586 0x2ec04ec0930072) (w 0x4140958780820b 0x26c16182ad0f1e 0x27401441058052 0x276082872b0176)) (q (w 0x41404e812b0e39 0x13ea04ec09b0586 0xd2c37086090aea 0xb0c04d809d150e) (w 0x1aea01cc9af0072 0x26e303803d159a 0x1e6204eca6f0a71 0x4405c405580aa))) (q (q (w 0x940b781d704c2 0xddc29c833515de 0x1b942814011890e 0xa409a805b08c6) (w 0x841618039000a 0x121c0fe8a870b72 0x40c09a82c302be 0x24c008801a804b)) (q (w 0x11e40cb4011890e 0x4440fe801112ba 0x4d402d80050052 0x1c7412281230c82) (w 0xb0c29f84870072 0x19040aa8103004a 0xe4012871d0246 0x1ec3cc40118bd2))))) (q (q (q (q (w 0xe65cf83b4804b 0x1cc51180970395 0x442b98a47193a 0x71c2a6407b8042) (w 0xa4010846300e6 0x187c05e807b0f92 0x2a1c2dc85bf02be 0x2ee0088c0080f7)) (q (w 0x4d405d807b16a5 0x2954214407b950e 0x17c081c3e9010e 0x138c5238c9d19b6) (w 0x8400881350a9e 0x712082c61f0802 0x6ec3878029038e 0x1ec08287010dfe))) (q (q (w 0x16fc01085c50b72 0x1ee0af8135150e 0x24f2082c15b0321 0x1eea0aac04f128a) (w 0x84039415b8022 0xa40db86d680e7 0x1dca07fc0ff000a 0x327407f804f0d76)) (q (w 0x16e40af815b0a86 0x3fe03d80bd150e 0x3fc34186f1148d 0x1401480930022) (w 0xa9403d813500b6 0x2ee54380bb150e 0x554218863d082d 0x150c10380730f22)))) (q (q (q (w 0x16c00280290126 0x446008011026a 0x2a6054807a80e7 0x187c4e282f70669) (w 0xf436e85db01ff 0xa404980a9021e 0x2ec09a805b000a 0x17142dc80730d06)) (q (w 0x57c03d8a870b7e 0x75c115807880e7 0xcdc226830880f3 0x93203dc429084a) (w 0x9e013817100f2 0x40a03cc3a90b79 0x2a630f854f09c6 0x1c8c049802900f2))) (q (q (w 0x1cc09a86f50022 0x1e401440bb950e 0x8439585bd038e 0xa4291817280f3) (w 0x2ec03c861f038e 0x2a1c010872b0e3a 0xb0c054407980e6 0x4d437a80930052)) (q (w 0x4439187270a32 0x1cc54380210e56 0x1c74067861e8153 0x1c8c28c80790e2e) (w 0x2a1c010872b0022 0x368c65540bb80e6 0x2a416180bb0052 0x146438e80790e2e)))))))) (q (q (q (q (q (q (q (w 0x1cac00887230e4e 0x283c0398a870042 0xfa403d4079950e 0x1e434181710e4e) (w 0xa404380110e46 0x1bd404486650126 0x187c03982c3026a 0x29646d5407b950e)) (q (w 0x101c178802e8153 0x187a017c335067e 0x2a634181710152 0x29cc38b40bb8e46) (w 0x1c9c28c807b0176 0x1a0c54380210e56 0x1c8c09a86f500f2 0x2a1c507801100e6))) (q (q (w 0x13c5c480fe80f3 0x1c742d381230c82 0x14640548a8700e6 0x1cac00887230e4e) (w 0x1e409a86f50042 0x1c5a027ca8700e6 0x44391804f1aa6 0xa404980210e56)) (q (w 0x1e409a86f5000a 0x4654380730e3a 0x4403283f10441 0x29dc2f48a87026a) (w 0xdcc1c785cc8023 0x4454340218fbe 0x13e20287108023 0x1a0a039c5d50dfd)))) (q (q (q (w 0x6b43414079840e 0x146028868280f7 0x1a0a054c1850d05 0x213c34140bb82ee) (w 0x3fe0f18682819f 0x1a0a081c1e90d05 0x80c341410f8306 0x56e102868282ab)) (q (w 0x1a0a0afc2010d05 0x258c341416592c2 0x5ce454868282cf 0x1a0a0bbc5210d05) (w 0x2eec3414181976e 0x61654686828307 0x1a0a0c8c81f0d05 0x32a4341419596e2))) (q (q (w 0x68669c8682832f 0x1a0a0d1c58b0d05 0x98c34141a7953e 0x7165498682835b) (w 0x1a0a0e5c1d10ab5 0x27b434141d98872 0x79e254868283c7 0x214a0aec15d0d05)) (q (w 0x2e5c34141e983a2 0x8065b7868283fb 0x1a0a101c1d111bd 0x183c34142058c26) (w 0x8364688682840f 0x1a0a10ac8a10d05 0x4c434141f983f2 0x86e63c86828263))))) (q (q (q (q (w 0x1a0a110cb2d0d05 0x54c34142239aaa 0x89621f868282a7 0x1a0a079c0f30d05) (w 0x744127422b8636 0x37e06f8682845f 0x1a0a11cc23f0d05 0x4b434141b98372)) (q (w 0x8ee36a8682825b 0xd22064c0c90d05 0x7434141d183a2 0x8fe2ec8682803b) (w 0x1a0a08ac1150d05 0x54434140398072 0x906002802882a3 0x9162fe85ff0a09))) (q (q (w 0x6c2045c08b0cd1 0x152a0d8c42b0866 0x112000c0110002 0x26bc00040118c32) (w 0xa429183fe8003 0x132468c87e2808b 0xde433542478e76 0x94e5d38596849f)) (q (w 0x536243814d1471 0x24040c6c18d02d9 0x109a12dc0b90382 0x1252131c42b066e) (w 0x1b82137c34b1516 0xf9c2054273889a 0x9ee265849f08a6 0x19f436386ef1515)))) (q (q (q (w 0xa1613984950696 0x1c4213dc27b0d69 0x13e405b416382c6 0x1cf42788744850f) (w 0xa561f48256851b 0xa8637d88931981 0xa8e0f985e50f35 0x1eea152c04f0dfd)) (q (w 0xa7c000405380a6 0x42768222853f 0x55405d80fe855b 0x1ec052867919f6) (w 0x2842158c0010446 0x5427586a7127a 0x13240758103019a 0xab4158873f0e6e))) (q (q (w 0xe2161c00100f6 0x403d837900a2 0xb0c17f85ea858b 0x13ac09b80288587) (w 0x3ac05e80cd0346 0x132437b86ad0e6e 0x281c32341378002 0x3ac0fe804b057e)) (q (w 0x4a44fe42c78002 0xb1c0c180cd03d6 0x179c09b807b0eca 0x415682c50586) (w 0x12b442682ca858f 0x3ac100803d0096 0x49a165c001058a 0x15744fe8b29057e)))))) (q (q (q (q (q (w 0x88c03d81730a6e 0xfda093c00103d6 0xdb455086bd1666 0x2a1c60084f7024e) (w 0x3340f581a30052 0xb1c16580bd0306 0x179c09b822300f6 0x49e00082ad0586)) (q (w 0x3024066804b01d5 0xab42f3812700ae 0x992093c0010586 0x16042e982150386) (w 0xb0c093822309da 0x4c2093c00100f6 0x209bc93f0232 0x4dc0004173971e))) (q (q (w 0x8563188000826f 0x210ec21d0001 0xb74000426585ae 0x6ae0d580008587) (w 0x203dc07b0001 0xad400040cd819a 0xb1e16d8000856b 0x215bc2b70001)) (q (w 0xaf400042bb8576 0x87e10f8000857b 0x2053c0a70001 0xb7c00042af855e) (w 0x8b614f822c8597 0x2167c50d0001 0x2f8400042d79272 0xb6e2b6800085b3)))) (q (q (q (w 0x216ec9c30001 0x6440004185830a 0x2be05780008323 0x216fcc850001) (w 0x155400042e19872 0x68e0d1800085c7 0x2173c5950001 0x76400041a7834e)) (q (w 0x78e0f1800083b3 0x2175c83f0001 0x79c00042f18622 0xbde230800083cf) (w 0x20f4c1e90001 0x174c00042d385a6 0xc26305800085f7 0x20fec1fd0001))) (q (q (w 0xaa400042018402 0x80e10180008553 0x2102c2050001 0x294000430d8c46) (w 0x81e1038000814b 0x20acc1590001 0xe1400041dd83ba 0x4c609880008623)) (q (w 0x203bc0770001 0x19cc00042218442 0xc8633c80008637 0x2111c2230001) (w 0x2fe4000415382a6 0x89611280008663 0x219bc6170001 0x3cc00043398a56))))) (q (q (q (q (w 0x8ae115800081e7 0x206fc0df0001 0x2e3400042398472 0x6e60dc8000867b) (w 0x2096c12d0001 0x102400042b98572 0xc4e1898000867f 0x211dc23b0001)) (q (w 0x32400040f781ee 0x36e06d80008193 0x2072c0e50001 0x2fc00040eb81d6) (w 0xd1e1ca8000817f 0x206ec0dd0001 0xa7c01340018186 0x30e0b3816c804f))) (q (q (w 0xa7e19e80af815e 0x185430380bd007a 0xd2e09384568693 0xc6c0f3817703f1) (w 0x7e21a6c0cd058e 0x29c18d816d02aa 0x16d4135874486a7 0xad41a985ea86bf)) (q (w 0xd2c0938a8700ca 0x23c3fe847c86a7 0xcd41a180170392 0x19415a850f06e6) (w 0x64c0ad8a8702f2 0x5b402881f90176 0x13bc1a982db0226 0x5e053834b024e)))) (q (q (q (w 0x44e1cf82b50d01 0x6f20c9c15b0435 0x342c0bc818f135a 0x5c0898029150e) (w 0x72609384ef0696 0x181c2d8803d032d 0x53c21584af0602 0xad457a895b18aa)) (q (w 0x359c03282970126 0x5b4543894302f2 0x44c01481c905b6 0x49c27780a7002e) (w 0xd2401440178696 0xecc0f183db0b1e 0x14400a80c31516 0xfc44a18d67038a))) (q (q (w 0x5c1a58127150e 0xf844c981028227 0x5e00b834b07d2 0x10620cbc2a10e15) (w 0x2b3404987d711f2 0x5e40c78d67052e 0xa454389431a16 0x5e0938113002e)) (q (w 0x124c1a6813701ad 0x5c54381791ace 0x1a82089c1270696 0x554649843105ee) (w 0xc6c1ee816d01b2 0x36636580a718aa 0x3640e4c0cd01ad 0x35409b40d98482))))))) (q (q (q (q (q (q (w 0x49c36580d9026f 0x3661a580170226 0x364089c4f10011 0x36600b812700aa) (w 0x5cc0f1c4f11ac5 0x15406c811300aa 0x44a06cc017024e 0x5c06c80550bce)) (q (w 0x14402e4017824e 0x117454340558672 0x5e093801700bb 0x14e3d080530ed5) (w 0x36600b807b0311 0x2be19e8051015d 0x44e0aa82f701ad 0x49e053831b02da))) (q (q (w 0x88c28c814301fd 0x2a1c3048d3f0c0a 0xcf411c801702ee 0x1ba20a1c5eb01b2) (w 0x2be20aac1c500a2 0x2f4304815301c6 0x5c0a18a870bd6 0x7cc0b78c7681c7)) (q (w 0x1440a981910062 0x5520a1c22309c6 0x4b40718143002e 0x18ac09840d981b2) (w 0x130460484310676 0x50e120841d0062 0xc8413e811319f5 0x1ec0c28115023e)))) (q (q (q (w 0x2a1c2de860915f2 0x38c02d81370286 0xa206cc01701b2 0x36405540e3817e) (w 0x3cc17080b08157 0x88421340d980f6 0x22413e4113881e 0x44a08ac44d07ee)) (q (w 0x32fa08ac11501e6 0x88c0758201095a 0x50c05e81148287 0x5c09e82a5150e) (w 0x5c15280e30156 0x2f401e80ea822b 0x62202fc05f021a 0x43600b8a17022a))) (q (q (w 0x179c38c84050011 0x2ae08680ab002e 0x43611d85e70d59 0x2ae00b80ab0159) (w 0x2aa073c26b01cd 0x5c276818500aa 0xbec07280d080ab 0x2ac00b807b00aa)) (q (w 0x1540f08a8680ab 0x1f3a00bc0ab002e 0x115a02ac78f0b6e 0x45610a80ab80f6) (w 0x50e0b681770341 0x5562088b4b0669 0x68624c83e708f9 0x68410b805102a9))))) (q (q (q (q (w 0xfa41a24155802e 0x12b419f41e1802e 0x5dc0e182250446 0x7f419e800d01fe) (w 0x5c03d80eb0402 0x50e18d814283e7 0x181c0208d0308a9 0x1066b3818f1286)) (q (w 0x359c14b89a71285 0xf740f08029150e 0x4540aa81f318aa 0x6220aac13d022b) (w 0x7e603d81e1822a 0x1a1438882d113f9 0x110a0fec6f7011a 0x235a10bc2af1466))) (q (q (w 0x3fa0a0c0b70282 0x86e0fc80eb001a 0x32fc01480bf05a9 0x17a410d84b7011a) (w 0x5c0758223095a 0x7e415d82bf057a 0x2fe08a818902aa 0x4562768c1f0305)) (q (w 0x115a061c0510185 0x20208ac0ab022a 0x5b4030837508a2 0x5941d580070d2a) (w 0x59c01c819102a6 0x17c13b803d03fe 0x3cc03d80bd002e 0x137c05c4039817e)))) (q (q (q (w 0xecc073866709b6 0x23442381770532 0x14400a80bb000e 0x344109821d038a) (w 0x5c01c8205056e 0x3cc03d812d022a 0xb1406282c5017e 0x18615a83548073)) (q (w 0x30a040c039017e 0x250a05dc321014a 0x21aa061ca870c2a 0xa405d80c31ace) (w 0x45405f80bd0e06 0x62401c808109de 0x52c06c40398072 0x8f40ec80070a62))) (q (q (w 0x2060e182e905e6 0x2ee0a8815b02d9 0x39e13b8615044d 0x20415b821d0176) (w 0x15ac0d1802900f6 0xac427181a30052 0x5c06681830446 0x1ec08a80bf017a)) (q (w 0xd5c02f40398072 0x44c046844715a6 0x8140f580d101e6 0xe405f80170bd2) (w 0x17e2f480168073 0x7ac0fe80e315a5 0x5c01c805f040a 0xc00381908073)))))) (q (q (q (q (q (w 0x2060618028800f 0x247a061c5b50e89 0x2f404040e386be 0x45401c84ef0e06) (w 0x62401c8303017e 0xc840bb40398072 0x7cc066818300ae 0x20603d8039055a)) (q (w 0x2ec4228d9d1ae5 0x34fc126816f01fe 0x16c1208a870c0a 0x1b0205fc21300f6) (w 0x1ac4098863b1b3a 0x17a405f80931666 0x80419e80af007a 0x16c120801701d6))) (q (q (w 0x2be040807b0072 0x214426d825b0235 0x71400380150766 0x5c07985e900a2) (w 0x5603d80390222 0x33ec058815b0235 0xb0c07082cb034e 0x66c54340518222)) (q (w 0x61427182410ad6 0xadc10e80bb098e 0x3cc003818300a2 0x540c285e900ae) (w 0x1ec04082ad015e 0xcfa00ac039002e 0x20600f8063011e 0x5b2057c01508ad)))) (q (q (q (w 0x78205dc0a70326 0x3340c440bf802a 0x2bc05f805f00ae 0x5c2f28039002a) (w 0x460088742802b 0x5e00a81a9002d 0xe60ad815f05c5 0x5600b805d0029)) (q (w 0x2ae200bc20106a9 0x213425681b9197e 0x32c0a180bb0d96 0x2ac10e85e9034a) (w 0x5c053807b002a 0x2be065801480bf 0x32409381930979 0x4dc06b80af094e))) (q (q (w 0x1ec02f85e90d96 0xd440c5819480bf 0x2ad46ad40af8506 0xa44268a87053a) (w 0x302205fc0150256 0x315405780bf0256 0x69406580bb095a 0x17c055821d03ce)) (q (w 0x5c00a807b055e 0x3fa057c21500bf 0x17c15d81c30152 0x3c0c540bb802a) (w 0x2ec0b6829f0302 0x540578017043a 0x4cc37f401780be 0x18400b405f8e22))))) (q (q (q (q (w 0x83400a40af80f6 0x14b205fc0af0177 0x2a419180cf0316 0x39c01440c981e6) (w 0x3ae5298a8681c3 0x32407081138d8e 0x8ac0548103001e 0x5c05e80150306)) (q (w 0x33ea064c0bf015e 0x115a070c0a504ca 0x1c06c40c98192 0x1e411985e9097a) (w 0x69c070831d056e 0x8fc052822319f6 0xc2203cc111002a 0x3cc00382f300a2))) (q (q (w 0x3340c281830456 0x7a003c079002a 0x5c03c8007060e 0x115c05f80c9015e) (w 0xc84052816c800f 0x250a00bc015047e 0xeac5438d670492 0x50405c401f8796)) (q (w 0xadc10985eb003e 0x14b40e1840f0656 0x144c67d8299062a 0x3c00182f30316) (w 0x60c081804b0016 0x2bc00b80a90196 0xe00a800701ee 0xaec0e181a71449)))) (q (q (q (w 0x129c0c8807b01fe 0x54001810f035a 0x98460481d4800f 0x1c103825d0352) (w 0x3fc06f81eb0072 0x3c409a84a700f6 0x5400181ad021e 0x1c243805c800f)) (q (w 0xe00a8003035a 0x84417981c30611 0x12c00780b50bce 0x2ac054810301fe) (w 0xd52003c0150006 0xd3c0c48c55095a 0x29c0b6815d016a 0x5400380f70006))) (q (q (w 0x2d40e18cfa802f 0x2a40078be501fe 0xc00b82bb053e 0x3dc0304017802a) (w 0x7e00b8015000e 0x39c08040398176 0x145c2d4840f0052 0x40c007804b019e)) (q (w 0x2f400f80390152 0x3dc00185e5002e 0x2a1a00bc015000e 0x5c086801f8926) (w 0x3dc00185e70bca 0x2a1a00bc015000e 0x5c00a80f707e2 0xcdc1724007800e))))))))) (q (q (q (q (q (q (q (q (w 0x77413f801d001e 0x54003810f0006 0x336c283876a8007 0x16cc6db87110f76) (w 0x42a003c02b0c22 0x7d43f281090986 0x561df83a4801f 0x1da200bc8790005)) (q (w 0x5e00b8d09178a 0x16f42dd8157000d 0x1794004400789da 0xac3038610803b) (w 0x12435d876a8073 0x16f40018039007a 0x1b1c54385b30b76 0x16cc3888a870b66))) (q (q (w 0x2c743b5404b950e 0x3004193801b0f76 0x2a1c2de85b31b6e 0x1a028c4ed0bd2) (w 0x14454385b3003a 0xc0258241000a 0x13d4388400788ae 0xac30883270d8e)) (q (w 0xc54385bd0b66 0xc1c363401d89da 0x7600e84568057 0xa025c0c10d09) (w 0x15a4014405194e6 0x18600e81130c0e 0xc02483070ed5 0x18600e811300c2)))) (q (q (q (w 0x16ec01c803d04f1 0x740308a870b7a 0xe4089801c8073 0x120c1698684803b) (w 0x186c581849706da 0x7434f40398df6 0x61c0438ac2803b 0x21c1314061899a)) (q (w 0xefc5398cc11072 0x1ee09a876e80f3 0x12403040a5803a 0x2a1c00185b30ed6) (w 0xac00e80a5078e 0x1dfc02481b680c3 0x1eec3e4876b0f42 0x1840018a870b66))) (q (q (w 0xdb455740a58ad2 0xa3c3dd876b097e 0x13b400185b30c22 0x1842b480a5150e) (w 0x1b1a015c4570056 0x5a401540618b66 0xa6c11b401d803a 0x25e4269807d02de)) (q (w 0xd1c10982b910ae 0xcc416380cd0502 0x1d1406b865b0cfa 0x1e8408f81190246) (w 0x90402d80930222 0x2642d98003003a 0xae09e8a870b66 0x12410a819f0211))))) (q (q (q (q (w 0xc2d9876b146e 0xbfc06b8a87019a 0x4f400e802b022e 0x303c531402b88ae) (w 0xc1c66140998126 0x1c06685e9014b 0x29e09e801d0056 0x26408b81c90279)) (q (w 0xc00e824100b6 0x29c0158007017a 0x2203dc07b0057 0x18a004c135060e) (w 0x16cc324828f012a 0x4740048a87000a 0x26015801d00f6 0xae06680ef0b25))) (q (q (w 0x134c19a80fb05bd 0x26642758c090222 0x18c58a85ea80c7 0xac1bc8373094e) (w 0x742758c090012 0xac09c80068057 0x2400e84eb019a 0x9b41838080800f)) (q (w 0x2400e8007000a 0xae052801c800f 0x33400e8005049d 0x3460588f280c7) (w 0x41c577850b02c2 0x134c1a08063094e 0x3340b982c70572 0x7408880030056)))) (q (q (q (w 0x1c00485e7026a 0x115a003c0070bd2 0x2400384ed02ae 0x260268070800f) (w 0x2a1c03080070279 0x19dc07a865c800f 0x7617782690cfa 0x1ab437b8a2d0e61)) (q (w 0x113c1e8402b8cce 0x18e130807680c3 0xc42038c44f0005 0x29cc13b8087017a) (w 0x12400381590006 0x1ee00381590006 0x1cdc3988b3b0ccd 0x18603080288103))) (q (q (w 0x26633482690df5 0xc040806100a2 0xc941d58029194e 0xa030c999000e) (w 0x1441cb40818396 0x1c65380030102 0x13cc29c81d28103 0x46c066849d0626)) (q (w 0xc7c243811100ae 0xf2c04080a5800e 0xc941d580610bca 0x113c0154061800e) (w 0x1c06e89990006 0x1e1c066855e814f 0x199c3f684830d4e 0x37435687370e62)))))) (q (q (q (q (q (w 0x95c44a40a9800e 0x311a055c3e90b1a 0x2ac13e896f04d2 0x1240038051010e) (w 0x1c06e8a870006 0x9a435440ab8132 0x2a405580af8cbe 0xaa053c999014e)) (q (w 0x173c4ee40a99332 0x19a43b588f10496 0x2ae001880f0eba 0x2ac354830f0d79) (w 0x14405740ab8006 0xa41d580ab0132 0xc4cc80a9014e 0xac001409980c2))) (q (q (w 0x23418586848057 0x12426683b10e22 0xec40eb40a78006 0xc05386fb18d2) (w 0x29e03080990056 0x75c1d5857f0189 0x29c35486bd02e2 0x18404c8003000e)) (q (w 0x29c2f28a1c814f 0x34c2053c0990056 0x17941e58011061e 0x14120805b0756) (w 0xc0308099014e 0x121c17380768023 0x1ec3564061800e 0x2664cc80778022)))) (q (q (q (w 0x18c038c0710d81 0x1c4cc809900f6 0x5ac03840638022 0x44031807700f6) (w 0x11fc2a0821680e3 0x36c24e830d0342 0x3940018a2b0f0e 0x1c02b85e50022)) (q (w 0x19da03bc07100c6 0x564024811d179e 0x1c072819f0006 0x4bc2c1885e8133) (w 0x1dc69880990d82 0x90402b85e5006a 0x44030806300e2 0x26640154011800e))) (q (q (w 0x18e0c78a868057 0x1940a7821312b1 0x29cc0c788f080e3 0x2240be40778006) (w 0x18c0b18003101e 0xae01589990022 0xc0a04cc4f10d8d 0x142015c02b0022)) (q (w 0x1bdc39880a78762 0x6ec0c440a98056 0x1822055c007014e 0x1fbc54380bd0d02) (w 0x1c05586fb0762 0x2a2015c02b0022 0xac1d5801100ee 0xa3408e817c8057))))) (q (q (q (q (w 0x4418180110056 0xc92008c01100ba 0x29f40b6402b800e 0x13cc1bb81ab066a) (w 0x121c00d82d905b6 0x14942bd401b800e 0x121c16d81ab02da 0x1cd203bc48704a6)) (q (w 0x1bdc39b82290136 0xa400186ad0cce 0x1c008839d02b2 0x1cec21187428153) (w 0x1c3a055c6670dee 0x2be331870b03b6 0x291433740b58006 0x842b382850c06))) (q (q (w 0x9bc01e8007092a 0x5641e286e10856 0x12540108567073a 0x86370842b000e) (w 0x8432f8b210d51 0x9bc06e803d15ae 0x441ce81590006 0x121c0ab4021800e)) (q (w 0x2c8468588f08177 0x2ec05fc17d0006 0x371450a40c1800e 0x1c440d884ab0c7e) (w 0x198c38587010e12 0x2ec1ce81590182 0x197a060c003000e 0x30414640c9940a)))) (q (q (q (w 0x30600380110176 0x23438880f50d09 0x179406040cb8e16 0x23c45908d3e8183) (w 0x1c02067c1750006 0x33c33186ff0452 0xc653831f0152 0x56401080c10052)) (q (w 0x6240038011073a 0x91c37b40218182 0x1c1ce81590006 0xc154801c8153) (w 0x238430189ca803b 0x27141e6803d039a 0x4459a8003003a 0x198c12a8a4a803b))) (q (q (w 0x2a40148b35003a 0xe740ac837905f2 0x840ab84e3000e 0x138c05480c90022) (w 0x1c1ce815902ae 0x7601080030022 0x7414680bf02c5 0x1c008839d02b2)) (q (w 0x5d2010c787003b 0x2a615280031186 0x1aa205fc08902e9 0x7d4054865f05da) (w 0x84054c0030716 0x1c008839d02b2 0x132435d401d803a 0x1fbc2db80bd0e6a))))))) (q (q (q (q (q (q (w 0x1d140448a87051a 0x56435686670dee 0x860038011073a 0x23c2060c0070175) (w 0x3040b1800300e2 0x1c008839d02b2 0x33c05a40718042 0x1c008839d02b2)) (q (w 0x1c6010801d00e2 0x1c038809913dd 0x266003830480e3 0x2bb40eb40b58022) (w 0x1c1ce81590006 0xf2c05a82a5150e 0xe740ac801d00e2 0x204205ac0070022))) (q (q (w 0x6ec1f483b102f6 0x306043839d02b2 0x3044b780bf009d 0xe740ac801d016a) (w 0x622027c0070022 0x1c402784ef0e06 0x42027c007003a 0xe740ac80af008a)) (q (w 0x2a400180070022 0x56400e804f0756 0x840038011073a 0xc07488f0808b) (w 0x13c014804502c6 0x56400e80210796 0x860038011073a 0x2a1c57c83e91351)))) (q (q (q (w 0x5c40eb80870756 0x1c401086a90d7a 0x564001801d0796 0x760038011073a) (w 0x1d1405284f10e79 0xc055801d1332 0x441ce81590482 0x744cc85e5000e)) (q (w 0x2664052817c8043 0x11600e8021023a 0xc02281af1a61 0x17941e5805b0482) (w 0xe740ac801d1332 0x11601080070022 0x1b1c07584231a61 0xd401080450cbe))) (q (q (w 0x9044cc805b0bca 0xe740ac8003003a 0x1392008c0070022 0x7602a827d15da) (w 0x1af43b0825f0f2d 0x29cc3b440218006 0x34c56a84d0806b 0x1160038ca70006)) (q (w 0x2140228a730df5 0x17a401483ab006a 0xc2f38ca7064a 0xd60088135000e) (w 0x11610c825f0cd1 0x662027c08900a1 0x179c008405194e6 0x1464027876880e3))))) (q (q (q (q (w 0x11400181710a0a 0xfa4010870309c6 0x1c06e8003006a 0x208c0cc404580e2) (w 0xc044804f950e 0x1ada022c04502ea 0x197c35e86c51446 0x1c06e8035008a)) (q (w 0x6ec152404580e2 0x4409a8007008a 0x28642688662808b 0x31a427287688113) (w 0xc04280030976 0x197a042c011026a 0x1aa2042c08501da 0xeac03880850112))) (q (q (w 0x4d400180450052 0x442f480350022 0x175414a866c806b 0x1160018049000e) (w 0x2cec01481bb00e5 0x1eea039c0070006 0x11433740858516 0x1c06e8a2d0cfa)) (q (w 0xc02481470006 0x29a022c03500c6 0x1140318011026a 0x6ec5a24045806a) (w 0x234342848d0dfe 0x1c2438580730e02 0x11437d86630e22 0x440018035026a)))) (q (q (q (w 0xd601a8303000e 0x6f403281e5029d 0x13ec1b183b2808b 0x121c1a78be50a22) (w 0x2a1a031c0070bce 0x442f38063008a 0x18c0b18113006a 0x11601a8011026a)) (q (w 0x181402a8a2304f9 0x1140388c010132 0x1ce003803501ba 0x1cc27787030c11) (w 0x1ce0388045000e 0xc0da837900d5 0xeac0148045006a 0x1c464a8011026a))) (q (q (w 0xa40228003003a 0x1c40398011026a 0x53c10980c6803b 0xa400e81bd00ca) (w 0x442f4807100e6 0x1adc21a81b2803b 0x746b38af90bd2 0x2a1c03880350022)) (q (w 0x17a41078028803b 0x250c2db86ff0376 0x1c43878035000e 0x4409a801d0e22) (w 0x5fc37e401d950e 0x171c0b684f306ee 0x4419880cd043a 0xbd201ac007090e)))))) (q (q (q (q (q (w 0x121c01a894d065e 0xd600e8005000e 0x20c28184751995 0x8742e3854109e6) (w 0xb1c1988173019a 0x22c1ae8198808b 0x6d4543804515f2 0x9040038003006a)) (q (w 0x12f42f38329026a 0xd6008801d0582 0x359c0bc811f029d 0x7401a806b950e) (w 0x2be408f827c806b 0x18c02281b5150e 0x4d412080070006 0x442f382c1097a))) (q (q (w 0x740358035003a 0x1efa008c0110bd2 0x76001808114e6 0xc4a01ac3c90005) (w 0x286401c40458942 0xe638087110e16 0x1ae00386390021 0xc038cc0f0c0d)) (q (w 0x6049800080e7 0x10a2040c0070af9 0x1c0c271809717d2 0x2f430a80388107) (w 0xc0038ca70036 0x1852044c06b0052 0x24c0038003004e 0x1d84045c8e1004f)))) (q (q (q (w 0x1cc0fa800118d2 0xe40148003006a 0x6044806b0006 0x146c3168a651a8d) (w 0x223c0fa850709ce 0x1af436086b10d8e 0x1a9435c86ad0d52 0x1ac01480890002)) (q (w 0x17ac001852f000e 0xb4c1e98a868003 0x1c2c38880f50d0a 0xc014809b0dee) (w 0x41bc89b50132 0xf3424185468073 0x3d433f82a905a6 0x1ab435b86c10d8e))) (q (q (w 0xde400189b50072 0x2a5400840018002 0x17ac01cc007043e 0x66454340018002) (w 0x374001807900e7 0x1e650b80ad000e 0x23840b7834f04e9 0x22600181f5000e)) (q (w 0x6428885ab050d 0x195c04783fd069e 0xfc6b985db066a 0xc69f8089007a) (w 0x121c03b8b150022 0x1c6538a87000e 0x1e1a03bc0010f0e 0x301400140898002))))) (q (q (q (q (w 0x147c1de8022811f 0xfc6b985db005e 0x2bb4302808f007a 0x4422680070006) (w 0x1c06e80031456 0x22403b800100f2 0x34fc0fa808a8047 0x28ac0018aed0c0a)) (q (w 0x8c01482a50006 0x31403b80010112 0x24c00e40238002 0x21c0288a86803b) (w 0x1c00182510bf6 0x14643c8054805f 0x22403bca870006 0xbc02f80010046))) (q (q (w 0x40118007194e 0x5a017c0010716 0x9c303401783ea 0x37438587b50052) (w 0x1e1a013c0070d82 0xbc01382a500ee 0x312011c0010046 0x6000802300f6)) (q (w 0x8e0148093009d 0x2013c1f10e21 0x5c01a402f8bca 0x1c437b40178006) (w 0x2ec01580290006 0xbc00e4035800e 0xa405d80350196 0x400380030056)))) (q (q (q (w 0x4400383f4803b 0x303c37b8147006b 0xfca027c0030002 0x1694208805f87ce) (w 0x400384c9009e 0xc00b80ca809f 0x17c2088b34802f 0xd4014801700bf)) (q (w 0x4003801d009e 0x763c38017805e 0xc478805101b9 0xc011804f800e) (w 0x14600e802f002e 0x1bfc0468a190095 0x400b800300a2 0x14643c86588097))) (q (q (w 0xbc00b804f0039 0x440a582a6809f 0xfc028896880e3 0x12c0018071099a) (w 0x24c000802f003a 0x1bfa00ec04f0052 0xc00b801d004e 0x76003805e802f)) (q (w 0x742f280351009 0x329c35e81710002 0xc00b86a9000e 0x217200bc017018a) (w 0x1acc167882902de 0xe740088035012a 0x1c36086c502b2 0x1ec06280610d7a)))))))) (q (q (q (q (q (q (w 0x600080170072 0x1e1c00bc0cd0035 0x17ac000800700ae 0x130460781b68037) (w 0xc439b82410006 0x132406686ba804f 0x15c0138787000e 0xd8400380010036)) (q (w 0x5c056401b8002 0x400d812500ae 0x1b200bc5eb000e 0x1aea013c00315aa) (w 0x1c02b80cd009a 0x2b4017c0011812 0x4945f881f5004e 0xc00080170036))) (q (q (w 0x3a00bc00106c2 0x33400182bd033e 0x9341098007194e 0x329c00186bd02e2) (w 0x414447400f800e 0x11c00780910037 0x14bc15188870ab2 0x329c35e86ad0482)) (q (w 0x402b800300b6 0x401784c1000e 0x5c06280170d6e 0x7b4116859c801f) (w 0x9e001817100da 0x6e003801b0005 0x6c5438047004d 0x147440581d700ea)))) (q (q (q (w 0x14bc01784c10b3e 0x329c35e81710d5a 0xccc001805b000e 0x904007841d0862) (w 0x31400b86b70002 0x254008400f802e 0x9640f7818c802f 0x3940d58017059e)) (q (w 0x5e0088007043e 0x15c00b85e5001d 0xda200dc0070002 0x14444228bfb0ab2) (w 0xd8c1ac83b70a8a 0x11441bc83350522 0x33402282d30342 0x9040888003093a))) (q (q (w 0x15c0088017001e 0x4ea013c0070002 0x1f9c0b88519048a 0xc39f873b0e86) (w 0xbe008809f000e 0xc618f8605150d 0x15c00b800f004e 0x34fa01ac001000e)) (q (w 0xcec543805500b2 0xc01a80730482 0x5c02d801b004e 0xd6000800700ae) (w 0x1b2018c0070061 0x34fc01d81f5007a 0xc0b880111ae6 0x48401a8031150e))))) (q (q (q (q (w 0x14bc013831f005e 0x3c262805b01aa 0x402b8111002e 0x312013c01b000e) (w 0x1af40b88805003a 0x3c00d8027194e 0x1402b801700b6 0x600380030002)) (q (w 0xd9c2af400f851a 0xa00bc0cd000e 0x365c474401b84be 0x37400d87630252) (w 0x44003827307d2 0x7604981de8037 0x9e3e180f50d35 0x75413385f90921))) (q (q (w 0xedc4fe82c9059a 0x1a8c20d803d11e6 0x9c2da87af0da6 0xc68581f5003a) (w 0xdec00d8029150e 0xfc13d865a8037 0x44003841b007a 0x9ec329401d8006)) (q (w 0x16d4266803d007e 0x1c539818f003a 0x28c54380030022 0x5c0148007019a) (w 0x8c401440178036 0x214109817100d6 0x2a1c00b800300ca 0x58a007c001001e)))) (q (q (q (w 0x1e1c007c00f0002 0x5c00084d8802f 0x3e0008303001e 0x5e0de88791a15) (w 0x6e001828d0486 0x6c37b894311e1 0x3e00780010006 0x3a00dc0e30379)) (q (w 0x7a007c00100ba 0x4181800f0002 0x76061873c801f 0x3c00185e5002d) (w 0x5e000801d1286 0x2a1a00fc5e5001d 0x6fc0834017802e 0xa2415f80f90576))) (q (q (w 0xc00d8d0b003a 0x16c24e80cd150e 0x1c00b80570222 0x7c0958001001e) (w 0x1bc2007c00f000e 0xc03280850426 0x90402d80930002 0xc0c543800f002e)) (q (w 0x402e400f8002 0x302c0374001801e 0x2e414983170af6 0x1c0a680110292) (w 0xe8c3ac400f8002 0x15dc159821306da 0x2e40e082610526 0x2ff409a814d0022)))))) (q (q (q (q (w 0x121c1388be5001e 0x5e0018001000e 0x110c23983e711ad 0x4fc18c80b706b6) (w 0x5c0008011000e 0x9c45f2800f109a 0xac2f3809d029a 0x5e0038001090e)) (q (w 0x189a00dc5e70001 0x76008800707d2 0x359c0c788e31285 0x409a80030052) (w 0x19a00fc017003a 0xb7425681bf17ca 0xc00381e918aa 0x82400880190292))) (q (q (w 0x5cc63040278002 0x5b40838be50416 0x7a462a8027095a 0x52400380030636) (w 0x9e00880190002 0x3340f1801f150d 0x400b8025004e 0xa40208a86803f)) (q (w 0xda013c001026a 0x7c00e802709e2 0x5e0008017004a 0x642038515151d) (w 0x1c1f4808107c2 0x7600880010292 0x67405c83650a4d 0x2e008800d0016)))) (q (q (q (w 0x82c00582eb18c1 0x52400c869902da 0xc6c005c0110002 0x36000800705ae) (w 0x1c3c383889310bd 0xbc413086150e16 0x4d401480110292 0x130c3b0401f8002)) (q (w 0x7ac17e80491432 0x994190831d033e 0xc00386990016 0x409a80110292) (w 0x7400680bd003e 0x16200fc0170036 0x1af436286c11052 0x4d400b80030d52))) (q (q (w 0xa400d801f0002 0x10c45d9401f803a 0x46444384970d8a 0x358c06b8a871802) (w 0x5c00d800d019a 0x3600f801d0052 0x342c14b80490029 0x2a1c6b3818f02f2)) (q (w 0x6c38180290006 0x34003801709de 0x1af402186c0801b 0x2ff4303863b0d62) (w 0x3740418020802b 0x1c00281bb07d2 0x5c00d80030022 0x2c001026a))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,192),(1,46),(2,123160000913614),(3,115),(4,1053969321029132433),(5,1117019163506081937),(6,123160000839825),(7,74962071826271923566944398),(8,152),(10,69520835334965724669403168),(11,127008627187918),(13,249),(17,65894353303232600672043039),(18,128657894416490),(20,1753174),(21,15772475607),(22,995415378846400626),(27,123154967003169),(41,8486511197884494512252),(42,136354072584312),(49,129208120107201),(52,8043730759781446647841),(54,26391433494542),(57,14631419982),(66,128658296496230),(78,74962071826276326110314610),(80,986406529786912882),(86,15034171488),(98,1785886),(102,14698127515),(110,14429339760),(131,128654404575279),(154,1581239),(162,79172354187297),(163,963800558974787598),(166,1117021915707416690),(182,12081004712),(185,120409476645021),(196,1917146),(203,614085967227581340716743704608),(204,119860592861262),(213,15772000427),(222,136355146326136),(227,71032472508575398627041312),(232,8486511180288147324975),(241,123155772170273),(253,1017933376915914866),(257,1053945678844493871),(270,12148170866),(279,69521499697006893943414831),(282,1117015862554853409),(288,704545),(312,15503999127),(320,869298093518168209),(338,14631223350),(341,69521277962247903201845262),(355,12953559197),(366,106114483306650),(376,869295894763405457),(379,869291496448434329),(400,106115020177522),(406,14430052505),(408,120409476710557),(410,14228750536),(445,15705309280),(453,1785968),(499,120410819158130),(504,15704957051),(527,1117019716349132998),(534,53199119357155448965939336),(566,9150643533480191475826),(579,129208120270962),(581,123159933321309),(615,53332488618016),(622,4612194978517500944432),(631,15705358563),(632,1024107),(739,8670956114024571551858),(747,968391028141899890),(770,126458467934310),(771,391843406298734606),(784,3209981192645638348817),(794,118211392749713),(795,98967926169768),(805,116562259992721),(844,106115288629401),(897,1117016967100424306),(952,8043429002110180794399),(1032,1058466873409683663),(1062,123159127916625),(1066,114905475383328),(1112,508960090381090833),(1182,1058466322848465038),(1185,128655075270710),(1269,563012083009732682),(1291,14631223326),(1347,122),(1375,113813010702478),(1394,123159933050976),(1398,8486484158688973414439),(1404,14630739998),(1409,508960090381475872),(1434,129207314809039),(1439,127007553347729),(1522,15503999119),(1534,113259361722383),(1595,544997684231815206),(1619,129208119345182),(1669,15704481904),(1675,128652525133840),(1677,8154420235271450837128),(1695,14630740080),(1715,15704481822),(1720,927820694585720865),(1721,119856432111632),(1723,123155772473377),(1738,1116978477548707933),(1751,58337054090517622958440584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2574519 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x5c001800d0029 0xa4117801b032e 0x4d4001800d000a 0xbda00ac0170002) (w 0x8740d5816d03d6 0x10c4198817309ba 0x8d46bb81451ae2 0xa41178015006e)) (q (w 0x340088007000a 0x400b801b0006 0x342788052800b 0x13bc00d8703004a) (w 0x40028007002e 0x9c45f2800e800b 0x121c2f3802b013a 0x662006c001000e))) (q (q (w 0x122c0568a871606 0x155c0e7400f800a 0x1f400582090356 0x175c19a803301fa) (w 0x3c1638097065a 0x52400380dd005a 0x14006801b0022 0x285c15280230002)) (q (w 0x409a80050006 0x561558a86801f 0x1241c580ad077e 0x1cc06282410006) (w 0x360068005001e 0x2ff400286070549 0xa4653800d0006 0x409a80070056)))) (q (q (q (w 0x2cc03f846c801f 0x3c0888d7700d2 0x534015809d04e2 0x4400384870bce) (w 0x3e00680050002 0x2b946b988b11a7d 0x2bb40fb806c802f 0x409a80031ae6)) (q (w 0x1c06e8a87003b 0xc007800d17fa 0x285c1528147000a 0x340018bfd000a) (w 0x1ca00fc001026a 0x3c00f8241002a 0x345fe8005109a 0x1600281890006))) (q (q (w 0x3600880070141 0x215459f400f800a 0x1403181bd0862 0x3c0148a870002) (w 0x27ac3d040158036 0x107c27180150f36 0x1341da83cd06da 0x18c012834f167e)) (q (w 0x56000801b000a 0xf9c0098d1b1021 0x64026864b127a 0x40a48007166a) (w 0xbc2009c0050022 0x10c4005859f04c2 0x342c0de83f10a32 0x440008149010a))))) (q (q (q (q (w 0x3c00d8029150e 0x4c1bd80150026 0x4c0f18024801f 0x10b2007c001001e) (w 0x41c31b8019009a 0xcc40b98281043a 0x5240038003058e 0x4c00780110002)) (q (w 0x18c004400f800a 0x260078001000a 0x4400280970c69 0x15463b8d3e8027) (w 0x4d4001860515da 0x6c0048a870002 0x6fc0334015801e 0x344005820905ba))) (q (q (w 0x7ec10e8019009a 0x14003801509c6 0x6c00980110292 0x5600780090002) (w 0x80c2a08abf0161 0x874190807d03f6 0x1346d7800b0d32 0x4c00a82c70032)) (q (w 0x1400380030012 0x6c00880010292 0x18844a14009801e 0x4d40018d171ace) (w 0x2e54380010012 0x34000802900c6 0x71c6ca400f800a 0xc00781d10036)))) (q (q (q (w 0x4d4002800d0052 0xedc26780090002 0xc00781d1166a 0x240008135000a) (w 0x1400680290016 0x40318188801f 0x2400b4011800a 0x3e543800f0916)) (q (w 0x14006800b0051 0x361bc85c68017 0x1c19880cd0016 0x2e000800f000a) (w 0xfc00e400f8022 0xc57c8d731a7e 0x2a1c007800b0012 0xdc27880248007))) (q (w 0x3400080090006 0x40038331019a 0x240018d77000a 0x2be43b88ae4800b) (w 0x240018005150e 0x10bd2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h67 h79 h95 h120 h126 h128 h136
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1211,(R u98 Z2157 98),Z3491⟩,⟨Z501,Z1425,(R (R Z2328 u111 111) u125 125),Z3941⟩,⟨Z728,Z1614,Z2594,Z4041⟩,⟨(R u67 Z960 67),(R (R Z1904 u69 69) u97 97),(R (R Z2964 u123 123) u125 125),Z4124⟩⟩,⟨⟨(R u67 Z176 67),(R (R Z1282 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨(R Z588 u140 140),Z1456,Z2364,Z3959⟩,⟨Z785,(R u34 (R u1 Z1666 1) 34),Z2665,Z4058⟩,⟨Z1038,(R (R Z1979 u55 55) u167 167),(R u128 Z3108 128),(R Z4140 u126 126)⟩⟩,⟨⟨Z309,(R u82 Z1334 82),Z2253,Z3902⟩,⟨Z622,Z1503,(R u63 Z2401 63),(R (R Z3977 u79 79) u120 120)⟩,⟨Z816,Z1778,Z2745,Z4076⟩,⟨(R u82 Z1109 82),Z2020,(R u63 Z3138 63),Z4160⟩⟩,⟨⟨Z395,Z1394,Z2274,Z3922⟩,⟨Z703,Z1538,(R Z2483 u111 111),Z4024⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4108⟩,⟨(R Z1176 u95 95),Z2089,(R u63 Z3246 63),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1222,(R u98 Z2163 98),Z3521⟩,⟨Z518,Z1429,Z2332,Z3946⟩,⟨(R Z747 u143 143),(R (R Z1630 u64 64) u160 160),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4045⟩,⟨Z970,(R u98 Z1936 98),Z2978,Z4128⟩⟩,⟨⟨(R u1 Z206 1),Z1288,(R (R Z2222 u111 111) u123 123),Z3756⟩,⟨Z605,(R Z1469 u157 157),(R Z2378 u126 126),(R Z3964 u79 79)⟩,⟨Z789,(R u98 Z1735 98),(R Z2695 u120 120),Z4062⟩,⟨Z1053,Z1985,(R u128 Z3114 128),(R Z4146 u120 120)⟩⟩,⟨⟨Z320,(R (R Z1364 u59 59) u155 155),Z2257,Z3907⟩,⟨Z633,Z1512,Z2453,Z3985⟩,⟨Z820,(R u67 Z1782 67),(R Z2751 u125 125),Z4081⟩,⟨(R u82 Z1119 82),Z2041,Z3184,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨Z401,Z1400,Z2285,Z3928⟩,⟨Z707,(R Z1552 u126 126),Z2512,Z4028⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2912,Z4112⟩,⟨(R (R Z1181 u95 95) u119 119),Z2102,(R u128 (R u127 Z3300 127) 128),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z1234 u120 120),Z2183,Z3561⟩,⟨Z528,Z1436,Z2342,Z3951⟩,⟨Z777,Z1646,(R Z2644 u123 123),(R Z4049 u126 126)⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R Z3012 u126 126),(R Z4132 u126 126)⟩⟩,⟨⟨Z287,(R u82 Z1319 82),Z2229,Z3823⟩,⟨Z612,Z1479,(R u63 Z2385 63),(R Z3969 u79 79)⟩,⟨Z793,(R u98 Z1740 98),Z2708,Z4067⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2008 u111 111) u119 119),(R Z3121 u123 123),(R Z4152 u126 126)⟩⟩,⟨⟨(R u67 Z345 67),Z1370,Z2262,Z3912⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1516,(R (R Z2460 u64 64) u176 176),Z4007⟩,⟨(R Z825 u79 79),(R u67 Z1792 67),Z2767,Z4093⟩,⟨Z1129,Z2052,Z3194,Z1129⟩⟩,⟨⟨Z405,Z1407,(R Z2300 u173 173),Z3933⟩,⟨Z717,(R u63 Z1563 63),(R (R Z2538 u81 81) u97 97),Z4032⟩,⟨Z935,Z1877,(R (R Z2935 u59 59) u185 185),Z4116⟩,⟨Z1189,(R (R Z2116 u73 73) u97 97),Z3321,Z1189⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1262,(R (R Z2196 u59 59) u171 171),Z3635⟩,⟨Z548,Z1442,Z2356,Z3955⟩,⟨Z781,(R u128 Z1651 128),Z2652,Z4054⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4136⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1328 82),Z2241,Z3896⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R u63 Z2394 63),(R Z3973 u79 79)⟩,⟨Z797,Z1752,(R (R Z2726 u55 55) u181 181),Z4072⟩,⟨(R u18 Z1094 18),Z2013,(R u63 Z3128 63),Z4156⟩⟩,⟨⟨Z385,(R (R Z1390 u95 95) u123 123),Z2268,Z3916⟩,⟨Z698,Z1528,(R u128 Z2477 128),Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R (R Z2800 u120 120) u126 126),Z4103⟩,⟨(R (R Z1155 u55 55) u151 151),(R Z2062 u120 120),(R (R Z3200 u64 64) u190 190),(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z423 1),Z1414,Z2320,Z3937⟩,⟨Z721,(R u63 Z1571 63),(R u98 (R u82 Z2577 82) 98),Z4036⟩,⟨Z950,Z1892,Z2958,(R Z4120 u120 120)⟩,⟨Z1197,(R u98 Z2148 98),Z3328,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1213,(R u98 Z2158 98),Z3493⟩,⟨(R (R Z509 u66 66) u73 73),Z1426,Z2329,Z3943⟩,⟨Z733,Z1623,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4042⟩,⟨Z961,(R u34 Z1906 34),Z2965,Z4125⟩⟩,⟨⟨Z184,(R (R Z1285 u73 73) u81 81),(R Z2218 u111 111),Z3661⟩,⟨Z593,Z1457,Z2368,(R Z3960 u126 126)⟩,⟨Z786,(R u34 (R u1 Z1668 1) 34),Z2681,Z4059⟩,⟨Z1046,(R (R Z1982 u55 55) u167 167),(R u128 Z3110 128),Z4142⟩⟩,⟨⟨Z310,Z1337,Z2254,Z3903⟩,⟨Z630,Z1504,(R u63 Z2402 63),(R Z3978 u79 79)⟩,⟨Z817,(R u67 Z1779 67),(R (R Z2747 u119 119) u125 125),Z4077⟩,⟨(R u82 Z1113 82),Z2021,(R u63 Z3139 63),(R Z4161 u126 126)⟩⟩,⟨⟨Z398,Z1395,Z2275,Z3923⟩,⟨Z704,Z1540,Z2488,Z4025⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4109⟩,⟨(R (R Z1177 u95 95) u119 119),Z2091,(R (R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64) u191 191),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1225,Z2166,Z3525⟩,⟨Z519,Z1430,Z2333,Z3947⟩,⟨(R Z748 u143 143),(R (R Z1631 u64 64) u160 160),(R (R Z2641 u119 119) u123 123),(R Z4046 u120 120)⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z2994,(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1290 18),Z2223,Z3765⟩,⟨Z606,(R Z1470 u157 157),(R Z2379 u126 126),(R Z3965 u79 79)⟩,⟨Z790,(R u98 Z1736 98),(R Z2696 u120 120),Z4063⟩,⟨Z1058,Z1997,(R u128 Z3115 128),Z4148⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1366 u59 59) u155 155),Z2258,Z3908⟩,⟨Z634,Z1513,(R (R Z2456 u64 64) u176 176),Z3995⟩,⟨Z821,Z1789,(R (R Z2752 u119 119) u125 125),Z4083⟩,⟨(R u82 Z1120 82),Z2042,Z3185,Z4165⟩⟩,⟨⟨Z402,Z1401,Z2286,Z3929⟩,⟨Z714,(R u63 Z1557 63),Z2513,Z4029⟩,⟨(R u82 Z914 82),Z1850,Z2919,(R Z4113 u126 126)⟩,⟨Z1182,(R (R Z2112 u73 73) u97 97),(R u128 (R (R Z3316 u120 120) u126 126) 128),Z1182⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1235,(R (R Z2191 u59 59) u171 171),Z3603⟩,⟨Z531,Z1437,Z2343,Z3952⟩,⟨Z778,(R u128 Z1647 128),(R (R Z2645 u119 119) u123 123),Z4050⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R Z3013 u126 126),Z4133⟩⟩,⟨⟨Z288,(R u82 Z1322 82),Z2230,Z3854⟩,⟨Z613,Z1481,(R u63 Z2388 63),(R Z3970 u79 79)⟩,⟨Z794,(R u98 Z1742 98),(R (R Z2721 u55 55) u181 181),Z4068⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2009 u111 111) u119 119),(R u63 Z3125 63),Z4153⟩⟩,⟨⟨Z353,Z1375,Z2265,Z3913⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1520,Z2472,(R Z4015 u126 126)⟩,⟨(R Z827 u79 79),Z1799,Z2768,(R Z4095 u120 120)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2055,Z3197,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z417 1),Z1411,(R Z2302 u173 173),Z3934⟩,⟨Z718,(R u63 Z1566 63),(R (R Z2539 u81 81) u97 97),(R Z4033 u126 126)⟩,⟨(R Z938 u3 3),Z1880,(R (R Z2938 u59 59) u185 185),Z4117⟩,⟨Z1190,Z2117,Z3324,Z1190⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1265,Z2198,Z3637⟩,⟨(R u67 Z558 67),Z1444,Z2357,Z3956⟩,⟨Z782,(R u128 Z1652 128),Z2654,Z4055⟩,⟨(R u82 Z1012 82),Z1955,(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4137 u120 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1329 82),Z2242,(R Z3897 u79 79)⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R u63 Z2396 63),(R Z3974 u79 79)⟩,⟨Z803,Z1763,Z2732,Z4073⟩,⟨(R u82 Z1103 82),Z2014,(R u63 Z3135 63),(R Z4157 u126 126)⟩⟩,⟨⟨Z389,(R Z1391 u123 123),Z2269,(R Z3917 u126 126)⟩,⟨Z700,Z1529,(R u128 Z2478 128),Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R (R Z2801 u120 120) u126 126),Z4104⟩,⟨Z1156,(R Z2063 u120 120),(R (R Z3201 u64 64) u190 190),Z1156⟩⟩,⟨⟨(R Z484 u2 2),Z1421,(R (R Z2323 u111 111) u125 125),Z3938⟩,⟨Z722,(R u63 Z1572 63),(R u98 (R u82 Z2583 82) 98),Z4038⟩,⟨(R u67 Z951 67),(R (R Z1900 u69 69) u97 97),(R (R Z2959 u123 123) u125 125),Z4121⟩,⟨Z1200,(R u98 Z2151 98),Z3412,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1214,(R u98 Z2160 98),Z3496⟩,⟨(R (R Z510 u66 66) u73 73),Z1427,Z2330,Z3944⟩,⟨Z735,(R (R Z1628 u64 64) u160 160),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4043⟩,⟨(R u67 Z962 67),(R u34 Z1916 34),Z2966,Z4126⟩⟩,⟨⟨Z185,(R (R Z1286 u73 73) u81 81),(R (R Z2219 u111 111) u123 123),Z3665⟩,⟨Z594,Z1466,Z2370,(R Z3961 u79 79)⟩,⟨Z787,(R u34 (R u1 Z1669 1) 34),Z2682,Z4060⟩,⟨Z1048,(R (R Z1983 u55 55) u167 167),Z3111,Z4143⟩⟩,⟨⟨Z315,Z1341,Z2255,Z3904⟩,⟨Z631,Z1507,Z2435,(R Z3979 u79 79)⟩,⟨Z818,Z1780,(R (R Z2748 u119 119) u125 125),(R Z4078 u126 126)⟩,⟨(R u82 Z1114 82),Z2031,(R u63 Z3140 63),(R Z4162 u120 120)⟩⟩,⟨⟨Z399,Z1398,Z2276,Z3924⟩,⟨Z705,(R Z1548 u126 126),Z2499,Z4026⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4110 u120 120)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2093,(R u128 (R u127 Z3296 127) 128),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z1230 u120 120),Z2170,Z3559⟩,⟨Z522,Z1432,Z2339,Z3949⟩,⟨(R Z749 u143 143),(R (R Z1632 u64 64) u160 160),(R (R Z2642 u119 119) u123 123),Z4047⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z2995,Z4130⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1297 18),Z2224,Z3774⟩,⟨Z607,(R Z1471 u157 157),(R Z2380 u126 126),(R Z3966 u79 79)⟩,⟨Z791,(R u98 Z1737 98),(R Z2699 u120 120),(R Z4064 u126 126)⟩,⟨Z1064,(R (R Z2005 u111 111) u119 119),(R u128 Z3116 128),Z4150⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1367 u59 59) u155 155),Z2259,Z3909⟩,⟨Z654,Z1514,(R (R Z2458 u64 64) u176 176),Z3997⟩,⟨Z822,(R u67 Z1790 67),Z2753,Z4085⟩,⟨(R u82 Z1121 82),Z2044,Z3186,(R Z4166 u126 126)⟩⟩,⟨⟨Z403,Z1403,(R Z2297 u173 173),Z3930⟩,⟨Z715,(R u63 Z1560 63),Z2525,(R Z4030 u120 120)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1852,(R (R Z2933 u59 59) u185 185),Z4114⟩,⟨Z1184,(R (R Z2114 u73 73) u97 97),Z3317,Z1184⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1248,(R (R Z2193 u59 59) u171 171),Z3613⟩,⟨(R u67 Z546 67),Z1439,Z2344,Z3953⟩,⟨Z779,(R u128 Z1648 128),(R (R Z2646 u119 119) u123 123),Z4051⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R Z3017 u126 126),Z4134⟩⟩,⟨⟨Z289,(R u82 Z1323 82),Z2233,Z3866⟩,⟨Z614,Z1490,(R u63 Z2390 63),(R Z3971 u79 79)⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2722 u55 55) u181 181),Z4069⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),(R u63 Z3126 63),(R Z4154 u120 120)⟩⟩,⟨⟨Z362,Z1381,Z2266,(R Z3914 u120 120)⟩,⟨Z671,Z1521,(R u128 Z2473 128),Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),Z2776,Z4099⟩,⟨(R (R Z1153 u55 55) u151 151),(R Z2058 u120 120),(R (R Z3198 u64 64) u190 190),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z420 1),Z1412,Z2307,Z3935⟩,⟨Z719,(R u63 Z1568 63),(R u34 (R u18 Z2551 18) 34),Z4034⟩,⟨Z948,Z1881,Z2946,Z4118⟩,⟨Z1191,(R u34 Z2134 34),Z3325,Z1191⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1268,Z2200,Z3639⟩,⟨(R (R Z561 u73 73) u79 79),Z1446,Z2359,(R Z3957 u120 120)⟩,⟨Z783,(R Z1653 u95 95),Z2656,Z4056⟩,⟨Z1021,Z1958,(R (R (R Z3094 u59 59) u64 64) u188 188),Z4138⟩⟩,⟨⟨Z300,(R u82 Z1331 82),Z2250,Z3900⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R u63 Z2398 63),(R Z3975 u79 79)⟩,⟨Z814,(R Z1768 u3 3),Z2733,Z4074⟩,⟨(R u82 Z1107 82),Z2016,(R u63 Z3136 63),(R Z4158 u120 120)⟩⟩,⟨⟨Z391,(R (R Z1392 u95 95) u123 123),Z2270,Z3918⟩,⟨Z701,Z1532,(R u128 Z2480 128),Z4022⟩,⟨(R u18 Z894 18),(R u98 Z1828 98),(R (R Z2805 u120 120) u126 126),Z4105⟩,⟨Z1158,Z2064,(R u63 Z3239 63),Z1158⟩⟩,⟨⟨Z497,Z1423,(R (R Z2325 u111 111) u125 125),(R Z3939 u126 126)⟩,⟨Z723,(R u63 Z1573 63),(R u98 (R u82 Z2586 82) 98),Z4039⟩,⟨Z952,(R (R Z1901 u69 69) u97 97),(R (R Z2960 u123 123) u125 125),Z4122⟩,⟨Z1202,(R u98 Z2152 98),Z3469,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1216,(R u98 Z2161 98),Z3498⟩,⟨Z512,Z1428,Z2331,Z3945⟩,⟨Z736,(R (R Z1629 u64 64) u160 160),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4044⟩,⟨(R u67 Z963 67),(R u98 Z1932 98),Z2977,Z4127⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1287 u73 73) u81 81),(R (R Z2221 u111 111) u123 123),Z3703⟩,⟨Z601,Z1467,(R Z2376 u126 126),(R Z3963 u79 79)⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R Z2694 u120 120),(R Z4061 u120 120)⟩,⟨Z1051,(R (R Z1984 u55 55) u167 167),Z3113,Z4144⟩⟩,⟨⟨Z316,(R (R Z1363 u59 59) u155 155),Z2256,Z3906⟩,⟨Z632,Z1510,Z2446,(R (R Z3980 u79 79) u126 126)⟩,⟨Z819,(R u67 Z1781 67),(R (R Z2750 u119 119) u125 125),Z4079⟩,⟨(R u82 Z1115 82),Z2039,Z3183,(R Z4163 u120 120)⟩⟩,⟨⟨Z400,Z1399,Z2284,Z3925⟩,⟨Z706,(R Z1551 u126 126),Z2511,Z4027⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4111⟩,⟨(R (R Z1180 u95 95) u119 119),Z2096,(R u128 (R u127 Z3297 127) 128),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z1231 u120 120),Z2175,Z3560⟩,⟨Z524,Z1433,Z2341,Z3950⟩,⟨(R Z750 u143 143),(R u128 Z1645 128),(R Z2643 u119 119),Z4048⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3001,Z4131⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),Z2228,Z3816⟩,⟨Z611,Z1478,(R Z2381 u126 126),(R Z3967 u79 79)⟩,⟨Z792,(R u98 Z1739 98),Z2700,Z4065⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2006 u111 111),Z3117,(R Z4151 u126 126)⟩⟩,⟨⟨Z336,Z1369,Z2261,Z3911⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1515,(R (R Z2459 u64 64) u176 176),Z3999⟩,⟨Z823,(R u67 Z1791 67),Z2755,Z4091⟩,⟨Z1126,Z2046,Z3187,(R Z4167 u126 126)⟩⟩,⟨⟨Z404,Z1404,(R Z2299 u173 173),Z3931⟩,⟨Z716,(R u63 Z1562 63),(R (R Z2537 u81 81) u97 97),Z4031⟩,⟨Z917,Z1866,(R (R Z2934 u59 59) u185 185),Z4115⟩,⟨Z1186,(R (R Z2115 u73 73) u97 97),Z3318,Z1186⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1260,(R (R Z2195 u59 59) u171 171),Z3632⟩,⟨(R u67 Z547 67),Z1440,Z2345,Z3954⟩,⟨Z780,(R u128 Z1650 128),Z2647,Z4053⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z3071,Z4135⟩⟩,⟨⟨Z293,(R u82 Z1325 82),Z2236,Z3895⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R u63 Z2392 63),(R Z3972 u79 79)⟩,⟨Z796,Z1746,(R (R Z2724 u55 55) u181 181),Z4070⟩,⟨(R u18 Z1087 18),Z2011,(R u63 Z3127 63),Z4155⟩⟩,⟨⟨Z383,(R (R Z1389 u95 95) u123 123),Z2267,Z3915⟩,⟨Z674,Z1527,(R u128 Z2475 128),Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2789,(R Z4101 u126 126)⟩,⟨(R (R Z1154 u55 55) u151 151),(R Z2061 u120 120),(R (R Z3199 u64 64) u190 190),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z421 1),Z1413,Z2309,(R Z3936 u120 120)⟩,⟨Z720,(R u63 Z1569 63),(R u34 (R u18 Z2561 18) 34),Z4035⟩,⟨(R u67 Z949 67),Z1886,Z2948,Z4119⟩,⟨Z1192,(R u98 Z2145 98),Z3327,Z1192⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1274,Z2211,Z3641⟩,⟨Z565,Z1447,Z2362,Z3958⟩,⟨Z784,(R u34 (R u1 Z1663 1) 34),Z2664,Z4057⟩,⟨Z1023,Z1963,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4139⟩⟩,⟨⟨Z308,(R u82 Z1332 82),Z2252,Z3901⟩,⟨Z621,Z1500,(R u63 Z2399 63),(R Z3976 u79 79)⟩,⟨Z815,Z1777,Z2736,(R Z4075 u120 120)⟩,⟨(R u82 Z1108 82),Z2019,(R u63 Z3137 63),Z4159⟩⟩,⟨⟨Z392,(R (R Z1393 u95 95) u123 123),Z2271,(R Z3919 u79 79)⟩,⟨Z702,Z1534,(R u128 Z2481 128),Z4023⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),Z2872,Z4107⟩,⟨Z1161,Z2076,(R u63 Z3240 63),Z1161⟩⟩,⟨⟨Z498,Z1424,(R (R Z2326 u111 111) u125 125),(R Z3940 u79 79)⟩,⟨Z726,Z1606,(R u98 (R u82 Z2587 82) 98),Z4040⟩,⟨(R u67 Z953 67),(R (R Z1903 u69 69) u97 97),(R (R Z2961 u123 123) u125 125),(R Z4123 u126 126)⟩,⟨Z1210,(R u98 Z2154 98),Z3488,Z1210⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
