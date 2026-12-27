import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1864825 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11511025036863824265240) (lf 57731273269289) (lf 10940039198)) (node (lf 3422740499) (lf 47834057990151) (lf 68727597867061) (lf 15369420854)) (node (lf 10671546511) (lf 62128917192783) (lf 3522871) (lf 126458870415456)) (node (lf 12684992683) (lf 120960977617098) (lf 3375481) (lf 12684992683))) (node (node (lf 4765048839) (lf 68723570860061) (lf 1630361895557480490) (lf 136350046027806)) (node (lf 47830836387863) (lf 13490512009) (lf 2039929) (lf 15704342586)) (node (lf 417827) (lf 8265082710607389065360) (lf 3490121) (lf 133057014022256)) (node (lf 62125695688721) (lf 139103322218715) (lf 85771570872336) (lf 62125695688721))) (node (node (lf 5033287691) (lf 1432176570965278750) (lf 132507057873069) (lf 15436374118)) (node (lf 13745439023113) (lf 120410416439435) (lf 139104597409980) (lf 16107724912)) (node (lf 1368103) (lf 14564368595) (lf 3440987) (lf 1368103)) (node (lf 1466419) (lf 1585320401323098192) (lf 138548129792016) (lf 1466419))) (node (node (lf 113811198713999) (lf 696397) (lf 132506990739632) (lf 11677769774)) (node (lf 120407194820747) (lf 14027432077) (lf 3522841) (lf 15369683030)) (node (lf 3825606697) (lf 66526426882073) (lf 3506535) (lf 3825606697)) (node (lf 16443187381) (lf 1892455) (lf 10940022812) (lf 16443187381)))) (node (node (node (lf 1597575) (lf 16711622839) (lf 136905372803303) (lf 10603749406)) (node (lf 10403111059) (lf 118211393167559) (lf 9150688575524852891828) (lf 133053121708086)) (node (lf 1302685) (lf 53331750395921) (lf 3277117) (lf 138553498501216)) (node (lf 15906250925) (lf 1810525) (lf 3473785) (lf 15906250925))) (node (node (lf 11208417415) (lf 12685058205) (lf 129758144512170) (lf 12214255651)) (node (lf 84022336846697872777953286) (lf 8560262142083443769480) (lf 1693419987324829752) (lf 16912449594)) (node (lf 1466531) (lf 1728595) (lf 3408207) (lf 1466531)) (node (lf 11879702701) (lf 139103322218701) (lf 100065222246416) (lf 11879702701))) (node (node (lf 13624270987) (lf 1515697) (lf 8855504637150434525356) (lf 16241680498)) (node (lf 10330573028832560988180) (lf 8634058123378647646346) (lf 3187075) (lf 117661569302606)) (node (lf 100617059377319) (lf 16443482325) (lf 3408225) (lf 100617059377319)) (node (lf 100617462112403) (lf 63229100089443) (lf 100065759117336) (lf 100617462112403))) (node (node (lf 96217938911367) (lf 1679561) (lf 64329148555347) (lf 131953073193006)) (node (lf 1286173) (lf 1504246261309063238) (lf 3195173) (lf 136353804124246)) (node (lf 15637749927) (lf 136903761928345) (lf 3441003) (lf 15637749927)) (node (lf 1499191) (lf 1612345298024710182) (lf 13087506460) (lf 1499191)))) (node (node (node (lf 1335443) (lf 4094124083) (lf 9150666052579048063176) (lf 119857371365406)) (node (lf 14161240211) (lf 118211393151111) (lf 2039991) (lf 1597498)) (node (lf 1286297) (lf 123709085573325) (lf 3178821) (lf 16242221170)) (node (lf 97318524510375) (lf 68725987057749) (lf 3219847) (lf 97318524510375))) (node (node (lf 1122313) (lf 16980091037) (lf 62129722712141) (lf 1597603)) (node (lf 118209782145171) (lf 43435877294091) (lf 2072701) (lf 14630469699)) (node (lf 1482915) (lf 63227623530515) (lf 3391829) (lf 1482915)) (node (lf 11879702673) (lf 8265136760400524181660) (lf 117657408552976) (lf 11879702673))) (node (node (lf 15944059559947) (lf 680003) (lf 1657386792527921232) (lf 100067235512366)) (node (lf 1269787) (lf 6241787981) (lf 3326211) (lf 126457662455886)) (node (lf 100617059360903) (lf 1540279456911474710) (lf 3514795) (lf 100617059360903)) (node (lf 1482805) (lf 827491) (lf 117657945423896) (lf 1482805))) (node (node (lf 7600770206283894702214) (lf 1876173) (lf 1666395641519685682) (lf 12214288438)) (node (lf 10478164998020038606860) (lf 114912858300559) (lf 3162407) (lf 15369715802)) (node (lf 129204361732267) (lf 1794139) (lf 3375473) (lf 129204361732267)) (node (lf 101717107859607) (lf 15503777959) (lf 123155772080156) (lf 101717107859607)))) (node (node (node (lf 4764803079) (lf 11584825526706189451290) (lf 1925227) (lf 126454441230366)) (node (lf 29139004497941) (lf 99135754527527676485877768) (lf 1892567) (lf 15033172026)) (node (lf 1843353) (lf 132506252353743) (lf 3260743) (lf 133056342933606)) (node (lf 96768768688270) (lf 68725987057693) (lf 3441021) (lf 96768768688270))) (node (node (lf 756688309946753158) (lf 483359) (lf 62129722466349) (lf 14630469667)) (node (lf 7896026205551489900690) (lf 99740291233316286277107722) (lf 1711436585126035516) (lf 1876163)) (node (lf 1482925) (lf 102158438020455122562727954) (lf 3473751) (lf 1482925)) (node (lf 11879653521) (lf 1585320401323098192) (lf 126453501706256) (lf 11879653521))) (node (node (lf 43431850270731) (lf 1728707) (lf 132507057856721) (lf 113261375242286)) (node (lf 87421711769747) (lf 14832738507) (lf 3547567) (lf 138552290541646)) (node (lf 8486322021408760414342) (lf 972895731106496662) (lf 3342691) (lf 8486322021408760414342)) (node (lf 4094074901) (lf 1876195) (lf 131951596797976) (lf 4094074901))) (node (node (lf 14026940559) (lf 47834058006599) (lf 66528306159701) (lf 117659958689846)) (node (lf 1302559) (lf 113813011087502) (lf 3162419) (lf 136354072559706)) (node (lf 1417261) (lf 1558296054712582170) (lf 3506545) (lf 1417261)) (node (lf 1515577) (lf 62129454243913) (lf 133051376877596) (lf 1515577))))) (node (node (node (node (lf 1138823) (lf 12416639157) (lf 66528037642313) (lf 95668115193886)) (node (lf 5570224147) (lf 56630151012359) (lf 139104933028021) (lf 126456051843126)) (node (lf 87421577519247) (lf 53331750412305) (lf 3211577) (lf 131956428636256)) (node (lf 11611234445) (lf 120960977617050) (lf 3408249) (lf 11611234445))) (node (node (lf 10134610055) (lf 68723570810909) (lf 130307900137643) (lf 138549069316126)) (node (lf 47830433718279) (lf 14564335817) (lf 1693419988130267224) (lf 16107044922)) (node (lf 811043) (lf 8855446076609906966672) (lf 3342667) (lf 136355548954736)) (node (lf 62125695672337) (lf 139103053766869) (lf 86871082516496) (lf 62125695672337))) (node (node (lf 5033385995) (lf 12685090993) (lf 139104127639725) (lf 16107044899)) (node (lf 31337759301653) (lf 129206509461643) (lf 139104597278908) (lf 16241942642)) (node (lf 56628540203047) (lf 14832804051) (lf 3539291) (lf 56628540203047)) (node (lf 63225878470707) (lf 15101305041) (lf 86871619387416) (lf 63225878470707))) (node (node (lf 96217938911371) (lf 11953940565911115726914) (lf 132506990543024) (lf 15369355310)) (node (lf 981871590655615122) (lf 15906611405) (lf 3522845) (lf 126458199326806)) (node (lf 7046897705) (lf 66526963769369) (lf 3539303) (lf 7046897705)) (node (lf 12685058197) (lf 1612345848116297798) (lf 95667980976156) (lf 12685058197)))) (node (node (node (lf 1204363) (lf 16711622837) (lf 132506789404841) (lf 13087522846)) (node (lf 12013723795) (lf 113812943986823) (lf 2040051) (lf 136351656640566)) (node (lf 1302681) (lf 62128917192777) (lf 3162431) (lf 15436914790)) (node (lf 15906349229) (lf 68725987057755) (lf 3506553) (lf 15906349229))) (node (node (lf 13355901063) (lf 16980091061) (lf 129207784521898) (lf 12215148598)) (node (lf 100615582834835) (lf 1663051) (lf 16712114361) (lf 13826023502)) (node (lf 1859747) (lf 50033618231379) (lf 3440975) (lf 1859747)) (node (lf 132503030849709) (lf 139103322218653) (lf 9664151568) (lf 132503030849709))) (node (node (lf 11476885643) (lf 12617973936) (lf 9298226494919463764140) (lf 16643981347)) (node (lf 10330573028832560988168) (lf 6241755211) (lf 3195139) (lf 119860592590926)) (node (lf 96218610196615) (lf 9003002018649834406036) (lf 3440993) (lf 96218610196615)) (node (lf 133602945179827) (lf 106993846205060452603936802) (lf 10201022488) (lf 133602945179827))) (node (node (lf 113810124955783) (lf 1745097) (lf 64329148424243) (lf 133052584837166)) (node (lf 10478020865789331144716) (lf 1504246261309063182) (lf 3260709) (lf 138552827412566)) (node (lf 15637815465) (lf 8265118743802991411352) (lf 3539307) (lf 15637815465)) (node (lf 3825655859) (lf 128108608413863) (lf 113260167282716) (lf 3825655859)))) (node (node (node (lf 1597587) (lf 4094124059) (lf 9150666052579048063144) (lf 123155906297886)) (node (lf 14161436819) (lf 8486466154191170060422) (lf 1990887) (lf 13825065018)) (node (lf 1286289) (lf 132505178595533) (lf 3195205) (lf 16644874360)) (node (lf 97318524477583) (lf 53332555767837) (lf 3375485) (lf 97318524477583))) (node (node (lf 13745036271623) (lf 1135011022027194524) (lf 62129722712109) (lf 13825761358)) (node (lf 100615985488007) (lf 58829979639883) (lf 1711436585663037532) (lf 14631329882)) (node (lf 1417385) (lf 63228026216531) (lf 3359063) (lf 1417385)) (node (lf 16174686383) (lf 9298154428528259072156) (lf 119856431841296) (lf 16174686383))) (node (node (lf 24740957921293) (lf 811075) (lf 1657386792527921200) (lf 11677417518)) (node (lf 50029859676187) (lf 7315496973) (lf 3350935) (lf 131955220676686)) (node (lf 127005875364007) (lf 1540279456911376406) (lf 3539297) (lf 127005875364007)) (node (lf 3825639475) (lf 860261) (lf 123155503644696) (lf 3825639475))) (node (node (lf 9346855575561) (lf 1876181) (lf 1666395090623021106) (lf 12214362166)) (node (lf 10478164998020038557708) (lf 114363102478534) (lf 3211559) (lf 126458467762266)) (node (lf 129204361715851) (lf 51133398278219) (lf 3441009) (lf 129204361715851)) (node (lf 12416639143) (lf 1044962122311188646) (lf 15369207836) (lf 12416639143)))) (node (node (node (lf 1543626759) (lf 1548349) (lf 1630362445917470794) (lf 128653464518686)) (node (lf 46731190542357) (lf 14027399367) (lf 1892535) (lf 827450)) (node (lf 1843345) (lf 132505178595473) (lf 3342663) (lf 136354877866086)) (node (lf 96768768655502) (lf 68725718556701) (lf 3506557) (lf 96768768655502))) (node (node (lf 900803498022609030) (lf 450607) (lf 110016824868412175078228012) (lf 14631067738)) (node (lf 7896026202252887867526) (lf 120410416455883) (lf 139104664527037) (lf 15436636262)) (node (lf 1876141) (lf 8929188018558074372242) (lf 3490135) (lf 1876141)) (node (lf 16174686377) (lf 193520556802136) (lf 131951059927056) (lf 16174686377))) (node (node (lf 43431850270727) (lf 1859779) (lf 132507057660081) (lf 117659421818926)) (node (lf 87421711769739) (lf 15906480331) (lf 3383707) (lf 119861129461846)) (node (lf 8486322024707295297670) (lf 1777753) (lf 3359079) (lf 8486322024707295297670)) (node (lf 12685058227) (lf 1908965) (lf 136349643374616) (lf 12685058227))) (node (node (lf 1204243) (lf 56630151028807) (lf 66528306159669) (lf 119858981978166)) (node (lf 1288046537603203086) (lf 1712209) (lf 3277107) (lf 138553095848026)) (node (lf 7315267629) (lf 1558295504352788506) (lf 3359091) (lf 7315267629)) (node (lf 66524279136281) (lf 62129454243881) (lf 136349911810076) (lf 66524279136281))))) (node (node (node (node (lf 1204359) (lf 12416639145) (lf 66528037642281) (lf 100066161770526)) (node (lf 5570453523) (lf 56630687883271) (lf 139104664330421) (lf 128655075131446)) (node (lf 87421510402190) (lf 62127843434513) (lf 3359035) (lf 133055940280416)) (node (lf 15906218155) (lf 120960977551514) (lf 3424633) (lf 15906218155))) (node (node (lf 11208351879) (lf 68723570745373) (lf 129207851638955) (lf 11677319203)) (node (lf 47832447000599) (lf 15638077641) (lf 1693419988130267192) (lf 16241279034)) (node (lf 1368227) (lf 8855446076609906933904) (lf 3457357) (lf 136355683172466)) (node (lf 62125695639569) (lf 139103053766861) (lf 10939924496) (lf 62125695639569))) (node (node (lf 10403045515) (lf 1548473) (lf 139104396091597) (lf 16107462768)) (node (lf 31337759301641) (lf 8043708269824413548682) (lf 139104060407996) (lf 16643981379)) (node (lf 88858040197222780681601030) (lf 16443416787) (lf 3318163) (lf 88858040197222780681601030)) (node (lf 92484965266054652776169490) (lf 15101272273) (lf 10939990040) (lf 92484965266054652776169490))) (node (node (lf 113810124955787) (lf 1679555) (lf 132506722107568) (lf 126455514972206)) (node (lf 981871590655615114) (lf 1695823) (lf 3440927) (lf 131955757547606)) (node (lf 11879653543) (lf 66526426767385) (lf 3309929) (lf 11879653543)) (node (lf 16443220149) (lf 1612345848116297766) (lf 100066027552796) (lf 16443220149)))) (node (node (node (lf 1335435) (lf 16711622825) (lf 136905372803241) (lf 113260301500446)) (node (lf 14161207443) (lf 127007083520135) (lf 2040039) (lf 138550679928886)) (node (lf 1302673) (lf 53331750363153) (lf 3350935) (lf 16107044965)) (node (lf 8707709976289488486540) (lf 53332555816989) (lf 3539321) (lf 8707709976289488486540))) (node (node (lf 13356032135) (lf 12684992669) (lf 1941613) (lf 475171)) (node (lf 100615985488019) (lf 50033081294923) (lf 16712016057) (lf 14362001475)) (node (lf 10773348927599370633250) (lf 63227757764691) (lf 3490127) (lf 10773348927599370633250)) (node (lf 11879702697) (lf 139103053717661) (lf 13087408144) (lf 11879702697))) (node (node (lf 13624369291) (lf 581699) (lf 9298240007367613317292) (lf 16644333688)) (node (lf 10330573028832560971784) (lf 7315497035) (lf 3260675) (lf 123159127523406)) (node (lf 127005338443943) (lf 1761367) (lf 3473761) (lf 127005338443943)) (node (lf 1089971177462849698) (lf 106994141370980030466244642) (lf 13087473688) (lf 1089971177462849698))) (node (node (lf 113811198697607) (lf 1876169) (lf 1666395641519816786) (lf 136351119769646)) (node (lf 10478164980977407000588) (lf 1504246261309030414) (lf 3309861) (lf 123159932829786)) (node (lf 8560118009301034123400) (lf 9150593986187843240088) (lf 3342701) (lf 8560118009301034123400)) (node (lf 31339772796951) (lf 15504007367) (lf 117658213859356) (lf 31339772796951)))) (node (node (node (lf 873787397950750854) (lf 3959840811) (lf 9150634525732254580904) (lf 10604027934)) (node (lf 7748434236364146507923) (lf 8486466157489704943750) (lf 1990871) (lf 14362001466)) (node (lf 1843357) (lf 123709085573321) (lf 3293509) (lf 16913309820)) (node (lf 96218744414351) (lf 68725987057741) (lf 3391869) (lf 96218744414351))) (node (node (lf 22541666230281) (lf 483383) (lf 68727060930637) (lf 14362001443)) (node (lf 118208171532423) (lf 50033081278475) (lf 1711436585663037500) (lf 15033172035)) (node (lf 1482921) (lf 50033618214931) (lf 3408215) (lf 1482921)) (node (lf 11879686289) (lf 9298167940976408625308) (lf 123154966773776) (lf 11879686289))) (node (node (lf 42333143965709) (lf 1630403) (lf 1657386792527724592) (lf 11677491246)) (node (lf 32437539397651) (lf 100344827939109294114947084) (lf 3449251) (lf 133054732320846)) (node (lf 127005338427527) (lf 14430134471) (lf 3162467) (lf 127005338427527)) (node (lf 7852171315) (lf 893029) (lf 15369175064) (lf 7852171315))) (node (node (lf 10035389073414974177288) (lf 1026937276964864194) (lf 2007157) (lf 13087719478)) (node (lf 14832607389) (lf 114363102478478) (lf 3309863) (lf 131956025983066)) (node (lf 783720904639398026) (lf 1558296054712647754) (lf 3457393) (lf 783720904639398026)) (node (lf 12282290327) (lf 1908841) (lf 126454307012636) (lf 12282290327)))) (node (node (node (lf 2617434119) (lf 33539064504349) (lf 1630362445917470762) (lf 131951999451166)) (node (lf 1237015) (lf 14564270279) (lf 1761463) (lf 1876026)) (node (lf 1008893188419813520) (lf 132506252353741) (lf 3375433) (lf 138553901154406)) (node (lf 96218677297294) (lf 123709890978005) (lf 3383707) (lf 96218677297294))) (node (node (lf 1138699) (lf 450591) (lf 139104396091627) (lf 15033172003)) (node (lf 7896026205551489900678) (lf 129207314784459) (lf 139104127525053) (lf 15705071722)) (node (lf 1876149) (lf 1744981) (lf 3359067) (lf 1876149)) (node (lf 16174686353) (lf 193520556802128) (lf 133050571571216) (lf 16174686353))) (node (node (lf 43433863553039) (lf 630857) (lf 132506789224625) (lf 119858445107246)) (node (lf 120407194837147) (lf 14832771277) (lf 3522833) (lf 123159664394326)) (node (lf 1384489) (lf 66526963769431) (lf 3424615) (lf 1384489)) (node (lf 16443154611) (lf 1941733) (lf 138548666662936) (lf 16443154611))) (node (node (lf 5570207763) (lf 56630687899719) (lf 68727329415253) (lf 123157516910646)) (node (lf 10671579287) (lf 62127843434573) (lf 3309875) (lf 15033213024)) (node (lf 7315365933) (lf 121510733373595) (lf 3424627) (lf 7315365933)) (node (lf 66524279119897) (lf 66527500755017) (lf 138548935098396) (lf 66524279119897))))) (node (node (node (node (lf 1335431) (lf 12416639129) (lf 108807751488355205353373736) (lf 10603675678)) (node (lf 10134659219) (lf 98531217785703672605851654) (lf 9298276040563618513076) (lf 131953610063926)) (node (lf 10671595673) (lf 62128917192781) (lf 3522875) (lf 136354475212896)) (node (lf 12685025453) (lf 120410617757850) (lf 3449251) (lf 12685025453))) (node (node (lf 13355835527) (lf 11658617006051033448476) (lf 129758144512202) (lf 11678277678)) (node (lf 47832447049751) (lf 15638143177) (lf 1693419988130136120) (lf 16643981370)) (node (lf 1400995) (lf 8855446076609772716176) (lf 3359055) (lf 138555109113976)) (node (lf 11215841098488869093392) (lf 139103322218709) (lf 95667175669776) (lf 11215841098488869093392))) (node (node (lf 11476787339) (lf 1548465) (lf 139104396091565) (lf 16241279011)) (node (lf 31337759285257) (lf 8634004080183119200394) (lf 3162371) (lf 16644595832)) (node (lf 88859811084653856798556166) (lf 14564368533) (lf 3375457) (lf 88859811084653856798556166)) (node (lf 92487031319405306755432466) (lf 123709823844560) (lf 95667712540696) (lf 92487031319405306755432466))) (node (node (lf 113811198697611) (lf 1745091) (lf 1990771) (lf 128654538260526)) (node (lf 981870491076804746) (lf 43435743043599) (lf 3178789) (lf 133055269191766)) (node (lf 12416524455) (lf 136903762026649) (lf 3359083) (lf 12416524455)) (node (lf 9002857885867424759956) (lf 1612345848116068390) (lf 10469457948) (lf 9002857885867424759956)))) (node (node (node (lf 1597579) (lf 9150418326558640242840) (lf 132506789159081) (lf 117658348077086)) (node (lf 12013756563) (lf 127008023109831) (lf 2040023) (lf 548922)) (node (lf 1843359) (lf 62128917192721) (lf 3547567) (lf 16108003440)) (node (lf 1433647) (lf 68725718605853) (lf 3187075) (lf 1433647))) (node (node (lf 7305658333200028598407) (lf 16980091053) (lf 68727060930667) (lf 1335354)) (node (lf 118208171532435) (lf 58829174317131) (lf 1121530463204868280) (lf 14362894422)) (node (lf 1384611) (lf 63228026200147) (lf 3342675) (lf 1384611)) (node (lf 97318524493969) (lf 139103053652125) (lf 113259361976336) (lf 97318524493969))) (node (node (lf 13624500363) (lf 614467) (lf 1974385) (lf 16912769148)) (node (lf 14564139161) (lf 5167996941) (lf 3293443) (lf 15369617486)) (node (lf 100616656707719) (lf 1540279456911474758) (lf 3490145) (lf 100616656707719)) (node (lf 1089970077883973778) (lf 8929260084949279064226) (lf 113259898847256) (lf 1089970077883973778))) (node (node (lf 113811198828687) (lf 1745101) (lf 1666395641519816754) (lf 138550143057966)) (node (lf 10478164998020038606868) (lf 114912858300615) (lf 3326245) (lf 14630559834)) (node (lf 1400875) (lf 9150593986187843141784) (lf 3285391) (lf 1400875)) (node (lf 11437233557518980268054) (lf 15504007335) (lf 119857237147676) (lf 11437233557518980268054)))) (node (node (node (lf 1105927) (lf 3959840795) (lf 9150666052578913616040) (lf 15369224222)) (node (lf 15944596496403) (lf 1646665) (lf 1990839) (lf 14630469690)) (node (lf 1253521) (lf 132505178595529) (lf 3342661) (lf 131956831289446)) (node (lf 96768768688294) (lf 53332555702301) (lf 3416479) (lf 96768768688294))) (node (node (lf 40133852274697) (lf 483375) (lf 68727060930605) (lf 14362632278)) (node (lf 118209782210711) (lf 99740291179273090748661770) (lf 1711436585662906428) (lf 15033983072)) (node (lf 1876137) (lf 63227757748243) (lf 3424599) (lf 1876137)) (node (lf 16174686381) (lf 1843297) (lf 15369109520) (lf 16174686381))) (node (node (lf 1171471) (lf 1663171) (lf 1657386792259289136) (lf 13087653934)) (node (lf 50031738724379) (lf 14027432139) (lf 3482023) (lf 136353267253326)) (node (lf 8486285992611741450374) (lf 14430036119) (lf 3309923) (lf 8486285992611741450374)) (node (lf 7852204085) (lf 958565) (lf 126454038577176) (lf 7852204085))) (node (node (lf 10035389090457605734408) (lf 1630279) (lf 68727597867123) (lf 113261912113206)) (node (lf 8117414155484147122316) (lf 114363102445710) (lf 3211569) (lf 133055537627226)) (node (lf 1053936882281627786) (lf 1558296054712647706) (lf 3482023) (lf 1053936882281627786)) (node (lf 828762948696850582) (lf 66528037642343) (lf 131951865233436) (lf 828762948696850582)))) (node (node (node (lf 4764917767) (lf 33539064438813) (lf 1630362445917274154) (lf 133051511095326)) (node (lf 47830433718291) (lf 15638012103) (lf 1117025763931635894) (lf 15435874362)) (node (lf 319523) (lf 132506252353737) (lf 3424585) (lf 136355146301546)) (node (lf 1450033) (lf 123709890977997) (lf 83572547584016) (lf 1450033))) (node (node (lf 5033271307) (lf 385055) (lf 132507057873101) (lf 15033720928)) (node (lf 1253401) (lf 129207314800843) (lf 139104597410012) (lf 16107044931)) (node (lf 1026919682631073954) (lf 102762974726248130400632852) (lf 3391835) (lf 1026919682631073954)) (node (lf 8855234388183685070992) (lf 193520556769360) (lf 136349106503696) (lf 8855234388183685070992))) (node (node (lf 96217938927759) (lf 696393) (lf 132506990739664) (lf 123156980039726)) (node (lf 120407194820755) (lf 15906513101) (lf 3277079) (lf 14362124374)) (node (lf 3825541159) (lf 53332287348761) (lf 3457383) (lf 3825541159)) (node (lf 12685090997) (lf 2007269) (lf 86871887822876) (lf 12685090997))) (node (node (lf 1812127763) (lf 56630687948871) (lf 68727597867093) (lf 12214640694)) (node (lf 10671579279) (lf 44535523123217) (lf 3326259) (lf 15369764960)) (node (lf 11879686315) (lf 120410684874907) (lf 3506547) (lf 11879686315)) (node (lf 66524279021593) (lf 66527500754985) (lf 10603487262) (lf 66524279021593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba221dc3d50875 0x94c1f147298602 0x48c1f2472b849a 0xa8c13a472d823e) (w 0xbe414d82f48e5f 0x1cce2ce855a8e63 0x1cd638083f70e0d 0x1c6c38083630bad)) (q (w 0x1ce62c385848e6f 0x1cee2c285870ae5 0x161c2a5473d88ae 0x1d061df873f8b0a) (w 0xfdc2514743894e 0x1d1e39985808e8b 0x16e2282c59d0a09 0x168a3a4c717061e))) (q (q (w 0x1514276474b861e 0x1d36131812d0a2a 0xe022afc4d70abd 0xb5c397474f857e) (w 0x1d462ce85708e5f 0x1d123a9c547077d 0x9dc17c473d8e7a 0x1d5e18783be8eab)) (q (w 0x17441c681070bd9 0xef41ae83630db6 0x163c27c4107877e 0x1b6e05b810489f3) (w 0x1d6614f83eb0829 0x13022adc7510ab5 0x1aa23a8c181030a 0x165c2a4475b8462)))) (q (q (q (w 0x1d7e1de875d8b2a 0x1abe35786370029 0x1d86328806f0ced 0x14b23b1c5510a9d) (w 0x8d4303452d8aa2 0x14f62ce853c8ecb 0x18ec00a47678a8e 0x14f42c9463b8d66)) (q (w 0x18fc35b80148d67 0x1a4431780148c7f 0xea41d382748c5f 0xea60a98196874f) (w 0x1ade366806f0cbd 0x38e072800b01c5 0xe02072c31104e9 0x12fa188c25704b2))) (q (q (w 0x14da3b4c3dd07be 0x139627285378b0e 0x1604299c59d0a65 0x1db625383530ed7) (w 0x9d424482df097d 0x19d431580148edf 0x19d629b852a8c57 0x151a1d2c3a504e9)) (q (w 0xef41a987718a66 0x1dd62cb85948ee7 0x4fa3bbc06f0209 0x1c54327866f0352) (w 0x193c0d6866e8c9f 0x1b8431b813e8c9f 0x1b8628882628c6f 0x1c561ee83df0981))))) (q (q (q (q (w 0x13ba3bcc1f50339 0xbb2269c12d09a6 0x2341c144ef8a4e 0x1df603181048ef7) (w 0x136e2a384db09dd 0xf02277c1b30495 0x43c2e9475d8eba 0x1e0606f80148eff)) (q (w 0x149a3c1c3a10705 0x1e162a385278b3a 0x14d429fc5970a7d 0x14e23c3c3770a6b) (w 0xd4c2afc3e70abe 0x1e2e12a82928f13 0x1e3630182390ca5 0x8fe11f82370c0d))) (q (q (w 0xb041c0478d8f1a 0x1c6419986f28f1f 0x1e4e1fb83e68f23 0x115a3cac6190c3a) (w 0x18741fb87950ab6 0x195c00a455b8c32 0x18cc00a46278c4e 0xf2430d46338d56)) (q (w 0x156c31046ab8c3e 0x55e09281568ab7 0x118c23082a50829 0x5240d6819a8f2b) (w 0xa8c15384648f2f 0xa8c16b83268f33 0x15d2151c2f705f2 0x1e6e22b84d789ae)))) (q (q (q (w 0x1e7632d835d0cd9 0x17c4384838f0dd9 0x9ac13783268f3f 0x1e8e23b84a68f43) (w 0x16042b3c59d0acd 0x4cc09c820e8f4b 0xaac19483868f4f 0x15f62c3857c8f53)) (q (w 0xf022bdc59d0af5 0x3741da459d8e7e 0x9941338311070e 0x12a23d5c25704b2) (w 0x13542cc47ad8b02 0x112a26ac585096e 0x1dd42c1444b87ba 0x1d5615587548b0b))) (q (q (w 0x139c3d7c58f098d 0x129a3d8c12d0002 0x11dc31047b386c6 0x125c37347b58c46) (w 0x125434447b78cf2 0x23dbc7b7093a 0x1e2a263c4c9098e 0xbd424d84c98536)) (q (w 0x2c16080bb05f2 0x6a40bb47b98006 0x4123ddc19b033a 0xac17b47b98f72) (w 0x37c3bd81048f7b 0x1ee607087b88ef7 0xbd23dfc0df0c7d 0x1f0617c84c98992)))))) (q (q (q (q (q (w 0x6720bfc17f02ed 0x1eee3dd8125024e 0x4d40dd82330495 0xc5c13a47c38266) (w 0x136626c85068f8b 0x109a283c477096d 0x7ec3d947c7857e 0x16761b1859d0f67)) (q (w 0xf3a3e4c09d0209 0x10aa3e5c12b07b2 0xbe23e6c04b009a 0xa9419047cf857e) (w 0x10aa3e8c46108c6 0x12a2024c0470092 0x12a23e9c3c10e7e 0x11d425f47d587ee))) (q (q (w 0x1f6621e84be8faf 0x1f6e33e84910e0d 0x1f76248848f0cf1 0x1f7e246848b079d) (w 0x1f8624b849b079d 0x18721d2c3a30749 0x77426147e38366 0x11b421687d68fcb)) (q (w 0xa241d2878e8faf 0x3c16082f906aa 0x6140c481988513 0x6040c3819886ab) (w 0xd561aa84c50fcf 0x6720b2c1650331 0x92a3f4c7bb0096 0xc5c17b47eb840a)))) (q (q (q (w 0x1fbe22d84488fdb 0x13123f8c3c90841 0xd2426247f3885a 0x95c12c83868feb) (w 0x1be436387808fef 0x1fe61fa84a88f03 0xa86150829f02d9 0x12e23fdc3a10f69)) (q (w 0xa408247fd885e 0x10bc22a47ff80d6 0x15762c3855c9003 0x9d2401c04505e9) (w 0x1bc17a439f873e 0x201e16c8382900b 0x1052404c0df0209 0x202e22f846302d6))) (q (q (w 0x106a1cfc39d073d 0x5cc0ce47d78fae 0x39618a80e4901b 0x52407c06f05f1) (w 0x14422e2c5cd0b8a 0x173613180010f5e 0x9d2097c12f0029 0xa84149431f863e)) (q (w 0x1ebe2a885788543 0x130a408c2bf05e5 0x201c1c348138742 0xd40ff80ca900f) (w 0x125424c83ce902b 0xab415a85cc879f 0xe0402682c6902f 0x6ec23048198706))))) (q (q (q (q (w 0xbac3c283b89037 0x207e217841a903b 0x20861a98771077d 0x173619a832b0b99) (w 0x12a218ec31d063d 0xfdc18fc3630e82 0x5960b2819c8e83 0xeea401c04d1005)) (q (w 0x148a411c3770ece 0x415b84d10a1a 0x1ebe3d7854e856f 0x20961df878505d1) (w 0xeea413c3630775 0x16562ca85970a92 0x194228bc51704c5 0x8f43014829847a))) (q (q (w 0x7ec254482b8ca2 0x14ee2a8853a905b 0x1944417c2350ca5 0xec0b64831892e) (w 0x180c24b88289067 0x140628785009053 0x39a41ac2fb08a1 0x9c17948378212)) (q (w 0x166c25c402785ea 0x153e1dd854f0aa2 0xa4e17980270525 0xef241cc10f0f19) (w 0x1d9c1de483b861e 0x1d7e3af84b8907b 0x15d42bb854d077d 0x163c288457588a2)))) (q (q (q (w 0xf8a288c2630aaa 0x14dc1a8483f87ee 0xaac14948418a96 0x145628a82629087) (w 0xefa422c73f0945 0x20fc33444db89b6 0x12fc337483f8cca 0x1ca613f8728908f)) (q (w 0xd3a424c2090ca1 0x96c3e5476b8ed6 0x73e09481ce8f97 0x12220adc12502b5) (w 0x95414a448987be 0x5d60938174852b 0xb120bbc12702ed 0x96419d42c584ae))) (q (q (w 0x566092815884b3 0x121a19dc3db0eb1 0x4a40e6448787be 0x73612b82c88253) (w 0xb1a164c3dd0891 0x95c39742c784ae 0x104e1ed84128893 0x105a208c3db0821)) (q (w 0xf74226441787b6 0x10561ed8414889b 0x5fa397c12b0fbd 0x4ac3f0417f824e) (w 0x4ae09583ce8eb3 0x101a15cc24f0571 0x4840e343cf87a6 0x48609081c4838f))))))) (q (q (q (q (q (q (w 0xce20a2c11f0289 0x47c0a341c584a2 0x51e1268286823f 0xf32126c1230795) (w 0xf743f742878246 0xf2e031880c8673 0x1ee21e6c64d0f01 0x954150440780ca)) (q (w 0xade12782b68543 0x1732127c24f102d 0x1da43b745cd84a2 0x133e26780008ed3) (w 0x2268c4d10001 0x133400044cb8996 0x1336273812c8003 0x4b2273c4e90259))) (q (q (w 0x13b409644e989d6 0x9062858240825b 0xa62131c51304c5 0x147c14c44eb8a42) (w 0xa6628e829889db 0xcfa16ac52505a9 0x13b219fc5970a62 0x15dc16a44ed8b0e)) (q (w 0x13ae2a884ea85ab 0x138226ec50f09b9 0x143c27144e18a1e 0x142e2c7855489c7) (w 0x902278c58f09e1 0x164426542418b1e 0x139e2c884e68997 0x1462131c59104c5)))) (q (q (q (w 0x15bc000450f8ade 0x13a62b784e88003 0x1452267c545099d 0x143427f45138a8a) (w 0x134628684d089ff 0x52092c1250029 0x49c00a41318262 0x14363008014824f)) (q (w 0x5228ac6410029 0x191400a45198c92 0x147e2f080148a3b 0x52290c64d0029) (w 0x1c09f40158b4a 0x36006813e800f 0x4fa008c011027d 0x94c126413f8c62))) (q (q (w 0xa1e1298286849b 0xa1a126c3d10499 0x5a419d428787a2 0x149612d872e8677) (w 0x4aa298c25b0eb1 0x1ae409f412b84b6 0x96e16f8338827f 0x145219cc60b0a19)) (q (w 0x1b0c28c450d8d76 0x1466360851c8a2b 0x148228ec5e90a3d 0x16b400a451f8d8e) (w 0x148613b82f2802b 0x14a22a2c76b0e89 0x8d442445518a7e 0xff41ff874c8aab))))) (q (q (q (q (w 0x13f626784fc87ff 0x189a2b7c3810cb9 0x15de0068011000e 0xd422c3c00501cd) (w 0xa0c176458f8652 0x1acc1bb428380b6 0xddc29a83508b23 0x165e19983610142)) (q (w 0x15da2d2c23d1091 0x16b6331820b041a 0x88406b8591096d 0x15562aa86528b23) (w 0x189a07dc4e501f5 0x109a272c0b3015a 0xd1426145e1885a 0x11360c2844c868b))) (q (q (w 0xd422f4c4270856 0x940924601814a 0x135626a84a68c63 0x19922b2c5130ac9) (w 0x191632886418936 0xf243a287a5103d 0x126c328464988ee 0x16461c785908c9b)) (q (w 0x10d621b84350e99 0x189a35cc27d0a2d 0x17a2313c0e101be 0x11dc42345e9857e) (w 0x79426246bb88ea 0x1b0e0f284888d83 0x131222fc3f508bd 0x15da361c4bf0d86)))) (q (q (q (w 0xebc13a45778cc6 0x10bc25943ad875a 0x1b1e126846e875f 0x1cbe23182a508c1) (w 0x19923acc7630775 0xba23b5c66b0926 0xfa2168c2d10596 0x6c268476f828a)) (q (w 0x6e17682e90082 0x11c41a881ed0c99 0x71400d852e88e3 0x20e1a783530106) (w 0x109a0f6c1ed0241 0xae215ec43f057a 0x10fe17682e90082 0xeba2cac595096d))) (q (q (w 0x13d408f43af88ee 0x13d642083ba823f 0x962326c22b0981 0xd3a3c0c3850122) (w 0x111436147a584fe 0x24416383848f73 0x1f7e40c82590016 0x109c21582e30899)) (q (w 0x1f86247865a889b 0x1d7a3f7c2090495 0x1f5a3afc3990442 0xe0c1c283290556) (w 0x203624886508faf 0x205e1b4836704e9 0x109a3c0c7810701 0x1d9c1bc481f8f96)))))) (q (q (q (q (q (w 0xccc3d247678776 0x210617d84628f4b 0xa1a423c2dd04e9 0x111c26045118a22) (w 0xa1c28584cc9093 0xdd415585209097 0x1486299853d069e 0x17a4226826f0f01)) (q (w 0x146c12e8146889b 0x10c03f84d1056e 0xd3c1ba8377003e 0x6140ba401f86a2) (w 0x146e22184c0856f 0x11322f4c35f0c01 0x1ebc22a444d857e 0x7e199801e8c03))) (q (q (w 0x207e15583e1103d 0x15da426c73f0775 0xec2427c22f0456 0xccc290485184d6) (w 0x7c40f83748a43 0x14f429984190666 0x1ecc3a28644803f 0x163e04e858e903f)) (q (w 0x151a3e2c3130f89 0x194200fc3bb003e 0x21141df4853892e 0x21561858403108b) (w 0x1ee22bfc53b0afd 0x9bc16447b984de 0x1d5c3d7845690af 0xccc1a84859861e)))) (q (q (q (w 0x2176199834e90b7 0x214a42fc3f708ad 0x213c125485383f6 0x218e084878c90c3) (w 0x20322a7c3990a9d 0x1d5a432c603047a 0x2032300c30f0c02 0x1652406c653046a)) (q (w 0x218c2f185958732 0x8943a648678436 0xc1c185840508fe 0x115422984b30972) (w 0x15342a484d70eea 0x15dc1cc81d10776 0x6e408981b50bc6 0x195433086010b4e))) (q (q (w 0x207a0dac19f0c4a 0x169c2e387570e7e 0x11c2183c1130222 0x10d424c865b065a) (w 0x129c11184050cca 0x1ce425b84a30e8a 0x152c299857b0eea 0xe641dd85470a92)) (q (w 0x11dc42a83070bc6 0xc1e31286550cc2 0xc1c238c8310cd5 0xd6c32f824b036a) (w 0xfdc39e41b58cda 0x219c23b84708e7b 0x19b41ad865f036a 0xcc40f58120836b))))) (q (q (q (q (w 0x13e4126846d08de 0x10d426984cd0ab2 0x6d60da866883d7 0xc3c11e87410c89) (w 0x44c08485a70c06 0x33e06785c703f2 0x129c1fb84770ed5 0xeec2a587390952)) (q (w 0x33c2f183990663 0x12e2067c1f906b6 0x142428b8227072a 0x5e427484d3086a) (w 0x1014201848108fe 0x81425484a70aee 0x19443ba87390406 0x8e411e85490a96))) (q (q (w 0x4242d386030eae 0x195433080e90226 0x6d2074c1f90c4a 0x19a4406866d019e) (w 0x10d2067c65f0cde 0x7aa0dac48108fe 0x88c11084050806 0x129c2518745044a)) (q (w 0x11dc25b83af0966 0x15243ba85470af6 0x1b1a0f5c54b0e72 0x1b8421a850b03a6) (w 0xe441ca8403085e 0x129c2518745096a 0x151c2bd8477096e 0x152c39c85490eea)))) (q (q (q (w 0x11dc18384b2844f 0xe460ff84a8860f 0x100c22b4395880a 0x125c335430b8616) (w 0x1944248866d060e 0x15243ba8603047a 0xcb421a43af8776 0x88c1fc83fb0bd2)) (q (w 0x12dc33586650cb6 0x11d4245848d091e 0x198424884af0ca2 0x151c29986250caa) (w 0x42c2e385490eea 0xfd430081090bc6 0x4342d3830f08ae 0xeec2a684d7075e))) (q (q (w 0x1daa111c24b033e 0x88c336830707ee 0x4342d3830f08ae 0x19a4125819f075e) (w 0x15243ba854d09ae 0x19bc32f80cf0776 0x7c226865c819f 0x109c15587290cb2)) (q (w 0x149433586650cb6 0x198c245848d091e 0x149c33486250caa 0x12a200fc3bb0a8e) (w 0xe540da840310a6 0x19ac414810b0b8e 0x199c00f866d060e 0x219c25c842d085e)))))))) (q (q (q (q (q (q (q (w 0x1dd439c80cf0436 0x19841dd85490a96 0x197c33486250caa 0xd7c3f0401f8cde) (w 0x33e432810b0b8e 0xd8c2e3810b0f19 0x197c00f80cf0cda 0xe6443185e2803f)) (q (w 0x7e32f866f003e 0x7e433783310cd1 0x42c103882a819f 0x1554067866c8447) (w 0x19b2067c65f003e 0x42407486030b4a 0x19a406783990bc6 0x33e337865f003e))) (q (q (w 0x33c1b185550cd9 0x197c00f82230b8e 0x15341fb879a803f 0x179406e867a819f) (w 0x10d206ec3990716 0x1312074c403080a 0x34315422384b6 0x16a2183c6810022)) (q (w 0x6cc0cb43318606 0x11c61c68822875f 0x19f2183c007060d 0x5640ce447f877e) (w 0xccc3c3416582ca 0x41c33e448190ba 0xe140488380820f 0x13e60bb81968123)))) (q (q (q (w 0x2102284c7390945 0x1d8c25983c1085a 0x142e2c1858b0eea 0x1eb22aac06f05ed) (w 0xb5c0e645a58a66 0xd3a322c55505f2 0xb1229ac37b0a6a 0xb16215842905b6)) (q (w 0xdba16dc78505d5 0xc1a1b6c36d04d6 0x1f7434543078d02 0x1b1e1b1835f06df) (w 0x562394c0610335 0x1d1c1f3473f87e2 0xd5c05d47478952 0x5a40ac43578056))) (q (q (w 0x1e160a681968ed7 0x1e1e2d483030cf9 0x19443b0805f0661 0xba416684508663) (w 0x15c42b0852d05fa 0x5040ce42fd8e66 0x1eb61d283828f37 0x1d76187875d0ff9)) (q (w 0x112c22d81850331 0x4cc0d5879488b7 0x1f8605788088357 0xe1c1c28343108d) (w 0x4cc0bb429b8536 0xd0e3dd816502b2 0x1eea3fec1650096 0x4940ce480982a2))))) (q (q (q (q (w 0x95c407480d824e 0x3843df425584aa 0x10ac15b842684af 0xbe414d82f4856f) (w 0x20043d783c08537 0x1ebe16e83268783 0x94e12983d10f61 0xf4623c847b0e99)) (q (w 0x1efe06f808d0209 0x2006001800b0175 0xb2240fc4750e89 0x20a612584c10312) (w 0x1fb22c2c5850969 0xd143d6428b8516 0xd163fb826b0746 0x129a3f6c3170f15))) (q (q (w 0xd8c26a450b8a16 0xf2420e482b88ee 0xa7e14f878a9063 0x1ec2420c1db039d) (w 0xbb2028c05100a6 0xc042d747b184fe 0x214e1828456908f 0xefa2bac3010ae9)) (q (w 0x10a216dc30105b6 0xc0417548558882 0x20f641e837890c7 0x1c28a4865871a) (w 0x1a433c711001a 0x5da434c1ad0352 0x21ae12581970302 0x1a7400680070c5d)))) (q (q (q (w 0x18ac11a862e90db 0x1a5c11a867a90df 0x18163b2860490e3 0xbaa3b2c23b105d) (w 0x65a2a8c3790aa2 0x340038127024a 0xd74411482f827e 0x65c022863090e7)) (q (w 0xccc41140458332 0x8f411c86708c63 0x21d6008886c847b 0x81c11e810b0c09) (w 0x21e611e860490ef 0xce2417c011105d 0x4430b8007001a 0xd24244487b8c2e))) (q (q (w 0x129243ec4c50982 0x129621783f70b0a 0x118423282df0895 0xacc181886490ff) (w 0x129a441c0d71103 0x14c416244a7909a 0x16461998590858b 0x21ca426c73307c9)) (q (w 0x1fd424448738666 0x221622381aa8feb 0x121a443c30309b5 0xc3c36944878fea) (w 0xe342fe47f58606 0x220434b45fd8716 0x1a8434985ab0bce 0x222e06880e11113)))))) (q (q (q (q (q (w 0x18bc06880df1111 0xff428848899116 0xf9c1f483330656 0x14ac29f855d06ee) (w 0x154417682ad0a52 0x211c1df451184fe 0x68430045298eae 0x154644086668a7f)) (q (w 0x1d02423c3050e81 0x197c3348881861e 0x19b42e385a70cca 0x88406e875c9117) (w 0x1a3433e85e50b52 0x37611a86870d0a 0x1d76034806310dd 0x21b64368235060d))) (q (q (w 0x223634c838d0bcd 0x4418382350d39 0x224621e8460911f 0x562449c0690331) (w 0x65c0b388958932 0x8dc32882491126 0x20aa449c49d046a 0x1a12415c2210732)) (q (w 0x1184448842d1062 0x159c39c84a907ea 0x1552418c5470a96 0x11940cd86770676) (w 0x194417d83310606 0x20c4415868c912f 0x22043438897077e 0x5bc24c87b70d06)))) (q (q (q (w 0x16a433e83631126 0x924086810f0bca 0x8dc2e4868b0212 0xd3443b81f9046a) (w 0x562415c48f093a 0x6640cb806902ce 0xfd444886a89063 0x1ce43d984a908ee)) (q (w 0x5dc18183bf0a96 0x1d9403780630d26 0x11dc285489386c6 0x10f42f386a90732) (w 0x1e5400181770212 0x224c0cd816702b2 0x1a7c44086a31062 0x7e424a84990d4a))) (q (q (w 0x19c43b2869d0f4e 0x123c3538363093a 0x59e43b882b0b96 0x1a8c44084990d3d) (w 0x1d940fc81670366 0x123c353849d0ce2 0x59e43b882b0b96 0x59c285c10f0d31)) (q (w 0x4342d541679056 0x520b3c82b02ce 0x56034805f00c6 0xb1e1c38807058d) (w 0xe6418184770b39 0x20ae18183be8ecb 0x1b3436584710bd5 0xc1c11d85ac9063))))) (q (q (q (q (w 0xc1e106820b0412 0x19642f185510cbd 0x1bea2a8c5a70cba 0x16b62fe85ef0732) (w 0x17f613f84930d05 0xff417685270531 0x173214cc2ff006e 0xb2217fc2b5055a)) (q (w 0x9fc44343fd85c6 0x225e05288209127 0xece134826b0765 0x130a2d6c5ad0f3d) (w 0x7841fec4c107fa 0x1e7e0aa819a83c3 0x226601180290335 0xb741d383a50761))) (q (q (w 0x21521d3c349075a 0x9a419243ad82e2 0x11c0bb43238646 0xfdc22943258336) (w 0xd3c33a82e890ab 0x74c04081ec8ceb 0x10f436087d88103 0x13041d384c483a7)) (q (w 0xe9e0db872e83db 0x1812360c31d078d 0x8ac27747d98922 0x226e30282030f1a) (w 0x1b41ce80910671 0x204417c80e500ce 0x39615f86170c16 0x172a1cec79d0cbd)))) (q (q (q (w 0x196a305c6a706c2 0x124424e866d06c2 0x17423cec6510b8e 0x1b7244ec5c9093a) (w 0x183c3748363021e 0x43c33e489f893a 0x1b1e43c86c71143 0x188244ec89d113e)) (q (w 0xd7c1b08707021e 0x227e11a8239113a 0x170c2ed835d0efd 0x8d411c889d113e) (w 0x124436385c88eff 0x105a363c2350efe 0xd842e942a5854a 0xd7c383441786ba))) (q (q (w 0x174220bc4170bb6 0x4922edc6dd06c6 0x1ba23bfc0df01c2 0x92a2edc4170bb6) (w 0x65a44ec1a9045e 0x42c363489f808e 0x18841ae860e9147 0x4643098491093a)) (q (w 0x228c11c86050d8e 0x8b4114887a8c0b 0x227e44f819a8d8f 0xccc42d857f08e5) (w 0x5ac0b4819a8aff 0x664115822282d7 0x52c1aa8177000e 0xbec41e42238f76))))))) (q (q (q (q (q (q (w 0x1bc40782f70556 0x228e13f8820907b 0x9d23f9c7f308a9 0x9bc1b548a5890a) (w 0x229e40081cd04d2 0x14c2292c3d90a49 0xf64095453187b2 0x96e0c4825a8257)) (q (w 0x22121ecc02d0e7d 0x1d7443c473f8276 0x21b6447886c8ebb 0x2062091c12304a5) (w 0x9cc1a242538622 0xd161ea843484e7 0x6d2074c3d301d1 0xf4c1ff41b587aa))) (q (q (w 0xa6613d829887a7 0x2f21eac3110fbd 0x6aa05cc0b9000a 0x1bc32240bd8276) (w 0xa661b282988357 0x2e608681170171 0x9fc181805d05d9 0x48402184fc86cb)) (q (w 0xdd403f80a303aa 0x216c239846d06ee 0x73203fc3c90666 0x21d21bac04d06fa) (w 0xa6405443ff8d3a 0x7400085cd09be 0xab415983730a22 0x34406f867b056a)))) (q (q (q (w 0x19fc31486730472 0xd3c1a9807b046a 0x9fc176852b0a6e 0xe1c08340018c0a) (w 0x12541558001021e 0x149c2a3848b0d16 0x14ac29b834f0652 0x124c341827f05da)) (q (w 0x8d43db86050d12 0x1814087847e8003 0xe6c1a2401d846a 0x21e42a3801c8153) (w 0x93e195824e820f 0x16e02d828105d9 0x124c34184010edd 0x155c2768299850e))) (q (q (w 0x133c01b827909e6 0xad4344824f0996 0x35c41183790666 0x181411b8883071a) (w 0x14f433f86290ce6 0x19f408585c90e66 0x152c08485e5021e 0x4342d4805b003a)) (q (w 0x41c293823510f2 0x15c3e4424f80f6 0x1332156c8871042 0x3c4076817d03b2) (w 0x91c3e88686856b 0x1a3409684c10872 0x11bc283847508f6 0x10b415a82170426))))) (q (q (q (q (w 0x2054370805505aa 0x1234344868b065a 0x1064249824d100e 0x15ec33f86290ce6) (w 0x16a408585c9021e 0x153408485e5021a 0x1dd42a984e309c2 0x1a0c43c801d0a92)) (q (w 0x14cc1a88557046a 0xe0a109c605020e 0x27416382130712 0x1efc08284c7099e) (w 0x19cc02b805905ce 0x149c02d82e50c52 0x9e403d800b020e 0x21c406f82ad04fe))) (q (q (w 0x16a4087867d049e 0x181443c8235021a 0x423c868a8427 0xe4c04d833f091a) (w 0x16a408585c90c0a 0x1794087867d021a 0x21e400e85490212 0x41c29382eb046a)) (q (w 0x3cc10884728003 0x1d424980c10d12 0xabc16582cf049a 0x131c26785570dc2) (w 0x15ec33f86290ce6 0x4342d4810b0b92 0x138c26e81090bca 0x1a0c43c801d0aa6)))) (q (q (q (w 0x41c29382eb046a 0x2441c480ec8423 0x10c01f80750182 0x1ea41a880010422) (w 0x1a0c10982eb0556 0x37c156827904fe 0x181403d824f10e2 0x19f408585c90a66)) (q (w 0x137408485e5021e 0x16c00e855309c6 0x8d443c810d0b52 0x1a2a000c1070a4e) (w 0x7442468051072a 0x6cc43480770d0e 0xbc0cd8031033e 0x1a0c070886f02aa))) (q (q (w 0x27c13b827f020a 0x18141a8834f013a 0x19fc31486730d02 0x179408585c90a66) (w 0x1ce42a984dd0212 0x16a402d801d0a96 0x1d740838527021a 0x8d411b86510002)) (q (w 0xa34154403f90f2 0x1dc26283a50062 0xe5407480510d1a 0xdb4196842d07ea) (w 0x1a2422a84570d16 0x1a1c19181d1091a 0x6cc12388690926 0x18140aa819b033e)))))) (q (q (q (q (q (w 0x19cc34082370ca2 0x1724087867f0c52 0x179408685a90216 0x154c26e82350212) (w 0x152c39c854d09ae 0x2443c834d003a 0x69421e86868087 0x1f2c2668077084e)) (q (w 0x76410f80c10d1a 0x3c4076875f08ce 0xb4416682cf038a 0x19fc20c843f04c2) (w 0x4342d4810b0b92 0x4242f2810f0cfa 0x742a984e309ba 0xba4155837110f2))) (q (q (w 0x149c00d852f0a46 0x8d43398629020e 0x57c0b183e68183 0x1cc10e84cd019a) (w 0x26c07680ef00a6 0x1a1415786e10726 0xba402c84c70182 0x1a0c13f88871042)) (q (w 0x344070886f0086 0x19fc31486730c0a 0x19f408585c90e66 0x138408485e5021e) (w 0xb9400e855309c6 0x21e408685a900b6 0x43ae81070a4e 0xfc11a82370ca2)))) (q (q (q (w 0x2ec021868280e7 0x1cc156810504fe 0x43c33e810b0c0a 0x16a402d834d05ca) (w 0x1d740838527021a 0x8d411b86510002 0x1a22039c03f10f2 0x27c19b83530bfa)) (q (w 0x14cc302803f00e6 0x21e408585c9020e 0xbfc1bc403f846a 0x19ec1c680d71046) (w 0x19fc3148605007e 0x1794087867d0a7a 0x4342d4805b0212 0x41c293823510f2))) (q (q (w 0x217414c8688807f 0x1ccc29982371106 0x152c27681090bca 0x6c2ac8037003a) (w 0x221c02c84cb09e6 0x149c08685a900b6 0x27c3148673020e 0x181401f82791042)) (q (w 0x42c2e4810f0cfa 0x1dba039c23510f2 0x10c34184010792 0x10fc15680e110de) (w 0x13cc03988710106 0x27c00d84cb0a46 0x20841a784ed00b2 0x97c01b8279110e))))) (q (q (q (q (w 0x43ae803f04ba 0x8dc328860500b6 0x14cc29386290ce6 0x42c2e481070e66) (w 0x43c33e810d0b52 0x21e400e854b046a 0xb7c190400185ca 0x1a1c0d9846508c2)) (q (w 0x9ec27683f507f2 0x19e201fc29705ca 0x1a0c021c0010932 0x42c2e48037007e) (w 0x43c00e854b0b52 0x19443028879021a 0x1d3201bc235046e 0x3ac1c9839702fa))) (q (q (w 0xfe06a809701da 0xdba021c2350085 0x115c021868307ee 0x19440cf81b30d0e) (w 0x742a684d7046e 0x10e43c82350002 0xbac01f80590245 0x514166805507ca)) (q (w 0x133409684f10a26 0x214c2ba84790346 0xfdc3a281fd0506 0x1a2c3418847072a) (w 0x8dc3ee87b70932 0x19fc31486730c0a 0x172408387330a4e 0x19f408685a90216)))) (q (q (q (w 0x138c08485e5021e 0x1ce42a684d70aa6 0x19e443c801d0a96 0xde01b82350002) (w 0x99416e87690465 0x1cbc231813504de 0x1ce3ca80bd0fa2 0x1f5c0b780ff0331)) (q (w 0x220c1e48871083a 0x1a3425e843d0d0a 0x1a0c039842d0ebe 0x12543ee87b70932) (w 0x41c2bd85670d02 0x43c33e810d0b52 0x92c17281090bca 0x433c81670086))) (q (q (w 0x194401b868710f2 0x18c2000c235046e 0x10e1c6803781ae 0xf9201bc605006d) (w 0xc2c340838792 0x2743c581050137 0x9dc15588210e62 0x19ec06b883d06f2)) (q (w 0x19f4083853d0c0a 0x1d8408485e5021e 0x433b8493092a 0x1edc11b865110f2) (w 0x1a1a060c23508ce 0x3360cf81b310be 0x88c06e845b0f29 0xbdc15f837d0576))))))))) (q (q (q (q (q (q (q (q (w 0xb40a587ff101e 0x43c08686810c0a 0x1a0c066819b0212 0x742a684d70d16) (w 0x43b086510cee 0x35611a8879046e 0x1dfc1a182bf0535 0x3340cd80d501d3)) (q (w 0x1a2c34180c1080e 0x1a0424a848b0926 0x742a684d70216 0x19dc43c82550ec2) (w 0x8d411b86510002 0xa243f0886e8183 0xf4c42240ed90f2 0x26402a805308d6))) (q (q (w 0x3bc0788219065e 0x3b433d80d71046 0x1a34115882f0296 0x92c10d87e70a0e) (w 0x1814345849f02ce 0x141431486730d02 0x16a408585c9020e 0x1794087867d021a)) (q (w 0x1dd42a984e30212 0x304344801d0a92 0x6640b7819b0d06 0x433b88790ec2) (w 0x14e11a82370ca2 0x1a12074c25501d1 0x203c15582bf0fe2 0x21c420380e9005a)))) (q (q (q (w 0x14c3ee848f006e 0x1a040cd819902de 0x19f408581070ace 0x1d8408485e5021e) (w 0x1944000867710f2 0x1a0c0608689046e 0xdf41114053846a 0x203c17b87ff01ba)) (q (w 0x6441ec81590852 0x43c08686810c0a 0x10b40d687610212 0x67c0d9868708aa) (w 0x42c0008677080e 0x1a0c066868b091e 0x194400e854d09ae 0x37643c8235046e))) (q (q (w 0x101c06e87c70f75 0x123c216803710e2 0x1a1c34584550fba 0x14c0cf81b3019a) (w 0x19f408586830f96 0x135c08485e5021e 0x21e43b0801d0a9a 0x8dc32880010cee)) (q (w 0x14e11a80c10d12 0xbe422a83ed0bc1 0x67c0d982bf0d0e 0x153426b819b0f76) (w 0x8dc3288761003a 0x19e401b8871080e 0x4242f280c10d12 0x433b810f0cfa))))) (q (q (q (q (w 0x14c24c810b046a 0x10c43a640cd90f2 0xc2c22a81d10866 0x6cc0d4868710da) (w 0x19fc3148673033e 0x1a140a6854d09ae 0x20541f8880f057e 0x4342d4810b0b92)) (q (w 0x154c270848d0d16 0x2741a8832d003a 0x21c40aa877f020a 0x19f408485e5006e) (w 0x3343288255021e 0x433b82370ec2 0x1814083853310f2 0x126433c80c10d12))) (q (q (w 0x92a074c23500a6 0x6640bb81810f4e 0xfc440782bf01d2 0xdc4388407019a) (w 0x14c24c848d0cf2 0x19f408580c10d12 0x1d8408485e5021e 0x1944000867710f2)) (q (w 0x21ba029c235046e 0x21e424c8155080e 0xb415f880e8183 0x33643c886f02ee) (w 0x372074c289080d 0x33406a81990a4a 0x21bc32883550182 0x19dc1cc868d01d2)))) (q (q (q (w 0x21c43bd86810216 0x19f408485e5071a 0x8dc0008761021e 0x21e40298389046a) (w 0x91c3f986868183 0x3040cd819f0366 0x14c1c483990d1a 0x153426b80010ec2)) (q (w 0x42400e867d0bca 0x21e411b8651021e 0xc3c4504001846a 0x6c40d985a90d0e) (w 0x8dc328819b003b 0x14e000823510f2 0x21e4086810f0f0d 0x1daa060c001046a))) (q (q (w 0x19f2066c02d07d6 0x43408785a9061e 0xbdc06684650d0e 0x30433b800105f6) (w 0x740298879046a 0x8d411b865110f2 0xcc4450401d8002 0x8dc43c8001003a)) (q (w 0x20bc2bb4001846a 0x119423183db0316 0x162c1cc8758803b 0x19b422384a90cde) (w 0x81410482030aee 0x4302823703f2 0xc44421841a80a7 0xdc2a3865d0ace)))))) (q (q (q (q (q (w 0xf2432d86050776 0x512060c2370cca 0x15741f283e30042 0xa4c155841b0ad2) (w 0x1974131831109e6 0xf24060838d0726 0x125c24e86650cd6 0x126c333815d081e)) (q (w 0x19bc25e843d109e 0x14c125821b0a9e 0xc0c184830d0cb2 0x19542d3865f0bc6) (w 0x411a86050cc2 0x10b423283f50212 0x8dc086810f08c6 0x18c27c402185f6))) (q (q (w 0x92a029c7970292 0x20bc060c2030456 0x14e223843d00a6 0x35636c83030b81) (w 0x3762d083030bd5 0x374076c2210a9d 0x5da06ec60501aa 0x108c0278107830a)) (q (w 0x1bc402819902bf 0x5f6248841482c7 0x1f6c23b85850945 0x8d430284970e0a) (w 0x1c2421683f50002 0x164c39983e68323 0x17c41108190838b 0x14c0b180dd0e12)))) (q (q (q (w 0x118c1ed842d0042 0x434087810908ca 0x3b2010c2fb0002 0x227c08340dd8c0a) (w 0x7cc12540ed832e 0x407681490d8e 0x188c06e85df0f1a 0x92a083c239085a)) (q (w 0x76641781918406 0xa4a108c6170d8e 0xce42118013093a 0x103c0368067032e) (w 0x8443cb81490816 0x41c18184410c1a 0x3742ef81130b46 0x118c21684650002))) (q (q (w 0x8431182fb0f1a 0xa7c17941078472 0x8c24d849d00e2 0x92c11981db03ee) (w 0x814101882e8427 0x227c2118212842f 0x1b02109c19b032e 0x87613588110766)) (q (w 0x183c25c827f0389 0x4360849d0712 0x11941fa82390c2e 0x8743068463085a) (w 0xcec20a826b054e 0x88419c80130922 0x8cc09a86230bbe 0x18640a881410496))))) (q (q (q (q (w 0x185c10b821302a6 0x423284630882 0x1220e2c2390f1a 0x7140b981990a62) (w 0x112a0e2c78d0002 0x10540c5821d84d2 0x88e0f984910496 0x1e3407681530292)) (q (w 0x46c08a81c50002 0x119411c81070c26 0x41e17d802108c6 0x226c0768149105d) (w 0x118c0838447087a 0x8e4010878d0c2e 0x5f2010c2fb0002 0x1564143410782a6))) (q (q (w 0x1ccc00d87a507d2 0x1dcc2a385270a66 0x1dfc082417d8772 0x20143f6880e849b) (w 0x40fa819a849f 0x1fbc3ca425d820a 0x66409d81850fce 0x97e0cd81530f2e)) (q (w 0x197c156827f0c81 0x196c086810f0b4e 0x84302823704ba 0x1e5212ec0010db6) (w 0x17ac06e842d0922 0x43c08486d90d9a 0x85c417824b0456 0x66c3cb825f02a6)))) (q (q (q (w 0x8dc12e86590d9e 0xccc364425d8002 0x127436a86cb1062 0x125c06c80df021e) (w 0x54406886050c66 0x66402580010336 0x5f4382426184ba 0x1e44199827f0c8e)) (q (w 0x1d7c375425184a2 0x1e92131c5ed0dba 0x150438087050a6e 0x94612883771046) (w 0x17bc376875f0df5 0x39c2d6807b04a2 0x1dfa128c0d10c0a 0x10b413182510f56))) (q (q (w 0x8441787950456 0x125c0a881530282 0x40f9824b0922 0x9c4190801c84a3) (w 0x92c128813d04da 0x434000823703e6 0x43c02581770832 0x97c1308109093a)) (q (w 0x40cd81990f2e 0x12a4336425184ba 0x92c1fa81f90412 0x5d40c2818108c2) (w 0x9860008605046e 0x10b4223875f0cdd 0x12441c8866c84df 0x3c404b809900a2))))))) (q (q (q (q (q (q (w 0x8bc337839901de 0xc84170818d0436 0x1184231872f07ea 0x1984312800104de) (w 0x154c27185c70caa 0x149c02d854b0e72 0x197c30283bf0a8e 0x8dc2d3865b0cb2)) (q (w 0x126c3ca405b8042 0x11840b48491031b 0x53c43042718cc6 0x10f42a8862703e6) (w 0x9c4216875f0cde 0x197c06880210002 0x9c608682370bc6 0x15da130c04b04c1))) (q (q (w 0x73a13cc2050406 0x7dc0ed8497011e 0x9c402d82790496 0x42c2f180d10002) (w 0x1ce413080fd021a 0x8430283bf0a96 0x424e82370cbe 0x9741288109021e)) (q (w 0x118439c87f880b7 0x19b41df826f0a96 0x18140fc820904f2 0x8dc2f180210002) (w 0x4cc0c5818c811f 0x94611b86630002 0x8dc331818d0001 0x2431387f684bb)))) (q (q (q (w 0x196c01b865d074a 0x19ac35d849d0712 0x97409a8233092e 0x94433686630e5e) (w 0x43c32f808f0496 0x8dc00081090bc6 0xf8c3aa841a84a3 0x126c33386650792)) (q (w 0x19bc24b843d0cd6 0x128c128842d0ebe 0x151c2b387330bc6 0x4241df854b0e72) (w 0x43c32f80210c0a 0x8dc336800100b6 0xca4199856e84bb 0x106c10a82ab08e6))) (q (q (w 0x19941e4865b083a 0x19ac24d8667093a 0x19bc24b843d097a 0x411b842d0ebe) (w 0xefc2a3857b0ace 0x124412e42158c0a 0x92c10a846107ea 0x4242f1865f011e)) (q (w 0x8dc000810f0042 0xcec22c855484bb 0x984211887e84c3 0x124424e8795049e) (w 0x1e5c0cc8233027a 0x4240a8815304be 0xf74230424f8336 0x8ac127426187b6))))) (q (q (q (q (w 0x98410b882f0496 0x16c12e879704be 0x1d7c36c405b8002 0x151c29382eb0bd6) (w 0x19d2127c605077e 0x93c35b870104fe 0xaac09880950652 0x8dc162842b0f56)) (q (w 0x1a403780570c0a 0x4298849b00c6 0x93c111887e849f 0x6543ca842d04c6) (w 0x12740fb849b0922 0x40411581db03c6 0x92c087810901fe 0x8400081390406))) (q (q (w 0x41a0cac26100b6 0x62c0cb84610e5e 0x65441780010302 0x126c05e410784c2) (w 0x11040f980ec83c7 0x41c125820903c6 0x9840008195105e 0x125c2488072820f)) (q (w 0x42411980530936 0x4cc102824b021e 0x1bc02f8107026a 0x14e130805b0002) (w 0x118412883f51089 0x92c248866d042a 0x178c0108605011e 0x8dc02980010212)))) (q (q (q (w 0x8dc029810f0cbe 0xeb4076879480a7 0x85c24d853103e6 0x8e430b805b840a) (w 0x1ce00080530f1a 0x62c0c083a90179 0x54c0a48794811f 0xbc42988426817b)) (q (w 0x41e44f819b00e2 0x8c0fb84971081 0x5dc0838023800a 0x66c0cb889f00f2) (w 0x23c30b8463017a 0x119418c8070820f 0x128c30983f50236 0x16643b18739077e))) (q (q (w 0x187c3da84b50b36 0x10f43118023092e 0x18140cd889f01da 0x10b410d86210042) (w 0x1e34039824b020e 0x62e11c800100a6 0x21fc18c804900e1 0x1ce425183f508ca)) (q (w 0x1f2c3da84b50b32 0x86c31086050c3e 0x184c08d815302a2 0x20bc44d86230ebe) (w 0x177c083842d0c2e 0x23c0c581490422 0x84000878d0496 0x12611c805300e6)))))) (q (q (q (q (q (w 0x11940e2821d0829 0x1d7c309811b02a6 0x185c417889b0c46 0x8442ef8107085a) (w 0x92c047818b0292 0x14c01080010f1a 0x183a0cac0730472 0x14cc24e86110f4a)) (q (w 0x108c2c983390122 0x1ed40cc84b502e6 0x183424b861f0092 0xb7c18c83c30896) (w 0x188c3af8613032a 0x84441785df1136 0x54c0a481510c32 0x23c083842d0316))) (q (q (w 0x1814039824b0436 0x8e430b80210002 0x424880530f1a 0x126217841c8043) (w 0xda029c27f0559 0x196c32e8037871a 0x8dc2f1865f0cd6 0x14a43fa85ba80e7)) (q (w 0x12440004107877e 0x9fc2af87a48317 0x71624d8000832b 0x78e1a7846907c5) (w 0x1ce429b855d0e8a 0xc1413f82ed0a56 0x1adc38387050dba 0x181411b87350b6a)))) (q (q (q (w 0x31c079421180ae 0x218c16985eb00ea 0x140c155843b0402 0x139c21383890ada) (w 0x10b40bd84bf09a6 0xf5c23a81d702c2 0x1cb4254845108ae 0x8d430283f70e8a)) (q (w 0x1d618784b10832 0x1d436b88930dd1 0xc0417640758c0a 0x1d42d785b104fe) (w 0x149c39984d70e72 0x15342a584dd09c6 0x84408385530a8e 0x15c0c580210c0a))) (q (q (w 0xaac1c386f280eb 0x1c042fa82db006e 0x1d438c86d10dc6 0x1c0a03ac0570c0a) (w 0x1b4c37287171126 0x24c03a80c78b76 0x7dc0ed8233039e 0x404087810901fe)) (q (w 0x84302805f00de 0x14c40cd8057038a 0x86c000849d092e 0x65c125818102ee) (w 0xafc3084075913e 0x10b42ef8427006e 0x135c3da84510462 0x1d5c187854d108a))))) (q (q (q (q (w 0x1884010861d0c0a 0x7da049c18b0472 0x86442d81c1013a 0x150c2a084d90a6e) (w 0x20ca080c0010c0a 0xaac17983150822 0xccc06b810106f6 0x5bc15080e50c22)) (q (w 0x4542ef81190436 0x8c03880930c26 0x18841fb85a30336 0x1864010861d0316) (w 0x187c24e860f038a 0x65c0c08177092e 0x4298824b113e 0x1842080c0750472))) (q (q (w 0x188c3da844d0b22 0x177c080887b0456 0x1c40498613022a 0x66c01185310b46) (w 0x65c125818102ee 0x183c24b861f113e 0x18841fb8001093a 0x1864010861d0316)) (q (w 0x24e11c81c500ea 0x184c13f830109b5 0x24c394811b0c1a 0x1d430e86190c1e) (w 0x71401086050472 0x424e819b00ae 0x159c024862280eb 0x186c24385810ea2)))) (q (q (q (w 0x6040c284a90d56 0x186443d83f702e2 0x181411c861d0c42 0x1260b7818b0042) (w 0x1b5c37488930b7d 0x41c2a587390faa 0x84302810f0422 0x1c72049c0570316)) (q (w 0x11dc080c385074a 0xdc3a182ab0de6 0x17d4009830f05b6 0x1c6436886e30e02) (w 0x1c2c38d850d0b72 0x15c0c586050126 0x31c07f8109021e 0x43c191836d0552))) (q (q (w 0x1a40378039052a 0x80c209804900be 0x1d40fc8877040a 0x227c02b8497093a) (w 0x4302819b032e 0x1260e2818b0042 0x3f405b80530dc9 0x17e18180010c0a)) (q (w 0x9fc1fb85a506a5 0x24e18088a280eb 0xc14309811b0b45 0x140c10040b78602) (w 0x75c42540c789ce 0x152c39c8745044e 0x1c741fb8726842b 0x1b4c3d886e4843b)))))))) (q (q (q (q (q (q (w 0x1b7442e86ec8447 0x1c143bb849d01be 0x158424b80ad0a76 0x9dc02783e7024a) (w 0x9542aa88050332 0x16d418286cd0d6e 0x181411b87350e02 0x54c0a881410316)) (q (w 0x43408780010092 0xe342d9422785f6 0x1d8c3bb83bb01be 0xf9c0928561015a) (w 0x20140cc8277009e 0xfdc03782550aaa 0xc3c2df85af0b42 0x181411387490602))) (q (q (w 0x5440a0818b0042 0x424000804902a6 0x1c82113c2fb021a 0x1b9437a8037092e) (w 0x2b43bb849d01be 0x20140cc804f0a32 0x1c0c2dd87f500de 0x8417d82270bee)) (q (w 0x43c000804902a2 0x1322113c10d0212 0xe34432883d0556 0x34424e80df0dea) (w 0x93e056806f0eee 0x1274372827f02f9 0x5043028883071a 0x54c38b86bf0c86)))) (q (q (q (w 0x15c111417d8002 0x1bd406f8105093a 0x2b412786d302fa 0x54c38b815100f6) (w 0x4242fb80010092 0x151c293810d0b76 0x840878703077e 0x412111c2270c0a)) (q (w 0x1b92127c77f00be 0x11c40be8335093a 0x1b4c12786f501ae 0x54c38b81510c0a) (w 0x5f62dd87030002 0xbe439886db0f15 0x664127c04f0096 0x1464007806302fa))) (q (q (w 0x54401085f70446 0x43c000804902a6 0x88e113810d0212 0x1bec37b81eb0df1) (w 0x219431c86b10dde 0x12043824251877e 0x17e212ec6dd0dda 0x151c2f685ef0a42)) (q (w 0x16b412e83bf04a2 0x9ac1d884970d86 0xbbc3c5816304d2 0x43c0c5860504ee) (w 0x34411182270212 0x12743e082ab01be 0x93c09280ad020a 0x54c03782550332))))) (q (q (q (q (w 0x58e000804902a2 0x9762f8883d0bdd 0x1c241bc86b30a0d 0x94438386ed0e0a) (w 0x92c2d6821b04ba 0x9b410b84970d86 0xc9c0b884230762 0x15540d582d70f42)) (q (w 0x37c3e082ab02c6 0x2b408280d1093a 0x9540cc824f024a 0x62c010860500de) (w 0x4024815302a2 0x89c0868109021e 0xcb428b41638446 0x13ac382801b069e))) (q (q (w 0x31424b852d0a76 0xf9c3c4856105fa 0x1b3436e827f0e8e 0x1ad437e87010ba6) (w 0x181438387350c7a 0x1b42062c07b0002 0x16e43c880df055a 0x1ccc299834f0f26)) (q (w 0x16520d5c3bf0a8e 0x93e302822108ee 0x15c17582ab0202 0xdc37980df020a) (w 0x4c38586d10e32 0x151c2938001015a 0x12fa080c605077e 0x93c36586d9074a)))) (q (q (q (w 0x1b3c36a842d006e 0xfdc13f847508a2 0x4c0d581010e8a 0x152c39c854d09ae) (w 0xab2080c605077e 0x1c9413f87a5079a 0x40438d86d70b7e 0xc8c14a82a90016)) (q (w 0x43401c80210826 0x151c299836d0292 0x54424e80c5077e 0x43c085822302c6) (w 0x1240a0800102a6 0x125c11386050316 0xac421d41018002 0x1642b683c905d6))) (q (q (w 0x125c09184d30dce 0x11440fe817b036a 0x9ec14183e508ae 0x1d141fb87930e82) (w 0x1b2437485b1072a 0x1ab436f85d10dc6 0x135c39c81010c6a 0x15342a585270e66)) (q (w 0x127406283bf0a8e 0x5040c5860500f6 0x43c000804902a6 0x88c113810d0216) (w 0xb4c01f40c582c6 0xf423c84cf0a2e 0xa0c1eb86af0dce 0x80424e86c904f6)))))) (q (q (q (q (q (w 0x139c27b8503034e 0x5840eb812d09a6 0x115c22884a902f6 0x1ce43c9872b0e5a) (w 0x138c293873309ae 0x151c2a6854b07ae 0x8dc1df88450aa6 0x5440a082350c0a)) (q (w 0x1b7201fc3f70002 0x12743714101893a 0x48e000804902a6 0x48c01f849d0dd1) (w 0x4024818b0202 0x58c1118227021e 0x93437c403f818a 0x18c4518037013a))) (q (q (w 0x1b5c3838725001e 0x544302871b0a3e 0xd42080c00102a6 0x11a401e84cf013e) (w 0x173c36a8633025a 0xf5c0bd816103ae 0x1cac396827f050a 0xf9422b84510952)) (q (w 0x14cc1fb87930e8a 0x153426b85470e66 0x1eb201ec54b0e72 0x1c743bf81050b1e) (w 0x18c01b824f0de6 0x1c2c2868719001e 0xefc2a38533007a 0x54c0a881410c0a)))) (q (q (q (w 0x95c082403d8002 0x6543c486ed013a 0x1b34382821104fe 0x40401e87350e02) (w 0xd3414a836d0552 0x104c0a08605007e 0x54401c818b02a6 0x402481490216)) (q (w 0x58c1918223044e 0x3140878021021a 0x17b201ec001092e 0x1ccc3c9827f093a) (w 0x17ac2f883bf0a8e 0x58c01e85fb0bea 0x43c08482270446 0x54c0a0818b0c0a))) (q (q (w 0x21ea01ec0010092 0x2274125803f8456 0x7e40da8623018b 0x115c254827b02c2) (w 0x1ccc26b87390f26 0x15d42a3854d0a96 0x50430283bf108a 0xfdc2ff86090292)) (q (w 0x54c30c818b0c42 0x187405b80010092 0x40611c803d0042 0x201fc89d007d) (w 0x1042674123893a 0x14b409682e905da 0x158404f80a303fa 0x1e243a381a3034a))))) (q (q (q (w 0x183c13f855b0f26 0x46c2e185a30246 0x2dc08086130232 0x18240a086050c1a) (w 0x18841fb86150bfe 0x1240a986190316 0x8401e861d0002 0xe0c30840418472)) (q (w 0xca41c4838f01a2 0x1441a780f301d6 0x28c06184e30a76 0x1e242b18561013e) (w 0x17fc30486050f26 0x7f40ff83f70c2a 0x28e11c86230c42 0x43da84970c3d))) (q (q (w 0x2a425b40b78472 0x1d142c18775096a 0x188c051827d016e 0x7f4125821b007e) (w 0x50430281f903fe 0x18742ff86090292 0x18640c586210042 0x170c000804902a6)) (w 0x177c08d85a30232 0xfe01e8239022a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491003),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,788217355763310608),(13,8296332496021207130562548075782162),(14,72845455328595368381579310),(15,1135039062526509102),(16,16174678075),(17,6973698022810101866631),(19,114363102478471),(27,4243188036150669828125),(30,96768768598075),(31,8301827562916821819449),(32,113261510254651),(33,34760196392146838867107869),(34,7158129430352400441490),(36,96768768655419),(40,16616688715103144019930474951534026758),(41,3225284443646134414323884120203281),(45,74962293173672968984068271),(47,4868172015449975877723613750059025),(57,73148277209932465138008123),(58,299615645461891783585207615510),(63,2268352339660451890939053325606752926706107784534572679193),(64,1378133375638200343),(65,13208386729564038815782),(71,74962292998031483535220909),(72,120960977551507),(73,34155954870290006558760982),(77,119857237680263),(91,1135043456143368251),(92,117659959222417),(94,614091105974070521880817033383),(96,139100503318704),(98,76471347285174173375381534),(99,247605237042488134778759692312),(102,128106460790951),(103,13023946313723175108656),(106,9298086833846011830353),(110,563009333559255069),(113,119857371906203),(114,581899828622088310364711403550),(116,626466576730726689790940528779),(118,1067481766359851174),(125,1544751716363321358),(131,12987588805061455388760),(143,14905428604010761609222),(144,11289668611578937106450),(146,873790146729820294),(147,873792345753075846),(148,133053122248883),(149,1859799),(150,14905419600110310195234),(151,873791246241448070),(152,873797843311214726),(159,107214464712872),(162,10846928735012546469894),(163,12027736546106405347334),(171,1035923583082487942),(172,1035927981128999046),(173,1035927981531652230),(175,15906463915),(178,8486322025257252274310),(179,14429921439),(181,128104850071694),(186,95669055742090),(187,128654404575370),(190,21925022523850686874433403267207648506364897484829),(191,128654740119690),(197,2039867),(198,74962293209725405503029416),(200,103366375415984),(218,2535600817311215543840439949131810),(226,1892411),(227,11289920815357093109778),(230,1053962173263995018),(231,133052988022930),(233,1139543212648267957),(236,68915708518061078327165096),(240,76473413581726355199271084),(241,7261949424459492655176995520045126),(245,480499473734255572127530993747382554083357),(246,76473265980763713637466300),(264,2765621836168825406437007861366617216622788667),(265,188590438368640120674766964630503246944974941464002704),(266,17727301639055691894818904069719120591751415621222476504432674),(267,8412548564159745613996),(270,9298276032309361516649),(286,1490975),(287,1294383),(288,1751932144508583966),(295,4612231017210728374301),(297,8634067138824709456076),(298,113812541137055),(299,8265127720761850642528),(300,1089988771796639890),(301,130307833077937),(303,8892154899028581392526),(304,16175112368),(313,1139531116543705242),(316,833266548055834670),(325,1085481323139809415),(330,1035945575865442438),(333,68916852324294334302339214),(336,569517102945257209550647640198),(337,72543814295617704243101838),(338,1117024664621293736),(342,3225284441832413639001165600964625),(347,1058470170803421322),(348,12175328519691929477130),(350,1085496717980950733),(356,1080994218401956012),(387,136901614223532),(392,14765744323),(398,8892357587952331268290),(399,4464580493530641137689),(401,1080987069898670224),(402,8633868956249298919590),(412,711649014735487006),(417,70730646769481062093504646),(418,2535581007851665260734022372622370),(427,896316391606640786),(434,100949106403997718168330257),(438,1117015867454570648),(442,1053963822531436699),(458,13872496541112807530521),(462,9150593984535890436142),(463,8412728729038447247554),(466,9335079443522806939842),(467,132506990485677),(471,132502896591014),(480,309519165923789313520106602544),(485,1058442130840871051),(486,74959267578856266007511130),(487,13282196226605859799080),(488,20106946762926914808466907235166257186),(490,599233709292125307270466224332),(510,9335151511563211866284),(511,98967590600762),(515,8080637788415165923467),(521,1117024664621465768),(523,1117015863091470423),(548,1026940026280878283),(550,623994928667413969166757707983),(559,132506990542953),(576,34760011924706101771681818),(579,9150688575525389566132),(580,1117027414004367540),(594,309521584107542001946609549368),(595,4464634536726975152184),(614,14315123789751604543522),(615,14942159955973048975366),(616,15089733908562725388294),(617,15089887040847405711394),(618,37783396497491139636985912),(619,3481969),(620,3547451),(622,3547409),(624,3547417),(625,3547421),(626,6752292044734167334958),(627,14499591230488700059682),(628,14794739135668052885538),(631,132503769120943),(634,3579082729849721864214),(636,8633868956249298878602),(639,3350835),(640,3547447),(643,14020088512500852293692),(644,1896081971361939544),(645,10671095866),(646,1035908187906162790),(647,3285319),(650,1089951383434608754),(651,15052993570294320398402),(652,1080944184179867760),(653,1139544861915447469),(654,702641815480746012),(655,1116972981198831736),(656,1022601344229814078840305811543),(659,3383631),(664,1859767),(665,3383639),(666,27506309415048039130251290),(667,3449175),(669,3514711),(670,3383643),(671,4169450602750334590993),(674,299616552525258930575983132742),(679,4612172460519363936285),(682,936862535235526815),(685,5030631862443535406965795980623902),(686,3449191),(690,13318999627365622546498),(691,3383659),(699,810743601982406702),(701,3383667),(702,3449203),(703,34760233285634986286137366),(706,1697925786780926012),(714,4612208489316382900253),(715,299616249518986732073845473305),(718,36574286124867379909812249),(738,684627416971264024),(749,1117015867252736089),(756,12618009843415447429145),(768,4169450602750334599185),(770,729147),(773,1116976276444995642),(789,819735405792378934),(791,80273610948666),(795,963869287847886934),(797,981864992377716826),(799,1008886590141939808),(804,309521584070648513799190675530),(806,139104597409973),(807,1135006074023149614),(855,963850593868234838),(860,1010190205586466055113014829122),(877,968374535870169230),(906,16980418748),(919,132506990485680),(920,113813011112078),(921,3383655),(922,9150621011627119288416),(923,9150621011629736509529),(924,3449209),(925,3088753),(926,36574286196931021798768688),(927,9335169526511208620205),(928,36574175471427284195803161),(929,4464634536726706651192),(930,13872496542763753201752),(931,36573843430029008950460454),(933,5829819707767476854814),(935,1058466873409683663),(937,226505905602640),(939,1585329197751664657),(941,103914385932346),(945,3514721),(946,2535600816706162203105429503025169),(947,3579082731499056349210),(949,1049465169229701254),(950,36574286084332233813327894),(952,2892119),(953,29319845722928921377816598),(954,3416445),(955,932341340804694166),(956,824254950485975182),(957,990912325216264334),(958,788217356300238987),(959,8080547694432385982598),(960,8929215044004330766538),(961,1139534415481421978),(962,1040428282691272873),(965,1035945575462789254),(966,1425566),(967,990912328639307915),(969,13208413754460270542886),(970,74962293209726508034556072),(971,100617059377294),(972,132505715417264),(973,96218677100583),(974,783709904019308590),(975,1040428282691043463),(976,1080987070167130256),(977,13872514559911175847992),(983,8855446083207178027152),(985,13872496542762679066649),(986,9298275992726473170974),(988,9335169527061703000269),(989,1053938531213361290),(990,936862532081139847),(991,986404327542382734),(992,8486466158039661658246),(993,1135039609597927580),(994,8892357580805304344770),(997,16242229475),(998,129207784136843),(999,1058466322848465038),(1000,72846488503903778604712080),(1001,36573843403009611417649208),(1003,7505387898412236316570225952514146),(1004,16711401502),(1005,123153356161078),(1009,797233351916126238),(1010,1139531664621740211),(1012,1053938531213467790),(1013,103366375375017),(1015,136901815623856),(1018,1080977166776803345),(1019,14698438810),(1021,614086269717349195008330063902),(1022,70730646769481062965952646),(1023,932336942758183047),(1024,963870386017198219),(1025,114363102093451),(1026,936862535503962271),(1028,8633900481444676976775),(1029,74962293209726508034818248),(1030,7158124910807975280774),(1031,932356186829086879),(1032,1058466322915647686),(1033,1139544861244612796),(1034,84629271881429188815798289),(1035,9187505488733100589209),(1037,132506990739625),(1038,29319845722925073020043278),(1039,13873054991866326212696),(1040,3579064714900986707990),(1042,3579064711052628934726),(1043,1585333595798208537),(1044,76473561182725832682471608),(1045,1585320401054588945),(1046,13872496536165005320217),(1047,8412526042313250930856),(1049,4706014259679983407852216439144582),(1050,1657439569421631592),(1051,981872140344246410),(1052,1843374),(1053,1585329197751697425),(1055,886437612163795121346842247214),(1058,4464634540575601393744),(1060,1139544862318100653),(1062,1860043827621675046),(1063,1139514621251878958),(1064,8265136760399987286172),(1065,13577312602188029493265),(1066,13577348635934797389872),(1067,1080994218402029740),(1068,4169432588351825117201),(1069,12618090910408166268950),(1070,12618090910408166268998),(1074,3579078221851175133210),(1075,8929034874177625145458),(1076,1026919682966675591),(1077,8633904985596274983050),(1078,100067639132328),(1079,100065357152390),(1080,14631223386),(1081,36574249231379233229168666),(1083,1515673),(1084,1491102),(1085,810742502202261534),(1086,9335169527061367193780),(1088,36574175471427282584936465),(1091,3579064710502268674062),(1092,4746593926611233867846538387791930),(1093,5030631862445970800566977033601070),(1094,1008892084679827514),(1096,1139543212648366256),(1098,968373986718441606),(1099,29319698144468883112124441),(1100,96768768532615),(1102,139100570378413),(1103,96768768655499),(1105,31133418919791602235465750),(1106,76473598022154291630325941),(1107,4746638510286554749374024478032023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1864825,get4 s1864825 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1864825 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186c1c780e50c21 0x2dc11084a509aa 0x18143a382770c46 0x28e11c862107ee) (w 0x28c0a481f30189 0x50408a85df007e 0x1240a986190316 0x8401e861d0002)) (q (w 0xbda01fc0410472 0x28e17d85a300c2 0x9dc3b183bf0eae 0x8e425487470b16) (w 0x28a054c3f70c0a 0x1e4c1df875704ee 0x16042c587330ec6 0x2132051c6050472))) (q (q (w 0x10bc21b8547042a 0x8841cc80dd0776 0x115a05bc3f70c0a 0x170c26b81170e96) (w 0xeec1ca81610a9a 0x18140518399016e 0x8e430a85ff0c12 0x6d2051c0a907ee)) (q (w 0x135c3c9845104fa 0x21142a3854d0e66 0x170c187875703fe 0x177c08981110b46) (w 0x7e406286230146 0x181401f86130152 0x17fc30481490282 0x18640c5862107ee)))) (q (q (q (w 0x1874000804902a6 0x10411c8021007a 0xfc24e860e807f 0xf60008239007a) (w 0x42c086849b1115 0x843c680011072 0xfe11b818b007a 0xf2421886b9107d)) (q (w 0x199432a86610cd2 0x109c02781748083 0x10433380498852 0x115c216817b09a6) (w 0xfdc3a2847908a2 0x1274332866b0cb6 0x1ce424d8531092e 0x15342a5873309ae))) (q (q (w 0x7f418787570a8e 0x197c2e385a702ba 0x42c086822f109e 0x4302824b1072) (w 0x189401086690f1a 0x62c01e866d0cc2 0xfe01f81f9046e 0x512020c10f003d)) (q (w 0xfc02040a389e6 0x8dc010803d0f1a 0xf612184c08043 0x1244335824f0cd9) (w 0x19bc0008237092e 0x178c41c865f007f 0x10611b878d0212 0x7da054c06b0515))))) (q (q (q (q (w 0x55c09880b78392 0x195c20384e50152 0xabc33340c3893a 0xaac0708517056e) (w 0xab404f801b065a 0x9fc451834f104a 0xa5c06186590606 0x19ac32d8073074a)) (q (w 0x1042988497093a 0xeec2a385270a66 0x189433186050712 0x71433286550cc2) (w 0x42441c865f0cae 0x6dc13c81bb0aee 0x840de85a70002 0x8dc3c6810b0b8e))) (q (q (w 0xf5406182748037 0x125c24e8485088a 0x195c33184c3098a 0x6ec2bb81d304f2) (w 0x12740394041836e 0x20e40e28041092e 0x8412380010212 0x6c11b878d0216)) (q (w 0x178c41c865f007e 0x6e11b878d0212 0x115c1fb84910cd9 0xc3c3ab854d09ae) (w 0x181432f810d0b4e 0x1e34010819f0002 0x6c33481c50cca 0x6e3c6810f046e)))) (q (q (q (w 0x203201fc38d0ecd 0xafc3bd87e902a2 0x2cc406404186fa 0x1de43bb4073815a) (w 0x20140378803009e 0xdc02085b28187 0x1cc3bb81090b42 0x12742de85b10186)) (q (w 0x9540378001092e 0x840d885a3100a 0x6c42d7801b0472 0x6c010830f0602) (w 0xc14366404185f6 0x6c408780c58b6a 0x6c01080010186 0x7da061c04105f6))) (q (q (w 0xccc29a40dd8406 0x95c0a887e881d7 0x34407586ed057e 0x1cc13b82ab0eee) (w 0x31412a8555100a 0x1c0438282110dba 0x8430281b1021e 0x126c02082fb0036)) (q (w 0x424e8491092e 0x1fec30840c38186 0x14ec2c0885d0e8a 0xa742b08733078e) (w 0xbdc13b878b07ce 0x7240fb81410326 0x80c17d8605000a 0x18340d681a910f6)))))) (q (q (q (q (q (w 0x840d885a3060a 0x187c02086130036 0xfdc24e860f092e 0x126c30c84910c42) (w 0x3ce11c80c30002 0xb0415f88090671 0x19c19c410185ea 0xeac261406780da)) (q (w 0x11d43da85df0456 0xccc075854501ae 0x40413b82ab0c22 0x181403382f705ea) (w 0x6b40d4887b05f6 0x6c42d183050c1a 0x104309801b0042 0x125c30f849b0c32))) (q (q (w 0x127430784910c42 0x3ae11c80c30002 0x10b423a864d0f69 0x135c2c084530e8a) (w 0x67c30285390a66 0x6c0d681a910f6 0xfdc24b861f0042 0x126c30c84910c42)) (q (w 0x40611c80c30002 0xaac1d086490c45 0x39417983830c36 0xd4c42d82770c22) (w 0x274044808d0202 0x188430780eb01e6 0x124424e86190c3e 0x4302849b092e)))) (q (q (q (w 0x168c182860d05f6 0x184c00d80210362 0x10611c80410186 0x156a061c06d0f79) (w 0xce4248804f0f36 0x411c80b1051e 0x84020844f033e 0x1882072c2770036)) (q (w 0x115c075c61907ee 0x14e426b849b0922 0x9dc072860f06a6 0x181411c82f705ea) (w 0x104010819f0002 0x39600d80c3013a 0x128c30887830f69 0x15cc299873910b6))) (q (q (w 0x18841fb84570ae2 0x125c24886190c3e 0x224046860f0936 0x181407280670162) (w 0x8400d8041033e 0x39604e80010472 0x1d5c30c80cf0c41 0x67c302849b0922)) (q (w 0x6c0d885a30082 0x184c00082390042 0x1842067c23901ca 0x14cc15f860f10ba) (w 0x15c4027817f093a 0xfdc0a08457033a 0x124430f86210ab6 0xbdc17a8277092e))))) (q (q (q (q (w 0x104227819f0c0a 0x6c010849b0c32 0x19a072c2390002 0x33c0728193016e) (w 0x6b40d4887b0406 0x411c80210036 0x9fc24d861880cf 0x126c24880ea819f)) (q (w 0x78a072c0010472 0x18843078745019e 0x124424e86190c3e 0x4302849b092e) (w 0x14cc11c80670c1a 0x15cc39c85710e66 0x840cf80e508ae 0xf0c26140678082))) (q (q (w 0x1d5c30940cf8456 0x1d1423a87b5019e 0x15e42b987630e72 0x187c31083f708ae) (w 0x126c24b84910c32 0x6b42d1887b00ce 0x181411c81b10352 0x6c010819f0002)) (q (w 0xafc39840678082 0xb741d8825b064e 0x1e8419184c30982 0x3962848572819f) (w 0x1c14384845708ee 0x8d430287350fb6 0x126c0208021033e 0x3ae0008491092e)))) (q (q (q (w 0xfdc38c824f0be9 0x3ce00084970936 0x1c7c01b844d0df1 0x3cc39286e90bf6) (w 0x115c22a821d085e 0x3ac1df854d09ae 0x1814191806f019e 0x113c00d8021033e)) (q (w 0x14c424d80670082 0x424e8491092e 0xd1423e85948203 0x17ec1fd83f90442) (w 0x192c362871b0e4a 0x10b4260821d01e6 0x153426b845708aa 0x840cf8605077e))) (q (q (w 0x124424b849b0082 0x148437641238002 0x78a098c805057e 0x128c09886cd04fe) (w 0x14cc39987391052 0x15c42b9838905c6 0x3ac22b84c30982 0x1f6c38087050dba)) (q (w 0x91c08081230e6a 0x113c0cf82350c0a 0x125c24d80670082 0x6c4000849d0922) (w 0x744075c01b0042 0x19c08780670212 0x34008880c8203 0x6a40d6813f10d2))))))) (q (q (q (q (q (q (w 0x4c60fe88808247 0x1bfc2ea85b70e26 0x4c42e241458e16 0x5431f850d0a3e) (w 0x21a400680110246 0x42408580eb028a 0x6c40d481ad021e 0x126c033801b0042)) (q (w 0x5608080010922 0x840cf86050e79 0x39422b40eb8082 0x104010819f0c0a) (w 0x34008850c81cb 0x4060d681a910d2 0x5160a880b303ed 0xe9414a83230551))) (q (q (w 0x4120b0c00f080e 0x2b406f81f70326 0x51401c81610a1a 0x10b438e86f3098a) (w 0x18041b680f3006e 0x17d4087810b0e02 0x4040ee81e50212 0x16e438c86e301ca)) (q (w 0x19c0cf860501d6 0x6c41ef849d092e 0x5423a81ad0826 0x126c22780210036) (w 0xf3201cc0010922 0x43c0828707006e 0x4240fb85fb0326 0x2c056801103ba)))) (q (q (q (w 0x6b40d483df000a 0x125c39280210036 0x424e84910dd2 0x21a40ee814481cb) (w 0x14c36b40eb87be 0xdc37c840701c2 0x17ec087810b0e0e 0x394075851f0212)) (q (w 0x16fc38d87250dd2 0x181400a81b10072 0x19c020801b0042 0x127424884970936) (w 0x92401040158002 0x4428f4015802a 0xe63898007001a 0x9a020c3031145))) (q (q (w 0x1eec22682bf019e 0x12740a880eb048e 0x43c28c8531092e 0x80c0d880e101be) (w 0x6cc387806f0246 0x1c8c43986e4804f 0x124424e838d0e42 0x6cc0878703092e)) (q (w 0x4010801b002a 0x6cc2fb80270dea 0x4010801b002a 0xfa013c10901a2) (w 0xaac16086f501ae 0x4243e087030bee 0x4140598073021e 0x1bc12a80270db6))))) (q (q (q (q (w 0x71400a80010c0a 0x9e010801b0366 0x41402f810f0e05 0x71438b81b10b76) (w 0x6c0d980270da6 0x18c01fc0150042 0x72406e40538036 0x1464056805f8022)) (q (w 0x14c01f80690326 0x1c3c0d681a90002 0x54010801b0366 0x40c02f8518807f) (w 0x6b40d480690326 0x1202029c1b30e1e 0x1c84381827f071a 0x43c37286f50bee))) (q (q (w 0x127406f80d9092e 0x71438b86050a32 0xfc06880270da6 0x8400d80150366) (w 0xd403b405f8002 0x87c15c812d00aa 0x134426782190a46 0x16404f84dd09b2)) (q (w 0x176445188250aa6 0x9fc0838037110e 0x1b9408583030bee 0x106438187210212) (w 0x7040e5849d02de 0x5140ce87bb021e 0x80c02f801702a2 0x1814029812303a2)))) (q (q (q (w 0x6c42dd819f0002 0x1c3438786bf0c86 0x9c36981c50e2e 0x54010801b0366) (w 0x5f2000c03f01a2 0x16ec08787030606 0x3c01386d30362 0x17dc031804b033a)) (q (w 0x6cc01f800101b6 0x1f8c00a80210036 0x8e4010801b002a 0xffa00ac6070003) (w 0x8a4116886b0292 0x1f4a00dc001048a 0x3dc1fa82fb0712 0x3b40c1846108c6))) (q (q (w 0x7e410b81f1032e 0x6c3f784ef0d4e 0x22400581b304c2 0x2c434a835f010e) (w 0x6e00080ab0b96 0x85c0f88171032d 0x1d6a010c1b304c2 0x1a9419984f50716)) (q (w 0x1c43a784970d2e 0x3d411683ff0f2e 0x6c01084ef0452 0x2c0d988990226) (w 0x2c42e5869506be 0x4055809d011a 0x10f42a786a88037 0x1a7a013c001085a)))))) (q (q (q (q (q (w 0x66c34981531146 0x417d80790636 0x153c11586a8806b 0x7c4277821b003a) (w 0x10b40c780010292 0x13ba00ec1b308c6 0x3b401080270436 0x47401a8463003a)) (q (w 0x1a641af801b0bce 0x2c42e586950366 0x6e00080ab013a 0x5c4010843d0425) (w 0x118c232819701da 0x13ba00ec1f50366 0x1e5c10b83ff03ca 0xc74038834b04be))) (q (q (w 0x418c83c3078a 0x7408d81b304c2 0x226400d81150236 0x23400580130366) (w 0x23a00dc879010e 0x7d444f401d8922 0x6cc44c80010c5e 0xc7a00dc8790036)) (q (w 0xc6408e40218606 0x9fc23286930636 0x284251835307ea 0x435385cb0c16) (w 0x1a641ae854e806b 0x14cc39c80350232 0x10b425a85930b32 0x1a9c05e869508ee)))) (q (q (q (w 0x12742f386a90d4a 0x8a411584970922 0x540d9826107fe 0x21e40a9869f0292) (w 0x13bc00e821b0002 0x21e40f988790366 0x6cc130805a803b 0xc5c0888832806b)) (q (w 0x10f4179823308b2 0x109a01bc1810846 0xdc01fc46305e2 0x7240bb83ff0542) (w 0x7dc0c08531093a 0x18bc01a84ef0936 0x65c000806d00c2 0xd60d9889f0336))) (q (q (w 0x179c34c802708c5 0x44c08d80790c16 0x5dc0388695022e 0x86c0c08023093a) (w 0x66c0cb800109de 0x7401a81b3113e 0x63200dc01b10f2 0x6c10b8205030a)) (q (w 0x740cb887904c2 0x6e43c84910366 0x1faa00ec15703ed 0x4641ce40278376) (w 0x121c42440358f3a 0xe642534037888e 0x6c3c6404b86c6 0x14e0d6824a8037))))) (q (q (q (q (w 0x3bc04b809900a1 0x4e40f0405181e2 0x16e1b0885a80ab 0xff443e88570911) (w 0xd8c187874280bf 0x17c0c4887c80cf 0x1a627380a280bf 0xbd2039c53300b5)) (q (w 0xc82023c047009e 0x1de2308465088a 0x17602e82b31039 0x19c2044c0010ca5) (w 0x224046c0010476 0x25e2778491011f 0x3400380010c5d 0x41ff409f8022))) (q (q (w 0x25c115822f0147 0x56c03783428157 0x1dc08e803b02da 0x2e00580051122) (w 0x2e412980e30129 0xd04005831b021a 0xf1440b8275068e 0x111425e84af0f32)) (q (w 0x118423281290976 0x122c2478491091a 0x224409b822b0462 0x2ac0dd8097081a) (w 0xda403b400b8026 0x12ec40d403b895e 0x103408e803b012b 0x25c11880ab0376)))) (q (q (q (w 0x29c0e1857e8077 0x1454286863b0792 0x1af431786af0c56 0x205c3c08009001e) (w 0x12441ad83670892 0x12f424684af091e 0x119418984610976 0x8c43ec811d0076)) (q (w 0x6ec04b8891026e 0x2ac206848b0016 0x4141ab82f88077 0x1ae09780e700d6) (w 0x1ac00180650f81 0xbc4453810480d7 0x1ae03581cd009a 0xe5c13e8565079d))) (q (q (w 0x1574028835307ca 0x15ac2b484e30a6e 0xf240a180a50836 0x1a7c2d586950b96) (w 0x1a3c2f386710d32 0x1a84352862d0d36 0x11400b80890002 0xaac0bb812f01a2)) (q (w 0x1ac1c0878f0706 0xdac133833d0682 0x12bc248848f06b6 0x10b425d84bd091a) (w 0x1194189831708c2 0x8bc10d84a1089e 0x2c448815d0462 0x103401d810b0916)))))))) (q (q (q (q (q (q (q (w 0x2e05581bb012e 0x5e257879900ed 0x16ac349838d00b9 0x1a842f386990d2e) (w 0x2c04a80168077 0x2ac20681bb012e 0x2c086801a8017 0x12ec1e284ae8017)) (q (w 0x1034005846108ca 0x2e04b80ab0376 0x49409383af060d 0x340088007027e) (w 0x83410583dd088e 0xf423040178016 0x2c25684ab002e 0x940bb81988017))) (q (q (w 0x28434a40178006 0x219a01ec5cb0c0e 0xc0c01d40458022 0xee2d583b70d26) (w 0x118a028c2bf0121 0xc943c2405d8f8a 0x434a406b829a 0x2460ed87e480ef)) (q (w 0x25639887af05e9 0x13e204bc43d08c5 0x2ae0a480a7913e 0x1d4a058c48307f9) (w 0x1b43cf40b38606 0x16bc18085ba80db 0x7ac41d40b98fea 0x5240cd40bd8732)))) (q (q (q (w 0x1c4402240cf835e 0xe5c1c98516808b 0x216042812081af 0x3400380110a39) (w 0x36e117803681b3 0x37634f83650b55 0x38e09c822b07f9 0x39609a8139037d)) (q (w 0x92a073c01b003d 0x1c31d40eb836e 0x1b5a003c011001a 0x1a006c5cf06c6) (w 0xd8c35340078de2 0x16fc1b1859e8023 0xeec1de800d0606 0x17741b18726801b))) (q (q (w 0x4600885ca81db 0x352077c3990bf5 0x3561df83bb0716 0x36006838b01d9) (w 0x352076c0ef0e4d 0x4e406d400d801a 0x1f2c21e804881ab 0x204206dc49b01aa)) (q (w 0x8bc07540ef85f6 0x3c6117851a81d7 0x1a7c35188810b55 0x121c07840f38d4e) (w 0x1a5a078c22f0886 0x45c2df40f5911a 0x3662f980d881ef 0x40623b835d0b29))))) (q (q (q (q (w 0x122081c109047d 0x92c25981b7085a 0x16542a4821b0eea 0x1a9c1cc8477104e) (w 0x172c35485e70d4a 0x12442ed81090002 0x8fc1db818f093a 0x41624b849b0f96)) (q (w 0x11bc23684fb0109 0x7f4112857b09d2 0x129c2ca854703fe 0xf241cc8477104e) (w 0x1a7c2f386a50d4e 0x18b434d86a90d42 0x176c08480010b96 0x126c082849d0922))) (q (q (w 0x8fc1db81e9092e 0x1a5406e8692810b 0x172c1af869481bb 0x1a9c00880bc820b) (w 0x4347869b0c5a 0x179c35286a30922 0x40c00086a90b56 0x179a042c085092e)) (q (w 0x10bc2a740bd8212 0x8fc08680848207 0x172a042c23f0216 0x11dc02540f381e6) (w 0x1aa435286a70bce 0x424083c0010b96 0x82410381f9047e 0xdd2042c497010a)))) (q (q (q (w 0x4120412185b2 0x1560ef8054824b 0x3c206ac00b01a9 0x9401140f18272) (w 0x4a613087948047 0x3a201bc139006d 0x4444406580ca 0x1fe000807e81d3)) (q (w 0x17a096c30305d5 0x10c1ff405f81ca 0x1c31b804501b2 0x9a416e880a800f) (w 0x131426083490762 0x148401d4043827a 0x434a86a50d2e 0x3d201dc3bb0a8e))) (q (q (w 0x10c12d803b0002 0x17c24d83b7000e 0x1f1422f403b831e 0x1ce435380dd0946) (w 0x151c2a580010a4e 0x13041c484750776 0x2da021c13d098a 0x2a43178157015a)) (q (w 0x429380dd00ca 0x4f40c783bb0a8e 0x2a4056801c808b 0xe0c04883d504b2) (w 0x111413a80450712 0x1fdc051813d0086 0x126c0dd803b04e6 0x4240c7805f01d6)))))) (q (q (q (q (q (w 0x8fc08585db021a 0x76042824b076e 0x435186010b55 0x36c2988049085a) (w 0x92c0cf801d01e2 0x176c0868085031e 0x761db823f0216 0x684021c3f710b1)) (q (w 0x1a8c34f86a70b56 0x1fa022c0010936 0x151c299853d0af6 0x172c34b80f5104e) (w 0x1a7c352862d0d4e 0x435086950d1e 0x7a4024c3b70bb6 0x12f402e405f8936))) (q (q (w 0x15ec06e87d70746 0xf243fb85270ace 0x204239405d8d3e 0x12a429b857d06a2) (w 0x13fc20d83f50ad2 0xaac194842d08ca 0xe141c1846301ae 0xefc1c482fb061a)) (q (w 0x1742a385810776 0x1a9c2f385ab0792 0x1a3c34f86a50d36 0x126c09b86a10d2a) (w 0x114123805f0002 0xedc08585db003a 0x21411f8109021a 0x74117822b0146)))) (q (q (q (w 0x36c022401d810a 0xf4202ec085031e 0x5e42188403080a 0x68429f885900ce) (w 0x1a9c2d585cb07fe 0x1a3c352862d0d36 0x19600086a10d46 0x19401bc0370145)) (q (w 0x7e41028203048a 0x434042805d003a 0xedc11f810b0bb6 0x176c0868044803b) (w 0x11611f83b70216 0x206c3bf84bd0621 0x73c0fb8169029e 0x6ec02f824b01be))) (q (q (w 0x3f40858109026a 0x11406d823f003a 0x64202ec18f010a 0x424003822b0076) (w 0xedc08585db021a 0x3ac0c780db047e 0x1e02e8085008a 0xe9426187b91149)) (q (w 0x149c059403b827a 0xec05480dd0d26 0x434885ab0c5e 0x37c24d80a30456) (w 0x176c086800701c2 0x8fc00e83b70216 0x174042804501d6 0x80c1228036800f))))) (q (q (q (q (w 0x2140228007040a 0x1e24e84970922 0x43c00ec0010d31 0x1a5a003c23f000e) (w 0x42c985cb00e6 0x182c34a40378a0e 0x8a411680388077 0x215439d87448073)) (q (w 0x11dc2178035008b 0x19a433686670cca 0x67c0d6864f0cd6 0x2ac00f4035826a) (w 0x1c24d80350266 0x16143a2405d83d2 0x19606980fa80bf 0x174039c1150465))) (q (q (w 0x7a424d80350496 0x8140998135000e 0x9dc0778658806b 0xd4c42984570cba) (w 0x162429984d700b6 0xfdc05087450b02 0x171c332860306c2 0x11dc08c849b021e)) (q (w 0x7c336865b0b4e 0x193c0dc866b0cd2 0x4d4003819f035a 0xe2c01b405d806a) (w 0x1a9434c803d0d2e 0x86c00086950eb6 0x1fe00086a6806f 0x424038844d006e)))) (q (q (q (w 0x8cc01181110226 0x7c0a4819b113e 0x8141258133026a 0x4d400380730f96) (w 0x17412580350266 0x1a6201ac49b040a 0x11201bc0010092 0x41a024c42f08ee)) (q (w 0x4079405d83f2 0x81c02e407383f2 0x7410380730226 0x16ac0218698803b) (w 0x10e00086a30d3e 0x17634a835d0d31 0x67c039c0010086 0x92c0d8807f0496))) (q (q (w 0x126c003801f003a 0x1a7c1b08048803b 0x1a5435486a50d46 0x7e00086a10b96) (w 0x9dc26b883505e5 0x1db434982ab0b12 0xfdc03a86490e8a 0xf4305842f08ee)) (q (w 0x1aa435286a30d3e 0x7e400086a10d2a 0x1fc00f819f0496 0x7e00e810f0232) (w 0x1a5c13f844d0d25 0x1604299885b06a6 0xf41b084770e8a 0x1aa435286a30d3e))))))) (q (q (q (q (q (q (w 0x1f2c35385cb0d2a 0x46400f80498002 0x7624d801d021e 0x1a642f3835d0205) (w 0x1a8434a86a90d46 0x8b4051401f8002 0x7e10d801f0452 0x153c41d80f7082d)) (q (w 0x17ec25c859b0ec6 0xe4393870701da 0x1c9c391871f085e 0x7e10d801f0dd2) (w 0x1a9434c81010bcd 0x86c00086950d52 0x44408480488073 0x126c00f807f0072))) (q (q (w 0x17a00fc01d006a 0x1a7c217860b08ee 0x1a5435486a50d46 0x1fc10d80010d42) (w 0x464087849b0092 0x39a00ec01d003e 0x7e103810b09de 0x42400081070d31)) (q (w 0x22427781f90036 0x7e003801d003e 0x1aa434c854f0bcd 0x86c094842d0002) (w 0x9143e185db048e 0x20ca01ac01d003e 0x108c1798459062e 0x1c40bb82a1007e)))) (q (q (q (w 0x1e5c0cb889f0046 0x8a4116882f0292 0x98401a81130212 0x22424d87cb048e) (w 0x7400f8245000e 0x7c085801a803f 0x43c00d401f803a 0x7624b801d003e)) (q (w 0x7e34c87570b55 0x76200ec49d0039 0x9e01381b30e7e 0x1a9a003c0070111) (w 0x30201ac00100e6 0x401a83ff033e 0x69409884cc8073 0x172c34c85ab0346))) (q (q (w 0x1a8c34d862d0d3e 0x409280350d4e 0x3e4087810d0216 0x1260f48007031e) (w 0x47401c823100a5 0x1a6407981f9113a 0xb040bb40538002 0x5440f987c1113a)) (q (w 0x18401b819b0332 0x1a4c02981b10226 0x1a540f4803d0126 0x17434c869f0d46) (w 0x2aa01bc0010d4e 0x22740398039033e 0x1a9c01b8207022e 0x6b405540378002))))) (q (q (q (q (w 0x16c1d0869680bf 0x16042168533098a 0xff423a84a3008a 0xffc115824b033e) (w 0xfdc352889d00be 0x6403440738d46 0x32c1a983e50132 0x14cc39988150192)) (q (w 0x16342c0817909c2 0x80c10284a9013e 0xec2d5807303f2 0x46c2f385cb007a) (w 0xfdc01b81150232 0x18b434f86a10792 0x1a5435286a30d36 0x7a400086a70d3a))) (q (q (w 0x124003818f003a 0x18406783fe8033 0x24c12586930456 0x1a7c34c803d0362) (w 0x402986950d46 0x12400c80f10bb6 0x28a01bc01d000e 0x3c401b8203040a)) (q (w 0x12a201bc01d0032 0x211439c847b018e 0x7c1fb830f0a96 0x16ac02e815d0346) (w 0x1a6c316869f0d32 0xd435386a50d46 0x45c0f480010072 0x740788037017e)))) (q (q (q (w 0x207c261401f8032 0x165c29983890b02 0x11201ac05b01a6 0xe8423a84c5085a) (w 0x91c01a86971026 0x179c08c85cb033e 0x19402d4035822a 0x1a5c1d08050806f)) (q (w 0x8c038812f006e 0x5243cb889f00ae 0x1a74125822b105e 0x179c01a82170d22) (w 0x1a8c34f85cb007a 0x1a9c34e86950d4a 0x4540788001002a 0x124003811b0232))) (q (q (w 0x6600f801d0032 0x46400c80010075 0x10a00cc497003e 0x6200fc19f0362) (w 0x5040414019893a 0xc840878070806b 0x109c397807905ae 0x8c21e8097007e)) (q (w 0x5243cb805f113e 0x20bc01387cb040a 0x1cfc13080c1092e 0x7400c80070366) (w 0xe2427a40078936 0x661c383850652 0x214200ec3030b55 0x444107402384d2)))))) (q (q (q (q (q (w 0x6640128158804f 0x834105882e804b 0x1e2488006806f 0x2c2012c025032d) (w 0x1dc442d40398272 0xa9201ec35f077e 0x12341f9845d02d6 0x140018836807f)) (q (w 0x4cc22381288087 0x1a94052803c808b 0xf634b86990b96 0xa8a024c3010e81) (w 0x1c0a028c2f7078a 0x252029c0b9018a 0xb40cd810d0366 0x37c34e839f0c5e))) (q (q (w 0x41c3838101c2 0x1bc398880f04aa 0x172c082889680af 0x1dc087810b0d32) (w 0xa6c070862f0522 0x1efc13b80010d3a 0xbec407825500ae 0xd4a02bc06f100a)) (q (w 0x41a02dc35f014a 0xb7c0fd8327087a 0x4ac24a84270d4e 0x1cc404d87fd091e) (w 0x1dc147810d00de 0xef42a3853300b6 0xbec084805701ea 0x1a6408585cb100a)))) (q (q (q (w 0x203c0f48277021e 0x2bc1ab405d8002 0x16c03b805d0eee 0x172c1de85470a66) (w 0x43c08580f50d32 0x9dc0f480010212 0x15c40282fb101e 0x10c3ff4057802a)) (q (w 0x415f82c30c5e 0x1ffc44a80ba8087 0x1a5c43280d10eee 0x1a6418785e70556) (w 0x17600085ab0d46 0x1aa408283990781 0xdfc02884c506b2 0xb243ff8029005a))) (q (q (w 0x17416082bb0c5e 0x91c2f38699061e 0x7a4084810f0216 0x6a40d6819f00de) (w 0x6c42d581b30d46 0x14600080430d42 0x1a9a014c0290c5d 0xfc01e801f0916)) (q (w 0xac0618077020a 0x1a643bb830f016a 0x424087810b0136 0x18bc0bf82bf084a) (w 0x1bc028819d009e 0x6c42d581b30d46 0x219434b401f8002 0xae00080d101be))))) (q (q (q (q (w 0x1a9c245877b0079 0xefc2a587390f66 0x79c03b810508ea 0x1ddc04580af010e) (w 0x92412385cb0056 0x1a642f3830f0216 0xaac00f810f0212 0x1a8c037869d0246)) (q (w 0x40d885ab0366 0x1a9c3e78038803f 0x16741d883b504ee 0x1dc23a834900b6) (w 0x22c057808703ce 0x172c2a387770a66 0x91c187883b0056 0x1a642f3810b0492))) (q (q (w 0x48c155810f0212 0x6cc351806f0d3a 0xe2400081b10b56 0x1eea01cc01f05b2) (w 0x415f82c10052 0x11c06181268053 0x8c02e8327033a 0x1ddc084810b0052)) (q (w 0x1bc12a81e9021e 0xb640d881ad0366 0x20da014c039003e 0xe4014837d009a) (w 0x122c094401f803e 0x10bc1e486a30d4a 0x151c2b3841f0842 0x13143548399077a)))) (q (q (q (w 0x42434c82fb0bce 0x484087869f0aaa 0xb40a581850302 0x1a840bb87ff00da) (w 0xaac00080430c5e 0x664027816f0336 0x1192014c06f003e 0xc3c17b86a3019a)) (q (w 0x20b4353402d85f6 0x11841fa876b0812 0x51a01cc1e90002 0x71c01984fb0a1e) (w 0x2204065846b03aa 0x40fd87b303de 0x122c15f803c8067 0x12340ac813302ee))) (q (q (w 0x1a9c02781e90002 0x1a8c19382970066 0xb5c2f4815f0072 0x138428085330e72) (w 0x154c2a3854b0aaa 0x41441083bf04ee 0x1ddc04e80af00ee 0x179c2e5802d0056)) (q (w 0x434084810b0b56 0x1403d810f0d32 0x66c0cc81410052 0x1bc02b82ab003e) (w 0x1a4c0f480150002 0x411d86530002 0x40038670800b 0x16003823d000a))))))))) (q (q (q (q (q (q (w 0x1200ac48301c5 0x1c540f6401f8042 0xa645180048043 0x12015c0750009) (w 0x1c43c402d8126 0xe60fd80488067 0xfe35083c90d3d 0x13d2021c10b0b95)) (q (w 0xccc021835f014a 0xcc00086710d4a 0x1a7c249838b000e 0x7ec3d140438002) (w 0x175c38d87370e32 0x1ce424a84990d06 0x42c247800d0a96 0x1c00282e5021a))) (q (q (w 0x362588033076e 0x19c4085859d0b95 0x11dc086801d000e 0x1a9401980050d4e) (w 0x3403b40478002 0x1254023400d8086 0x1dca021c38b091e 0x42e58105014a)) (q (w 0x4342d583030216 0x4338838b0066 0x1c021807704fe 0x42858005001a) (w 0x123434f400d8066 0x7ec1fa801e8087 0x11e00086a4803f 0xd4a024c0a50051)))) (q (q (q (w 0x1df2026c27f06ba 0x12641f788010f9a 0xf2c001800702ca 0x92001c06302e6) (w 0x8423140258302 0x4cc0b480a68043 0x14624a8046809f 0x11a02bc493008d)) (q (w 0x9c07540478916 0x2c00381390266 0x3600686a8804f 0x35202ec4670f95) (w 0x119c01e405f88ce 0x40068696807b 0x1860b38032801b 0x4ec1d28447074d))) (q (q (w 0x3c004886e80c7 0x260f480630026 0x13140c380570089 0x17c02384470012) (w 0x118c1e183b08013 0x8c010400f84ca 0x3c075820f0232 0x4e426284c10692)) (q (w 0x6dc00584470266 0x9c00481e9045e 0x3e000869e8013 0x1a642d587650b95) (w 0x1a9c35485e70d26 0x4025850a8027 0x11dc2e581fb017a 0x7ba010c0010d4e))))) (q (q (q (q (w 0x16423584cf023e 0x2054096835100fa 0x140429385330192 0x154c2a3828109c2) (w 0xaac1df88210e86 0x1a642d580190606 0x18b4347810f021a 0x42c2e581fb014a)) (q (w 0x1dc085860b0033 0x8e00086a7000a 0x16ac002882b0d31 0x7434c40278002) (w 0x43c086810b007a 0x1403b83e10046 0x7624680010ce2 0x18bc0188155005d))) (q (q (w 0x138406f82770196 0x2940fd803d1042 0xc2e583030aa6 0x1a642ed80270b56) (w 0x43408580ff01fa 0x1a9c0028077021e 0x38431740038002 0xc00e402381be)) (q (w 0x43388089091a 0xdc000869c8007 0x1a7c01c86a2803b 0x1a6433885cb0d4e) (w 0x1a9a017c001000a 0x40058891003e 0x1a7c13f805a803f 0x19c4028805700ee)))) (q (q (q (w 0x1a6408585cb0063 0xde0028001021e 0x29c00b80230031 0x134438800f0006) (w 0x1403b80a510b6 0x242e581b3031e 0x42c00886a70ce2 0x66000800b0036)) (q (w 0xaac159838510e1 0x12f4074803f0836 0x118400b814d085a 0x13c35080a70ace) (w 0x9c436801f0a8e 0x434084822b0b56 0xb9400c806109de 0x242e581b3000a))) (q (q (w 0x42c00883b70ce2 0xdc000800b0036 0x1dc401340098036 0x42c34c80110012) (w 0x1c000810d0016 0x2600d810f0036 0x41405280410085 0xc4009806100ee)) (q (w 0xe641de85470a66 0x16ac18186a90bce 0x1c33885cb0d32 0x43c084800505ca) (w 0x434000810b0012 0x1234012400b8036 0x4c0d9800b09de 0xef42a385330062)))))) (q (q (q (q (q (w 0xc0c35485e70732 0x19c42e586990b56 0x42400282e5000e 0x40858009021e) (w 0x29a005c01b021a 0xfd415e86a1006a 0x1a7c21684610fa2 0x86c24684b900ba)) (q (w 0x6cc005801d09de 0x4c2a487750e66 0xef42a385330062 0xc0c35485e70732) (w 0x19c42e586990b56 0x42400282e5000e 0x42c004800d021e 0x2e00d810d0002))) (q (q (w 0x4c005820d0f85 0xef42a385330062 0x16ac2f383030732 0x43c34c810d0212) (w 0x19c42e580090d52 0x1c00282e50002 0x1c047801b0216 0x2e0d6886c8013)) (q (w 0x43c085848f005d 0x1c43c80090932 0x7ec052802a801b 0x3c08585cb0076) (w 0x1dc01986a70006 0x19c400486a3011a 0xe0038001001a 0x14c34c835f0091)))) (q (q (q (w 0x42c086810f0b96 0x2400282e5001e 0x433880770066 0xc008c48d000e) (w 0x6a40054003801a 0x42005c007011e 0x21dc1074011801a 0x4e0038133113a)) (q (w 0x294015806b001d 0x42c2e5803b03f6 0x44353801310da 0x23c03b80330016) (w 0x3433880090d46 0x2e00180070002 0xc00480550495 0x38a007c00b0456))) (q (q (w 0x43c34c806708ea 0x7ec00781b10b56 0x1a8c04780330b96 0xc00386710012) (w 0x5400086a70016 0x24001800b0216 0xb402140038066 0x1a8c0878699020a)) (q (w 0x172c05280330012 0x4338800d00ee 0xc3548021000e 0x1c00086710066) (w 0x15c001c0330216 0x1a6408280288017 0x294086810f00a6 0x14403b810b0b96))))) (q (w 0xc004800505ca 0x2c34f88790ce2 0x1000e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h80 h93 h95 h96 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864825 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1415 u32 32),Z2657,Z3962⟩,⟨(R u1 Z420 1),Z1764,Z2978,Z4043⟩,⟨(R u80 Z755 80),Z2019,Z3579,Z4135⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z3858,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z104 1),Z1510,(R (R Z2726 u55 55) u61 61),Z3979⟩,⟨Z519,(R u98 Z1829 98),Z3071,(R Z4060 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2059,Z3658,Z4162⟩,⟨Z1192,Z2358,Z3896,Z1192⟩⟩,⟨⟨(R u1 Z207 1),(R (R u31 Z1574 31) u32 32),Z2783,Z4006⟩,⟨Z567,Z1893,(R (R Z3225 u125 125) u128 128),Z4096⟩,⟨Z917,(R u98 Z2145 98),Z3737,Z917⟩,⟨Z1235,(R (R Z2461 u16 16) u64 64),Z3917,Z1235⟩⟩,⟨⟨Z336,(R u34 Z1723 34),(R (R Z2907 u119 119) u128 128),Z4026⟩,⟨Z659,(R u98 Z1944 98),Z3439,Z4117⟩,⟨(R u18 Z981 18),Z2233,Z3791,(R u18 Z981 18)⟩,⟨(R u82 Z1329 82),Z2594,Z3942,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1427 96),Z2678,Z3967⟩,⟨(R u65 Z443 65),Z1777,Z3015,Z4047⟩,⟨(R u96 (R u80 Z806 80) 96),Z2026,Z3602,Z4140⟩,⟨(R u82 Z1115 82),Z2329,Z3862,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1538 96),(R (R Z2748 u119 119) u125 125),Z3983⟩,⟨Z533,Z1850,(R (R Z3096 u59 59) u64 64),(R Z4064 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,Z3682,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1210 96),Z2369,Z3901,(R u96 Z1210 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u80 Z1649 80) 96),Z2802,Z4012⟩,⟨(R Z588 u16 16),Z1903,Z3318,Z4103⟩,⟨Z948,(R u98 Z2160 98),Z3759,Z948⟩,⟨Z1264,Z2499,Z3923,Z1264⟩⟩,⟨⟨Z343,(R u98 Z1735 98),Z2920,Z4030⟩,⟨Z671,(R (R Z1979 u47 47) u55 55),Z3489,Z4122⟩,⟨(R u82 Z1000 82),Z2269,Z3805,(R u82 Z1000 82)⟩,⟨Z1341,(R (R Z2620 u55 55) u59 59),Z3948,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u31 Z1448 31),Z2694,Z3971⟩,⟨(R u65 Z450 65),Z1790,(R u127 (R u123 Z3051 123) 127),(R Z4052 u93 93)⟩,⟨(R u96 (R u80 Z815 80) 96),Z2039,Z3632,Z4148⟩,⟨Z1156,Z2341,Z3868,Z1156⟩⟩,⟨⟨Z141,(R u96 Z1542 96),Z2756,Z3992⟩,⟨Z554,Z1856,Z3177,Z4083⟩,⟨(R u82 Z903 82),Z2074,Z3708,(R u82 Z903 82)⟩,⟨(R u96 Z1216 96),Z2377,Z3907,(R u96 Z1216 96)⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1668 1) 34),(R (R Z2880 u55 55) u64 64),Z4017⟩,⟨Z618,(R u34 Z1916 34),Z3327,Z4108⟩,⟨Z960,(R (R Z2193 u47 47) u59 59),Z3763,Z960⟩,⟨Z1288,(R u34 (R u18 Z2551 18) 34),Z3929,Z1288⟩⟩,⟨⟨Z348,(R u98 Z1740 98),(R (R Z2935 u59 59) u61 61),(R Z4034 u93 93)⟩,⟨(R Z695 u16 16),Z1988,Z3498,Z4126⟩,⟨Z1053,Z2276,Z3826,Z1053⟩,⟨Z1375,(R u123 Z2640 123),Z3952,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1472 u61 61),Z2700,Z3975⟩,⟨Z471,Z1824,(R u127 (R u123 Z3061 123) 127),(R Z4056 u93 93)⟩,⟨(R u96 (R u80 Z822 80) 96),Z2045,Z3647,Z4155⟩,⟨(R (R Z1179 u95 95) u119 119),Z2345,Z3876,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z188 u66 66),(R u63 (R u31 Z1569 31) 63),Z2769,Z3997⟩,⟨Z561,Z1877,(R (R Z3201 u61 61) u64 64),Z4090⟩,⟨(R u82 Z910 82),Z2089,Z3721,(R u82 Z910 82)⟩,⟨(R u96 Z1225 96),(R (R Z2456 u47 47) u64 64),Z3912,(R u96 Z1225 96)⟩⟩,⟨⟨Z304,(R u98 (R u65 Z1694 65) 98),Z2897,Z4022⟩,⟨Z645,(R u98 Z1936 98),Z3339,Z4113⟩,⟨Z967,(R Z2218 u111 111),Z3774,Z967⟩,⟨(R u18 Z1305 18),(R u98 (R u82 Z2577 82) 98),Z3936,(R u18 Z1305 18)⟩⟩,⟨⟨(R u80 Z388 80),Z1751,Z2968,Z4039⟩,⟨Z724,(R (R Z2010 u111 111) u119 119),Z3553,Z4131⟩,⟨Z1076,(R (R Z2300 u47 47) u61 61),Z3831,Z1076⟩,⟨Z1394,Z2653,Z3958,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1421 96),Z2664,Z3963⟩,⟨(R u1 Z421 1),Z1765,Z3004,Z4044⟩,⟨Z761,Z2020,Z3582,Z4137⟩,⟨(R u82 Z1108 82),(R (R Z2325 u111 111) u125 125),Z3859,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1519,Z2736,Z3980⟩,⟨Z521,(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),(R Z4061 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2061,Z3670,Z4163⟩,⟨Z1198,Z2361,Z3897,Z1198⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1643 96),Z2788,Z4009⟩,⟨Z568,Z1894,(R (R Z3226 u125 125) u128 128),Z4098⟩,⟨Z935,(R u98 Z2148 98),Z3741,Z935⟩,⟨Z1248,(R u80 Z2476 80),Z3919,Z1248⟩⟩,⟨⟨Z340,(R u34 (R Z1729 u2 2) 34),(R (R Z2909 u119 119) u128 128),Z4027⟩,⟨(R Z667 u93 93),(R u98 Z1948 98),Z3458,Z4118⟩,⟨(R u18 Z985 18),Z2242,Z3792,(R u18 Z985 18)⟩,⟨(R u82 Z1331 82),(R (R Z2615 u55 55) u59 59),Z3943,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1433 96),Z2680,Z3968⟩,⟨(R u65 Z446 65),Z1779,(R u127 (R u123 Z3045 123) 127),Z4048⟩,⟨(R u96 (R u80 Z809 80) 96),Z2028,Z3606,Z4142⟩,⟨(R u82 Z1120 82),Z2332,Z3863,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1539 96),(R (R Z2752 u119 119) u125 125),Z3984⟩,⟨Z541,Z1852,(R u123 Z3101 123),Z4080⟩,⟨(R u82 (R u65 Z866 65) 82),Z2065,Z3683,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1212,Z2371,(R Z3902 u93 93),Z1212⟩⟩,⟨⟨(R u65 Z237 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2804,Z4013⟩,⟨(R Z590 u16 16),(R u34 Z1910 34),Z3319,Z4104⟩,⟨Z949,Z2166,Z3760,Z949⟩,⟨Z1265,Z2511,(R Z3924 u93 93),Z1265⟩⟩,⟨⟨Z344,(R u98 Z1736 98),Z2922,Z4031⟩,⟨(R Z692 u16 16),(R (R Z1982 u47 47) u55 55),Z3493,Z4123⟩,⟨(R u82 Z1009 82),Z2271,Z3809,(R u82 Z1009 82)⟩,⟨(R u31 Z1342 31),Z2630,Z3949,(R u31 Z1342 31)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u31 Z1450 31),Z2695,Z3972⟩,⟨(R u65 Z452 65),Z1796,(R u127 (R u123 Z3055 123) 127),(R Z4053 u93 93)⟩,⟨(R u96 (R u80 Z817 80) 96),Z2040,Z3633,Z4150⟩,⟨Z1161,Z2342,Z3873,Z1161⟩⟩,⟨⟨Z146,(R Z1551 u93 93),Z2757,Z3994⟩,⟨Z555,Z1866,(R (R Z3198 u61 61) u64 64),Z4084⟩,⟨(R u82 Z906 82),Z2076,Z3716,(R u82 Z906 82)⟩,⟨(R u96 Z1217 96),Z2380,Z3908,(R u96 Z1217 96)⟩⟩,⟨⟨Z261,(R u34 (R u1 Z1669 1) 34),(R (R Z2881 u55 55) u64 64),(R Z4018 u93 93)⟩,⟨Z622,(R u34 Z1924 34),Z3328,Z4110⟩,⟨Z961,(R (R Z2195 u47 47) u59 59),Z3764,Z961⟩,⟨(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z3931,(R u18 Z1290 18)⟩⟩,⟨⟨Z354,(R u98 Z1742 98),(R (R Z2938 u59 59) u61 61),Z4036⟩,⟨(R Z697 u16 16),(R (R Z2005 u111 111) u119 119),Z3500,Z4127⟩,⟨Z1065,Z2281,Z3828,Z1065⟩,⟨(R u123 Z1376 123),(R Z2643 u119 119),Z3954,(R u123 Z1376 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1500,(R (R Z2721 u55 55) u61 61),Z3976⟩,⟨Z472,(R u98 Z1826 98),(R u127 (R u123 Z3062 123) 127),(R Z4057 u93 93)⟩,⟨(R u96 (R u80 Z823 80) 96),Z2047,Z3651,Z4156⟩,⟨(R (R Z1180 u95 95) u119 119),Z2348,Z3878,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z189 u66 66),(R u63 (R u31 Z1571 31) 63),Z2778,Z3998⟩,⟨Z562,Z1880,Z3221,Z4092⟩,⟨(R u82 Z912 82),Z2114,Z3722,(R u82 Z912 82)⟩,⟨(R u96 Z1226 96),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3914,(R u96 Z1226 96)⟩⟩,⟨⟨Z307,(R u98 (R u65 Z1695 65) 98),Z2901,Z4023⟩,⟨Z646,(R u98 Z1937 98),Z3341,Z4114⟩,⟨Z969,Z2223,Z3784,Z969⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2583 82) 98),Z3938,(R u82 Z1319 82)⟩⟩,⟨⟨Z406,Z1752,Z2969,Z4040⟩,⟨(R (R Z746 u16 16) u47 47),Z2011,Z3559,Z4132⟩,⟨(R u18 Z1089 18),(R (R Z2302 u47 47) u61 61),Z3833,(R u18 Z1089 18)⟩,⟨Z1404,Z2654,Z3959,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1425 96),Z2665,Z3964⟩,⟨(R u1 Z426 1),Z1766,Z3010,Z4045⟩,⟨(R (R Z776 u95 95) u111 111),Z2021,Z3589,Z4138⟩,⟨(R u82 Z1109 82),(R (R Z2326 u111 111) u125 125),Z3860,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1520,Z2745,Z3981⟩,⟨Z522,(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),(R Z4062 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2062,Z3675,Z4165⟩,⟨Z1201,Z2363,Z3899,Z1201⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u80 Z1644 80) 96),Z2793,Z4010⟩,⟨Z573,Z1900,(R (R Z3227 u125 125) u128 128),Z4099⟩,⟨Z938,(R u98 Z2151 98),Z3756,Z938⟩,⟨Z1256,(R u80 Z2479 80),Z3921,Z1256⟩⟩,⟨⟨Z341,(R u98 Z1731 98),(R (R Z2910 u119 119) u128 128),Z4028⟩,⟨(R Z668 u93 93),Z1958,Z3463,Z4120⟩,⟨(R u82 Z997 82),Z2243,Z3799,(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R (R Z2616 u55 55) u59 59),Z3944,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1438 96),Z2691,Z3969⟩,⟨(R u65 Z447 65),Z1782,(R u127 (R u123 Z3049 123) 127),Z4049⟩,⟨(R u96 (R u80 Z811 80) 96),Z2029,Z3613,Z4145⟩,⟨Z1126,Z2333,Z3864,Z1126⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1540 96),Z2753,(R Z3985 u93 93)⟩,⟨Z550,Z1854,(R u123 Z3106 123),Z4081⟩,⟨(R u18 (R Z900 u2 2) 18),Z2067,Z3686,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1213 96),Z2374,Z3905,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),Z2805,Z4014⟩,⟨(R Z591 u16 16),(R u34 Z1911 34),Z3323,Z4105⟩,⟨Z950,Z2170,Z3761,Z950⟩,⟨(R Z1283 u93 93),Z2513,Z3927,(R Z1283 u93 93)⟩⟩,⟨⟨Z345,(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),Z4032⟩,⟨(R Z693 u16 16),(R (R Z1983 u47 47) u55 55),Z3495,Z4124⟩,⟨Z1021,Z2272,Z3817,Z1021⟩,⟨Z1344,(R u123 Z2634 123),Z3950,Z1344⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u31 Z1458 31),Z2697,Z3973⟩,⟨Z455,Z1798,(R u127 (R u123 Z3056 123) 127),(R Z4054 u93 93)⟩,⟨(R u96 (R u80 Z819 80) 96),Z2042,Z3639,Z4152⟩,⟨Z1167,Z2343,Z3874,Z1167⟩⟩,⟨⟨Z158,(R u63 (R u31 Z1566 31) 63),Z2767,Z3995⟩,⟨Z556,Z1867,(R (R Z3199 u61 61) u64 64),Z4085⟩,⟨(R u82 Z907 82),Z2077,Z3718,(R u82 Z907 82)⟩,⟨(R u96 Z1222 96),Z2381,Z3909,(R u96 Z1222 96)⟩⟩,⟨⟨Z262,(R u98 (R u65 Z1689 65) 98),(R (R Z2883 u55 55) u64 64),Z4020⟩,⟨Z624,Z1929,Z3333,Z4111⟩,⟨Z962,(R u123 Z2210 123),Z3765,Z962⟩,⟨(R u18 Z1297 18),(R u34 (R u18 Z2560 18) 34),Z3933,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z375 u16 16),(R u98 (R Z1745 u66 66) 98),Z2965,Z4037⟩,⟨(R u80 Z713 80),(R (R Z2008 u111 111) u119 119),Z3505,Z4129⟩,⟨(R Z1070 u93 93),(R (R Z2297 u47 47) u61 61),Z3829,(R Z1070 u93 93)⟩,⟨(R u123 Z1387 123),Z2647,Z3955,(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1506,(R (R Z2722 u55 55) u61 61),Z3977⟩,⟨Z512,(R u98 Z1827 98),(R u127 (R u123 Z3063 123) 127),(R Z4058 u93 93)⟩,⟨(R u80 Z825 80),Z2051,Z3652,Z4157⟩,⟨(R (R Z1181 u95 95) u119 119),Z2356,Z3881,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z194,(R u63 (R u31 Z1572 31) 63),Z2781,Z3999⟩,⟨Z563,Z1886,Z3223,Z4094⟩,⟨(R u82 Z914 82),Z2117,Z3733,(R u82 Z914 82)⟩,⟨(R u96 Z1228 96),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3915,(R u96 Z1228 96)⟩⟩,⟨⟨Z310,(R u34 Z1719 34),Z2904,Z4024⟩,⟨Z648,(R u98 Z1942 98),Z3399,Z4115⟩,⟨Z970,Z2229,Z3787,Z970⟩,⟨(R u82 Z1323 82),(R u98 (R u82 Z2586 82) 98),Z3939,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z415 1),Z1754,Z2971,Z4041⟩,⟨(R u80 Z751 80),Z2014,Z3560,Z4133⟩,⟨(R u18 Z1094 18),Z2311,Z3837,(R u18 Z1094 18)⟩,⟨Z1410,Z2655,Z3960,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1426 96),Z2673,(R Z3965 u93 93)⟩,⟨(R u65 Z434 65),Z1769,Z3013,Z4046⟩,⟨(R u80 Z804 80),Z2025,Z3596,Z4139⟩,⟨(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3861,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1521 u32 32),(R (R Z2747 u119 119) u125 125),Z3982⟩,⟨Z531,(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),(R Z4063 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2063,Z3680,Z4167⟩,⟨(R Z1203 u32 32),Z2367,Z3900,(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R u80 Z1646 80) 96),Z2794,Z4011⟩,⟨Z579,Z1901,Z3317,Z4100⟩,⟨Z940,(R u98 Z2158 98),Z3758,Z940⟩,⟨Z1260,(R (R Z2482 u111 111) u128 128),Z3922,Z1260⟩⟩,⟨⟨Z342,(R u98 Z1732 98),Z2912,Z4029⟩,⟨(R Z669 u93 93),Z1971,Z3488,Z4121⟩,⟨(R u82 Z998 82),Z2265,Z3801,(R u82 Z998 82)⟩,⟨Z1337,(R (R Z2619 u55 55) u59 59),(R Z3945 u93 93),Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1444,Z2692,Z3970⟩,⟨(R u65 Z449 65),Z1789,(R u127 (R u123 Z3050 123) 127),(R Z4051 u93 93)⟩,⟨(R u96 (R u80 Z813 80) 96),Z2031,Z3620,Z4146⟩,⟨Z1129,Z2339,Z3866,Z1129⟩⟩,⟨⟨Z139,(R u96 Z1541 96),Z2755,(R Z3986 u93 93)⟩,⟨Z551,Z1855,(R Z3123 u128 128),Z4082⟩,⟨(R u82 Z901 82),Z2070,Z3706,(R u82 Z901 82)⟩,⟨Z1214,Z2375,Z3906,Z1214⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),Z2859,Z4016⟩,⟨(R u80 Z610 80),(R u34 Z1912 34),Z3325,Z4107⟩,⟨Z951,(R (R Z2191 u47 47) u59 59),Z3762,Z951⟩,⟨(R Z1286 u93 93),Z2538,Z3928,(R Z1286 u93 93)⟩⟩,⟨⟨Z346,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z4033⟩,⟨(R Z694 u16 16),Z1985,Z3496,Z4125⟩,⟨Z1023,Z2274,Z3823,Z1023⟩,⟨(R Z1365 u59 59),(R u123 Z2635 123),Z3951,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R u31 Z1459 31),Z2699,Z3974⟩,⟨Z460,Z1799,(R u127 (R u123 Z3057 123) 127),(R Z4055 u93 93)⟩,⟨(R u96 (R u80 Z820 80) 96),Z2043,Z3641,Z4154⟩,⟨(R (R Z1177 u95 95) u119 119),Z2344,Z3875,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z159,(R u63 (R u31 Z1568 31) 63),Z2768,Z3996⟩,⟨Z557,Z1875,(R (R Z3200 u61 61) u64 64),Z4086⟩,⟨(R u82 Z909 82),Z2080,Z3719,(R u82 Z909 82)⟩,⟨(R u96 Z1223 96),Z2435,Z3911,(R u96 Z1223 96)⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1692 65) 98),(R (R Z2884 u55 55) u64 64),Z4021⟩,⟨Z628,(R u98 Z1932 98),Z3335,Z4112⟩,⟨Z966,(R u123 Z2216 123),Z3773,Z966⟩,⟨(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),Z3934,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z379 u16 16),Z1746,Z2966,Z4038⟩,⟨Z722,(R (R Z2009 u111 111) u119 119),Z3546,Z4130⟩,⟨(R Z1074 u93 93),(R (R Z2299 u47 47) u61 61),Z3830,(R Z1074 u93 93)⟩,⟨(R Z1388 u95 95),Z2652,Z3957,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1508,(R (R Z2724 u55 55) u61 61),Z3978⟩,⟨Z516,(R u98 Z1828 98),(R u123 Z3068 123),(R Z4059 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2054,Z3654,Z4160⟩,⟨Z1182,Z2357,Z3895,Z1182⟩⟩,⟨⟨(R u1 Z201 1),(R u63 (R u31 Z1573 31) 63),Z2782,Z4000⟩,⟨Z565,Z1892,(R (R Z3224 u125 125) u128 128),Z4095⟩,⟨(R u82 (R Z916 u66 66) 82),Z2140,Z3735,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1231,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3916,Z1231⟩⟩,⟨⟨Z334,(R u34 Z1720 34),(R (R Z2906 u119 119) u128 128),Z4025⟩,⟨Z657,(R u98 Z1943 98),Z3427,Z4116⟩,⟨(R u18 Z972 18),Z2230,Z3789,(R u18 Z972 18)⟩,⟨(R u82 Z1325 82),(R u98 (R u82 Z2587 82) 98),Z3940,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1763,Z2977,Z4042⟩,⟨(R u80 Z752 80),Z2018,Z3561,Z4134⟩,⟨(R u82 Z1103 82),Z2320,Z3840,(R u82 Z1103 82)⟩,⟨Z1414,Z2656,Z3961,Z1414⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
