import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3506553) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 14832738507) (lf 68726792478765)) (node (node (lf 43431850270731) (lf 1876131) (lf 43431850270731) (lf 43431850270731)) (lf 62125695688745) (lf 63228026183699) (lf 7852597337)) (node (node (lf 10268876947) (lf 128656685744206) (lf 10268876947) (lf 10268876947)) (lf 31339772813337) (lf 52232909905947) (lf 3293463)) (node (lf 120956615032972) (lf 1876173) (lf 106994141352965631956762658) (lf 3342675))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (lf 96218878664843) (lf 113813078204559) (lf 9298240007367613317292)) (node (node (lf 11745222795) (lf 11677769774) (lf 11745222795) (lf 11745222795)) (lf 132503030833297) (lf 7852499029) (lf 139104664395965)) (node (node (lf 10256777027746147745798) (lf 126458467762266) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 11584834534455803985946) (lf 53332555817045) (lf 3457325)) (node (lf 352291) (lf 113263121064070) (lf 57731273482279) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 10939990040) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 62127843418129) (lf 1990771)) (node (node (lf 82209907429036952849072140) (lf 15704342582) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133603213598867) (lf 52232641372183) (lf 1056865)) (node (node (lf 972861642219094152) (lf 16108003440) (lf 972861642219094152) (lf 972861642219094152)) (lf 1548475) (lf 16980353243) (lf 3391803)) (node (lf 1876149) (lf 14027399305) (lf 7047274537) (lf 3342697))) (node (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (lf 11142112670088899674150) (lf 132505178579089) (lf 7852679221)) (node (node (lf 3422740499) (lf 13825065027) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 5973385241) (lf 3383707)) (node (lf 12550627475) (lf 12617973936) (lf 53332555800657) (lf 3342663)) (node (lf 783718705347707014) (lf 129207314784459) (lf 1630362445917274154) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 14027432077) (lf 110016382146554406048989228)) (node (node (lf 43433863536651) (lf 15704809578) (lf 43433863536651) (lf 43433863536651)) (lf 11216124826914660876304) (lf 120410819158163) (lf 1693423836420833336)) (node (node (lf 12147957909) (lf 14630469718) (lf 12147957909) (lf 12147957909)) (lf 3825639449) (lf 12765570287955624935450) (lf 3522841)) (node (lf 120958896734348) (lf 47834058006599) (lf 1089997568963535010) (lf 3473751))) (node (node (node (lf 10134610055) (lf 9664118800) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 114363102445710) (lf 13577380161132188991536)) (node (node (lf 113811198697607) (lf 131953073193006) (lf 113811198697607) (lf 113811198697607)) (lf 16174686353) (lf 14832836821) (lf 139104597278908)) (node (node (lf 1253401) (lf 138553095848026) (lf 1253401) (lf 1253401)) (lf 102816351084699) (lf 68725718605901) (lf 3457327)) (node (lf 1400995) (lf 7047028807) (lf 1612345848116068390) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 10201096216) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 101553901283135817486237712) (lf 1666395641519816754)) (node (node (lf 114908697059469) (lf 12482797626) (lf 114908697059469) (lf 114908697059469)) (lf 1482805) (lf 12617996333166656798742) (lf 3195139)) (node (node (lf 1269787) (lf 16913309820) (lf 1269787) (lf 1269787)) (lf 1548469) (lf 15101305037) (lf 3244349)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 132506789404873) (lf 3457387))) (node (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 132506252353681) (lf 8389566517)) (node (node (lf 5570453523) (lf 1876035) (lf 5570453523) (lf 5570453523)) (lf 34638441930803) (lf 123709622493337) (lf 3326217)) (node (lf 14698373275) (lf 12617973936) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 3825541159) (lf 129207314768011) (lf 130307900137643) (lf 3424627)))) (node (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1695823) (lf 132507057873101)) (node (node (lf 96216999387275) (lf 16912769148) (lf 96216999387275) (lf 96216999387275)) (lf 11879702697) (lf 133055135768722) (lf 68727329366077)) (node (node (lf 1237015) (lf 15435874390) (lf 1237015) (lf 1237015)) (lf 101716906541208) (lf 121510733373595) (lf 3195173)) (node (lf 1261718) (lf 47834057990151) (lf 860261) (lf 3391835))) (node (node (node (lf 13355901063) (lf 119856431841296) (lf 13355901063) (lf 13355901063)) (lf 8633859947400709554314) (lf 62127843434573) (lf 132507057856689)) (node (node (lf 44531361898509) (lf 548918) (lf 44531361898509) (lf 44531361898509)) (lf 63225610018867) (lf 14832803989) (lf 1056863)) (node (node (lf 84628054252200188107210760) (lf 128657893703776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103366643761306) (lf 12839492372788973043788) (lf 3162419)) (node (lf 1384611) (lf 7047028745) (lf 128108608413863) (lf 3342691))) (node (node (node (lf 1812062219) (lf 123155503644696) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 123709085573321) (lf 16443662547)) (node (node (lf 114910844559501) (lf 123157785346106) (lf 114910844559501) (lf 114910844559501)) (lf 4094107701) (lf 5973401685) (lf 3293443)) (node (node (lf 1269899) (lf 138553901154406) (lf 1269899) (lf 1269899)) (lf 2072765) (lf 9298167940976811344076) (lf 3195205)) (node (lf 56628003266567) (lf 58829979639883) (lf 1049465172316979368) (lf 3309933))) (node (node (node (lf 1207006484530044938) (lf 704547) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 96768768688294) (lf 8855446076609906933904) (lf 134706483601589)) (node (node (lf 14161191059) (lf 16241279043) (lf 14161191059) (lf 14161191059)) (lf 34638441930775) (lf 119311240331416) (lf 3522833)) (node (lf 14832328853) (lf 811075) (lf 123709890961617) (lf 3457359)) (node (lf 7046832169) (lf 1679437) (lf 129758144315562) (lf 3309941)))) (node (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 12322848423588720623630) (lf 139104396091597)) (node (node (lf 113809185431687) (lf 113261375242286) (lf 113809185431687) (lf 113809185431687)) (lf 16174686383) (lf 6241820755) (lf 14020102025498824769596)) (node (node (lf 47832447000599) (lf 16912449622) (lf 47832447000599) (lf 47832447000599)) (lf 33539064422427) (lf 120960977617050) (lf 3211559)) (node (lf 53328528744465) (lf 98531217821732469624815622) (lf 1908965) (lf 3244381))) (node (node (node (lf 40133852274697) (lf 128652524994576) (lf 40133852274697) (lf 40133852274697)) (lf 4094009387) (lf 62128917192783) (lf 132506990739632)) (node (node (lf 44533509398543) (lf 15033172022) (lf 44533509398543) (lf 44533509398543)) (lf 63225610002451) (lf 52232775721031) (lf 1056893)) (node (node (lf 119307280507017) (lf 15435874405) (lf 119307280507017) (lf 119307280507017)) (lf 68723570860077) (lf 15101305051) (lf 3473719)) (node (lf 1482921) (lf 15638012103) (lf 1908841) (lf 3457383))) (node (node (node (lf 5033385995) (lf 131951596797976) (lf 5033385995) (lf 5033385995)) (lf 8707709976289488486540) (lf 123709085573265) (lf 1099011914909499570)) (node (node (lf 936845489248256136) (lf 128655343566906) (lf 936845489248256136) (lf 936845489248256136)) (lf 12685058227) (lf 5973401673) (lf 3449251)) (node (node (lf 14698111123) (lf 133057014022256) (lf 14698111123) (lf 14698111123)) (lf 4228341807) (lf 6376087639) (lf 3342661)) (node (lf 96218610196615) (lf 99739700883462732043010058) (lf 59930565173291) (lf 3408241))) (node (node (node (lf 13758734477) (lf 15033172003) (lf 13758734477) (lf 13758734477)) (lf 1450033) (lf 63228026200147) (lf 1103514964915290292)) (node (node (lf 12013756563) (lf 123159127523406) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835947542) (lf 52233044189211) (lf 3277077)) (node (lf 12684796045) (lf 1679561) (lf 15101264080) (lf 3162451)) (node (lf 12416524455) (lf 7315529805) (lf 68727060930667) (lf 3408249))))) (node (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 15906480331) (lf 68727060930637)) (node (node (lf 25839664226311) (lf 15435874339) (lf 25839664226311) (lf 25839664226311)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 7852597305)) (node (node (lf 117108257235091) (lf 131955220676686) (lf 117108257235091) (lf 117108257235091)) (lf 3825655861) (lf 50033349713947) (lf 3375385)) (node (lf 120958896783508) (lf 1876181) (lf 106994141370980030466244642) (lf 3359063))) (node (node (node (lf 79187223900077411688054791) (lf 83572547584016) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129204361732267) (lf 114363102478534) (lf 1974385)) (node (node (lf 13892706443) (lf 15369355310) (lf 13892706443) (lf 13892706443)) (lf 11879653521) (lf 14564368595) (lf 139104127525053)) (node (node (lf 10268893331) (lf 128657491050586) (lf 10268893331) (lf 10268893331)) (lf 11584834533905444192282) (lf 53332555817037) (lf 3359023)) (node (lf 417827) (lf 126457260597382) (lf 57731273252903) (lf 3440993))) (node (node (node (lf 110511187435657) (lf 95667712540696) (lf 110511187435657) (lf 110511187435657)) (lf 7315234829) (lf 62128917192777) (lf 64329148555347)) (node (node (lf 82209907429036952849072136) (lf 16107044918) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 837768498751226002) (lf 12617996333166656897094) (lf 8657969249)) (node (node (lf 972878684850667668) (lf 16241279077) (lf 972878684850667668) (lf 972878684850667668)) (lf 16980091067) (lf 139103322218709) (lf 3440955)) (node (lf 1026919682631073954) (lf 15638143177) (lf 7584161865) (lf 3359083))) (node (node (node (lf 10403045515) (lf 442403) (lf 10403045515) (lf 10403045515)) (lf 11142112670088899674126) (lf 132506252353737) (lf 68727329415253)) (node (node (lf 5570224147) (lf 704579) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 6510288969) (lf 3522823)) (node (lf 14698111123) (lf 1540280) (lf 53332555800609) (lf 3375433)) (node (lf 1035920284480454790) (lf 129207314800843) (lf 1630361895557480490) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 15906611405) (lf 110016824868412175078228012)) (node (node (lf 43433863536647) (lf 16107462768) (lf 43433863536647) (lf 43433863536647)) (lf 11879702701) (lf 133604958691475) (lf 1693423835615526968)) (node (node (lf 14295441557) (lf 15033172054) (lf 14295441557) (lf 14295441557)) (lf 3825541145) (lf 12765570287405265141786) (lf 3178785)) (node (lf 10403111055) (lf 56630151028807) (lf 1089999767986790562) (lf 3490135))) (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 113813011087502) (lf 13577380161132188794928)) (node (node (lf 13892968591) (lf 133052584837166) (lf 13892968591) (lf 13892968591)) (lf 8855234388183685070992) (lf 16443449557) (lf 139104060407996)) (node (node (lf 31338296188951) (lf 15033213024) (lf 31338296188951) (lf 31338296188951)) (lf 846779546229620890) (lf 68725987057749) (lf 3506479)) (node (lf 1466531) (lf 5973352521) (lf 1612345298024710182) (lf 3539297))) (node (node (node (lf 1138699) (lf 113259898847256) (lf 1138699) (lf 1138699)) (lf 11611234445) (lf 123709085573325) (lf 1666395641519685682)) (node (node (lf 97316511015049) (lf 113262180548666) (lf 97316511015049) (lf 97316511015049)) (lf 3825639475) (lf 12617996332616565440534) (lf 3219847)) (node (node (lf 50031738707987) (lf 128658296356966) (lf 50031738707987) (lf 50031738707987)) (lf 16980091061) (lf 16980386013) (lf 3350935)) (node (lf 56628540153895) (lf 1663051) (lf 132506789404841) (lf 3506539))) (node (node (node (lf 13624369291) (lf 1335363) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 8265082710607389065360) (lf 112434676543674628493180980)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 31339772796967) (lf 123709622395033) (lf 3244301)) (node (lf 120409073868947) (lf 581699) (lf 106390194929471084095471648) (lf 3359055)) (node (lf 2751782921) (lf 981897982156300426) (lf 129207851638955) (lf 3473779)))) (node (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (lf 32438747488267) (lf 44535523139655) (lf 132507057873069)) (node (node (lf 113809185431691) (lf 11677384750) (lf 113809185431691) (lf 113809185431691)) (lf 97318524493969) (lf 1089990970819895442) (lf 68727329235005)) (node (node (lf 30238247673875) (lf 15704342614) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 120410684874907) (lf 3227941)) (node (lf 1261710) (lf 56630687883271) (lf 893029) (lf 3440987))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 8633913990596238000266) (lf 53331750412361) (lf 132507057660081)) (node (node (lf 44531361898505) (lf 13825065014) (lf 44531361898505) (lf 44531361898505)) (lf 63225878454323) (lf 16443416725) (lf 1056831)) (node (node (lf 84122774184073) (lf 131956428636256) (lf 84122774184073) (lf 84122774184073)) (lf 102816283967642) (lf 123709890978005) (lf 3359031)) (node (lf 1417379) (lf 99135754527527676485877768) (lf 15504007367) (lf 3359079))) (node (node (node (lf 2885804043) (lf 15369175064) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 132505178595529) (lf 134706483716307)) (node (node (lf 792713258540826760) (lf 12483076154) (lf 792713258540826760) (lf 792713258540826760)) (lf 7852204085) (lf 53332287348809) (lf 3326211)) (node (node (lf 1532059) (lf 131957099724906) (lf 1532059) (lf 1532059)) (lf 16980091061) (lf 6510338139) (lf 3227973)) (node (lf 56628540137479) (lf 50033081278475) (lf 1080992018976014504) (lf 3342701))) (node (node (node (lf 9731940491) (lf 1335382) (lf 9731940491) (lf 9731940491)) (lf 96768768688270) (lf 8855446076609772716176) (lf 139104664330421)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 31339772698647) (lf 123159866572952) (lf 3178773)) (node (lf 12684845197) (lf 630857) (lf 123709823844560) (lf 3490127)) (node (lf 7046897705) (lf 5436448843) (lf 1062978719843958954) (lf 3342709)))) (node (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (lf 90067113590792198824411146) (lf 12322848423588720590862) (lf 139104396091565)) (node (node (lf 11745239183) (lf 11677646894) (lf 11745239183) (lf 11745239183)) (lf 132503030849681) (lf 7852433491) (lf 14020102025498287898684)) (node (node (lf 47832446984211) (lf 123159932829786) (lf 47832446984211) (lf 47832446984211)) (lf 32439015923739) (lf 120960977551514) (lf 3260711)) (node (lf 158336117121048) (lf 127007486189767) (lf 1941733) (lf 3342685))) (node (node (node (lf 9740205152083120300038) (lf 131951059927056) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234859) (lf 53331750412305) (lf 132506990543024)) (node (node (lf 44533509398537) (lf 827446) (lf 44533509398537) (lf 44533509398537)) (lf 63225878437907) (lf 52232775720983) (lf 8658067569)) (node (node (lf 119309428007063) (lf 15436914790) (lf 119309428007063) (lf 119309428007063)) (lf 1423171021246464044) (lf 139103053766869) (lf 3506487)) (node (lf 1876137) (lf 13490512009) (lf 7584161895) (lf 3506535))) (node (node (node (lf 5033517067) (lf 133051108442136) (lf 5033517067) (lf 5033517067)) (lf 1433647) (lf 132505178595473) (lf 2007157)) (node (node (lf 936845489248239752) (lf 131953878499386) (lf 936845489248239752) (lf 936845489248239752)) (lf 16443154611) (lf 5973401625) (lf 3482023)) (node (node (lf 12550627467) (lf 138554572243056) (lf 12550627467) (lf 12550627467)) (lf 4228309039) (lf 6376087631) (lf 3162439)) (node (lf 127005338443943) (lf 99740291179273090748661770) (lf 58830516477995) (lf 3441009))) (node (node (node (lf 918828891648401546) (lf 15033720928) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189365777) (lf 63228026216531) (lf 1135041811574325428)) (node (node (lf 14161240211) (lf 13825253454) (lf 14161240211) (lf 14161240211)) (lf 11437260579666835849238) (lf 51133398278219) (lf 3293461)) (node (lf 14832607381) (lf 1745097) (lf 1859683) (lf 3195219)) (node (lf 11342766217) (lf 7315628109) (lf 62129722712141) (lf 3424633))))) (node (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 14832771277) (lf 68727060930605)) (node (node (lf 43431850270727) (lf 15436374118) (lf 43431850270727) (lf 43431850270727)) (lf 62125695672337) (lf 102158438020455122562727954) (lf 1693423836420964440)) (node (node (lf 12147925139) (lf 133054732320846) (lf 12147925139) (lf 12147925139)) (lf 3825655849) (lf 12765570287955625001034) (lf 3424537)) (node (lf 120958896783500) (lf 125358554317000) (lf 133606435250403) (lf 3408215))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (lf 129205167038635) (lf 936862535504150670) (lf 62129722695761)) (node (node (lf 11745222791) (lf 126455514972206) (lf 11745222791) (lf 11745222791)) (lf 16174686377) (lf 14832804051) (lf 139104597410012)) (node (node (lf 10268893319) (lf 131956025983066) (lf 10268893319) (lf 10268893319)) (lf 103916399648939) (lf 68725987057755) (lf 3408175)) (node (lf 811043) (lf 1646665) (lf 1612345848116297798) (lf 3473761))) (node (node (node (lf 756688309946753158) (lf 10200989720) (lf 756688309946753158) (lf 756688309946753158)) (lf 90673421238059478307651596) (lf 62127843385361) (lf 64329148424243)) (node (node (lf 79724190736521) (lf 16241279030) (lf 79724190736521) (lf 79724190736521)) (lf 1089973376486105250) (lf 12617996333166656897046) (lf 3162371)) (node (node (lf 972878684850667656) (lf 16242221170) (lf 972878684850667656) (lf 972878684850667656)) (lf 139100906021037) (lf 15101305045) (lf 3473723)) (node (lf 1368103) (lf 14564270217) (lf 7584161833) (lf 3391851))) (node (node (node (lf 11476787339) (lf 1335350) (lf 11476787339) (lf 11476787339)) (lf 11142112670088899641358) (lf 123709085524113) (lf 68727329415221)) (node (node (lf 3422773267) (lf 14630469699) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 6510288921) (lf 3211529)) (node (lf 12550627467) (lf 1540272) (lf 53332555735073) (lf 3424585)) (node (lf 1384489) (lf 120410416439435) (lf 130307900334283) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 14832738445) (lf 110016824881924623227781164)) (node (node (lf 9961593089371192508422) (lf 16241279011) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524526737) (lf 133605361344659) (lf 2072701)) (node (node (lf 14295670933) (lf 827478) (lf 14295670933) (lf 14295670933)) (lf 12416622745) (lf 121510733439179) (lf 3244321)) (node (lf 10335993998) (lf 56630687899719) (lf 1876069) (lf 3539287))) (node (node (node (lf 13355835527) (lf 113259361976336) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 1712209) (lf 13577380161131920359472)) (node (node (lf 7600842263877932630150) (lf 138550143057966) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1466419) (lf 14564368533) (lf 1139544861982818492)) (node (node (lf 84628054252200188107210772) (lf 15369764960) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366643826858) (lf 68725987057741) (lf 3522863)) (node (lf 1859747) (lf 7047094345) (lf 128108608643239) (lf 3162467))) (node (node (node (lf 2885787659) (lf 10201251864) (lf 2885787659) (lf 2885787659)) (lf 15906218155) (lf 132505178595533) (lf 1666395090623021106)) (node (node (lf 114908697059465) (lf 12482953274) (lf 114908697059465) (lf 114908697059465)) (lf 4094074931) (lf 1777753) (lf 3260675)) (node (node (lf 50031738707979) (lf 131956831289446) (lf 50031738707979) (lf 50031738707979)) (lf 1548461) (lf 16980353237) (lf 3547567)) (node (lf 30239724199943) (lf 50033081294923) (lf 132506789159081) (lf 3539307))) (node (node (node (lf 13624500363) (lf 13825064995) (lf 13624500363) (lf 13624500363)) (lf 97318524477583) (lf 8855378520966094717072) (lf 139104664576213)) (node (node (lf 10403094675) (lf 15704342595) (lf 10403094675) (lf 10403094675)) (lf 31339772796951) (lf 123159866671304) (lf 3211535)) (node (lf 120409073868939) (lf 614467) (lf 106390194929471083827036192) (lf 3408207)) (node (lf 7046766631) (lf 1053955576194228362) (lf 129758144512202) (lf 3506547)))) (node (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (lf 58827831894059) (lf 44535523106831) (lf 139104127639757)) (node (node (lf 9731956871) (lf 102266258800686) (lf 9731956871) (lf 9731956871)) (lf 132503030849705) (lf 133055538421906) (lf 14020102025498824900700)) (node (node (lf 47830433718291) (lf 16107044950) (lf 47830433718291) (lf 47830433718291)) (lf 33539064487979) (lf 120960977617098) (lf 3309861)) (node (lf 1228942) (lf 98530627489893313900199942) (lf 958565) (lf 3473755))) (node (node (node (lf 13745036271623) (lf 15369109520) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 62127843434569) (lf 132506789224625)) (node (node (lf 26940249612303) (lf 704566) (lf 26940249612303) (lf 26940249612303)) (lf 32439284424723) (lf 52232775721043) (lf 778303)) (node (node (lf 101715094462613) (lf 133055940280416) (lf 101715094462613) (lf 101715094462613)) (lf 1548349) (lf 123709890977997) (lf 3408183)) (node (lf 1482915) (lf 14027399367) (lf 15504007335) (lf 3408231))) (node (node (node (lf 5033287691) (lf 126454038577176) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 114912858284177) (lf 16309313747)) (node (node (lf 936828446616682632) (lf 15369453626) (lf 936828446616682632) (lf 936828446616682632)) (lf 7852236853) (lf 6510288983) (lf 3350935)) (node (node (lf 1794203) (lf 133056611369066) (lf 1794203) (lf 1794203)) (lf 16980091053) (lf 6510338135) (lf 3260741)) (node (lf 88858040197222780681601030) (lf 58829174300683) (lf 1925227) (lf 3285391))) (node (node (node (lf 11611021453) (lf 14630469667) (lf 11611021453) (lf 11611021453)) (lf 96768768655502) (lf 1728595) (lf 1135041812513980628)) (node (node (lf 12013723795) (lf 13825130574) (lf 12013723795) (lf 12013723795)) (lf 34638307581975) (lf 1794139) (lf 3195157)) (node (lf 14832328845) (lf 696397) (lf 15101296856) (lf 3539279)) (node (lf 7046766601) (lf 6241755211) (lf 129207784521898) (lf 3252619)))) (node (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (lf 90068884532266470469812234) (lf 12322848423038629232654) (lf 8855504637150434525356)) (node (node (lf 13892722831) (lf 119858445107246) (lf 13892722831) (lf 13892722831)) (lf 11879686289) (lf 6241853525) (lf 139104664527069)) (node (node (lf 47832446984199) (lf 14630559834) (lf 47832446984199) (lf 47832446984199)) (lf 11584834534455804051498) (lf 120410617757850) (lf 3244331)) (node (lf 158336117121040) (lf 113812943986823) (lf 2007269) (lf 3318163))) (node (node (node (lf 9740205152083657170950) (lf 133050571571216) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094042157) (lf 62127843434513) (lf 132506722107568)) (node (node (lf 44533509529617) (lf 1876022) (lf 44533509529617) (lf 44533509529617)) (lf 92487031301390908245950482) (lf 48934106488855) (lf 8658067553)) (node (node (lf 119309428007061) (lf 15704342629) (lf 119309428007061) (lf 119309428007061)) (lf 12685107381) (lf 14832853205) (lf 3522871)) (node (lf 1482925) (lf 14564335817) (lf 62129454243913) (lf 3211625))) (node (node (node (lf 9597722763) (lf 138548666662936) (lf 9597722763) (lf 9597722763)) (lf 25841409253391) (lf 132506252353741) (lf 8389566579)) (node (node (lf 1204243) (lf 133053390143546) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 6510288981) (lf 3514795)) (node (node (lf 14698111115) (lf 138554706460786) (lf 14698111115) (lf 14698111115)) (lf 12685090993) (lf 6376054863) (lf 3211591)) (node (lf 127004935774343) (lf 120410416455883) (lf 1630362445917470794) (lf 3457393))) (node (node (node (lf 1171471) (lf 1876003) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 50033618214931) (lf 1990887)) (node (node (lf 14161436819) (lf 15369617486) (lf 14161436819) (lf 14161436819)) (lf 11437260579116744491030) (lf 51133398278171) (lf 3162391)) (node (lf 14832607373) (lf 1876169) (lf 63229100089443) (lf 3277139)) (node (lf 15637749927) (lf 7315496973) (lf 62129722712109) (lf 3449251))))) (node (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 15906513101) (lf 68726792233005)) (node (node (lf 43433863553039) (lf 15704342563) (lf 43433863553039) (lf 43433863553039)) (lf 62125695639569) (lf 133605361361107) (lf 1693423836420964408)) (node (node (lf 14295408787) (lf 138552290541646) (lf 14295408787) (lf 14295408787)) (lf 3825655833) (lf 12765570287955625000986) (lf 3490073)) (node (lf 990895282450497676) (lf 1630279) (lf 1053968771944571042) (lf 3424599))) (node (node (node (lf 10134560903) (lf 95667175669776) (lf 10134560903) (lf 10134560903)) (lf 102816082649227) (lf 114363102478478) (lf 13577380161132188991568)) (node (node (lf 13892706439) (lf 128654538260526) (lf 13892706439) (lf 13892706439)) (lf 132503030800529) (lf 14295916693) (lf 139104597409980)) (node (node (lf 83573018345606) (lf 133055537627226) (lf 83573018345606) (lf 83573018345606)) (lf 103916399648923) (lf 68725718605909) (lf 3440943)) (node (lf 1368227) (lf 5436416071) (lf 1612345848116297766) (lf 3490145))) (node (node (node (lf 900812294115631238) (lf 102264782405656) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 62128917192721) (lf 1666395641519816786)) (node (node (lf 97316511015053) (lf 16912449590) (lf 97316511015053) (lf 97316511015053)) (lf 1089970077883973778) (lf 12617969311018801217558) (lf 3187075)) (node (node (lf 972878684850651272) (lf 16912449637) (lf 972878684850651272) (lf 972878684850651272)) (lf 16980091067) (lf 139103322218701) (lf 3522875)) (node (lf 30239724216359) (lf 15638012041) (lf 108807456308923179341512744) (lf 3441003))) (node (node (node (lf 13624270987) (lf 12482723875) (lf 13624270987) (lf 13624270987)) (lf 11142112669538808283150) (lf 132505178546321) (lf 8389566549)) (node (node (lf 5570256915) (lf 15033172035) (lf 5570256915) (lf 5570256915)) (lf 9002857885867424759956) (lf 5973286937) (lf 3227913)) (node (lf 14698111115) (lf 1507504) (lf 106390194929471084095537232) (lf 3244363)) (node (lf 3288670247) (lf 129206509461643) (lf 130307900334251) (lf 3391859)))) (node (node (node (node (lf 89070240874630) (lf 3441021) (lf 89070240874630) (lf 89070240874630)) (lf 58827026571307) (lf 15906480269) (lf 139104396091627)) (node (node (lf 9731956875) (lf 16241680498) (lf 9731956875) (lf 9731956875)) (lf 132503030849709) (lf 119860996235410) (lf 68727329366109)) (node (node (lf 954862087250813074) (lf 1876054) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416524441) (lf 121510733439131) (lf 3178789)) (node (lf 10335993998) (lf 56630687948871) (lf 827491) (lf 3359067))) (node (node (node (lf 11208417415) (lf 9664380944) (lf 11208417415) (lf 11208417415)) (lf 6862972516324592599178) (lf 53331750412365) (lf 132507057856721)) (node (node (lf 1187857) (lf 12482723894) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 16443482325) (lf 1139544861982818492)) (node (node (lf 84628054252196339615170568) (lf 126458870415456) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103366643826842) (lf 12839366271999406669900) (lf 3244337)) (node (lf 10773348927599370633250) (lf 5436416009) (lf 15638257863) (lf 3309923))) (node (node (node (lf 5033271307) (lf 119856968712216) (lf 5033271307) (lf 5033271307)) (lf 12685025453) (lf 114912858316945) (lf 16443662563)) (node (node (lf 114910844559503) (lf 119859250413626) (lf 114910844559503) (lf 114910844559503)) (lf 7852171315) (lf 53332287348821) (lf 3285391)) (node (node (lf 1269907) (lf 133056342933606) (lf 1269907) (lf 1269907)) (lf 16980091053) (lf 16980353229) (lf 3178821)) (node (lf 56628540203047) (lf 58829040082955) (lf 1080992019110461608) (lf 3244397))) (node (node (node (lf 24740152582155) (lf 13825761358) (lf 24740152582155) (lf 24740152582155)) (lf 792729753094504590) (lf 8855446076609906966672) (lf 139104664576181)) (node (node (lf 12013707411) (lf 16107044931) (lf 12013707411) (lf 12013707411)) (lf 34638441930791) (lf 123159866671256) (lf 3490065)) (node (lf 12684845205) (lf 680003) (lf 106390194929469984315408416) (lf 3440975)) (node (lf 3825606697) (lf 1053962173263995018) (lf 129758144512170) (lf 3539315)))) (node (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 12322848423588720623686) (lf 139104127639725)) (node (node (lf 96216999387271) (lf 11677491246) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 1744981) (lf 14020102025498824900668)) (node (node (lf 47830433718279) (lf 16241279062) (lf 47830433718279) (lf 47830433718279)) (lf 33539064487963) (lf 990912328639266970) (lf 3326245)) (node (lf 10335993998) (lf 98531217785703672605851654) (lf 1876195) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 126453501706256) (lf 22541666230281) (lf 22541666230281)) (lf 3288703019) (lf 44535523123217) (lf 132506990739664)) (node (node (lf 44532435656719) (lf 14630469686) (lf 44532435656719) (lf 44532435656719)) (lf 63225878470707) (lf 48934106587159) (lf 210015311609918)) (node (node (lf 119307280507029) (lf 138553498501216) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860085) (lf 139103322218715) (lf 3424567)) (node (lf 1417385) (lf 14564270279) (lf 1044962122311188646) (lf 3424615))) (node (node (node (lf 2885902347) (lf 128653061865496) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 132506252353743) (lf 16309313715)) (node (node (lf 936845489248256140) (lf 126456320278586) (lf 936845489248256140) (lf 936845489248256140)) (lf 12416622771) (lf 53332287348761) (lf 3416479)) (node (node (lf 12550627475) (lf 138554169589866) (lf 12550627475) (lf 12550627475)) (lf 4228341815) (lf 6510338127) (lf 3293509)) (node (lf 88859811084653856798556166) (lf 58829979607051) (lf 59930565173323) (lf 3375473))) (node (node (node (lf 13758505101) (lf 14631067738) (lf 13758505101) (lf 13758505101)) (lf 96218677297294) (lf 50033618231379) (lf 1135041812513980596)) (node (node (lf 14161207443) (lf 119860592590926) (lf 14161207443) (lf 14161207443)) (lf 11437260579666835947558) (lf 52233044189267) (lf 3227925)) (node (lf 14832607387) (lf 11953940565911115726914) (lf 15101296848) (lf 3211601)) (node (lf 11879653543) (lf 6241787981) (lf 1941613) (lf 3375481)))) (node (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 114912858300559) (lf 9298226494919463764140)) (node (node (lf 113811198713999) (lf 123156980039726) (lf 113811198713999) (lf 113811198713999)) (lf 16174686381) (lf 7852466261) (lf 139104664527037)) (node (node (lf 10256632912558071889926) (lf 15369715802) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11584834534455804051482) (lf 1810525) (lf 3309867)) (node (lf 319523) (lf 127007486173319) (lf 1892455) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 138548129792016) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 62128917192781) (lf 1085497268139327664)) (node (node (lf 82208726765350394861289480) (lf 15435874358) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 133603213615283) (lf 52232641470487) (lf 1056881)) (node (node (lf 828746454143238280) (lf 15705350250) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685107373) (lf 139103053766861) (lf 3359035)) (node (lf 1876141) (lf 15638077641) (lf 7047274569) (lf 3309929))) (node (node (node (lf 10403029131) (lf 11677319203) (lf 10403029131) (lf 10403029131)) (lf 91276186993368266130636814) (lf 123709085556881) (lf 7852679253)) (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 53332287332377) (lf 3547567)) (node (lf 14698373275) (lf 12617973936) (lf 1843297) (lf 3260743)) (node (lf 127005338427527) (lf 129206509478091) (lf 1630362445917470762) (lf 3482023))) (node (node (node (lf 25839664226315) (lf 1335397) (lf 25839664226315) (lf 25839664226315)) (lf 26941189333009) (lf 63227757748243) (lf 1982694)) (node (node (lf 1243039680132456466) (lf 126457662455886) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 1515577) (lf 51133398212635) (lf 3277079)) (node (lf 103364428988556) (lf 1745101) (lf 106993846205060452603936802) (lf 3293523)) (node (lf 12416589993) (lf 14027432139) (lf 68726792478797) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257e4198283113d 0x105a4b0c5930c15 0xe124b1c4390aae 0xed42134965877a) (w 0x205c3d949678856 0x25ae3fe872692d3 0xcba4b6c5bb125d 0x1ff43fd496f8292)) (q (w 0x25ce3fe87da92e3 0x205c39149758ff6 0x25e62dd88a492ef 0x25ee3fd87fd0f45) (w 0x16ec342497d8ada 0x1b8440a86b692ff 0x260e40b87f69303 0x261636c87fb0d11))) (q (q (w 0x20524c3c8170f3d 0x1adc3cf8989902e 0x1fda4c6c56d1317 0x205c39f498f92d2) (w 0x253422388368e7f 0x264e36d87b89323 0x26243fb49958b56 0x1cca4cbc6b71313)) (q (w 0xf8c28a49839306 0x266e1ff89649333 0x20544cec8170fad 0x113c22a8384933f) (w 0x268636e880088ab 0x182c3a987f50f9d 0x1ea4377460b86ee 0x268e11482768ddf)))) (q (q (q (w 0x1f5a4d2c1cf04c1 0x52419849a792ee 0x26ae40f86b69353 0x64a4d6c3870855) (w 0x26c60ca89af81e6 0x15b24d9c1250329 0x24224dac4470332 0x14624dbc5530aaa)) (q (w 0x156448d49b982c6 0x98a4dbc9b71216 0xb0400749bb842a 0x201439849bd8356) (w 0xee42d885d08e63 0x19a419b86968b63 0x171431449bf8d72 0x26743d949c18502))) (q (q (w 0x18a24e2c6271387 0x17e42dd868b12ea 0xcd44b749c78d72 0x272616b82c292df) (w 0x272e124824d0d4d 0x1bda4e6c60f0c6d 0xd440c246f78fea 0x15dc251899a939f)) (q (w 0x274628d85190aea 0xddc3cc87f50ea5 0x183c2f6452f8a5e 0x275618681c293a7) (w 0xd9a4ebc4eb0af1 0x20343d049d98532 0x115c2bc49db9016 0x277e05588f493bb))))) (q (q (q (q (w 0x3a4f0c0ab0325 0x2ac45949e390e6 0x28400749e59126 0x1e9a4f3c89310ca) (w 0x1f7c3b849e98f52 0x27b6231857893d7 0x1cac4f7c7a90ee5 0x27ce36c873693e3)) (q (w 0x5644fac15d001d 0x55c0ad800e93ef 0x27ee40b878e93f3 0x27f62a583510311) (w 0x3a4ffc80d0e81 0x55c0ad887790ee 0x156448c4a0182be 0x22440074a039252))) (q (q (w 0x281e43d800e940b 0x544504c869001d 0x1d62506c14f1417 0x283e38b83770daa) (w 0x150c508c4510709 0x284e2ba85790a8e 0x1ada508c5351421 0x112c2bb4a159036)) (q (w 0x13ac27483850a8e 0x150c1c24a179426 0x94c1b24a198a8e 0x28761a786ab1437) (w 0x146a4eac30f13a9 0x23da50fc53f07ba 0x2422510c89d0156 0x23d2511c55b0aba)))) (q (q (q (w 0x28c47b4a25942e 0x1b6c3944a2790ee 0x281c05188f89453 0x23d4051800e9457) (w 0x28b6515855510e6 0x28be2ab855d1215 0x6440918a2d945a 0x1c8c1324a318326)) (q (w 0x2ac44f4a338dc2 0xbfc17d4a3591f2 0x23d4055889a946f 0xe1251cca350aaa) (w 0x156445b4a3b8896 0x156448f4a3d916a 0x22040074a3f921e 0x2422520c3851103))) (q (q (w 0x156c2ae887313ee 0x291640b87329487 0x1a24523c98305f5 0x26843444a499172) (w 0x292e36e873a9343 0x29362cd859d0d49 0x1e0a527c7fd0f0d 0x294e3fb8a51902e)) (q (w 0x295631686df0fc5 0x207252bc865001d 0x1adc3948a598fbe 0x1cb252dc2650e53) (w 0x297e1328a5d8dbe 0x1dba4d0c9a10f15 0x8841394a61949e 0x298e14583648443)))))) (q (q (q (q (q (w 0x14fc1c24a65869e 0x29a626a88b494cf 0x29443cf4a6b9172 0x29be406880a94db) (w 0x594538c0a30325 0x29d614581c294e7 0x27541ad828b1129 0x21a643488d5115e)) (q (w 0x21944598a73001d 0x243c43981c290cb 0x29e63a7837694ef 0x29ee2cd859d0d4d) (w 0x22464a488910385 0x1c5a53ec34f06c9 0x64a36ac1af0daa 0x48c0c847178142))) (q (q (w 0x29d2540c16114ff 0x91c1964a758522 0xcba541c33f06c2 0x15544664a858686) (w 0x28444c4a8791a2 0x2840cb4a898146 0xd82546c1651517 0x27fc39a4a8f8532)) (q (w 0x2a4e17e831f1523 0x1daa54ac1630321 0x2a663cf8a97902e 0x1e143c8c80d0f21) (w 0x2a763db85a89537 0x2a7237ac8070de9 0x1b0445c4a9d8db2 0x70c53a8a7c953f)))) (q (q (q (w 0x21ec4968937113e 0x25ae4b5873694eb 0x112c21384010aed 0xa7c1b24a7d8156) (w 0x108c20083849543 0x2a962258aa38aee 0x2482553c3e50a29 0x2aae4a78aa988f6)) (q (w 0x18b2556c5bb0b51 0x21840074aaf9386 0x21be437800e9563 0x1742559c6c1125d) (w 0x2ad631d8639077e 0x24ca55bc7a9103d 0x18f255cc6bf0d82 0x1f7255dc3bd0786))) (q (q (w 0x135444d46db8db6 0x114c2e483c8957b 0x166c2038620957f 0xdec1bf84729583) (w 0x10a40188a069587 0x15e44db88f902ce 0x2b160ca819301e6 0xb8418881ff06c9)) (q (w 0x2b2632e8688958f 0x19f436c89350ff6 0x271c315892f0fb6 0x189a565c5f90d62) (w 0x24d43eb867d12da 0x2924399865d0dc2 0x71445c811905f6 0x136c565827904ea))))) (q (q (q (q (w 0x17e417f86b50d62 0x15742aa88f90156 0x189c4ba868a9597 0x49409189f4959b) (w 0x21444fac1950326 0x2ac43d89b709b6 0x2b3e2ae855511f2 0x26da568c39f0851)) (q (w 0x78a569c87b13ea 0x9e413a81f90066 0x21ec17f892f138e 0xe6c2798ac495ab) (w 0x2b2c216842915aa 0x2ac5678ad310a2 0x2b162ae855511f2 0x9d413b828f0465))) (q (q (w 0x59c0b48127005e 0x6540c989f501e6 0x26dc0558ac51266 0x24dc43d855d11f2) (w 0xc42562c5551262 0x64a565c1b7037a 0x2b4e4db8acf82aa 0x73c32c865b1491)) (q (w 0x1ac433e892f0b0e 0x22e4496887b0d6a 0xcd419788d09493 0x202c17c8699056e) (w 0x1fe437086d70e66 0x24d432e86890fee 0x146426d851f1492 0x3dc07a88b910a2)))) (q (q (q (w 0x1ad435881110246 0x26dc0b1855505fe 0x29c51681630322 0x24dc562889f15a6) (w 0x15742aa89b711f2 0x2b163fe87e89493 0x9c4203824d0c3d 0x24cc44f863d0c72)) (q (w 0x16e44b681c5039e 0x1fdc39a868705ee 0x1f943f386e10dae 0x24b435a86b10c92) (w 0x1974498892f0afa 0xffc1f74ad5926e 0x1f0e4ce87c295af 0x1f9256cca491215))) (q (q (w 0x101c30f4adb902e 0x6ec103863d0c72 0x2b7e20083ec95bb 0x2482570c5190a3a) (w 0x1cd2571c8b7039e 0x642572c7e7101a 0x81c1e44ae7829e 0x5fc16e8311040a)) (q (w 0x14f403d838509de 0x14641ee8421083e 0x3dc0758acb0a3a 0x58c04e80a30322) (w 0x2bae3fb868a95d3 0x1f0e31587c30bc1 0xc74576c73f0fed 0x58c5188ae895df))))))) (q (q (q (q (q (q (w 0x29c4db890f13c6 0x2b7a574ca490146 0xccc28e851900ca 0xadc23a88cb02d2) (w 0x2b7e3248647055a 0x155c5248ae911e9 0x18ec4ac4a4995b2 0x2ba62cd861e95b3)) (q (w 0x2444578c67d122d 0x17e42dd8acc95e7 0x29245674acd8d62 0xb5c16e832e9493) (w 0x292652489b695eb 0x85415683331199 0x1ccc13382f70416 0xbda57bc6b50e46))) (q (q (w 0x2bee1338af992d6 0x2bf635a82b7042a 0xccc57fc2490461 0x5a40518b01865e) (w 0x21ec2ae89b711f2 0x29c4fc8b009607 0x19457f4b018146 0x246a57fc32f0666)) (q (w 0x2c040b488f90ab6 0x1b1257fc87b15fe 0x43878b05900a 0x83c10b8b07835e) (w 0x2bf457f88d0841f 0xab412d807d126a 0x2c2e32f86889613 0x178c1e7837709be)))) (q (q (q (w 0x1bfc0008121042e 0x1b2c367874f0d92 0x1d6c3ae875f0d8e 0xdac1d4801f072a) (w 0xbec2d385ab0b22 0x1fdc3e287370f6e 0x1c9c37086d70db2 0x1ad435887230e4a)) (q (w 0x85e2be85550aae 0x85c132827906cd 0x1f452486b50572 0x2c242aa89170346) (w 0x240458088d8842f 0x22244aa8557056e 0xab412d82171262 0xf3e2728688842f))) (q (q (w 0x1b84426865b0fee 0x123457b8a310cb2 0x28c053800f02c6 0x243c43988f50b0e) (w 0x1f435885551226 0xbea26fc9b7145e 0x1fdc39b86890976 0x1c9c32d86e10db2)) (q (w 0x123413386590e46 0x29c4688a07042a 0x23e457f85870146 0x21ec49689311216) (w 0x85c51789b709be 0x1f435a86b1055a 0x2b5210bc25b0b3e 0x29c51546cf8b3e))))) (q (q (q (q (w 0x28bc47c8aff0582 0x234436789350ebf 0x99c12d8931042a 0x1b64393826504f2) (w 0x1f410b82f70e6e 0xb0446646cf8d6a 0x85426f80a3001e 0x244c43988f5014e)) (q (w 0x64226fc5550aae 0xb641638a2b81ea 0x280419983310356 0x15f456f4a49814e) (w 0x241c48288f70cba 0x1cd436b87e71492 0x137c2ab85530416 0x1b6439382670d9e))) (q (q (w 0x1ad410b82f70e6e 0x244a26fc59f00fa 0x137c5434a498aaa 0x1c9c1338a49042a) (w 0x85c17b87370db2 0x85e367807d0d6a 0x28d226fc80d0fcd 0x155c51c46cf945e)) (q (w 0x85e10b86cf8d9e 0x1ad43248ae505f1 0x85c0e786ce946b 0x1a2425d82f8842f) (w 0x1b8436b87f70e6a 0x1ad435887e50fce 0xbe44c186888d9f 0x1b3c32584bf096a)))) (q (q (q (w 0x234225ac6b50d62 0xab425fc2b71606 0x23e432e80ab096a 0x19f449a8a2f1216) (w 0x1b3e10b8937125e 0x23d446680ab1601 0x29262aa855710e6 0x155457982ad056e)) (q (w 0x2b7e088819095ab 0x1fdc370873305f2 0x58c35a86b10d12 0x23d405180a713c6) (w 0x213257fc5550aae 0x2bfc2728b019462 0x28c05389e302c6 0x26dc2aa855711ea))) (q (q (w 0x2b5610b86cf15aa 0x2bcc57fc65d1231 0x1b3c2aa8ad51613 0x8541334217842e) (w 0x85c2aa88b48d9f 0x19fa10bc2171172 0xc1c4284ad58c82 0x58c45c8b0d9462)) (q (w 0x23e405180a7140e 0xbf2587c9b7145e 0x2b9635a864915ca 0x11a587cb0f042d) (w 0xa40c84b11878a 0x2c562cf867e9627 0x28c458bc16313c5 0x23d442680a70146)))))) (q (q (q (q (q (w 0x155c10b8307136e 0x155445a8b0f0aaa 0x1b140004217961e 0xed41d146c58d8e) (w 0xc00481268d8f 0x26164c2880e961f 0xbea58cc9ff0f69 0x29bc3ec4b1b860e)) (q (w 0x2c7e5878196963b 0x2c7a590c0310851 0x19743254b1f82ce 0xbec4c1868a9647) (w 0x26dc10b8ace9307 0x10ac3638426842f 0x2c9612382328d8f 0x1d04593c80d0e49))) (q (q (w 0x9dc59282749653 0x69c0d482769657 0xd8a595cb2b165b 0x114c1c24b2f866a) (w 0x1ad415b83229663 0x2cd60e782669667 0x1a6236fc6df0e8d 0x5544db47478cba)) (q (w 0x19242bd85ec966f 0xf8c1178b09049a 0x23d412d8267039e 0x85c35a89b71472) (w 0x82c0d485550aae 0x1b5c39282b70626 0x1d0c36c87e90e82 0x2ce6569806500fa)))) (q (q (q (w 0x12421e7c307079d 0x146c252819101ee 0x23d41f18b3b8a3a 0x2ce45998149136e) (w 0x82c2aa8557042e 0x3dc0c84b398c82 0xf8c0b48b3a967b 0x85c4db88f5119a)) (q (w 0x65a59dc5550aae 0x2ce459d4b3f8222 0x2ce62aa88b50c82 0x114c21380a71459) (w 0x9342058621070a 0x123424386550bda 0x85c1f1851d0a36 0x23d448b81551683))) (q (q (w 0x155459c8557121e 0x16242fa4b39936e 0x24144a2888f07c6 0x2d160e785aa9687) (w 0x17d432a81550a39 0x26dc5a188f507c6 0x155c10b8af30b3e 0x1a525a1cb390aaa)) (q (w 0x1b8428d88090a3e 0x192451687e502c6 0x22d421582b7014e 0x17dc2cf85b31612) (w 0x17d42f8857b0b12 0x246447a8b3b07c6 0x85c358890f10e6 0x190459c85550aae))))) (q (q (q (q (w 0x165c2c447e59686 0x29c0ca4589835a 0x1f963f289b69613 0x17d259cc2ad15f1) (w 0xc8259dc06900d6 0xf8c2154b438416 0x18ec1df846a968f 0x19c2fa4b498c72)) (q (w 0x197425a4b4b80ca 0x2d3e59e851c969b 0x23e405383e3145a 0x26dc3f28217145e) (w 0x2d0447c4b51966e 0x65c07b8a2f0922 0x12945a887e5125a 0x26dc59b851d0a36))) (q (q (w 0x17d432a84909683 0x146c2528b4101ee 0x65c4db82170a3a 0x23e259bcb3716a2) (w 0x26dc59b83e3145e 0x23d210bc2170fca 0xf8c3f2c8f90aaa 0x2baa59bca2f136e)) (q (w 0x16ec3454b418b76 0xadc54288d096a3 0x183c2f74b53855a 0x2d5e32d864896ab) (w 0x1a924cec99d0ed5 0xcd43544b598cb6 0x2a4417b4b5b8cb6 0x2d7e30786a496bb)))) (q (q (q (w 0x19325b0c3071099 0x1940c94b63856e 0x14ec5334b6580d2 0x14725b3c51514cf) (w 0x28bc3f24b6993ee 0x2dae35a8b348fcb 0xc44f18555140d 0x2db421587e496db)) (q (w 0x64c0ca816702c6 0x2d3a5b6c9b7166e 0x1f940538a2d02c6 0x28b65b689b7166e) (w 0x1f9a59bc4ab0cf1 0x17dc5ac4b4f964e 0x2a4418e4b598c8e 0x1f263ef87c896db))) (q (q (w 0x2dbe35582e50d49 0x2dc6124824f04e5 0x78a5b9c1f704e5 0x9cc13b81f7005e) (w 0x2cac034827696eb 0x2de615b831e96ef 0x1f125bdc2150bc1 0x2dfe39a8b7d901a)) (q (w 0x65a5c0c65b0d4d 0xb641614b8382aa 0x6525c2c6a90cb2 0xa8c0694b87805e) (w 0x2e2e0aa85189713 0x2e3633e85870cb1 0x18725c7c4530851 0x48c0074b918c66)))))))) (q (q (q (q (q (q (q (w 0x17dc3554b93824a 0x1fa43fe87c6972b 0x17dc32385dd0f8f 0x146435583cb08ea) (w 0x1b7c18e47e98a36 0xf3c15b8aee972f 0x245c5248215116a 0x1ac428c848d01fa)) (q (w 0x242c5178a390d6a 0x3c0b18a2d1226 0x1f940518873014e 0x18da577c9b715a6) (w 0x269c1314b998b92 0xcd42a08aee934f 0x85a577c9b7042e 0x24425cdc9b70a82))) (q (q (w 0x11430e857d157e 0x13bc0dc81bd0fd2 0x122433c8917070a 0x1aac3548421091a) (w 0x2bbc5cd851b0a32 0x2744878a2d1226 0x29c0078163143e 0x85c56980a310e6)) (q (w 0x1fa609487e5136e 0x2bf42e481c50b6d 0x95c52483850c3a 0x1aa435280fd0912) (w 0x28e403e8a2d0a32 0x58c50f8a2f15a6 0x29263f289b7042e 0x172402281fb0b6d)))) (q (q (q (w 0x7341074045957e 0x1c8c57b8263038e 0xa0c2b7879f0dc2 0x13bc0228915088e) (w 0x292428f853b14ce 0x1f410b86b50d62 0x24344898a2f1472 0x58c06e887111c6)) (q (w 0x26dc05180a7001e 0x27441781990252 0x198432d8ad30fca 0x242c27287e915e6) (w 0x28b4487867d0b16 0x244445a830710e6 0xe6c533851a808b 0x85c48880450842))) (q (q (w 0x29c0078163121e 0x2b4c3f280a310e6 0x150428d4045936e 0x26dc0b1821703f7) (w 0x28c43980a7001e 0x1f12107cad30fca 0xd1c198456f964e 0x82c10a88cd1493)) (q (w 0x244c5178a39042e 0x29c0078163145a 0x2b4c3f280a310e6 0x2ce45c64abf936e) (w 0x123418381cf16d6 0x1ad42be8917116a 0x28bc51c89b700fa 0x3c4878a2d1226))))) (q (q (q (q (w 0x1f940518873014e 0x1143f4865b15a6 0x2dac45a47e9957e 0x178c3e286d70e4a) (w 0x83c1e58abf0fd2 0x28b4489807d008a 0x2c045698a2f1472 0x28c053800f02c6)) (q (w 0x2b4c4db87e510e6 0x83e0b48332808b 0x18da3f4c1cf05ed 0x12bc35548738bee) (w 0x1de64028778945f 0x196c3444abf8e9e 0xbec15684bb171a 0x1b643fb873705ee))) (q (q (w 0x2dac39187270dc2 0x1d7c2468a87042a 0x1ad4358867f161a 0x28b4498892d00fa) (w 0x21ec007816304b6 0x1f940518555014e 0x28e40e7859f136e 0x22e4022855d15a6)) (q (w 0x19323afc0450aaa 0x147423a80fd097e 0x28b449885e30796 0x58c2ae8a3904b6) (w 0x28c053887b001e 0x22e44db8ad30fca 0x1d7c497867d126a 0x1f9c3e280450aaa)))) (q (q (q (w 0x28b45158b02897f 0x58c2ae8a3904b6 0x28c053887b001e 0x15544db8ad30fca) (w 0xe6c2db47c5808a 0x1aa43458a670b72 0x71432d83350976 0x2bf425a831d05f2)) (q (w 0x1cdc3e28a87056e 0x1c9c37086d90fee 0x85c35a86b10e46 0x24c42ae8a3900fa) (w 0x28b433e858b126a 0x3c0b18b0d125a 0x1f9405180a710f6 0x24bc45c89b715a6))) (q (q (w 0x12ee02285550ebe 0x1a2c26383a90b8d 0x1b743de87f70f16 0x1ccc39d86cb0dc2) (w 0x4640d782f90e22 0x2144330864309b6 0xa0c5a98a31096a 0x99c13181c704f6)) (q (w 0x1ad435884bf0976 0x157451c807d042e 0x274419892b10f2 0x58c586867d126a) (w 0x28c053887b001e 0x22e44db8ad30fca 0x1142aa875f125e 0x1f1454342178e82)))))) (q (q (q (q (q (w 0x28e45168931042a 0x1142aa8ad30aba 0xbe408c8850896b 0x1f1454382b71462) (w 0x12d410b86d70e6a 0x19f445c8935161a 0x3c0b1875f125e 0x1f9443d80a3014e)) (q (w 0x2b4c0228555136e 0x197448340458d6a 0x12d62998a10842f 0x2ac225dc5750af2) (w 0x21ba25fc0a70156 0x58c25f8899014a 0x6540c880631442 0x1b2e05389b2898f))) (q (q (w 0x18aa36bc3430d51 0x1ac45a846d984f2 0x1b860e282fa8dbb 0x1f5a391c5f90d35) (w 0x17e4315473394a2 0x1cee3fe87b68e6f 0xe123a0c5350709 0x2ac213475f8952)) (q (w 0x18ec10185d08f8b 0x12ac1c247e58c6e 0x21ee4b582608fcf 0xedc1c249b385f6) (w 0x28462528384936f 0x1e123a0c5330e81 0x297c4014a2d901a 0x28e626d86889463)))) (q (q (q (w 0x177252fca9105f1 0x270c2d44a8796b2 0x9da4e1c6b10c5a 0x1f242f04a918456) (w 0x28ee2288a3a95a7 0x642577c4570555 0x95c50d4af782aa 0x2ac2154a1b9582)) (q (w 0x2bf622b84229583 0x1ad40e78a310db9 0x1cb652a872c9463 0x295643b855913c5) (w 0x297a420c841001d 0x297e35a8b33056e 0xd9c580c2dd06c9 0x2c36404869a9607))) (q (q (w 0x1d3a4b5c96b05f5 0x2c161bb8001160a 0x272416182d906c5 0xabc15a8b06964f) (w 0x73c55785a69673 0xb9433d4aaf8b76 0x1ac45574b538d42 0x2d660a88192955f)) (q (w 0x3a5c6c4a50ae9 0x7fc18841b18362 0xe125cdc36506c6 0x14e42ba4b9d88c6) (w 0x2e860478192973f 0x2e8e2bc84050ae9 0x2e961bc837f09e2 0x288c47b855911e9))))) (q (q (q (q (w 0x2ea62a28a3a974f 0x2cca5d5c5790aea 0x3cc0ca4b339652 0x243c2ae88fc975b) (w 0x21bc2ae89e2975f 0x283e50781ae9763 0x2ece1b3824f06c5 0x1b725dac53913a1)) (q (w 0xef42ba4aed95da 0x12ac3524bb78aee 0x2eee0aa89d09773 0x2ef644c855d1135) (w 0x2efe48a855d1205 0x233a5e0c3bf0af1 0x24825e1c8cd0ab2 0x22725e2c9110ab2))) (q (q (w 0x213a5e3c89b0ab2 0x24925e4c84d0ab2 0x161a5e5c9150ab2 0xedc1d045878b2e) (w 0x2f3e223856c979b 0x1f825e8c60f08d9 0xf8c21147e18f52 0x2f5629b86a897a7)) (q (w 0x14625ebc6a91159 0x15da5ecc51d0802 0x26243444bdb88be 0x2f7632e89898d6e) (w 0x20625efc98b0ad1 0x1adc2828be18f22 0xdc185813097c7 0xf341e98b04806f)))) (q (q (q (w 0x145403583ec97cb 0x102c30f4be78a32 0x2fa60b4832e8c3f 0x2fae2f1831b0c99) (w 0x159a5f6c2a50c71 0x17e42ee4bef9532 0x1324536856c97e3 0x11f423b8b0497e7)) (q (w 0x13ac274838497eb 0x2e7622e8b9c97ef 0x18f431b82530c3d 0x13944be868a97f3) (w 0x94024497d8b76 0x3a024c0db01ae 0x14225fdc0a7029e 0x2dcc13b4bfd8a4a))) (q (q (w 0x1ac031842696e7 0x3006102804697ff 0xf6c369874b0ed1 0x18542f643db8002) (w 0x300e04e81948ed3 0x189a3f0c7e10f4d 0x632602c5bd0886 0x2a6420b4c07811e)) (q (w 0x292e525878a9813 0x1f40c64c0b85f2 0x22a430788ac981b 0x15b2607c6bf0d72) (w 0x160c2d24c118866 0xd441b14c138f5e 0x305e17884c8982b 0x306634b8335030d))))))) (q (q (q (q (q (q (w 0x2ade35b8ab70f15 0x8ba60dc8190d6d 0x22b260ec9bd049a 0x2f5c60fc525068e) (w 0x14945ef4bd78a4a 0x2f5e28f8bd69843 0x2062611c34106c5 0x1adc40cc80b101a)) (q (w 0xdda613c695184b 0x50c42147598eb2 0x15a426482ff0256 0x1fe43d087850d12) (w 0x149434a880b101a 0x12ac33684b3115a 0x28b4264412b8cb6 0x4ac34a81111016))) (q (q (w 0x196c33688ad0a4a 0x16ac17a84c88257 0x1ea440b87bb0f06 0x1a5a516c7a70f3e) (w 0x29643dc4c299012 0x22a42dd85a50d6e 0x16944c7868a94b3 0x263e45288a90b76)) (q (w 0x20424e2c9c50b49 0x276c34a4c2b8f52 0x19b445685250ace 0x27423949db8cb6) (w 0x17d40328c1c985b 0x41c0bf4c1d8cae 0x204434d833517f6 0x14942b387a70f52)))) (q (q (q (w 0x183c30988ad00f6 0x28c04e800f08e6 0x17dc430855f157a 0x108c216842b06fe) (w 0x13a40a14bfb8746 0xbfc18388430206 0x30040a04c2f9126 0x136c42181030286)) (q (w 0x40e617868b099a 0x210c26d83070d15 0x28c00781031726 0x1f743ef87ff1126) (w 0x116445485bb0c4e 0x10b45fd889f15fa 0x2f1c1d1842b0846 0x22942fb88611136))) (q (q (w 0x261c2b34103913a 0x10e44e247dd902a 0x1ea43c549878b76 0x1adc40c869a95fb) (w 0x1e1c08884c89033 0x2e4e40d87fd032a 0x26f25fdc55b0d6e 0xd5c44a822d845a)) (q (w 0x19642fa8c1d17f6 0x2fd24dec89310c2 0x10bc21983d3023a 0x106c20e84c90986) (w 0x1f43d487730f16 0x217c44b8bfb1356 0x156c5fdc38f1142 0x22544fc83329803))))) (q (q (q (q (w 0x179c6008c2f86ae 0x4ac44989bd0cae 0x156c2fb8861157a 0x15d2095c89b071e) (w 0x8ba4dec4ab095e 0xb6419282c30012 0x9343108a190d52 0x286a618c6590bea)) (q (w 0x15e41b185750d46 0xbfc183884309d2 0x2184618857b131e 0x30c6449837f1146) (w 0x8bc619cb3b0325 0x19642fa8c1d045a 0x15e42168416845b 0x210c2df84e917ca))) (q (q (w 0x46c08c811d0b4a 0x1e2c3fe84c90f6e 0x1adc3d4881b0ee6 0x228442f88971356) (w 0x30762ad838f092e 0x15ec32b85e7185e 0x26f46188613045a 0x226c095889f071e)) (q (w 0x229444e81031132 0x2082116c8611126 0x1adc1918c2f8dbe 0x13342a28574986b) (w 0x4ac44f822d186f 0x229444e81031132 0x4ae43089f68207 0x40e4308b690205)))) (q (q (q (w 0x18f40a382010385 0xbfc2dc88430c26 0x1a2434283cf1152 0x202c40687f912fe) (w 0x276c292842d0d2a 0x196c2fb88a310c2 0x22b425984ab0ce2 0x25d4313422d8cda)) (q (w 0x229445485bb12fe 0x1dcc6158c189017 0xe3c20b8b3b00c2 0x202c22b889907d6) (w 0x8b444f8573085a 0xf2c452837f0bee 0x227444d88930bca 0x12cc255865b178e))) (q (q (w 0x18633688ad095e 0x2af43b9c575113d 0x12ac25780611017 0x3c07c8a2a80c3) (w 0x19c0c9480d90c2 0x17944068b3b12eb 0x27de17f836693b7 0x18a43458a2b84f2)) (q (w 0x22525b4c7d70fee 0x1adc1ab8c198686 0x30ae40b88151126 0x179403089db0cb1) (w 0x1d3439e40618206 0x1adc17c88210207 0x276e08c83070e7b 0x202a61cca190ae9)))))) (q (q (q (q (q (w 0x4ac28c480b899a 0x15d2030c0610a7a 0xb42114c3b8956 0x12fc2154c3d884e) (w 0x207c35b8a2d070e 0x10b42b387a70f52 0x207e0028003187a 0x271261fc2ff0d0d)) (q (w 0x11cc04c842b070e 0x27162dd8c3d085a 0x271444c838f130d 0x22624c3c89f1152) (w 0x14f428a49c5987a 0x227455e822c9883 0x224c4528773178e 0x1e22116c4af0956))) (q (q (w 0x8b2621c4c90fbe 0x159a116c4af1716 0x2712622c6270fc2 0x2f5c622842d0872) (w 0x15ec2fa824d045e 0x218445489870b76 0x227c00188a50bee 0x65c018842a930f)) (q (w 0x17d41178329097e 0x218440f857b0cb2 0xd920cbc0050006 0xc940e189c5854a) (w 0x17d41178c47857e 0xc45188610cae 0xd041964c498c26 0x30041ab88951897)))) (q (q (q (w 0x226462486590bce 0x184c44988a5032e 0x261c30788ad0a4a 0x226c1168bc7157a) (w 0x227444f837f00c2 0x261e19a8364832f 0x300621480310329 0x10b422388270132)) (q (w 0x2e144564c499152 0x218428f852517ae 0x31242dd8c44970b 0x312645285f71152) (w 0x1a6c5fe83351351 0x1ea440b88110f1e 0xd9a408c7a70f3e 0xa9431e89a9840e))) (q (q (w 0x313e3658842989b 0x20442b3842d1899 0x228c43082bf0386 0x2c9c55e8bc7113a) (w 0x31243078613115a 0x17a41f58659170a 0x2af40cb83cb0bca 0xdfc2fb8861113e)) (q (w 0x18411680050006 0x10aa0cbcbc7113a 0xe3c44c8811814e 0x226c4528c31070e) (w 0x2e160cb8061045a 0x17d2618c4571879 0x228c4308659188e 0x195c2f38c4a988f))))) (q (q (q (q (w 0x3072623c613188e 0x8bc1ab85f50af6 0x30c444c8c47112a 0x22944308b850c26) (w 0x8b444d88930006 0x30dc0cb889d00c2 0x54c1984b85832e 0x1a343108257183b)) (q (w 0x286436b4c319146 0x30c64518c31115a 0xb643108a190d51 0x218461882c3037a) (w 0x3002618c0051146 0xdfc6188457097e 0xfac32c80050006 0x65c5c285e50bd2))) (q (q (w 0x184116800306fe 0x15d20cbcc4100c3 0x14f428c4b85899a 0x1f44fa4c3182d2) (w 0x20743ef8771083a 0xd5c4ed86b71086 0x224c4308c31112a 0xab41c789f59136)) (q (w 0xf8c32c8899177a 0x1840cb83cb0bca 0x19f4452889b045a 0x2744134061981e) (w 0x108c61e83a2832f 0x30c62668572845b 0x25fa620c577113d 0x10e46224c47932e)))) (q (q (q (w 0x310435d8525157a 0x8b444e88990b76 0x17dc4528515178e 0x22a4203840b0806) (w 0xe1430a88ad0c22 0x18633e88a300c2 0xe3c31387330985 0x60a399c6c30872)) (q (w 0x141c620c3350292 0x1ff440487930d36 0x130c3c18787102e 0x3122628c899071e) (w 0x16ec39988990d86 0x17dc45285531152 0x314e0b488949893 0x1ada62ac4070aed))) (q (q (w 0x20143a7499f933e 0x160c3a7c3770f5a 0x25fc2d284350cce 0x1f5c3fb87bb0c4e) (w 0x1e0c3c588170f52 0x1e2e1c785bb0986 0xe145c6c4a31719 0x1d5c3ce87f098af)) (q (w 0xb4c62cc3770cd6 0x189c342868b087e 0x1b0c3eb87f7180a 0x16ec2d24c058b76) (w 0x1e1c4b9862698b7 0xe3c3c584c30862 0x293c262478b8b76 0x1d4c1bb49738f46))))))))) (q (q (q (q (q (q (q (q (w 0x317604e84268ea7 0x2c7434a4c5f904e 0x10b43cf856698c3 0x202c3c54c63902e) (w 0x8b44568899177a 0x100c30a840b080e 0x1754450885f112e 0x303c44d88a50bee)) (q (w 0x3124007478b9152 0x17d445683e70a4a 0x202e430824d0c2e 0x1a343548c2b1809) (w 0x1ccc44c880b0c42 0x228c4508897157a 0x16ec607889b0bee 0x2f1c3b988a51152))) (q (q (w 0x121c25184a5113a 0x1e2c1c284970916 0x194423a86411146 0x1cce33e80610caa) (w 0xf9c2fa80650855 0x8b23c5c3a3001e 0x159c282842d0796 0x205c3fe879f0f26)) (q (w 0x313a405c7830f0e 0x1e2c40584c50232 0x149444d889310c2 0x17dc55e852518a2) (w 0x1dcc607889b114a 0x128c252889d178e 0xe142458487094e 0x1ccc3078611115a)))) (q (q (q (w 0x18423a867d0caa 0xd0419840619146 0x10b42238c5e8917 0x1dce1ab8c528e67) (w 0x1f43c5c1110329 0x2f9408d84ca9017 0xf7c1164c0597ea 0x30ae1c28a3b181f)) (q (w 0x2e8a624c4cd0af1 0x54c0c94c51899a 0xf8429a851498a7 0x16f43ce8c1298bf) (w 0x5c0008bf50da2 0x130c26483d308fa 0x1dac3c189630836 0x1e7c3d488170f76))) (q (q (w 0xe3c2aa85670f4e 0x1f45c945bd8872 0x20743ef87710836 0x10b42bb4b93871e) (w 0x132453685669827 0x1d5e3ab837698cb 0x1ada305c23f0c15 0xaa441347dd8fba)) (q (w 0x11f423b8be498cf 0x105c26185bf003a 0x1dac3c185a50b56 0x1e7c3d488170f76) (w 0x1b042b38c650f4e 0xd44355476b871e 0x2afe55f83768f07 0x1ea43cb4c69890a))))) (q (q (q (q (w 0x30be61786b68f2f 0xd925f7cbef12c5 0x311c4544c6b869a 0x296652c88a498db) (w 0x10a2636cc6d1149 0x159c2168447032e 0xe1c40a88170f3e 0x14944548a590d6e)) (q (w 0x31c622b87e498df 0x1a92639c3571129 0x30b42154c758a76 0x1b41f54c2d845a) (w 0x1a6263bc5ef0bda 0x1e4c4078bfd1882 0x3e40c84c418a4a 0x30be617831e98f3))) (q (q (w 0x31ee4528c5b1151 0x38c2df842f18d1 0x132426185a5082e 0x1f7c3c387b70ee2) (w 0xe3c40d881d0ffa 0x2664299889e98d3 0x31f644d8bc70aaa 0x19b463fc5430d49)) (q (w 0x1b04456889f1903 0x1a944564c838d72 0x1dac642c51f0a4a 0x1dae450885f112e) (w 0x2fb431c829f0385 0x305e60b868a990f 0x1f7c3fb8789186e 0x29643d987b9102e)))) (q (q (q (w 0x13d463b857b18f6 0x22641c7837f1126 0x322645288a90b76 0x322444e85331715) (w 0x141a644c89b00c2 0x2145fa81930292 0x106c1e983cd00fa 0x1ff43ca876f082e)) (q (w 0x322e3dc87b70fbe 0x70c4ea833d05cd 0x16e431c8bed053e 0x147c2588c8b0b4a) (w 0x136426d8b851086 0x2284430885f112e 0xb9e44c838f1146 0x1f7c3fb8789182d))) (q (q (w 0x16943d987b9102e 0x54c19747b3871e 0xa7c0e1833d13ab 0x1ecc2dc863917da) (w 0x21841ab889505ce 0xb9e44988991146 0x74c1e983cd1809 0x16942d584170b7e)) (q (w 0x1f7c3c387b70ee2 0x1adc40d881d0ffa 0x31dc2bd865705ce 0x228442f889709ea) (w 0xe3c24b837f1126 0x1ada173c89b1132 0x1dc43ef8787903a 0x14641e58773082e)))))) (q (q (q (q (q (w 0xb9c44e85330a2a 0x1f94234842d104e 0x228c44c838f1912 0x18444d8893114a) (w 0x9e4216862c85cf 0x1ee41788c428ee3 0x141a3d9cc7b131e 0xd923dbc6b717c2)) (q (w 0x18b413c87b98682 0x1a2c3fd87fd0fb6 0x15d42748843060e 0x15e240dc42d0a8a) (w 0x206c40ec5770952 0x206e4498357112a 0xbfc1b387711039 0x205c3eb87f70d16))) (q (q (w 0x30dc40d86b7102a 0x1dc645288a90b76 0x1dc240dc5331331 0x18445182e718e2) (w 0x1dc62bd876a85cf 0x13d444c8c770872 0xb0425f819297c3 0x17b432c806d0652)) (q (w 0x318c21443298bde 0x27e45fe80a70f1e 0xf2c2f583330292 0x195c3d98387185a) (w 0xd5c44a83290af6 0x22a45f0889310c2 0x229444d837f157a 0xb9c44f852500c2)))) (q (q (q (w 0x20344ed8c4e8653 0x17b432c806d055a 0xca4637857b0bde 0x2af44548be11126) (w 0x226c1bf82e7113e 0x1a92194c061114a 0x18419488ad0a9a 0x22643b88c768653)) (q (w 0xd04197477189ea 0x169a406c1530f1f 0x1eec400868b05de 0x17ac40f89f885df) (w 0x70c19e832d065e 0x16e431c8bed053e 0x21842bd865705de 0x225455e889b1146))) (q (q (w 0xd8232bc89306ae 0x70c5f682a5040e 0x19641128325057e 0xd5c44a86570bde) (w 0x26ac44988a310c2 0x14942b387a70f52 0x226c1bf842d0ee2 0xca445187e5114a)) (q (w 0x184173889f157a 0x1dc615289a88caf 0xd2c0e187bb97da 0x195c45686a7069e) (w 0x18445188610652 0xe3c21c8bee8653 0xf2c1f1851f1132 0x296232bc51d0a32))))) (q (q (q (q (w 0x229444d881f871e 0xf2c15689f49353 0x15ec4fac5ed0cb2 0x195c3b9838f1352) (w 0x229444d8abd1152 0x10b43ee49a99126 0x26641f1851f045a 0x195c3b989a91132)) (q (w 0x224c45280611152 0xb9c44f8abd1136 0x302232bc329113a 0x147c44c8567071e) (w 0x147428c83cb07c6 0x147c2b349a98ee6 0x205c1e5879f0a2a 0x15ec35b881518d2))) (q (q (w 0x125c32088a1112e 0x226c55e889d1352 0xe3c44e89f51126 0x266240ac8a51136) (w 0x10b440a88990a7a 0xca444e86570fca 0x18445182e7113e 0x10041ff857685cf)) (q (w 0x1ecc2bd85ed0653 0x10d453c46579126 0x160c3d68b93100a 0x1adc6368a590cce) (w 0xe3c450885f112e 0x1a923d9c8a9114a 0x195c3d948159432 0xfc42ea8c510caf)))) (q (q (q (w 0x1ece4528899071e 0x1ecc40bcb9d0fc9 0x19046158815115a 0xb9c1c2889b00c2) (w 0xbbc63747b39146 0x1a943d388ad0f52 0x10b4202857b0ace 0x22641ef822d0bda)) (q (w 0x217c44b8c850b7a 0xfc444d85d51142 0xbbe45288a90b76 0x1014116881f1131) (w 0x17b428a87730af6 0xbbc44e83e117b2 0x2272177c89b114a 0x17b428a857b0ed6))) (q (q (w 0x11341ff84051132 0x2af417787e5085a 0xb9c1c287b3113e 0x229403086411146) (w 0x30aa173c89b1126 0x228c0228bbd18fa 0x16f61c7841685df 0x228c4de83290709)) (q (w 0xbbc173864f0bda 0xe3c4b1432980c2 0x12bc62088ac8ed7 0xe1444e866d0966) (w 0x1dac44c83df07c6 0x25fc3fd87fd0ede 0x1dae1e5865b1146 0x321a3d3cb8b07d5))))))) (q (q (q (q (q (q (w 0x1ff43fd86850b72 0x1e9c1f1889d1882 0x19b425984af115a 0x1f941ff83850ce2) (w 0x227c55e876b1152 0x17b403683cb0652 0xb9c32d864f0bde 0x229403088a310c2)) (q (w 0x227a173c2ef1136 0x1b0464188a9102e 0x18445182e70d7e 0xbbe2dc868485cf) (w 0xb9a0c3c0ef030d 0x18c0ca42e78cfa 0x2adc26143298322 0x161e0d685868967))) (q (q (w 0x19d20f0c1a703c1 0x167433c46718b3a 0x162e0d6858a8ceb 0x8ba163c1ab058d) (w 0x6a4119422f8352 0x8c60d482308467 0x16c20f1c1a703c5 0x167433b45b18b32)) (q (w 0xb160d582c48cef 0x19ea161c1ab0585 0x166c30e46798b3a 0x173e2cc85ce8c3b) (w 0x18822e9c5990ba5 0x16642e846218b36 0x19ee0d589c88ba3 0x2cda25fc0a3097d)))) (q (q (q (w 0x6a4592476b8b3a 0x1ece2578b528f4f 0x25fa3b9c35b0ee5 0x16442e347fb8d7e) (w 0x19ae2ca866a8b8f 0xf621ccc36b0731 0x68410e43d986da 0xaf60d182bc843b)) (q (w 0x18320eac19f03a9 0x164c304460d8b26 0x12161b784848c13 0x86a241c36f0905) (w 0x67c0eb421b8342 0xe5e1b5839683af 0x16021cac36b0729 0x6942bf4581834a))) (q (q (w 0x160e0d285828aff 0x2e421e7c6c1079d 0x28454848178b36 0x25fe2a98bfc90c3) (w 0x27024d4c6c31369 0x2cb45ba49b58d7e 0x27060518b1e937b 0x2f3a4e4c1ab164d)) (q (w 0xd5c58d49f58d86 0xf6e1b683da93f3 0x2fca548c3571525 0xdb45f24a938aaa) (w 0x2c962a98c20963f 0x3192593c36f17e9 0x1b0c6224b2d8aaa 0x2a961bc8aa4966f))))) (q (q (q (q (w 0x28b24bec6c112f9 0x1b440004a2d8d6a 0x1b4e36980008da3 0x2364c6c90001) (w 0x1b8c01140018d9a 0x1b3638781ae8047 0x6ba371c711035d 0x1c540d7470f8e26)) (q (w 0x9163908244835f 0xdda388c75106ed 0x1d941d943778eaa 0xece3b183b28e27) (w 0x1c1235bc8210d6d 0x1ff438947058ffa 0x9163ef82448e27 0x1bc2383c7a90e0d))) (q (q (w 0x1d3438446f18e9a 0x8e3a680228e13 0x1d6a38ac8050f59 0x201437e4721900a) (w 0x1d36403877a8dfb 0x1b8a364c8070d91 0x201c38846e3900e 0x1b9e3fa86e68e23)) (q (w 0x1d4a387c7f50e1d 0x1f5438d47518fea 0x63ea80008e37 0x1bea1bbc7d506ed) (w 0x1e7438046fb8f3a 0x1d4e3ce877e8e03 0x1d5a368c79d0da1 0x1d2c37447558f3a)))) (q (q (q (w 0x1b4e3a586d28dd3 0x3a0d3c1a7001d 0x6b400741b5836a 0x6a60d4800e835b) (w 0x3a0d5c1ab001d 0x21ac00741b38366 0x1d5e43f800e8e97 0x3a3adc885001d)) (q (w 0x222c0074763911e 0x1dee444800e8ecb 0x70a007c825001d 0x2c0e14007800e) (w 0x3600681c28017 0x15fa0e1c3710b01 0xdc42c1457f86e2 0x70e2c781c28b03))) (q (q (w 0x16022bfc58f0afd 0x165c2c545818b1e 0x162e0fe85b08b07 0x205a2d8c59d0f65) (w 0x1af4592477f880e 0x1ea61c08aa48f3b 0x1eb617388a318ad 0x1ece26c84d10ea9)) (q (w 0x16023eac3870845 0x2e1432b47df8f5e 0xffc200838f0fca 0x22b45de88990d72) (w 0x205444d8c2b0bda 0xdfc1f886510caa 0x190445188a50f5a 0x19f417380610baa)))))) (q (q (q (q (q (w 0x16f61e885bc8caf 0x17dc2fc88151159 0x229c45185bb0c4e 0x1e443b647ad8cae) (w 0x1ff62de88988feb 0x18f2402c42d08ae 0x2ba412981b70ba2 0x2c00381aa900f)) (q (w 0x205e3d688a8902b 0x1ff2410c42d08ba 0x15dc3fec42d0896 0xeae1d58a0e904b) (w 0x21ae2df85c1141d 0x6f4118c0690461 0x16c433c832f065a 0x25bc28345b19432))) (q (q (w 0x20243c886798d32 0x18aa43fc9811836 0xc642f04885933e 0x2df434b850b1113) (w 0x260460d88090f22 0x1a2452984c49117 0x25be35f88a8911f 0x201440b4aa588ba)) (q (w 0x226c32b88a7085a 0xe12402cbc7113a 0x2c9645188178a8a 0x2d4e1a081530305) (w 0x15d444a8b75895a 0x228c1c2889306ae 0xab44ed4b91964a 0x128c27486591086)))) (q (q (q (w 0x27ac61d88050ae6 0x2e444c087870fae 0x224c4528587164a 0x2f1c45183851136) (w 0xd4435448058cae 0x22b450c866d1723 0x228c1c288050d72 0x2e4e4b8868a900b)) (q (w 0xab43f1810305f1 0x19643d68119060e 0x12ec27484ab1086 0x228c21684571152) (w 0x224c32b8587114a 0x2f9c40e84871136 0x121c28c87730cae 0x201445183850a66))) (q (q (w 0x3e416147ad9126 0x1aa432c834b0686 0x1eb435c88ad0cda 0x201424385330a32) (w 0x195c2c388a3070a 0x1e4c17f8b928f5b 0x524193850906c6 0x1324530841c8f27)) (q (w 0x6440c9811100fa 0x1e4c2d88658900b 0x1334540848f100a 0xd5c5d18ba5112a) (w 0x2f1c1bf88930b0e 0x1f9445485bb0a3e 0x22741e888a30816 0x22641c78657114e))))) (q (q (q (q (w 0x1eb42028401045a 0x2c9a2d8c8a51136 0x14140e9843500a2 0x16a4313841d0a12) (w 0x1cec3eb89eb0f2e 0x28544c087871356 0x16ec1e8838f0b62 0x22b445488990bf2)) (q (w 0x286420287e5045a 0x228c28f840b0802 0x224c452885f1142 0x2f1c3d683f11136) (w 0x16c632b88a7113a 0x1cec26482f50b51 0x1dbc2dd838f149e 0x112c3fe88a91132))) (q (q (w 0x2e8c2bb84cd08ba 0x27ac41242f59126 0x22942d882f50f0e 0x22745e387ad1136) (w 0x1f9217ac657114e 0x22b445485b18c32 0x228c55286b90d7e 0x1dcc4e846578f5a)) (q (w 0x20823b9c8931146 0x14545de8651133e 0x14d43b983ff0896 0x195c17a85350aee) (w 0x64a17ac8a50f5a 0x1dce03e86578292 0x10a4211806707dd 0x1eb619389c88f27)))) (q (q (q (w 0x18dc31e825315d1 0x2fc43e487868ffb 0x1872402c8a71152 0x2096354882184ae) (w 0xe245824aa598fe 0x1740c04b938722 0x2c9a5dec1510326 0x524284850b0a52)) (q (w 0xe2403e80810326 0x105c20c88270722 0x22842bb842d08d2 0xb8c0874bcf90be) (w 0x6440c0818501d6 0x2f662a48bda821f 0x2c00680071561 0xc3c186829f17b7))) (q (q (w 0x2f86451836306ca 0x20625f2c149167d 0x206645388a90bf2 0x1462442c5f91109) (w 0xbd25f7c14908ea 0x9e44c342f58cfa 0x2fce5378698930f 0x1a525fac7f50a09)) (q (w 0x202434c4bfd8bee 0x223e08c888e980b 0x10a2604c2ff06c5 0x305e03380030746) (w 0x192a610cb250ae9 0x306c43f84df055a 0x30b6126862090ff 0x30ee2f68c378bea)))))))) (q (q (q (q (q (q (q (w 0x9e4620c2ff06c1 0x311608c84c49887 0x170c2e2823d141d 0x189c3158697137e) (w 0x69a627c7d71012 0x1442854c518056 0xc1c4474c578832 0x1974631c893111f)) (q (w 0x31945c888ac98cb 0x12ac2668b2508f6 0x308444d84e91086 0xbd445588a3070a) (w 0x31961c48b1e9843 0x1b4c3e04c698722 0x31be3078c768f83 0x90430487550fa1))) (q (q (w 0x1b8c3de85c68c13 0x31c604a81948fa3 0xe142ba84a31715 0x308444e8b251146) (w 0x2ffc61e8ab09843 0xadc4ed4c7b8a26 0x14640b488951126 0x128c5c58bc698fb)) (q (w 0x228c1c28c210aea 0x180c5074b25964a 0x9e43164c218c0a 0x1a2c17f868306ce) (w 0x1fdc34287d70fee 0x320e0a48ade98ff 0x321617f8b2f0d2d 0x321e14f833f06c9)))) (q (q (q (w 0x226a644c99f0c4d 0x20943524c8b88f6 0x30ee1f18c3a904b 0x1aaa646cba31649) (w 0xb9433a4c8f85ca 0x524156832e9923 0x64409b81809927 0x325e13c8364992b)) (q (w 0x326644a83571125 0x325664c81531929 0x2e9264dc5491649 0x326c2bb8409192a) (w 0x1a1264acc8d164a 0x184431b85b9132e 0xbb43254c9b8cba 0x224c5278ac5098a))) (q (q (w 0x327632e8a1517ba 0x327264fc3d117c5 0x226c17a88ab08f6 0x32443554c9d899a) (w 0x151c62a4c918d4a 0xbd41bf8c91164a 0x32744568b250a8e 0x3156646889d192a)) (q (w 0x17b264ac51f1721 0x147c3c14c9d8802 0x177411d860c9943 0x228c5ed460d8bc6) (w 0x147c60f86aa97b7 0x22945fd889a983f 0x2fee455867d1126 0x1b4a651c89d1132))))) (q (q (q (q (w 0x1784285805701be 0x315c369405787a2 0x15c3ac4c57963e 0x14141c483910a46) (w 0x1e445be84c3098a 0xf4450a8c1b149e 0x183c1c288a7092e 0x228445185f70c32)) (q (w 0x11ec650885f112e 0xe62652c89f1132 0x10644b183998036 0x8dc19049638872) (w 0x1aa40d78895066a 0x228432d866117ae 0x191a5ebc51f10be 0x13fc2bf8bd709f6))) (q (q (w 0x1d743d7896307a2 0x17142e187110eaa 0x2284313862b0b76 0x10e42908523112e) (w 0x285456286b70dbe 0x26043eb89ab13de 0x258e21c87dc89ff 0x1a142e3c1f30b8d)) (q (w 0x190c653c98917af 0x32a650a89710afa 0x1d443de87cf0c1a 0xf4464f84790e22) (w 0x18ea306cc1b16fa 0x319c31d47cf8552 0x315a655c42d0876 0xe443ac88930236)))) (q (q (q (w 0x11ec26184c50712 0x225c45084391136 0x293c290852310be 0x27bc60d8791142a) (w 0x329444d4c579356 0x226444f8c571152 0x229c30787ce98af 0x10bc21d860d104e)) (q (w 0x27a42b3842d0866 0x22b444b88a11356 0x328c62b89631152 0x22b444e8899113e) (w 0x105c2be83988f9f 0x229c1e885dd0832 0x17dc27f88a90c1e 0x26ac5be89ef1942))) (q (q (w 0x1584388875d1836 0x138c44b88a10a46 0xe121ccc4dd09aa 0x303227fc54d0a9e) (w 0xf2c282454f8292 0xb9c2c284750bda 0x227c55e87ce981b 0x27a465585668f9f)) (q (w 0x12a45dc4c579356 0xa9c1508bda9773 0xa9e5dc8c908543 0x18325f5cbeb0a15) (w 0x18362b38433085e 0x171431681ef0d0d 0x1a1c2dd857e9943 0x6bc16682d10c92)))))) (q (q (q (q (q (w 0x180c3aa87af1942 0x137434a86990c0a 0x25c453786db09c6 0x306c3c38963158a) (w 0xb3621c865d142a 0xb34651c5f90d29 0x306c53785250cba 0x157c20887ce859b)) (q (w 0x225c42f82cd09ea 0x2af44b14ca59142 0x32b61a883649957 0x17dc3158caf84f2) (w 0x1e1c36d86411922 0x147c21c8ca506f6 0x217c16688ad1956 0x2f82166c8a1112e))) (q (q (w 0x315a652c699066a 0x21ca62bc8ad0c1e 0x32ae34286950b72 0x28544b88c570cba) (w 0x159c2168c1b14de 0x6ba62bc9ab13d2 0x1a6416881f30c02 0x2f743aa86850d2a)) (q (w 0x327c30684790cba 0x10cc2178c57114e 0x25c45378abd0ace 0x26ac50a8c1b13d2) (w 0x22a442f88971142 0xaa41b241f3859a 0x209c306c35108f3 0x15fc3244c578332)))) (q (q (q (w 0x14941cc88ac9963 0xdec648439983e6 0x15c45347cf8f9e 0x217c44b85f70c1e) (w 0xe441c487590f9e 0x226c23d84c50986 0x306c57e879716fa 0x104444b88a11356)) (q (w 0x147c32084f50abe 0x149445685210a46 0xe6416688a903e6 0x7ce1bc8c7680af) (w 0xb36187830d17b5 0xe661dc83b50c6d 0x1f3e31d83bf0c71 0x13d42c281f31819))) (q (q (w 0x3036154863c83e7 0x5c20e4cb38b72 0x17b265ac3910992 0xb4c3354cb78b0a) (w 0x2e4265cc6850d16 0xd441b44cbb8cb6 0x32fe33e88a4997b 0x19f44554cc19156)) (q (w 0x183c2f088a69987 0x15c5fd4cc58bee 0x18645f34057957a 0x7525fdc4110c1e) (w 0x1a2c0f5801305e6 0x16fc389841b0b52 0x228438d83770866 0x4e4b8873b112e))))) (q (q (q (q (w 0x2f720eac2ff165d 0x12140f5c65d190a 0x22b429680130efa 0x147c44e85f717f6) (w 0x26ac4f78c1b14de 0x1324071849908ea 0xe3c50a8a4f0986 0xfdc1fa84168e27)) (q (w 0x18e4150846a8e37 0x32441bd837f0c6e 0x196c17286850b72 0x18fa150c6ab0d4a) (w 0xb96216843b18ce 0x105c02a80170da5 0x38c1728b2f8836 0xe3c55e84c90986))) (q (q (w 0x1d6444b885f1136 0x197434285b90b7e 0x121432082a1115a 0x1c4c38d80130efa) (w 0x130c264849901c6 0x26ac527897113de 0x225c450838f142a 0x147c02b855f0822)) (q (w 0x14c2009cabd1136 0x2284172c7510f32 0x224a389c68d112e 0x192c2628c6785da) (w 0x321632f84991616 0x2b145278cc10e26 0x1212389ca1512e2 0x331e26184c901c6)))) (q (q (q (w 0x330432e8bd717b9 0x22b429587110f7a 0x2284219842f0e26 0x2af444d8057112e) (w 0x28544b880130c46 0x2f5e08d88928e27 0x130c264847f165d 0x1e643cd87510712)) (q (w 0x330464285318a62 0x293c42f88971142 0x27bc50a8971158a 0x32a23ccc9ab0d1a) (w 0x2e0a3cdc47f0f82 0x33043cd84c50222 0x33142ee807d00a6 0xdcc1fa8419196a))) (q (q (w 0x225c30788a70f32 0x293c311889d10be 0x27bc60d8b7d142a 0x1e023ccc9ab0bee) (w 0x13240718485165e 0x7ac66047818986 0x15c3898799115a 0x29bc0098abd1136)) (q (w 0xfb20f5c5f71836 0x25c465347138806 0x1f45c14799942a 0x1ef43cc479b8222) (w 0x1e6c20d47998e22 0x1e6421983890992 0xa84456852d0cba 0x225c4508cc10c82))))))) (q (q (q (q (q (w 0x15c44e855f0822 0x188c55e889b0a3e 0x28544b88a4f0026 0x1e660f589ab13de) (w 0x14ac456867d0541 0x28544b881eb0f32 0x2af428f855f0822 0x146a009c013114a)) (q (w 0x1e660ae81eb87d2 0xdda3e0cabf198d 0x11d43be82e7074a 0x225c45084c3198e) (w 0x121c1734abf9156 0x1a225c1c8a3070a 0x2e2a2e3c6850b8e 0xd245ed4b8b88ea))) (q (q (w 0x1c443de85c6990b 0x18ac11e86968f7b 0x192416581af0c0a 0x170c3aa87af0afe) (w 0x19745ee8ca10d0a 0x29bc50a8971158a 0xb2e3c386db1836 0x3286313868f0d09)) (q (w 0x22842ea82cb1985 0xb2e452885f112e 0x313c168823d0675 0xcee32e8bdd0d2e) (w 0x8dc0d789bf0435 0x70c40285df07aa 0x229c2fc862b0676 0x217c44b88a10596)))) (q (q (q (w 0x306c5378b7d1302 0x1ebc45487870db6 0x1d5438e87490b76 0x32842e285c30ea2) (w 0x225c450852d0a56 0x1e1c36d8a1512e2 0x2f6a10dc8a90872 0x32f2165c34b0546)) (q (w 0xfec315833b84f2 0x225c45082ff0a62 0xf56456843910be 0x217c44b88a10a61) (w 0x191417c88928a63 0xfd420c879b098a 0x22741ea89890a62 0x285452786b70206))) (q (q (w 0x26ac3c386db13de 0x86c4548cc30872 0x15c44d8abd0026 0x190c3c043d5914a) (w 0xe3c3fd8a590986 0x217c44b83d50b3e 0x10e455e889b00ae 0x27bc50a8971149e)) (q (w 0xf5600988a91356 0x3052298cc670c95 0x12844c4864385fe 0x4c10d88ad07aa) (w 0x3a42414013957a 0x15fa074c6490c8e 0xd24005421b8f5e 0x1c76154836687ab))))) (q (q (q (w 0x189c31683fb0c15 0xfd42ee460b8b76 0xaa41b4474987f6 0xda634c82ff066a) (w 0x30623a8cbdd0cba 0x196c36986a90432 0x225c45087bd0eb2 0x14c4585479b90be)) (q (w 0x17845eb879b0cbe 0x13141c783910826 0x229c5f384750986 0xa842fb860f0c32) (w 0x10ec4138751115a 0x27a42b38433085e 0x2b144b88b7d14de 0x285460d89ab149e))) (w 0x15c44e855f0822 0x4c4b188a91136 0x2a18c82 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,430841822876631743595704467502),(17,130868802688602808906743815),(27,84628054184646193696653329),(34,1835103),(36,62871522110316104501043340),(43,430841822876631742496192839726),(48,8966185102140568354862),(116,916177787583101432530488442964),(129,3547447),(135,990908476590063756),(149,986383986308726830),(195,8117414167578775019660),(203,932340789974253584),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(234,499769),(235,10847144907794660253702),(240,95668787273862),(241,126455112851590),(245,1058466873409224843),(249,470991175906181368356275183586998670286894),(253,139102919409818),(263,120409074057386),(267,1135020363647705166),(269,222108463186019),(270,10994736881380184383498),(272,792729753295634571),(278,1035942277397692616),(279,837765199746654346),(280,1053937981860438171),(281,1053944578930204810),(290,128452353101016640017219596),(336,36557299340303632148971468990821417006),(339,1139543762471190745),(350,11289920813158069854226),(353,102266662445202),(354,133053390684339),(355,133052988022930),(357,76471531757117960610783278),(358,833261600119136302),(370,307039356319764441765379637314),(371,8966176081197418266670),(375,1693481561586827352),(378,1094498417932353582),(404,1228939),(413,16980049969),(436,940907272987653101186445967417),(443,14794739153262386675778),(458,12027664488512367419398),(459,12027736546106405347334),(460,132506990485703),(469,16617155289764583561958767352223170594),(473,124523196739434889154707464),(487,1693417238075727897),(490,1026924630433398923),(492,12175256455500821782538),(493,262466865186225991416331452422),(554,1026937277300465809),(572,16174776465),(577,12470404365078758055954),(578,12470512453668838203410),(581,12550750362),(601,38689094611918592454213694),(602,8412728729038447321295),(605,1026944424797208783),(607,113809252540462),(611,82469412519982),(623,3416435),(639,139103523545288),(663,247617025508246573941046968386),(679,10066550799),(695,2973999),(703,194620672491619),(704,194621209395299),(705,16242262243),(707,15705358563),(708,16242229475),(709,15637995687),(728,76473450457222095885148360),(734,826976288808761382545797021775),(739,931039717589260245355782144072),(743,131957033582760),(744,128108541313192),(745,131957033337000),(772,2271899778577775247328590166507581),(773,4103511361706824287961695936856609728141787202),(774,16980517009),(782,1080994218401956012),(783,9298226494919463903404),(784,1135039063399170220),(801,2072633),(811,1163291),(821,13724936101522781667380),(824,138554908754132),(826,134706416484532),(827,138554908754100),(828,517286690623895503302918893763445859770450),(829,102266997989522),(859,237503102304318),(866,14351864145614343323654),(867,1035941727305842822),(868,14499438098204019736582),(869,13892788359),(870,14315123789751604543522),(871,91277847263391892178780174),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,139104597278907),(876,13577600845760602931280),(877,3481969),(878,13872460506818700574776),(879,3547451),(880,11437733460926311882774),(881,14499591230488700059682),(883,3252489),(884,3350793),(887,3514641),(888,3547409),(890,3219733),(891,3252501),(893,3318037),(894,3186967),(896,3318039),(898,3449113),(899,3514649),(900,3547417),(903,14647165183078376472610),(904,14499591248083033849922),(905,1067481768373346442),(906,3187043),(907,11745312907),(909,12322848430735546228806),(910,16174743697),(912,3187015),(913,114852675792884724251983932),(916,166584602312766),(918,11179303431549678649392),(920,3186995),(921,62569364433351302529556526),(923,111225898334040836727767088),(925,3449191),(926,38689094494807957900247062),(927,3383611),(928,1026944424931451080),(931,14020102025498757660732),(932,1630361895557636173),(933,80273610948675),(934,3219795),(935,13097638698481107927106),(936,63143218219539285646694938572969672766),(937,3318099),(938,14942313105852063088706),(939,80273610948709),(940,15052993570294320398402),(941,1035908187906162790),(943,1026942225639637192),(945,1089951383434608754),(946,1080944184179867760),(948,1139539913509281994),(949,134706416525492),(952,16175145129),(953,221199),(956,3187027),(957,1053922586415644778),(959,1067481768574460076),(960,31243321877580584061201579937868077580969868541986),(961,16980476124),(963,233105055793214),(965,1163287),(967,12550815898),(968,3416411),(969,8634058125577939419334),(971,3514715),(972,129207382007947),(974,4612122917624927993888),(979,1053944579265749130),(980,1013426478284120262),(982,103915862581394),(985,14942313108601580388418),(987,38689094629935189986885658),(988,1532080),(989,16175169705),(990,511805949850060851126573710200540091711554),(992,3813582614325309221811945441273082303073534018),(993,316946806196440112715184603178),(994,114363102478511),(995,3039595),(996,3481963),(999,132506990485680),(1000,2271889873848535090615370251567138),(1002,114363102478407),(1006,38689205319407381657550910),(1007,222109000089699),(1008,3023201),(1010,8892393619499203035336),(1011,1103507267595632840),(1012,93695551328666912121307183),(1018,2842959),(1021,1693417239149863000),(1022,9298244509318241714380),(1027,623994626325274099665864327368),(1029,188431),(1030,1532082),(1032,113813011087495),(1034,8412526043962317013138),(1035,1026944424931328200),(1036,39881586388236554587642826637753942062),(1037,8670983144970466771151),(1038,15101239504),(1039,326709291078435956075089159006023794016302),(1040,1080994218401956029),(1042,9335151511563212128460),(1056,684627416971264024),(1072,129204361674891),(1074,842253403660337206),(1076,6863022058668063973434),(1077,2129908054257763068531062230843426),(1079,927821796849270862),(1081,132506722107501),(1083,981864992377716826),(1085,11474154063415671603238),(1087,31073300859421748856229174154877354046),(1088,125903880405126),(1090,316950433158366405036788400176),(1092,109411771653769707727052827),(1093,174245343403981574018075404757480417771579),(1095,316947712374210425079105773593),(1096,1135006073687965820),(1199,8264925050529462878257),(1200,13429788191944845393964),(1201,316946805790553202896428195902),(1202,1026940026280878284),(1203,113813011112078),(1204,3383655),(1205,11179006162634902126614),(1206,1035951067181686880),(1207,131953073332270),(1208,3449209),(1209,13023824702788267032598),(1210,13624361099),(1211,3383599),(1212,1035923579390992430),(1213,3088737),(1214,279805582297442751477300068377),(1215,12765709902292852490266),(1216,227057741840446),(1217,316944085375273541672513093654),(1218,1715941834557685816),(1219,499761),(1220,4722888952109372784696),(1221,194072393007166),(1222,38689205319405182097276960),(1223,4868347809887468137794179342729262),(1224,8855473062466563088465),(1225,3481959),(1226,1914086473058533414),(1227,207266532540478),(1228,1058466873409683663),(1229,1026940026280878283),(1230,3023183),(1231,202868486029374),(1232,1544805048717606968),(1233,1058448728514674830),(1234,91277699689437103546294314),(1235,13613976375965979590670),(1236,106389641527148872540037137),(1237,235304079048766),(1238,113813010628679),(1239,10134642830),(1240,1204366),(1241,153521491862219805627443888150),(1242,1657386792527454249),(1243,1026940026280837319),(1244,120960977617043),(1245,91277847263391892245962766),(1246,1035924132972388494),(1247,1711436585125765173),(1248,120410416021643),(1249,279805884750263087619675389990),(1250,16174776489),(1251,37783101309059610951745584),(1252,12483715218),(1253,139104596893867),(1254,1139543212648366288),(1255,139102986125452),(1256,1026944424864342170),(1257,1139543212648317130),(1258,12617998514),(1259,123709018415257),(1260,16174743727),(1261,38689094607401247119392793),(1262,132506252411087),(1263,96216864702542),(1264,13892968602),(1265,80273610948694),(1266,78620316319790),(1267,657604169670508590),(1268,3514721),(1269,3481935),(1270,132506252411081),(1271,3514703),(1272,2744623),(1273,3449143),(1274,106389641527148872540094481),(1275,1441849),(1276,11437247068317056966678),(1277,3383643),(1278,139103321620620),(1279,3416379),(1280,102814740168794),(1281,138553095848031),(1282,1134987379708313724),(1283,1008886590141939808),(1284,837749804301860922),(1285,837754752641056826),(1286,102264984354874),(1287,2028448957264014187371642338213922),(1288,1026942225236984008),(1289,1139536065151566031),(1290,230906032537662),(1291,1139536065151492249),(1292,1139536065151606984),(1293,138554573168849),(1294,16980345005),(1295,1139531116141191322),(1296,981863339888590894),(1297,14630510671),(1298,9335079445717400076366),(1299,8043438020307035308110),(1300,3481903),(1301,466993),(1302,874016801191291753827765051447),(1303,1139545411738575036),(1304,2292167329575966641278903319388174),(1305,15237289854452420100110),(1306,287236849347511855567058911254),(1307,11437814525719537303574),(1308,13872528067959399579673),(1309,1026944424327389391),(1310,14630510646),(1311,15369715807),(1312,7822338331537795268742),(1313,85221144518735),(1314,3383607),(1315,13909124285543915765782),(1316,139100771664026),(1317,2810167),(1318,16980418780),(1319,3449175),(1320,3383639),(1321,3088727),(1322,981864992377716831),(1323,80273610948662),(1325,38689094494803559316766734),(1326,3547439),(1327,284754923200821343185946230806),(1328,2810191),(1329,12617900205),(1330,16979976365),(1331,1139536064883155144),(1332,6510288950),(1333,15033114678),(1334,2892119),(1335,3416445),(1336,13892796555),(1337,13893066891),(1338,8264952085322104832046),(1339,98967590600790),(1340,14315123807345938333762),(1341,16980418748),(1342,123708951339183),(1343,10336018579),(1344,12550611091),(1345,102816686686381),(1346,139100771729562),(1347,7505387898412235848170025041674314),(1348,78624410157102),(1349,96217603424395),(1350,102816082477195),(1351,132503769120943),(1352,18136064257745605194104854),(1353,316941969755201819257287737366),(1354,14698070163),(1355,3383631),(1356,2892111),(1357,2842967),(1358,1896072624640409638),(1359,15033442358),(1360,16174776493),(1361,68917073707744516361486534),(1362,626471413208890032881827225804),(1363,990912328639307915),(1364,8486484121853924925523),(1365,8929260079443331440723),(1366,1612350795918393382),(1367,279805582334340743224279564335),(1368,783706608773414958),(1369,126458870636646),(1370,8892393619499202773160),(1371,188574834868286),(1372,16107962497),(1373,132505715417264),(1374,95664021905454),(1375,3813747323286663575134931386451626389903294510),(1376,113813011087535),(1377,1080987070167130256),(1378,3449203),(1379,134702792384664),(1380,13872528072909081215032),(1381,12416557208),(1382,309519165923816336767138267192),(1383,1794190),(1384,1040445877024571527),(1385,1914089222441615402),(1386,1884275),(1387,1053962173599539338),(1388,8929287095548503801968),(1389,3383667),(1390,76171219020309195453202601),(1391,1261591),(1392,8634062630277010899082),(1393,1035947767102824487),(1394,287236849347511855016967454742),(1395,1228947),(1396,1135037413930401964),(1397,1855553422200864824),(1398,11621957729826135277624),(1399,557136191690245267397838962832),(1400,15503081558),(1401,7651246166),(1402,102816753819802),(1403,1794198),(1404,11179006162634902224934),(1405,153521491862228812826698629134),(1406,3514711),(1407,138546317779030),(1408,12416622768),(1409,1482928),(1410,2028448957264014187361744988487686),(1411,2028404384168011861222355525255174),(1412,13892763783),(1413,13872528067409711112248),(1414,15200693646215699202108),(1415,10201784459),(1416,977373487780929670),(1417,10335936647),(1418,1982567),(1419,986373539807412310),(1420,2941243),(1421,11437260579115939078166),(1422,3121521),(1423,2028466290842674116885172300431366),(1424,936862532081139847),(1425,1666400589322010674),(1426,8301953677456122576942),(1427,2028466291749516060052333485178886),(1428,2580783),(1429,8633913992245169733770),(1430,316941969902780279295553617942),(1431,67963555842068352477073370509482319890),(1432,8892357580805304344780),(1433,91580374014819517065412634),(1434,91277699689437103479144462),(1435,279807093712985205293582057552),(1436,16616688732438838669006218255830958086),(1437,129207784136843),(1438,14161232019),(1439,10335928343),(1440,15200693639618293858360),(1441,11585325427914766245914),(1442,13208332681418425950255),(1443,1058466322848465038),(1444,72846488503903778604712080),(1445,129207784038539),(1446,37783175041983912020992050),(1447,3039535),(1448,13872528066311206142008),(1449,14765482132),(1450,1139543212648317098),(1451,1666466560019808306),(1452,1163403),(1453,139102985822269),(1454,11621728020403931463718),(1455,1139544862318485724),(1456,83568655540279),(1457,13651108582383788974135),(1458,1400971),(1459,9335079442422691348680),(1460,15200693639618629533784),(1461,91277699838055891182370830),(1462,11474154070013546741802),(1463,139104060407989),(1464,103915594293390),(1465,96218677321870),(1466,120960843423931),(1467,8633913992245169840270),(1468,94904919870141509616984090),(1469,13355929156954310008879),(1470,3416427),(1471,2974007),(1472,139104060145781),(1473,73450914497703847856029742),(1474,15101296729),(1475,11208343687),(1476,761188061149233288),(1477,14765744211),(1478,15101239507),(1479,1085481323140268174),(1480,16980541660),(1481,16617114724944771795730637837180223498),(1482,139102986403949),(1483,15975159623998677336106),(1484,1085497268072218825),(1485,12617941144),(1486,1085492869623087313),(1487,15101288664),(1488,10335953035),(1489,15101264077),(1490,15101173912),(1491,14631419999),(1492,1026944424931369167),(1493,125359426830543),(1494,10403078286),(1495,15369617503),(1496,927821796849270879),(1497,1507501),(1498,125359426855066),(1499,15101296841),(1500,139104060383445),(1501,125359426863323),(1502,14765162635),(1503,131955220676703),(1504,128108205899977),(1505,119859250454586),(1506,126458467762271),(1507,119858445148206),(1508,119856968753176),(1509,131956025983071),(1510,119310837670022),(1511,31608697459798520931946404229498760036705412661294),(1512,626469297404125666106557399184),(1513,1058466322915647686),(1514,1139544861244612796),(1516,15101173905),(1517,810743601982406702),(1518,38690238431652201078702136),(1519,38689205319407381657403424),(1520,1085470875967496238),(1521,38689094629935189986983998),(1522,9529679895),(1523,8634067138824709456076),(1524,120409141239986),(1525,503678057627796674783938580335646133010491),(1526,132506990739625),(1527,120960976576539),(1528,13356005721448725102666),(1529,15385161086953331589180),(1530,12359741918334014865482),(1531,1026944424662892697),(1532,76171219020335037466517712),(1533,76473450488742895968469071),(1534,14020592919508079771740),(1535,114363102093451),(1536,114363101986951),(1537,13892763793),(1538,15200693646216236073020),(1539,84672462856331),(1540,1540153),(1541,12654745688531666354198),(1542,132506722107537),(1543,8671005656920886976712),(1544,871548476862227118711013711904),(1545,15101296721),(1546,2072760),(1547,8486439136441965019275),(1549,228707009282110),(1550,12617998506),(1551,626468993401625645455355109422),(1552,20771479616325677961960456857401491490),(1553,1532088),(1554,209465555796030),(1555,38690238436163497690366014),(1556,15200693646216236204092),(1557,71032878431577794735104200),(1558,1135039063399170219),(1559,38689094494810157191938074),(1560,123709823778905),(1561,129207784030347),(1562,38689094494809606832078874),(1563,76171182140359338062610634),(1564,1139536065151566024),(1565,76171182131347190535807180),(1566,114363102478471),(1567,1693455173307760744),(1568,12617908281),(1569,12616933425),(1570,103366625961301253300871193),(1571,38689906381256623257223230),(1572,15101198425),(1573,12550815914),(1574,16174940329),(1576,91819019985034),(1577,1532046),(1578,68010121034554620018147374),(1579,76473450204948487867736089),(1580,2515308503280075497729613917339700),(1581,1612350795918622790),(1582,114363102478481),(1583,1058469622188753101),(1584,13614273655877214765148),(1585,3529456218747764864191900829466649),(1586,16617195862012337906097615151594356742),(1588,2028466291749552967052931537059858),(1589,1441965),(1590,4868347809887468218862272378290222),(1591,76473450479738995181469900),(1592,10067517575),(1593,837765192430837806),(1594,1139544861982810325),(1595,8707921672962785788108),(1596,12013715603),(1597,542281515718759107548736012334),(1598,299484874766547318510181899814103543037977),(1599,15200693639618360967248),(1600,1139544312227045589),(1601,221207),(1602,851275998628741166),(1603,16174768301),(1604,38689795678274732618809406),(1605,783689563188650030),(1606,8302007720651651022894),(1607,1139545411738632373),(1608,1139543762471190740),(1609,103366642786331),(1610,16980541533),(1611,1540145),(1612,102266258841646),(1613,40047760254322467327679755449531039806),(1614,1062978719844114637),(1615,316944992291134308760995618878),(1617,114852675792886373922201692),(1618,7707912389080488747844860654616622),(1621,7708246653142632420912230145163352),(1622,2072752),(1623,2072625),(1624,111838699131638170830815282),(1625,132505110978665),(1626,846851935645522180025751257095),(1627,1094504467595583690),(1628,931043344366755119139971072084),(1629,16980344949),(1630,16980050096),(1631,133602340552750),(1632,95665162862638),(1634,896345061893104036624434839594),(1635,6937420966373282454330931436748870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209c3a885411159 0x29bc4f485670876 0x22741508c1b1356 0x4c4b188a900ae) (w 0x2622298ccc10543 0xda660d8a6f06d2 0xe3c1b486670f81 0x15c44b88a10a62)) (q (w 0xa844b188a91136 0x10bc2198a15149e 0x27a42b3843b104e 0x1a921b4c0131356) (w 0xbfc4c4865b17f6 0xe3c2618475182a 0x22b450a8a4f1982 0x22b42a089631152))) (q (q (w 0x227444d82a106d2 0x1472009c01300ae 0x328a02bc3e902ba 0x2af400942a18cba) (w 0xda608884c48027 0x146a0b6c16d03d5 0x25cc2b441eb92ea 0x25841ba8cb88a63)) (q (w 0xb4c36a87d30fe6 0x1fec345823f03de 0x1e8c36d89710c5a 0x16ec2b38b370f4a) (w 0xef41e189cc86eb 0x1fc44b88cb88ea3 0x148430587550fb6 0xdd62dd83750a46)))) (q (q (q (w 0x12423cdc15b0661 0x317c3e0c51b01f6 0x1f4e1bf853507c2 0x15cc2758c7d1085) (w 0x15ce1bd88a3173a 0x210c3fdcbf70ae9 0x227c44d88a318fa 0x14e444f48058026)) (q (w 0x228c4e849618026 0x124407d8013113e 0xdec4b0880512e7 0x4c44f87d3164a) (w 0x133464d48059156 0x227c592845d191a 0x315444f49758026 0x2e742bb4a598026))) (q (q (w 0x227c5db8a58966f 0x29441b44a598026 0xc5c34c43698322 0x1e44537864b0a0e) (w 0x147c50a8c1b158a 0x201444e847b14b2 0x22b4455865d1136 0x228c1bf8b36900b)) (q (w 0xdfc248851494b3 0x274459283ff02b2 0x227c4518bb70aee 0x4c44f85390026) (w 0x17e45e788a882b3 0xf4464f888b0a3e 0x27bc0ac889d08f6 0x229c60d89ab0f22))))) (q (q (q (q (w 0x226c009889f100a 0x56645688ab0cba 0x225236cc6d906c9 0x228c59b415982b2) (w 0x222e5db82f4900b 0x227a5e7c013113e 0x20161bd8013100a 0x2f3a40fc81f1149)) (q (w 0x4c44f81590a72 0x210c08c8892979f 0x15e426684eb0992 0x22941c78a15149e) (w 0x228c5ce889b0cfa 0x227c5ebc2f506f6 0x1b525fdc1590026 0x26fc314823503ce))) (q (q (w 0x1ec463b85f70c42 0x16ec2bd85810b52 0x19f4452881f071e 0x104442f88a10baa) (w 0x190444a889b115a 0x227c0ac82f506f2 0x285439d8bcf0026 0x1e1c36d8c1b14de)) (q (w 0x14220f3cbfb1152 0x20641e885f91112 0x225445681e7114e 0x2df43c88bcf113a) (w 0x79e5fd88a91836 0xbd40f3851f176d 0x566009889f02b2 0x18fa0f3c9751155)))) (q (q (q (w 0x2964592481f8bee 0x227423d8c9e9113 0x229c444851f0a6a 0x4c44f8b2503ce) (w 0x15ca0f3c8ab1136 0x226c009889f12e6 0x227c29c837b1156 0x15ce45681e70026)) (q (w 0x11ec402851f10fd 0x197444d8573113a 0x22b40ac81e71156 0x15ce1c784c283cf) (w 0x4c44f8bd703cd 0x146c0b5849083cf 0x14d42bb83ff0a2a 0x227c62a8b2506fe))) (q (q (w 0x2eda402c1590026 0x147c33c487f8a72 0x11ec32582ad176e 0x227c402887f113a) (w 0x2b140ac889b0026 0x306c5378791142a 0x19e645688ab0cba 0x2016009889f1116)) (q (w 0x20642fc83350db1 0x1e1c36d88a9114e 0x20664b088048db3 0x133434585bb197d) (w 0x21fe50a89711152 0x1b6431681f312f1 0x21fc2bc842d1436 0xd941b1827905fe)))))) (q (q (q (q (q (w 0x56445684110682 0x1e1c36d8c1b0f22 0x201428f81e71152 0x2274009889f0cf2) (w 0x89431041599032 0x51a0f3c5f50bda 0xcc20bdc36302f6 0x189a0f9c33f044a)) (q (w 0x19e621882258c06 0x1b661bc85c90ff9 0x201653789711955 0x2c94203837f1921) (w 0x27b240ccbb70aee 0x152c40c487f8ea2 0x2066009889f02b2 0x3ec444c3ed0a35))) (q (q (w 0x222e5f384910012 0xbd40ac854b176d 0x4e009889f1032 0x17b42fa840b1859) (w 0x20664c5856a82b3 0xf2c323868f0bb9 0x55428c851b08ea 0x25ce03e819292c3)) (q (w 0x146c23a83cb150d 0x18442f649758a32 0x14ac267856692f3 0x12a4202896494b3) (w 0x2a1e308863692cb 0x14525e7c1ff17b5 0xf843b447c18f82 0xcc407c82c68ed3)))) (q (q (q (w 0x2b143234bd7865a 0x266c2bb4bfb942a 0xd543554c198f82 0x2c92627c617185b) (w 0x17b262ac37b06fe 0xd545ed4c5f8b12 0x1204369435386a6 0x1d6444a8beb0432)) (q (w 0x22842918521183e 0x17dc2f1885f112e 0x147c62744818bba 0x319e216863c97d7) (w 0x15ca5f2c07d17c9 0x2e74543457388f6 0x31f655b8572950f 0x1a9a646c7a10acd))) (q (q (w 0x1a9a1aac61706aa 0xd346424c9b8bee 0x9461288188990b 0x21ca650c4050709) (w 0x20242b38695085a 0x1602651c5250f3e 0x184c5e7474f8e9e 0x1a9a5e7c6370c7a)) (q (w 0xcfc1b04ca78c36 0x32ae1da85789953 0x1b3265fc12b0a39 0xf2c3ea4cc18e2a) (w 0x332604e81929987 0x330c2824ccb8292 0x333652889fb0986 0x30ec0ac837f0f81))))) (q (q (q (q (w 0x1314641850682b3 0x333e4d58afd0f2e 0x18441c24cd188f6 0x33560aa8cc899a7) (w 0x8b266bc199104e 0x266266cc423076e 0xf743e04cdb8946 0x1d841b9839699bb)) (q (w 0x16406f86d307b6 0x130c2828507003e 0x11d465f4761898a 0x108c61e83870986) (w 0x337e126822e997f 0x3372622c4d71889 0xf8c0ac4cdd86fe 0x33863f0862a82b3))) (q (q (w 0xe5a671c123097d 0x339626284c3003e 0x339e1c286151921 0x328a3b0c47b0ec1) (w 0x20143d142ef85de 0x1fdc17748058f42 0xf2c2cf8c5e85df 0x328e2548cda98bf)) (q (w 0x31ea4bcc3df12f1 0x266428d8c7b81f6 0x12fc4d64cdb87c6 0x146c23a80fb0986) (w 0x15a24d6c3e31332 0xa74165497b92f6 0x22b2165c36706c6 0x72c2d34bfd97fa)))) (q (q (q (w 0xd0c1964ce98b82 0x159c1f1873299d7 0x2604668879f113a 0xbe2399c0131132) (w 0x1ccc4544ced8c8a 0x227c55e889b1156 0x27345fe86368e67 0x159c342842d0b72)) (q (w 0x26043cf87f71012 0x1d8462f850497fb 0x27ec52885d508f6 0x299c2298cbe8ec3) (w 0x29443b0889d07c6 0x217c44b88a30f3e 0x1d8630788ab1132 0x273431d820306a5))) (q (q (w 0x1a9c3b08567085a 0x1974456860f16be 0x4c3998bfd0cb6 0x227c55e889b1156) (w 0x1d8617f82ca8e67 0x6bc11a82cd0595 0x1a243aa85c50cc2 0x209c3b08b0b0d16)) (q (w 0x111c21f8443115a 0x335c2b382a11086 0x1e7c3fb8809113a 0x22a44c08cd117be) (w 0x226442f88971142 0x3372165c8a70026 0x1a142dc87fd17f2 0x210c652880f12e2))))))) (q (q (q (q (q (q (w 0x22b432e88a319ae 0x333417742cd9156 0x10b4166889d08f6 0x19744c585690ace) (w 0xb2c0098899115a 0xd4a166c8ab1136 0xbfc1b182ef989a 0x210c1778be0901f)) (q (w 0x15a42b38c57085a 0x1ccc16582cd1316 0x227c55e889b1156 0xb3617086748597) (w 0x10a2177c2790c51 0x262e1c38733813a 0x12ca3afc4010ebd 0xe1c55f44b3870e))) (q (q (w 0x159c216843f0846 0x26ac333879f15fa 0xf8c4548c6d1302 0x19040098899113a) (w 0x2ff617f82f6957f 0x227262fc3e7084d 0x841ca4ca58a0a 0x48c42143958b4e)) (q (w 0x2cc265fc199097e 0xde46074b31889a 0x1d445dc8384981f 0xdfc2764ccd8c1e) (w 0x1ac0c944ed86f2 0x201a677c42b19a3 0xb6416148078806 0x33c612b83648587)))) (q (q (q (w 0x2fb2403c8070fc9 0xb041994cf38b96 0x17e44c08b6899eb 0xd9c61082ee96d3) (w 0xe9434582ff060a 0xb9c33487d70fee 0x11d4636898108ee 0x2da44538abf199e)) (q (w 0x225c45088a90b76 0xbbe452889310be 0x17b45c183cb1949 0x18423a865512f2) (w 0x10b4646497985ce 0x1844bc87e50f22 0x25e655e867d1146 0x159c21688070459))) (q (q (w 0x228c4bc89810f3e 0x22b417780131132 0x201e33e889b157a 0x210c5f082e3028d) (w 0x2f6c34582ff060e 0xa7c2dc83c3078e 0x25e63e78637054a 0x27425f807b030d)) (q (w 0x179434d8659066a 0x226403385f70c26 0x52432d89790026 0x14144bf880508ea) (w 0xf2c1f1889d0aa2 0xde444984290846 0x2264403845306f6 0x226c45682ef0026))))) (q (q (q (q (w 0x29bc3cf89fb0cfa 0x15a43d189710f42 0x61e44f82cb157a 0x5140a082df179d) (w 0x132408881191086 0xe1c1dc83bb076e 0x15a43cf8a51030e 0x226440384531126)) (q (w 0x2af445682ef0026 0x227c165867d1136 0x209c65f8190830f 0x12fa1ddc7cf0552) (w 0x2f821ddc3bb029e 0x209c0cc88430692 0xeec3098bdb013a 0x2ac23d0c453189a))) (q (q (w 0x109c1ce83e71362 0x114c0c387a10852 0xbbc0098899100e 0x19f444d8abd115a) (w 0x27da0c3c89f0596 0x1fdc1dd868b0c62 0xee45ef89810852 0x114c0c387fd0b72)) (q (w 0x22b4177880706f2 0x226c33e80131132 0x61e165889f157a 0x1a942f684011421) (w 0xb9c03086510caa 0xe1c26440619146 0x294404e84290f16 0x209c3b0868b0fee)))) (q (q (q (w 0x4c44c842d088e 0x22a42dd8abd1136 0x2af43ee867d114a 0xeee55e8bde85df) (w 0x315c421835117c1 0x61c17783bb0ca3 0x1fc20c3c89f0596 0x32c02342cb8eaa)) (q (w 0x1e7c52889ac85df 0x336c216889f0ada 0x4c44c81870a3e 0x1a141d687bc8777) (w 0xeb63cf87f70ada 0x26e23d0c4890a31 0x13544fa47bd88ea 0x1f7645489810f3e))) (q (q (w 0x2bf404e8b3f0989 0x22643ee89ab104e 0x1f7644e81550026 0x167c32e83690759) (w 0x1f7431188971142 0x55428c84751136 0x14b4455889d0a3e 0x22b40c385250a56)) (q (w 0x137c4b04369913e 0x229c2be8c1b16fa 0x147c0aa851b07c6 0x227c0c38525113a) (w 0xda23eec0131132 0x22ac3ee88a5157a 0x26e21b4c89f115a 0x12fc21447dd891a)))))) (q (q (q (q (q (w 0x2e2c26183870ffb 0x1e7c57e856d085a 0x1f7444d89811356 0x2274009889906d2) (w 0x147c44f88ad0a4a 0xda644f8abd030e 0x17b42f783e7045d 0x20163078beb183e)) (q (w 0x201e1b48c95030d 0xd8c18782e117b5 0x196c631884306a2 0x61c1b48beb100e) (w 0x2274455889b08f6 0x29e43908ce4900f 0x25e657e87ec92c3 0x2bf42b6844312c1))) (q (q (w 0x22a44c089ab0f3e 0x26b600988971142 0x28461bf86191921 0x130c5288cbb0759) (w 0x22845088793070e 0x26b4311851f112e 0x61c29185210b3e 0x22ac44e847b100e)) (q (w 0x226444f83691136 0x190c34543ad8026 0x25c426189610752 0x15b43cf87a314a2) (w 0x167c44b88a1085a 0x148c1b48013075a 0x11ec44f81870a42 0xeb644e88ab1136)))) (q (q (q (w 0x1d6424083d70da5 0x193400f838d01c2 0x2df426f84c50986 0x26ac60d8afd0f2e) (w 0x229c1d688a50afa 0x217c44b88a1100e 0x61c290852306d2 0x22ac44d847b113e)) (q (w 0xeb644f8abd113a 0xeb444f8abd0775 0x58c25f44819136 0x2586216898c900f) (w 0x201c095839f0852 0x147c23a8519113e 0xeb40098899030e 0x1e7c4fa81968257))) (q (q (w 0x4c44c88a91302 0x7de0fb81e0832f 0xe142e485b70c7a 0x146425f80a70912) (w 0xf7421488a3100e 0x227c21481970846 0x22641d681870a3e 0x12cc24085830026)) (q (w 0x227c4b0812b1136 0x22a2095c89f157a 0x16942dc86250c6e 0x10b421485f7070e) (w 0x1cec2b688070bba 0x306c50a879f16fa 0xf2c453857d1302 0x227c28a85191332))))) (q (q (q (q (w 0x4c44c81870a3e 0x22ac09588a5075a 0x25d42168c7a832f 0x1e7c5be84df0ada) (w 0x229c2be89811836 0xeb41dd889a8913 0x147c44f81970912 0x22641d68369030e)) (q (w 0x22ac09588a50026 0x1a041ca85a4832f 0x29e4390877901d2 0x135444b88a109c6) (w 0x2df426f873b0e92 0x229c2be8c1b142a 0x4c27a889f0902 0x22ac09588a5075a))) (q (q (w 0x3a60c38197093a 0x1aa435284071041 0x173422989cc8257 0x1aac329835305ce) (w 0x147c402860f16be 0x1d844c5898e832f 0x111c38a88270b02 0xe941ba8a79085a)) (q (w 0x22a433e8061114a 0x225c45085d5032e 0x1a34009889910be 0x148c1b480e90c82) (w 0x227c0c3889d0a42 0x65e2d8838480c3 0x65c60b837f07dd 0x196c6364197845a)))) (q (q (q (w 0x209c3b0868a85cf 0x2fa1a9c9f50b76 0x2c9c01e8053009a 0x47413c85c1198a) (w 0x32e422484fb0232 0x1ddc26184c90c7a 0xe641dc86e90fe2 0x1d643aa8711070e)) (q (w 0x65c1bc83a50f26 0x15b421683531152 0x2bf44f4897116fa 0x26ac50a8c1b0dde) (w 0x19f444988a51136 0x225c45088a300c2 0x1a34009889910be 0x148c074864106d2))) (q (q (w 0x227c0c3889d0a42 0x1872026c89f157a 0x31ec28a405386fe 0x3a2030c3dd143e) (w 0x101c03040bf8cfa 0x196407c87ac80c3 0xe743fe41978a32 0xe1428d83e51562)) (q (w 0x65c243848d18f6 0x4c44c80611146 0x227c4b086a50d52 0xeec2c381870a3e) (w 0x13444d836901d2 0x2fc173404d817e 0x203c4c44061809a 0x1841b4804d0cb6)))))))) (q (q (q (q (q (q (q (w 0x13433680611662 0xda400988991146 0x1f84316404d81d2 0x227c55e804c80c3) (w 0x2b3c6718190809b 0x2fe66b884302aa 0x227402680131132 0x227c0c388ad0a4a)) (q (w 0x65e23d84c481d3 0x142a173c89b0f16 0x332c21383cb1916 0x11ec26187850f22) (w 0x27421483871136 0x1342b180131132 0x22ac44f8187113a 0xd9418782aa86a7))) (q (q (w 0x210c50e835106c6 0xd4c1b4c8270332 0x61c074804d0a3e 0x33c6564353913e) (w 0x158c55b82e686eb 0xdd444f804d030e 0x22741a988ab01d2 0x1aa4166836285cf)) (q (w 0xd4c1738ac306a2 0xb3607481870a3e 0x1a2a173c47b0985 0x16ec3b08353932e) (w 0x61c02680e90ac6 0x22a433e88a5113e 0x13428f82cd06d2 0x194444f818701d2)))) (q (q (q (w 0x2fc074889f009a 0x13444f80131132 0x2c941db8732809b 0x315451d857917b2) (w 0x13445180131132 0x315451d8576817f 0x228c0098899009a 0x197423d888e81d3)) (q (w 0xb364c08b40830f 0xd240bf43699152 0x3ac6268bdb06eb 0x184c03d814f0322) (w 0x19f445283690c6e 0x224c18381871156 0x22b444e80bf097e 0x2fdc42183c3099a))) (q (q (w 0x14e43c983e71136 0x15e41db84230852 0x28ec0748549164a 0x4c44c804d18aa) (w 0x28642bb40bf9146 0xe5650c8ce686d3 0xf2c074851f17c5 0xedc44d842308f6)) (q (w 0x226462a8a3b072a 0x13405f88a30026 0xda405f40e99156 0x22644518c551476) (w 0x1e4a1b4c04d0026 0xda41bc8399876e 0x13462a8a3b01d2 0x227445180131132))))) (q (q (q (q (w 0xedc3a8879281d3 0x3a42bc436986f2 0x4c44c8c551476 0x224a074c04d1146) (w 0xbd42758843060e 0x19f445285bb06a6 0x13407484cd1152 0x226462a8a3b0af2)) (q (w 0xeb602688a30026 0x15e41bc8ccd0731 0x28ec07482f5075a 0x228c009889918aa) (w 0x15da074c04d017e 0x2fc07482f58a6e 0x22640268c551476 0x227a009c8a30026))) (q (q (w 0x1ae4009404d8d82 0x152c2ba40bf915a 0xeb64b7801281d3 0x15da1ddc66f0d51) (w 0x19bc35344498a96 0x4c224804c8903 0x12ac5c84489817e 0x12764518b9d0a86)) (q (w 0x15d2259c9ef0f95 0x12245ce8543093a 0x13445180bf075a 0x1b7c19040138026) (w 0x2fe08182fa809b 0xd8a1d6c4a317cd 0x33c431c448985c2 0xb84353449d853e)))) (q (q (q (w 0x111c67089f48ac7 0xf0c10185d28b63 0x19a43338c208ca3 0x14941a388c68dd3) (w 0x1d8611585f08ea3 0x98a3bbc14f14ad 0x54c0c847ad8416 0x1be03780c08fc3)) (q (w 0x5840c880f51019 0x1ff60b7813e8fe3 0x9d2402c2290665 0x113c1f74807852e) (w 0x1714610444f8856 0x5443bb480f8b86 0x211426b88b48eef 0x152440b48218246))) (q (q (w 0x209e16c8332902f 0x22f4006800b14ad 0x217e32e86469087 0x7da44cc43b1051) (w 0x9c20fbc02b04da 0x1c421426d8532 0x4be07f812e913b 0x9d204bc09704e9)) (q (w 0x8a419848a18136 0x2296251848e9147 0x229e5b981e304ed 0x1452454c2d90d51) (w 0x18e2456c51b01f6 0x128c28c49618532 0x2ac214496f8952 0x64c04d882892eb)))))) (q (q (q (q (q (w 0x161c32c867e9317 0x265e5288aea931f 0x17d42f7840307d5 0x13bc1bd84f29333) (w 0xb2e1658cb889df 0x15da279c8bd1139 0xc3c1b3489d88b2 0x210a50fc2a3135b)) (q (w 0xd8a421c34d0692 0x2ade1a48ab1861a 0xcba55ec29d18d5 0xc452b42c18582) (w 0x6542148bff01e6 0x26da55fc09d0326 0x26de21384290802 0x13ca561c34906c5))) (q (q (w 0x1742575c34d0692 0x1222d7c5af0772 0x12606d8209078e 0x30da104c031024d) (w 0x9c21e3ccb70b0a 0x3e4196458583b6 0x26c44c4b418662 0x22ca44cc89313ca)) (q (w 0x111c21c8829013a 0x60c12a807a96d3 0x10f44144b838302 0x2ffc52b4b919186) (w 0xc3c2794bcf81e6 0x291c36e4be1861a 0xadc3244a47839e 0x3d401481aa97c7)))) (q (q (q (w 0x6dc1478ab497d7 0x19741838a34851f 0x307e52e8262982f 0x269a396c72d04c9) (w 0x11aa4d3c737042a 0x3d40d54c3787fe 0x146c2528ca098ab 0x59c0c94c578a3a)) (q (w 0x2b0456b842898c7 0x31b614281ae95af 0x31ee0d481a704ed 0x26ca645c0a319dd) (w 0x2d7418f49b38d6a 0x2ca6594831c96bb 0x2ccc1314c8d84c6 0x337c2f64b338d6a))) (q (q (w 0xed462b4c918bea 0x1d6a64ac42b084e 0x7245834ca1839e 0xa0c4154ca583a2) (w 0x32ee15b864a9973 0x11ca65fc5f70be1 0x137c3254cc5880a 0x335e52e8260999f)) (q (w 0x2c1a66dc2b705ed 0x32a266fc3710b1e 0x2df43da4ca9853e 0x2ca659482668f6b) (w 0x2562646c6b51919 0x5540fd4ce1888e 0x1eb63d6833283f7 0x1242671c2b71699))))) (q (q (q (q (w 0x73c4974ce7894a 0x2e3e1ce8b8e99df 0xd5c15783370639 0x33de5d4857899e3) (w 0x33e6091812510ed 0x6540a780a7144d 0x295267dccf90322 0x64c214803101e6)) (q (w 0x2b4267ecba7032a 0x20744db4cff814e 0x116444e8d018af2 0x34160228d03813a) (w 0x17bc64883df0c41 0x15ec60b4d07845e 0x323410a89231a0e 0x305e494825b056e))) (q (q (w 0x2f1418384db1461 0x2f2c60b89270cfa 0x29c513800d054a 0x2e9c51f8a2300fa) (w 0x4645e182790ab2 0x249c33e8bc4944f 0xc1c2bd8ce3155e 0x2f2c21583ef1a0e)) (q (w 0x10b422b844b0412 0x6540c98cfd01e6 0x2f245e18929144e 0x33ec1a08ac306a2) (w 0x96c5d38a23008a 0xd9c1278279066a 0x289e2ac8a3d06c6 0x1ea2523c6b5148d)))) (q (q (q (w 0x13a45fb84eb0746 0x2e9c51f80450d96 0x2abe32e89288f53 0x1144b283991431) (w 0x28ec30e8bb8982f 0x2b2c60b857708ae 0x11450b8a13174a 0x249a60bcba7147e)) (q (w 0x1f6c33e89711592 0xa0c5668737178a 0x133421684571796 0x11435885750aee) (w 0x2e9c682883105fe 0x261415047db947e 0x2f1433e89270cba 0x261635882831462))) (q (q (w 0xf0c10385af1545 0x1f44c28bcb17f2 0x13344b284a9136e 0x341441882ff008a) (w 0x1f6c28f8a3f174e 0x1f6c67b89231252 0x1144918c171252 0x16be51f8ba7147a)) (q (w 0x270c26084b9148d 0x18b225cc1cf0b76 0x29bc36d8695101e 0x130635887f90ffe) (w 0x1a1c4078c610c55 0x2d3432e82b10982 0x12e45e2867d124e 0x239443a891d0d62))))))) (q (q (q (q (q (q (w 0x2f2c24b82830ab2 0x11421684571476 0x28fc5d38d051062 0x130628f85591252) (w 0x200c5008a5d0f59 0x338c15686891786 0x249c3d6cb4d0cba 0xa0c5188bc50cfa)) (q (w 0x1f6e2ac86b50d62 0x156435a86b10f59 0x99408c896a8f5b 0x2f143d481cf1792) (w 0x1ad43d689270cfa 0x334a3d4c4cd0ab2 0x1ea413c863b1576 0x1f405387db1796))) (q (q (w 0x15e440e84cd136e 0x20c417f80450982 0x24a451f8ba71a0a 0x2d4c5e144c18ab2) (w 0x2f1433e892719c6 0x2f2c25682830972 0x15dc21684571476 0x11449484c10aea)) (q (w 0x34144188a3d05fe 0x12e62ac8a3f174e 0x11451d84ad13f9 0x1ec2248ba7147e) (w 0x285c5098ba51596 0x11468285af0972 0x289c2ac8ba7147e 0xee61dc83a28973)))) (q (q (q (w 0x12e4260c0a316b1 0x54467c44b9974e 0x288c5108193032a 0x6522d7c5590972) (w 0x2bb419047a9961e 0x16dc1838335178a 0x133425686510312 0x2f0c03d85450aea)) (q (w 0x82c11482230bd6 0x9dc13a8ac115ae 0x21dc51e802f0062 0x1ad42d78bc90f52) (w 0x6540c980f30292 0x288c25c8a21178e 0x156451d844b08b2 0x11422b8bcb147e))) (q (q (w 0xc443b45af974e 0x3cc2d7842917fe 0x156451081950326 0x12e65d384b91446) (w 0x16be2f784030be9 0x22e23d4c43d0c59 0x14d428d47ad99de 0x184c2f7453587c2)) (q (w 0x1ffe35d86268fb7 0x1ada4b5c4390831 0x1b4438f4985972e 0x270e14b883c8e3f) (w 0x251400580070ec5 0xa4414580069403 0x9c412482329443 0x2c0038a08944f))))) (q (q (q (q (w 0xd5c5044a3191aa 0x2a8e0528194948f 0x291c52b4ac9824a 0x233c1ab88b6948f) (w 0x29fe0b18a7e959b 0x1062576c35b18e5 0x2d3635a85090fea 0x1c0d481a704e1)) (q (w 0x18c6284b978016 0x2baa5e1c27304e2 0x28c25e2c365061e 0x23546358bff801a) (w 0xc343dc8bc506ae 0xa2c4494bc5861e 0x305e1ab835917c2 0x5840c6826b1681))) (q (q (w 0x6ac1954c518246 0x2b240c9826b0142 0x21a41ae815318a2 0x30720d5cbc5182e) (w 0x2f6e5ed832b848e 0x2f6c1ad832b17c1 0xd7460b88690356 0x6ae187830d178a)) (q (w 0x2f0a195c12315cd 0x345cb48699682 0x21a64348330972f 0xf4439b899d0831) (w 0x12bc33a4bc3887a 0x2f0a5e2c6ab0d4e 0x2ba25e1c6b50d66 0x2f6e31c863d080e)))) (q (q (q (w 0x305e05080a50369 0x14724bdc97b0d11 0xb7419640fd81fa 0x7fc0fc8270983b) (w 0x31861a28bd698a3 0x19d2639c4a5091d 0x88c5954a2f945e 0x2dc41984cd384ee)) (q (w 0xb5c60e4ce3843e 0x7fc0fc826e983b 0x19de517867684df 0x28be21d84471205) (w 0x11ec23b85bf0e9d 0x1cec28385a90b56 0xf343b6876f0f22 0xe3c35a8b4d0836))) (q (q (w 0x6fc3098ab48e9f 0x33be272884e969b 0x25f267bcb9d0c79 0x291a4bec199088e) (w 0x13ca67cc0a50142 0xd92518ca3106ae 0xd5c46a4cfb8492 0x18e267ec00d09e6)) (q (w 0x7e40f14d078c1e 0x34261398271014a 0x31b2580cb010621 0x1ec40e14c6d8eaa) (w 0xf4420b4d0b8daa 0x343e1e884189a1b 0xa642e986511781 0x81c18882dd06ca)))))) (q (q (q (q (q (w 0x15dc20481888ca3 0x53c0bf4bc18a92 0x9bc03482329a23 0x3154199426f8326) (w 0x1ad45fa841c9a27 0x227c1ad88b897eb 0x64c03283309a2b 0x1acc0c34d1782ca)) (q (w 0x2bd20c3c4db0d6a 0x2fac1974d1982a6 0x2c3c0a98beb8326 0x15f445f4d1b8356) (w 0x106c54b83b29a3b 0x1ad421b80390b7e 0x6441a08d1a8073 0x345c5f543b382a6))) (q (q (w 0xece1d98c22886f 0x16fe1e983cd164d 0x8a430ec40b0c39 0x30745f5c6a90d4e) (w 0x80409f4d1785c2 0x347e0fc82749a37 0x5fc0c1840d00f5 0xcf460e8362881b)) (q (w 0x348e11485f49a43 0x263a692c02f1345 0x10f43e14d278cfa 0x19fa3e1c6b307a2) (w 0x2e5a694c5830b6e 0x34ae19f833d18a2 0x2b82696cbb909e1 0x34b259ec009167a)))) (q (q (q (w 0xd92696c575176e 0xd0c5248d2f84d6 0x1a9c30e86a89493 0x2e12698c2e10c3b) (w 0x10b46244d338a3e 0xcf468b83629a6b 0x19642878c729a2f 0x34de0ef82748a1f)) (q (w 0x117e22f84650709 0x34e6014802f04e9 0x7bc16883f70755 0x1a5c34a8627047a) (w 0x146a168c6bb0c52 0xde423843ab82ba 0xdfc235446f88de 0x34ee21c856a88e3))) (q (q (w 0x34f613a80650465 0x7fc0fc81b718a2 0x35062dd86289a7f 0xd826a1c0430281) (w 0x2e7436c4d458686 0x323c5af46d986f6 0x13fc3554c8f8c1e 0x352630786a69a8f)) (q (w 0xe126a5c3d10a11 0x17e4644446788ce 0xf0c2e94c898d76 0x353e10a85de9a9b) (w 0x223a6a8c9f104c9 0x1fcc335488f89b6 0x1fce1f184268cd7 0x354e35c86c1126d))))) (q (q (q (q (w 0x26562be89950f0d 0x2baa6aac4db108d 0xd8c1b38d578522 0x22d426d88449ab3) (w 0xd8a6aec3571ab7 0x26c2364d5f95d6 0xefc2e94d618156 0x6fc12b8ab4877f)) (q (w 0x135426d88508ba7 0x242c272884c9ac7 0xdec1bf846c9acb 0x35966b18d649acf) (w 0x23d26b4c3d112ad 0x189a6b5c84b09ae 0x135c42b4d6d8fae 0x135c49a4d6f9262))) (q (q (w 0xd3c1b04d7190b6 0x95c5cb4d738516 0x35de03282709aeb 0x11a6bcc35714d5) (w 0xa4414b8d7b8782 0x15e42ba836702f6 0x35e444981ab1592 0x35741ab8359099a)) (q (w 0x35de6bb82749abb 0x35e61bc8bf713d9 0x11ec0cb89790c99 0x80c0fe82749afb) (w 0xcc41138c549aff 0x2e543154d81865e 0x26044b187d70a3e 0xa7c2794d838872)))) (q (q (q (w 0x10e44594d85854a 0xa8c2794d879186 0x117c1554d89853a 0x49452b4d8b973a) (w 0xd240c44d8d8246 0x9d46698a2100f6 0xc4c45e83591126 0x1dfe129877e99a7)) (q (w 0x31d230fc59b0c3d 0x1aec39b4c758cda 0x205600688148e6f 0x1c8a3a3c6b90e8d) (w 0x15640cb47238d76 0x31c60928c70832f 0x16f2518ccfd1461 0x155452c45bd8ab6))) (q (q (w 0x15ce2ad857294b3 0x337a1b4c3bd06d1 0x1b0c69d4cdf834a 0x31f62ad8c7c99fb) (w 0x345a4dbc4a9136d 0x6dc5a64d17837a 0x2cf60b18b3c969b 0x2f72623c6bf188d)) (q (w 0x157465a4bdd8d72 0x258e3618962996b 0x16c2610c5931841 0x164440745b18d86) (w 0x164e2c986e8901f 0x21aa374c19f1949 0xe2c01c486b8b22 0xe2e35f8c7e8073))))))))) (q (q (q (q (q (q (q (q (w 0x296263fc5571b05 0x1aec33c4a598d7a 0x31162aa8c448cf3 0x25aa173c55905cd) (w 0x155c67e496b8aae 0xa8635f82a0994b 0xa3a67ec965136d 0x155c4b1428f837e)) (q (w 0x327e2ad8c9e92c7 0xe269dc0ab15ad 0x1aec4d3403989ce 0x182e35f860a934f) (w 0x106a63fc6c318fd 0x15541c7843b010e 0x1ac28883ee8aab 0x2ffe46a8bfe9b07))) (q (q (w 0x2686173865d1341 0x11d456681630a39 0x363e35a84c5032e 0x22fc6c8c5bb0715) (w 0x1bfc01c811e9b27 0x1d3c00e8001164e 0xf4c1e683d109f6 0x22c40a48163116e)) (q (w 0x3741ab88bb10c6 0x1dbc52784c30992 0x1ad46ae838f0836 0x293c26481110322) (w 0x22fc1c7841b0ede 0x1ad46ae88c50cfa 0x64200ec357116a 0x293c26481110eee)))) (q (q (q (w 0x106445f876f071e 0x231445a801d0cfa 0x279403e8d5d0d6a 0x26c41480a519f2) (w 0xe61ab83591126 0x197469f8d07118d 0x2b2c16e8689172e 0xd9417f81ab0ca2)) (q (w 0x3574359829906ce 0xd5c45e83591126 0xd7464d862a89f7 0x19744638cad04f2) (w 0x1acc17f86890cb6 0x1fdc27d88c30fae 0x35641ab8d5d0072 0xe61ab83591126))) (q (q (w 0xd9c1b182911085 0x15b40cc88450356 0x2946ae86b50d66 0xd64449809b1052) (w 0xe445c44fb86ae 0xc4c3cf835709f6 0xa646c888c28073 0x1a4523802f04ea)) (q (w 0x357433e88bf137a 0x3cc1ab83591126 0xe418981950326 0x1a9c32e88c68ca3) (w 0xd8c17f82e10d12 0xd5c6ae86b30692 0xa443158a310bee 0x1f5c35982790516))))) (q (q (q (q (w 0x224c32888c50fee 0x1946189835706b2 0x9d40d5802f024d 0x1944461474f86ce) (w 0xd64449874f0532 0x6540c980f306ae 0x3cc3a740398072 0x357a328c1950326)) (q (w 0xd6444982910356 0x355c449474f86ae 0x231a421c35706b2 0x171434485930d4e) (w 0xd8c17f82e10b86 0x1b6c4b8862d1086 0x16c43d287a30bee 0x1d3c42281991352))) (q (q (w 0xa4441488c31462 0x9e414b82990516 0x224c6ae86b50d66 0xc4c43188b106b2) (w 0xd64449865106ae 0xf2453345b186ae 0x2c7c23786a5159a 0x19745858bed118e)) (q (w 0x1a2400e85e70cb6 0x161469f84ef0b6e 0x1acc10381f9040a 0x22ec43188bd1aba) (w 0xe1c41480dd0832 0xe441c481ab05fe 0xc4c45a838f117e 0xe454b86b50836)))) (q (q (q (w 0x2bac1ab83591126 0x33e4055836706ca 0x279403e88930136 0x1e8c4b8831306b2) (w 0xd5c45c85b109f6 0x13c1218b068793 0x30c060803503ea 0x18ac31682c90332)) (q (w 0x1d3c4618a31108a 0x9e414c828b0522 0x1e9437886db0792 0x106406e88290f56) (w 0x279467c809b09f6 0x1acc45c85b100fa 0xd6444983130d6a 0xd5c45d88631162))) (q (q (w 0x1032027c039152e 0x241a48105029e 0x35746c7801c820b 0x1ad420c83cb14a2) (w 0x22d40888039152e 0x28c200ec3570626 0xa5c1458291020a 0xd5c1ac88930626)) (q (w 0xf262b183628487 0x23144fe83c7117d 0x1ec1f5838f1656 0x22d45d284c9032e) (w 0x22dc1b1802f05be 0x2b3c1a4877702a2 0xa6414b8d5d0d6a 0x224c14582911462)))))) (q (q (q (q (q (w 0x64c208835706b2 0x33e418981950222 0x29441ac88930486 0xd5c189804f0072) (w 0x4342a28cd28487 0xe1c01784291476 0x13240938b0f174a 0xa5c45e8d5d0d6a)) (q (w 0x224c14582911462 0x4444d8835706b2 0x279445a8313032a 0xd5c1ac82431166) (w 0xe6027803914a2 0x28c401c81ab1585 0xd64449828b0522 0x33e201cc31306ae))) (q (q (w 0x1f404d8829003a 0xc4c01c865113ca 0x2b9c1ab83591126 0x224c01c865119f2) (w 0x761ab831306b2 0x169a01cc51f0a31 0x2b2c1b0404f8afa 0x15e467e8576821b)) (q (w 0x230c22388b90487 0x9d414b82991052 0x2e42206c42d117a 0x1944277c2970532) (w 0x224c20688b309f7 0x103600e835706b2 0xd6444984fb0039 0x2f3c0c944fb86ae)))) (q (q (q (w 0x22cc2148033032a 0x10b41ab840d09f6 0x81c6ba440d803a 0xd94581863b0c7a) (w 0x20a421e88c306ce 0x10344f2809b09de 0x224c45e801d085a 0x20fa00ec35706b2)) (q (w 0x2ba21abc9070876 0xe3c2d4435986f2 0x13be3d88580881b 0x13ee2cc859b0c71) (w 0x158e483838f12a1 0x13221acc3590ba1 0x1acc1c785bb132e 0x16ec4a845b18d6a))) (q (q (w 0x1d3e0508b588ca3 0x6523d1c34d14ed 0x1b411747a58136 0x35a3d5c5ef0bda) (w 0x29c5c7484382e6 0x26a61f18b2a932f 0x2796419843d11f1 0x18824fec0a91641)) (q (w 0x253a574c5ef0b5e 0x16ec4a54b0b8b76 0x2e460068c7a971f 0xa2c1488a210016) (w 0xc1f386c69937 0x334e0508c62995b 0x1a6467ec5930d35 0x2bfe57f89169aaf))))) (q (q (q (q (w 0x10a26acc3d10bc5 0x2e5a2c5c2750b16 0xcba6aec33f067a 0x11ec32342318462) (w 0x186c33b8ca68c8f 0x357e2228c20994f 0x25264a2865d1291 0x34502865d1401)) (q (w 0x25264a480070016 0x1c005800d0359 0x82c1964d758b2e 0x69e00681a69b1f) (w 0x364641e843d1209 0xcba6cac5bb0d0d 0x21a207ec16b01fa 0x2c7439b4d978452))) (q (q (w 0x366614d8272963b 0x283a698c1bd1a61 0x136c0cb4a0f8cd2 0x2f1402986749b37) (w 0x94c5e240538c3a 0x94c2f7405380a6 0xd645ed467595d2 0xe623a803886b3)) (q (w 0x309635c8c250e8d 0x1e026cec2910b09 0xf8c1164781871e 0x30164c08c049b3f) (w 0xd9c2ba820102f5 0x368e1148d9c9b43 0xc1c26d81191305 0x369615b82f89307)))) (q (q (q (w 0x369e4d589ef0839 0x36a600e83b3108d 0x162a6d5c5390089 0x1c3bd458b8156) (w 0x36b649f800d0016 0x36be00680070351 0x34005800710dd 0x73c4594db191fa)) (q (w 0x32640094db391fe 0x353c3e386489933 0x9823e3c2b70afa 0x246a5a7c649169e) (w 0x22ba6dac8f907a2 0xbda6dbc01d06b6 0x15f40e78d4f16fe 0x2a825bfc2b706b6))) (q (q (w 0x21c4824aa1869e 0x22bc10a88c09b73 0x36f636088189b77 0x2c0068007140d) (w 0x60c02f807a9b7f 0x1b044c6405f8312 0x336e00e8cda9b83 0x343e4608d0f1165)) (q (w 0x159a6e1c00b001d 0x36fa6e2c4e50d82 0x1c3ad4dbf925a 0x371e49d800b001a) (w 0x1062500c00d1401 0x1ada4f8c26313e2 0x116c31e4cd799ae 0x7435d87869b93))))))) (q (q (q (q (q (q (w 0x30be00e8c2e9b97 0x21ee0e7887b05ed 0x37c6e6c2b505f9 0xb4c0d74dcf803a) (w 0x32ea0f4c59503d2 0x168466d42d388f6 0x1adc3fb81030d0e 0x273265dc01d1302)) (q (w 0x11a338c6711662 0x252a023c3c1019a 0x26ec46080cd839e 0x17e46a74dd184ca) (w 0x375614b83649ba7 0x16ec0e78a330715 0x741d988ca9467 0x376625584f09baf))) (q (q (w 0xd926ccc09b1b31 0xe3c20d4ddb853a 0x29c1ce84289bbb 0x10f4442439d9476) (w 0x164c5f94ddf8d76 0x24541c283a51836 0x2e0c5f6851f0a8a 0x278c11780eb0136)) (q (w 0x6440c98029161e 0x74438890f11c6 0x1ae40f285f70626 0x3786295875497e7) (w 0x6426f1ca4311e9 0x10fc1124437886e 0x379612b8868844b 0x1d62618c51f1861)))) (q (q (q (w 0x30426f3c52d0a56 0x14b46f04c1189c6 0x19743348d0a8a5b 0xc1418186d49bc3) (w 0x37ae0ab89e29bd3 0x1a0e31486830d2d 0x2f8a6f6c07302fd 0x2b425f1c91715fe)) (q (w 0x26c0c940998132 0x37c611582729bdf 0x15aa6f9c7c90bbd 0x37a43ac4df58a4a) (w 0x37e60a88ba09bef 0xd0421bc153086d 0x17e46f98dca9bf7 0x37fe234863a9bfb))) (q (q (w 0x117a026c04d0d6d 0x38062bc85750a8a 0x2d0a5eccbd917ee 0x6540c989bd0292) (w 0x53c0c64b43803a 0xc3c53b418d8246 0x2adc1b28367069a 0x76c69e85849c07)) (q (w 0x381e16f805e9c0b 0x2adc1a48ac3174a 0x2fdc25d4e098a72 0x139c0e585928977) (w 0x1b7434382fb0c52 0x1ac43fc87350fb2 0xa2c53b44e78b76 0x380c3fccab70522))))) (q (q (q (q (w 0x1e8e1a487a29c17 0x27fc3d489df1685 0x746e58c1b0db6 0x35946e049df8d76) (w 0x111c706c90b008a 0x27fc2734e0f9216 0x16ec08889df1686 0x41417f8c17032a)) (q (w 0x7443888e31586 0xa5c4178279116a 0x2454148828b14ee 0x213433e89110532) (w 0x372a273c8cd0ff2 0x23d45d387a90db6 0x15140938385073a 0x17c0ca8acf13bf))) (q (q (w 0x4145d28c170b76 0x139c19a836305be 0x243c707867d1222 0x20bc13c88cd003a) (w 0xa441458a77052e 0x1fe414c89150d76 0x1aec2238df489cf 0xe141ce8ba69687)) (q (w 0x44409385450e7a 0x2e940ca8acf00be 0x41417f82df182e 0x22d448787a31586) (w 0x2adc7078df594ee 0x29dc14b882f003a 0x245435d82910516 0x139c48b82b70532)))) (q (q (q (w 0x380c273c8cd116a 0x242c21d8e0c9c1f 0x26045f98b0c9c1b 0x60428f8539174e) (w 0x2e940c8807b01d6 0x278c0a78e0d161b 0x29435c882f11ea 0x35dc13a809b0156)) (q (w 0xd340fc8c51040e 0xcd41b3801d0f46 0x139c4668e0f06ca 0x30bc641873c89cf) (w 0x16ec4ef805e97e7 0x2bcc5d28e09032a 0x2b0c08282df182e 0x21340cc890b0f46))) (q (q (w 0x139c466890f0ff2 0x29dc14b882f04f2 0x245435d82910516 0x242a3fcc6410532) (w 0x20bc42681991bea 0x1fe448b82b7156e 0xa2c48a8a770d76 0x7414c8291052e)) (q (w 0x1fe627388cd116a 0x6640a78b0d1215 0x29435c882f13c6 0x35dc13a809b0156) (w 0xd340fc8c51040e 0xcd41b3801d0f46 0x2334701884d06ca 0x2fda273c4e70ff2)))))) (q (q (q (q (q (w 0xb5c53b47f98896 0xd941b182910516 0x2c362e58d0693bf 0x111c21e8a251215) (w 0x1f3c5334a25921e 0x7418b873c9beb 0x38362038bf69c13 0x30d2707c07d04e5)) (q (w 0x12b40c44e11829a 0x2de600e8b789c27 0x15d42bb84e908bd 0x259c662842688bf) (w 0x17c2078188998b 0x305417082df0d5e 0x6646de440f8696 0x111c00e8e0b109a))) (q (q (w 0x242c207851f105e 0xa2c1488a77008a 0x103e14c8915052e 0xb84357c54b0d51) (w 0xd2c20783631c17 0x2334148828b14ee 0x34fa207c4e71232 0x246270ac2071a0e)) (q (w 0x103c1b284e706a2 0x139e35f8d94881f 0x29da6cacab11ac9 0x2d2c64a4e17869e) (w 0x32561f18c9102ce 0x40c15a8dcf185d 0x1b4a6e7c01d0d6e 0x73406f87b10426)))) (q (q (q (w 0x36945bc857f063a 0x245c5f182b719b6 0x386600e887111c6 0x18ec55d840b0709) (w 0x386e0e18d4e9577 0x2db600e8b6d05ed 0x372212fcaf904bd 0x71c17b4af98552)) (q (w 0x8544894dc9860a 0x7a60f48cb09c3b 0x29da658c27f105d 0x16042d34e1f853e) (w 0x7340e38b389c43 0x2442711c20d0426 0x389e0e78e258cfa 0x2ce2714c01d04ce))) (q (q (w 0x7340e3897f00aa 0x9e456782611212 0xc8419a833906ca 0x38a403e87730646) (w 0x1e5c438890d11c6 0x297460d89ff1356 0x242c35e80450d6e 0x73c17e4e29803a)) (q (w 0x19f40c889110222 0x40c0a4831b1c57 0x242c35e80450d6e 0xf2c65f4e2d803a) (w 0x1e5c292897f0d36 0x1af460d8a6f1356 0x2546588b389c5f 0x18c0b189e30022))))) (q (q (q (q (w 0x24344718191032a 0x38bc4848cb190e2 0xd9c17f82fb0222 0x30bc711826504f2) (w 0x2974438890d11c6 0x1af402286b70206 0x84c105801d1216 0x38c610a8913041a)) (q (w 0x994719c1cf15e5 0x38c419a836504f2 0x1adc52e8641116a 0x246448586bd008a) (w 0x103c44d88cd003a 0xc1c092884c9c63 0x3cc0b382fb13c6 0x38d60ca81930222))) (q (q (w 0xd8a717c01d1c5d 0x38bc19a831517fa 0x1f412e8e351212 0x8544898e2d1c62) (w 0x1adc0818e290416 0x103c44d88b5003a 0x242c35e8045119a 0x734090425d9232)) (q (w 0xbfc37e82610e7a 0xd941b186cd04f2 0x33c418e83350672 0x1adc52e8c1b13fe) (w 0x146448446fd803a 0xc64612851f0a4a 0x24340a480e70dfa 0x1adc0818dc910e2)))) (q (q (q (w 0xadc48586bd008a 0x15fa37ec475003a 0x1b3417f87151976 0x83419a833706c6) (w 0x1bf461a8b79042a 0x2f8c3258dc9079e 0x27fc26f81030fee 0xadc60d86b71302)) (q (w 0x243412e891715fe 0x226c45a801d10e2 0x1af402288cd081e 0x25fa12ec9191216) (w 0x8544c246fd93f6 0x1f459f497f803a 0xc6c59a498585fa 0x7433e8e2b1222))) (q (q (w 0x2cd60818a5d0292 0x245259fc01d0d6e 0x204c36e869b10e6 0x19f459a89111006) (w 0xe142bc84cd0786 0xc1c5c185451476 0x3ac091884d174a 0x13e466480a313c6)) (q (w 0x243c4848b3f174e 0x644014807d0d72 0x245227cc1490326 0x21341828d790b26) (w 0x243c47189f905f6 0x204e1d2801d10e2 0x243c0a48bb509f1 0x99451582fa89f3)))))))) (q (q (q (q (q (q (w 0x64403e811110e7 0x4459c4a2b8326 0x53c3d189e303ca 0x1e8e438890d11c6) (w 0xbec088819500c6 0x84c1b2836705fe 0xc847118a2b041a 0x13e46178c1b13fe)) (q (w 0x40c471890d10e2 0x246435c86b714ba 0x22d4207889b04ba 0x16aa59ac8cd003a) (w 0x2ce43d8801b0b02 0x44417d83051bd2 0x2cfe00e807d032a 0x2cfc13282791669))) (q (q (w 0x834711867d1222 0x1cec19082150426 0x30bc4ff8a5d0206 0x238c60d86b7142a) (w 0x190400e8871121a 0x246412e84f90d72 0x233445a840f1136 0x2ff617f82f8966b)) (q (w 0x6541b38b3f0222 0x1f403f827904f6 0x264c4f98b6b04c2 0xc843a287431452) (w 0x29da59fc1cf003a 0x24545a68457189a 0x2d3613c82831606 0x44409189f91099)))) (q (q (q (w 0x28c4f1814f0322 0x27e639389f3014e 0x44417d87a31811 0x27e40ca8193195a) (w 0x233400e872713e6 0x2b2c577842893f3 0x494018836506c6 0x2ce44f181e50f46)) (q (w 0x6540c989b1195a 0x27e4132807d0106 0x74438890d11c6 0x22d448881cf119a) (w 0x226c12e882f169a 0x1f413247a3881e 0x444514819513f3 0x1e8c18f8a910e8a))) (q (q (w 0x2cfc109820d169a 0x238c5d38d05105e 0x74438890f121a 0x233448c84f90c82) (w 0x24440e78b350baa 0x226c45a825d0cfa 0x1f471a47a3881e 0x1d0c51489f316d6)) (q (w 0x73c00e83210e8a 0x243c0c58bb4967f 0x745ae4b4d84ba 0x32c45a68ace96bb) (w 0x9e41b382ff16ba 0x22d448881cf119a 0x33a25a6c40f1136 0xad459c86d309de))))) (q (q (q (q (w 0x2a44008899309df 0x4440b389e30e72 0x6540c989b11c6a 0x74438890d11c6) (w 0x2c5e0318b169963 0x1a6c34c88130709 0x14d4088851f0a66 0x4458b819113a2)) (q (w 0x27cc39d831f09de 0x1c9439389ff14de 0x2d34658807d04ca 0x1e8c59f8213041a) (w 0x175433e8911039e 0x21c4487890d11c6 0x13e435c8641003a 0x103c44d891904ba))) (q (q (w 0x14d659a88cd116a 0x6541b38111146d 0x1e8e130807d04f2 0x99a409c1cf16d6) (w 0x204c57947a38f46 0x1d143a18a2913e6 0x14d448982150642 0x22d400e84f9166a)) (q (w 0x226c320825d119a 0x97a27cc919081e 0xc6418b819300fa 0x278a12fc01d0292) (w 0x5540a78ba71612 0x14d60c8819500c6 0x27cc3c382fb0222 0x2bba409c7271452)))) (q (q (q (w 0x2e9c56584291a0a 0x278c35b81250062 0x26c4567810302a2 0x1f417b81950326) (w 0x204c1308265062a 0x243c33e8911039e 0x22d4604889b003a 0xd941b181ff04f2)) (q (w 0x246435c84f9066a 0x13e6207825d119a 0x64c4ff81490641 0x99c3d1807d0e6a) (w 0x28aa4e8c215003a 0x1adc61781030292 0x320c17e4a37803a 0x1c9c4ff89f316f2))) (q (q (w 0xadc51b4aef8e4a 0x28de48c86b9122e 0x39c24c87530905 0x192c3a387af0a02) (w 0x2b9426f8a6f0afe 0x64451581110e6a 0x9e44fc45018292 0xbfc0888367032a)) (q (w 0x27442808b5d1522 0xadc48c801d146e 0x337a280caff122e 0x84c106830301ce) (w 0xc7470c8be30c96 0x30bc4ff84df0206 0x744bf8c1b0d6e 0x246435c8917056e)))))) (q (q (q (q (q (w 0x39e0e381cd15fe 0x9e44f98bfd06cd 0x7418e8c8d0e86 0x52c5da890893f3) (w 0x28d2515c149121e 0x1b343d783030afe 0x83451586c50da2 0x1f408889f90426)) (q (w 0x238c0a481930322 0x27e615b8871121a 0x13345fb8b610d11 0x147c48485750fa6) (w 0x2024325874709ee 0x1d0c39f8971158a 0x243c48989f916f2 0x13de35c8917056e))) (q (q (w 0x2e7434484e916c1 0x15d42bb8915099a 0x1d1c34b851f0bf2 0x1d0c39f89711012) (w 0x744878215063a 0x140251bc6b9056e 0x245c15b801d15de 0x71c27b80e68a03)) (q (w 0x2c5451b8501039a 0x2bfc48c88b5122e 0x16ec4ee891481cf 0x1a243438ba7099a) (w 0x1f43fb86b7159e 0x336c1328a450206 0x13de00e81cf1026 0x15142e28b9d1229)))) (q (q (q (w 0x1ec42ba85790daa 0x1a1c10a857f099a 0x1fdc1918be30d12 0x1cd452289ff09be) (w 0x243c4868cdb04be 0xce415b801d10e2 0xd9413c84f7066e 0x1ae457f83351812)) (q (w 0x306a12fc919122e 0x320c61a450189be 0x2f8c2bf82150e7a 0x245c15b801d0a02) (w 0x297a280c9190d72 0x28a410a89bb0ee6 0xbe451a87390afe 0x1ec428085350222))) (q (q (w 0x13dc12f81c70daa 0xcdc604836504f2 0x2bfc07383350672 0x74438890d0d72) (w 0x22d448b82b71232 0xadc00e8aee81cf 0x8340f4873c84bf 0x1b4418e81110f5e)) (q (w 0x53436f8ac50322 0x1adc50a81491456 0x7443888e3185e 0x20ba0f4c1cd056e) (w 0x1f404e8c8d0506 0x97427c80e689ef 0x39e207889b119a 0x384212ecd071229))))) (q (q (q (q (w 0x38c24186d10426 0x137c324864d0cbe 0x120e3a9801d1836 0x24242f085411729) (w 0x32f227cc14d00b2 0x9e45f282fb05fe 0x1406190826104ce 0x97229ac1cf003a)) (q (w 0x16a413c85b90b76 0x97600b801f04ca 0x245413282791a0d 0x16ac2dc85bb0036) (w 0x37a43d885810b4e 0x834277825d05f6 0x238c48985350426 0x73c00e8871121a))) (q (q (w 0x7410a85008037 0xc0c12e8b0689df 0xbdc17e8213041a 0x2434471831d1b92) (w 0x9760e7801d10e2 0x244c12e82b70035 0x2974081873b09de 0x1adc50a8dcf13fe)) (q (w 0x97600e81cf1836 0x992277c34b1c2d 0xbf417f8be50676 0x1b0412e8e248677) (w 0xadc19d8cda8a03 0x1984324433b803a 0x14d63d781af0afe 0x1b4406f86430e79)))) (q (q (w 0x83419d81cd0a6a 0x25fc18e8dc90426 0x140448b82b716f2 0x27fc26f8a5d0206) (w 0x238c12e8c1b0d6e 0x233400e8871121a 0x39c207889b116a 0xcee48586c1008a)) (q (w 0x16ec48a82a51a0d 0x183c24045018b72 0x140448a84ef14ee 0xa7c68345018b76) (w 0x16e42dd8501122a 0x204e65782648a03 0x7411e820d04c1 0x146b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,95663820357678),(13,267916089542864409175467266881508070688540511344943151),(14,516155),(17,130868802688602808906743815),(27,84628054184646193696653329),(28,120406858768467),(34,1835103),(35,941344690694856838),(36,8597119583838369095820),(38,38689094494810157191872538),(39,13208386729564038815782),(41,76473487395749536770457777),(43,129207314825355),(47,8117486230121823240336),(48,13023977838920633810992),(55,673463561658729272781293338635),(75,792729752825897095),(76,1040445877024596103),(95,15975159621799385546774),(102,8634112112688173015079),(115,16912957526),(116,16980386008),(126,986399381686542483),(129,3547447),(130,99517346242704),(134,103365905588376),(135,990908476590063756),(149,9335151511563212128465),(151,46528578015425499835378629327546630152),(172,76171255940846431783051471),(182,1058466873409495179),(189,995414277253963912),(195,37783175023969513981272089),(198,10268860558),(203,12618090910408166268950),(211,68915413320611904489603206),(212,94018043199622),(213,12416393279),(214,124804368777350),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(234,499769),(235,10847144907794660253702),(240,95668787273862),(241,126455112851590),(243,76171182131347189529133243),(244,20553794179206031370734759380602015517419386560551),(245,120960977158283),(249,129205167038618),(251,11879637135),(253,16980336842),(260,109411608748178),(263,120409074057386),(267,1135020363647705166),(269,222108463186019),(270,10994736881380184383498),(272,792729753295634571),(274,111225898334040836526579789),(278,1035942277397692616),(279,837765199746654346),(280,70729097265498520043225259),(281,1053944578930204810),(289,1026944424058937486),(290,128452353101016640017219596),(296,990895283994206356),(302,5131766573507237904914144658120751),(303,11179244855614444593190),(310,132502896591014),(311,70729023469513376548593806),(327,1085497268004839597),(336,14020088509202183315548),(339,1139543762471190745),(350,11289920813158069854226),(352,1094478076094660755),(353,103916332540050),(354,133053390684339),(355,133052988022930),(357,511805950012325080320407124920532285849666),(358,38689795655751236521017400),(360,34714767393885933500583382057903757640672481845282),(361,111829918476942290041921591),(370,307039356319764441765379637314),(371,12618090910408166268998),(375,7379494858986439647366),(378,139103322202320),(404,1228939),(405,1253523),(413,123157785264188),(425,4722834908913844338744),(426,139104597401773),(427,9298086833846011830353),(428,623994626325274099663716581544),(436,9335137988668561154249),(442,99516138291340),(443,14794739153262386675778),(453,1855545175863656528),(458,76473487373228242582012104),(459,12027736546106405347334),(460,70730204205267426326708425),(462,8412728724089839624327),(469,120960977551499),(470,70730278001255868624650444),(473,1531967),(476,128108541304966),(477,1139544311153000629),(479,131957033410728),(483,76171292834334579537576138),(484,139104060145845),(487,1693417238075727897),(490,1026924630433398923),(492,12175256455500821782538),(493,262466865186225991416331452422),(518,13208337187767973437478),(519,12483682390),(539,1540283),(548,16980386000),(551,579421832554398342737652990090),(554,1026937277300465809),(559,1026944424863801489),(563,8892357580805304320145),(567,1080987069898670224),(568,8265100726655300206736),(572,16174776465),(576,1139544312226742453),(577,36995687599177359810251337406162824391504540393478),(578,12470512453668838203410),(580,16443211957),(581,12550750362),(590,16175136941),(601,2974031),(602,8412728729038447321295),(604,14630510679),(605,8412728727938130346137),(607,113809252540462),(608,1695883),(611,82469412519982),(623,3416435),(627,1693417239149862968),(630,15034163405),(631,139100905865302),(633,98967590600758),(635,34396675055311184440078650806423117866),(636,7342858731005244608349355343306763),(637,16175112368),(639,139103523545288),(640,9335147005206147686486),(647,73753441132047226266411154),(662,122408351372412926619615298),(663,247617025508246573941046968386),(664,2596388618048186536256528225402902),(666,67133518563449852033142546417290903586),(679,10066550799),(682,100949106403997718168330257),(689,9298194954321929101383),(695,2973999),(697,103367400792108542938767439),(703,194620672491619),(704,194621209395299),(705,16242262243),(706,1040428282691272873),(707,15705358563),(708,16242229475),(709,1049453076279591087),(713,309520375071023889232731373602),(727,129207784546474),(728,279805581965369832403850690582),(734,100949254004974105169363023),(735,2028466291749516073564784185065478),(739,931039717589260245355782144072),(743,131957033582760),(744,128108541313192),(745,8892366575357960495272),(772,2271899778577775247328590166507581),(773,500916249433730844048614312445708524388418),(774,16980517009),(782,9335151511563211866284),(783,1135037413930541228),(784,1135039063399170220),(801,2072633),(803,13651113095330339184727),(808,1135033558256984169),(811,1163291),(821,15053101674829869383732),(824,606663768154312136764727918799),(826,9298240006267967250602),(827,1103514965451964596),(828,13577366650333038239821),(829,102266997989522),(833,7708226811946787223634977770381360),(855,139104597319868),(859,237503102304318),(866,14351864145614343323654),(867,1035941727305842822),(868,14499438098204019736582),(869,13892788359),(870,14315123789751604543522),(871,91277847263391892178780174),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,139104597278907),(876,76171219020334487710736585),(877,3481969),(878,13872460506818700574776),(879,3547451),(880,11437733460926311882774),(881,14499591230488700059682),(883,3252489),(884,2089335797133173826439968242941962),(887,3514641),(888,3547409),(890,3219733),(891,3252501),(893,3318037),(894,15237573608169932406810),(896,3318039),(898,3449113),(899,3514649),(900,3547417),(903,14647165183078376472610),(904,14499591248083033849922),(905,1067481768373346442),(906,3187043),(907,11745312907),(909,12322848430735546228806),(910,16174743697),(911,11031450212346624032774),(912,3187015),(913,14020088508102268911676),(916,166584602312766),(918,2596428235151315378489095767769102),(920,3186995),(921,114363102445713),(923,13577366650333239574576),(925,3449191),(926,38689094494807957900247062),(927,3383611),(928,1026944424931451080),(931,1711436585595797564),(932,1630361895557636173),(933,80273610948675),(934,3219795),(935,1433739),(936,6973711486325084610614),(937,3318099),(938,14942313105852063088706),(939,80273610948709),(940,15052993570294320398402),(941,1035908187906162790),(943,1026942225639629000),(944,1062978718233125003),(945,1089951383434608754),(946,1080944184179867760),(948,1139539913509396685),(949,134706416525492),(952,16175145129),(953,221199),(955,10402971702),(956,3187027),(957,1053922586415644778),(959,130307833077937),(960,31243321877582079523831428445331070963849705832482),(961,16980476124),(963,233105055793214),(965,1163287),(967,12550815898),(968,3416411),(969,8634058125577939419334),(971,3514715),(972,129207382007947),(973,103366643761291),(974,4612122917624927993888),(976,990912328840200339),(977,93702893132807698230100006),(978,11745280145),(979,1053944579265749130),(980,111225898279992691517685777),(981,8707921672960638042284),(982,1035951066040360999),(985,14942313108601580388418),(986,2974055),(987,38689094629935189986885658),(988,1532080),(989,16175169705),(990,120960977100883),(992,1089992070801293514),(993,2292179712603247737977171568050193),(994,114363102478511),(995,287236849716500806075570118703),(996,3481963),(999,132506990485680),(1000,2271889873848535090615370251567138),(1001,1090000317541212365),(1002,114363102478407),(1005,1085496717980573866),(1006,133605428519059),(1007,222109000089699),(1008,1532054),(1010,8892393619499203035336),(1011,1103507267595632840),(1012,93695551328666912121307183),(1016,1532051),(1017,1058466322915647630),(1018,2842959),(1020,8412728726838752960665),(1021,1026944424864219289),(1022,6973698007416066719880),(1023,13577366650333306880080),(1026,1058448728716075162),(1027,96218408689806),(1029,188431),(1030,1532082),(1031,309519165997612314212440637474),(1032,113813011087495),(1033,11142972865314308800526),(1034,1026919683100868776),(1035,125359426871496),(1036,38689205319407381120532512),(1037,8670983144970466771151),(1038,15101239504),(1039,1085495067505197165),(1040,680124364347875382),(1042,9335151511563212128460),(1043,851283146058317978),(1056,684627416971264024),(1057,7674696811760172802190),(1071,1666400589322141778),(1072,129204361674891),(1074,842253403660337206),(1076,846779546095444138),(1077,259998541189180248672323338274),(1079,927821796849270862),(1081,767614100543960663900710682638),(1083,981864992377716826),(1085,255034388509275425107414999082),(1087,1139543212648308937),(1088,125903880405126),(1090,316950433158366405036788400176),(1092,70730278001249820706291850),(1093,73148646153823889913397452),(1095,38689906295679433438584857),(1096,1135006073687965820),(1100,644068078464188462),(1102,123709823770769),(1104,96768768655505),(1105,1058449279075868826),(1106,119861331779730),(1107,1035924132972314758),(1108,1139544860908757171),(1110,120960977551507),(1188,9298248983227028275317),(1199,8264925050529462878257),(1200,132506990739631),(1201,4169401060405654708286),(1202,125359158403281),(1203,113813011112078),(1204,3383655),(1205,12322934001327489499150),(1206,1035951067181686880),(1207,120411087610010),(1208,3449209),(1209,1261583),(1210,114363102445743),(1211,3383599),(1212,3039575),(1213,316947712484917913868309037088),(1214,34155954870293303012827153),(1215,38689574254271261716135983),(1216,227057741840446),(1217,38689463542282721310326809),(1218,93697432896561880404115471),(1219,499761),(1220,4722888952109372784696),(1221,96217602637840),(1222,38689205319405182097276960),(1223,1099006967375610034),(1224,8855473062466563088465),(1225,3481959),(1226,316947410622438425180156444710),(1227,132505044328583),(1228,8670987648019868237962),(1229,1026940026280878283),(1230,3023183),(1231,202868486029374),(1232,316950433232081320439523622968),(1233,1058448728514674830),(1234,91277699689437103546294314),(1235,2535581007247054731934273276076046),(1236,542280306608377477140784988298),(1237,235304079048766),(1238,11812544665),(1239,10134642830),(1240,1204366),(1241,235225534455054903770786086934),(1242,1657386792527454249),(1243,8412710712440176369806),(1244,120960977617043),(1245,91277847263391892245962766),(1246,1035924132972388494),(1247,1711436585125765173),(1248,120410416021643),(1249,1089968428347703312),(1250,16174776489),(1251,37783101309059610951745584),(1252,12483715218),(1253,139104596893867),(1254,1139543212648366288),(1255,139102986125452),(1256,91277847254384693460983846),(1257,1139543212648317130),(1258,12617998514),(1259,123709018415257),(1260,16174743727),(1261,38689094607401247119392793),(1262,132506252411087),(1263,103366106931286),(1264,13892968602),(1265,80273610948694),(1266,8265069165717538734161),(1267,657604169670508590),(1268,3514721),(1269,3481935),(1270,132506252411081),(1271,3514703),(1272,1906744597028558015456429025345550),(1273,3449143),(1274,106389641527148872540094481),(1275,1441849),(1276,168375585789827810811890766104612377984054036934123526),(1277,3383643),(1278,936862533691826311),(1279,3416379),(1280,8929251051358054056050),(1281,138553095848031),(1282,1134987379708313724),(1283,1008886590141939808),(1284,837749804301860922),(1285,837754752641056826),(1286,102264984354874),(1287,20771560723676335863078944001633878050),(1288,1139543762806735053),(1289,1139536065151566031),(1290,230906032537662),(1291,1139536065151492249),(1292,1139536065151606984),(1293,138554573168849),(1294,16980345005),(1295,11342651537),(1296,1026919682966675591),(1297,14630510671),(1298,9334741614168199798801),(1299,70729134154481968390389898),(1300,3481903),(1301,1013357199118000147),(1302,874016801191291753827765051447),(1303,1080977166776803345),(1304,837768498281513023),(1305,2292167327460051336069720675049486),(1306,11142108172536586280998),(1308,13872528067959399579673),(1309,1026944424327389391),(1310,14630510646),(1311,15369715807),(1312,7822338331537795268742),(1313,85221144518735),(1314,3383607),(1315,837749804301860927),(1316,1139513521807245455),(1317,2810167),(1318,16980418780),(1319,3449175),(1320,3383639),(1321,3088727),(1322,981864992377716831),(1323,80273610948662),(1324,12987070831177098764368),(1325,38689094494803559316766734),(1326,3547439),(1328,2810191),(1329,12617900205),(1330,16979976365),(1331,1139536064883155144),(1332,6510288950),(1333,15033114678),(1334,2892119),(1335,3416445),(1336,13892796555),(1337,13893066891),(1338,8264952085322104832046),(1339,98967590600790),(1340,14315123807345938333762),(1341,16980418748),(1342,123708951339183),(1343,14698094739),(1344,12550611091),(1345,102816686686381),(1346,139100771729562),(1347,72846451646456524242059469),(1348,78624410157102),(1349,96217603424395),(1350,102816082477195),(1351,132503769120943),(1353,316941969755201819257287737366),(1354,14698070163),(1355,3383631),(1356,2892111),(1357,2842967),(1358,1896072624640409638),(1359,15033442358),(1360,16980517037),(1361,11745280135),(1362,626471413208890032881827225804),(1363,990912328639307915),(1364,8486484121853924925523),(1365,8929260079443331440723),(1366,1612350795918393382),(1367,1135026960717471834),(1368,12617949337),(1369,126458870636646),(1370,8892393619499202773160),(1371,1482905),(1372,16107962497),(1373,72846193342493848220860592),(1374,1417361),(1375,114363102011446),(1376,113813011087535),(1377,1507509),(1378,3449203),(1379,134702792384664),(1380,11745304711),(1381,12416557208),(1382,119859250413631),(1383,1794190),(1384,1040445877024571527),(1385,1914089222441615402),(1386,1884275),(1387,70730204160225930346872970),(1388,8929287095548503801968),(1389,3383667),(1390,76171219020309195453202601),(1391,1261591),(1392,8634062630277010899082),(1393,1035947767102824487),(1395,1228947),(1396,9298240006267967209642),(1397,12684951606),(1398,102266258841655),(1400,15503081558),(1401,7651246166),(1402,102816753819802),(1403,1794198),(1404,132506722099345),(1405,153521491862228812826698629134),(1406,3514711),(1407,138554706403414),(1408,101716638105752),(1409,1482928),(1410,2028448957264014187361744988487686),(1411,2028404384168011861222355525255174),(1412,13892763783),(1413,1089997561312190569),(1414,9335137998015349260457),(1415,10201784459),(1416,977373487780929670),(1417,10335936647),(1420,2941243),(1421,11437260579115939078166),(1422,14056981996249687916592),(1423,2028466290842674116885172300431366),(1424,936862532081139847),(1425,1666400589322010674),(1426,8301953677456122576942),(1427,2028466291749516060052333485178886),(1428,153522700935622380045549748238),(1429,8633913992245169733770),(1430,316941969902780279295553617942),(1431,67963555842068352477073370509482319890),(1432,1085492868750647503),(1433,2332712330861091518368676564910094),(1435,1085492869623152852),(1436,16616688732438838669006218255830958086),(1437,129207784136843),(1438,128657558978707),(1440,103366643761299),(1441,871547570758171732196060299281),(1442,13208332681418425950255),(1443,1058466322848465038),(1444,72846488503903778604712080),(1445,129207784038539),(1447,2353044269853599608671035514503206),(1448,13872528066311206142008),(1449,14765482132),(1450,1139543212648317098),(1451,1666466560019808306),(1452,1163403),(1453,139102985822269),(1454,18136064262251954405949466),(1455,1139544862318485724),(1457,13651108582383788974135),(1458,1400971),(1459,9335079442422691348680),(1460,644076875631173686),(1461,91277699838055891182370830),(1462,18136064262251954405982246),(1463,139104060407989),(1464,103915594293390),(1465,96218677321870),(1466,120960843423931),(1467,8633913992245169840270),(1468,11585073225236054728730),(1469,13355929156954310008879),(1470,3416427),(1471,284758853980834193189330411567),(1472,139104060145781),(1473,8117486211428514922634),(1474,15101296729),(1475,11208343687),(1476,761188061149233288),(1477,14765744211),(1478,15101239507),(1479,1053968764226060393),(1480,564555066033151200969620537478),(1481,16617114724944771795730637837180223498),(1483,8412526042313250930856),(1484,1085497268072218825),(1485,12617941144),(1486,1085492869623087313),(1487,15101288664),(1488,10335953035),(1489,15101264077),(1490,15101173912),(1491,14631419999),(1492,1026944424931369167),(1493,125359426830543),(1494,10403078286),(1495,15369617503),(1496,927821796849270879),(1497,1507501),(1498,125359426855066),(1499,15101296841),(1500,139104060383445),(1501,125359426863323),(1502,14765162635),(1503,131955220676703),(1504,123708816982164),(1505,2535581007247460636867287574519822),(1506,1139543762470928564),(1507,119858445148206),(1508,119856968753176),(1509,131956025983071),(1510,119310837670022),(1511,7674777865008324853814),(1512,626469297404125666106557399184),(1513,1058466322915647686),(1514,1139544861244612796),(1515,1089974476467503274),(1516,125359426314385),(1517,9298244509318241452204),(1518,4612203984067488104504),(1519,38689205319407381657403424),(1520,101716369547318),(1522,1812127759),(1523,8634067138824709456076),(1524,120409141239986),(1525,626471413208682846405227020459),(1526,132506990739625),(1527,120960976576539),(1528,13356005721448725102666),(1529,316941062101484807716759593010),(1530,227808473316528056540720521230),(1531,1026944424662892697),(1532,76171219020335037466517712),(1533,38689906390261073732845630),(1535,837768498281513018),(1536,114363101986951),(1537,13892763793),(1538,38690238436155800974508092),(1539,84672462856331),(1540,1540153),(1541,12654745688531666354198),(1542,132506722107537),(1543,1058472370229600461),(1544,106390194929471083222999072),(1545,15101296721),(1546,2072760),(1547,99517547561103),(1548,73148424815413553761296596),(1549,228707009282110),(1550,102816753819818),(1551,15975159617400802197518),(1552,2535581007851665260734022372622370),(1553,1532088),(1554,4612203984067756539964),(1555,38690238436163497690366014),(1556,15200693646216236204092),(1557,71032878431577794735104200),(1558,139104060407981),(1559,4722789854223926706202),(1560,123709017530457),(1561,129207784030347),(1562,38689094494809606832078874),(1563,8265082710607321956496),(1564,1139536065151566024),(1565,76171182131347190535807180),(1566,114363102478471),(1567,1693455173307760744),(1568,12617908281),(1569,12616933425),(1570,12618009843415447429145),(1571,4280153588489666625598),(1572,15101198425),(1573,12550815914),(1574,16174940329),(1575,139103993299117),(1576,101716571013289),(1577,1532046),(1578,98416425255046),(1579,8412701700842472407194),(1580,2515308503280075497729613917339700),(1581,1612350795918622790),(1582,114363102478481),(1583,1058460275534053515),(1584,9335142475223274987690),(1585,14698004619),(1586,16617195862012337906097615151594356742),(1587,132506721845329),(1588,2028466291749552967052931537059858),(1589,1441965),(1590,153824246902122092289668271055942659096593),(1591,76473450479738995181469900),(1592,10268844167),(1593,121510666330258),(1594,1139544312226996437),(1595,8707921672962785788108),(1596,12013715603),(1597,788210208669253766),(1598,316947410474810426097557692478),(1599,626454483561325364876195381296),(1600,1139544312227045589),(1601,221207),(1602,103915527143470),(1603,16174768301),(1604,37783101309060161110409278),(1605,13893157003),(1607,1139543212648267957),(1608,8670987639222433071242),(1609,103366642786331),(1610,71032804635591001771557038),(1611,1540145),(1612,102266259095598),(1613,1026919682966675598),(1614,1062978719844114637),(1615,38689574245281106435366974),(1616,69518621698681120282239015),(1617,1058466323519676623),(1618,12987016787981905813536),(1619,9335142504910625865901),(1620,132503702012077),(1621,123709555286215),(1622,1058472370161959051),(1625,132505110978665),(1626,103375480398456633684475911),(1627,1094504467595583690),(1628,6862837375892594237487),(1631,129206173646957),(1632,13097638680886774136866),(1633,114363101438023),(1634,72543814313632103021019278),(1635,6937420966373282454330931436748870),(1636,13892796561),(1637,13892722715),(1638,9335137998015148269772),(1639,1878064824006098994),(1640,13624262795),(1641,14698274955),(1642,14698537105),(1643,38689094494803559316799526),(1644,1035947225267167434),(1645,11437499272096421175334),(1646,1089992070801252557),(1647,29922832695026112912244742),(1648,8929305058264664907793),(1649,842269349196808334),(1650,6937391252185562137352696987500616),(1651,133055739748498),(1653,139100771729578),(1654,767558189680284468151704805398),(1655,981868288160776281),(1656,11585118260682304167978),(1657,132506990731433),(1658,1094477525197996179),(1659,8892375604000980631728),(1660,837765747757408319),(1661,11812577451),(1662,517250467903349935699496375505282796945442),(1663,127007553347719),(1664,8412728729037709107342),(1665,125359426756753),(1666,125358218289247),(1667,1139543212648366256),(1668,1035929630933377194),(1669,282281160255261575416230772770),(1670,100949253964441708053258310),(1671,827014676003563426205791600654),(1672,103364026327180),(1673,6899847980176555196550),(1674,123156980039743),(1675,1139542659670909103),(1676,12550873269),(1677,6789199049178161004692),(1678,1035891143395270710),(1679,833262699832221838),(1680,12550840490),(1681,1058470170803527855),(1682,8670811983991209574535),(1683,1099011915446370482),(1684,1089999768254988454),(1685,68915745429568572125208746),(1686,1139540463198109848),(1687,103365838463119),(1688,9335133493863080468661),(1689,15100256345),(1690,15100223569),(1691,1040428282691043463),(1692,96768768532615),(1693,8634058125027579388042),(1694,70729023428980979902275750),(1695,1053944579802652841),(1696,13577380161132188983344),(1697,7969898747490334834833),(1698,139100771778736),(1699,1139540463399272636),(1700,1139544862318485692),(1701,104576031423286146071388186),(1702,131957033476264),(1703,13355929156955920621615),(1704,12359597778953730048014),(1705,16913268865),(1706,837753099548024890),(1707,63140926257731936747019487634086232098),(1708,13355924648408021327914),(1709,10201276470),(1710,8412566580757278351528),(1711,20771479616320842147974504603294384145),(1712,8855378519866314449039),(1713,123155503587415),(1714,15033630809),(1715,1080981022584717456),(1716,9298212923638247186507),(1717,927825092632322126),(1718,15200693639618629533776),(1719,8634085116382599127127),(1720,8929233021562488823895),(1721,139100570378413),(1722,124806650757288),(1723,96768768655499),(1724,1085492869622997145),(1725,941344690761965702),(1726,284755831186615783449415794710),(1727,128104850071694),(1728,6936818041062713122950),(1729,1053963822531436699),(1730,132503232192566),(1731,1080977166776803382),(1732,98967925956662),(1733,564568667813847565138505597096),(1734,84122774093878),(1735,103366643826731),(1736,8929151952371149840465),(1737,15201153006779278950454),(1738,123157920260185),(1739,1058449279075877039),(1740,132502896590993),(1741,12618090910408098652182),(1742,127005338452137),(1743,8671005662968268054728),(1744,1013428675763576985),(1745,1058472918575866025),(1746,93695994050526330485137430),(1747,38689094571379048176926734),(1748,10201063448),(1749,14832853087),(1750,1053941280395296874),(1751,8412526040113959207050),(1752,927840490828922958),(1753,1035941169227751463),(1754,8265123242997524987979),(1755,12482764847),(1756,8929151935873978343439),(1757,1053944571010342955),(1758,3579091739247529934880),(1759,1008905284121591904),(1760,3579091737048506679328),(1761,564555065922452710034360025104),(1762,12986944728738600452121),(1763,1035926881885814886),(1765,1909594969065898043),(1766,93694038682141518159069203),(1768,747786514374598671367896686606),(1769,109412398870107956040917039),(1770,12617900177),(1771,13825065023),(1772,134704738664600),(1773,12617883793),(1774,100949106390486919353589774),(1775,309519165923775795572653817873),(1776,309520374665155002056405483554),(1777,927826744382840918),(1778,8744598960837414461610),(1779,123315045737123898500644930),(1780,15089887043596923011106),(1781,842258351731556438),(1782,846761402274291851),(1783,11745312913),(1784,1058442681200525451),(1785,1914089222441812010),(1786,76473450484243694521901232),(1787,2028448957264014187374391855513634),(1788,1187979),(1789,187),(1790,37783101309056862575353898),(1791,1085497267669303441),(1792,125359426830481),(1793,11812413526),(1794,70730683680984159992774825),(1795,66498447197165125025235088),(1796,316941062064586814320378339350),(1797,1139534413400842421),(1798,8744783635362990399641),(1799,96768768688143),(1801,990911229328851084),(1802,76473450259040070633119913),(1805,896375582583995310105178890287),(1806,1053889595764498475),(1807,1085466478122434646),(1808,108211921663782136115421222),(1809,2028404386284037923464322595741730),(1810,16308289622),(1811,1094421992142397479),(1817,513457640211603495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b043458e031ac9 0x1fc1444a379216 0x17043878b390e5e 0xbec00b8a370b76) (w 0x74438890d11c6 0x310413c82af039e 0xc54133826104f2 0x28d44b88335003a)) (q (w 0x14047104017839e 0x99a144c6410baa 0x244c10a8c3517ca 0xbf46f487b10512) (w 0x1cec51a801705ee 0x1adc50a8a5d0206 0x74438890d0d82 0x23340e7890b008a))) (q (q (w 0x226c45a833b01ce 0x302466d4017881e 0x7436086b70206 0x5c48b8289866a) (w 0x226c45a88cd039e 0xcec4858045081e 0x1cbe1e78120802f 0xcec00b828915e5)) (q (w 0x233445a80451216 0x28d633686a88513 0x48436a82d5079d 0x1c04241857f0f62) (w 0x37c131823d0a6a 0x21c448688e317ca 0x1adc52e8c1b09be 0xadc61a8a1512e2)))) (q (q (q (w 0x3822090c6c1003a 0x30d42ea812103aa 0x486360801d056e 0x1bfc36682d50e5d) (w 0x26ec00086c5047a 0x238c6d28be501be 0x40c52e8871121a 0x1b0450a89710d6e)) (q (w 0x244c27c81d5003a 0x2df419a8c350242 0xadc00e86c11836 0x198436a40df922e) (w 0x38c2bf864b0f62 0x306c26f85350906 0x302439e40e3803a 0x83429a86d101c6))) (q (q (w 0xadc06f82150426 0x7340e38e25122e 0x1b0460d84df0512 0x74438890d11c6) (w 0x103c44d88b5119a 0xcd4485804501ce 0x18ea00bc0170676 0xf1450c40df8c1e)) (q (w 0x1f42bc857701b2 0x11a42bb4121921e 0xc8464182fa8513 0x1c9439389ff13e6) (w 0x32045ce433b803a 0x2ce2241c60f01be 0x116447a808b0112 0xa0c140882f0242))))) (q (q (q (q (w 0x9e4241891504fa 0x238c19d826704c2 0x74438890f121a 0x2bca090c2b7122e) (w 0x29da27cc8b504ba 0xa7c15284ef0902 0x120e487860f0906 0x291439f89690035)) (q (w 0x1b7200dc2b712ee 0x1fdc325c62d1a6a 0x2454280801b0fae 0xadc48b89130906) (w 0x1b5424f866a8e03 0x1fdc14086dd0d0e 0x2bcc280801b0e02 0x83427c8483122a))) (q (q (w 0x24344898e330242 0x245c157868d10e2 0x274200dc8b5056e 0x38cc090c2150676) (w 0x6e45a82b70036 0x48219dc4a91575 0x245424189131c4e 0xadc48b801b0d7e)) (q (w 0x40c3d1401b916a 0x127e00e812194ba 0x245435f85010c95 0x245c57984f98906) (w 0x1f8c40186b7192e 0x245435f8e33093e 0x245c45a801d0906 0x48445a449f866a)))) (q (q (q (w 0x196407d850e8243 0x2452287c6a901f7 0x1a1c53b85bb053e 0x644287865b0cde) (w 0x7fc2c389b30222 0xd94579867d04f2 0x48440186b706c6 0x747138917116a)) (q (w 0xc5424f8335122e 0xab445a82b70036 0xd941878e1e8243 0xbea325c3631562) (w 0x19bc4f9850f15be 0x7fc13083110e4e 0x19f41b2858704f2 0x192c45a801d06c6))) (q (q (w 0x1afc48a8e33066a 0x6c18a849f0242 0x22d415b8917055a 0x21c5198af28037) (w 0x245441784cd144a 0x9e415282a31b42 0x74604836709de 0x285c47a82ff0243)) (q (w 0xadc4878307109a 0x226c45a88cd0036 0x6e00b80e7081e 0x190445a8e3316d9) (w 0x15d43518364862b 0x15ec26682790bde 0x1fdc2d386dd09f2 0x1ce452286db1326)))))) (q (q (q (q (q (w 0x73c12e850105ee 0x245435f867d1222 0x82c10a89130906 0x97645a801d062a) (w 0x23d417f86410241 0x243c183884d142e 0xbda090c8b504ba 0x97645a801d1c4e)) (q (w 0x73c13084f91c39 0x1adc1b28af304f2 0x40c36d8a290fee 0x7412e8739148a) (w 0x48419a8641116a 0x9e443d891084bb 0x244c10a83650cfa 0x97435f89150906))) (q (q (w 0x48419a88b5003a 0x233409083351812 0x5c073840f1136 0x13bc1b241218036) (w 0x15ec5ab425d935a 0x244c3078b550d4e 0x137c191820b042a 0x204a130c01d13fe)) (q (w 0x740a4819300fa 0x285c0928de2862b 0x34145d34483921e 0x2b2c56382ab17aa) (w 0x1f40ca81930906 0xd940ff827904ca 0x2d7419a826106c6 0x40c51486b7062a)))) (q (q (q (w 0x243c17b87390e6a 0x98644d88b5003a 0x15dc2ba8e0d054d 0x25fc0f444838a6e) (w 0x1b4429a41e9839e 0x26ec109820d01c6 0x1f40a48279186a 0xcd40ca819106ca)) (q (w 0x7a426f8a5d0222 0x288c60d86b70e7a 0x285c47a84831212 0x21c4487890d11c6) (w 0x7340e78917003a 0x745f940e3838e 0x120e22b863c83d3 0x34a224fc4f7122a))) (q (q (w 0x15dc5db8d2d17a2 0x290c29b802d012a 0x81c24f88f5174e 0x9e41b2836709de) (w 0x64403e81491666 0x27cc17c8111032a 0x22d400e831d0e86 0x1b4224fcba5122e)) (q (w 0x2b1417c85350226 0x19840d7411393e6 0x2de451589f90da2 0x84c10681130e86) (w 0x238c0f4849f042a 0x22d400e8871121a 0x29da0f4c84d122e 0x2b2c0ff849f9c16))))) (q (q (q (q (w 0x7a419a836306ca 0x73c0e681c701c6 0x245c45a8261038a 0x97c18a40e39136) (w 0x1b420f4c8b516ba 0x84c10685351456 0x27fc26f831d042a 0x64408882f90e6a)) (q (w 0x21c448688e30292 0x2ac453b425f803a 0x97414f82a509de 0x16dc01680ac84bb) (w 0x18f42c1845708d2 0xd9c2778207161a 0x834089426186ca 0x9e413189bb0426))) (q (q (w 0x18c12e884d04c2 0x4440ca819100fa 0x1d0c51489f305f2 0x244412f831f0e8a) (w 0x7140e781cd038e 0x21c448688e303d2 0x226c48b88b5003a 0x44e07186bf122a)) (q (w 0xd940ff829f093d 0x2454089833506c6 0x48432180e30d7e 0x39c20788cd0036) (w 0x11842334017802e 0x38e10a831c8037 0x1932073c2951c29 0x744c041138afa)))) (q (q (q (w 0x7a62e683848243 0x35212ec3d116f5 0x87c5ed41398272 0x9860548d3684bf) (w 0x2d1218ac5250d31 0x10cc549440f871e 0x9da230c38909a6 0x10e441d44678152)) (q (w 0x24ca24fca2f105a 0x10ec47b44ef8d76 0x13de2b4856d0a4a 0x9ca27cc5251809) (w 0x2c6d7428d851a 0x143e4cf862c8a03 0x265229ac1cf14b5 0xcb22e6c1cf071e))) (q (q (w 0x251450042318462 0x19862dc8c668c97 0x19ae03685e90e25 0x18621c80611949) (w 0x1b5641f85251061 0x1b760e78d511bb9 0x1a1210ec71f0439 0x1baa2c8c5950b22)) (q (w 0xfe430446eb8dce 0x37aa304c6950d32 0x346e1470182b6 0xb6c40a4713800e) (w 0x14f408581808e3f 0x1cbe407862c8a7b 0x103239fc2b7185d 0xe3c2d5440d839e))))))) (q (q (q (q (q (q (w 0xcbe15f832e8e8b 0x1e8e48085f91205 0x301a401c9650301 0x343b2481382a2) (w 0x193243dc00b000e 0x1f4244dc2b708f6 0x5443bd47d1838e 0x18e412b8bda92d3)) (q (w 0x255c2928922932b 0x52c0a686d0933f 0x27462178b269367 0x80c4fcc2470a01) (w 0x288e0e7804e9403 0x20aa512c34f194d 0xd2c6ba4a2b8aaa 0x28ce1528a2f869e))) (q (q (w 0x28de0de834b0c39 0x256a521c29f18d5 0x254a52dc6c30d7a 0x2ac252fc8db042a) (w 0x6f41554a918696 0x8545944abb8372 0x2bbe65c88da95cb 0x2c3648182831059)) (q (w 0x2c561d98db71931 0x376a58bc59b0f55 0x1c43b4b29867e 0x33ca599c00d0016) (w 0x250443d4b358c1e 0x2cfe1c7894c90f7 0x208a599c91f1665 0x15ac6b5843b09ca)))) (q (q (q (w 0x14046754b458ad2 0x1c4e41a8712969b 0x21725abc34f1bb5 0x13944234b5d89ca) (w 0x15a4292835696c3 0x14945ae43578ada 0xaa443d4b6d968a 0x2db41ab4b7b853a)) (q (w 0x2db626b885486af 0x664427852510b9 0x25f447f4b958daa 0x2f46425882d1206) (w 0xb2a5f1c29d06bd 0x6f451242cb8942 0x2f9630787aa944b 0x17ca5f9c4391319))) (q (q (w 0x33bc27b45f387d6 0x2d141ab86d51252 0x13de1a68be286af 0x145a1eac34d07a9) (w 0x10ec41e415d82ba 0x2f744ac46d5920a 0x8544ab4be392b6 0x1c0d34bfd91be)) (q (w 0x19dc1aa41a78016 0x35b230bc34f0c2e 0x311c4b189810d1e 0x2f6a602c4390b76) (w 0x6dc1528c078b96 0x10fc22182ca98cf 0x37045ef8c470fee 0xaaa165c5bb1302))))) (q (q (q (q (w 0xf541af4c6b84a6 0x1cbe397862a87ab 0x16ec22382830c59 0x143e2dd850e9903) (w 0x244a646c9910e6d 0x2d941174ca59ade 0x2d960478c62845f 0x9461a6825106c9)) (q (w 0x1d942dd801d06a5 0x20f2631c75b1412 0x10046c14caf9b72 0x11e01280469963) (w 0xc7a5bdc2a316f5 0x74190431f803a 0xc8e00e83228643 0x1b6218ec01d0639))) (q (q (w 0x744dd46d986fa 0x32e62ae8ddc9377 0x343265dc2dd1a61 0x6f430b4cbd8ab6) (w 0x2a1e1c08a868c2f 0x3682082c1bd0209 0x1aec1124ce9861e 0x155e2ab8c10844b)) (q (w 0x2d0a608c6bf1a81 0x1afc6404b438aa6 0x2ad627d8ab49903 0x329a2a1c5431549) (w 0x744d34aa5837a 0x329e0d28de0934f 0x14d2675c1a31c45 0x7461a453586b6)))) (q (q (q (w 0x19c62ce8670986b 0x2ce2677c01d1ba1 0x1af427c4b398346 0x13600e804c89f3) (w 0x9ba2e6c55d0b99 0xdec1ce426f836e 0x34162ad8da6873b 0x2c52397c6b90e5d)) (q (w 0xdf46bc4b158d6a 0x34a600e8da49a1b 0xc522abc6c10aad 0x156c6a543158d7a) (w 0x38e00e80e28ab7 0x329a2a1c66d0a85 0x1b0c0304ca78b2a 0x268635c89a080c3))) (q (q (w 0x22122acc5591af9 0x13ec19d48858d76 0x13e62a984f88677 0x1b722a9c35b0b99) (w 0x15743c045cd86b6 0x1e0621d84188dbb 0x2222238c37b08e1 0x2b8424884a506fe)) (q (w 0x34b612685009113 0x211a5a6c8151699 0x26ea698c82b0332 0x24924b9c14912e6) (w 0x320649088311902 0x24c2635cc6b06c9 0xc2c6af4d378bf2 0x18a431686690cce)))))) (q (q (q (q (q (w 0x32e2185c6850d16 0x20e26a0c7a9133a 0x297e10a8a5f0506 0x352e2bc881d09e1) (w 0xa826a8cba508da 0x355446642a1963a 0xd4c5ee8650963b 0x151470985748ca3)) (q (w 0xcfc19e864a9abf 0x35be1a48dbe9adb 0x2cda6bccbf70af1 0x360e2ba8d7d89d2) (w 0x1dae2ba876b0d51 0xe662bc83991a95 0x342a6d0c5f91821 0x374c4da89bf0b1e))) (q (q (w 0x10f465c49b58bf2 0xe665d283989b4b 0x35024d3c43d134d 0x95c5744d41887a) (w 0x233426a88d09b4f 0xd4c3288b0a919b 0x244426d88548ca3 0xd661ac8ab49b5f)) (q (w 0x35ee2bc8d7b028d 0x1d52328c65117c5 0x135448c4be3888a 0x26c5674919926e) (w 0x298e1a68a629b73 0x289e1b28d77144d 0x33ee6bb8cfb0465 0x20da6e1c95f1265)))) (q (q (q (w 0x2f8a6e4c94d0506 0x308416844418882 0x269e14189a685a3 0xc725f1ca5d1375) (w 0x9c26e7c3350416 0x13546df4d3d9a7a 0x13544994dd194ee 0xa441b34dd3922a)) (q (w 0x378621c838a9bbb 0x1daa6f1c4cd01d1 0x1aaa6f5c54b06a2 0xd442bb83650efe) (w 0x305c5ac4e038a96 0x37c60488df09c13 0x32e2705c1a915d1 0x29413a4e0d8872))) (q (q (w 0xeae1f283aa9c23 0x14c2049c0931959 0x147428d84750a3e 0x50c588813e8a63) (w 0x44e23d81129623 0x2f945aa82491549 0xe0420187e4954b 0x100e3c9842306f2)) (q (w 0x2f92709c613051d 0x37d270acb550492 0xb6c4544df58d46 0x1ac03186c69153) (w 0x385e20f83ea8d8f 0x2c5e2cb81bf162d 0x220470cc16714e1 0x38760558c7a9103))))) (q (q (q (q (w 0x88664d82210015 0x18da3d0c1630f41 0x11270fc5990b36 0x28c62f4e218aee) (w 0x11429c8e2098bf 0x7ae0b381ea9c43 0x2a9e5208491154d 0x34a2711c0a31481)) (q (w 0x32fa712c11105fe 0x1b6c131862b0416 0x1ac43f787eb14ba 0x150c51d4e278d6a) (w 0x269a2a1c4570896 0x15e402249a7810e 0x2e9c3a085769c53 0x212a715c045175e))) (q (q (w 0x205c2bb4e2d89b6 0x382e0d98e0a9c5f 0x109c61e80a313c5 0x352c2bb8a810ebe) (w 0x28fc7148e2b008a 0x1d7e71084b9002e 0x220653f86cb1101 0x2952600c0a71801)) (q (w 0xe741cc8c5f0fe2 0xdf402289d7002e 0x1d7e5d384b90ebe 0x147261ec1ad1c15) (w 0x382e1f48b4b0caa 0xd9a3afce210ebd 0x15d40224e2183f2 0x147c5ba85749c53)))) (q (q (q (w 0x205c2ba42a18542 0x35740558d1e96eb 0xa0c1b38365178e 0x2f2c00b8a3f04f2) (w 0x11422c882f08ae 0xa8468fc4b90ebe 0x244c00b842d15e6 0x28fc51d84571796)) (q (w 0x1d7c25c8045174e 0xbfc3f442a19406 0xab44ef8363178e 0x12bc3918659066a) (w 0x12e435a851f094a 0xc1c5e447e9947a 0x15d42668bf7138e 0x40c5378d1f0fd2))) (q (q (w 0x161c31387e30fb2 0xa842cf85bb0cfe 0x10b43588a030bf2 0x2f2c4898a3d0896) (w 0x2e9c51f8a3b08ae 0xa863af84b9008a 0x286441284ab1c51 0x112c51f8a3b0542)) (q (w 0x1145d3845108ae 0x49c0ca42a18ebe 0x36ac15047d99362 0x7ac1ff83ec8fd3) (w 0x554150875f0a36 0x27220f5c7e90542 0x128c255898f0f42 0x1144714867d09e2)))))))) (q (q (q (q (q (q (q (w 0xa843af804503d6 0x112c25d48258fd2 0xa8225dc0450ebe 0xa8441284bb1102) (w 0x5544b744bb83d6 0x1fa41508e2909e2 0x1d7c02281eb08a2 0x1b2c2748aa6904b)) (q (w 0x1fa41508e2914fe 0x1d7c0f584510896 0x12ee25d8825008a 0x5a428d841f0325) (w 0x7ac3f482a10976 0x14e45d341eb8ebe 0x2eec02242a1808a 0xa861508ba7175e))) (q (q (w 0x2cec25dcb4b0325 0x209623188168fd3 0x165c61584871035 0x12e41f18c3b078e) (w 0x115c22581eb002e 0x1d7c02282a108a2 0x121e25c8016878f 0x30f4053839f168d)) (q (w 0x16243a083ab115a 0x121c1f18c3b0b2e 0x115c22581eb078e 0x1d7c02282a108a2) (w 0x82c5b58b24878f 0x58467a807d0156 0x114422586b11362 0x2c92243c75f008a)))) (q (q (q (w 0xbc17d89a3039e 0x29540538b090222 0x1f8c52e8103090e 0x1ad43588d1f0c5a) (w 0x29cc228844b085a 0x7ac57985bb116a 0x115c5e584b90c82 0x22d4183875f008a)) (q (w 0x12e41e382a1109a 0xac43eb872e890f 0x389c131864912ee 0x2c94105857b0506) (w 0x107c055833303ce 0x6440c98c5500fa 0x1ad435889e302c2 0x29cc228844b085a))) (q (q (w 0x2f2c50188b5122e 0x116441788e310e2 0xf1c4878a3b092e 0x7ac150804508ae) (w 0x12e42438aff0ebe 0x79c0538c5283cf 0x315a0f3c2a1078e 0x5a41f18c3b0b2e)) (q (w 0x115c22883c703ce 0x1d7c02282a10896 0x1d043fd41e783d6 0x1143af846308ba) (w 0x59c70581928563 0x1f439643c783d6 0x131c0ca8b0d1b66 0xf1c4378c71024a))))) (q (q (q (q (w 0x1ac433e88ff0b76 0x13d43af842d0d6a 0x2ebc1588bbf14fe 0x15e02b81ea8563) (w 0x6441e3c1710281 0xf0402b886f024a 0x15d429987410922 0x29fc15887d317ee)) (q (w 0x1140f381eb0ebe 0x2e9c00b855d175e 0x2ec429c816c80af 0x5a45408191024a) (w 0x79c0f58ba700ae 0x29cc61e4057808a 0x79c36580171502 0x11402b845703d6))) (q (q (w 0x1b2c61e416d8ebe 0x165c25a83ab115a 0x5b425c83e31876 0x79c02b844b08ae) (w 0x15e0f5875f008a 0x15c29b8a4d1775 0x243c61c416d808a 0x114150875f08a2)) (q (w 0x1b5a0f3c4b900ae 0x28ec50c81e70956 0x15c25c890f002e 0x1d7c02282a108a2) (w 0x1ae44ad404582da 0xc1c42b40578d7e 0x79e4c3872282db 0x17842ad83190e45)))) (q (q (q (w 0x26043e487971012 0x1aec00e8dcb1356 0x1cda0f5c0450bf2 0x27b440b41e783ce) (w 0xde41bd85508543 0x73c39482668563 0xaa45814319808a 0x7ae1e881ea8757)) (q (w 0x121e18281cb05f5 0x1dea25cc08f0ef5 0x3d433d45339bf2 0x1576124822e8aa3) (w 0x24ca090c0450241 0x17e412e46b19a6e 0x23dc21c89248d6b 0x1cb61878ddc8e53))) (q (q (w 0x1d7e55b8a631aea 0x15e23e9c3d117e1 0x183c3e7446588ca 0x1fee35f89528fc7) (w 0x36fa40dc6c111f1 0xa9414f882f8d82 0x21c63608930909b 0x1141898c99042a)) (q (w 0x2206360891a8627 0x22b630d829f0c7d 0x32a24b7c35114f5 0x73c414497785fe) (w 0x6dc60349c7906e 0x25e0ef809693bf 0x6b2501c29906c9 0x1e8c2ef415782ae)))))) (q (q (q (q (q (w 0x55a3d1c9071202 0x1ac449b415782b6 0x25340e788c282b7 0x296c27789368d63) (w 0x1145e888f889df 0x1ede02287b6947b 0x130a4bdc04512f5 0x1142b644c3808a)) (q (w 0x15a602285688adb 0x141a284c0450a11 0x1142824507808a 0x15ae022856a8a0b) (w 0x13222b3c0450acd 0x11426544c9808a 0x131602284c48997 0x1062285c0450a15))) (q (q (w 0x11420d4419808a 0x105e02284168837 0x2f7a20ec0450839 0x1144fa4a3f808a) (w 0x29560228bdc93eb 0x276a39ec0450e79 0x1144c049db808a 0x262602289889303)) (q (w 0x285235bc0450d6d 0x11460d4a15808a 0x26ae02289aa94b7 0x223a3c3c0450f0d) (w 0x114597488f808a 0x2a9e0228c3494e7 0x1c6a57fc045198d 0x114009471b808a)))) (q (q (q (w 0x2c960228ce48027 0x32224c6c0451319 0x1145fd4b2f808a 0x25f6022897c9697) (w 0x311a40cc0451031 0x1146874b6b808a 0x27c602289f0974f 0x32625d7c045184d)) (q (w 0x1146124bb1808a 0x2efe0228c2e9777 0x377a5e3c0451b89 0x1146e04bc9808a) (w 0x2f460228dbc9797 0x37f25eec0451b95 0x1144bf4bdf808a 0x2216022888492ff))) (q (q (w 0x14d25fdc04519ad 0x1142e64535808a 0x136022804c8b9b 0x1cfa5a2c0451689) (w 0x114165473f808a 0x194602286508597 0x3012166c0450599 0x1143c04c05808a)) (q (w 0x301e0228c628f03 0xd4a1abc04506ad 0x1145f94353808a 0x143e022850e97e7) (w 0x205a022c0450a61 0x1322298c577128a 0x302c2624c1b95fa 0xa640094c0b8d66))))) (q (q (q (q (w 0x7fc30f863e984b 0x2fc3c64c27836e 0xae01581e2817f 0x30ae2928acf124d) (w 0x30be1e8821513e1 0x1d8a61ac33b0af1 0x204c6388191029e 0x25404787629877)) (q (w 0x159c4c0879e988f 0x1aa2631c42d18af 0x14f42484c8985c2 0x32664f485668a7b) (w 0x331e36084d518ad 0x1244292815d124d 0x2ef41a8810b12ba 0x245c663851f030a))) (q (q (w 0x66436a885b162a 0x284051805d00ce 0x37e45ac8151107a 0x48c3b14cd78012) (w 0x32245cd4ce5824a 0x347e60a8d0f86a2 0x30ae28f8c2b12ba 0x253c0c480d10131)) (q (w 0xd945cd82cd05be 0x11e44ac8c1505fe 0xf2c37e879e9a6f 0x264216842b178e) (w 0x1b0c18382cd129e 0x34dc4ae8963120a 0x25643618963120a 0x524493885b08f2)))) (q (q (q (w 0x245c6b88acf118a 0x54c46e801d0abe 0x2e2432546fd8326 0x2e261a6834902e6) (w 0x5d43618c6301a9 0x2e2423c86fd12b2 0x23746b8801d1856 0x9c0188153122e)) (q (w 0x157c62387630326 0x339442d8199107a 0x31c1b246fd99ae 0x1a6a615c17f178f) (w 0x202463185b9103e 0x26044ac830706a6 0x257415186bd12c6 0xd341a483510c96))) (q (q (w 0x22ac1ad8c2b066a 0x30ae66489050136 0x25742928519124d 0x30ac28f818306a2) (w 0x245c46281931ae2 0x1bf407b80eb01e6 0x339442d8199107a 0x192a37ec55f19ae)) (q (w 0xc343254c2b8546 0x64266bc30f18c7 0x149462b4d378dfa 0x5144ae84cd0d7a) (w 0x32fc4aa4145982a 0x26ec31583cb0416 0x29743eb878104c6 0x1adc4c0828313de))))))) (q (q (q (q (q (q (w 0x290c36089591356 0x241436a814519ae 0x29c012801d1156 0x2374493883d014a) (w 0x54c0aa8c3b0ec6 0x654031807d029e 0x6520a2c6fd1a6e 0x30ee0c8814f188e)) (q (w 0x51442d8199107a 0x30ac1b341458dfa 0x5fa37ecabd1586 0x98a615c0c706ba) (w 0xbec3878ceb04fa 0x1cf45148103055e 0xd6c35d8bdd0d6e 0x32fe0be80da98af))) (q (q (w 0x237269bc4690512 0x34dc1a0895918ae 0x192c4ae81e5040a 0x30ac1b28b0306a2) (w 0x311c45580eb118a 0x250c03e818b0136 0x44455e888d11e2 0x4ba615c6fd05fe)) (q (w 0x170c262803b08ee 0x1c1c57e82b50b8a 0x1afc4d5873d06a6 0x2e6c26d89590592) (w 0x744628b8908f2 0x1d8c46e8011004e 0x26c46298917124e 0xbfc6158193159e)))) (q (q (q (w 0x1bdc61d81110dfa 0x6746fc870d0dce 0x2bc42d8145126a 0x6760ba80d4825f) (w 0x33f2373c0d10311 0x744c089891012 0x192c37bc8dd03ca 0xd8c19a834d0682)) (q (w 0x1bf644688f11586 0xd241a086f70621 0xc1c44688f1066a 0x142237bc85b118a) (w 0x26ac3db87970b7e 0x52446e8011003a 0x24140c98c530ec6 0x4144ba8c171c12))) (q (q (w 0x1bdc1b28b9b1576 0x1bf4493888d1286 0xe9429c88c5060e 0x25743118057102e) (w 0x15dc28f89450a96 0x51449a885b025e 0x15dc40b8917076e 0x13340a28935128a)) (q (w 0x34e41a48c9a8def 0x654256812700be 0x2ac2258a3b1362 0xef46a88a6312ca) (w 0x188c0978145126a 0x2572225c9450dee 0x18ac39785f71772 0x26044c482cf0fae))))) (q (q (q (q (w 0x125c462830713b6 0x223447884f10d7e 0xef421684cd10b6 0x112c45582830dee) (w 0xb3e48b812f107a 0x2372225c5f112a9 0xb3c256801d16a6 0x1bdc4b283bd09e2)) (q (w 0x33ac17d42cf928a 0x276c35b804d0206 0x4a37bc119003a 0xbfc0fc86f71c22) (w 0xa9435c8367118a 0x74325895d0ec6 0xd241a88149029e 0x17c5c188dd066a))) (q (q (w 0x2e942568bbd16a6 0x250c4a28b37122e 0xb3c4ac8a4311e2 0x216c0978145126a) (w 0x1bf6152833a8def 0x99434d82390fa1 0xd4c52e880904c6 0x32bc29a86b71302)) (q (w 0xd6c35c888d1286 0x265c64587628473 0x22ac31b85f70472 0x41458182790532) (w 0xc1c37e864b0592 0xe941db83c3118a 0x15c42a5881712ba 0x256452186f70a3e)))) (q (q (q (w 0x24d44a284cd059e 0x8e642d812f028a 0x98c1e5820b0be1 0x28e448b42cf8832) (w 0x18ac3d485c50b26 0x205c1d2888d11e2 0x152c4ae86bb128a 0xd9419a8d568ae3)) (q (w 0xc1c2b88279050e 0x1f5c3fb8809118a 0x20f444688f11302 0x251440b83a50a3e) (w 0x24d42a5895d0d76 0x2372143c905028a 0xa1c2b8c01d0766 0xa84216845112b2))) (q (q (w 0x8e42ba8579102e 0x51449a8945025e 0x3434298412f90b6 0x8e60978145126a) (w 0x50e0a181251af5 0x8e45ce84e916e9 0x51449a89451a1a 0xf1c2ba4239825e)) (q (w 0x2574442844a850f 0x25944cd876b12b2 0x10b4023828709d2 0x6ac0db81bd128a) (w 0x91c12982790322 0x51449a8195025e 0x170c50743c78472 0xd4c4c4849b0b8a)))))) (q (q (q (q (q (w 0xfc449387b712ba 0x2fdc3a0851f1432 0x15e44eb8577099a 0x5241a68365078e) (w 0x23c44a189450322 0x8d40a28935111a 0x4bc35f81ab05fe 0xd921e3c23912b2)) (q (w 0x6f41a7861700a6 0x23740b281f280a7 0x22ac0e681c71672 0x25740f3895510c2) (w 0x202417d81c500a6 0x1adc4c081030fae 0x15e428f842d0e7a 0x339409d804b0aea))) (q (q (w 0x231435f83c70222 0x23c44a182ff0356 0x25640978145126a 0x12e5d982350472) (w 0x2fdc09b85491779 0x2e8438b82ab19d2 0x335c1b3894502a2 0x8e40a289350096)) (q (w 0x5ea029c12f19ca 0x15d42bc8ce9008e 0x4fc01282ee808f 0x1ff209dc64b05c6) (w 0x11c275813b0402 0xd8c02981950322 0x24d40258cd706ce 0x10da023c12f028a)))) (q (q (q (w 0x854553404b868e 0x4be1ff8e1680a7 0x4ee1de83b717a5 0x51628587f50831) (w 0x5ac0f9c0f715c1 0x19745298a3882d7 0x2dcc00542399b36 0x1062171c22719c6)) (q (w 0x2a643c042ef933a 0xef6359843b0ad6 0xf1e65c8a610ae5 0x1322298c47b0f6d) (w 0x11ec28546f79496 0x1dae16e86a88dfb 0x1f46127825501b5 0xfaa3fac219164d))) (q (q (w 0x1c5c847fd8802 0x30745eb49758016 0x266e15b88da932f 0x2fe08c80bf0989) (w 0x1acc0e782b7169d 0x90411d8320933b 0x28462a38a10941f 0x30e2529c2b71815)) (q (w 0x186c6164b4f93da 0x235c29a88ae96a7 0x11ec2654b7399de 0xe1453387a096eb) (w 0x2e263078d468f43 0x2e462f683ff18ed 0x16925d0c6db0f0d 0xa321c6c581071a))))) (q (q (q (q (w 0x2bf4265428d8446 0x302e6678a5a97a7 0x34ac1b34c1788f6 0x21a6114829910d2) (w 0xd8a615c3e30a39 0x30b600b833d1a32 0x30b453b82a30f71 0x1e1a3dcc0171652)) (q (w 0x2c4c6294ad395a6 0x278a594c01702a6 0x5c5948a810f36 0x7fc4878b9b13f2) (w 0x49a3cdc36506c6 0xc343808191020a 0x2ca43dc83630f36 0x5e00b8341002e))) (q (q (w 0x1c0668688171b05 0x200a3cdc5250ad1 0x172c31e47b98192 0xb601683a09007) (w 0x30a24f1c7c90f0d 0x1aee2fc86bb1302 0x9c2540c34306c9 0xcb2015c2730056)) (q (w 0xafe15f8b29867a 0x1192614c4470ad5 0x117e22f8a1909d6 0x119a232c4390ad9) (w 0xed40164c2d83be 0x76c40182750b6e 0x37945ed402d8b96 0x31441b343b58c72)))) (q (q (q (w 0x26aa61cc2990056 0x265c1b14c5793de 0x16dc0fb84289917 0x1fdc61f836283ef) (w 0xf445694c3f9302 0xab46c7831895a7 0x333e0e789f305ee 0x25de156897705ed)) (q (w 0xed20afc15f0f1d 0x183c355425f84be 0x231c70183510a96 0x2a7c35f88c30d72) (w 0x1e3e19d8576876b 0xeb61c287410759 0xeb61d687410ae9 0x338e00e83b3115d))) (q (q (w 0x2bba200c4010845 0x297e132826714be 0x1d6626784d30eb1 0x2d4635f8b51117d) (w 0x27e267ecc570b79 0x34661b2836303fe 0x34ae33e85830b6d 0x135c2b68a6d032d)) (q (w 0x18d46bf83be9a6f 0x5a44d446358b6e 0x356c16649a98156 0x2b0c45f82ff076a) (w 0xa6451086351186 0x10ac4d48d3b0bd6 0x34e44fe8ce308ce 0x22f4092802f0062))))))))) (q (q (q (q (q (q (q (q (w 0x6544f080030156 0x2ac0c987770156 0x26a660d89aa88cf 0x12345704c1b871e) (w 0xd9c17f823895c3 0x4142798291076a 0x37bc2a588c714c6 0x5c6c688450222)) (q (w 0x29438b8a570322 0x22f45da88b70326 0x15dc20481809a77 0x356c60d4d579706) (w 0x357633e88bf076a 0x5c6ab8d3b118a 0x295c0888d8d01d6 0x1c5c6f78191014a))) (q (q (w 0x338c23388b30326 0x35766ae80169a77 0x366c52783b51429 0x44400b8d5d118a) (w 0x2b2445b8195108a 0x34ec3bb8155014a 0x34ee67184671166 0x2bf467183b51355)) (q (w 0x26326aec8451b36 0x20a421d8ce3076a 0x22e423388b31b72 0x279c5674d7b9a76) (w 0x279e4228a7f1592 0x34ec45c825b0332 0x35ec27289e69b1f 0x96c6dc88291b1e)))) (q (q (q (w 0x6424f3cd3b1172 0x1ddc38b8d7b9b1a 0x2943bb4dab9592 0x36e608881950322) (w 0x279c45b8dab1aba 0x2a642b349e7802e 0x22640c945bd8b7a 0x2b8445b87510b7a)) (q (w 0x33d416082291182 0xed412d800902c2 0x22fc69d8a6b1172 0x119c45988c50cfa) (w 0x1f822dec9e7116a 0x89c13a8a57005e 0x20a44618d990536 0x96c44c843b0872))) (q (q (w 0x34ec45c84671166 0x2a8c52b47e18b7a 0x1d4421b45bd8b7a 0x16f23a8c3b5165a) (w 0x1d4408885bd951a 0x34ec53588b9116e 0x231433e88bf071e 0x279c45a84671166)) (q (w 0x363c4c547518fc2 0x5a42de81111526 0x22e41da87e10ea2 0x22fc1c78d3b14d6) (w 0x119c45988c50cfa 0x2b3a2dec9e7116a 0x1f8665c875180fa 0xed42338c1b1165))))) (q (q (q (q (w 0x29ac33e88bf116a 0x7469d89e7118a 0xed66dc85bd115e 0x1d02233c65d175d) (w 0x278c2f145bd88c6 0x95c351861e9133 0x134426c8df68d47 0x1a9c32d8b6b0d0e)) (q (w 0x1f242f0815b0bf6 0x25b44c087870fee 0x93455a89331572 0x6dc1058249048e) (w 0x24ac43c88e7046a 0x19f4497890b1172 0x56a2fdc931003a 0x25b460886871702))) (q (q (w 0x262e33e892f1266 0x227c10a81cf17f5 0x9e4129898b051e 0x1fdc3eb8c091172) (w 0x24c433e892f1302 0x202c17d428f803a 0x227c10a81cf0632 0x1adc081828f0056)) (q (w 0x17ec00e88b9036e 0x24bc4688c090796 0x2ad2147c9310cfa 0x354c55c861b053e) (w 0x2ce2405c67d036e 0x1341c9828100a2 0xc644bf8aad17f6 0x227c4998215039e)))) (q (q (q (w 0x93c12b802b156a 0x2854147873b066a 0x6dc468801d0bf6 0xf2c49588e7046a) (w 0x19f4497890b1172 0xa066fd880b1262 0x9c40e28adf05f9 0x25fc08181490026)) (q (w 0xadc00e86b70e7e 0xa3c1a78d52851f 0x92419f88d11172 0x24d44988335049e) (w 0x289455c498b8502 0x262c1b249e39aa6 0x1cf425b8b2293cf 0x302415b84b794aa))) (q (q (w 0x296c26f890b1172 0x24dc5eb88d1003a 0x24d412986770d4e 0x262c4f3824713c6) (w 0x1922140c1bd0502 0x296c49b84df0cba 0xcb415689e3178a 0x56a4c5c641037a)) (q (w 0x1a9c5be8d4f053e 0x6f44f1867714b6 0x94c123898b11a2 0x262e4988641049e) (w 0x103c1c3842b11f1 0x73c4c9807d0b56 0x22e448587870a6a 0x24d433e880b125e)))))) (q (q (q (q (q (w 0x262e13c82811316 0x1a9c60484b7126d 0x234415b86771216 0x22e40de864117ae) (w 0x24ca25bca5b09be 0x26942ec8c11053e 0x12dc49a867d125e 0x9e43c386db1452)) (q (w 0x22e41238253049e 0x24c444f8d151316 0x94c40589e284a7 0x12de1b282538516) (w 0x278c498828f1171 0x92419a864104a6 0xcfc5eb428f896e 0xa3c4688641037a))) (q (q (w 0x2c8c15689d4867f 0x137c49b891b08f6 0x3f41638be8896f 0x2f1452d890b096e) (w 0x93410f8d150c82 0x23444f1833f0492 0xa040de8641051e 0x1f406b895e81fb)) (q (w 0x2cbc18c8bfb085a 0x35e44f8d15039e 0x121c147c4bd1559 0x1ecc67881af0396) (w 0x264c16689ff0206 0x296c35b8b2f07e6 0x742fd8bdd1812 0x92c06b821f11a2)))) (q (q (q (w 0x239c11a820b0492 0x202c129892b10f2 0x24c4497890b1172 0x3f449a867d12da) (w 0x2ab43ea88f881af 0x2cbc4c9842d081a 0x227c68a81cf0f0e 0xa040db80d70056)) (q (w 0x242c45c880b04a6 0x19f44b68931125e 0x99a06bc0fd126a 0x10b403e86270bb2) (w 0x23e41c384230856 0x264c20685a7155a 0x73c3c386db1452 0x30fa125c89f1a2a))) (q (q (w 0x87c32d88d1003a 0x92c01582491396 0x6dc4b680d7126e 0x22e440582530502) (w 0x24d433e892f1216 0x333a06bc93101fa 0x8544688ca905fe 0xe1c215807d04ce)) (q (w 0x73c20685a911f2 0xcfe4bb832c8497 0x38408e80550d89 0xbdc18c85e10d9a) (w 0x302410a89bf05f6 0x92c2e0833f11a2 0x2df451489930206 0x1e1c35b8a151012))))) (q (q (q (q (w 0x34540e7898114b6 0x93449b802b113e 0x2ad430d85f704ae 0x22e448580d71266) (w 0x24d433e880b125e 0x239c11a81b701fa 0xa04498892b10f2 0xadc55340d784a6)) (q (w 0x13245258d2881fb 0x237408c8d368497 0x93646788d1108e 0x23744aa821517f5) (w 0xa06177862a84a7 0xd8c0ff82e10c95 0x80c4e642ef86ca 0xf8c4b3433f81be))) (q (q (w 0x305457a8d18896f 0xd1e0a983470662 0x34622e0c20b13e1 0x4ba2ecc36305ae) (w 0x13ac1ca412f80ce 0xcfc492439589d2 0xcea19fc42d088e 0x44c47a433b92ca)) (q (w 0x23dc482890111fe 0x28fc01c84c48bf7 0x2dd201cca15149e 0x2aac2624677871e) (w 0x279449947d59836 0x8a42f7490b893e 0x259e36088d092bf 0x10f420d43138626)))) (q (q (q (w 0x262e14b836692ef 0x3cc0188b5918f5 0x2b0405589e1032a 0x273608c84c89397) (w 0xbc58449d589ae 0x741f389e39412 0x1ac0178a0893cf 0x2ac00e89e1032a)) (q (w 0x2b0c1a48e069497 0x9dc03687a707be 0x235464d828b1496 0xf7e00e82970156) (w 0x1e9e0558bad13c1 0x235464d810507bd 0xf7e00e82970156 0x2ac46a81051935))) (q (q (w 0x235a525c01d052e 0x18b42dc85b70b76 0x1b6c01889fd085a 0x9dc3ca81950bd6) (w 0x233c50489e70a12 0x524288806b1962 0xf7c28f8a4b13c2 0x1acc13c829911b6)) (q (w 0xf7e00e83cb0156 0x1b413a801d13c5 0x1e9c05583df04e6 0x1b66eb89cb0766) (w 0xd6c03683b31129 0x1b1a036cce3003a 0xffc21443df8006 0x1afc43d46c78856))))))) (q (q (q (q (q (q (w 0x225635c88908f2b 0x20ca4e5c6b912b9 0xda450c49e38d82 0x387c50982f50aee) (w 0xcf444a436988ae 0x292e22b8e1e93cf 0x3182546c53f19b9 0x7a467b4a93837a)) (q (w 0x2a6626a856883d3 0x3062555c4d50ad9 0x18f2255c5750956 0x166c6964adf9662) (w 0xa8c187835e95c3 0x2dd65b2877a95eb 0x2692543c37f150d 0x1b0c61449a586b6))) (q (q (w 0x1af635e879a9703 0x1b2232c6c308c9 0x74572479b97ea 0x5ae004816a95cb) (w 0xcea1dec3bd00d9 0xd0c4f3433b89f6 0x2eb670f8bf893cf 0x351a3f2ce1f0fc9)) (q (w 0x1f0c0364bc594f6 0x2f0e5e1806c8f87 0x25ea2d8c5b100d9 0x81c613497b8d82) (w 0x2fd600e8c2e97d3 0x143a11cc6b90471 0x594171450f8d7e 0xb614a802c85c7)))) (q (q (q (w 0x19425fcc6c31809 0x1afc185465180ae 0x301622c8c5c8617 0xb321cec37d0739) (w 0xd6c18c42cd8d7e 0x119e35c84668633 0xb8a361c6c317e5 0xc3400342e38142)) (q (w 0x13544bd4bf3861e 0x2a0e5658a829833 0x309e2f0856f04cd 0x2f9a614c0871971) (w 0x2cdc22e84a3199a 0x24a25f3c2f5149a 0x1ae441f4c2f8d72 0xeee1a583ba987f))) (q (q (w 0x2dc61458b7106c9 0x2d3262ec6b911bd 0x2c8a5a6c34314f6 0x1afc46d4c6188f6) (w 0x32c6043883a9953 0x213a667cc571b49 0x15ac26b8b5d0a4a 0x188463b456b8ada)) (q (w 0x18ec500863696bb 0x16be2d786111722 0xaa500c3071311 0x35a4494402b8446) (w 0x24c40ad8ad29723 0x13be277891b11f2 0x27922d7c5af18dd 0x10624f2c41912d6))))) (q (q (q (q (w 0x149448344b38966 0xe3c2614cdd91ee 0x146c673851c99eb 0x16420983da99cf) (w 0x2c8c070801f07e6 0x2b6c26285050a0e 0x149423d8a5113f6 0x2b842fa43db89aa)) (q (w 0x10b467f49fb8bda 0x17ac134863495b7 0x2b8659f890284d3 0x131445f811910a9) (w 0x11d42624b3f99ea 0x34b621c88da9a2b 0x7a269bc4d5002d 0x11ec4474d3b8a8a))) (q (q (w 0x2f846ad8b509a9f 0xa0c2e64d5d85fe 0xc56b45cd810e 0xf2c1e8844a95af) (w 0x35a61e884188897 0x363e1c7857d18b5 0x1323ffc5f90ffd 0xa944014d99842a)) (q (w 0x2de45ad82d29007 0x2e6a5adc4df13fe 0x305c4824dab86a2 0x253247ac8f511ee) (w 0x256449289530226 0x363c4904113922a 0x302a484c9231212 0x305e23d85311926)))) (q (q (q (w 0xefe6a683bf0af1 0xc623b5c2e10ed5 0x3732649c2130112 0x33b42624d4d8236) (w 0x28d2522ca51148a 0x95c6df454d8a9a 0x34744604a3585ba 0x347626a898c99db)) (q (w 0x9dc453803315ad 0x8544d240338156 0x328c09d838495af 0x176c39d840e8277) (w 0x315c20e8319142a 0x327463745db871e 0x12f417d4c6f8c1e 0x16043d88de906a6))) (q (q (w 0x40c3c389930b4e 0xcf419744bd8d6e 0x2efc675804c865f 0x1c63758070867b) (w 0x63a375c525198d 0x2b3a64ec095024a 0x2772589c1551626 0x173e2e785d10786)) (q (w 0x24744a186471219 0x20fa2cac5950b1e 0x2552323c83118c2 0x24364a7895d1b42) (w 0x24464888aab125d 0x2c8248ecafd0989 0x102c0c24aab8052 0x1d8203cc07904b2)))))) (q (q (q (q (q (w 0x3cc615418587ce 0x369c2f7425981ee 0x141e54d85068817 0x121c0e5828f06a5) (w 0x1adc08185bb060a 0x1fe42ba428f8d7e 0x11ec52944878aee 0xb8c11388268ec3)) (q (w 0x21c6b442279b02 0xd241a6800c85c7 0x198c2bf8b4a8ff3 0xf443688b1f0f5e) (w 0x2db449743d387a6 0x1c5c0528a088cc7 0x29b42b948278326 0x2a6e5768ce294a7))) (q (q (w 0xba40cb89791645 0x3262174c47b05e2 0x26843fb880107b6 0x233432e82e90d12) (w 0x5c292855f0d66 0xba600e88af10ce 0x235c33e801d11ba 0xbc62ea801d0766)) (q (w 0x293c58f811d0995 0xf1c3b784cf09a6 0x1b41c7879b1972 0x296458f43c788f6) (w 0x2a5c3c8879f0a0a 0x29621edc5250eda 0xf3458f875914a6 0x1b41c783db082e)))) (q (q (q (w 0x29b42b343cd88f6 0x1b4c1e684d30ae6 0x10ec1e380850102 0x206292806d0d66) (w 0x78a042c5d505d1 0xa5c04d82751c42 0x29cc3d842e9800a 0x2cb43cf8581152e)) (q (w 0xe3c3598567145a 0x10ec46683c780da 0x37404282e91056 0x14942af8b150baa) (w 0x22bc46488670b3e 0x1b41788017003a 0x46c04083c6810b 0x1acc21d88cd165a))) (q (q (w 0x219c292855f0baa 0x7445788c911a6 0x1b41788017071e 0x7645818bfe8103) (w 0xa346f88275148e 0x33e4040882b052e 0xecc58a801d010a 0x64c4d88a0a8103)) (q (w 0x8e2042c01d0766 0x5c561884705fe 0x21469c8a211592 0x44446a867d11ba) (w 0x7458a83b3032a 0xbfc2d888da810b 0x2b2456182991aaa 0x8ac0d48d391442))))) (q (q (q (q (w 0x21446b8017137a 0x23540ca89b10222 0x21600e8b150766 0xa6446d85bb1a81) (w 0x34ec0c041d984f2 0x6442d880eb11b6 0x2e940a7811900f6 0x2b2c18888471aaa)) (q (w 0xd9c58182ff0356 0x19f446b801703b2 0x22bc46a806d0d66 0x211a0ecc01d1056) (w 0x22bc0d58017030e 0x28467c81d911ba 0x2344042807d0136 0x2c5404083b3003a))) (q (q (w 0xd8c14887f88103 0x33e446a808106ce 0x2c541d9801d010a 0x2165618bfe8103) (w 0x7458a82910516 0x2c0c5cb418786ce 0x76646a82991a7e 0x2c540408d3f1601)) (q (w 0x49a11cc1870356 0x6544d8827703be 0x2f0c3e1807d0416 0x8e413c82971056) (w 0x236c2fc85b111ae 0x2c74423811903b2 0xbfc0d58acb002e 0x7445788d9030e)))) (q (q (q (w 0xecc040c081162a 0x321c1038b96830f 0x97c27d83671606 0x2f2c2218de683b3) (w 0x322c46e4239947e 0x22ac325825d0692 0x36444e182a3053a 0x1b6c13c862b1792)) (q (w 0x82c20887870f92 0x97e2b885f915a6 0x4c2c28b850ca1 0x2374325851f04ba) (w 0xcd41a0834d0e46 0x2c0c1b3836505fe 0x17e4569820b04be 0x296c53787870f92))) (q (q (w 0x272c4ae89590ae2 0x22142e18c6c84bf 0x10b4266868b0cd2 0x22742bb8575107a) (w 0x147c294852703ca 0xd3439186bb0c96 0xd9c1b282ff066a 0x250c478888d1606)) (q (w 0x28544b88a5b14de 0xbc64ae89cb0ae2 0x205c486839b03ed 0x18a421685b90aee) (w 0x241417882790c56 0x17542c1894504be 0x15c43c386db0bf2 0x97e4ae89591396)))))))) (q (q (q (q (q (q (w 0x1d242f08211194d 0x16ec2e1852f07ea 0xd0435d88dd0942 0x9e40f88365066a) (w 0x10b44428b2f03ce 0x97c49385390aee 0x296c36d87c914de 0x250c47885710f0e)) (q (w 0x25642fc89cb0abe 0x11dc64f41e792ba 0x156a0f8c1870a4e 0x4440a487d51862) (w 0x107403e81950326 0x1ebc0e1859f071e 0x10d448b81f10eaa 0x23c41e887d30862))) (q (q (w 0x27bc27a842d1286 0x1f244d5879715fa 0x25744e581870f0e 0x102c33a8d9683e3) (w 0x29413b425f8452 0xcc40ab82f183be 0x16241148da31ada 0x2843b1415784be)) (q (w 0x584245425f814a 0xb5c56142c7858e 0x276c57942c7858e 0x23142b88bfb039e) (w 0xb1c19285d88663 0x7a2163c80d128a 0x15c435b41e9854a 0x152c17786a8864b)))) (q (q (q (w 0x24d44e583511486 0x1afc4ac42ef8d82 0x1ebc70d42ef85de 0xad459c86d1141e) (w 0x1fc0c98149154e 0x98c0e681c700fa 0x23c44468bfb15ae 0x297410a88c51286)) (q (w 0x1e1c3e483250dbe 0x20c13343c78ae2 0x36640a68b39039a 0x9ec1b2833512fe) (w 0x23c41e3827904fe 0x85446285711286 0xa2213fc32514ba 0x79c325846917d2))) (q (q (w 0x2c0c1b38351157a 0x9fc41e85d506ca 0xf3622c839883cf 0x35640448a0f19bd) (w 0x2ac41e6890515a6 0x2a9c6cc82b5066a 0x71c03e82c90cae 0x2fec131864b039a)) (q (w 0x79c13c82a3053a 0x249c462827f107a 0x1b7c52e88dd042a 0x1e1c3e485d5064a) (w 0x164c34441e78ae2 0x71c179838912ba 0x25dc31584cd072a 0x24146c8828704ca))))) (q (q (q (q (w 0x256458480250506 0x53c0a887010ec6 0x4640c8819510b6 0x2514478888d0222) (w 0x9641e88c50ae2 0x33ac19e81d50e79 0x1adc52e826304ca 0xbfc19e82fa84ff)) (q (w 0xa1e1b28367066a 0x1adc081827f04f2 0x9fc012891684ff 0x27bc462894311e2) (w 0x25c435b8a5d1356 0x15c43c386db142a 0xfec2e18b26804b 0x18ac31685090a16))) (q (q (w 0x10ac4ac83cb0506 0xc448b842d08ae 0x6545ac87631556 0x32bc041807f1362) (w 0x250c446802500fa 0x79c4aa883d124e 0x1b6c4d5879711ba 0x6ba012c5710f0e)) (q (w 0x71c39e89b30602 0x994106831b039a 0x20e35b8a5d04c6 0x25643fc82070905) (w 0x9e4141836506ce 0x33943b1885b0106 0x250c478888d0982 0x1f44628571128a)))) (q (q (q (w 0x5240c880290222 0x17dc22540838cae 0xa0c6c8862b0832 0x2514587870112b2) (w 0x2b40328905107a 0x64403e80290106 0x1b6c01281490cae 0x15c44d5878713de)) (q (w 0x2374177883d124e 0x2c1a012c8ab058e 0x8340e681c70592 0x98c132864b0426) (w 0x223413c82a3053a 0x23142b8894311e2 0x1adc08182868107 0xa1e0888c3a83cf))) (q (q (w 0x11f401d86c90dc9 0x131409885c30b8a 0x216c17f891706a6 0x2adc5618047099a) (w 0xa8c4ac864b1c02 0x79c04580890552 0x250c478888d04fe 0x1c1c05788c5128a)) (q (w 0x26ac1438abd15fa 0x32fc2bb403b8ae2 0xd9c18887b9040a 0xcac07583651606) (w 0x311c70081910106 0x5240a5865700fa 0x251435b8a5d0076 0xee49388dd0ae2)))))) (q (q (q (q (q (w 0x9401d8d031209 0xbbc16388ab128a 0x10a403e827e804b 0x1314216838709fa) (w 0x135454c8bcb1352 0x11c462894311e2 0x15c44d589e915fa 0x24d426a89f48077)) (q (w 0x2a8466b8c148107 0x231401d811910b6 0x2f2c56d894e8077 0xbec6b88127039e) (w 0xd2c1b182ff19ae 0x3cc0f382a30c96 0x6540c981110292 0x20c41e809d16ae))) (q (q (w 0x27a4081803b12b2 0x250c47889ab0d6e 0x237446288ab0ae2 0x24d41778927058e) (w 0xee4828047004a 0x24d42b884d50f39 0x249c01d895d0107 0x1d8a01dc047004a)) (q (w 0xec48b41e78656 0x10640a689d08077 0x16fc4d589ef04fe 0x26342308391082a) (w 0x35c408c89d5188a 0x250c478888d10b6 0x15c44d58afd118a 0x1c72102c935122e)))) (q (q (q (w 0x1b544ac8b5719ae 0x81468e84110872 0x245c023808312ba 0xbbc01289350076) (w 0x23744558571124e 0x14f40ae4025858e 0x311c056806700ba 0x29fc56781551626)) (q (w 0x216a01dc51f004a 0x263401d808389ca 0x1b0402384111032 0x12431f403b8ae2) (w 0x3032024c25704aa 0x8161548367040e 0x12401f8a7f0ec5 0x2c0c102864b0fa2))) (q (q (w 0x25645b282a908f2 0xec21684390daa 0x360a01dc411004a 0x2ed2024cd0d0e82) (w 0x24d44a2820582aa 0x64201dc0250076 0x1d8c143c16304b2 0x16cc4e08b47014e)) (q (w 0xb1c4a28c950b12 0x4a4012803b120a 0xa0c35f83c685df 0x1212180c95511ba) (w 0x31143be89890936 0x1fc57980011ae2 0x2b5c15a82eb039a 0x2234198825304c6))))) (q (q (q (q (w 0x85409488c511e2 0x28a450a8a4f11ba 0x255449a86c10f0e 0x2ec09840018ae2) (w 0x35c408c8bcb060e 0x2854382812915e6 0x1fe2b889350d82 0x403f87510631)) (q (w 0x13d446289350d82 0x646e8955042a 0xcec4e58279078d 0x115c2bc83690aee) (w 0x237418089590002 0x22ac1778955008e 0xec4828025058e 0x241466a80248003))) (q (q (w 0x6000883d0076 0x1b2c53f8e190ec5 0x2414000885b004a 0x186c35540018076) (w 0x1e3c4ee4025868a 0x1fe61a85768077 0x94e1c784d50991 0x1cb41b18a6518c5)) (q (w 0x2163c3350002 0x24d2175c3351baa 0x16e41df890500c2 0x17a431a85b70f8a) (w 0xbc33f82770bce 0x412f87630412 0x18613c804712b2 0xbbe6c88ba10c55)))) (q (q (q (w 0x42b880610f4e 0x1afc2fb851f04f2 0x2ac177406192b2 0x17dc35f8061032a) (w 0x2b1c13c86a90d4e 0x15c41b1836503fe 0xbac4ac83350002 0x186000874f058e)) (q (w 0x16d45878b3b1515 0x8ac4308003114e 0x17ac31a42c78142 0x77c6168ad10856) (w 0x2a60548261073e 0x4564874f03cd 0x31540b0880483cf 0x3492130c0010ec6))) (q (q (w 0x413082eb814a 0x59438b800084c3 0xbac4a2822682cb 0x1622113c2610002) (w 0x18c59d89a30b6a 0x18e0008261044e 0x5943b180f31a25 0x10b46c88ad8844f)) (q (w 0x2b4c4f785f71ad2 0x24144aa85711356 0x98452489ca84c3 0x249c10580f31bde) (w 0x5943b1806302d6 0x89c000826b00fa 0x18e0b28763135e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16241770610),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677450286),(11,86),(13,1085492868750647441),(14,516155),(17,130868802688602808906743815),(18,1139543211641364653),(21,8671005639326553186472),(22,8892371099300566261929),(25,8634112174271025766570),(27,84628054184646193696653329),(28,4442229027421021012352150330933270),(29,1085491219214753968),(34,4442347877523953975019148354519062),(35,16241279009),(36,1085492869623144601),(37,2072763),(38,576493741612023834),(39,13208386729564038815782),(41,4722848400468722704410),(43,16913399937),(47,8117486230121823240336),(48,9335142504364023627837),(49,8929151976013133037682),(54,639039),(55,673463561658729272781293338635),(56,1193495685647933450),(60,7564011843719496286362),(63,132506252345520),(64,102262970736703),(65,1089954680358576217),(66,837770697304768570),(73,1058472370161983627),(75,1040428282691068039),(76,1040445877024596103),(84,1058472919918043271),(95,217903744076348828622076035097),(102,8634112112688173015079),(107,128657894252640),(111,1139543212648169648),(113,11585037196439035723823),(115,9335137971074227364009),(116,16980386008),(125,9003105606939358675099),(126,4722884429266077171738),(129,3547447),(130,12147908752),(134,103365905588376),(135,990908476590063756),(137,916148777938759212642278965298),(144,27717009467),(149,9335151511563212128465),(151,119860794843279),(156,65591900248762061748813964),(157,8670996655769617293516),(161,68010047175517434285293712),(162,27506088022592307956236302),(171,76171255940846429165445234),(172,76171255940846431783051471),(173,9298240005718076661856),(174,990912328639266955),(175,14698373298),(178,133053457457266),(182,1053925882802413623),(189,995414277253963912),(194,1062978718568669323),(195,8389353535),(198,10268860558),(203,12618090910408166268950),(206,8154397714523997978760),(211,1026919682631073959),(212,94018043199622),(213,12416393279),(214,124804368777350),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(234,499769),(235,10847144907794660253702),(236,9298244509315221553327),(240,95668787273862),(241,126455112851590),(243,16241598578),(244,8892357587952331227305),(245,37783101309053563839307835),(248,5111766451105518790825043227713615),(249,70730241049186287272222858),(251,70126220951338424833982641),(253,16980336842),(258,15302664411),(260,109411608748178),(263,120409074057386),(267,1135020363647705166),(269,222108463186019),(270,2150098843603310626698781677142022),(272,8412526041763025109131),(274,13577366650333038387277),(278,1035942277397692616),(279,102266259734699),(280,8633923006042299809964),(281,1053944578930204810),(284,67793224242979142597443319610135265312),(289,1026944424058937486),(290,128452353101016640017219596),(293,284752808613717738307371589654),(294,329430553985376263511570144170332956057632),(296,14765367444),(297,12618036870511105531926),(300,1058466322848080019),(302,109411771653779054783848495),(303,1089967326890156146),(308,4766938248330156740082952647827598),(310,132502896591014),(311,8633913997743332073614),(319,21269676336945844846341055246007189518),(320,316946806196318514975489785870),(323,129207314800787),(324,132506252443793),(326,1058442131310518414),(327,108203030283588564031037481),(336,1085492869623161048),(339,1139543762471190745),(344,1135030266232520905),(350,11289920813158069854226),(351,133603213615274),(352,1094478076094660755),(353,103916332540050),(354,133053390684339),(355,129204361560203),(357,174245177209929659887976373075603473547296),(358,508963388647784504),(359,55501394696099266384638696305165983758),(360,2329668603827925542803029412029136331589442111276283396130),(361,111829918476942290041921591),(369,100949253950924861789822993),(370,307039356319764441765379637314),(371,12618090910408166268998),(372,126455582449809),(376,127005338452103),(378,139103322202320),(389,511845826872478561519724517838983289577489),(393,8634085135078860529707),(394,14020088509750865256508),(396,4722830383870988599310),(398,1414163272303001642),(399,1414163272303001626),(400,1414163272302936090),(401,1414162721943142426),(404,1228939),(405,1253523),(407,133603213615258),(413,132505983983792),(414,2596396037224760788993072257359898),(415,626468692313846356369715372049),(419,16980410555),(425,576517932814155832),(426,139104597401773),(427,7140032168159245733069956756283424),(428,76171219020333934464827560),(436,139104395993295),(442,99516138291340),(443,14794739153262386675778),(453,1855545175863656528),(454,886472062269703259057531052105),(458,76473487373228242582053017),(459,12027736546106405347334),(460,8634089656272956285080),(462,123708951306375),(469,16174719121),(470,70730573176183744783548616),(473,1531967),(474,1433654),(476,128108541304966),(477,139104530170037),(478,29319845659865329233436686),(479,131957033541800),(484,139104060145845),(487,1693417238075727897),(489,784731263533804765715296900280098699970176498154965450758),(490,1026921881922764939),(492,12175256455500821782538),(495,126457729998987),(512,995409880751382726),(513,72846414743955678869184710),(517,9298240006267967348906),(518,108202698242195238399959087),(519,108202661326189092844003375),(523,1504246261309063238),(524,1504246261309063182),(525,1504246261309030414),(526,1504245711217672206),(539,1540283),(544,122407908650548009959440401),(548,16980386000),(551,579421832554398342737652990090),(554,1026937277300465809),(559,1139536065151049873),(562,12987016787981637378080),(563,563013182588420158),(567,1080987069898670224),(568,1008923428546789520),(572,16174776465),(576,1139544312226742453),(577,1085495068646301872),(578,12470512453668838203410),(579,1026944424864243865),(580,16443211957),(590,16175136941),(591,1080977169931051089),(597,9039994592586930815195),(601,1634850650502807566),(602,8412728729038447321295),(603,1058466322848489614),(604,8633733831765856927850),(605,129207784128651),(606,11693284385420545218907462093225811408321100693538),(607,113809252540462),(608,1695883),(609,1540279456911474758),(610,1540279456911474710),(611,82469412519982),(612,1540279456911376406),(613,1540278906820018198),(623,3416435),(627,1693417239149862968),(630,15034163405),(631,5111761502069503500065462410526762),(633,98967590600758),(635,12349448337),(636,4612208489316584243260),(637,16175112368),(639,139103523545288),(640,1026919682631098536),(642,1558296054712647754),(643,1544785255830536218),(644,1558296054712582170),(645,1558295504352788506),(647,508963388110913584),(662,122408351372412926619615298),(664,38689869393186286123597850),(665,1053922586885406826),(666,4722830383871055749134),(673,76473524262212790373720271),(678,139104530112700),(679,10066550799),(680,102266997989527),(681,316947410622438421332469669935),(682,100949106403997718168330257),(683,1585320400450560032),(684,34760233285634986286137366),(685,12765628834750780792858),(686,103916332499115),(689,9298194954321929101383),(691,12987084341976316444752),(692,12987084341976316444704),(693,7140032168157253376597763792961568),(694,12987084341976047943712),(695,2973999),(696,16241279039),(703,194620672491619),(704,194621209395299),(705,16242262243),(707,15705358563),(708,16242229475),(709,1049453076279591087),(712,206716776783960),(713,309520375071023889232731373602),(714,203425893269605),(727,626470506330030860124707995828),(728,34155954829757058545811478),(734,8892357587952935330001),(735,2028466291749516073564784185065478),(736,423399674866911210705611251726),(739,931039717589260245355782144072),(742,279805581928444819058503049233),(743,1049465172115710120),(744,128108541313192),(745,8892366575357960495272),(749,2596413379568870830008062401961998),(761,584378731273512068515273982090),(765,916148777717380262761379512370),(772,4237315833064222388369022851401518292576829506),(773,500916249433730844048614312445708524388418),(774,16980517009),(779,139104463184045),(782,9335151511563211866284),(783,1135037413930541228),(784,1135039063399170220),(801,2072633),(803,916151799441246122774821748752),(805,1089970077414260850),(811,1163291),(816,132502963167313),(817,8486511163792654278743),(821,130305953980587),(824,74055635761024430757281999),(826,9298240006267967250602),(827,103367400792108542871592982),(828,13577366650333038239821),(829,102266997989522),(833,7708226811946787223634977770381360),(849,130307833176253),(855,139104597319868),(856,1080990361922691111),(858,896306371543924372040243961903),(859,28992077886),(861,4612208498113751007292),(862,12987070831177367224352),(865,4169401058206027333664),(866,14351864145614343323654),(867,113813212414094),(868,14499438098204019736582),(869,13892788359),(870,14315123789751604543522),(871,91277847263391892178780174),(872,14942159955973048975366),(873,15089733908562725388294),(874,8929151952371149709393),(875,139104597278907),(876,9298244509318174744777),(877,3481969),(878,3813882065134531181969828853543102339344777250),(879,3547451),(880,11437733460926311882774),(881,14499591230488700059682),(883,8117508748120295637137),(884,2089335797133173826439968242941962),(885,4612122917624861032510),(887,3514641),(888,3547409),(890,3219733),(891,1400667868462891030),(893,3318037),(894,12765664862997775466522),(896,132506453811353),(899,3514649),(900,3547417),(903,14647165183078376472610),(904,14499591248083033849922),(905,810742502202146832),(906,3187043),(909,1504253408134668358),(910,16174743697),(911,1103507265045233832),(912,3187015),(913,14020088508102268911676),(916,8855419053355559501905),(918,11745435801),(919,7464236253308889878523228207841314),(920,3186995),(921,114363102445713),(923,13577366650333239574576),(925,3449191),(926,4722645736836559159318),(927,4722884429816101527578),(928,1026944424931451080),(930,13208332681419566997542),(931,1711436585595797564),(933,80273610948675),(934,3219795),(935,1433739),(936,1794063),(937,3318099),(938,14942313105852063088706),(939,80273610948709),(941,1035908187906162790),(943,15235145881),(944,2616715592586410537187815752917014),(945,1089951383434608754),(946,1080944184179867760),(948,1139539913509396685),(949,139102986379445),(952,16175145129),(953,221199),(955,10402971702),(956,3187027),(957,1053922586415644778),(959,130307833077937),(960,12322861933837510909966),(961,16980476124),(963,28455206974),(965,1163287),(968,3416411),(969,8634058125577939419334),(970,1080962878159519873),(971,3514715),(972,129207382007947),(974,4612122917624927993888),(976,9335079442422288679059),(977,896344759624742151614636867626),(978,11745280145),(979,13892968595),(980,111225898279992691517685777),(981,8707921672960638042284),(982,1035951066040360999),(985,14942313108601580388418),(986,2974055),(987,4722780864068645797914),(989,16175169705),(990,120960977100883),(992,1089992070801293514),(995,287236849716500806075570118703),(996,3481963),(999,132506990485680),(1004,10201710726),(1005,1085496717980573866),(1006,133605428519059),(1007,222109000089699),(1008,12323411386187062575183),(1009,1139543212648112304),(1010,1085497268005109960),(1011,1103507267595632840),(1012,15772434571),(1016,1532051),(1017,1058466322915647630),(1018,145657470238023674397888280710453490106374),(1020,125357010518163),(1021,131957099864170),(1022,995415378242396298),(1023,13577366650333239771216),(1025,132506654998697),(1027,96218408689806),(1029,133605696577665),(1031,309519165997612314212440637474),(1032,113813011087495),(1033,10067517579),(1034,1026919683100868776),(1035,125359426871496),(1036,4722803382616404246560),(1037,123159127793742),(1038,15101239504),(1039,1085495067505197165),(1040,680124364347875382),(1042,1085492869623161041),(1043,837765748294303802),(1047,1008905284121591937),(1056,684627416971264024),(1057,7674696811760172802190),(1062,1085490667579646081),(1071,1666400589322141778),(1072,129204361674891),(1074,842253403660337206),(1076,1085496718114906287),(1077,259998541189180248672323338274),(1079,927821796849270862),(1080,128657893892202),(1081,767614100543960663900710682638),(1083,981864992377716826),(1085,1080962878159519856),(1087,1139543212648308937),(1088,123159933100122),(1090,4612194984014522073136),(1092,73148646149313139567640714),(1093,73148646153823889913397452),(1095,4722888948260679376921),(1096,1135006073687965820),(1098,1135006073687965825),(1100,4722848421910810181674),(1101,111829881506892948957519927),(1102,123709823770769),(1104,96768768655505),(1105,1058449279075868826),(1106,119861331779730),(1107,1035924132972314758),(1108,139102986346675),(1110,1139543212446843053),(1126,123157785288762),(1146,599228873071928133238745710642),(1156,886435798775263854489156403279),(1157,1080987069696835665),(1160,106393958637237965888815136),(1164,138553498501209),(1166,1932092624492707862),(1188,9298248983227028275317),(1199,1062978719843836079),(1200,132506990739631),(1201,4169401060405654708286),(1202,125359158403281),(1203,123157785616442),(1204,1053927534754840682),(1205,12322934001327489499150),(1206,1035951067181686880),(1207,2072805),(1208,3449209),(1209,11142315338119512449051),(1210,8412526041763293757582),(1211,12322933991431280402446),(1213,4280081524847911829536),(1214,4169428084750050074641),(1215,4722848401019082522671),(1216,27717009470),(1217,38689463542282721310326809),(1218,93697432896561880404115471),(1219,499761),(1220,576524529883922488),(1221,12349464721),(1222,4722803380417380991008),(1223,1099006967375610034),(1224,8855473062466563088465),(1225,3481959),(1226,9298244509318241558704),(1227,1089974476467544234),(1228,8670987648019868237962),(1229,8855274888140710928435),(1230,21436154476303134535663187721095340074),(1231,9298212975316300472413),(1233,1058448728514674830),(1234,11142297321521979711530),(1235,37783101309046414865981457),(1236,4722762847470307754006),(1237,28723642430),(1238,11812544665),(1239,10134642830),(1241,122407096840672632358789126),(1242,4237642543515028411062389326459038458808991778),(1243,8412710712440176369806),(1244,120960977617043),(1245,11142315338119512449038),(1247,1711436585125765173),(1248,120410416021643),(1249,1089968428347703312),(1250,16174776489),(1251,1035907082286850064),(1252,12483715218),(1253,138554706501746),(1254,12617969311017995788313),(1255,139102986125452),(1257,1139543212648317130),(1258,12618009843414642122777),(1259,123709018415257),(1260,16174743727),(1261,4722758330125778305049),(1262,132506252411087),(1263,9298244509318174343337),(1264,13892968602),(1265,123154967044112),(1266,827011653689239581708784320526),(1267,851283145454321793),(1268,3514721),(1269,3481935),(1270,132506252411081),(1271,3514703),(1272,198094285300995605387404460046),(1273,3449143),(1274,12987016787981636993041),(1275,1441849),(1276,1026919682966642856),(1277,1058470170803470504),(1278,936862533691826311),(1279,3416379),(1280,4722888948809093013529),(1281,16174776495),(1282,1134987379708313724),(1283,1008886590141939808),(1284,837749804301860922),(1286,102264984354874),(1287,1414190210337841178),(1288,1139543762806776013),(1289,1139536065151566031),(1290,28186771518),(1291,1139536065151492249),(1292,1139536065151606984),(1293,138554573168849),(1294,16980345005),(1295,11342651537),(1296,1026919682966675591),(1297,108203104088588605979025455),(1298,139104463233197),(1299,1053944579198673062),(1300,3481903),(1301,6774785364839402055363476773617711),(1303,139103456174248),(1304,837768498281513023),(1305,1139543212111143089),(1306,8744765601171123798112),(1307,1139544862251368629),(1308,13872528067959399579673),(1309,1026944424327389391),(1310,594280740356679543246790705208),(1311,4722803382616941117472),(1312,7822338331537795268742),(1313,1974445),(1314,8376924879037196996799359030321174),(1317,132506520920271),(1318,16980418780),(1319,3449175),(1320,3383639),(1322,563013181245997112),(1323,80273610948662),(1325,27918336062),(1326,3547439),(1327,6125881982250684735367682497757198),(1328,2810191),(1329,1433773),(1330,16979976365),(1331,1139536064883155144),(1332,6510288950),(1333,15033114678),(1335,3416445),(1336,13892796555),(1337,8296332496021207130562548075782162),(1338,8264952085322104832046),(1339,98967590600790),(1340,14315123807345938333762),(1341,16980418748),(1342,123708951339183),(1343,14698094739),(1344,16980074672),(1345,102816283992216),(1346,139100771729562),(1347,1085496718383653069),(1348,78624410157102),(1350,1139543761330233549),(1351,132503769120943),(1352,16980025497),(1353,1139543759182471338),(1354,14698070163),(1356,12987084341976316436512),(1357,12483674175),(1358,1896072624640409638),(1359,15033442358),(1360,16980517037),(1361,11745280135),(1362,76473487400253688703828142),(1364,8486484121853924925523),(1365,114363102060679),(1366,1612350795918393382),(1367,1135026960717471834),(1369,126458870636646),(1370,1085497268004847784),(1371,1482905),(1372,16107962497),(1373,1080963428250927248),(1374,1417361),(1375,114363102011446),(1376,113813011087535),(1377,1507509),(1378,3449203),(1379,134702792384664),(1380,11745304711),(1381,12416557208),(1382,119859250413631),(1383,1794190),(1384,1040445877024571527),(1386,1884275),(1387,91277847448039477437923375),(1390,76171219020309195453202601),(1391,8892375604000108175536),(1392,8855473096552094556231),(1393,1035947767102824487),(1394,32340979549720044529565710),(1395,1228947),(1396,9298240006267967209642),(1397,12684951606),(1399,8855274904080005603375),(1400,15503081558),(1402,103365435662481),(1403,1794198),(1404,132506722099345),(1405,153521491862228812826698629134),(1406,3514711),(1407,846853145309220565352855535686),(1409,1482928),(1410,2028448957264014187361744988487686),(1412,13892763783),(1413,1089997561312190569),(1414,8855364976073895190575),(1415,10201784459),(1416,55616786497414924738887814),(1417,1794183),(1418,1425471),(1419,129207985717422),(1420,2941243),(1421,11437260579115939078166),(1422,102264782659642),(1423,2028466290842674116885172300431366),(1425,1666400589322010674),(1426,846849518089030855946956030024),(1428,102816485359786),(1429,8633913992245169733770),(1431,4612194984016132833342),(1432,1085492868750647503),(1433,981883686357368922),(1434,1139543212648358057),(1435,1085492869623152852),(1436,2028404386284037923462673126735878),(1438,128657558978707),(1439,103371643763920228542201935),(1440,103366643761299),(1441,106390084321065885076029457),(1442,871572052945076654060780355616),(1443,1058466322848465038),(1444,72846488503903778604712080),(1445,4722888963654916128830),(1446,1139513522142937256),(1447,1139543212178546904),(1448,13872987433472191037494),(1449,139104395952301),(1450,1139543212648317098),(1451,16979959953),(1453,8458391268877788209022059355234330),(1454,623994324019996184319509495980),(1455,1139544862318485724),(1456,837753100084912186),(1457,13651108582383788974135),(1458,14698029195),(1459,9335079442422691348680),(1460,644076875631173686),(1461,522479686094880830),(1463,139104060407989),(1464,11745468558),(1465,747786514375157155654841786382),(1466,8634062595088545005674),(1467,8633913992245169840270),(1468,11585073225236054728730),(1469,98967925956720),(1470,3416427),(1471,284758853980834193189330411567),(1472,12987016787981905428497),(1473,8117486211428514922634),(1474,15101296729),(1475,11208343687),(1476,9335137998015148130492),(1477,14765744211),(1478,15101239507),(1479,1053968764226060393),(1480,9298212975317508284491),(1481,16617114724944771795730637837180223498),(1482,76170370100764090078830625),(1483,8412526042313250930856),(1484,1085497268072218825),(1485,12617941144),(1486,1085492869623087313),(1487,15101288664),(1489,15101264077),(1490,15101173912),(1491,100953939941839588544659470),(1492,1026944424931369167),(1493,125359426830543),(1494,9298244509318241820880),(1495,4722929496601989447742),(1496,12483674158),(1497,1507501),(1498,125359426855066),(1499,15101296841),(1500,139104060383445),(1501,563013181514432572),(1502,14765162635),(1503,576493741612089370),(1504,123708816982164),(1506,139104060244156),(1507,103363824967821),(1508,37783101309046415067316241),(1509,436897547735777312),(1510,119310837670022),(1511,7674777865008324853814),(1512,436899746759032864),(1513,1932092074401251350),(1514,1139544861244612796),(1515,1089974476467503274),(1516,125359426314385),(1517,9298244509318241452204),(1518,233104854622267),(1519,4612194984015730008106),(1520,101716369547318),(1521,15975362285431414972430),(1522,76473450479738993033724076),(1523,76473450434699700440080590),(1524,76171219020328988810092713),(1525,626471413208682846405227020459),(1526,132506990739625),(1527,120960976576539),(1528,13356005721448725102666),(1529,1026922431410020487),(1530,264946674421302480245042307086),(1531,1026944424662892697),(1532,37783101291041913907568702),(1533,4722645732437975711782),(1534,9298212957725321977899),(1535,837768498281513018),(1536,13960339591),(1537,13892763793),(1538,123708951314577),(1539,4868347813514909859593998165540920),(1540,1540153),(1541,4722888963653842223154),(1543,1058472370229600461),(1544,1657386792527913008),(1545,15101296721),(1546,2072760),(1547,3813556033751113162182670510907454),(1548,4280081524847844720672),(1549,38689426653311919024750614),(1550,102816753819818),(1551,15975159617400802197518),(1552,2535581007851665260734022372622370),(1553,1532088),(1554,132503029923886),(1555,267427389981714202635886968846),(1556,100949106358957873603928081),(1557,1058466323049865370),(1558,1040445325121503367),(1559,138553095888986),(1561,129207784030347),(1563,8265082710607321956496),(1564,132506587619498),(1566,9298240006262598221958),(1567,138548129832976),(1568,12617908281),(1569,12616933425),(1570,12618009843415447429145),(1572,15101198425),(1573,12550815914),(1574,16174940329),(1575,139103993299117),(1576,101716571013289),(1577,1532046),(1578,98416425255046),(1579,22482518078),(1580,2515308503280075497729613917339700),(1581,1612350795918622790),(1582,138550948405306),(1583,129206576603275),(1586,16617195862012337906097615151594356742),(1587,1135039612953878697),(1588,2028466291749552967052931537059858),(1589,8855504611858042912912),(1591,76473450479738995382894798),(1592,10268844167),(1593,121510666330258),(1594,1139544312226996437),(1595,8707921672962785788108),(1596,12013715603),(1597,788210208669253766),(1598,316947410474810426097557692478),(1599,626454483561325364876195381296),(1600,911196412949700897872745807919),(1601,221207),(1602,103915527143470),(1603,16174768301),(1604,1139531664621772981),(1606,61149356153906950567452909233089814576),(1607,1139543212648267957),(1608,8670987639222433071242),(1609,38689426612764127604891659),(1610,71032804635591001771557038),(1611,1540145),(1613,1026919682966675598),(1614,84672664182919),(1616,69518621698681120282239015),(1618,1053965468308422745),(1619,4612212995665527406632),(1620,131953878638650),(1621,123709555286215),(1622,1058472370161959051),(1624,8855085735304879267855),(1625,132505110978665),(1626,103375480398456633684475911),(1627,1094504467595583690),(1628,12322888959833724805134),(1629,1139542662825058485),(1630,12322906976431257542726),(1632,13097638680886774136866),(1633,114363101438023),(1634,72543814313632103021019278),(1635,436899747228942398),(1636,13892796561),(1637,13892722715),(1638,9335137998015148269772),(1639,316946806011882599434980302862),(1640,13624262795),(1641,14698274955),(1642,14698537105),(1643,1089972826193207410),(1644,1035947225267167434),(1645,11437499272096421175334),(1646,9298140911124588765262),(1648,8929305058264664907793),(1649,516150),(1650,1089955232597753970),(1651,1089991519904153746),(1652,123709555024025),(1653,247607957310063223079140941863),(1654,1053968764360220726),(1655,91282533492991351870316558),(1656,11585118260682304167978),(1657,132506990731433),(1658,12618036865563303231567),(1659,8892375604000980631728),(1660,837765747757408319),(1661,8633913992795529765030),(1662,316944992623171196288982704190),(1663,127007553347719),(1664,8412728729037709107342),(1666,38688983890914605919617038),(1667,1139543212648366256),(1668,1035929630933377194),(1669,282281160255261575416230772770),(1670,132506252288153),(1671,139102986379416),(1672,103364026327180),(1674,1540347076943732758),(1675,1139542659670909103),(1676,125356943507627),(1677,6789199049178161004692),(1678,4722803379867625177120),(1679,16980344984),(1680,12550840490),(1681,1058470170803527855),(1683,1099011915446370482),(1684,11437499272096421175318),(1685,1053969871657287846),(1686,8855274878243026100282),(1687,103365838463119),(1688,6862873421734660751393),(1689,15100256345),(1690,15100223569),(1691,794713),(1692,96768768532615),(1694,8633913992795529773222),(1695,1053944579802652841),(1697,7969898747490334834833),(1698,139100771778736),(1699,1139540463399272636),(1700,1139544862318485692),(1701,123709018407064),(1702,93694961032858202682998803),(1703,38689906390257224972165145),(1704,8855450578559863816336),(1705,16913268865),(1706,837753099548024890),(1707,8302025709759648366730),(1708,13355924648408021327914),(1709,10201276470),(1710,13872987473060247248950),(1711,123709353853068),(1712,8855378519866314449039),(1713,123155503587415),(1714,15033630809),(1715,1080981022584717456),(1716,12322906976431257542670),(1717,927825092632322126),(1719,1008910231923916896),(1721,139100570378413),(1722,124806650757288),(1723,96768768655499),(1724,1026944424058912921),(1725,84672664125494),(1726,8892357587952868204697),(1727,128104850071694),(1729,1085492869623152793),(1730,132503232192566),(1731,1080977166776803382),(1732,98967925956662),(1733,564568667813847565138505597096),(1734,84122774093878),(1735,108203104115611853010952271),(1736,8929151952371149840465),(1737,15201153006779278950454),(1738,123157920260185),(1740,4722848401019082498074),(1741,12618090910408098652182),(1742,127005338452137),(1743,8671005662968268054728),(1746,100949475365900790123339790),(1748,10201063448),(1749,16980017304),(1750,1053941280395296874),(1751,126454038577241),(1752,927840490828922958),(1753,1035941169227751463),(1754,8265123242997524987979),(1755,12482764847),(1757,1053944571010342955),(1759,1008905284121591904),(1761,8855446057364291846193),(1763,1035926881885814886),(1764,8855473062466562695215),(1767,1414234198319259698),(1768,1008905284121591897),(1769,131956428636249),(1770,12617900177),(1772,134704738664600),(1773,12617883793),(1776,15200626080675678322767),(1777,16980385881),(1780,15089887043596923011106),(1781,139104463102132),(1782,846761402274291851),(1783,11745312913),(1785,1914089222441812010),(1786,76473450448211049077776560),(1788,1187979),(1789,187),(1791,1085497267669303441),(1792,125359426830481),(1793,16980459745),(1794,70730683680984159992774825),(1798,100949475365906288218857486),(1799,96768768688143),(1801,1085496718249025709),(1802,76473450479738993235148974),(1804,14698537099),(1806,932341339932147846),(1807,16175112400),(1809,64080706310466146959220870),(1810,11437814574651831443511),(1814,927825092095434830),(1815,125359426765000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404417 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c00080ab135d 0x314a031c06302ca 0x2caa031c0630052 0x4001802f0052) (w 0x58c034876282cb 0x7ca0b5c0011bde 0x9ca0f9c76301e6 0x10f4048816b1386)) (q (w 0x24648280011b22 0x231417d82ff07a9 0x2c2c6bb81db038a 0x251439b87ff04f2) (w 0x2f7436d80010ae2 0x7c4493416b92aa 0x5ac21c8091126a 0x15c435b81030222))) (q (q (w 0x25740b2890512aa 0x35a2048c06311ba 0x24d40f8819300fa 0x27ac49381eb0a4a) (w 0x3cc0f9895d17ba 0x24140b280910ec6 0x2464aa806311ba 0x18a460885c51a15)) (q (w 0x82c108827304f2 0x109c1e585e117e2 0x1f2436d8943111a 0x20242fc89bf17ba) (w 0x44ae85711302 0x7c6055800082cb 0x8cc2ef82351a15 0x17142dd82730416)))) (q (q (q (w 0x1cdc3ff816b04f2 0x2440f88165085a 0x22344aa85f9137e 0x1b6c08880011286) (w 0x20244ae8bdd0f92 0x237435b81031302 0xbea048c57100c6 0x714462816593ee)) (q (w 0x15c4315827904ea 0x23120b5c0010222 0x714672885b1636 0x15c413982750456) (w 0x20620f9c0010222 0x125c51d89350a56 0x10b40b5862d101e 0x40c4a288f1111a))) (q (q (w 0x5ae0f885710d6e 0x109c1f389af0ec5 0x326c164816b13fa 0x25140f881f304f2) (w 0x25745ee86db008e 0x18c46e86b70206 0x24600080910ae2 0x216a0b5c4e11401)) (q (w 0x203c2c9816b03ce 0xb2431585c50b86 0x270c64d843d0f52 0x44a288f1111a) (w 0x5ae462857112ba 0x5ac13a81c502c9 0x2f7436d8111118a 0x237435b810312ba))))) (q (q (q (q (w 0x5ae000857100c6 0x2314088857102c9 0x5ac13c8275038a 0x42b886b70206) (w 0x5ae3a6871882cb 0x199c0eb85bf090a 0xe4417d8037098a 0x136c6d28a390712)) (q (w 0x25dc20c88c5060e 0x364406e885b122e 0x28412f8ce5107a 0x24140b2807d0136) (w 0x1fdc57e81030122 0x26ac35b89eb0e06 0x22344ae8bdd1302 0x412d85711286))) (q (q (w 0x18c46e8111008e 0x1b24142806e8123 0x167c0eb87190dc6 0xdc09880350cfe) (w 0x23c444686f10e12 0x11c000825b1286 0x364435b891709b6 0x42b8809b107a)) (q (w 0x1f406e885b0222 0x44417c82af05f6 0x23742b8885b060e 0x1ada037c9af00c6) (w 0x15c403781658206 0x1afc2b8816480df 0x12140b581d682cb 0x82c32b804c82d7)))) (q (q (q (w 0x2caa030c06104ee 0x71409380010006 0x97c030800104be 0x1bc0b282fb038a) (w 0x44400085710122 0x1afc311806311ba 0x2732030c85b060e 0x37d45af406f89b6)) (q (w 0x1a344e5804c8123 0x18412f819482cb 0x7ce4628001020a 0x205c22880ab1a01) (w 0xb7c0f98bc100be 0xa4466b89590c96 0xd8c6ea828b0532 0x25140b2833506ca))) (q (q (w 0x115c12141658002 0x9863f18b88844f 0x7f60db81fd1a79 0x44e1829919c1) (w 0x8a40b288dc84d7 0x192a0b2c0010416 0x79c04142858692 0x1b040238571131a)) (q (w 0x11e412b864a808f 0x256431d86d51606 0x10b413589050872 0x26c6bf4083808e) (w 0x10e44ac863d0106 0x10b400089050daa 0x1e92041c04704d6 0x13544d482578222)))))) (q (q (q (q (q (w 0x27c2148387122e 0x10b42b886c10002 0x18f2175c083008e 0x20f422389590b16) (w 0x10b4135808305d6 0xb2023c001008e 0x79c278402d8bce 0x24d2041c37f06f2)) (q (w 0x20e04180471746 0x59457485b504ed 0x2574000865716e2 0x642135c047126a) (w 0x335c175c0ab00c2 0x17c40b282230292 0x25744ac826b025e 0x15e450d84f5118a))) (q (q (w 0x4be02389350002 0xd8c14582910509 0x4097826b86ce 0x9ae1358000825f) (w 0x17c4b281f11a01 0x7cc0238935128a 0x2c0c16e82df052e 0x40b28c510c96)) (q (w 0x2fdc1358acb12ba 0x25640418945025e 0x195a0b2c047126a 0x2fdc0b2814905d6) (w 0x24d40008945025e 0x23144ac8083008e 0x13140b582fa825f 0x199c1c882b50b8a)))) (q (q (q (w 0x1cf41a98afd0206 0x26ac35b89891352 0x216c4828119060e 0x25142668bf70276) (w 0x24d4000825b0ae2 0x1afc578859f008e 0x4bc4938b9f124e 0x23740238935118a)) (q (w 0x4be4ae89590106 0x24d44a28a170fb1 0x405481f1008e 0x6520b2c12f0277) (w 0x11245db80611ac2 0x2564000854b03ce 0x5944628047126a 0xd0c030c12f0106))) (q (q (w 0x22a45ea87fc8107 0xcb45eb806b05b6 0x411480831146 0x4ec0308047126a) (w 0x8a45a0825e80d7 0x16d44d183430002 0x184000806b1a46 0x186000806102ae)) (q (w 0x1ae5088ccd169d 0x172c67984830059 0xd24325836718a2 0xa6402389351486) (w 0x17ba016c0610002 0xa82041c6390b5a 0x20c138412f8676 0x11a402f82230c26))))) (q (q (q (q (w 0x15dc2ba837f095a 0x44a2812f166e 0xb4023893500c2 0xb603080010532) (w 0x8cc03181610321 0x9c46bb825f0492 0x41b2802d04ea 0x76c1a6864a80c3)) (q (w 0x41b28b0300c2 0x10b4055824280c3 0x25745e48885120a 0x15c44a283630696) (w 0x24d413c802d12aa 0xa644ac89c3008e 0x184148828b0c96 0x20e17f80638002))) (q (q (w 0xe1c08186e10b6d 0x136c35f89a90d6e 0x335c42d83bf0232 0x23144ac808300c6) (w 0x15c414c82910516 0x2bc40008047126a 0x19fc030802d0b06 0xb632e86ba8003)) (q (w 0xa644ca810d17b5 0x18662b8cbc808f 0x6a2031c67d0001 0x29e2041c151029e) (w 0x204a086c5210a46 0x15044e7413b961e 0x3f45f78c0a82af 0x19bc5f54161856e)))) (q (q (q (w 0xa441458b4d057e 0x5961a18a810532 0xa641488d171699 0x2a4a0b5c34306ca) (w 0x5960b2816b043e 0x23e20b5c6c110a1 0x22e441989330b9a 0x79e485889f125e)) (q (w 0x7c61b28abb1735 0x7ce42c81191185 0x213a10fc6c10ad9 0x1324265847b09b6) (w 0x8a608c87608447 0x24fc5a784cd002e 0x230418386c11262 0x2d3c29b8be68487))) (q (q (w 0x90c491825f86d2 0x90e3608931127e 0x73c1c786f705f5 0x5c08c867d1296) (w 0xda45a78901099a 0x1acc18382430002 0x1b04498893f1182 0x2d3c50c8d7c8487)) (q (w 0x2ff412188571a1a 0x24c449f88d90d72 0x255a121c9530d82 0x90c025826b8d72) (w 0x90c31187fa8487 0xa1612d83128487 0x73c000867d11ad 0x40c52782fb1b36))))))) (q (q (q (q (q (q (w 0x4646b487750ede 0x20ac4238087060e 0x2cdc216846909d2 0x232c5a786b30aee) (w 0x97c467801706d2 0xa405642bf91aa 0xb6e0c88193161e 0x36ec654854b057d)) (q (w 0xafe0258243042a 0xbae0e081bb1129 0x321c44a82a515b9 0x82c15f8d2100ae) (w 0x1ae448342ef9846 0xafc1778c5c8603 0x2d32121c243042a 0xd8c1b28c1d03fe))) (q (q (w 0x2ae46438d530686 0x90e1058243050a 0xd82142c6b910b9 0x1c7a15fc327132e) (w 0x29ec40a42ef8b3a 0xa9414f836305ae 0xa9416b88948627 0x1ae44634325853e)) (q (w 0xc4c1928362864f 0x154463c867a8627 0xc4e1898056864b 0xc4c1b1804b0649) (w 0x1acc57d431386ca 0x16a43da85e0864b 0x15c1a88312865b 0xcee1a688948663)))) (q (q (q (w 0x355a1a2c31305b2 0x6ec626812f08d2 0xb0c00480f901de 0xcc41a283130682) (w 0x93c152889481df 0xcc418982d901de 0x2b92077c31306a2 0x19f455981cf130a)) (q (w 0x3e418e874313e6 0xb0c1628a9f12ce 0xcd415686b30686 0x3bc4388d5305b2) (w 0x2252077c2430626 0x167c4d68b030ba6 0xc445658adc81f3 0x3e61b380f905ba))) (q (q (w 0xea161c6b912a1 0xd2419d403b88ae 0xd9407c82c318ce 0x96c4f3823081f3) (w 0x3e414f82a501de 0x173c5d68576858b 0xe3c00b42d988ae 0x5a189c3d1083a)) (q (w 0xcc62bb842d1972 0x187c2bc83c30c6d 0x30bc19885bd0e82 0xb6418080870626) (w 0xb0c4d2872b13de 0x90c6a98279054a 0x30fc14f82eb064e 0xb6613580f90552))))) (q (q (q (q (w 0xeb2189cc1317e9 0xc4c6178049174a 0x9e42088087102e 0xaa461f829f05d6) (w 0xb1462e826b01f2 0x9ae6a982d90db2 0x9ac18084571c5d 0xa7c17582d90db2)) (q (w 0x380c07ccd5301f2 0xd2c33986a884d7 0x186c30c882f070a 0x93c41742c5949a) (w 0xb66355863b16de 0xeec31e858303ed 0xb1441785c90736 0xc4e40182d90c36))) (q (q (w 0xeec2ef857d0001 0xa7c16c882f0bee 0x330c61342d9854a 0x18ec2dc85f70b52) (w 0x2df439d82d90c7a 0x73c13387250e4e 0x90c35983131566 0x206c07c8a9f10e2)) (q (w 0x2dbc41742d984d6 0xcb219dc2c519e6 0x109c21483cb070e 0x2acc0e782d900fa) (w 0x18ec40185b90bee 0x2a7c43882430c7a 0xb66152826b1036 0xadc0278b190639)))) (q (q (q (w 0x433686a4809f 0x1eb44b38335009e 0x18bc6a283611566 0x2a7c2dc82070b96) (w 0x11d405f432d854a 0x469380171aca 0xd0c34f896716fe 0x2a7c43880ef0d66)) (q (w 0x17dc135816b01f2 0x19b45bf8000817f 0x2fc11886a912ce 0x3bc12d8ab30f5a) (w 0x26b40b58307036e 0xcb431c85f7153e 0x113452683850d82 0x3e443882d908a6))) (q (q (w 0xa94135881b0486 0x34ac0ee81b0817f 0x246c1c387a11382 0x4644b387610496) (w 0x400b804b1aca 0xc1c19680bf0cfa 0x2a7c43882430d82 0xe1415289ad02d6)) (q (w 0x114c22680f9149a 0x2fe135881b05b2 0x2aca012c0250461 0x196c22987c70626) (w 0x1aa42fb82c50002 0x20bc1a58b6f0776 0x3e454f887101ae 0x1b0405f826b1036)))))) (q (q (q (q (q (w 0x2a84186882e81af 0xd2c41741dd86c6 0x7760ee8aa10497 0x259a125c34f0495) (w 0x2fc125802501ae 0x3e413580ef04b6 0x35943218760804b 0x2a7c0b580170232)) (q (w 0xe6c0f085b6817f 0x2cc41c28cff0b92 0x220429d8a8d14f6 0x19042c18ad5017e) (w 0x92c012881b04b6 0x2fe07c826b03ba 0x40c4d28c4305f5 0x11d4262878d14ba))) (q (q (w 0x464417866f131e 0x5c6b2880b039e 0x90c359867d1566 0x5ac1258a9f01de) (w 0x35e13580f903ba 0x2fc4b38a830461 0x96c0ee80d70002 0x3e4135824b01de)) (q (w 0xe6c0fb863c817f 0x14ec5338b310b92 0x81c2528ade81af 0x1a8c34e8361131e) (w 0x263a0eec2a50376 0x18ec59884af094a 0xa940dd867d03ba 0xcd4027896683bb)))) (q (q (q (w 0x2acc5e28d45039e 0x33cc3e785b9040e 0x13e1528a9f17da 0x5c6b282291101) (w 0x2dfc0b58ab301ae 0x8c417f830f12ce 0x13c2fb86a306c2 0x6ec0db8a9f10e2)) (q (w 0x7742c18001054a 0x9ac40d8025017e 0x96c12180ef01f2 0x13e3e78bc4804b) (w 0x2fe07c83511389 0x177a06bc4b30bc1 0x73c2be82670ade 0xb841b0416b8d66))) (q (q (w 0x20bc2a086a903bb 0x2204125861b0efe 0x90c21680d707a2 0x3e405f8871004a) (w 0xa7c1e4882e81af 0x2fc12580d7009e 0x365467a404f81f2 0x20bc337865908ea)) (q (w 0x5c20685b9115a 0x43938a4f0e76 0x2acc0e7816b04ce 0x3bc12186b30b0e) (w 0x92c54f8871004a 0x35e02780f9017e 0x220433e85411115 0x1c945be85e107a2))))) (q (q (q (q (w 0x172431e827904c6 0x90c359837906f6 0x3e443880250822 0x14120b5c0d7009e) (w 0xb1400b851f08f6 0x1e5c13182790c76 0x17843e687cb14ba 0xcea0f0c6b307a2)) (q (w 0x7844408a67144a 0x21c401282430c82 0x387c0b580bf01f2 0x35c031804f01ae) (w 0xd9415489e2809f 0x7046a340d7810e 0x92c14f882f1732 0x8c44ce896682d7))) (q (q (w 0x2acc2be86a70cb6 0x21c4077825b02d6 0x41218279153e 0x17dc14f882f0902) (w 0x92c01280d7009e 0x259a0b5c0f9017e 0x196c32482b70462 0x10b44f885d70d4e)) (q (w 0x137c240800102d6 0xa7c131882f0e4a 0x90c12d86b304f2 0x17dc54f887101de) (w 0x2fc12580d7009e 0x20ba077c0f9004a 0x92c51286a703ba 0x2a84417416b8c82)))) (q (q (q (w 0x3bc0b580010902 0x92c06b804f0bee 0x380c01280f9017e 0x380c55c402581f2) (w 0x2fe2448794809f 0x7040dd81bf0f29 0x13e012804e81df 0x1e5207cc66f146d)) (q (w 0x15a0b5c34f0696 0x2932012c04f004a 0x40c439404f8a96 0x2eca0eec6b314ba) (w 0x2b0a0f0c8950622 0xc9c35982fb05fe 0x46400b41f793e6 0xc9c142872703ee))) (q (q (w 0x21c113830083ef 0x30fc0fb826500fa 0x1acc58182790552 0x323a0fbc0570382) (w 0x7da113c0250a96 0x376435442298a96 0xd2c1148575176e 0x2e6427841f783ee)) (q (w 0x7044128579103a 0x8a619381cf0586 0x2e742ba84ad00bd 0x15dc0e081bd08ba) (w 0x37fa114c22908f2 0xd2411442318552 0x90e234807e8453 0x8a42bb86331605)))))))) (q (q (q (q (q (q (q (w 0x18bc318807e84d7 0x15e41db8d4a858b 0xb662db8b030c66 0xab415b8b2918b9) (w 0x14e46174313864e 0x5c08c83130ab2 0xa141938579099a 0x70441243138002)) (q (w 0xb642bd85e70626 0x8a4135867d058a 0x73c1618025038a 0x7de11381f7064e) (w 0x128c2ac8515185d 0x2cdc2ba8017099a 0x17bc1e585c0844f 0x2fc35742298bda))) (q (q (w 0x7dc02b816b037a 0x7dc0b58b9a83ef 0x35d45a68be482d7 0x982135c02504b6) (w 0x9ac0df829f069e 0x5ae0fb802502d6 0x225414f831106c1 0xd340b5805703ee)) (q (w 0x5ae0fb816b112a 0x45bc82b90439 0xe441c782c30cfa 0x68c19385d506d6) (w 0x99c02d827b0836 0x28a44ff841904ca 0x77439c87350eea 0xb6c08c814905f6)))) (q (q (q (w 0xc9c12d86b3002e 0x10b41b382ff050a 0x1fc22b8301010e 0x5ac1528243187e) (w 0x16e19a802500ae 0x776326847b185d 0x415f857b041e 0xc7c33e85b718ba)) (q (w 0xb6c1c781490586 0x137c20d8387002e 0x1cd410589eb13fe 0x16c17b83250e72) (w 0xcd4193825b0d66 0xd9c10381f905fe 0x115c1808087085a 0xa941218c3f00fe))) (q (q (w 0x77202dc05702d6 0x89c39a874109be 0xc9c02b86b305f2 0x7de35c894683bb) (w 0x83e20d8a610445 0x2c7c2bd82b903b9 0x83c1c383890b6e 0x13d423d81450796)) (q (w 0xc9c142811903ee 0x5140aa8c2e828b 0x96c00b82db0292 0x118c21681f905fe) (w 0x2e7424b8367040e 0x115c18080870376 0xa941218c3f00fe 0x7340cf805702d6))))) (q (q (q (q (w 0x73c161867d0002 0xa941b2832700b6 0x6e46d5816b00ae 0x18543c1405b82d6) (w 0x15dc5db8d67070a 0x15c22f8a170a96 0x3be012805b01de 0x28645a78bb9166d)) (q (w 0x183c0258d0d162e 0x94077805b04b6 0x3bc6c1805a828b 0x225455b805a82d7) (w 0x7760a280ef19e6 0x77414f87cf102d 0xbaa0b5c0ef02d6 0x2c0c44a41dd837e))) (q (q (w 0x2fdc6bc8ce90c66 0xa944d641f783ba 0x184430981f6841f 0x16c01281dd02d6) (w 0x50a0a2c14501de 0x8c42588895061a 0x7dc6c18bf7070a 0x50e686820f03ba)) (q (w 0x12740a18a9104d5 0x9468685d1150e 0x16c077820f028a 0x92c53d8b8880b7) (w 0x354c0128ab9166a 0x27ac16740ef80b6 0x1acc3f787eb14ba 0x35c5cc842d04f2)))) (q (q (q (w 0x3bc2e486711036 0x20bc24086ab095e 0x183c53d8261053e 0x9459a824b1a92) (w 0x50e02d8ab91aa6 0x192415b804b12cd 0x46a4865b153e 0x98414f882f0902)) (q (w 0x183c59a824b14f6 0x16c55c80251aa6 0x15ec11441438286 0x10b440d80d70286) (w 0x3bc2e48b990ce2 0xa7c257882f0902 0x1aac1308d4904f2 0x1acc59a824b14f6))) (q (q (w 0x2ae40128d530c1e 0x142444040d780b6 0x2a143c881490a22 0x269417787ab0e4a) (w 0x147c13c829f054a 0x29ec35582611a92 0x2acc3078a9f04b6 0xf2c5aa820b01ae)) (q (w 0x16c6a98ab913a6 0xd0c70a40ef804a 0x2ae4012825b01de 0x354a077c05b1aa6) (w 0x21320a1c05b06a2 0x16240a182610902 0x183c06b80ef0b2e 0x9402d8ab91aa6)))))) (q (q (q (q (q (w 0x4c5018ab8804b 0x2fa02dc6b3004a 0xd9414c828b0522 0x1abc35980250026) (w 0x193c000405b80b6 0x16e1a8805a817f 0x9400989d900ad 0x60206bc05b0d66)) (q (w 0x6a4041812f020e 0x77467b8c51014a 0x11c543807b04ea 0x7e46bb81b7135a) (w 0x35c103863d08d2 0x1acc01280130532 0x35e02d8d5300ae 0x15c14c8b0303c1))) (q (q (w 0x1acc012801300b6 0x15c0ee870101ae 0x2102012c05b1aa6 0x20446f40578332) (w 0x17a02dc01d159a 0xb7c16e81890812 0x35e5c789528103 0x9423d865d1695)) (q (w 0x14a43018bae81df 0x31a420c4107804a 0x271c0438db2825f 0x51665889028287) (w 0x160a0b5c6590001 0x195400041dd8c82 0x7de329800083c3 0x15a210ec6410925)))) (q (q (q (w 0x943444223804a 0x8a6012868a844f 0x1a1a118c0250d09 0x19042484243804a) (w 0x9ae32084948497 0x18aa13dc48d0001 0x943134285804a 0xafe01286948573)) (q (w 0x18a2161c0250d35 0x9434b42c5804a 0xb660128566859f 0x18b2175c0250d31) (w 0x19042c442ef804a 0xc060128a3e85f3 0x276a189c0250e79 0x944c0431f804a))) (q (q (w 0xc9e0128988864b 0x1ada196c0250b8d 0x9450a433b804a 0xd3e0128a5a868b) (w 0x1e1a1b0c0251355 0x944474379804a 0xf1e63a8000875b 0x222a1e6ccb70001)) (q (w 0x19043e043d58c82 0xfd60128c7c87b7 0x482153c641054d 0x19040ac4121804a) (w 0xfee3ee800082b3 0x207dc0fb0001 0x943d442c18582 0x109e3208948882b))))) (q (q (q (q (w 0x2efa218c0251305 0x946824435804a 0x1136012897e8897 0x1642229c02517f5) (w 0x9429a445f804a 0x1216012860888c3 0x154a026c0250099 0x945a2448b804a)) (q (w 0x1246012873e891b 0x185a165c0250595 0x9460344938c82 0xd5e0128356892b) (w 0x2a921a9c02506a5 0x94022449d8c82 0x128e3208dea808b 0x1eda18cc0250631))) (q (q (w 0x9429844af804a 0x12ce32088888963 0x2f5a267c641132d 0x945b944d38c82) (w 0x1446693800089c3 0x93207ec02501f9 0x306a126c0250c82 0x94140452f804a)) (q (w 0x14c601288988503 0x2a6229ac02519f9 0x9401c453b804a 0x14f6012856a8073) (w 0x12aa2a9c6410bf5 0x19041ca44ab8c82 0x15660128c0a872b 0x339a2b3c025199d)))) (q (q (q (w 0x190408945698c82 0xeee1dd80008227 0x2802029c02500a5 0x190447a456b804a) (w 0x946a7456d804a 0x15c60128c168adf 0x22b9c0251925 0xcbc000454d8a9a)) (q (w 0x160e0128d98865f 0x244219ec0250679 0x942ed4585804a 0x162632085948b0f) (w 0x9fa1e9c02507a5 0x150c000427f804a 0x8e601282388a87 0x1aa25ec0250979))) (q (q (w 0x9468e406b8c82 0x18601280608b17 0x5822c8c0250d05 0x12040004025804a) (w 0x607c800082c3 0x3e648d8187126d 0x2b720ecc29903b1 0x61c4634481836e)) (q (w 0x1e0449b4187916e 0x16564838b91107e 0xc050822b114d 0xde42be8df28457) (w 0x16a626a891a8b3b 0xacc07182d50ab1 0x7f216ac33b0dbe 0x288c45741fd8406))))))) (q (q (q (q (q (q (w 0x232a101c8d911ae 0x16b646d88d10d86 0x14a2d9c2b70625 0x196c19345b5856e) (w 0x7545dd45bd8a22 0x13b22e0c8c714aa 0x17dc16744ed8a8e 0xa645478639066a)) (q (w 0x171e36188c28a8f 0xdfc1f0853f07b5 0x38bc20382a687c3 0x22f4275881717ee) (w 0x141429383768a7f 0x38408f83d30dfe 0x65c1738b23003e 0x22c443188bb08f6))) (q (q (w 0x2fdc1f880170252 0x2b141b0879715fa 0x205c24388b3068a 0x8c42e18b6b09d6) (w 0x1fdc29f88c70cba 0x230c2668ce3064a 0x92a070c8bd0e02 0x55428b818101e2)) (q (w 0xffc20480e1116e 0x2fdc27488171c5e 0x1ea070c8bd09d6 0x63c12a805d0192) (w 0x22ca02ec1810306 0x1ddc37e8c651612 0x44408a805d0292 0x1e5c26184c5003e)))) (q (q (q (w 0x5c1b0847b15fa 0x22ec1bf8497095a 0x211467184cd10c6 0x22f40708205116e) (w 0x293c1a2401f8aee 0x13c2064c19700bb 0x7e070801f176e 0x7c28f854b0b81)) (q (w 0x228200fcce3099a 0x13fa070c1db0526 0x331c00b40f1917a 0x60e28f842d023f) (w 0x258c459839b0e65 0x139416688bf0306 0xd4423c82ff1186 0x338c0cc8829182a))) (q (q (w 0x22e2078c0f10a3e 0x3c642280f10a96 0x2a844618447023d 0x147c6718c1517c2) (w 0x47e2a588b901e2 0x204c6a1810114ad 0x60c6fc8d8c8307 0x350a0c1c8bd09fe)) (q (w 0x60c64e812502e2 0x6720c1c8bd09fe 0x36320cecc9d012a 0x9560c780d500e6) (w 0x1ddc12a808f1af5 0x10c0c18965033a 0x47c41488bd09fe 0x32246c440f181e2))))) (q (q (q (q (w 0x3c41a88c1506ca 0xb8409e8daa823f 0xd442ba86a91782 0x211450e8be08307) (w 0x6640c188b8833b 0x47c41480f1033a 0x1f9c3544183982a 0x9561a88bb70aea)) (q (w 0x95445c81990339 0x3c445e8c150306 0x4fa078c11f1052 0x4246c4411f9b1a) (w 0x364039811f027f 0x5e41af40d981aa 0x3460688073023e 0x259437383491b11))) (q (q (w 0x34c09f88bd028e 0x295a068c0d901a2 0x366080808f012a 0x364068808f023d) (w 0x7fc279408f81a2 0x23c55e8be081a3 0x295c0328078811f 0x5fc0858101070a)) (q (w 0xdd2032caeb117a 0x1ddc03284f30212 0x32c020803f0086 0x2baa021c08f018a) (w 0x3632020c08f0082 0x1ddc0c781331bda 0x104021808f007e 0x2ef4100811e8083)))) (q (q (q (w 0x10e1b18aeb135a 0x10e021825117c1 0x1962fc83d10501 0x3bc08387b30435) (w 0x18c32e8a55002e 0xa0c2878065117e 0x2f845318893010e 0xf0445b814705fe)) (q (w 0x230c237846d0a72 0x231c67188b11176 0x10b4020882901e2 0x10c20288bd12ca) (w 0x290c5f040659166 0x1c0423583c1028e 0x22f44b2804100ca 0x26b2032c043080a))) (q (q (w 0x2adc52184f31b0a 0x2b3c0518d8c80f3 0x11cc1e082b10282 0x259403c840501e2) (w 0x22f40328ba9117a 0x35e2032c0430082 0x29c452b40798a92 0xcac047c6cb0eee)) (q (w 0x338c66388b4818b 0x314459843b0a3e 0x10c03280791172 0x10e0208829117a) (w 0x242c45c86eb002d 0xd9409e8d850aea 0x4240208ce306c6 0x644021817102de)))))) (q (q (q (q (q (w 0x2bdc45b80f1118e 0x13e445b40659b1a 0x230403187990cba 0x230c2b389a7117e) (w 0x15d445782a51172 0x308c1b3833515d6 0x4dc09a836302f6 0x21c0c888b50266)) (q (w 0x1943a781511126 0x20a407888c719c6 0x23c45980430082 0x38ba020c0430202) (w 0x18c6ae4043917a 0x7c1b28367069a 0xc943fb84691186 0x1966c4857719c6))) (q (q (w 0x362406d817d1735 0x19440b8965078a 0xb0a032c041117a 0xc9419385931012) (w 0x12a41d281e91186 0x218c28f88170a92 0x231c67188bd1162 0x1e60f284cd01e2)) (q (w 0x23e3fb806316a1 0x32e4062c063117d 0x82c1388893010e 0x1b7c5c181490642) (w 0xd8419d8bbd13de 0x2cdc00b88b3095a 0x7c671845d0906 0xd04457820703f2)))) (q (q (q (w 0xbfc03c8577085a 0xd9419a8aeb06ce 0x23a03cc829117a 0x230c192801f099a) (w 0x338c1b382ff00f2 0x1f5c2c982c480f3 0x143c2dd8325088a 0x79403188bf16d6)) (q (w 0x22c44318b9b15d6 0x231c00f84cd19c6 0x3614461827901e2 0x104032882900f2) (w 0x1e62b380c480cb 0x2bac0bb829105b5 0x15e440b84511736 0x10445e8e010aea))) (q (q (w 0xc9404740c580ca 0x2eec17f808f9ab6 0x147c1b2833506ce 0x3c44638ce30aea) (w 0x31606280650082 0x32e45e82a10ae9 0x19406580c51185 0x31613e873680cb)) (q (w 0xb3445f8a5500c5 0xbfc6b288c719c6 0x6644148d8906ce 0x10442280651172) (w 0x1bac36e40cb81e2 0x18c31e88bf085a 0xc9c4f78afd0cce 0x338c458886306c2))))) (q (q (q (q (w 0xbfc6b28017118e 0x230c57c88b301e2 0x2bac1b382070196 0x6644148d891736) (w 0x10442280651172 0xd9c6b282ff14aa 0x22e40cc88291b12 0x3c44638ce300ca)) (q (w 0x2c0c032c041108a 0x15141da8d8a8197 0x6e445e85750af2 0x7c03280cb037a) (w 0x22e42728a5481b3 0xd241b182ff01b2 0x211407888c719c6 0x22da06cc0650082))) (q (q (w 0x10b406786eb159e 0x5c07888c719c6 0x10442281991052 0x2b445e740cf8196) (w 0x22cc45f8193032a 0x1bac4b182cd16d2 0x3c44638ce30a4a 0x2b0c17f8d65002e)) (q (w 0x20a415488c300ca 0x32c02088450332 0x5fa067c8b9019e 0x31e0aa8acf018e) (w 0xb7c06380cf116d 0x32c41483491586 0x10442288b90332 0x23c46140c780ca)))) (q (q (q (w 0x3640208ce30552 0x23e0328ac305fe 0x21ac65c83f30839 0x22cc19c8087071e) (w 0x17942fb84230586 0x5ac45f8637115e 0x199c2888063086e 0xd84193880913de)) (q (w 0x5c6398353064a 0x27b426683c3076e 0xed444981f11b16 0x17c28f88170a8a) (w 0x2f040478829020a 0xbfc16b82e105be 0x22c443183491586 0x6e40208ce3117a))) (q (q (w 0x36403282c9037a 0x2c0c07888c7018e 0x31c45e820500ca 0x338c1928d928083) (w 0x230c00f806300bf 0x23e1a8854c80cb 0x356c216846900c9 0x19645e8e0117b2)) (q (w 0x2c7c20e854f0a11 0x11dc23e8111022e 0x22ec59f838f0a5e 0x2bf44f7884510c6) (w 0x22fc67183610f2e 0x31c39988b2818f 0x22dc00b8d5b00c6 0x352c1d283b70a72))))))))) (q (q (q (q (q (q (q (q (w 0x7c03285770a3e 0x19645e8bd91c02 0x44406483410581 0x54c053819110ca) (w 0x31e208806d18a6 0x1b1415e814d0869 0xd407f86f30e62 0xc9c098812d0cd2)) (q (w 0x1c0c02088b110c6 0x18942c84035864a 0x3614461872f0616 0xc241b38ac304f2) (w 0x22c4431803505fe 0xc9440487f70fae 0x1bec07f812c806b 0xce41b181af05fe))) (q (q (w 0x11f401a8335066e 0x32401b84c508ee 0x1c0c02088631176 0xd61b08afd064a) (w 0x4440c88b090eed 0x356c00b8845006a 0x28ea01bc41100da 0x3a4224801f011e)) (q (w 0x31c4578037118e 0x5c0328829117a 0x22f410240379ab6 0x22ca01bc037116e) (w 0x23e45f80370662 0x33d403e85bf0839 0x45c4f78afd032a 0xe3c29783610222)))) (q (q (q (w 0x205c0c383a5002e 0x22f443188bb0a96 0x31e45b84cd108a 0x338c065c9eb06f1) (w 0x18c45f80c7011e 0x23e01b88b3003e 0x23c04383b51125 0x19441480371166)) (q (w 0xd201bc8bd040a 0x65408880171ab6 0x338c03e8c53115e 0x14e445b80651052) (w 0x21142ba80e9118e 0x131408a83d2806b 0x159c02f85bf00c6 0x22ec00b8d5b0722))) (q (q (w 0x2bf442288b110c6 0xd844f7841b0832 0x10b4032882919c6 0x231c29c88b7074a) (w 0x15145ce88c301d2 0x15d440b84511166 0xd601a8579117a 0x295a02fc0791165)) (q (w 0x224c564874f031a 0xf4a03cc07d010e 0x11ec2588b2301ca 0x106c2b3805f0722) (w 0x2b1400b80790832 0xd841a2803513de 0x114445b88c31166 0x15142168b9d074a))))) (q (q (q (q (w 0x231c28f88170a72 0x22ec07485750af2 0x338c45e88b110c6 0x2e9a01ac0651052) (w 0x159c4f788bf079a 0x1e410288b706c2 0x10b41ff84071166 0x10c4618017090e)) (q (w 0x2fdc27587010a92 0x22f401a801f006e 0x7e032882919c6 0x2e6c355861517ed) (w 0x152c1a885751c06 0xde2928bd0806b 0x1242021c08708c1 0x1f4230405f8292))) (q (q (w 0x1e656b892e80cb 0x235a047c29904c1 0xb0a063c01d0096 0x1c4437183390c0e) (w 0xea401083970eba 0x28cc5f2402183da 0x51a067cd071a92 0xb3201fcbf3007e)) (q (w 0x320c18940d989aa 0xadc6d4884f0962 0x2a470e40db908e 0x3c417f80da81d3) (w 0x36e4298347182a 0xc4c06482b7119d 0x45669888d08217 0x45e00e8b151baa)))) (q (q (q (w 0x42c69484d711a1 0x45c19d81030c86 0xd4402580f10232 0x152c2a0801701b6) (w 0x66441a40db8a3e 0x65a078c92d10a6 0x36fa085c47b0a0e 0x1efc19641178696)) (q (w 0x4ce23d8b24823f 0x22ec296865d023d 0x3e427741359162 0x4de32e83ac81f3) (w 0x10445985c71171 0x4fe08c8d28827b 0xd120a0c51f0919 0x10b429e4147958a))) (q (q (w 0x34bc267836282e3 0x15620bbcc530682 0x2c54009417988f6 0x20aa0bbc17702f7) (w 0x1f44688d31077a 0xf2c56785391bde 0x11d428c851d0a3e 0x5f600e8847026e)) (q (w 0x55a0c1ca7f104d 0xf841638def00f6 0x5c0c1817d11be 0x87a0c3c01d1762) (w 0x1b446881150876 0x4ba0c6c01d1056 0x1ac46d8977087a 0x197c4f5879f031a)))))) (q (q (q (q (q (w 0x366c2b7878914a2 0x37409188471aaa 0x209c03e882b0222 0x1b40c98def0322) (w 0x7443388d311aa 0x5c0c38acd00b6 0x5dc5d8801d115e 0x10ec0aa824c830f)) (q (w 0x22bc036882b022a 0x9ca0c6c01d11a2 0xa5c04d80970106 0x42c0aa8acc812f) (w 0x10446a88bb70a3e 0x4646aa814900da 0x744578847002e 0x1ac0aa805a8217))) (q (q (w 0x5c04b818d0216 0x2822035c01d11aa 0x28c204bc16302ce 0x16c39683630696) (w 0x1ac0d58ac9012e 0x5dc00e8bb1030e 0x12c434985588217 0x61e15b847b0922)) (q (w 0x6363918a6f069d 0x23f463b8535127d 0x247c2cd83810b2e 0x7041d98a30831f) (w 0x23520cec1bf0376 0x12c42b88b23062e 0x2b1429c891f08f6 0x109c5dd8345066a)))) (q (q (q (w 0x7040df81bb1122 0x27740c741b98a3e 0x1344435894107f2 0x89c12184e7099a) (w 0x21f419b836305fe 0x63e120833511d2 0x371c0c7843711a9 0xd144b881b900c6)) (q (w 0xd3c53782bf066a 0x7040df81bb1122 0x3024193418f8a3e 0x63e29c818e83cb) (w 0x23f40f4cc290025 0x277414c88350403 0x10b415c894116f6 0x1b6c0e0857906ca))) (q (q (w 0xde4266868113d6 0x802120c691066a 0x292c14c8835085a 0xb344a08b7b0fca) (w 0xdf41b1836505fe 0x6ec0df8dc70b36 0x63c12082018382 0x18c6e38891066a)) (q (w 0x6e40e081bb037e 0x32120c7c37913d6 0x10b441a88fd1852 0x13ec2348a4b0532) (w 0x371c2cd837d0fca 0x9060e081bb037e 0x37a461087b10719 0x17e4407828f0c0a))))) (q (q (q (q (w 0x8041208941059a 0x371c474887d0b1a 0x7040dd81bf00c6 0x27ac1a2873b117a) (w 0x199c33482c306f2 0xd3c537851f05d6 0x21f414785928403 0x7a441a424191d2)) (q (w 0x15e421684690532 0x250452588fd09f6 0x80426684d90482 0x27ac0c782c305d6) (w 0xd3c1bc873b14de 0x371c28f8891068a 0x7040dd81bf00c6 0x63e48781b9117a))) (q (q (w 0x5de169817711a9 0x235415b87bd0ab1 0x82c61684d31482 0xb42fc85e1066a) (w 0x165c0ac893f07ca 0x188c448838106fa 0x6ec0e0834f16fa 0xe0c1ed83cb037e)) (q (w 0x82c01288d482b3 0x5641ea85ef12be 0x165c12d8177123e 0x63c2cd83830702) (w 0x7041a28ac5084e 0x6e656a81bf0376 0x2c5c0128215127d 0x792012c01311aa)))) (q (q (q (w 0xd0458b41e5970a 0x79419a802d127e 0x109c0c788910372 0x243c0df81bb0382) (w 0x136418182d08373 0x16345b584e709a2 0x25c42dd88e910fa 0xde436d834f14de)) (q (w 0x7961a2873b051e 0x2e142bb842d0715 0x18c6e383250b76 0x7040df81bb0372) (w 0x30920dcc8bd031e 0x18dc2168cb9010e 0x20d427d859b0b32 0x7a61bc89eb11fa))) (q (q (w 0x21c1c382690025 0x17bc20c841700fa 0x165c1ed83d50796 0x10b42cd83830702) (w 0x24fa100c06311fa 0x247c63b817705c6 0x24ec03184270402 0xde456289eb03d2)) (q (w 0x6ec1c08597068a 0x13ec0c781c1037e 0x18dc2348835085a 0x292c47e859b0b32) (w 0x243c45e81b91282 0x1642027c04f033a 0x1a4c6f485e1046e 0x8e45be8a6f0db6))))))) (q (q (q (q (q (q (w 0xde40f280d90602 0x367c49f85f9069e 0x8b43ce83cb123e 0xdf46e38a771ba2) (w 0x2244474887d0b1a 0x7040df81bb12de 0x387c4a0843911fa 0x5de027892d085a)) (q (w 0x247c61181590049 0xc9c3ce851f05fe 0x18c2138dd10602 0x250421c88fd02ee) (w 0x13c496842d1c3e 0x6fc0dd896f1122 0x29da0acc8bd0382 0x6fc0dd81c10b16))) (q (q (w 0x5660ac804f125a 0x308c4a085470049 0x147c295891f101e 0xcd43a38315059e) (w 0xbfc1818c090462 0xd3c193897114de 0x109c45e8dd1068a 0x23a443e859900c6)) (q (w 0x25bc448804f125a 0x960e081bf0376 0x2b3c1958b131c45 0x11ac07886eb123e) (w 0x18dc27d82a9085a 0x16641c1838106fa 0x2244027892d0b36 0x7040df81bb12de)))) (q (q (q (w 0xc941c540f182b2 0x13c4968835088e 0x2c4c6fc8a4082b3 0xe0c1c0837d0656) (w 0x566078894102b2 0x302461083350585 0x29bc3348667060a 0xd3c0f283530886)) (q (w 0x23a443e85250dd6 0x37444b78891125a 0x25042dd88bd009e 0x946e38a7701e2) (w 0x5de0e081bb037e 0x564429830701b1 0x22f40278dd1125a 0x29dc07889410b76))) (q (q (w 0x6ec0df80251b8e 0x6740bb891f0382 0x1f418c8a56804b 0x13e25f80a30052) (w 0x13c6e3856900c5 0x2ffc64a877b042a 0x6d40d881ad0666 0x12fc62a81a90366)) (q (w 0x3dc01480ab0146 0xd82027c0250a1a 0x12945c140f197a6 0x2e3451d415986fe) (w 0x1d044524177804a 0x49c4eb85790aee 0x5dc555802501ee 0xdfc1ee848e82ef))))) (q (q (q (q (w 0x17602e84c4831f 0x444208806d1aca 0x67600b817708ea 0x6e61f780a319a1) (w 0x6c40da8dd100b9 0x104403683e70366 0x5dc07b84750222 0x6ee0ce8017024a)) (q (w 0x6ec07b818f0371 0x6d46e88038831f 0x144c50381b30362 0x49400b818f07ca) (w 0x444208806d033a 0x64a0c7c17701ee 0x13e0c7851b009e 0x5a0cec2b71645))) (q (q (w 0x11d408883870996 0x13e0aa804e8373 0x123c1bd80630745 0x13c07b803104d6) (w 0x282410a83188377 0x62c2fa83330ef6 0x6b462a842b00fa 0x18c3ad8a570352)) (q (w 0x6ec560801301ee 0x2044208806d031e 0x6fe0dd818f0982 0x2740c580a31705) (w 0xdfc25384a50856 0x13c0dd81bf043a 0x562027c0f7031e 0x2740c5824b094e)))) (q (q (q (w 0x142c43b415981ee 0x62c21583cb0a26 0x62e07b84750292 0x107c3678c910ef5) (w 0x6e40c5819300fa 0xcec57e879714ba 0x31546258a0906c2 0x1040e781a9035a)) (q (w 0x3dc70e8013009e 0x2ce20c5c41100da 0x84c0f780f10726 0xc642308017046e) (w 0xbec17e842900fa 0xd1457e89f30372 0x62c6258a0906c2 0x10423a8111039e))) (q (q (w 0x6a43a58c55009e 0x3dc70e80130eae 0x3c2027c41100da 0x564031418b870e) (w 0x56607b804f0eb6 0x10aa0c7c26b00c5 0x64c0c785130316 0x444208806d02b2)) (q (w 0x13c3ad801708ea 0x5dc6b2404f81ee 0x1044036805d024a 0x13c00b84750222) (w 0x18445f6404f8982 0x17610382a50902 0x114c19d8143183d 0x5660aa84b28287)))))) (q (q (q (q (q (w 0x284a0bbc0250709 0x94533418b804a 0x6e60128b9c831f 0x320ddc02517ed) (w 0x94005400d804a 0x1e01280068017 0x25920dfc0251999 0x945b341c1804a)) (q (w 0x7a60128a1683cb 0x12d20f7c0251441 0x945cb4201804a 0x8b60128c9a843b) (w 0x140211bc02517b1 0x941104239804a 0x90601287408443 0x6a121c025102d))) (q (q (w 0x944ba401b804a 0x9360128b4e8497 0x26da128c0250e01 0x944344255804a) (w 0x9ae0128d1884d3 0x1152140c02513f1 0x940d34283804a 0xa3e0128bb4834f)) (q (w 0xe52149c0250955 0x942d742a1804a 0xafe0128d00857b 0x121a160c0250ff1) (w 0x9402442c7804a 0xb3e01285428093 0x242168c0251929 0x9412f4091804a)))) (q (q (q (w 0x986012826084bf 0x2eaa102c0250409 0x9401a42d7804a 0x23e012808e806b) (w 0x18a012c025007d 0x65417f81110b66 0x98c03e801d1586 0xcec2298a5d0f5a)) (q (w 0xa7c0098dbf042a 0x24c413c8299054a 0xfe46888b9003a 0x160a14fc1191635) (w 0x36fa170c3350292 0x2c0c1b383510902 0x872171c3651486 0xbae58183671a7e))) (q (q (w 0xfc17143099486 0xb8e59e8db4807f 0x29404d89e5140e 0xd844f7807d0142) (w 0x23e4468801d1262 0x9cc5b882328617 0x7143c582fa862b 0x741a289f316ee)) (q (w 0xc2a18bc8b911a2 0xfc18b89330156 0xc2c499431782a6 0xc2e18b89e1007e) (w 0x24cc4f782e313c9 0xecc0b281d906c2 0x29404d8a070616 0x23e4498807d0142))))) (q (q (q (q (w 0xc5c0c9831713c2 0xd8c14881168143 0x28417f8d7306ce 0x9e419a8590822f) (w 0x59617f836706c6 0x592171c32b140d 0x56c19287d71012 0x28408b89371266)) (q (w 0x45c0ec803e8143 0x741d988d0822f 0x56c08b80a082b7 0xd8c1488d6e8143) (w 0x76208bca6306ce 0x56e14c83650686 0x13220ecc48106b1 0x14242df8413023a))) (q (q (w 0x2bf42b28433095e 0x106a185c3610f2e 0xdc442f412f825e 0x2b14031831786de) (w 0x225a190c35b068a 0x12c479832102b6 0x85429843218baa 0x741b8836d1762)) (q (w 0x2774050432d9192 0x2bf426184cd09aa 0x238c15b864d0fda 0xdbc1b8836b00c6) (w 0x383c20e43319192 0xd8429889ef0416 0xa6419888e10667 0xc84464801d065a)))) (q (q (q (w 0x17541b8836d06d6 0xdb41b583328643 0xdc45b1432d86e2 0x18c0a3c14706de) (w 0x13b41534331803a 0xc5c479860f037e 0x1334261878509be 0xa9e471836f06d6)) (q (w 0xcc6198804b1191 0x147c024850511c9 0x130c26a88e70aea 0x1fb44248afd0f2e) (w 0xcc44798317026e 0xdb41b588e3054e 0x18c19088ed06de 0x1d2c14c8d38854f))) (q (q (w 0x8ac05587a7032a 0xdac0784317854e 0x1072078c8e306de 0xdb40ca807d0196) (w 0x2384078811106d6 0x264c1bc40cb862e 0xc5e0e785ab01e3 0xdc41b580cb112e)) (q (w 0x225a065c2a711d6 0x741ad88c904d2 0x56e0ad80cb8196 0x56c464801d0659) (w 0x56e06588ed0532 0x17742dc85f712c1 0xde439d87c90b4a 0xdac0ad806d068a)))))))) (q (q (q (q (q (w 0x32c476837106da 0xc5a065c2a711d6 0x23ac065889706b6 0x32e1b8836b054e) (w 0xdac0318c5b11d5 0x51a0adc0f106e2 0x740ad4147803a 0x232406588ef028e)) (q (w 0xa5413a40cb9bf6 0x32e06588b0828f 0x18ea0a3c1db028d 0x92411c401b8036) (w 0xae0db802a82b7 0x32c291852118b1 0x22c04486c483b7 0x6ac4ec40898196))) (q (q (w 0xd9c0738a308493 0x9a614c8aa11606 0x26c33581150089 0x314413a863902aa) (w 0x1b420881f9040e 0x744688b6100b6 0xd9c00b81190622 0x211c45782991606)) (q (w 0x74134805b040a 0x11658a83b30492 0xd2c124c2911461 0x9a66b9836306ce) (w 0x9e414b84151055 0x11400e88db00da 0x1bc5488846852b 0xe3c45787d714a2)))) (q (q (q (w 0x42c0368017018e 0x12c00e8db7037a 0xa9c2dd8294854f 0x31c022801d11b6) (w 0x2a6c6db81bd0216 0xa561a583650096 0x2c7418381190b61 0x31c14889ad108e)) (q (w 0x5c249810b1462 0x11446d8a9b1b6e 0xa5400e804b115e 0x2a6c14582488217) (w 0x35cc0d583108493 0x381406341b7836e 0x2c7418381190b62 0x6dc51889ad108e))) (q (q (w 0x236c54d80170492 0x7402588af008a 0x42c65d41b78216 0x2a6c1348045036e) (w 0x6ac134410b8096 0x1ac0be41ab9536 0x42c02d88df1536 0x236c58e85b111ae)) (q (w 0x211c08c8307008a 0x1ae00e88af002e 0x25c67c81df16ed 0x5f454d801d02c6) (w 0xc1c2d888d700d6 0x11446d8a9b163a 0x464085805b11be 0x744578017108e))))) (q (q (q (q (w 0x60c564809680d7 0x7454d805b00d6 0x18c035c3b30216 0x2a6c0528ace8217) (w 0x209a0bec3b300b6 0x1b4208801d167a 0x5f404b83b31536 0x1b600e83b300b6)) (q (w 0xc1c4be828f11a1 0x60c17488471056 0x11446d8097187a 0x42c11588d7115e) (w 0xecc02d8a9b00da 0x2c742d8405b803a 0x444183801700db 0x236c5648195108e))) (q (q (w 0x42c46b88af008a 0x2a6c02d80a5003a 0x1b446d405b8766 0x5c08c82ff008a) (w 0x6ac42388af04d2 0x1ac03180c7003a 0x7602d83b31536 0x8a2022cc6f191d)) (q (w 0x1c6c582405b8b76 0x112c282850b00a2 0x11ec26c84d1163e 0x220a028c01d0196) (w 0x1ae0cf81a50e8a 0x1b600e80f10b4d 0x162a063c4d5043d 0x135c10f40f1803a)))) (q (q (q (w 0x11602282bc8217 0x25320bec0cb1725 0x74481852f00c6 0x60c61585bc8307) (w 0x216426d827b02c6 0xc1c00e891514fe 0x29fc08880f510b2 0x3d646181630322)) (q (w 0x140048c551529 0xc3443d400582be 0xc7c48a4183861e 0x230c15b8a7f10b2) (w 0x7407a800511b6 0x3d62758242800b 0x34a417d80630d61 0x7419d81031186))) (q (w 0x21643d38013060e 0xcac57381111186 0x18c5704013803a 0x4c42c8d9b00de) (w 0x14492836115fa 0x74195891503e6 0x139186 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139542662825025650),(2,131956093378672),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,131951261253691),(11,86),(13,1085497266796888209),(14,63),(15,1843254),(16,284361177711570094190534982157241524557111771856691234),(17,130868802688602808906743815),(18,7969768143101006848135),(21,1058472368081854637),(22,4612203994514123636796),(25,8634112174271025766570),(26,16980385972),(27,4612122917624391122976),(28,542264284430116438528821035030),(29,132506252337328),(31,1085496168090648672),(32,442401),(33,3800385093794521276433),(34,9335137998015014060238),(35,9298244509318241443992),(36,132506252435609),(37,2072763),(38,32989308600346),(39,14161666199),(40,3858483555697685082973386129193243811514564614),(41,481917599077490714),(43,45944568216195854193926161),(45,1693415589211209784),(46,1135039611007344809),(47,698121168188039223),(48,3948013103325702045758),(49,1892466),(50,644071375254192175),(53,1612415116274950179),(54,57181517660198),(55,1540278906014588953),(56,1193495685647933450),(60,6125857220424669676987534625079343),(63,132506252345520),(64,8117508746471296827536),(65,11476885638),(66,837770697304768570),(68,14351922699557398528015),(71,1139543212648005807),(72,76473561187229983072297136),(73,1058472370161983627),(75,986390583378493498),(76,1040445877024596103),(80,128657894269024),(84,1058472919918043271),(95,16443531378),(98,111225787599529898594918445),(99,1585320400987488288),(100,4243161012903638188054),(101,67),(102,8634112112688173015079),(103,626471413245788028474882375852),(104,833264898989719606),(107,1080992568865276009),(108,4169428084752130752568),(109,1139532211961094177),(111,1139543212648169648),(112,127005338443921),(113,11585037196439035723823),(115,9335137971074227364009),(116,8671010159968610566282),(119,4612203986266712891454),(120,53332153073696),(122,123709890961561),(124,623994323983093688972834766890),(125,9003029042994028437618),(126,517946396431958042),(129,3547447),(130,12147908752),(131,4612208498112677388350),(133,12986944724889504055321),(134,117269494288334069109948482),(135,990908476590063756),(137,916148173254470455440685531186),(138,8264979098125117898785),(139,123157651775584),(143,122115380255100112500097096),(144,3383355),(149,9335151511563212128465),(151,55497297290311987246705503494408912910),(153,6937391256114866212516770131591240),(154,62476251387851565207441289417077620790),(155,4612203980218794696729),(156,65591900248762061748813964),(157,10201735307),(158,8855446074952719515702),(159,93695994163116321169399833),(160,106393626514793042782461984),(161,69520835334951980304293930),(162,8855364976076176875535),(163,1085494515534733454),(171,139102919016588),(172,8634062628073960980595),(173,103915929821352),(174,990912328639266955),(175,14698373298),(176,1139540460714762354),(178,14021182889409192493113),(181,1099002567986659442),(182,1053925882802413623),(184,871585958027265187195868864544),(187,14228750536),(188,4280162589091381624882),(189,1425454),(190,2028456387322359838346022978994186),(193,1080965626938466416),(194,1062978718568669323),(195,309519769796358257985093820442),(197,139103322177743),(198,4612194984015327379516),(199,139103053766856),(203,12618090910408166268950),(206,13651153627725911515191),(211,98967590600871),(212,94018043199622),(214,124804368777350),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(220,132506252378321),(221,123709622419609),(223,1139543212648243404),(224,14832836817),(225,194621209362531),(234,499769),(235,10847144907794660253702),(236,76171219020333935068840108),(237,2515308503280075556285756197109812),(238,15705333875),(240,15235440754),(241,126455112851590),(242,1139531116342493384),(243,594280740356679555341418758231),(244,139103322103961),(245,37783101309053563839307835),(247,98967926202503),(248,1080967276340117648),(251,134705409843314),(253,16980336842),(254,1053970418393014441),(256,1013431426891784399),(257,886435798775119739300476305455),(258,1843419),(260,109411608748178),(263,16174620825),(267,1135020363647705166),(269,222108463186019),(270,810744701695393960),(271,1585320401054597152),(272,810744151469572235),(273,1585320401323098144),(274,13577366650333038387277),(275,206715971371064),(276,206715166064696),(277,129208052736139),(278,98967926202510),(279,102266259734699),(280,206715971502168),(281,1053944578930204810),(283,15100747921),(284,98967590625448),(288,123709890977992),(289,15101305032),(290,128452353101016640017219596),(293,810744151738220686),(294,139104395993304),(296,16175079577),(297,12618036870511105531926),(298,995414828620832910),(299,11745239063),(300,1058466322848080019),(302,109411771653779054783848495),(303,139104395993307),(304,1139543212648005808),(309,12617941163),(310,132502896591014),(311,8633913997743332073614),(319,2028404387190879880142281521676302),(320,98967926169768),(321,116562259992721),(322,1657386792527724592),(323,129207314800787),(324,132506252443793),(326,1058442131310518414),(329,1103505618529640563),(335,11437373172956054994969),(336,9335110970919087186035),(344,1135030266232520905),(348,1657386792527921232),(351,1013431426153570446),(352,12684951699),(353,1711436585126035516),(354,1657386792527921200),(355,123709823770777),(357,20605346409166594728574070538149281824),(358,508963388647784504),(359,9335106467318923386994),(360,8670987648569691291822),(361,111829918476942290041921591),(362,34760565286481620881547311),(363,15101264079),(364,1585320401323098192),(365,927837191085949072),(368,851265548905308207),(369,1008890438432637024),(370,307039356319764441765379637314),(371,12618090910408166268998),(372,126455582449809),(373,1053944579198673068),(375,1657386792259289136),(376,127005338452103),(378,139103322202320),(380,15436898419),(384,436899747295903776),(388,1085496165540429999),(389,1115169304606650000725199602626395405260431386),(393,279253966913945622),(394,8633913992795529527434),(396,463901001343385614),(398,1414163272303001642),(399,391847256133091353),(401,1414162721943142426),(402,3383358),(403,63777580499000),(404,1228939),(405,1253523),(407,102816485163122),(413,3539006),(414,247607957346974727824092749850),(415,626468692313846356369715372049),(418,3440702),(423,3407934),(425,57180510732344),(426,139104597401773),(427,871585958027251676400140951584),(432,3506238),(436,139104395993295),(443,14794739153262386675778),(444,3473470),(453,1855545175863656528),(460,8634089656272956285080),(462,123708951306375),(469,16174719121),(470,522465391034163225),(474,1433654),(476,128108541304966),(477,139102986346610),(479,131957033541800),(483,1139540462795399282),(484,139104060145845),(487,1693417238075727897),(492,12175256455500821782538),(495,126457729998987),(496,1139539913039519859),(506,34760417753075723381891134),(509,120960977100914),(512,995409880751382726),(513,72846414743955678869184710),(517,9298240006267967348906),(518,108202698242195238399959087),(519,108202661326189092844003375),(522,13577312602188029493265),(524,1504246261309063182),(536,3837314614587719729177),(544,122407908650548009959440401),(550,481918149437308975),(551,579421832554398342737652990090),(553,279249568330498086),(559,25233760344),(560,463901001410535438),(562,12987016787981637378080),(563,563013182588420158),(568,1008923428546789520),(572,16174776465),(576,9298244509315087335593),(578,517249969260297448407461202620828797698114),(580,16443211957),(581,34760565381070958293868591),(584,517946946456313882),(585,139103992914035),(586,594280738954456769969970151480),(590,76473450479738993033724019),(591,1080977169931051089),(593,139103321882739),(601,70730241049186286936604787),(603,1058466322848489614),(604,8633733831765856927850),(605,129207784128651),(606,1271286773321873277983431495547251073640349730),(608,1695883),(610,1540279456911474710),(611,82469412519982),(623,3416435),(624,91282533493061170858680334),(633,98967590600758),(635,12349448337),(636,4612208489316584243260),(648,1099006966033170546),(662,122408351372412926619615298),(663,3800425643785434152982),(664,481939041164967978),(665,1053922586885406826),(666,32342566113845914806902846),(669,1585320401323089952),(670,871585958027008451779867836448),(678,139102516641906),(680,102266997989527),(681,916146359718113031114648567858),(682,100949106403997718168330257),(683,1585320400450560032),(685,12765628834750780792858),(686,103916332499115),(689,9298194954321929101383),(691,34155954825249060804501518),(692,986399379404505203),(693,522465939447799833),(694,65894057750036442285326386),(695,4280162589091381567513),(697,3800385095994014294027),(703,194620672491619),(704,194621209395299),(705,481918149437284378),(706,12987543778957967622176),(707,264950301457015742814237351950),(708,203424281813093),(713,309520375071023889232731373602),(714,6774948800129883323955737816694798),(718,4243237584543737692202),(724,1008926169338945623),(726,594278926303777227467062198304),(729,4243030392569445408790),(730,4243233054552609906714),(734,70729908881670176472809528),(745,8892366575357960495272),(761,584378731273512068515273982090),(773,500916249433730844048614312445708524388418),(774,16980517009),(782,9335151511563211866284),(784,1135039063399170220),(801,2072633),(803,916151799441246122774821748752),(816,132502963167313),(817,8486511163792654278743),(826,9298240006267967250602),(827,103367400792108542871592982),(828,13577366650333038239821),(856,1080990361922691111),(858,896306371543924372040243961903),(862,12987070831177367224352),(865,4169401058206027333664),(866,14351864145614343323654),(867,113813212414094),(868,14499438098204019736582),(869,13892788359),(870,14315123789751604543522),(871,91277847263391892178780174),(872,14942159955973048975366),(873,15089733908562725388294),(875,139104597278907),(876,9298244509318174744777),(879,3547451),(884,2089335797133173826439968242941962),(885,4612122917624861032510),(887,3514641),(890,3219733),(894,12765664862997775466522),(899,3514649),(903,14647165183078376472610),(905,810742502202146832),(906,3187043),(909,1504253408134668358),(910,16174743697),(912,3187015),(916,8855419053355559501905),(918,11745435801),(919,7464236253308889878523228207841314),(921,114363102445713),(923,13577366650333239574576),(925,3449191),(935,1433739),(936,1794063),(937,3318099),(938,14942313105852063088706),(939,80273610948709),(941,1035908187906162790),(943,15235145881),(946,1080944184179867760),(948,1139539913509396685),(949,139102986379445),(952,16175145129),(953,221199),(955,10402971702),(956,3187027),(957,1053922586415644778),(959,130307833077937),(960,12322861933837510909966),(968,3416411),(969,8634058125577939419334),(971,3514715),(972,129207382007947),(974,4612122917624927993888),(977,896344759624742151614636867626),(979,13892968595),(982,1035951066040360999),(985,14942313108601580388418),(989,16175169705),(1005,1085496717980573866),(1007,222109000089699),(1008,12323411386187062575183),(1009,1139543212648112304),(1010,1085497268005109960),(1012,15772434571),(1016,1532051),(1017,1058466322915647630),(1018,145657470238023674397888280710453490106374),(1025,132506654998697),(1027,96218408689806),(1031,309519165997612314212440637474),(1039,1085495067505197165),(1040,680124364347875382),(1057,7674696811760172802190),(1072,129204361674891),(1079,927821796849270862),(1083,981864992377716826),(1085,1080962878159519856),(1087,1139543212648308937),(1090,4612194984014522073136),(1096,1135006073687965820),(1101,111829881506892948957519927),(1102,123709823770769),(1126,123157785288762),(1156,886435798775263854489156403279),(1157,1080987069696835665),(1164,138553498501209),(1166,1932092624492707862),(1201,4169401060405654708286),(1204,1053927534754840682),(1205,12322934001327489499150),(1206,1035951067181686880),(1209,11142315338119512449051),(1211,12322933991431280402446),(1213,4280081524847911829536),(1219,499761),(1221,12349464721),(1224,8855473062466563088465),(1228,8670987648019868237962),(1229,8855274888140710928435),(1231,9298212975316300472413),(1234,11142297321521979711530),(1235,37783101309046414865981457),(1238,11812544665),(1241,122407096840672632358789126),(1242,4237642543515028411062389326459038458808991778),(1244,120960977617043),(1245,11142315338119512449038),(1251,1035907082286850064),(1252,12483715218),(1258,12618009843414642122777),(1262,132506252411087),(1263,9298244509318174343337),(1264,13892968602),(1268,3514721),(1269,3481935),(1271,3514703),(1274,12987016787981636993041),(1277,1058470170803470504),(1278,936862533691826311),(1282,1134987379708313724),(1283,1008886590141939808),(1284,837749804301860922),(1286,102264984354874),(1287,1414190210337841178),(1293,138554573168849),(1294,16980345005),(1295,11342651537),(1299,1053944579198673062),(1301,6774785364839402055363476773617711),(1303,139103456174248),(1306,8744765601171123798112),(1310,594280740356679543246790705208),(1313,1974445),(1314,8376924879037196996799359030321174),(1319,3449175),(1322,563013181245997112),(1323,80273610948662),(1326,3547439),(1327,6125881982250684735367682497757198),(1329,1433773),(1330,16979976365),(1332,6510288950),(1333,15033114678),(1335,3416445),(1337,8296332496021207130562548075782162),(1338,8264952085322104832046),(1340,14315123807345938333762),(1342,123708951339183),(1343,14698094739),(1348,78624410157102),(1352,16980025497),(1358,1896072624640409638),(1360,16980517037),(1361,11745280135),(1364,8486484121853924925523),(1365,114363102060679),(1366,1612350795918393382),(1367,1135026960717471834),(1370,1085497268004847784),(1371,1482905),(1374,1417361),(1375,114363102011446),(1376,113813011087535),(1377,1507509),(1378,3449203),(1379,134702792384664),(1380,11745304711),(1383,1794190),(1386,1884275),(1387,91277847448039477437923375),(1392,8855473096552094556231),(1393,1035947767102824487),(1396,9298240006267967209642),(1399,8855274904080005603375),(1402,103365435662481),(1403,1794198),(1404,132506722099345),(1406,3514711),(1407,846853145309220565352855535686),(1409,1482928),(1412,13892763783),(1414,8855364976073895190575),(1415,10201784459),(1416,55616786497414924738887814),(1417,1794183),(1422,102264782659642),(1425,1666400589322010674),(1429,8633913992245169733770),(1431,4612194984016132833342),(1433,981883686357368922),(1434,1139543212648358057),(1436,2028404386284037923462673126735878),(1438,128657558978707),(1439,103371643763920228542201935),(1441,106390084321065885076029457),(1443,1058466322848465038),(1444,72846488503903778604712080),(1449,139104395952301),(1450,1139543212648317098),(1451,16979959953),(1453,8458391268877788209022059355234330),(1454,623994324019996184319509495980),(1455,1139544862318485724),(1456,837753100084912186),(1458,14698029195),(1464,11745468558),(1466,8634062595088545005674),(1467,8633913992245169840270),(1470,3416427),(1472,12987016787981905428497),(1475,11208343687),(1477,14765744211),(1482,76170370100764090078830625),(1490,15101173912),(1494,9298244509318241820880),(1507,103363824967821),(1509,436897547735777312),(1510,119310837670022),(1512,436899746759032864),(1519,4612194984015730008106),(1520,101716369547318),(1521,15975362285431414972430),(1522,76473450479738993033724076),(1524,76171219020328988810092713),(1532,37783101291041913907568702),(1535,837768498281513018),(1536,13960339591),(1537,13892763793),(1538,123708951314577),(1543,1058472370229600461),(1544,1657386792527913008),(1546,2072760),(1548,4280081524847844720672),(1561,129207784030347),(1563,8265082710607321956496),(1564,132506587619498),(1566,9298240006262598221958),(1568,12617908281),(1570,12618009843415447429145),(1572,15101198425),(1574,16174940329),(1575,139103993299117),(1578,98416425255046),(1581,1612350795918622790),(1583,129206576603275),(1587,1135039612953878697),(1589,8855504611858042912912),(1592,10268844167),(1597,788210208669253766),(1599,626454483561325364876195381296),(1600,911196412949700897872745807919),(1606,61149356153906950567452909233089814576),(1607,1139543212648267957),(1608,8670987639222433071242),(1611,1540145),(1616,69518621698681120282239015),(1618,1053965468308422745),(1619,4612212995665527406632),(1621,123709555286215),(1622,1058472370161959051),(1625,132505110978665),(1626,103375480398456633684475911),(1628,12322888959833724805134),(1632,13097638680886774136866),(1634,72543814313632103021019278),(1635,436899747228942398),(1636,13892796561),(1637,13892722715),(1641,14698274955),(1642,14698537105),(1644,1035947225267167434),(1645,11437499272096421175334),(1646,9298140911124588765262),(1652,123709555024025),(1653,247607957310063223079140941863),(1654,1053968764360220726),(1655,91282533492991351870316558),(1656,11585118260682304167978),(1658,12618036865563303231567),(1661,8633913992795529765030),(1663,127007553347719),(1668,1035929630933377194),(1671,139102986379416),(1672,103364026327180),(1674,1540347076943732758),(1677,6789199049178161004692),(1679,16980344984),(1684,11437499272096421175318),(1686,8855274878243026100282),(1687,103365838463119),(1689,15100256345),(1690,15100223569),(1691,794713),(1692,96768768532615),(1694,8633913992795529773222),(1695,1053944579802652841),(1700,1139544862318485692),(1701,123709018407064),(1702,93694961032858202682998803),(1707,8302025709759648366730),(1708,13355924648408021327914),(1711,123709353853068),(1713,123155503587415),(1714,15033630809),(1716,12322906976431257542670),(1717,927825092632322126),(1722,124806650757288),(1730,132503232192566),(1731,1080977166776803382),(1735,108203104115611853010952271),(1742,127005338452137),(1749,16980017304),(1750,1053941280395296874),(1751,126454038577241),(1752,927840490828922958),(1753,1035941169227751463),(1757,1053944571010342955),(1759,1008905284121591904),(1761,8855446057364291846193),(1763,1035926881885814886),(1764,8855473062466562695215),(1767,1414234198319259698),(1768,1008905284121591897),(1769,131956428636249),(1770,12617900177),(1773,12617883793),(1776,15200626080675678322767),(1777,16980385881),(1788,1187979),(1789,187),(1793,16980459745),(1798,100949475365906288218857486),(1801,1085496718249025709),(1802,76473450479738993235148974),(1804,14698537099),(1806,932341339932147846),(1810,11437814574651831443511),(1814,927825092095434830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404417 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ae00e81cf053d 0x4e00987f111b5 0xb1a0dbcac702d5 0x99207ac2d701ea) (w 0x7413141f3803a 0x98e00e82668493 0xbda132c01d05f5 0x7417e4267803a)) (q (w 0x9ee00e830084d3 0x1e72147c01d14a9 0x741894295803a 0xaf600e831e854f) (w 0xc9a17bc01d0649 0x744b142fb803a 0xc0600e833a85fb 0xd3a189c01d0689))) (q (q (w 0x741b04317803a 0xc8600e8378863f 0x1b42192c0cb0f65 0x32c36943278196) (w 0xcc6065860a865b 0xdda172c0cb05c9 0x32c3aa43338196 0xd060658a788677)) (q (w 0x1b221a1c0cb0d89 0x32c53943458196 0xd3e00e83f4868f 0x164a1acc0cb101d) (w 0x745e5435b8196 0xdae06586e886c3 0x31fa1b6c01d165d 0x745e8436f803a)))) (q (q (q (w 0xdd600e843086e3 0x22121bbc0cb0a59 0x32c59c4379803a 0xdf60658cea86f7) (w 0x13e21bfc01d08a5 0x32c2424381803a 0xe1606589b28707 0xb2e065801d0595)) (q (w 0x2fe2166c01d0599 0x32c397438d803a 0xd4e00e8352872b 0x1b0a1cbc0cb0881) (w 0x74663439b803a 0xe9600e8a5e8747 0x14ba1d9c01d08cd 0x7429843b7803a))) (q (q (w 0xf0600e8534877b 0x159a01cc01d0071 0x7452243c5803a 0xf4e00e856a879b) (w 0x15b21eac01d1a99 0x32c19e43db803a 0xf7600e8586867b 0x9fa1f2c01d0dd5)) (q (w 0x12f213fc0cb003a 0x7408343e7803a 0x436065810c820f 0x3ba030c01d00c1) (w 0x7401640ef803a 0x50e00e8142805b 0x16ca06cc01d01b1 0x7406443f1803a))))) (q (q (q (q (w 0xfce00e85ac8193 0x63201bc01d006d 0x742ce418d803a 0xfe600e85bc87eb) (w 0xb521ffc01d0d9d 0x32c01042d5803a 0x32e00e813c8043 0xa7a09ec01d030d)) (q (w 0x741854187803a 0x7600e8178853f 0x14a040c1bd0101 0x2e0441441798576) (w 0xd0215dc8c31172 0x8042bc430b8686 0x191448e42018aea 0x4641e982a7063e))) (q (q (w 0x16841624405860e 0x101e17b837f0fae 0x102641b819910a9 0x6b405285e51989) (w 0x130403d817f01f6 0x11cc60081b481f7 0x15c00741b58562 0x104e183884a80af)) (q (w 0xf9220bcb030439 0x81c188429f853e 0x106e1b38b030c7a 0xc441618207103d) (w 0xd9c1b28b03066a 0x107e1a186cc883b 0x10ec41182a90839 0x27a440482d9085a)))) (q (q (q (w 0xbf442c831f05ee 0x107642e884f0a4a 0x387220dc2990835 0xbc61e4423970e) (w 0x10c604d8806884f 0x274664845b1085 0x3a221ac2a908f2 0x35d44fd40e98f4e)) (q (w 0x64c19a8d2e886f 0x3f415b8149063a 0x2b84037431d8416 0x266c461444190b2) (w 0x112626e827a888b 0x5ea06dc0db1a3d 0x754153444b9316 0xdba0eac2b70922))) (q (q (w 0x9a21b7c36504f2 0x269c49944518206 0x114e4688931007e 0xc0222ac3070599) (w 0xbe2228c7ad08a2 0x6ba233cbe5166a 0x2f8c180446d86ee 0x346a237c93111a2)) (q (w 0x3b400689ad061e 0xd8c0b78b1081db 0x9ae2ae826a82df 0xa02239cb2b02f5) (w 0xa0613a827703fe 0x5ea241c0130ec9 0xc4a242c07d08c2 0xb0a1f3c3e7153a)))))) (q (q (q (q (q (w 0xb140d78565047a 0x8941ad833b0572 0x1a3c15c423d8cce 0x8c411e84430746) (w 0x1f5c3fb83050606 0xc5c17b835314de 0x2c4c5ba423189aa 0x2641cf844e847b)) (q (w 0xa425c40038006 0xd2450f8dac8133 0x2adc6d642b9869a 0x1d615c8af500ea) (w 0x4e660180990271 0x9627b802512d1 0x70409c82fd1201 0x62428f8025099a))) (q (q (w 0xaa4084895302fe 0x2bd427b835f1b5a 0x36b2012c0750572 0x2bd4012830d1bb6) (w 0x40468840258572 0x9615c8075004a 0x147c0c080eb0321 0x329438e895305fa)) (q (w 0x53c66489010abe 0xbf44a94075804a 0xb041ae851f13be 0x3ac0bf818106a2) (w 0xedc4a580750322 0x32940a78cc91202 0x230400b81190abe 0x64a03ac02510ae)))) (q (q (q (w 0x267a04cc1910132 0x1dfc6d682d902c2 0x7fc14e835d085a 0x652069c0d301aa) (w 0x1dec04a80d3004e 0xc7c4f4809902a2 0x1d411e89230192 0x329400b88c10232)) (q (w 0x34e01288570abe 0x300c06a8027024d 0xbf42168901013a 0x1c744cf895305b2) (w 0x1d411e80d3182a 0xc7c4f4855f194a 0x10944804027804a 0x254c16c82fd085a))) (q (q (w 0x329460a871d133e 0x27541c389e90abe 0x5c460831f15fa 0x25403b823d07de) (w 0x215c01380730ef6 0xbf40104075804a 0x255c4cf82af0b46 0x347c46c835312a6)) (q (w 0x5cc0ba815308f2 0xbfc04c82a704ca 0x8f4491847700ea 0x157c652893d110e) (w 0x40c18b8a6f0232 0x2bf462289d50602 0x215c4608017063e 0xfe2010c027004a))))) (q (q (q (q (w 0xbfc15382ad080a 0x267a03ac8c10232 0x254c17e851f0a2e 0xfb403a8c150e3a) (w 0x840a78cc91202 0x11d4013807300ee 0x329418f8afd188a 0x5c2af802510ae)) (q (w 0x34540ae40219182 0x2bdc3bd811100ce 0x147c4cf8acf1626 0x83c4a9844705b2) (w 0xd8c1a4834d1b5a 0xc7c4f48afd002e 0x66442b832b182a 0x5c26a80211072))) (q (q (w 0x9e334846c804b 0x255c5328c6b0d59 0x171416c851f004e 0x196c4a984470b86) (w 0xd4c11a834d1486 0xc346d684d5044e 0x1fdc01282ff061e 0xc7c17b885713d2)) (q (w 0x221c01088390332 0x14ca010c017127a 0x36b2012cc710656 0x1ce1078a911542) (w 0x267c53f8e190ef5 0x24044a986cb00e6 0xd8413d843b088e 0x9601288390042)))) (q (q (q (w 0x65203ac7a702f5 0x2660558077809e 0x94069c4d51225 0x20e42238360804b) (w 0x8414c829712a6 0xd84330835281ab 0x2362080c95301d7 0x255c36b81031a52)) (q (w 0x311409b865b0f1a 0x215c08c8307075a 0x2dda084c8c1004a 0x1dec0ef8169014a) (w 0x42423a85191372 0x426031891319a6 0x88c60c83cd0f3d 0x8403181090a3e))) (q (q (w 0x244c08c830701a6 0x426460802510ae 0x252c06a80d90201 0x34c01089130212) (w 0x23040128857060e 0x8418380ea81ab 0x254c01288571182 0x20e422389530532)) (q (w 0xd844ab83511baa 0x3544918021052a 0xa544ab40d381a6 0x215c27280211b56) (w 0xfec09340d5804a 0x88c1e7851f0cba 0x255c17b879f0fee 0x55458981911b56))))))) (q (q (q (q (q (q (w 0x230401080d51246 0x356012885709ca 0x3fc15380e50099 0x9c34986f9041a) (w 0x12840fa82e50666 0xf3c11483af07ee 0x4b4098821f0446 0xc1c381879f0fee)) (q (w 0x221c27a82f709ca 0x34c0bd8021127a 0xb24460802510ae 0xfc40ed402781aa) (w 0x88c1e782290762 0x1e7c3fb81310d7a 0x9c49182f70e06 0x23041838021127a))) (q (q (w 0xb24012885709ca 0x19744bd402781aa 0x54c4ab899f065e 0x230418380210096) (w 0x354012885709ca 0xab4153402191b2 0x9c46c802102be 0x23040128857060e)) (q (w 0x8408c89128043 0x8601288571182 0x347a012c41b02f5 0x1c8408640278a3e) (w 0x2bf417383a70266 0x12e18f827b06c2 0x10cc57f87790681 0x293c4f5871b0a56)))) (q (q (q (w 0xc4c190827b06c2 0xae145802a809b 0x237a02fc33500bd 0x34e46788cd052a) (w 0x35647f839b1299 0xc5c26f84450225 0x396221836081b3 0x3ae0d0819f04c5)) (q (w 0x1612080c8cd07e5 0x135416541099322 0x22fc45d82ca821b 0x4ce2dd82308227) (w 0x1ec209bc29b0035 0x2ffa09cc581065a 0x1e4a0a9cb530776 0x233435e415d8802))) (q (q (w 0xddc08f415f91a2 0x5a629d88d0823f 0x9a20b9c42d1555 0x4ac17a41758636) (w 0x4ae29b825f0526 0xbd20bfc3391369 0xb446f4181859e 0xe0a016c8d911b6)) (q (w 0xdc14a855709ba 0x233c465865d0a4a 0x20243cf88d311be 0x138c1c1418985ee) (w 0x149401b829509ba 0x177a0d0c2f71012 0x177a0e0c2110c02 0x21520edc211047e))))) (q (q (q (q (w 0x84649781df84a2 0x2d7c35581f71c29 0x6e461b85150c1e 0x1f8c06f801b031e) (w 0x253200dc60f078e 0x63e26a825308ca 0xcc20fbc3250fbd 0x237a111c37307ee)) (q (w 0x232a113c8cf006e 0x91c13042299a5a 0x8d670a8b5517ca 0x8f630787691691) (w 0x87e10f86bd0e51 0x90211fc0a102f5 0x2abc324424789d6 0x233c46680c884c3))) (q (q (w 0xa2e202884684c7 0x992010c0211261 0x2b5c0e782791882 0xa6e3968dc68527) (w 0x36c2156cab714c6 0x88c1b842b98e5a 0x29ac0894223887e 0x69409c42c19186)) (q (w 0x39627180e48273 0x5d60e781750631 0x1132099c133002d 0x23a0d2c2b3066e) (w 0x2fc11e42c586a2 0xa6404781370122 0x237a047c60f078e 0x1f5c11140918266)))) (q (q (q (w 0x17940b5413785ee 0x104c716805a82d7 0xd202dc90311fe 0xafa111c54b0776) (w 0x15dc20d8279090a 0x1fa11ec45700fe 0x232a164c4690552 0xb9646b88cf0cee)) (q (w 0xbd60e78187108d 0x2adc396823915d1 0x2eb2182c2230ebe 0x97c2bb8d4b0786) (w 0x12622b80490402 0x235c46d8455108d 0xc3616e831084bf 0xd9c1b2854b17d2))) (q (q (w 0x94423482a90512 0xafc2108cd88513 0x115c4ee857702ba 0x2341a286ec82bb) (w 0x27c14b8314811b 0xc6e28f8370862b 0x79422d80311879 0x9643f984b7168e)) (q (w 0xf8c601809d009e 0x7e412541e59c32 0x9d4146844b1606 0x96612d809f052e) (w 0x21207ec21301f9 0xa361b382a3053a 0x235c0e7826505fe 0x9640bd8c030222)))))) (q (q (q (q (q (w 0x98e1318016853b 0xc04081829d00c6 0x796601811103ca 0xa0c1328aab1941) (w 0xd4460a854d05fe 0x5cc3ad42838222 0x35d420541738b0a 0xd8c561871d0546)) (q (w 0x99414ec2ff06ce 0x8bc1418173039e 0x7540318093157a 0x27a412c817b03ca) (w 0x332c1808103063e 0x332460180f30222 0x34fc16e822082e7 0x112c04f83151baa))) (q (q (w 0xc506409f82f6 0xbfc13281cf11ae 0x27c1808103051a 0x300c6648111013a) (w 0x70c5078cc08007 0x1541de85e10b1e 0xdfc00c808d038e 0xd9414982791376)) (q (w 0x68c15782b5066a 0x16d410a80530b06 0x27c60181110006 0x40c52e841119aa) (w 0xc5c5be83010dbe 0x5cc0108ccb015e 0x27a429d80168007 0x49470e4019863e)))) (q (q (q (w 0x131c3d38ac10412 0x2d1a029c41102f6 0x1b2c58480a70412 0x96c1688287035a) (w 0x386427a83e300a6 0x1e9c2118b7680a7 0x10a2046c9e10156 0x211c00b810b085a)) (q (w 0x1b2c58480a70062 0x1a8464b409f812e 0x3154031851109c2 0x13c03e80a70a32) (w 0x2340bd81910326 0xfe2027ce1900a6 0x26ec03e80771a6e 0xd941b1827905fe))) (q (q (w 0x27a404f8583066a 0x5ec1808a5d063e 0x52470c8053011a 0x1e203bc1631392) (w 0x1e6468803f1b86 0x29fc5b08039002d 0x64c08880a71412 0xc7c4f4809f0322)) (q (w 0x38941b140af9c32 0x38c0a483350322 0x2342071c2b70b6a 0x1b7c08180e3015e) (w 0x2340bd80210602 0xe2057ce1900a6 0x27c0c88111119a 0x27e00b831f13d2))))) (q (q (q (q (w 0xc643318a7f0eb5 0x44403e80a70072 0x1dc70c81910326 0x5ec010809f042a) (w 0x18c00b8e19011a 0x18c03c80af00a6 0x84046817b015e 0xc0452e8e1900a6)) (q (w 0x2e418c40778006 0x98a04fc21515ae 0x65408881d50222 0x2be4f080ab0292) (w 0xcfc4928c8f1665 0x6407889f50a3e 0xc7c4f488310b52 0x2e426a804a8173))) (q (q (w 0x167c00b85890926 0xc4c562841115aa 0x370c03281948173 0x24bc22882350222) (w 0x234415b817b05f2 0x370c1cb828480cb 0x8d43d785f71266 0x197c2bd857f0bde)) (q (w 0x124c44d82d3045e 0x20cc032859f002e 0x2e449588d11236 0xc4c56282f70fae) (w 0x682032c5d5015e 0x237c22380b98cba 0x234c467882b044e 0x83c0b7410b8baa)))) (q (q (q (w 0x44442781911612 0x336c13483cf05fe 0x24a45718c810cba 0x2d0c4a8416f856e) (w 0x5ce0e789c70d62 0x4441b1805f0321 0xadc66d826905fe 0x5cc31180b88343)) (q (w 0x1f5c18f89e902de 0x24e44a882f70fee 0xc0408181a1039e 0x42e2ea817b0216) (w 0x213c365832b10ed 0x19741e7816f8982 0x5ce17b87f71252 0x251c00b89190095))) (q (q (w 0x642cf84110a4a 0x194057810b02e6 0x86a00cc00300ee 0x5c09e889b070a) (w 0x24dc0d081cf039a 0x6446888791236 0xc0408185d500ca 0x5ec0018313158a)) (q (w 0x5a00cc077015e 0x234446984110096 0x2b54466859f119e 0x2bc0bd802101c6) (w 0x6418081030dbe 0x1b1c07d401980ee 0x2b1c68f816105be 0xc460a8351058a)))))))) (q (q (q (q (q (q (q (w 0x31ec5648d3903de 0xac11581951392 0x19603180ab0f4e 0x9c62781831829) (w 0x14ec22f82cb0a3e 0x1fdc18f89e909aa 0x18c4c8868d05ee 0x2fc51786a6815f)) (q (w 0x2bc62682350c1e 0x2be00b80f1085a 0x30444d2823b07cd 0x29744998dc312da) (w 0x5ec17b87d70602 0x3ee49788791256 0x3ec550820f1b7d 0x1eb40d588511522))) (q (q (w 0x1940bd80af125e 0x175400183010206 0x19600c801700c6 0x31ec564817113f9) (w 0x2ac3d3822b032a 0x233c0af88de815f 0x24840d5816e81f7 0xcac3658a048217)) (q (w 0x6ac14a885d0982 0x4f6180810309aa 0x135409e829512a1 0x27a4057817b0216) (w 0x2be1808103063e 0xa6404086c70369 0x34e40f78031022e 0x8ac0ca8c7b13fa)))) (q (q (q (w 0xb8a040c0ab0f4e 0x6ac42886cb0982 0x24bc040817b022f 0x18c00b8065015e) (w 0x1dc00183010206 0xf7c04640658032 0x190c132408193c2 0xe9403e81950222)) (q (w 0x2bc0e78108815f 0x1c4c04f8152815f 0x147c21683bb189a 0x27a4550853b01e2) (w 0x5ec1808a5d063e 0x31341dd8dc6813f 0x161429d842d0a3e 0x27a40578aa1013e))) (q (q (w 0xc040818a5d063e 0x5c040817b0042 0x1e400c80650006 0x2974031808102f6) (w 0x8400c80030602 0x1a4046408180ca 0x1af2019c9e10066 0x42c09e895109aa)) (q (w 0x40c18f89e9002e 0x1a6019817b0602 0x1e60bd80790041 0xc0452e803300d2) (w 0x64c170836480d3 0xffc1bf807d04f2 0x27e10a830114ba 0x64032806300d1))))) (q (q (q (q (w 0xe040800300ee 0x387200cc0b10489 0x872032c7a70456 0xa641b38b0301ce) (w 0x286c0c24069893a 0x1e9c0548e1d18be 0xa6469c819480ef 0x1d6a040c0ab00ca)) (q (w 0x105a054c6cb0656 0x2ac14c8b71028e 0x295c2168c00815f 0x13c45a8163018e) (w 0xc7c4f48e1915aa 0x33ba027c30114ba 0x16402a8583130e 0x1c3c2ff876707b2))) (q (q (w 0x6941fa81c10bc6 0x297443188bb19da 0x22fc18b8b7d0602 0x2c4c1fd8a5680ab) (w 0x15445a853b0a3e 0x22fc0e4804f118e 0x27c6dd84f50822 0x22bc70c808d02f6)) (q (w 0x13e029831f13d2 0x58c0c881110071 0x10b467f8a5700ab 0x13c00b8a6b018e) (w 0x14c010831f13d2 0x13e00188b91c32 0x33240ff83550555 0x1ddc1958365158e)))) (q (q (q (w 0xed452b8c1506a2 0x2c60518c3280b3 0x211408884d7032d 0x1643658b09002e) (w 0xb0445b82f90162 0x2afa02cc8b90d1a 0x149401b82bb085a 0x22dc45c8059118e)) (q (w 0x16618f89e915fa 0xacc16a85030645 0x5e2058c3010dbe 0x39e0d7836b070a) (w 0x178c2fe83d70162 0x218c45d8ced07ea 0x7440e4831716fa 0x29a40894109917e))) (q (q (w 0x101a085c8c30d1a 0x17e45ef818d130e 0x42408588c70a4a 0xcc0bd8dbb013e) (w 0x22bc45f80590042 0x16646188b71172 0x22ec084ca6b0095 0x5c031859f1172)) (q (w 0x16602c88b70822 0x22ec2088109002d 0x37a084c59f1172 0x10b44638c8f1b0a) (w 0x14ec06382950a3e 0x22d418f8a6b13d2 0x37e02c88b71172 0x39c0ed8973141d)))))) (q (q (q (q (q (w 0x1b7c5be83d70162 0xef40e481d114ba 0xfd404f8301062e 0x22fc43188bb19da) (w 0xeec62684f28163 0x14ec063851f085a 0xa52063caa1002e 0x27a406388c714d6)) (q (w 0x2c402c88b9063e 0x84019817b1b76 0x13c45788b701be 0x42445b40598006) (w 0x18c001804f00b2 0x29fc6b5400380b2 0x2b2442c404f90de 0x30f202cc0050eca))) (q (q (w 0x73c0d040b19626 0x1e64485831a818f 0x35941cd40df96ca 0x1fdc53f800500b6) (w 0x2a84034400585ee 0x39e0b384ba80d3 0x42613581bd045d 0x242c078410b9332)) (q (w 0x2a8c04b41138862 0x25ac6e9413d8322 0x1f401483cb009e 0x5240c9851b0072) (w 0x27bc57b811103aa 0xc7c4f4853b0a3e 0xc08080df002e 0x13e1878c148053)))) (q (q (q (w 0xaf44288a911b7e 0x234415b8493002e 0x214453f80b0828f 0x15ec0738017057a) (w 0x51c49b865d0c92 0x234415b8313158a 0x12246a440298052 0x2cd40348a2f1aea)) (q (w 0x197408f40699542 0x237c0b488cd0aae 0x27a400b88d31196 0x2c617b87f7063e) (w 0xa641368dcf06c9 0x28145c58b22823f 0x135413d851f00aa 0x15a202ac313158a))) (q (q (w 0x26004816707d2 0x2c415b8b1300a9 0x5ea02ac0170c46 0x2402a4147823e) (w 0xa4034859f0006 0x2c4c503402995aa 0xaf44288a7f00ab 0xa44688009056e)) (q (w 0x52c0be4029802e 0x12c5ad82e7029a 0x1ca41fb85610a42 0x147c18f8afd062e) (w 0x6842c4819f01e2 0x27a40818ac50a76 0x40418f83010626 0x42a025c59f002e))))) (q (q (q (q (w 0x15ec396810b8fd2 0x2b14548889b1b7e 0x246c15e831310a2 0x5c08082b70096) (w 0xe6c4ad404b8926 0x14ec66e84d5043e 0x52c090879e8297 0xa4025801701a6)) (q (w 0x5a069c00315aa 0x54e15b865d003a 0x57e468891b126e 0x2b54001804b01a6) (w 0x226c130404b8052 0x1fa44cc40d3856e 0x15ec08f810a82c3 0x6840e2801701a6))) (q (q (w 0x1b7c562810b856e 0xc0418981890206 0x47e03486230baa 0x47a0b1c74f02f5) (w 0x2b5402580290006 0xa4025806902be 0x38c0bd402995aa 0x47e0a580168097)) (q (w 0x187459e805f0965 0x107a02fccd314ca 0x1e8c0e086650432 0x196c23f805f120e) (w 0x154c0bd86490c9a 0x6842be81cb03a6 0x23ec43682b701c6 0x1b7c08188cb11fe)))) (q (q (q (w 0x2df41898ac50602 0x44a02fc017062e 0x38c0d0817b038a 0x40418086df0206) (w 0xa400180170042 0x2344050804a8203 0xc0408186df0202 0x233a025c0290042)) (q (w 0xd3c0bd8111027a 0x5c466848b04a6 0x2bf401088cb11ae 0x30e2080c03f063e) (w 0x5ec0e2829919f6 0x8408080e30342 0x40618086df0206 0x30e4581815b06c9))) (q (q (w 0xa64175413d8532 0x200c5488bfe8297 0x3c4202842d108e 0x2c45508017119a) (w 0x40401f859f0c46 0x71414c8a268163 0x2c407181a102f6 0x8418081030dbe)) (q (w 0xa602580290006 0x2fc1528a2f1a91 0x1a3408680168097 0x44c2138af68163) (w 0x8ac0018017000a 0x27a401480b1023e 0x240c47d88ff063e 0x4dc1a040058006))))))) (q (q (q (q (q (q (w 0x2c607282cb09ba 0x8941bb84490675 0x16043d787150162 0x140bd81cf0b4e) (w 0x23ec48180e50b76 0x1754014800311fe 0xc4c39d82f70fae 0x63c12b890a800b)) (q (w 0xc7c4f48afd01e2 0x39600180170163 0x47424c85730615 0x33d4114842f0236) (w 0x63c03580d508be 0x2bf426a80f10a76 0xc4c39d82f70fee 0x35618f89e90aae))) (q (q (w 0xc072817b002e 0x1cb453a4005800a 0x5ec4288a9101cb 0x5c1c7840d00de) (w 0x40647c892f0d1a 0xc9406e8347076d 0x1ebc3d88c3d1216 0x16041158ac90862)) (q (w 0x316c0bd8851038a 0xe3c206806f155a 0x40449b8679002e 0x24cc49788f912da) (w 0x1cec002892b10f2 0xc4c4f78afd0fae 0x1754001831f05ee 0x2a4415c40058052)))) (q (q (q (w 0x28f40e2843081bb 0x374425841306ea 0x240c47f85bb0056 0x44e548829a8203) (w 0x36fa072c25b01c9 0x3940f38b57143e 0x2c4c43740e59522 0xa40318004826f)) (q (w 0x6c0258234800b 0x1eec517401b811e 0x6c02280bf1a92 0xfec437401b8c1e) (w 0x11629d851f0f32 0x83c22f804d10b9 0x13d4031813d09aa 0x2bfa025c2f70fee))) (q (q (w 0x1d4c13d8cf50932 0x103c2c087af09aa 0xe3c4ea804b02f6 0xc7c57e84f50baa) (w 0x1d6a025c3130e76 0x14ec28f879907f6 0x27a458980450096 0x6c00b8063063e)) (q (w 0x1160018029000a 0x4e43f48011140d 0x15cc20783d50af6 0x29fc09e817b039e) (w 0x1cec0378851041e 0xc4c1c78afd0206 0x24bc47c831f0602 0x18c2ea804511a2))))) (q (q (q (q (w 0xc0148005002e 0x11666e853a8023 0x424207857b02c1 0x5c4626404b82f6) (w 0x135414a408f841e 0x4f402589511242 0xc7c4f48045011e 0x2142047c3130e76)) (q (w 0xe3c09e806f041e 0x23c49788f90096 0xc7c1898afd0e76 0x18c00b801b0022) (w 0x160148003000a 0x23fc47d810d1205 0x2c406a817a8023 0x18c00b868d0022))) (q (q (w 0x11ba008c0290006 0x5ec6e18833010e 0x2cf45b28054811f 0x2c650f8daa80ab) (w 0x23e40478b571b7e 0xa400080110142 0x242a008c0050006 0x5c43780f116ca)) (q (w 0x23e0018b3d1626 0x10e45b28b130ec9 0x23c00b80f11216 0x23e0028003167a) (w 0x2d945448b0d1375 0x2b3c589807d10de 0x3561808a5d1196 0x23c18f89e9023d)))) (q (q (q (w 0x3e2047c0110006 0x114c10a883300aa 0x28447c893702f6 0xc008808f11a2) (w 0x27a008c0050042 0x23e0bd8055839e 0x2a4409e8bff1b8e 0x27a050caa1041e)) (q (w 0x9ea07cc8cb1b66 0x840508d65004e 0x2adc6e8402780c6 0x4440938039041e) (w 0x2c4c52181550322 0x1f41ee4039802e 0x4365218acf1b8e 0xfc01ccb3d0071))) (q (q (w 0x47e00180050022 0x374444882951665 0x49e521820f156e 0x160c59f84fd15c5) (w 0xc440bd8803013e 0x9ec19a82dd0612 0x11e4154871d085a 0x49c1ab853d1aca)) (q (w 0x2bf44f480fb008a 0x5c01f8021063e 0x4408f803f004e 0x160148003000a) (w 0xd443b580d106c9 0xdc428f8a1d182a 0x1400188b91b0e 0x295c41081908023)))))) (q (q (q (q (q (w 0x32c06f8b1302aa 0xdc45b40279172 0x361c00888c7004e 0x4600180051172) (w 0x119c51783c909e5 0x183c00d83b5093a 0x1d4420c40279542 0x13ca014c31f13de)) (q (w 0x10ec62688290756 0x1f6c1e58029085a 0xed408480e71922 0x155c09a827a8053) (w 0xa417c859f14d6 0x22bc090879f0fee 0x2e2014c6231172 0x22dc31185d51176))) (q (q (w 0xa645988b90052 0x29ac1c782950099 0xa403188b5117e 0x22ec0088027118e) (w 0x1400188b31172 0x22dc53482948023 0x361c0788016804f 0x50468f40299172)) (q (w 0x30541a88be108f2 0x22e4550831f13d2 0xe445c40378052 0xc00280110052) (w 0xdc46388b9004e 0x4fa001c0050006 0x128a002c84f060e 0x152c68740119522)))) (q (q (q (w 0x88c0088027982a 0xde53281128053 0x60201cc0290005 0x3340d040458256) (w 0xc0436f810301c6 0x97c266818a809b 0xcc0bd81e9009a 0xb3c1cc40b9808a)) (q (w 0x11602280b903d2 0x236c46b85bb0405 0x2e6189873b009a 0x242423d8de3167d) (w 0x4400b80d900b6 0x1fdc18f8afd0256 0x114189873b05ee 0x2ccc21e83c08023))) (q (q (w 0x3746d6887b0e26 0x32e532872d006e 0x215a066cb1d04bd 0x16ec20640d180de) (w 0x37e46d88d71196 0x5ec6698ac91879 0x1bc41140e794fe 0xe3c22085bb082a)) (q (w 0x4e4109814281e3 0x10340368393161a 0xc4c39d85bb155a 0xc0408181cf07aa) (w 0x2ec08e802280db 0x103c65c84610272 0x2b840a2883b0ae6 0x40c0e783d51206))))) (q (q (q (q (w 0xc7c4f7830100da 0x4e2011c3130e76 0x15cc20783b7023a 0x2ee102800280db) (w 0x1ec0bb83491abd 0xe745848d3903de 0x194015822b14fa 0x197416940fb84b2)) (q (w 0x227404e82be823f 0x16ec42c409d88b2 0x73c2d381218356 0xc4c39d83010206) (w 0xe540598248824f 0x4c4157837d0cce 0x46426d818705f6 0x24e44a88307057a))) (q (q (w 0x33442a894d1106 0x15ec09388371b92 0x27407a81f10816 0x297408187d7002e) (w 0xc7c18082f70e0e 0xc07d817b0212 0x34d41a940b38072 0x1f5c2dd830705de)) (q (w 0x474028412b85ee 0xb941a7838f0236 0x2bf44f788cf1196 0xf6a028c31f0f2e) (w 0x9dc03e83c5042e 0x10c415b831d0c8e 0x4d44338050826b 0x162400b83010dbe)))) (q (q (q (w 0x2542028c313158a 0x4d646b8aa9033a 0x2b240f180510905 0x2b1400b81350e5a) (w 0xfac2f840518626 0x2e9418e813f8c42 0xac1158051019a 0x37a028c3010dbe)) (q (w 0x4d4028817b018e 0x1cec1808103002e 0xc12028c313158a 0x16ec22040c78056) (w 0x1c620a0c38f0b4a 0x7d40eb80ff0dea 0x4b41a9839108ee 0x33c459f82b50262))) (q (q (w 0xaf4183818700de 0x24844a88daf0232 0x17c4105814110aa 0x2d7431083eb0af6) (w 0x31c0668ba500b6 0x1c1c12d802b0456 0x1b7c081831f15fa 0x1cec17b87f70602)) (q (w 0x2cc00b80510626 0x4c600180390176 0x1442ea82370045 0xc4c39d817b01be) (w 0xff40384145802e 0x7b41d48015007a 0x304142820d0426 0x105406181f312ee))))))))) (q (q (q (q (q (q (q (q (w 0x3724043843d0286 0x253447f8237106e 0x27bc3778129028a 0x1f5c1808a5d063e) (w 0x4c40bd80df05ee 0x2ec00b83130e76 0x5605980030072 0x4ec2bd86210be5)) (q (w 0x1754011840f157a 0x2e94189873b01be 0xbdc3fb801700b6 0x2240a6827e807b) (w 0x73407f86f30686 0x11f423b8669025a 0xf4c08c8307030e 0x25446d78855167e))) (q (q (w 0x1ac01e89391242 0x42406f801500b6 0x14400b813102f6 0x2bf408187f70e76) (w 0xc0417b83130e0e 0x2ec00180b3063e 0x91c16340158072 0x254c0958856807b)) (q (w 0xf9a038c1cf013e 0x221c4a980d704fa 0x1c60e7809f00e2 0x26d41bc80191375) (w 0x20dc19a85f9042a 0x220c4a589511b92 0x301403881f1129a 0x3345d2845f07de)))) (q (q (q (w 0xb5c26084cd002e 0xcc0bd80b901ea 0xc0452e8321040a 0xbdc40487f70fae) (w 0x1d6a00cc31716fa 0x164437877b1b1e 0x2e40bd8cd31592 0x29fc09483130e76)) (q (w 0x22614b817a80e3 0x23644ab811f1245 0x17e6c7805e8167 0x2ee00b80d90166) (w 0xe3c1c581f718b5 0x20e44808679087a 0x24f44a9895701ae 0x10f403040c18fae))) (q (q (w 0x20fc48385631252 0x10b462482cc80c3 0x1842fc836d02ca 0xbdc40487d70b76) (w 0x4c3a787648187 0x8dc06080c30027 0xc4c39d82f71592 0x103448040c1802e)) (q (w 0x37c0e7809f01ae 0x1cec05d80c102f6 0x5c1028313158a 0xab40bd40bb8032) (w 0x23fc4a589510d6a 0x2ec46b894d1242 0x81400c831716fa 0x26c137830c8177))))) (q (q (q (q (w 0x3422060c98b1baa 0x298c3a783670466 0x1f5c06080f104f2 0xbdc3fb801900b6) (w 0xc7c57e80170176 0x2bf41c780d1011e 0x5c02d80cd063e 0xbdc3fb80190176)) (q (w 0x32d41c487f4811f 0x1bc59f85290bc2 0x36bc0f583d10bf2 0x24844a5895110aa) (w 0x1ac047894d1272 0x2ec00b80cd00b6 0x2bf44f78019040a 0x1cec17b87f7063e))) (q (q (w 0x6618b8b7d0626 0x5601c8003002a 0x232c4158aef0085 0x524043827e8073) (w 0x5c16d817b0232 0x186030895a8087 0x21fc0df845d0fc9 0x211a037c60f049a)) (q (w 0x23641db80a10232 0x6ac42b408f9196 0x23c02a80730177 0x52c0bd83010206) (w 0x13411140739542 0x52c0bd807311ae 0x9341b484cd002e 0x54550800300de)))) (q (q (q (w 0x303c0dd823c809b 0x1d6a037c45713ba 0x1bc0538dc7020a 0x317c2bb8255054a) (w 0x115c4ee803b1486 0x12b46ab406f8592 0x90c05285750106 0x118c0dc81f904ea)) (q (w 0x4f4115807f06ce 0x1fe16482991872 0x5ec02581ab1095 0x1cec00b82510097) (w 0x81418083130206 0x9fa053c07f00de 0xb6c060c1190292 0x21c00b825110aa))) (q (q (w 0x235c49c88ff106e 0x1bc03f817b014e 0x30e00a80030592 0xf72024c04902b9) (w 0x233c46c855b0ee6 0xbd404f80ba81a3 0x2ee1808103039e 0x5ec09e81fd008d)) (q (w 0x11e12880170176 0x290c41b814b0085 0x23fc0ef81290512 0x12402388d71272) (w 0x13400a80030186 0x10e0f48026802b 0x19742b780f5108d 0x1242026c8df119e)))))) (q (q (q (q (q (w 0x7c40028335070a 0x7342bf87af01ea 0x1340d080d3033e 0xc041898103158a) (w 0x10c03b817b002e 0x17542cf8053013a 0x2c74145400580c6 0x8e400589988087)) (q (w 0xa845488ce91aea 0x10e0218016809b 0x18c249804d004d 0x65a026c205000a) (w 0x1ebc192828f05da 0x3bc083801d0afe 0x236c46f88cf0cba 0x42203bc31f15fa))) (q (q (w 0x1fa44cc80c3863a 0x162403b80d30af6 0xc4c36f8ac5002e 0x142ea859f0602) (w 0x1360268063040a 0x2b203bc0a502f5 0xa640bd40a584b6 0x35e13b817a815b)) (q (w 0x5ea077c29102f5 0x2ac0bd409b8136 0x3c612d82aa8157 0x5ea07fc86102f5) (w 0x2b240bd410598f6 0x47e137817a820f 0x5ea095c27302f5 0x8b40bd412d84e2)))) (q (q (q (w 0x4ee69c817a8263 0x8d20a6ca6302f5 0x29940bd415d84b6 0x586709817a82bf) (w 0x5ea0b4cdd502f5 0x1cb40bd416f8496 0x5ce4f0817a82e3 0x5ea0bbcb7102f5)) (q (w 0x96c0f8417985d2 0x60612d82da82fb 0x5ea067c25b019d 0x8ac0bd40e181c2) (w 0x616178817a8307 0x5ea0c4c30902f5 0xa040bd418d9a7a 0x6766ce817a831f))) (q (q (w 0x5ea074c0e902f5 0x2640bd402b8056 0x37606e817a8133 0x422057c0af02f5) (w 0x96c03c410984b6 0x406080817a80f3 0x5ea0d2cc3902f5 0x2340bd41af8862)) (q (w 0x196032817a811b 0x5ea02cc05902f5 0x2040bd40338066 0x4f609e817a8103) (w 0x5ea089c11302f5 0xdc0bd41b599a6 0x32e065817a806f 0x5ea07dc0fb02f5))))) (q (q (q (q (w 0x96c0a240c7818e 0x4e009817a828b 0x5ea0a5c14b02f5 0x96c025407f80fe) (w 0x2f405b81f28097 0x2b0c56a81b682f7 0x10ac2f583491392 0x4ec01880d70262)) (q (w 0x1940ca86cb005e 0xbe05580750132 0x1b2c19584c11411 0x73c2dd8375108e) (w 0xbc00b88d711b6 0x24c091828280cb 0x3c41b240759806 0x13041a881b10366))) (q (q (w 0x1d404cc6cb0656 0xa0a03ac3010206 0x3324601809301e6 0x1d41a8817c8157) (w 0x1940e781a10156 0x19601783010206 0xd9c56182a3000d 0x99461e82ff09ee)) (q (w 0x300c049811101e6 0x130461e40079992 0x28c65640758656 0x28e04c84088127) (w 0x19456a892f0156 0xc01783010206 0x6840e7813480cb 0x1d636580748157)))) (q (q (q (w 0x5f4205857b024d 0x4240e7800700ea 0xbc180810300ca 0x53c24a4007802e) (w 0x332460181650062 0x10b44c886250e66 0x254426a83e50462 0x24e4497894d1242)) (q (w 0x202403280071106 0x24c00b82f70fae 0x236a003c00300a6 0x234c43388d10122) (w 0xedc0928d62805f 0xdc2044031820a 0x5a2032c92f006f 0x3cc018407586a2))) (q (q (w 0x1f40c981950222 0x194018c0171972 0xc7c4f780751216 0x150468f40658006) (w 0x60c032810080eb 0x8a032c007002e 0xc0401c81030342 0x31c43ad4023839e)) (q (w 0x378201ccb6514fe 0x21ec6d885bb05ee 0x2a440728a1f1ba2 0x2465ab868d002e) (w 0x1cec02d81210819 0xc0418987f70206 0x24401140d785ee 0xdba048c01701ae))))))) (q (q (q (q (q (q (w 0x253447f84d506a2 0x5c0328091125e 0x30f2032c0070baa 0x5e40d7809b170e) (w 0x1d9426a838c8123 0x31c45028a0710de 0x35e5b2801714fe 0x16c1ea81a100d9)) (q (w 0x3343fb81030e76 0x73c17b83010626 0x2d9404880d71aca 0x19400385d5002e) (w 0x27bc018805a80db 0x5c17b831f0fee 0x8c485818301ce 0x1c2ea801700da))) (q (q (w 0x3dc3ad402380ca 0x55458981910a32 0x135417e851f0f32 0x8c497894d11fe) (w 0x5ba011c007002e 0x5a422581f90692 0x1b601581af0136 0x240c4368133120d)) (q (w 0x5d413f409191f6 0x163c09c811d0116 0xc4c39d8573081e 0xc0408181cf07aa) (w 0x24604888f88117 0xc0408180ab0115 0xc2055c313158a 0x2ac0c1806d1216)))) (q (q (q (w 0x27bc2ea802f0122 0x5c0328023063e 0xf92018c0070006 0x254447f80918872) (w 0xc4497894d1242 0x1c00b80650046 0x33c3b88a2e800f 0x2040ae80bf1a92)) (q (w 0x1c5508ad50036 0x21dc1f28a048037 0xcac00740238656 0x5c365802302f6) (w 0x5ec0d58822801f 0x5c6b28b9505b2 0x10d4049800f039e 0x297417b879f039e))) (q (q (w 0x14c04083010206 0x45c001801b000e 0x20400b83010206 0x2a4204400f800e) (w 0x24c21a800f125e 0x6a2007c0070006 0x17a40c8851d01ee 0x6bc5a481551626)) (q (w 0x4f41b381f900ba 0x8e0568183034a 0x44413281030601 0xaa41b382ff15ee) (w 0x27bc0458a2a8063 0x29fc4254065863e 0x40c0328137030e 0x1960e780170602))))) (q (q (q (q (w 0x5c468808b11f1 0x1fa40f0851c8103 0x20403283e902ce 0x2b5401181cf0062) (w 0x3c00d80070baa 0x36c46e8829e8063 0x3b43ab8a051666 0xca43098a350292)) (q (w 0x68c0888ab50322 0x99c132820f18e2 0xc4c081873b0096 0x2c0c0e782ff0602) (w 0xaa423c806d06ce 0x3c0038003002e 0x43a025c01b0062 0x11ac23880830562))) (q (q (w 0x63c012807b00ee 0x2c0c0b881f900ba 0x60c0d2813d06ce 0xf92012c0ad02c2) (w 0x23dc483805d82f6 0x28aa032c017105a 0x29740e780650156 0x5c18f89ef0602)) (q (w 0x234405588f880cb 0xc4025802500ca 0x1c2ea8003002e 0x1472012c00f0036) (w 0x11d432d863902d6 0x15441e98155040e 0x2c0c42a8311167e 0xaa401c836715ee)))) (q (q (q (w 0x10da018c313149e 0x1e041e58a43156e 0x20dc2048087041e 0x2b5418f89ef0062) (w 0x23fc00d80070046 0x9449784d5001e 0x32ca011c003002e 0xbfc1f28353085a)) (q (w 0xc626a82a906ce 0xc441b843b07c9 0x254447f80231242 0x6c0078025125e) (w 0x2a003c017000e 0x2e1948b0f1522 0x6544238125012d 0xe3c03e89d50326))) (q (q (w 0x234446d88cb1c1a 0xcc70c808c801f 0x5c03880748037 0x3e00788d68047) (w 0x96044809b0255 0x37441c585bb0225 0x242c094817100b2 0x8c000802500ea)) (q (w 0x57c0a5823305ee 0x8e0da80070036 0xe2018c0ad0311 0x2c0c08f831101ae) (w 0x6c044809b0896 0x27bc3f040338062 0x1d6a025c017063e 0x242c0258409020e)))))) (q (q (q (q (q (w 0xc459e80d50066 0x6c11f80210046 0x8e00181b5000e 0xd2c08f82390049) (w 0x57c0b4809b0896 0x1cec02f80d88067 0x32c68f404b8626 0x147c01b804b0002)) (q (w 0x5c019890b0746 0x8c00d823f0042 0x1c001815f0296 0x47c0ad80248067) (w 0x26c0b4844b1606 0x4cc49240258112 0x242c1f288751242 0x135422f802500c2))) (q (q (w 0xbdc3fb823f0042 0xc400b801b0046 0x6e00180070066 0x1d2009c7370025) (w 0x6c01080550072 0x23c46b4023800e 0x1cec01180df119a 0x6c00b8cd50626)) (q (w 0x3144da4023800e 0x1eb435889510872 0x3c05c809f00aa 0x293c17b88090fae) (w 0xc7c4f7831716fa 0x1cec66a80f900d6 0x8400d80230626 0x174a012c017000e)))) (q (q (q (w 0x11e41b381d90902 0x1c01180250552 0x6c04c80748047 0x28403a40258046) (w 0x960038021004a 0x154019cdc90285 0x1d4050800f042a 0xc4c18f8a4f13de)) (q (w 0x8400d8017004a 0xba007c023000e 0x8400d800300aa 0x37246464025800e) (w 0x1f5c0128951129a 0xc0452e807905ee 0x6c0038021001e 0x1b2c504400f8046))) (q (q (w 0x386405d805514fe 0x29fc365875a805f 0x5c70c802f0812 0x155402a882a805f) (w 0x43201bc31f13de 0xdc204820f156e 0x1e4007802f01f2 0x5c011830114ba)) (q (w 0x1c010801b0006 0x40c1ef8282801f 0x332460180f30602 0x2e405080428047) (w 0xc0436f810301c6 0x5c04c80ba805f 0x2ec20440398146 0x8c03c80390142))))) (q (q (q (q (w 0x6c017830114ba 0xc00b80070042 0x1540588dc68047 0xc4c39d80df0002) (w 0x5c00d8023005e 0x18345ab80070042 0xf440438780805f 0x1e401b8921106e)) (q (w 0x297401180f9005e 0x3c18f89ef0602 0x1c010801b002e 0x25440bf85828047) (w 0x944a688d71106 0xbdc40487d70172 0x8400d831716fa 0xee2017c023000e))) (q (q (w 0x116c57c84031556 0x33246018149005e 0x2482017c00f000e 0x253449789510122) (w 0x8c0078017004a 0x237c29280d0804b 0xc5c3c88055119e 0x35643008ca6806f)) (q (w 0x85412e8381038e 0x235c4a88921013e 0xfc23c8335006e 0x2df401780f9004a) (w 0x8400d800f062e 0x960118017000e 0x233c46f805d1055 0xc0452e81cf00aa)))) (q (q (q (w 0x2dc677402f802e 0x248441b83e5017a 0x1e401788d712a2 0xc0452e8023004a) (w 0x6c0018017001e 0x69a003c0070042 0x26c0d78b0302ee 0x2822007c0e10112)) (q (w 0x454083832b02c6 0x8e0aa81568037 0x960af83e100f6 0x6a4017c1ad1331) (w 0x5c40838a91001a 0x9406d815f01d2 0x15a006c00f00c6 0x147c0c8851901ee))) (q (q (w 0x359416c81551626 0x3fc0a380e71216 0x51c1958c3c804b 0x212a01bc0ff020e) (w 0x66401b8d65083a 0xadc00680250c8e 0x2b1436f82f70f3e 0x71407f80e90626)) (q (w 0x5c18081030342 0x1c007801b00c6 0x41c171400d8006 0x3fc00682bd10a2) (w 0xc0408181a1038a 0x3c00d82b7002e 0x3600380630006 0x2cca012cb3d02b1)))))))) (q (q (q (q (q (w 0x57c54880dd1ad2 0x127c03e802501b6 0x3bc005808d08e6 0x6840a581c5031a) (w 0xc04081806302be 0xde007831f13de 0x6d4031808d0049 0x9e40098594804b)) (q (w 0x63424f807d00ee 0x58c0a6808d08e6 0xadc0d081c5028e 0x1b7c08182f70fae) (w 0x9418f89ef0602 0x8fc007801b006e 0xc003800d0042 0x232006c00700c6))) (q (q (w 0x292007c17302a2 0x2c4c0118351178e 0x24029800d159e 0x2822009c00700c6) (w 0x240218a7f1626 0xfc200dc00700c6 0x2940888abd053a 0x2b3c0aa8b130322)) (q (w 0x6c08480530012 0x4c0038063001a 0x2a440278bfe8013 0x53c01740138086) (w 0x6540c88c03012a 0x7fc088800b01e2 0xd4417f83651a52 0x124c0348013182a)))) (q (q (q (w 0xc04081800d0212 0x2e004800700c6 0xa3c0cb82ed0039 0x233446f88cf0cba) (w 0xd92009c313149e 0x3f200dc40b0cea 0x46c0c883270292 0xa94599401d8222)) (q (w 0xfc417f83671586 0xe14031801b1486 0x15fc3d7801d03aa 0x34c0cf81cd0af6) (w 0x2b1400580130342 0x5c18083130206 0x175400681090b3e 0x2600380630012))) (q (q (w 0x2b3c58980671411 0x232a005ca7f03f6 0x1bf41e88a0d1612 0x32408881910292) (w 0x212009c017119e 0xcd4127802d18ce 0xa3c17f836306ce 0x10c009800b11be)) (q (w 0x1b7c3c880e3119a 0x1c18083170206 0x18c00680090042 0x1040014007800e) (w 0x5b41474003800e 0x804266803d000f 0xbcc147400992ae 0x2bf446f88cf032e))))) (q (q (q (q (w 0x11fc262400b863e 0x15fc3d7801d064e 0x73400580d30426 0x1f407581f30492) (w 0xc07a80428017 0xa4001400d80c6 0x13f41ac82c28027 0xabc1a9849b067a)) (q (w 0xc1c1e98187098a 0x253442a8119057a 0x49c44189511242 0xcd4266857b08be) (w 0x3340be82d70036 0x1fdc04e806f01ea 0xc7c57e82f71012 0x5c00983010206))) (q (q (w 0xc02980fb0212 0x133413c800a8037 0x277401d8577057e 0x17540028457015e) (w 0xc0452e831f15fa 0x14c0098313158a 0x6c031859f002e 0x101442b40058006)) (q (w 0x1334031828b01c6 0xda40c5800f008a 0xc0436f810303d2 0x2e00b8003000a) (w 0x6e00180490031 0x6a00ec04300c5 0x36002800b001a 0x18c04680e30011)))) (q (q (q (w 0xc0436f81031c32 0x14005801b0006 0x2cc071800e8013 0x2b1418086df0206) (w 0x2c00b80050626 0x6c031800d0012 0xa002c0050016 0x31c0664009840a)) (q (w 0xc028801701be 0x46c18182a68017 0x1c2c38683430e1e 0x17141c8837b0336) (w 0x21c4bb8213041a 0x372441b8143082a 0x24e447f894d046e 0x4a406381451106))) (q (q (w 0x1f5c00a80170abe 0x14418f89ef05ee 0x1cec004800b0006 0x3600280130626) (w 0x4bc1ac80b50509 0x10f423e847706a6 0x20dc6788b3f060e 0x24844a68daf10aa)) (q (w 0x504105893912a2 0x2d74310857b0be2 0x60c015806d07d6 0xc7c57e89ef0fae) (w 0xc5d283010dbe 0x1fdc002805b00d6 0x5c189873b05ee 0xf802a))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1139542662825025650),(1,1835194),(2,13893058615),(3,70727768820667396878172215),(4,1794234),(5,59488064572877357268761263957804007479),(6,8855495627749337538615),(7,41875550227431066139746409354172489774),(8,626470204061691474967345913911),(9,2072762),(11,86),(12,76171182126845790334173239),(14,1040433778704990263),(15,1843254),(19,16980385944),(24,132506856144942),(25,72544035606972351797125162),(26,16980385972),(35,623994626214575618074841243703),(38,8855495628301710868535),(45,931003453578212943472978673719),(49,1892466),(52,9335137998015349342323),(57,42041724006837903754237163929042870327),(63,1085496718249435182),(79,58827831894054),(80,76473450457199002449174583),(83,72846451637447673101738039),(85,343042845583210626833440543550428219367471),(86,16174686254),(96,383791638533957462391297089550),(97,11585393041836251504695),(113,94912114339046875116003375),(129,3547447),(132,12483649583),(133,4126065307893714580537959546080151360961470519),(150,96768433111086),(159,5111761502371513539995945250668682),(169,563013181447299127),(178,14021182889409192493113),(192,927826195835387951),(194,127005002620974),(195,1396163716931960857),(206,127005002899502),(208,1396179110363324454),(238,15705333875),(258,1843419),(264,1085493960879374360),(288,123709890977992),(294,139104395993304),(296,16175079577),(302,109411771653779054783848495),(327,68727194976312),(350,47832447205401),(356,16175079569),(379,413),(384,432),(393,420),(395,416),(446,30225322453892447301099559),(473,68727195140188),(479,131957033541800),(489,63777580441625),(876,9298244509318174744777),(879,3547451),(925,3449191),(1374,1417361),(1378,3449203),(1470,3416427),(1490,15101173912),(1510,119310837670022),(1619,4612212995665527406632),(1621,123709555286215),(1689,15100256345),(1708,13355924648408021327914),(1788,1187979),(1789,187),(1793,16980459745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2404417 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0xcc6fc8abd027d 0x215415e818706fa 0x3c08480ab1272 0x2c0068ba500b6) (w 0x1fdc081873b0012 0x1417b83010626 0x4c00b80030baa 0x215406081808017)) (q (w 0x23fc41b808704a2 0x29c16488d71272 0x1400b800b00fe 0x944026400b8006) (w 0x2a006c00b0006 0x4b2006c00d003a 0x42c006400f815a 0x40c36f8ac50012))) (q (q (w 0x18c03483010626 0xc002800b009a 0x4400080348013 0x9a000c0030012) (w 0x1334039894b0142 0x240028001049a 0xf4a000c0170006 0x84430084db194e)) (q (w 0x27c12e8d59038e 0x23fc4908951042a 0x11c01888d71296 0x142af8019040a) (w 0xc004831716fa 0x380a000c001002e 0xa3a005c0030012 0x59403183b31a66)))) (q (q (q (w 0x17e417b87d71012 0x2c46f88d911b6 0x3600180090002 0x16dc1d08bcd1955) (w 0x460ce8185077e 0x255c10281531245 0x6840e2801101c6 0x40c00281dd0186)) (q (w 0x400583010dbe 0x18c00680030012 0x94400140058002 0x360008005003a) (w 0x68407181c5001d 0xc0436f81030186 0xc1288004801f 0x133400389568023))) (q (q (w 0x9040318575001e 0x2c00180050db2 0x4400680010012 0x255c0a98062800f) (w 0x400680071246 0x18a003c0090016 0x140068007001e 0x37ec001801f0002)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h61 h78 h79 h91 h96 h97 h107 h111 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3863,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),(R u98 Z1936 98),Z2762⟩,⟨⟨Z304,Z4004,Z304,Z304⟩,Z1189,Z2083,(R u60 Z3085 60)⟩,⟨⟨(R u78 Z486 78),Z4109,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1397,Z2289,Z3428⟩,⟨(R (R u78 Z719 78) u80 80),(R u98 Z1740 98),Z2512,Z3706⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1052,Z1997,Z2805⟩,⟨⟨(R u79 Z340 79),Z4026,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1224,(R u34 Z2134 34),Z3222⟩,⟨⟨(R Z534 u15 15),Z4127,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1471 u61 61),Z2330,Z3531⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1794 u97 97) u107 107),Z2598,Z3759⟩⟩,⟨⟨⟨Z184,Z3921,Z184,Z184⟩,(R u18 Z1094 18),Z2027,Z2912⟩,⟨⟨Z377,(R Z4045 u91 91),Z377,Z377⟩,Z1280,Z2188,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R Z613 u80 80),Z4146,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u96 (R u78 Z1529 78) 96),(R u78 Z2365 78),Z3591⟩,⟨(R u82 Z914 82),(R u98 Z1838 98),(R u60 Z2656 60),Z3800⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3982,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1151 u55 55),Z2053,(R u60 Z2969 60)⟩,⟨⟨(R u1 Z420 1),Z4079,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R u60 Z2239 60),Z3341⟩,⟨(R u79 Z656 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2446,Z3651⟩,⟨(R Z964 u91 91),Z1886,(R (R Z2724 u55 55) u61 61),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R u98 Z1944 98),Z2776⟩,⟨⟨Z316,Z4008,Z316,Z316⟩,(R Z1208 u32 32),Z2097,(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨(R u78 Z497 78),(R Z4114 u107 107),(R u78 Z497 78),(R u78 Z497 78)⟩,(R u60 Z1410 60),(R Z2300 u61 61),Z3439⟩,⟨(R (R u78 Z723 78) u80 80),Z1751,(R Z2538 u97 97),Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3901 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,(R (R Z2009 u111 111) u119 119),(R Z2881 u55 55)⟩,⟨⟨Z345,Z4030,Z345,Z345⟩,(R u96 Z1228 96),(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,Z1490,Z2337,Z3540⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R (R Z2619 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3926,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),Z2034,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z383,Z4051,Z383,Z383⟩,Z1288,(R Z2195 u59 59),Z3319⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,(R u96 (R u78 Z1538 78) 96),(R u78 Z2370 78),Z3601⟩,⟨Z924,Z1850,Z2679,Z3806⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3986,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,Z2057,(R u60 Z2978 60)⟩,⟨⟨(R u1 Z426 1),Z4088,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1342,Z2262,Z3359⟩,⟨(R u79 Z660 79),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2458,Z3670⟩,⟨(R u18 Z972 18),Z1898,Z2736,Z3837⟩⟩⟩,⟨⟨⟨⟨Z88,Z3878,Z88,Z88⟩,Z1032,Z1958,Z2782⟩,⟨⟨Z329,Z4016,Z329,Z329⟩,(R u96 Z1213 96),(R (R Z2114 u97 97) u107 107),Z3195⟩,⟨⟨Z512,(R Z4118 u107 107),Z512,Z512⟩,(R (R Z1444 u91 91) u124 124),Z2311,Z3489⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1764,(R u34 (R u18 Z2557 18) 34),Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1072,Z2014,Z2898⟩,⟨⟨Z357,(R Z4036 u91 91),Z357,Z357⟩,Z1239,(R u98 Z2161 98),(R u63 Z3235 63)⟩,⟨⟨Z590,Z4136,Z590,Z590⟩,(R (R Z1497 u95 95) u125 125),(R Z2354 u14 14),Z3553⟩,⟨(R u82 Z901 82),(R u34 Z1815 34),Z2630,Z3774⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3931,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),Z2042,(R u123 Z2941 123)⟩,⟨⟨Z395,Z4056,Z395,Z395⟩,(R u18 Z1299 18),(R u60 Z2226 60),Z3325⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4157,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,(R u96 (R u78 Z1542 78) 96),Z2376,Z3633⟩,⟨Z936,Z1866,(R Z2697 u124 124),Z3816⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u14 14),(R Z3995 u107 107),(R (R Z272 u2 2) u14 14),(R (R Z272 u2 2) u14 14)⟩,(R (R Z1177 u95 95) u119 119),Z2062,Z3001⟩,⟨⟨(R u65 Z441 65),Z4097,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1347,(R (R Z2273 u107 107) u124 124),Z3399⟩,⟨(R u78 Z704 78),(R u34 (R u1 Z1669 1) 34),Z2472,Z3684⟩,⟨(R u18 Z983 18),Z1905,(R (R Z2750 u119 119) u125 125),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R Z1982 u55 55),Z2793⟩,⟨⟨Z333,Z4022,Z333,Z333⟩,(R u96 Z1217 96),(R u34 Z2122 34),(R Z3200 u61 61)⟩,⟨⟨Z522,(R Z4123 u107 107),Z522,Z522⟩,Z1455,(R (R Z2325 u111 111) u125 125),Z3500⟩,⟨Z795,Z1770,(R u98 (R u82 Z2583 82) 98),Z3745⟩⟩,⟨⟨⟨Z159,Z3913,Z159,Z159⟩,(R u18 Z1081 18),Z2019,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z363,(R Z4041 u91 91),Z363,Z363⟩,Z1251,Z2175,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z600,Z4141,Z600,Z600⟩,Z1509,(R u78 Z2359 78),Z3577⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2647,Z3789⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3936,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1126,Z2046,(R Z2963 u125 125)⟩,⟨⟨(R Z404 u80 80),Z4060,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u82 Z1319 82),(R u60 Z2231 60),Z3333⟩,⟨⟨(R u78 Z651 78),Z4162,(R u78 Z651 78),(R u78 Z651 78)⟩,(R u63 Z1568 63),(R u63 Z2394 63),Z3641⟩,⟨Z949,Z1874,Z2707,Z3827⟩⟩,⟨⟨⟨(R u78 Z293 78),Z3999,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1182,Z2070,(R Z3015 u124 124)⟩,⟨⟨(R u65 Z449 65),Z4105,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1364 u59 59),Z2280,Z3417⟩,⟨(R u78 Z714 78),(R u98 Z1735 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3697⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),Z2755,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u98 Z1937 98),Z2767⟩,⟨⟨Z306,Z4005,Z306,Z306⟩,Z1192,Z2086,(R u60 Z3086 60)⟩,⟨⟨Z489,Z4110,Z489,Z489⟩,(R u60 Z1398 60),Z2294,Z3432⟩,⟨(R (R u78 Z720 78) u80 80),(R u98 Z1742 98),Z2513,Z3716⟩⟩,⟨⟨⟨Z113,Z3895,Z113,Z113⟩,Z1053,(R (R Z2005 u111 111) u119 119),Z2859⟩,⟨⟨(R u79 Z341 79),Z4027,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u96 Z1225 96),(R u98 Z2145 98),Z3223⟩,⟨⟨(R u79 Z539 79),Z4128,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1473 u61 61),Z2331,Z3536⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1796 u97 97) u107 107),Z2604,Z3760⟩⟩,⟨⟨⟨Z185,Z3922,Z185,Z185⟩,(R u18 Z1095 18),Z2028,Z2920⟩,⟨⟨Z378,(R Z4046 u91 91),Z378,Z378⟩,(R Z1282 u91 91),(R Z2191 u59 59),(R u63 Z3272 63)⟩,⟨⟨(R Z614 u80 80),Z4147,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u96 Z1530 96),Z2367,Z3593⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),(R u60 Z2664 60),Z3801⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3983 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1153 u55 55),Z2054,Z2971⟩,⟨⟨(R u1 Z421 1),(R Z4081 u107 107),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),(R u60 Z2240 60),Z3349⟩,⟨(R u79 Z657 79),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2448,Z3652⟩,⟨(R Z967 u91 91),Z1892,(R (R Z2726 u55 55) u61 61),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u98 Z1948 98),Z2778⟩,⟨⟨Z319,Z4010,Z319,Z319⟩,(R u96 Z1210 96),Z2100,(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨(R u78 Z498 78),(R Z4115 u107 107),(R u78 Z498 78),(R u78 Z498 78)⟩,(R u60 Z1414 60),(R Z2302 u61 61),Z3469⟩,⟨(R u79 Z761 79),Z1752,(R Z2539 u97 97),Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,(R (R Z2010 u111 111) u119 119),(R Z2883 u55 55)⟩,⟨⟨(R u79 Z346 79),Z4031,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1231,(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z571,Z4133,Z571,Z571⟩,(R Z1494 u95 95),Z2341,Z3542⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),(R (R Z2620 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨Z194,Z3928,Z194,Z194⟩,(R u82 Z1108 82),Z2039,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z385,Z4053,Z385,Z385⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3320⟩,⟨⟨Z637,Z4153,Z637,Z637⟩,(R u96 Z1539 96),(R u78 Z2371 78),Z3613⟩,⟨Z926,Z1852,Z2680,Z3808⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3991,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,Z2059,Z2990⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1343,Z2267,Z3375⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),Z2459,Z3680⟩,⟨(R u18 Z973 18),(R Z1900 u97 97),Z2745,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1037,Z1959,Z2783⟩,⟨⟨Z330,(R Z4017 u91 91),Z330,Z330⟩,Z1214,(R Z2115 u97 97),Z3196⟩,⟨⟨Z515,(R Z4119 u107 107),Z515,Z515⟩,Z1447,Z2320,Z3491⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1766,(R u34 (R u18 Z2560 18) 34),Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1074,Z2016,Z2901⟩,⟨⟨Z360,(R Z4038 u91 91),Z360,Z360⟩,Z1242,(R u98 Z2163 98),(R u63 Z3236 63)⟩,⟨⟨Z593,Z4137,Z593,Z593⟩,(R (R Z1499 u95 95) u125 125),Z2356,Z3572⟩,⟨(R u82 Z902 82),Z1824,(R u123 Z2634 123),Z3784⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3933,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),Z2043,Z2946⟩,⟨⟨(R Z400 u80 80),Z4057,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u18 Z1303 18),Z2228,Z3327⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4158,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R u78 Z1545 78),(R u63 Z2385 63),Z3635⟩,⟨Z937,Z1867,(R Z2699 u124 124),Z3817⟩⟩,⟨⟨⟨(R u78 Z275 78),(R Z3996 u107 107),(R u78 Z275 78),(R u78 Z275 78)⟩,(R (R Z1179 u95 95) u119 119),Z2063,Z3010⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1349,(R (R Z2274 u107 107) u124 124),Z3412⟩,⟨(R u78 Z705 78),(R u34 Z1719 34),(R (R Z2482 u111 111) u128 128),Z3686⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),(R Z2751 u125 125),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1044,(R Z1983 u55 55),Z2794⟩,⟨⟨(R u79 Z334 79),(R Z4023 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1218,(R u34 Z2125 34),(R Z3201 u61 61)⟩,⟨⟨Z528,Z4124,Z528,Z528⟩,Z1464,(R (R Z2326 u111 111) u125 125),Z3503⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1778,(R u98 (R u82 Z2586 82) 98),Z3749⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3914,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1083 18),Z2020,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z372,(R Z4042 u91 91),Z372,Z372⟩,Z1254,Z2177,(R u63 Z3266 63)⟩,⟨⟨Z601,Z4142,Z601,Z601⟩,(R (R Z1521 u14 14) u32 32),Z2361,Z3578⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R u60 Z2652 60),Z3791⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3937,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1129,Z2047,Z2965⟩,⟨⟨(R Z405 u80 80),Z4061,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u82 Z1323 82),(R u60 Z2233 60),Z3335⟩,⟨⟨(R u78 Z652 78),Z4164,(R u78 Z652 78),(R u78 Z652 78)⟩,(R u63 Z1571 63),(R u63 Z2396 63),Z3642⟩,⟨Z950,Z1875,Z2719,Z3828⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4000,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1185,Z2076,(R Z3017 u124 124)⟩,⟨⟨(R u65 Z450 65),Z4106,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1366 u59 59),Z2281,Z3418⟩,⟨(R u78 Z716 78),(R u98 Z1736 98),Z2488,Z3699⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2756,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),(R u98 Z1942 98),Z2768⟩,⟨⟨Z307,Z4006,Z307,Z307⟩,Z1198,Z2089,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨(R u78 Z491 78),Z4111,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u60 Z1403 60),(R Z2297 u61 61),Z3434⟩,⟨(R (R u78 Z721 78) u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2525,Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3899,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1058,(R Z2006 u111 111),Z2871⟩,⟨⟨(R u79 Z343 79),Z4028,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 Z1226 96),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z543 79),Z4129,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1478,Z2332,Z3538⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,(R (R Z2615 u55 55) u59 59),Z3761⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3923 u91 91),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1100,Z2030,Z2922⟩,⟨⟨Z380,(R Z4047 u91 91),Z380,Z380⟩,(R Z1283 u91 91),(R Z2193 u59 59),Z3317⟩,⟨⟨(R Z616 u80 80),Z4148,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1535,(R u78 Z2368 78),Z3594⟩,⟨Z917,(R u98 Z1840 98),(R u60 Z2665 60),Z3803⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3984 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1154 u55 55),Z2055,Z2972⟩,⟨⟨(R u1 Z423 1),Z4083,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),(R u60 Z2242 60),Z3352⟩,⟨(R u79 Z658 79),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2450,Z3654⟩,⟨Z970,Z1893,Z2732,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u98 Z1949 98),Z2779⟩,⟨⟨(R Z322 u15 15),Z4011,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1211,Z2109,Z3177⟩,⟨⟨(R u78 Z504 78),(R Z4116 u107 107),(R u78 Z504 78),(R u78 Z504 78)⟩,(R u96 Z1432 96),Z2307,Z3471⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1754,Z2541,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3906,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,Z2011,(R Z2884 u55 55)⟩,⟨⟨Z349,Z4033,Z349,Z349⟩,Z1235,(R u98 Z2158 98),(R Z3228 u125 125)⟩,⟨⟨Z588,Z4134,Z588,Z588⟩,(R (R Z1495 u95 95) u125 125),Z2343,Z3543⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2624,Z3765⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3929 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1109 82),Z2040,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z386,(R Z4054 u107 107),Z386,Z386⟩,(R u18 Z1293 18),Z2223,Z3323⟩,⟨⟨Z638,Z4154,Z638,Z638⟩,(R u96 (R u78 Z1540 78) 96),(R u78 Z2374 78),Z3620⟩,⟨Z934,Z1854,Z2692,Z3809⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3993,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1161,Z2060,Z2997⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1344,(R (R Z2270 u107 107) u124 124),Z3384⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),Z2460,Z3682⟩,⟨(R u18 Z974 18),(R Z1901 u97 97),(R (R Z2747 u119 119) u125 125),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,Z1965,Z2787⟩,⟨⟨(R u79 Z331 79),Z4018,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1215,(R (R Z2116 u97 97) u107 107),(R Z3198 u61 61)⟩,⟨⟨Z516,(R Z4120 u107 107),Z516,Z516⟩,Z1452,(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1768,(R u34 (R u18 Z2561 18) 34),Z3738⟩⟩,⟨⟨⟨Z146,Z3911,Z146,Z146⟩,Z1076,Z2017,Z2904⟩,⟨⟨Z361,(R (R Z4039 u91 91) u107 107),Z361,Z361⟩,Z1247,Z2171,(R u63 Z3246 63)⟩,⟨⟨Z594,Z4138,Z594,Z594⟩,Z1500,Z2357,Z3574⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R u123 Z2635 123),Z3786⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3934,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),Z2044,(R u123 Z2952 123)⟩,⟨⟨(R Z401 u80 80),Z4058,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u18 Z1306 18),(R u60 Z2229 60),Z3328⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4159,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,(R u78 Z1546 78),(R u63 Z2388 63),Z3637⟩,⟨Z938,Z1868,Z2700,Z3823⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3997,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1180 u95 95) u119 119),Z2064,(R Z3012 u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z4103 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1358,Z2276,Z3413⟩,⟨(R u78 Z706 78),(R u34 Z1723 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3688⟩,⟨(R u18 Z986 18),(R u34 Z1910 34),(R (R Z2752 u119 119) u125 125),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1048,(R Z1984 u55 55),Z2802⟩,⟨⟨(R u79 Z335 79),Z4024,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u96 Z1222 96),(R u34 Z2128 34),Z3220⟩,⟨⟨Z532,Z4125,Z532,Z532⟩,(R Z1469 u61 61),(R (R Z2328 u111 111) u125 125),Z3521⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1779,(R u98 (R u82 Z2587 82) 98),Z3756⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3915,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1087 18),Z2021,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z373,(R Z4043 u91 91),Z373,Z373⟩,Z1259,Z2179,(R u63 Z3267 63)⟩,⟨⟨Z607,Z4143,Z607,Z607⟩,(R u96 Z1527 96),(R u78 Z2362 78),Z3579⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),Z2653,Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3939,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1141,Z2051,(R u60 Z2966 60)⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,(R u82 Z1325 82),(R u60 Z2235 60),Z3337⟩,⟨⟨(R u78 Z653 78),Z4166,(R u78 Z653 78),(R u78 Z653 78)⟩,(R u96 Z1643 96),(R u63 Z2399 63),Z3644⟩,⟨Z953,Z1880,(R (R Z2721 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨Z300,Z4002,Z300,Z300⟩,Z1186,Z2077,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z452 65),Z4107,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1367 u59 59),Z2283,Z3422⟩,⟨(R u78 Z717 78),(R u98 Z1737 98),Z2499,Z3703⟩,⟨(R u82 Z1000 82),(R u34 Z1924 34),Z2757,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),(R u98 Z1943 98),Z2773⟩,⟨⟨Z310,Z4007,Z310,Z310⟩,Z1201,Z2096,(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨(R u78 Z492 78),Z4113,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u60 Z1404 60),(R Z2299 u61 61),Z3437⟩,⟨(R u78 Z722 78),Z1746,(R Z2537 u97 97),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3900,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1063,(R (R Z2008 u111 111) u119 119),(R Z2880 u55 55)⟩,⟨⟨(R u79 Z344 79),Z4029,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1227,(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4130,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,Z1479,Z2335,Z3539⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),(R (R Z2616 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3924,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),Z2031,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z382,(R Z4049 u91 91),Z382,Z382⟩,(R Z1285 u91 91),(R Z2194 u59 59),Z3318⟩,⟨⟨(R Z617 u80 80),Z4151,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u78 Z1536 78),Z2369,Z3596⟩,⟨Z922,(R u98 Z1841 98),Z2670,Z3805⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3985,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1155 u55 55),Z2056,(R u60 Z2977 60)⟩,⟨⟨(R u1 Z424 1),Z4085,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1337,(R u60 Z2243 60),Z3353⟩,⟨(R u79 Z659 79),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2456,Z3665⟩,⟨(R u18 Z971 18),Z1894,Z2733,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3876,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1027,(R u98 Z1950 98),Z2781⟩,⟨⟨(R u79 Z328 79),Z4012,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1212,(R (R Z2112 u97 97) u107 107),Z3194⟩,⟨⟨(R Z509 u66 66),(R Z4117 u107 107),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u96 Z1437 96),Z2309,Z3488⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1763,(R u34 (R u18 Z2551 18) 34),Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3907 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1070,Z2013,Z2897⟩,⟨⟨Z353,(R Z4034 u91 91),Z353,Z353⟩,Z1236,(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨⟨Z589,Z4135,Z589,Z589⟩,(R (R Z1496 u95 95) u125 125),(R Z2351 u14 14),Z3547⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),(R u123 Z2628 123),Z3773⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3930,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1113 82),Z2041,(R u123 Z2940 123)⟩,⟨⟨Z389,Z4055,Z389,Z389⟩,(R u18 Z1297 18),Z2224,Z3324⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4155,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R u96 Z1541 96),(R u78 Z2375 78),Z3632⟩,⟨Z935,Z1862,(R Z2695 u124 124),Z3813⟩⟩,⟨⟨⟨Z250,Z3994,Z250,Z250⟩,(R Z1176 u95 95),Z2061,Z2998⟩,⟨⟨(R u65 Z440 65),Z4095,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1346,(R (R Z2272 u107 107) u124 124),Z3397⟩,⟨(R u78 Z703 78),(R u34 (R u1 Z1668 1) 34),Z2461,Z3683⟩,⟨(R u18 Z981 18),(R Z1903 u97 97),(R (R Z2748 u119 119) u125 125),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R Z1979 u55 55),Z2788⟩,⟨⟨Z332,Z4020,Z332,Z332⟩,(R u96 Z1216 96),Z2117,(R Z3199 u61 61)⟩,⟨⟨Z521,(R Z4121 u107 107),Z521,Z521⟩,Z1453,(R Z2324 u111 111),Z3496⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1769,(R u98 (R u82 Z2577 82) 98),Z3739⟩⟩,⟨⟨⟨Z158,Z3912,Z158,Z158⟩,(R u18 Z1077 18),Z2018,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z362,(R Z4040 u91 91),Z362,Z362⟩,Z1248,Z2174,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z595,Z4140,Z595,Z595⟩,Z1507,Z2358,Z3575⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R Z2643 u119 119),Z3787⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3935,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),Z2045,(R u123 Z2953 123)⟩,⟨⟨(R Z403 u80 80),Z4059,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u82 Z1316 82),Z2230,Z3331⟩,⟨⟨(R u78 Z650 78),Z4161,(R u78 Z650 78),(R u78 Z650 78)⟩,(R u63 Z1566 63),(R u63 Z2390 63),Z3639⟩,⟨Z940,Z1872,Z2706,Z3826⟩⟩,⟨⟨⟨(R u78 Z288 78),Z3998,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z1181 u95 95) u119 119),Z2065,(R Z3013 u124 124)⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1363 u59 59),Z2277,Z3415⟩,⟨(R u78 Z707 78),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3690⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),Z2753,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,Z1988,Z2804⟩,⟨⟨Z336,Z4025,Z336,Z336⟩,(R u96 Z1223 96),(R u34 Z2131 34),Z3221⟩,⟨⟨(R Z533 u15 15),Z4126,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1470 u61 61),Z2329,Z3524⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,Z2594,Z3758⟩⟩,⟨⟨⟨Z172,Z3917,Z172,Z172⟩,(R u18 Z1089 18),Z2025,(R Z2911 u128 128)⟩,⟨⟨Z374,(R Z4044 u91 91),Z374,Z374⟩,Z1268,Z2183,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R Z612 u80 80),Z4144,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u96 Z1528 96),Z2363,Z3589⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),(R u60 Z2655 60),Z3799⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3981,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1150,Z2052,(R u60 Z2968 60)⟩,⟨⟨(R u1 Z417 1),Z4064,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),Z2236,Z3339⟩,⟨(R u78 Z654 78),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2435,Z3647⟩,⟨Z962,Z1881,(R (R Z2722 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z303,Z4003,Z303,Z303⟩,Z1188,Z2080,(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124)⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z4108,(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,Z1394,Z2285,Z3427⟩,⟨(R (R u78 Z718 78) u80 80),(R u98 Z1739 98),Z2511,Z3704⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z2761,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
