import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 16241279077) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1876181) (lf 1941733) (lf 3506539)) (node (lf 14765236372) (lf 15906611405) (lf 1892559) (lf 13087473688)) (node (lf 129754184655018) (lf 7852499029) (lf 13872528070710125068344) (lf 2064547)) (node (lf 106115288719513) (lf 120960977617098) (lf 3522871) (lf 13826023502))) (node (node (node (lf 1400971) (lf 136355548954736) (lf 1400971) (lf 1400971)) (lf 1646665) (lf 1908841) (lf 3539315)) (node (lf 1466531) (lf 53331750412361) (lf 16175177905) (lf 12215091254)) (node (lf 106114751783081) (lf 1540282755446358086) (lf 1056863) (lf 136351119769646)) (node (lf 3959840811) (lf 139103053766813) (lf 3293509) (lf 16241942642))) (node (node (lf 114361021636744) (lf 14564270217) (lf 1925227) (lf 3473791)) (node (lf 56628003266567) (lf 132506252353737) (lf 134706483716307) (lf 11677319203)) (node (lf 133602945179827) (lf 66526963769417) (lf 3449251) (lf 136351656640566)) (node (lf 4228341807) (lf 6376054863) (lf 3408215) (lf 119861129461846))) (node (node (lf 1761433) (lf 129207314768011) (lf 1639371844329701452) (lf 9664503824)) (node (lf 1400875) (lf 133605092925651) (lf 139104664576213) (lf 14631067738)) (node (lf 1396149973103861810) (lf 136904298930377) (lf 3326245) (lf 16912957498)) (node (lf 680003) (lf 123709823844560) (lf 3490145) (lf 136354072559706)))) (node (node (node (node (lf 1335443) (lf 2064485) (lf 1335443) (lf 1335443)) (lf 56630151028807) (lf 57731273482279) (lf 3285391)) (node (lf 53328528744465) (lf 12322848423588720623686) (lf 1974385) (lf 123155503644696)) (node (lf 1360121175547961382) (lf 14295916693) (lf 136905641107641) (lf 11677491246)) (node (lf 136901614297241) (lf 14698561738) (lf 3309885) (lf 15033172035))) (node (node (node (lf 13892722827) (lf 16913465464) (lf 13892722827) (lf 13892722827)) (lf 5973352521) (lf 66528037642313) (lf 3252619)) (node (lf 1417379) (lf 62127843434513) (lf 132507057856721) (lf 13825704014)) (node (lf 132504104607917) (lf 1777753) (lf 8658034801) (lf 12214362166)) (node (lf 12550815914) (lf 123709890863261) (lf 3162443) (lf 2064579))) (node (node (lf 5570453523) (lf 58829174317131) (lf 58830516477995) (lf 10470162448)) (node (lf 100617059377319) (lf 8265082710607389065360) (lf 134156727894194) (lf 12482723875)) (node (lf 133602945163411) (lf 123709622509781) (lf 3383707) (lf 13087752250)) (node (lf 4362543137) (lf 53332287299617) (lf 3539287) (lf 126458199326806))) (node (node (lf 14429905043) (lf 1679437) (lf 139104396091597) (lf 131951059927056)) (node (lf 102816082665643) (lf 133605092909203) (lf 9298276040563618513076) (lf 1876131)) (node (lf 12416639143) (lf 8265118743802991411352) (lf 3309867) (lf 117660629778496)) (node (lf 1728707) (lf 106994141352965631956762658) (lf 3309923) (lf 126458870415456)))) (node (node (node (node (lf 4765048839) (lf 133056342933606) (lf 4765048839) (lf 4765048839)) (lf 56630687883271) (lf 1612345848116297766) (lf 3482023)) (node (lf 1297089471455625232) (lf 14027448523) (lf 70926084186193) (lf 128653061865496)) (node (lf 1433771) (lf 16443482325) (lf 136904768684216) (lf 119858445107246)) (node (lf 106115288604825) (lf 1567303803656110156) (lf 3473729) (lf 1876163))) (node (node (lf 1695883) (lf 5973286921) (lf 136905372803303) (lf 3539321)) (node (lf 1876137) (lf 62128917192721) (lf 1990771) (lf 1278053)) (node (lf 132504104607889) (lf 53332287348809) (lf 8657969217) (lf 119858981978166)) (node (lf 12550815914) (lf 9298167940976811344076) (lf 3408207) (lf 13825253454))) (node (node (lf 1728659) (lf 12175328519691929477186) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 11879653543) (lf 63227757764691) (lf 133605831098546) (lf 1597475)) (node (lf 8929061900174174208146) (lf 136904298930391) (lf 3490065) (lf 123157785346106)) (node (lf 12953518256) (lf 106390194929471084095471648) (lf 3473755) (lf 136353804124246))) (node (node (lf 10330573028833030774792) (lf 6241787981) (lf 9298240007367613317292) (lf 10470227992)) (node (lf 129205167055019) (lf 8929188018558074372242) (lf 2039929) (lf 15704809578)) (node (lf 35737953558553) (lf 9150593986187708924056) (lf 3457327) (lf 15369502784)) (node (lf 1646787) (lf 8929260084949279064226) (lf 3506535) (lf 136354475212896)))) (node (node (node (node (lf 110512261177481) (lf 133056611369066) (lf 110512261177481) (lf 110512261177481)) (lf 127008023060679) (lf 128108608643271) (lf 3391859)) (node (lf 417827) (lf 1712209) (lf 13577380161132188794928) (lf 16912678936)) (node (lf 62125695688721) (lf 48934106587207) (lf 16980541676) (lf 126455514972206)) (node (lf 7084382990303170461848) (lf 123709890977949) (lf 3178821) (lf 15705071722))) (node (node (lf 44533509398537) (lf 15638012103) (lf 136905372803241) (lf 3359103)) (node (lf 1026919682631073954) (lf 123709085573265) (lf 1666395641519816786) (lf 16107405424)) (node (lf 63225878470707) (lf 48934106505241) (lf 3252619) (lf 126456051843126)) (node (lf 4362592315) (lf 6510338135) (lf 3539279) (lf 131955220676686))) (node (node (lf 954862087250813074) (lf 120410282221707) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 15637815465) (lf 63228026183699) (lf 1675405039932047444) (lf 13825761358)) (node (lf 16443187381) (lf 136903762043033) (lf 3195173) (lf 128655343566906)) (node (lf 12953518256) (lf 123709823844560) (lf 3318163) (lf 126458467762266))) (node (node (lf 972878684850651272) (lf 14832738507) (lf 1974447) (lf 100065759117336)) (node (lf 8633913991695749628042) (lf 6241820755) (lf 66528305946681) (lf 16241680498)) (node (lf 1405189058262908952) (lf 6241869899) (lf 3408183) (lf 133053792796736)) (node (lf 1745097) (lf 893029) (lf 3342697) (lf 15704342629))))) (node (node (node (node (node (lf 1204363) (lf 16242221170) (lf 1204363) (lf 1204363)) (lf 1026937276964864194) (lf 2007269) (lf 3539307)) (node (lf 1802397) (lf 1062970472298815690) (lf 1892527) (lf 113259898847256)) (node (lf 1433647) (lf 14564368595) (lf 13872528070709319761976) (lf 100067235512366)) (node (lf 136902151184567) (lf 14765744338) (lf 3326265) (lf 14362001475))) (node (node (node (lf 1663115) (lf 16913399920) (lf 1663115) (lf 1663115)) (lf 5436416071) (lf 66528037642343) (lf 3277173)) (node (lf 1859747) (lf 62127843434569) (lf 16175145169) (lf 12483526714)) (node (lf 106114751783057) (lf 14564384979) (lf 1056831) (lf 16912859182)) (node (lf 483379) (lf 139103322218709) (lf 3342661) (lf 16643981379))) (node (node (lf 1204243) (lf 15638012041) (lf 59930565173323) (lf 3506559)) (node (lf 56628540137479) (lf 123709085524113) (lf 134706483716275) (lf 11678277678)) (node (lf 133603213615283) (lf 53332287234073) (lf 3482023) (lf 16912924726)) (node (lf 4228309039) (lf 1843297) (lf 3424599) (lf 123159664394326))) (node (node (lf 14429905049) (lf 8043708269824413548682) (lf 139104396091627) (lf 15369109520)) (node (lf 58827831894059) (lf 133605361361107) (lf 139104664576181) (lf 15033172003)) (node (lf 1396149973103861798) (lf 123709622395033) (lf 3162407) (lf 12885450816)) (node (lf 811075) (lf 1859683) (lf 3514795) (lf 16913219674)))) (node (node (node (node (lf 1597587) (lf 2064613) (lf 1597587) (lf 1597587)) (lf 56630687899719) (lf 57731273252903) (lf 3375473)) (node (lf 53330676293657) (lf 1504253957957607498) (lf 70926084186217) (lf 10201374744)) (node (lf 1360121175480811558) (lf 14832836821) (lf 136905574121688) (lf 13087653934)) (node (lf 106115288703129) (lf 1810525) (lf 3350935) (lf 15033983072))) (node (node (lf 1433745) (lf 7047094345) (lf 13282160193960349040712) (lf 3375481)) (node (lf 1482915) (lf 62128917192781) (lf 132507057660081) (lf 14362574934)) (node (lf 132503030833297) (lf 53332287348821) (lf 8658034785) (lf 13087719478)) (node (lf 12550815914) (lf 139103322218653) (lf 3244363) (lf 117661569302606))) (node (node (lf 1220755) (lf 58829979623499) (lf 1630362445917470794) (lf 9663963152)) (node (lf 127005875314855) (lf 8855378520966094717072) (lf 134156727763122) (lf 12483584058)) (node (lf 133603213598867) (lf 136903762043093) (lf 3522823) (lf 113262180548666)) (node (lf 4362477601) (lf 106390194929471084095537232) (lf 3211609) (lf 128657222615126))) (node (node (lf 1761463) (lf 5436448843) (lf 139104396091565) (lf 133050571571216)) (node (lf 102815948431499) (lf 133605361344659) (lf 9150688575524852891828) (lf 15435874339)) (node (lf 12282388647) (lf 9150593986187843240088) (lf 3359023) (lf 119859653066816)) (node (lf 1859779) (lf 106994141370980030466244642) (lf 3342691) (lf 128657893703776)))) (node (node (node (node (lf 1179981587828244487) (lf 136354877866086) (lf 1179981587828244487) (lf 1179981587828244487)) (lf 98530627489893313900199942) (lf 1612345848116068390) (lf 3506545)) (node (lf 1335331) (lf 14027448519) (lf 62129454063665) (lf 131951596797976)) (node (lf 1450033) (lf 14832803989) (lf 1121530463204868280) (lf 123156980039726)) (node (lf 136902151184553) (lf 123709890978005) (lf 3506497) (lf 15435874371))) (node (node (lf 13892968587) (lf 7047028745) (lf 136904835915977) (lf 3187075)) (node (lf 1482925) (lf 123709085573325) (lf 64329148555347) (lf 1876124)) (node (lf 8855234388183685070992) (lf 66526963769431) (lf 8657838145) (lf 123157516910646)) (node (lf 12550815914) (lf 8265136760400524181660) (lf 3440975) (lf 15369617486))) (node (node (lf 14161436819) (lf 120410416455883) (lf 15906726115) (lf 102264245534736)) (node (lf 12416524455) (lf 63228026200147) (lf 2007157) (lf 1335363)) (node (lf 12416622771) (lf 123709622509721) (lf 3375385) (lf 12483076154)) (node (lf 1581240) (lf 106390194929471083827036192) (lf 3490139) (lf 16913186902))) (node (node (lf 12416393365) (lf 7315529805) (lf 1974507) (lf 10200834072)) (node (lf 129205167022219) (lf 8929206032956583854226) (lf 70926621122665) (lf 16107044899)) (node (lf 66524816023607) (lf 1794139) (lf 3506479) (lf 126456722931776)) (node (lf 1679555) (lf 8929278099347788546210) (lf 3211625) (lf 16913268832)))) (node (node (node (node (lf 110512261243017) (lf 136355146301546) (lf 110512261243017) (lf 110512261243017)) (lf 127008023109831) (lf 15638257863) (lf 3424627)) (node (lf 811043) (lf 53331750412365) (lf 13577380161131920359472) (lf 1277987)) (node (lf 62126769446929) (lf 12617996333166656897094) (lf 16980541660) (lf 128654538260526)) (node (lf 9150418326558640242840) (lf 139103053766869) (lf 3195205) (lf 16107044931))) (node (node (lf 44533509529617) (lf 14564335817) (lf 136904835670185) (lf 3383707)) (node (lf 1368103) (lf 132506252353741) (lf 1666395641519816754) (lf 16241623154)) (node (lf 63225610002451) (lf 66526426882073) (lf 3293443) (lf 128655075131446)) (node (lf 4362592311) (lf 6510338127) (lf 3162451) (lf 133054732320846))) (node (node (lf 954862087519248530) (lf 129207314800843) (lf 1941613) (lf 117657408552976)) (node (lf 15637881001) (lf 102157552558725185994768402) (lf 139104933028083) (lf 14362001443)) (node (lf 1499191) (lf 136904298930389) (lf 3227941) (lf 131953878499386)) (node (lf 1597507) (lf 15101296856) (lf 3375457) (lf 128657491050586))) (node (node (lf 6107389971) (lf 15906480331) (lf 1925351) (lf 102264782405656)) (node (lf 11879686315) (lf 7852433491) (lf 66527500640313) (lf 16643981347)) (node (lf 106115288719541) (lf 12765570287955625001034) (lf 3424567) (lf 136352327729216)) (node (lf 1876169) (lf 958565) (lf 3391851) (lf 15705350250))))) (node (node (node (node (node (lf 1335435) (lf 16643981413) (lf 1335435) (lf 1335435)) (lf 1630279) (lf 1892455) (lf 3244397)) (node (lf 14765236372) (lf 1695823) (lf 1695919) (lf 117657945423896)) (node (lf 11142112670088899674150) (lf 14832804051) (lf 136905641238745) (lf 102266258800686)) (node (lf 101717107875993) (lf 14765744330) (lf 3244349) (lf 14362894422))) (node (node (node (lf 13624500363) (lf 136355683172466) (lf 13624500363) (lf 13624500363)) (lf 5973286983) (lf 62129454243913) (lf 3309941)) (node (lf 19596607522) (lf 62128917192783) (lf 16175145137) (lf 12886179904)) (node (lf 132504104607919) (lf 14564384967) (lf 778303) (lf 102266795671606)) (node (lf 483371) (lf 123709890928797) (lf 3211591) (lf 16644595832))) (node (node (lf 417811) (lf 1663051) (lf 59930565173291) (lf 3539327)) (node (lf 10846928735012479320070) (lf 132505178546321) (lf 134706483585203) (lf 12214255651)) (node (lf 102816619585683) (lf 66526963769369) (lf 3514795) (lf 105565599039546)) (node (lf 1581121) (lf 53332555800657) (lf 3473751) (lf 14362124374))) (node (node (lf 1499283) (lf 8634004080183119200394) (lf 139104127639757) (lf 126453501706256)) (node (lf 1342104577880973346) (lf 133605361377491) (lf 139104933028053) (lf 15033720928)) (node (lf 1396149973036711974) (lf 136904298930329) (lf 3211559) (lf 13087801408)) (node (lf 1630403) (lf 63229100089443) (lf 3539297) (lf 15033213024)))) (node (node (node (node (lf 106663500726410) (lf 128658296356966) (lf 106663500726410) (lf 106663500726410)) (lf 56630687948871) (lf 56631493189671) (lf 3441009)) (node (lf 53330676293649) (lf 1504253957957607494) (lf 62129722695761) (lf 15369175064)) (node (lf 11879702699) (lf 16443449557) (lf 136905574121656) (lf 113261375242286)) (node (lf 136902151184565) (lf 53332555817045) (lf 3375425) (lf 827459))) (node (node (lf 1695889) (lf 5436416009) (lf 13282196222757368004680) (lf 3424633)) (node (lf 1417385) (lf 62128917192777) (lf 132506789224625) (lf 14631010394)) (node (lf 106114751733905) (lf 66526426882133) (lf 8658034753) (lf 113261912113206)) (node (lf 1532082) (lf 139103053717661) (lf 3293515) (lf 119860592590926))) (node (node (lf 14161191059) (lf 58829979639883) (lf 1630362445917470762) (lf 10939924496)) (node (lf 819750800968704162) (lf 1728595) (lf 1099011914909499570) (lf 12885426211)) (node (lf 6863008549520194945170) (lf 119311441764505) (lf 3293449) (lf 117660227125306)) (node (lf 35737953509409) (lf 106389051217826615441096736) (lf 3359067) (lf 131955757547606))) (node (node (lf 117659959230610) (lf 6241755211) (lf 139104127393965) (lf 136349106503696)) (node (lf 129205167038635) (lf 8929206034056162730178) (lf 9298262528114529304756) (lf 15436374118)) (node (lf 101167352135846) (lf 9150562459341049888920) (lf 3408175) (lf 123158187999296)) (node (lf 630857) (lf 133606435250403) (lf 3424615) (lf 131956428636256)))) (node (node (node (node (lf 13745036271623) (lf 16913317990) (lf 13745036271623) (lf 13745036271623)) (lf 98531217785703672605851654) (lf 1612345298024710182) (lf 3539313)) (node (lf 319523) (lf 1712335) (lf 13577380161132188991568) (lf 133051108442136)) (node (lf 35737416622097) (lf 16443416725) (lf 139104664527069) (lf 11677769774)) (node (lf 136902151184537) (lf 123709890977997) (lf 3522881) (lf 15436636262))) (node (node (lf 1695919) (lf 14027399367) (lf 136904835915945) (lf 3219847)) (node (lf 1876141) (lf 123709085573321) (lf 64329148424243) (lf 15436316774)) (node (lf 1466419) (lf 53332287348761) (lf 3162371) (lf 12214640694)) (node (lf 2588730) (lf 9298154428528259072156) (lf 3457359) (lf 126457662455886))) (node (node (lf 86321931657363) (lf 129206509478091) (lf 15906726091) (lf 105562780467216)) (node (lf 15637749927) (lf 63228026216531) (lf 66528306159701) (lf 1597603)) (node (lf 16443154611) (lf 136903762043081) (lf 3293473) (lf 15369453626)) (node (lf 1581232) (lf 123709890961617) (lf 3539291) (lf 123159932829786))) (node (node (lf 14563877001) (lf 7315628109) (lf 1974503) (lf 10939990040)) (node (lf 6862972516324592599178) (lf 8929206034056095482002) (lf 66528306077785) (lf 16107462768)) (node (lf 66524279136281) (lf 51133398278219) (lf 3522863) (lf 128655746220096)) (node (lf 1745091) (lf 827491) (lf 3228009) (lf 15435874405)))) (node (node (node (node (lf 109961364504713) (lf 16913350762) (lf 109961364504713) (lf 109961364504713)) (lf 963883583378350274) (lf 15504007335) (lf 3473779)) (node (lf 1368227) (lf 62127843434573) (lf 16175177961) (lf 1335452)) (node (lf 106114751783085) (lf 1540282755513507922) (lf 16980476124) (lf 131953073193006)) (node (lf 9150449853405299277976) (lf 121510733455517) (lf 3227973) (lf 16107724912))) (node (node (lf 10035389090458612408328) (lf 15638077641) (lf 8855486620552901755048) (lf 3408255)) (node (lf 30239724199943) (lf 123709085556881) (lf 1666395641519685682) (lf 16644276344)) (node (lf 63225878437907) (lf 66526963769429) (lf 3326211) (lf 131953610063926)) (node (lf 4362592303) (lf 6376087639) (lf 3342675) (lf 136353267253326))) (node (node (lf 1253523) (lf 120410416439435) (lf 62129722712141) (lf 119856431841296)) (node (lf 15637749897) (lf 102158438002440724053245970) (lf 136905641320661) (lf 14362632278)) (node (lf 31339772796967) (lf 123709622493337) (lf 3260709) (lf 133053390143546)) (node (lf 581699) (lf 15101296848) (lf 3440993) (lf 131956025983066))) (node (node (lf 1286292) (lf 14832771277) (lf 1925327) (lf 105563317338136)) (node (lf 15906218155) (lf 6241853525) (lf 13872528070710125199448) (lf 16644333688)) (node (lf 136901614297269) (lf 121510733439179) (lf 3473719) (lf 16913006656)) (node (lf 1745101) (lf 1876195) (lf 3441003) (lf 16107044965))))) (node (node (node (node (node (lf 1597579) (lf 16644874360) (lf 1597579) (lf 1597579)) (lf 47834058006599) (lf 57731273482311) (lf 3342701)) (node (lf 35736342700049) (lf 44535523139655) (lf 1080992568866095278) (lf 119856968712216)) (node (lf 1360121175547961386) (lf 16443416787) (lf 136905641238713) (lf 105564793733166)) (node (lf 136901614297257) (lf 120960977617098) (lf 3277117) (lf 14631329882))) (node (node (node (lf 1187979) (lf 16913416306) (lf 1187979) (lf 1187979)) (lf 7047028807) (lf 66527500755017) (lf 3342709)) (node (lf 1384611) (lf 53331750412305) (lf 16174948529) (lf 1597596)) (node (lf 106114751766673) (lf 118761685926086) (lf 210015311609918) (lf 105565330604086)) (node (lf 3959840811) (lf 139103322218701) (lf 3342663) (lf 2064451))) (node (node (lf 679955) (lf 50033081294923) (lf 59930564976683) (lf 83572547584016)) (node (lf 10847144912192639614982) (lf 132506252353681) (lf 134156727894226) (lf 12215148598)) (node (lf 133603213631667) (lf 103972048106303450790821912) (lf 3547567) (lf 12482797626)) (node (lf 4362543153) (lf 53332555800609) (lf 3490135) (lf 15369683030))) (node (node (lf 1761427) (lf 8634058123378647646346) (lf 139104127639725) (lf 128652524994576)) (node (lf 1342130966965346338) (lf 120410953375891) (lf 139104933028021) (lf 1335397)) (node (lf 12416639155) (lf 136903761928345) (lf 3162411) (lf 113262583201856)) (node (lf 1663171) (lf 106993846205060452603936802) (lf 3162467) (lf 15369764960)))) (node (node (node (node (lf 2617319431) (lf 131956831289446) (lf 2617319431) (lf 2617319431)) (lf 47834057990151) (lf 1612345848116297798) (lf 3457393)) (node (lf 1297071879269580816) (lf 1504253957890457670) (lf 62129722695729) (lf 126454038577176)) (node (lf 1450159) (lf 14564368533) (lf 136905573990584) (lf 117659421818926)) (node (lf 136901614280857) (lf 53332555817037) (lf 3440961) (lf 1597541))) (node (node (lf 1433739) (lf 7047159881) (lf 13282196226605860028488) (lf 3449251)) (node (lf 1482921) (lf 53331750363153) (lf 1085497268139327664) (lf 15033663584)) (node (lf 132504104607913) (lf 48934106603545) (lf 8657969249) (lf 117659958689846)) (node (lf 1532074) (lf 139103053652125) (lf 3359055) (lf 123159127523406))) (node (node (lf 1466515) (lf 12175256455500821782594) (lf 1630362445917274154) (lf 95667175669776)) (node (lf 1035923583082487970) (lf 50033618231379) (lf 1099011914909499570) (lf 12886237248)) (node (lf 8929043885775664726162) (lf 123709622509769) (lf 3375377) (lf 119859250413626)) (node (lf 96718788228421268019740704) (lf 106390194929471084095537184) (lf 3391835) (lf 133055269191766))) (node (node (lf 1253401) (lf 7315497035) (lf 8855504637150434525356) (lf 16912613392)) (node (lf 102816082649227) (lf 8043744303020015894674) (lf 9298276040562678857908) (lf 15704342563)) (node (lf 1515577) (lf 9150593986187843141784) (lf 3440943) (lf 12885729344)) (node (lf 11953940565911115726914) (lf 8634112179769926238370) (lf 3457383) (lf 133055940280416)))) (node (node (node (node (lf 1188989885655097350) (lf 131957099724906) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 118211393167559) (lf 15638257891) (lf 3359091)) (node (lf 352291) (lf 1695947) (lf 13577380161132188991536) (lf 136349643374616)) (node (lf 62126769446959) (lf 1761367) (lf 139104597410012) (lf 15369355310)) (node (lf 136901614182553) (lf 139103322218715) (lf 3547567) (lf 15704342595))) (node (node (lf 113261375783050) (lf 14564270279) (lf 136905372803273) (lf 3416479)) (node (lf 1876149) (lf 132506252353743) (lf 63228563054643) (lf 15704752234)) (node (lf 32439284424723) (lf 66526426882121) (lf 3187075) (lf 15369420854)) (node (lf 2588736) (lf 6510338139) (lf 3490127) (lf 128656685744206))) (node (node (lf 99516339626131) (lf 129207314784459) (lf 15906726059) (lf 13087408144)) (node (lf 12416589993) (lf 50033618214931) (lf 1675403390463279188) (lf 13825064995)) (node (lf 12416622741) (lf 119311441666201) (lf 3178789) (lf 126456320278586)) (node (lf 12953518256) (lf 123709823844560) (lf 3244381) (lf 15369715802))) (node (node (lf 14564139161) (lf 14027432139) (lf 1974479) (lf 95667712540696)) (node (lf 8633859947400709554314) (lf 1744981) (lf 66528306077753) (lf 16241279011)) (node (lf 66524816023577) (lf 6241869907) (lf 3359031) (lf 131954281152576)) (node (lf 1679561) (lf 860261) (lf 3309929) (lf 15436914790)))) (node (node (node (node (lf 109962438312073) (lf 133057014022256) (lf 109962438312073) (lf 109962438312073)) (lf 1035941177416278210) (lf 1044962122311188646) (lf 3506547)) (node (lf 1400995) (lf 44535523155985) (lf 16175177937) (lf 11678220334)) (node (lf 132503030849709) (lf 1540282755513507910) (lf 139104597410012) (lf 133052584837166)) (node (lf 1531963) (lf 139103053766861) (lf 3260741) (lf 16241279043))) (node (node (lf 14027202705) (lf 15638143177) (lf 9150634525732254580904) (lf 3441023)) (node (lf 56628540203047) (lf 132505178579089) (lf 1666395090623021106) (lf 2064540)) (node (lf 102816619602099) (lf 53332287332377) (lf 3350935) (lf 133053121708086)) (node (lf 4228341815) (lf 6376087631) (lf 3359063) (lf 16913121358))) (node (node (lf 1499289) (lf 129206509461643) (lf 1639370194860933196) (lf 123154966773776)) (node (lf 8560118009301034123400) (lf 120410953392339) (lf 136905641320629) (lf 14630469667)) (node (lf 11437260579666835947558) (lf 136903762026649) (lf 3309861) (lf 136351925076026)) (node (lf 614467) (lf 15101264080) (lf 3473761) (lf 133055537627226))) (node (node (lf 14765236372) (lf 15906513101) (lf 1925295) (lf 10201096216)) (node (lf 15906250925) (lf 7852466261) (lf 13872528070710125199416) (lf 2064419)) (node (lf 106115288719529) (lf 120960977617098) (lf 3506487) (lf 13825065027)) (node (lf 1876173) (lf 1908965) (lf 3457387) (lf 16108003440))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c4a415c2e5064d 0x117a416c65f0232 0x46c383482f87f2 0x45c32a48318232) (w 0xa22418c8310c9e 0x103a419c2a50776 0x104241ac1dd03c6 0x80a41bc0950136)) (q (w 0x20c424d48398476 0x20f6317856e9077 0x20fe3f484230fe1 0x1a4a420c3450d1d) (w 0x210e41087ed068a 0x1fa22cac5470b29 0x18b2420c8131082 0x163e2c788458c5e))) (q (q (w 0x1836316862f0c19 0x46c0e748478936 0x212e1ab82029093 0x1c0a2b5c63b0ad5) (w 0x1772426c1bd0376 0x18b61e9862d0c5e 0x108c27e484f8a02 0x152431c852690a3)) (q (w 0x215631d862a90a7 0x18e242bc63b0bb5 0x149c2ed88598c76 0x199242ec3d310b7) (w 0x157a42fc80f0562 0x7bc05285a10bb2 0x17ba431c38d10c3 0x219e20a88658a86)))) (q (q (q (w 0x149c42cc8590c55 0x21542bb486990a2 0x21ae13b883890ab 0x18e4436c63b0c15) (w 0x21c6293849b10df 0x2122afc55f0149 0x9741c2487380aa 0x21de314860490eb)) (q (w 0x21e6052845f0ab6 0x7bc22f88770b39 0x15462f1855088bf 0x156c29c85850369) (w 0x2fc08241b5814a 0x161607081ae8a73 0x73a43bc1470355 0x190c293487b822e))) (q (q (w 0xac404483d290fb 0x22060e0870690ff 0x220e0dc81bb0e49 0x22161db83b90f81) (w 0x22143e183bd0fa9 0x20ee211883a910b 0x1c12443c0e3020d 0x126a444c1bd0372)) (q (w 0x73c1e984fb89f6 0x222e2c685db0c16 0x532446c15909dd 0x3f428c488f82a6) (w 0x224e1cb877c9123 0x21aa44ac76b0eda 0xe0c1ed83dd0606 0xd642884897870a))))) (q (q (q (q (w 0x226e0c580b89133 0xf7a44ec36307bd 0x184387489f856e 0x17c030872e9143) (w 0x18401a87aa9147 0x1e1436e800c914b 0x1cb2454c02f114f 0x22b638188ab806a)) (q (w 0x1b1c457c02f0019 0x1c8a458c7030e56 0x22ce38087a9115e 0x164c45ac5e30bc1) (w 0x16d630885b4916f 0x144a45cc1a702c9 0x4bc0eb451386ca 0x22f616083de9177))) (q (q (w 0x15cc2dbc5e30b6d 0x23062a0857a917f 0x1d422e6c63b0b99 0x1daa461c7450a66) (w 0x32462c7d50a66 0x1f4a370c7870dc2 0x32463c7e3077a 0x32464c7010f52)) (q (w 0x32465c7650d9e 0x32466c6e50f16 0x80a467c7490d96 0xe9c1d188d1856a) (w 0x2342469c3db07be 0x18fc29348d1872a 0x235615983dc8c7f 0xd8c1ae8203074e)))) (q (q (q (w 0xe8c10148d791a6 0x3fc0ea48d9874e 0x226a46ec51d11b7 0x94c1c2489b8322) (w 0x212a470c39f11bf 0xf043e0434d869a 0xe5c44b484b877e 0x23962a1857091c7)) (q (w 0x1462473c5910212 0x23ae20088e98806 0x23b646680310f5d 0x1eac477c0310019) (w 0x23b41dc87850dba 0xeec1e087c291e3 0x1da2478c8f111e7 0x80a47ac76d0772))) (q (q (w 0x1dc43b388f78566 0x1cbc1de873091f3 0x1f1c1de87d691f7 0x23fe374800c91fb) (w 0x7a41bf49018406 0x18ec2bb490383ce 0x241e0b189058b1a 0x145a484c5450afd)) (q (w 0x21ac485c4010806 0x24361cb83dd06fe 0x16fa2e1c62f0b85 0x151c30a45bf8c76) (w 0x1b1c00646158936 0x1844320490f8e56 0x15c629385711223 0x151c2ba49138212)))))) (q (q (q (q (q (w 0x16ca48ac1090a8f 0x4740ea49178b86 0x1cbc0b987d09233 0xe7c101491b8ed2) (w 0x1cbc1998740923b 0x16fc2ed491f8e66 0x1db40b987f09243 0x17841e849238e66)) (q (w 0x47405c45458a8a 0x202c3808723124b 0x24a64858896924f 0x226c0e1811d0e09) (w 0x1b2e36587550e4a 0x249e49381210e45 0x1b763e386dd0171 0x6aa495c59903dd))) (q (q (w 0x226a496c09f0142 0x2e244dc92d11d6 0x226c380c80b0e02 0x158244dc18b0322) (w 0x6ba29fc0a50a7e 0x136c28740e981d2 0x249609089248ac3 0x32496c56b0bb5)) (q (w 0x24be39586c700ba 0x24c63b380311195 0x1322499c1c30e0d 0x19c457493589b6) (w 0x24de1cb8382915f 0x176c49cc63b0b5d 0x173e31b85ce9277 0xaec1eb493d8b82)))) (q (q (q (w 0x139421b88d90406 0x104a49fc50f0a22 0x14b43e849418bda 0x251626d850a9287) (w 0x251e29485310ef5 0x252646c82bb07b9 0x1dc43be87770406 0x15044a0494b8eca)) (q (w 0x14a429787f09283 0x1db4295877a929b 0x14cc29687f0929f 0x14ac3a0494f929e) (w 0x24940ea49518e66 0x1b9637287e70e26 0x42441ec83d0af5 0x254e09481d4924b))) (q (q (w 0x16ca4aac18103a5 0xb543ec49578c5e 0x104a4adc81112b3 0x3bc0d7495d8846) (w 0x1b0c385800c92bf 0x1e0436c800c92c3 0x258e1f287ea8db3 0x25963f4852b1025)) (q (w 0x259e1fe8403098d 0x190a067c09d019d 0x14ac41046438bc6 0x14324a6c94d0fda) (w 0x183a4b4c3ff0806 0xccc390496b8a86 0x9fc238496d8e1e 0x35c0ea496f8802))))) (q (q (q (q (w 0x183428149718336 0x2b4059819a8c1b 0x25d608a81ce92e7 0x148408a88e7039d) (w 0xb341c448e78a4a 0x25e6317861a92ef 0x6b230bc63b0c2d 0x2fc3ec463b828a)) (q (w 0x2fc473497b8e62 0x186431b857891cf 0x25fe09a81aa92fb 0x26060f381e90711) (w 0x324c1c62b0a05 0x54c0d6498580ce 0x42c41e815e930f 0x2626292813901c6))) (q (q (w 0x1f524c5c1350359 0x14d24c6c7af077e 0x42ab898f8c66 0xd142804991814a) (w 0x265631b86189327 0x42a4bec97d02c1 0x5cc3ba499781c6 0x14d400049999036)) (q (w 0x215428145358a6e 0x18dc2b6453782c6 0x266e02781ac90ab 0x26760b881730d2d) (w 0x267e3af80e30e41 0x268638181730e0d 0x268e3f783bb0f75 0x269639983bb0e59)))) (q (q (q (w 0x26341db83bb0f59 0x269e05f810a931b 0x6b24c9c1751325 0x2fc20a49a980a6) (w 0x28c1fe83f09357 0x26b62a1857c87e3 0x26be3d783b90f55 0x126a4d8c173039d)) (q (w 0x140a4d9c2b10232 0x134c28c49b58846 0x16be43685ae936f 0x145a436c5430b21) (w 0x21b430749b989a6 0x21b6269851a8c1f 0x26ee3b281730f49 0x24724dec139097d))) (q (q (w 0x26fe1bf891d8736 0x269a479c8f3135d 0x1441c449a78a4a 0x270618684ea935f) (w 0x146a4e1c3a10705 0x215430c49c582aa 0x271e22d89b88c33 0x18442ff49c98972)) (q (w 0x26b64d685ee9397 0x14624e6c0e3089d 0x18dc2fd49cf88b6 0x1b624e8c5790c6f) (w 0x146a4e9c8cd0776 0x5fc0e849d5860e 0x12ae255846e93af 0x17f24ecc45b0a39))))))) (q (q (q (q (q (q (w 0x12e4225861b0c5e 0x17ee42a85fa8c37 0x1cac36388ef1349 0x215605f815e8d8f) (w 0x1ed2477c3110a39 0x16ea4d2c7e90776 0x276e2cc85bb8c66 0x23422d4c6330b51)) (q (w 0xf6c1ef88d18726 0x277e15b83d693bb 0x1024f0c03512c1 0x148442449e38482) (w 0x139428d48498a4a 0x1c7408a866893cb 0x27a6081811713cf 0x26d24f3c83113cd))) (q (q (w 0x3840d949b58a42 0x27b62df860a93d7 0x1dea4f7c4ef0991 0xb941c449f182ea) (w 0x18be31785ec93e7 0x1d9c3b282b511f1 0x27d61ca820291f3 0xe0a4fbc3950709)) (q (w 0x111424b49f984f2 0x80a222c1050822 0x80a4fdc30d0482 0x80a4fec349069e) (w 0x6bc3a249ff86c2 0x280e44a83829403 0x13b2502c0e30e89 0x281e285851102b2)))) (q (q (q (w 0x18c2504c39313e9 0x6b43a24631922a 0x283619d85009417 0x1b3c3b280311309) (w 0x283e3b683bb0ece 0x28463b983e50ee9 0xe0a449c893141d 0x35c0cc4a0f85ca)) (q (w 0x27264e4844a9427 0x224c50ac0230709 0x1b3e3678765130a 0x104c449c9ad02c5) (w 0x2866269850a942f 0x5bc50dc4210a21 0x15bc2f78444943b 0x15242a085430c16))) (q (q (w 0x58c2bb857b0afa 0x149429081750846 0x54c0cc4445817e 0x19c1df89308a87) (w 0x10f22a4c6cf0ed6 0x15de285850f01b6 0x1112367c0d90a21 0x9841c44a1f8232)) (q (w 0x288e4e5844e9443 0xef43b583b91405 0x225a501c5490ed2 0xdf43b288f50ee2) (w 0x1da41de876b1406 0x22541c248f58a92 0xef41dc88f50ed6 0x7522a4c5490ed2))))) (q (q (q (q (w 0xad447b48958266 0x23de46d896e91eb 0x1e924b7c0bf0f29 0xd443958681143e) (w 0x1e543cc806b00c2 0x794240847d064e 0x2fc31889b49407 0x18542ba46318a4a)) (q (w 0x11dc501879c8aeb 0xb432b848512c2 0x2c3c383bd0f0a 0xef44534615800e) (w 0x19d400649b58dc2 0x44c0eb46758d02 0x1bc40cd84451407 0x29c05586ed0dea))) (q (q (w 0x7a430a4a2589e2 0x289e18283268c2b 0xf6c514c29311ea 0x289437e835107be) (w 0x243c30a800d0dd2 0x11dc23e89610cea 0xefc36c8481090a 0x19c030806b0dc2)) (q (w 0xa4e1498326944b 0xefc3eb4a2b87be 0x2cc44a4a2d8f66 0xefc3564895815e) (w 0x16403f8a2f8d52 0xaf415d88af112a 0x14033806107aa 0xd240188a2d0406)))) (q (q (q (w 0x22be1a78a25000e 0x7bc000898f0b31 0xf741d48a2e8b33 0xd241a78203115e) (w 0x28940188a2d000e 0x11d401382ca915f 0x8d413e821f131f 0x22bc1ef83db064e)) (q (w 0x22be5128031000e 0x28be241847f07dd 0x2f4518c1371321 0x15ec0b181611467) (w 0x38c083856f0a82 0x35c05c4a358a4a 0x7540e9897302b2 0x28e602c807c946f))) (q (q (w 0x142c26d84df076a 0x1ef41df87e09477 0x54c51784c8947b 0x35c4b9819b0266) (w 0x28ec51b81d503a6 0x80c161823d0582 0xf6c182827d05e6 0x28b4457832307be)) (q (w 0x289400280070062 0x22be035806100ce 0x1b62053c0a70019 0x66a512c6e1077e) (w 0x28de0ea81d301ae 0x225451dc2c10405 0xbc0138a37016e 0x100c5034a3f9192)))))) (q (q (q (q (q (w 0x8f41014a418a16 0xe5451f8a4107fe 0xc8c1ef83db072e 0xb7c173806b00c2) (w 0x28fe45781e905ca 0x8d410f898f1201 0xf7c1938a2b00ce 0x26124c7c3950726)) (q (w 0x27f437483890046 0xe643538395131e 0x28fc1c188af147e 0xefc39648af915e) (w 0xefc343498f8e62 0x9f41ed4a3f8d06 0x7f41b68a4387be 0xef43d54a4583ee))) (q (q (w 0x26d2425c84b0f5a 0x291e457884b0062 0x10440b784210a19 0x15ec2f684ed02c6) (w 0x15bc1b0854111b2 0xf9408487e109db 0x19743ef8119143e 0xb434384d1112a)) (q (w 0x2fc028805d009e 0x1c443ee87db0fb2 0x241f784770a4a 0x23ec47e847d0c2a) (w 0x1214523848100ca 0xf7418588af1096 0x13b43e8454187be 0x46450f83e50212)))) (q (q (q (w 0x134444a865b0f9e 0x174027802d0d0a 0x241f7852500a2 0xf7418588fd0c2a) (w 0x1f3423e87cb07be 0x1c3c3e480bf08ee 0x19447d8541077a 0x212c2428a470902)) (q (w 0x22bc4258295115e 0xfe01f81d489db 0x15063e383c10f65 0x1ef42bdc1750c61) (w 0x1ee4386872d0f6a 0x15ec3e846318d06 0x1f243e6872f0d0a 0x44c31883c10e1e))) (q (q (w 0x80c1b082410082 0xfc1ef83290a82 0x11ec23f8473006e 0x9e414b839304ca) (w 0x19402e83890706 0x22bc001800b00a2 0xf04453403f89da 0xf043df457b8db2)) (q (w 0x150444b83970c63 0x287e45781f109da 0x1f4a523c18303a5 0x13b444b8397143e) (w 0x287e0f888af0a82 0x29261ee823b07b5 0x80c525c30d0a2d 0x225a526c2bb093e))))) (q (q (q (q (w 0x22bc2a084ed1206 0x1e141e08780949f 0xe4c1ca820314a3 0x22bc2a08a1f149e) (w 0xd844f74a1f89da 0x240405080a30dd2 0xbc41cb8395001a 0xf741ef81e90606)) (q (w 0xa5401888950712 0x121423b802d052e 0xfc27688af143e 0x196408a870c807f) (w 0x1852276c9e708ee 0x18560f381e90712 0x1ba63e483bd0fb1 0x22be38783bd0e21))) (q (q (w 0x240634283bd0d0d 0x27be3e683bd0fb9 0x80a1f7c3fd07dd 0x1faa00cc0b10032) (w 0x1b250fc7b70776 0xe244f98a4f80a2 0x2956299877c94a7 0xf4a10ec2370439)) (q (w 0x178c30942378562 0x295e0a381ac8c27 0x131a52cc3970e45 0x3cc0d74a5b8622) (w 0x297e1cb851a94bb 0x36e28580db0a1d 0x24160b08905039d 0xe22530c51b0e45)))) (q (q (q (w 0x51c26849f993f2 0x299615e83dc94c7 0x216629388590a01 0x18f242dc85b079d) (w 0x299e293837b0b9e 0x13aa534c2470b31 0x12fa262c155098a 0xf2a535c451034e)) (q (w 0x29b6152828b1276 0x29be18f892107a5 0x29c616b82cf0b31 0x29ce1b1835d0405) (w 0x28ea4ffc35b13fd 0x18442e84a3b8576 0x18b428145ff8bfe 0x102308c423068a))) (q (q (w 0x178c30f401f803e 0x1782316c5d30972 0x51c26445e18c26 0x109415684948c27) (w 0x29de270872294eb 0x29e61e9893b0511 0x1c12484c9090b8d 0x6cc3824a7b835a)) (q (w 0x29fe152849494fb 0xf4a540c0f310ed 0xd141e74a838542 0x2a1e06880ce950b) (w 0x190e29386430b8d 0x7ba31ec63d0a4d 0x24442f745a38b46 0x1c74211840f0a4e)))))))) (q (q (q (q (q (q (q (w 0x244603186768bdf 0x18e631c88570795 0x131a2e3c5e30b8d 0x1c8a42bca7708a6) (w 0x236428d4a898746 0x2a3614c82889517 0x19142c0c5970b01 0x5d4547c52702c2)) (q (w 0x2a2e54587229523 0x2a2a549c08b10b5 0xc9a545c70b0e2e 0xa9424c4a95843e) (w 0x2a661a88576952f 0x5b254dc35107ad 0x11943914a9d819e 0x1c2c42b8203153f))) (q (q (w 0x21bc29348578e2e 0xc1c1828a6090df 0x1c2c38b8a9f0406 0x1764312485790ae) (w 0x29860f784d70b42 0xc7254fc423081d 0x7ba550c5dd0b86 0x10c4285459d8b3a)) (q (w 0x2a96183850a9547 0x1462553c5190e45 0x136c28b4aa989b6 0x1c2c36189849557) (w 0x26161d7869e8d87 0x2ab612b839506fd 0x248618f89210795 0x2abe193806306e1)))) (q (q (q (w 0x13ba2d0c5a103dd 0x2ac626384d102aa 0x1c8c4c2c9850a39 0x215c38b870b0406) (w 0x2ad6217840e9567 0x7ba31cc6390a4d 0x178c2e949db93b6 0x178e42b8aa68ba7)) (q (w 0x1c6242bc8690e39 0x215c38c45ef8bde 0x29de53b8ab290af 0x178a559c1bf0e09) (w 0x5dc48845e394ee 0x17b2488c7071342 0xe8c28b45ed92ae 0xf7418583de92af))) (q (q (w 0x29de46c85169343 0x20ca55bc20d0511 0x86c1934ab9841a 0x2aee0b881ce8437) (w 0x27da55ec11303a9 0x60c287425784ae 0xfc60f583f0957f 0x5421f7c0a307dd)) (q (w 0x27406641518142 0xbbe0f482ee819b 0xfca275c40309d5 0x2840a743f38146) (w 0xbce0f482f2829f 0x3da07ac09f01e9 0x79c13140f7813e 0xbb60f482ec84c7))))) (q (q (q (q (w 0xbd2178c1e905e1 0x79410f42f583d2 0x13a620184e8843f 0x22320a6c0a10299) (w 0x100c277488d8806 0x3e604f80f889df 0x11ba133c1e704cd 0x79c132446f8802)) (q (w 0x21ae0f3886a84cb 0x11c221ec3ff0879 0xffc21f44718802 0x223e050888e887f) (w 0x27824f3c1c513cd 0x100c4fd49e18062 0x270620189c093f7 0x872517c0a3145d))) (q (q (w 0x100c262421d83ca 0x21462948850898b 0x135a215c3f70855 0x77c12844d787f6) (w 0x93e0ef824e84a3 0x10b2073c09701cd 0xfdc217442d87ee 0x13661fd84d8885f)) (q (w 0x1182062c0950189 0x78416d446187f2 0xb760f082dc85b7 0x31a072c09701c9) (w 0x77410a40c7812a 0x84e0ee8212842b 0xf9a1f4c09b07d1 0x26c1f543e78136)))) (q (q (q (w 0x264e295899287d7 0x13b2255c4010955 0x14bc43f44ed838a 0x1b2e0c086ca90ff) (w 0x29b211bc52f046d 0x25c4c84a6d8a5e 0x29be1dc8a6e9583 0x2932534c1df14d1)) (q (w 0xeec53c4a4d87aa 0x29c60f08a7094f3 0x24fa490c3b91241 0x14ac308493f92d2) (w 0x222e296888a8c23 0x229dc53b0001 0x152c00940018a7a 0x14f62ab80a48027))) (q (q (w 0x2922a5c5590149 0x157405245578ab6 0x15662cd81ee814b 0x149a0f7c59f03dd) (w 0x1904293455b8c8a 0x4e2cb80128a4f 0x158a2aec6330bcd 0x18cc2b345638c66)) (q (w 0x152e31a854a8acf 0x17d22acc6350ab1 0x18a42ab45978c52 0x166e314859c8aaf) (w 0x7ba052c6090149 0x17642a641ef8c12 0x15562ec85548a9b 0x14ea2cec5d90b59)))))) (q (q (q (q (q (w 0x17642d0453b8bb2 0x160e2c585828b3f 0x32000c58b0001 0x2ac006409d813a) (w 0x28e051800c8157 0x32049c0930019 0x284006409f813e 0x2a6054800c8143)) (q (w 0x322c5c6d30019 0x1bb400645a18dce 0x176637c800c8b5b 0x322f3c6f50019) (w 0x1bf400645f58d3a 0x18a6378800c8c13 0x2e2006c64d0019 0x2405c4005800a))) (q (q (w 0x2e636a80b88013 0xf9a1f4c1e307d1 0x78c1f543e783c6 0xfa61fa83e887d7) (w 0xfaa1f3c3f507cd 0x1e4447f43eb87ea 0x18d60f583ee8c67 0x28ba1f9c3fd07e5)) (q (w 0xc1c262464187fa 0x28e0f580a2898b 0x162a049c6d10125 0x1e3c2d0458b83b6) (w 0x2e63c880b88b43 0x16b2255c27f0955 0x1e842ec45ad8f2a 0x179e3ce85e68bb3)))) (q (q (q (w 0x18222fac6a70be9 0x1e6431446098f4a 0x3632b800c8c53 0x20ea322c3bb14d9) (w 0xb04526464d8a52 0xcdc196859e8d3b 0xcde1268ab6865b 0x1c0a369c5cf0b61)) (q (w 0x1b560df87070306 0x1322373c167111d 0x1405046ed80a6 0x131c37682ee8de3) (w 0x1bd6234851c8ddb 0x742213c42710c1 0x2a1c0b646f98a0e 0x1e46429858c8dfb))) (q (q (w 0xc7241dc4770e19 0x1bd247fc87d0b8e 0x9dc1c24a2f874e 0x1c5c5448202949b) (w 0x138428d4a6d8e16 0x80c39188d9150f 0xa3a544c70b0e2e 0xc1452d4ab7922e)) (q (w 0x132418384d094b7 0x14d403d80e49587 0x9d42cf892b0ad2 0x11441bd820f040e) (w 0x272c2e982890896 0x1c54293887d0b6a 0x15a612686c10e12 0x2b1610782070b31))))) (q (q (q (q (w 0x17aa563c05105dd 0xea45324ac98002 0x2b363c881ce9597 0x163e0e7858f0a05) (w 0x25822dec0010b79 0x1472567c0050012 0xe9c1ee8ad184fe 0x16dc1454a899512)) (q (w 0x1c8a569c87d049a 0x136c28d4a899512 0x2b5e1d383dc95ab 0xe0a56cc27b0a39) (w 0x9dc1bf4adb859a 0x9de1ca8a9b05ca 0xe0a56ec4810e19 0x25e42d94adf85c6))) (q (q (w 0x5bc0e94ae18972 0xdec2e985f095c7 0x2b96126820d081e 0x1c5c0c68193159d) (w 0x1c1444486d495cf 0xc5618a80808dab 0x1c8c574c51b0d3e 0x29b438587170406)) (q (w 0x2bae032896094db 0x29a2576c087039d 0x12e2577c20f040e 0x167c2fb4af189a6) (w 0x2ba657482028bef 0x2bce2a585f30855 0xc6c22589cb0b89 0xb54126820d07ca)))) (q (q (q (w 0x2bde12d838495eb 0xe1257cc3030705 0x44c24d4afb848a 0x140c0b784f703ae) (w 0x18ac27e860b0c56 0x2a962518aa495fb 0x139428b4aff8706 0x73c307849a9603)) (q (w 0x18b6316837a8c1f 0x29c2581c38b0a35 0x9342b48833041e 0x16dc15286c10e2a) (w 0x11ec38d456990fa 0x15a61f48569160b 0x2c1e1c580830d3d 0x1c4438e824d0c8a))) (q (q (w 0x2c2e2f1871a9613 0x2c26386871f1612 0x21f445a8b030795 0x1472586c71d054a) (w 0x2c462348b0f8716 0x1c64589c20d051d 0x16dc388824d08ea 0x178c386871b10fa)) (q (w 0x112a2f1c70f0e3e 0x1c5c5674b1588c2 0x2c445438202959f 0x2c4638b870b0716) (w 0x261258bc4690a31 0x276c16e498588d2 0xf2c02382a10536 0x18042e988b506f6))))))) (q (q (q (q (q (q (w 0xf8c28c845b0896 0xbdc27082e1098e 0x93458889850406 0x1c2438a87170e16) (w 0x1c7c58583170e3e 0x1c443868b090bc6 0xb5447f42dd8e46 0x26161268a668bc7)) (q (w 0xc6c1bd82870795 0x21f42e185cf116a 0xa2a4edc63f0c7a 0x16dc1bc8a67854a) (w 0x11a45744b0990fa 0xe2c587870b0e2e 0x1c343898b090e3a 0x18e6152863895d3))) (q (q (w 0xf94259842b09f9 0x181458a863f108a 0xb4c2ac859b0be6 0x18f431b824d130a) (w 0x10ac239871a8857 0x22d41e582a10536 0x10ae384871510fa 0x2ba439086390e3a)) (q (w 0x12ce391870d0e26 0x1c6c12683e50895 0xb722f9c45b08c6 0xb7638887130966) (w 0x80a259c24d0515 0x1474574c3ad075e 0x2c2638b870b0d3e 0xd14585c0610ced)))) (q (q (q (w 0x2c5658487229623 0x1c84588cb1112d9 0xb7638982dd1633 0x10aa58dc53f0c0d) (w 0xc2c525442b8912 0x2c76185851a9497 0x19da58fc3c50515 0xa1416e4b218116)) (q (w 0xc9a591c3730786 0x2c9e1028b25859a 0x18e2594c83306f6 0x218a588c7211622) (w 0x2c8c1108b11071e 0x218e36087090e2a 0x2c8e193805105e5 0x10aa595c4730e39))) (q (q (w 0x218c38e87211632 0x2cb609881d48857 0x22c04487070c9e 0x2cc60458b0a965f) (w 0x17cc599c4750e31 0x18dc391851d0e46 0x1c74215838b0c7a 0x130428c442b90c6)) (q (w 0x216c5978b0a8be7 0x218e588871d1632 0x14d4585c20f063d 0xf2c150829b1256) (w 0x18fc43e85c3116a 0x1c3c4ed82d7059e 0x1b04384871510c6 0x93458242d79632))))) (q (q (q (q (w 0x108c38c8b1f10c7 0x149c2db896b092a 0x276e22d83c510fa 0x1c742318ad30e35) (w 0x14741e2872313b6 0xb5c39087230716 0x2b4e1c5808293b7 0xa9438c88630515)) (q (w 0x135c42848638e3a 0x8840f7862310c6 0x21f442285b705ba 0x1c2438a871d0c7e) (w 0xdcc1e18721050a 0x10ac16b838d071e 0xb8426342dd93b6 0x218e23a82dc85c3))) (q (q (w 0x13f2170c4e105c1 0x135c42c4b0589ae 0x244409881d89623 0xa9c3278b1102de) (w 0x188c58284070512 0xb84101822103de 0x1c6c1f7824d0896 0x1c2c22d846308d2)) (q (w 0x1c7c38487150e2e 0x2114391838d071e 0x16dc31e86370c7e 0x218c28e871910fa) (w 0x1c8c1c5872105ba 0x7664ed842b05ae 0xb7618d83751065 0x167c2f485690e31)))) (q (q (q (w 0x81c10687090e2a 0x21f42e185b705ba 0xb761c6838f0c7e 0x1c3c16e8b330e39) (w 0x10ac16b89db03b2 0x170c1bb831a85bb 0x1c3c16e820d0c7e 0x7664ed82d703b2)) (q (w 0xa2216bc4e30991 0xe4216ec27104da 0x25821c8c59b0bae 0xe0c1c2802300a2) (w 0x15a616684c68857 0xb6a2cdc20d063d 0xb6e25d84b90092 0x117a128c2510511))) (q (q (w 0x108c24a845f84ea 0x9d4136844a8baf 0x165e2cb860490c7 0x1c8c488c3a10d3d) (w 0x2c4629f85f893b7 0xc9a58cc4630a31 0x1242de4b1f8432 0x30c25c84bb05b6)) (q (w 0x1c0c207841509ea 0x1c241938063040a 0xcf419983290d82 0x20a024c3450cee) (w 0x1c4434f85bd8742 0xe0a0ecc72303b2 0x9841c24b338716 0x2cde48e851c966b)))))) (q (q (q (q (q (w 0xf3a59cc13f0359 0x50c2644aa19542 0x16340e7414389c6 0x2cf651d83dc9677) (w 0xc6a59fc20d0635 0xd241ed4b41859a 0x8d45914b43967a 0x8645914b4583f2)) (q (w 0xb3425e4b4783f2 0xf745688a6c9693 0x83c5344b4b9492 0x2d3e1d5869e969b) (w 0x76438987231696 0x2d2e13d838483b3 0xc5a8c2650709 0x16a5a9c38305e2))) (q (q (w 0x216202dc0790096 0x276424a407990da 0x2d5e29f862696ab 0x19dc01380890c9d) (w 0x1b0e38788a10d86 0x94612885a91255 0xa942a2c54510f9 0x22861528b2a8b53)) (q (w 0x10b2595c19503a5 0x9144e44b598bee 0x27261c18385059a 0x27225adc22f10c1) (w 0x18fc31e89790c6e 0x10ac3884b5d87ca 0x2d7e194850e8857 0x276c2154b6182de)))) (q (q (q (w 0xd2c101442b8e22 0xd7c10149db86aa 0x6540eb4b6386ce 0x2d9e1888a0696cb) (w 0x20e6185827d1071 0x2da60fc8437140d 0x14725b5c86d0971 0x11941014b6d88ce)) (q (w 0x6542884b6f8a3a 0x2dce236851c96e3 0x107c06981690199 0x34e57d8832819b) (w 0x5a6273817d0a19 0x6ba5bac4e70a35 0x11ec1f8445788ae 0x7e411e8a0696ef))) (q (q (w 0x14f42b380e4940f 0x18fc4bc84b881cb 0x1c8c1cb83da96f3 0x2df60be850e96f7) (w 0x14425bfc4650a39 0x2e0e21a8b81830e 0x1c5422d8a7510c1 0x11cc38e86c10e12)) (q (w 0xe2c1c7838d0a3a 0x214c30587230e26 0x2e1623d87190856 0x171c16a820d0641) (w 0x2e1e38f842b10fa 0x2c8638381971641 0x14442738ae7159e 0x119c24a84210a16))))) (q (q (q (q (w 0x10ec5844b8988b6 0x2b9c590443b83b2 0xf44567843b0a22 0x139c42985db054a) (w 0x8e4591443b83b2 0x3ec22c4b21887a 0x1c1c41981d5048a 0x10ec5918b31040a)) (q (w 0x2e2443e85b709ca 0x1c7415285db07a2 0x1c3c1b983f108e6 0x214c3058b85170e) (w 0x1c8c23d87190856 0x2c8221dc1d90e26 0x142c06d857703f2 0x2e1c38784730876))) (q (q (w 0x76438b847b0e32 0x29b221dc42b06e6 0x2dfa590c1f903fa 0x1c5c3858a6d11b2) (w 0x2e1e1228458970b 0x83443e85c70641 0x10ac16a847b0e32 0x2d3c54d4b898e3e)) (q (w 0x10ac1b98b85168a 0x1c8c0ec8b890e1e 0x299c38e443b8876 0x1c4c12681d90862) (w 0x10ec38d887d0b6e 0x116c5874b858856 0x26125c5c44b1713 0x8343878b8b164a)))) (q (q (q (w 0x1c641f2840f040a 0x18f43178637170a 0x1c6c126871f0c7e 0x1084391842b0876) (w 0x12541138b58964b 0x11d438e82a51066 0x13c4384871508b6 0xe3c5878b59880a)) (q (w 0xf945c54b85871a 0x16dc31b8b850e32 0x214c43e863d0c16 0x10ec38d824d0e3e) (w 0x76439187130856 0x9a45ac8b08970b 0xb4c3878b470406 0x261430585b705aa))) (q (q (w 0xdcc38b885310fa 0x1c6c126870b0e3e 0x2e14389842b0876 0x764592850b09ca) (w 0x69c53e4b598e46 0x142c26984bb026a 0x25e431b845101c2 0x1c641f2863f0c7a)) (q (w 0x1c7c0ec8b2516b2 0x10ac21d871b049a 0x834591870e94fb 0x2dd45674b25840a) (w 0x29b40ec8b1508da 0x1c2c38b872311b2 0x76421a843314fa 0x4d40d18a7a88db))))))))) (q (q (q (q (q (q (q (q (w 0x142c26982d5097a 0x11b438f863f12f2 0x2a6a0d1c1d90856 0x33446c8205151a) (w 0x16dc0d1870f168e 0xfcc1b9871710fa 0x10ec38d824d0e16 0x11b428887230856)) (q (w 0x11820d1c1d914fa 0x9cc2468ab50b2e 0xa24207844b0456 0x18f42db862f0c6e) (w 0xf94592887d0c7e 0x29f459081a30e32 0x1c5421d871b049a 0x10ac1b981d909e2))) (q (q (w 0xb5418e41a38e3e 0x68c194870f0877 0x1c7c215887d0b8e 0x1c1c28481d288db) (w 0xa941e9808b161a 0xd6433b84750e3a 0xca442985db08da 0x1c4c0ec87230346)) (q (w 0x18e4597871c88db 0xb5459f4597879e 0x228458783ca94f7 0x176c389872308ca) (w 0x1c2c38b89db10a6 0x21f42e38a7b0e1e 0x10ac194846d0e32 0x29f60d181d90e3e)))) (q (q (q (w 0x214c2ed85970e25 0x29ec38783590cee 0x11b438c887d0b8e 0x68c38f842b0652) (w 0xf943918b8b03b2 0x18dc53e871b049a 0x10ac23687190c7a 0x190c53d446d8e3e)) (q (w 0x190e2f1870e8b2f 0xca42368a7d86a2 0x76438f842b0346 0x11b626f8b7c8347) (w 0x1462546c2eb09a1 0x2ad64ed8a9b88ca 0x12ba586c4670a31 0x17345944b0f8256))) (q (q (w 0x273c24a45cd9272 0xa0413d837e939f 0x2ca61cf8aaa962b 0x2c561728b1513b5) (w 0xfbc1068b41098d 0x1c2c55a4b2f8e32 0x1c8c0ec84db0e2e 0x2c0c4904ab58346)) (q (w 0x228423d8719041a 0xca43898ab50e1e 0x68c39181d909b6 0x18e458b871c9143) (w 0x76426d83290e26 0x136c58181a30e46 0x276c0d1872303b2 0x24860ec87170e16))))) (q (q (q (q (w 0x1c4c31c84750e39 0x76426d8b030652 0x1c3c59781a30e46 0x1c2c43e85c71242) (w 0x1c8c0ec84db0652 0x2ca2450c8a10346 0xc72490c9db162a 0x182c4e74ab5859a)) (q (w 0x1c4c1528853139f 0x228426d850b0842 0x2c560ec87230346 0x261258bc46b0a31) (w 0x1c2c38d83ef0ad2 0x142c58a871d0862 0x1c8c0d188a109b6 0x11a4555456983b2))) (q (q (w 0xb8e171891d0406 0x131c17185690e21 0x10c421b8b1907de 0x1c5c3858b150e3a) (w 0x228439184db0a16 0x136c58181d90346 0xb8e0ec81a30e46 0xf5a2b4c1471539)) (q (w 0x142c11e88a1969e 0x68c544836109b6 0x68e39182e303b2 0x10f20ecc1530355) (w 0xb432742e381b2 0x1c3258ac0891607 0x1b0a58cc1a308fa 0x2ca642d86c3862e)))) (q (q (q (w 0x190c1948b2f8e26 0x80a321c3290e3e 0xd9c1af891d11be 0x1c3458a885a967f) (w 0x146a58ac3290346 0x2c5433b4b41861a 0x1c2c3218711167e 0x1c4c0d1870d0e2e)) (q (w 0x13942bb46438e46 0x2cfe2128860962b 0x1c0a58ac1f91629 0x1c1c0c180010186) (w 0x1b0c1e88493039e 0x5bc16982d90b46 0x9a426985110972 0x80c2bb8421084a))) (q (q (w 0x81410b840f082a 0x1c741f28b151646 0x120423b871b0e32 0x176c317897908fa) (w 0x1c2c429863f0b1a 0x1b0438487150e2e 0x1c7c1b981a30e1a 0xc1c10142d38e46)) (q (w 0x1c4c32182d285b3 0xa6014896085a7 0x14d42108211081d 0x12fc26980450a16) (w 0x12e2022c3e50972 0x139410146c389b2 0x92c022892a96b3 0x11f4240871b0e32)))))) (q (q (q (q (q (w 0x174c317897906f6 0x21f431f83310656 0x1b0438487150bc6 0x1c7c16a81a30e1a) (w 0x1c4c32182d30e1e 0x92e2738518808b 0x80a169c3350639 0x68c56e45e393ca)) (q (w 0x279611e850a8c87 0x12fc381813b0001 0x84c16680630b4e 0x8141128011064e) (w 0x1b04384840f0822 0x2c0410140018e1e 0x1142154add923a 0x10ae2f08498808b))) (q (q (w 0x2c8c193830513a9 0xf942f782050e46 0x11dc194871f0e32 0x1c840d1870d1652) (w 0x12e427a800093ab 0xd140248677059a 0x27541b98b290652 0x25e431783e50346)) (q (w 0x1c7c39087190c7e 0x13544304001862e 0x215c15682ab0093 0x1b0438487150e3a) (w 0x44b683cb08ee 0x214c2ed81a30e1a 0x638f871b0e42 0x2360c5590b49)))) (q (q (q (w 0x1143898b190c86 0x11657187068003 0x216c3158b310a06 0x7e41d949d590a6) (w 0x2ca61d0851a9603 0x190c1f78ab5098d 0x136c38585db0b7e 0x14c0144b319632)) (q (w 0x190c1f784c70992 0x2cc41e582b10c9e 0x136c58c8b2f0e1e 0x1c3438587210e46) (w 0x1c7400087130346 0x131c2698856965f 0x1c6421189d49663 0x247450749d58e3a))) (q (q (w 0xb345984b7d842e 0x1c2c23e83ef11fe 0x275438781a30e1a 0x43898b2f0c86) (w 0xac4014864e91ff 0x68c3868853139e 0x132402984db0e3a 0x2c6432183ef098e)) (q (w 0x1c8c26d850b0842 0x4389870b0e42 0x2c22014c8ff0652 0x84a4e7c327042e) (w 0x110c2f784110022 0x16944e782cd06f6 0x125422d845d0ab2 0x1c6421187090e2a))))) (q (q (q (q (w 0x174c429860b0e3a 0x1c3431f862f10fa 0xac458145a58346 0x2c6438d83330b4a) (w 0x25b438e8341067a 0x68c386832909e2 0x2df441545a58c86 0x1c422f7c7170e16)) (q (w 0x25b439185ef0b4a 0x23fc194802909e2 0x438981a30e1a 0xa60978ace8003) (w 0x42d2c1a31075 0x52e0a581b28003 0x2e2a2f7c59f0c49 0x1c6c1f2871106f2))) (q (q (w 0x120438c863d0c6e 0x1c8c0d1870d1632 0x1fa38ac0010e3e 0x171c30f430f861e) (w 0x23fe26984bc9077 0x2d524e7c4a90a3d 0x2b6a4eac8530c16 0x2d7438d4b038716)) (q (w 0x1c8c000838b15ee 0x1c640d1870d0e2a 0x1fa321c71f0c86 0x215c390404d809a) (w 0x275238ac4d309b6 0x1c8c1c5871d0846 0x43898719078a 0x1c8c26d87150e42)))) (q (q (q (w 0x7f423743c58c86 0x11dc1e2851a8c87 0xe2c0d1870d0902 0x73a000c0010e46) (w 0x16341e985030926 0x18fc42988b5108a 0x3f40d743c590fa 0x8dc2f0849a8927)) (q (w 0xb5418d49d58562 0xdec49e83209613 0x27de4fb89fe9633 0x29f61948a7d0001) (w 0x2597c8d916dd 0x4d40b64a8b9516 0xb540ba84bf0e06 0xd3c1b1870f0cee))) (q (q (w 0x140c05d816f1516 0xf9421184d30822 0x215c3178979108a 0x120431f871b0e32) (w 0x1c7453e872108fa 0x1c7c00081a30e1a 0x147a42bc3290e22 0x11dc42b4a7d8a0a)) (q (w 0x23d445081a30e1a 0x1c5c0d1870d1642 0x215e00087230e16 0x12041f787150dd9) (w 0x1c2c194834f08fa 0x1c8c59081a30e1a 0x228400088571512 0x68c3868b2111ea))))))) (q (q (q (q (q (q (w 0x4391870b0e2e 0x1c560d1870d08ee 0x11bc05984eb14bd 0x23841cb89ff0a3a) (w 0x1c541cb8af707ae 0x1c5c59088f50e46 0x68c38680010e16 0x2ad41c145a58b4a)) (q (w 0x134c428862b0b7e 0x11dc38c871d0a36 0xd3c390870f0902 0xca42d28a8906c2) (w 0x1c8c38a839707ae 0x1c340008b2111ea 0x638b870b0346 0x14620d1c4e70a1d))) (q (q (w 0xa0428c45a58a0a 0x1c2c11f85050406 0x2d6238ac30b0e2e 0x147442bc51b08d2) (w 0x238638b870b086e 0x80a545cae703a1 0x9f428c8ab58622 0x1c2c11e84a911c2)) (q (w 0x11ac5454b318e2e 0x129437c85189517 0x139c28644a5893a 0x4a40978ae7159e) (w 0x142a545ca8b0df3 0x14725aac5171072 0x1c8c38b870b1072 0xb545a2870e96b3)))) (q (q (q (w 0xe2c13e862d0406 0x1c7c1f28b590a3a 0x2d5426984db09ca 0x129437c8a8b095e) (w 0x11cc38c871b049a 0x1c8438e872308ea 0x14cc295852f0e0e 0x1c4438b870b0e26)) (q (w 0xd8446c4b598e1a 0x146a5aec3df07ba 0x138c28c4b6f89c6 0x13941d189ce96fb) (w 0x273e38b870b1476 0x142a5c2c5b70c01 0x1c2c51d84e5139e 0x1c2c5ae49cf8e2e))) (q (q (w 0x18b25c5c7230e2e 0xf9416a8ae509e6 0x4a401444f3849a 0x1bb42718515095e) (w 0x8fc38784f30e3e 0xe2c1d188d9069e 0x1c6438d83ef07ba 0x1c1c38e847508e6)) (q (w 0x2e2c390852d0a52 0x2d6439187170e16 0x2284388870d0002 0xa60008b590e46) (w 0x14a43908ad113fd 0x1c2c41c869d0e3a 0xfbe39180010e2e 0x13ce54484db13c9))))) (q (q (q (q (w 0x2d6401483ef07b5 0x91458c48a18002 0x1c641f88b2508b2 0x1c4438f82d508f6) (w 0x17542c081629513 0x93420f837b0176 0x2a2438d83f3090e 0xb540ea870301f6)) (q (w 0x14540b7818315ce 0x2d1428585110e1e 0xe8c46c8235047a 0x13cc38f88a10716) (w 0x273c38e85310e0e 0xfbc39187170e16 0x1c340008b590052 0xe8c28e43ef8e22))) (q (q (w 0x1c7451d849f09e7 0x1c8c1f787210a52 0x1c5c3858b590052 0x11dc38e40298002) (w 0xa4000852f07df 0x27fc46c88d48bab 0x1c5c38588a186c2 0x1c8c2ea87130052)) (q (w 0x1c8429483ee91ab 0x234c014800111aa 0xa438587230e2e 0x12ba014c5d50e26) (w 0x23841f7c6f91516 0x175438a83ee8bab 0x14ac39085330e0e 0x1756391852f0e3a)))) (q (q (q (w 0x14742348af90405 0x175411d88390df3 0x1c2c297871d0e46 0x175601480010e2e) (w 0xe5c38b870b0df1 0x1c561cb83dc8df3 0xa42ea87130e46 0x238652689fe91ab)) (q (w 0x1c8437c85290e39 0xe5c46a823b11c2 0x1c2c2ea87130e46 0x175601480010e2e) (w 0xfba37cc2b313fd 0x1c8438e8723094a 0x14cc295852f0e0e 0x1c4c52c83d687df))) (q (q (w 0x1754014800107de 0x12960c9851087df 0x14742358ae70a21 0x14cc38389111662) (w 0xfbc01487230baa 0x1c4c000852f0e3a 0x17545bd802887df 0x297a1f7c3ef0053)) (q (w 0xa438948d589ca 0x41f787210a56 0xa607f85188003 0x8da1f7c1590a31) (w 0x39a215c2b10856 0x1d02073c53d0ace 0x18433c456782ee 0x1d0448f88e1868a)))))) (q (q (q (q (q (w 0xe9410149118786 0x29361eb89cf8752 0x243a52cc0f1035d 0x2a2639b8009000a) (w 0x1942545c3a90d41 0xc2c57c4b19854e 0xc3418184c6964b 0x2d6618183809663)) (q (w 0x27d25bdc30305dd 0x4940ea49f58616 0x2b1e1818ac69717 0x29e25c6c5bf1305) (w 0x2adc53d4a79854e 0x2d5c26b4ab7841a 0xdac0fc836e971f 0xdbe2f78b0486d7))) (q (q (w 0x17be096819103ad 0x752582c18b03a5 0xeac3a14b91824e 0x45c211858e9727) (w 0x374121801e8b1f 0x3fc28e40dd8082 0x2e56124844e8487 0x1c0c456802b1631)) (q (w 0x62c0c88a88915b 0x2e5e31284d69633 0x5c449183590d11 0x2d9e5b3850a9733) (w 0x16aa5cdc155029d 0x12622d5c24f0aae 0x13c0504b9d93b2 0x58c4d68414973f)))) (q (q (q (w 0x2e862a38106935b 0x239a2bac5750211 0xe8435748e782e2 0x24160b889049747) (w 0x532483c907039d 0x2e9626884c702aa 0xbc4e9c06713a5 0x1342479c48511e6)) (q (w 0x5542684ba785ca 0x13425d4c2e5098e 0x2ea61728ba9029a 0x241629285211209) (w 0xfaa5d5c0670dc1 0x22c3434ac99592 0x26340188baa975b 0x38c0824baf910a))) (q (q (w 0x221403388ec9763 0x2ebc1db898d050a 0x221607187ea876f 0x21224c6cb990e65) (w 0x22143a84849810e 0x2e661f18450910b 0xedc3f985bd0d5d 0x2ece2fd844e975f)) (q (w 0x2fc0b78989119d 0x18a42d681d3035a 0x11f424080a10bb2 0x5924c4c03113c2) (w 0x149405f89a7107a 0x4645718a34907b 0x20f44d284750f72 0x1b5c3bf87b101c6))))) (q (q (q (q (w 0x2ebc1dd88f30e1a 0x2fc4928164907b 0x11ec3dc89a50232 0x4e441e8a1f08e6) (w 0x8432c81af0e96 0x1c3436c89a3004e 0x27cc03586c71312 0x14941c4805111e2)) (q (w 0x26045d783bb11e6 0x274c3d5483d876e 0xee441e82970046 0x1b1a41ecbaf0776) (w 0x184035867511ce 0x3447885ad011a 0xb40188baf13c2 0xedc2408297135e))) (q (q (w 0x1d2a473c83d0a92 0x268c09a81390366 0x22c27689f3120a 0x1a0c01380230042) (w 0x1ac03086d90d8e 0x19c41e854911e6 0xee41dd88e70f56 0x19d21dbc3b7175e)) (q (w 0x1b1e34284ed80ce 0x264241ec2190405 0xa041d948e78182 0x194a478c51b0a32) (w 0x4e425e48f38232 0x7743608212920b 0x1b064ca84bc8427 0x1462492c5470209)))) (q (q (q (w 0x4e40af49898802 0x269624087f69347 0x26424d3c1171575 0x7424c8c1e307ea) (w 0xe7c37a49af8252 0x287e01081ae93a7 0xe1251ac2f10711 0x1944534abb8742)) (q (w 0xbc41828384975f 0xc0364bb58712 0x214619d8850976f 0xbc25dccb9f02d9) (w 0x2fc3f44bbb860a 0x2efe05d8104977b 0xf6c1ef83a511e9 0x228645088d29783))) (q (q (w 0x1944da4bc3876e 0xfe01f83b6936b 0x2d025e2c3bd0fc5 0x23f41db88f507aa) (w 0x1ab25e3c7871096 0x234c5e383dd0756 0x212c47e83b7178a 0x12ea5e2c3bd0f0e)) (q (w 0x115c28c4bc787ca 0x80c11f850d111e 0x131c0298a9b03d2 0x262459884db0992) (w 0x2c34378445789b6 0x36c285815307fe 0x7a402984570a1e 0x115e26d84c9098e)))))))) (q (q (q (q (q (q (q (w 0x126a4c4c20d0519 0x24cc3934a9b8552 0x2ef4399484d909a 0x2ef640582029267) (w 0xe122eac8550ba9 0x45c3be485590d6 0x2f2e29888229793 0x2c4e3dc8b13101d)) (q (w 0x16ca53fc52f14fd 0x142ec49419282 0x144674bcd9006 0x6fc4674bcf8eaa) (w 0x70c5594bd1921e 0x1b4e369828a9567 0x27c5e9c0a10365 0x2f5e0048bce97ab))) (q (q (w 0x70458c811d0e05 0x226a5ecc181037e 0x7545ec86cb023a 0x2f6e07d81ae9137) (w 0x2f6c58c4bdd959e 0x1b2c44d8bdd0386 0x62c0c081d517b2 0x3ac0d746cb8322)) (q (w 0x146418884ea9137 0x232a5eec51d17b3 0x2f7e3b880050012 0x22362648ac31119) (w 0x1d125f0c02f1195 0x8343b448819102 0x2f645b64be38ee6 0xc141774bd988ce)))) (q (q (q (w 0x27e401a826497cb 0x4444264be78712 0x23bc2754be9828a 0x2f7c44880fd11df) (w 0x2fa40a78189030a 0x1b2c3be81af035a 0xa0423c846e830b 0x224428d851901ee)) (q (w 0x6164c381849123 0x4460888a571099 0x52c43b8be11099 0x4460c286cb0222) (w 0x1d140df805f0e4d 0x16b2088c6cb0222 0x174458414b8906 0x4440dd81bd00be))) (q (q (w 0x61647784e88223 0x13a615382b10f71 0x149429181190855 0x1af41a286708857) (w 0x1f841a286868d97 0x2206444888091df 0x1c7404482b10c21 0x19dc32787190e26)) (q (w 0x6fc3934be98e42 0x2f42441c8830e8a 0x6fc5444bd1805e 0x6fc3aa4bcf979e) (w 0x22c25f5c0091512 0x6fc03581c100ce 0x2fbe126828897db 0x2125f8c06717a1))))) (q (q (q (q (w 0x55c03e4bf38752 0x1c945f88ab297eb 0x325f6c06b17da 0x9925f8c02b005e) (w 0x2f9a4fcc38913f2 0x3bc4c0809f05ce 0x6ec4584be781e2 0x19c458c10317c2)) (q (w 0x2fdc08681d497ef 0x2fde5f681af00d6 0x2b9a5fcc27b13f9 0x6340c18a890386) (w 0x70c3a14ae78326 0x53c0d64bfb8e46 0x2b9c5ed81d497fb 0x2ff64c38bfc95cf))) (q (q (w 0x1ac4b081c3121d 0x11cc23a863497ff 0x19c50f8bfe9803 0x6b25fbcbed17ee) (w 0xf9439c4bff973e 0x25c4573884c9807 0x25c6088884d130e 0x2132573ca1f17fd)) (q (w 0x29c24b8c97103a6 0xa042374247848e 0x43608681ae97ff 0x752458c8b112e1) (w 0x4364b888b1021a 0xc458c05113f1 0x7dc0fc83b492e3 0x4364cd810c876b)))) (q (q (q (w 0x75a602c3b51491 0x2ffc28d4c078326 0xb0c1014bff8a32 0x24741d94c09857a) (w 0xc44574827d11b2 0x8c400780169817 0x3c2a6855e801f 0xa941e8400f807a)) (q (w 0x8c62118496802f 0x245c144454d822e 0x302c28e4c0d8636 0x11d421f4c0b8a32) (w 0x25e425f443f895e 0x14cc0dd8a92981f 0xf5a608c3c3076e 0x128428e4c139476))) (q (q (w 0x305e1628202982b 0x113210fc21f1645 0x22fc0844c1981c6 0x307621982029837) (w 0x307e3f9852b1051 0x147a52aca550fe5 0x60c0b64c2195d2 0x14cc0b88acc9847)) (q (w 0x219c2934c258116 0x25b4389486787ca 0x1d7c19d867a92db 0x1d0419d8678984f) (w 0x30ae1cb87429853 0x64c0c689191511 0xe94101823d0a22 0xf6c350872b0e6e)))))) (q (q (q (q (q (w 0x1cba616ca4307be 0x1ccc19a8bed97da 0x6e43938329185a 0x6fc0cf81c10e06) (w 0x30b46148bec985b 0x2fb60df819f0cf2 0x30a633a833b0c11 0x49409180350595)) (q (w 0xca452183df03aa 0x30be0bd81d2985b 0x229a618c1830a21 0x30c4032802f1852) (w 0xf7c616823d00d6 0x1a22614cbed0652 0x1fc2616c3330676 0x30b66168697066a))) (q (q (w 0x1a12619c06b0fa1 0x1ac61ac7c3068a 0x30a45238c2d1866 0x4844eb4c2997da) (w 0x30de0328be09867 0x290c1ed823d1569 0x30a461b4ab587be 0xb2a614cbed0372)) (q (w 0x1f4261cc1f903fa 0x1eaa61acc2d186a 0x2a5261dc683066a 0x1a4261ec3270472) (w 0x1fba61fc7eb066a 0x542620c695066a 0x1c3a0a8c16d009e 0x1c8419d8c4380d6)))) (q (q (q (w 0xf7c101823d1862 0x1c2c1948b211486 0xcd4621470b8e2e 0x220433b870b0e26) (w 0x7040cf8bed1852 0x74c02f88828e17 0x1c2e3858111033e 0x1c5e0fb8a731179)) (q (w 0xb5421d883b097d 0x1400486289077 0x64c0c68b218ff6 0xc9c11c851097db) (w 0xca42888c349853 0x6bc0778b9e9887 0xe2c5ce4c45835a 0x214c31c8b9d8c16))) (q (q (w 0xa943964c47854a 0x4b45444c498e7a 0xe6444b4c4b824e 0xf741a488f4989b) (w 0x31464fe83de989f 0x314e51d8c090265 0x27d262ac3a10d41 0x7ac1f94c57869e)) (q (w 0x19060f5864087e7 0x12aa5e2c3171789 0xc8c56344ab81fe 0x185630a83b6958f) (w 0x2c625d7c06b175d 0x17c4974b198302 0x1bc600486f0925f 0x2f3a21dc3bd0875))))) (q (q (q (q (w 0xefc19b4bcf97d6 0x2d1611d8b44866f 0x2da253dc3bf14f5 0x7144c64b6983f6) (w 0x264604d8990931b 0x2f6200bc52f002d 0x14a42a64bd98166 0x2fae1aa8c288a9b)) (q (w 0x2c52558c9671561 0xefc2cb4b158402 0x269e0dd89a68b2f 0x308255ac3ff1569) (w 0x14a44344c21816a 0x2c2e1e08b0a90d3 0x239a31cc52f0c71 0xfdc21348e7812a))) (q (q (w 0x2fa61db8be8884f 0x3092606c3c11819 0x6f42c74c258376 0x2a4e2998a928b1f) (w 0x2bf2572c3c115c9 0xeec6234afd8a52 0x1bc605c86f09853 0xb4a53ac52f14e9)) (q (w 0xef458442d38772 0x299e1dd8a669613 0x269a00bc3bb002d 0xeec31c49a78a62) (w 0x26161df89848c73 0x2bd255bc3c1156d 0x14c42c74af58782 0x175e29485d68b1f)))) (q (q (q (w 0x11ba614c52f1851 0xa9c1464c4781fa 0x7421dcc3b9041a 0x1d545eb4c5992e6) (w 0x2b0c27784c897af 0x316e1cb838489df 0x1f262ec12303a9 0x4845e786a100ae)) (q (w 0x1c0c0cf8883023a 0x1c0c5e881bf0382 0x7540df819f0382 0x104202bc19f1106) (w 0x22d41e741bf87ca 0x2f460bd81d09107 0x317e3df82a70cdd 0x2b3a630c20d0825))) (q (q (w 0x2052631c17f02f6 0xc6c632c7bf041a 0x220461b805698cf 0x27a61bc1b9033e) (w 0x83436c4c6980ca 0x108c5c6831e98d7 0x2e362928523041a 0x20a261bc1d5186d)) (q (w 0x112636c8150846 0x2a9a022c1c10372 0x704022850109a6 0x126422d85dd108a) (w 0x14941e585df12d6 0x148c61b81130e16 0x10b6588842c808b 0x67c39086d503a5))))))) (q (q (q (q (q (q (w 0x1140e081b90e0e 0x1b5663181d2808b 0x1c2e158864f024e 0x15c3858b070089) (w 0x7040dc8707186e 0x29245a78722808b 0x60c5fb8a4514da 0x1c1c02b81d30222)) (q (w 0x70402287130372 0x4a436a8056808b 0x6e438380450e3a 0x2ee2022c1c1186e) (w 0xaa43d74057813a 0xeac28d41b98cbe 0x204421188248383 0x2034211881a8dab))) (q (q (w 0x1400485ac8e17 0x1400486088e47 0x1943044a6d900e 0x1f5421d87c2954f) (w 0x2c461268450960f 0x316062854b0ac9 0x116022810f186d 0x22322a5c12f13ad)) (q (w 0x11ac28e4565828e 0x11ac0c28b16911b 0x2d3e1d489fc830b 0x1c025dcc4231535) (w 0x240514c3782f6 0x1bc2631c3fd000a 0xaa43dd4c6f827e 0x4840e84c718cd6)))) (q (q (q (w 0x13fa63ac19318e7 0xb942634c778846 0x31ee63781ac98f3 0x6a25bbcb7708b1) (w 0x21dc5ec41a9828a 0xcec21d40ed81da 0x2f7432184ea98fb 0xac4427464397fe)) (q (w 0x213e2928523068a 0x31fe11e823b0a21 0x320632180ff17b9 0x104454f80110189) (w 0x320e16a8ae4818b 0x14de0ba833b0a6d 0x19ea642c13902c1 0x1a62643c045021a))) (q (q (w 0x322e1db8c89872e 0x241e2928521120d 0x1a34480834f11a5 0x1a6446c83b70d02) (w 0xedc340868d1916 0x322c6448a3e9917 0x19433a4c89876e 0x1400486749917)) (q (w 0x2404f4c8d8d1a 0x5fc63184ee991f 0x1436c4c918306 0x1cb2649c7b30012) (w 0x1ad264ac7b5017e 0x1143824c97817e 0x2ecc4434c998002 0x4125d9c04501c6))))) (q (q (q (q (w 0x143230cc4bb0c32 0x24ec1e64c9b89b6 0x1ebc12687d4879b 0x1140e187249277) (w 0x139428a8c12993b 0x27440af4c9f8a16 0x2b3a4e8c0bf1832 0x6342358acf88f2)) (q (w 0x2742650c1d30326 0x274609c81c307ca 0x16b44e881b117ad 0x176404f8ca108ea) (w 0x1bc40048b21126a 0x2a2463180b9000a 0x100422d846308d6 0x64c0c1818d02de))) (q (q (w 0xbec2fb4ca183a6 0x12ec113842f04de 0x104420a8451097e 0x21941f280e313a2) (w 0x15e44ca857d1396 0x70c05f813902be 0x15e42398bec8af3 0x24d45e681b117ae)) (q (w 0x27c2d0858b0b5a 0x5bc27884890142 0x2e463181831512 0x6c60e9818d0326) (w 0x32840d888e90009 0x6c60e9818d0326 0x32840d888e90011 0x11d40e98193031a)))) (q (q (q (w 0x74c0c9818d159e 0x2fc50b41b192a6 0x1c94071873a8afb 0x23a629585448bef) (w 0x1a54295834510b5 0x17d24e8c3b70fde 0x233250bc0050012 0x2172567c0050012)) (q (w 0x1144d14ca18a56 0xeac35988d89347 0x3296002800c9947 0x1c8a567c7e7159d) (w 0x2c2fa47238fee 0x2f32653c8d9000e 0x22fc1454bcd8012 0x24942ad48bf820e))) (q (q (w 0x1d0405f8812924b 0x8e411f882a9953 0x8d411d882a9957 0x4de09b8164995b) (w 0x2412252c4350949 0x2ca4355490585aa 0x1442594c7d30f82 0x2ad61b2850f156a)) (q (w 0x142a5afc4d316bd 0x20321ffc40307fe 0xa34145820d049a 0x27a44188776995f) (w 0x1cec05f880c9963 0x2082659c109110e 0x2b3265ac5310a5a 0x7d45584acd82e6)))))) (q (q (q (q (q (w 0x324a65bc1eb03d2 0x1d2a0cbc18f032e 0xdb265cc045021a 0x7043554cbb861a) (w 0x13fc19e8b8e8383 0xd045414b8f8a06 0x32f625881509507 0x32fe0718ba10ab5)) (q (w 0x6aa062c4230189 0x18ac5c74cc198de 0x330e4e5844c971f 0x143a662c5bb05b5) (w 0xe946044cc786ca 0x29cc1ef8cc987b6 0x46c54d4ccb9596 0x134456182ee999b))) (q (q (w 0x2160ab8084999f 0x2c14090811d0db9 0xe5446f4cd183aa 0x137c0c6850e91bf) (w 0x33561598a7299a7 0x22d424c8b8907a1 0x164e2c8859312d6 0x27fa5c4c05500f9)) (q (w 0xbec26c4cd788d2 0xf9424187c889b3 0x2d262698b4899b3 0xf6a454c05d1151) (w 0x216266dcb3d06b6 0x20266ec3b7186a 0x229e01788a70096 0xf6c1ee830f1811)))) (q (q (q (w 0xf741ae8c0899bf 0x229c3554ce187b6 0x12142d487aa914f 0x1a1404584790f9a) (w 0xeac45483b70f86 0x1da43e9874d008a 0x16a635588a70716 0x14cc3e183ab0d55)) (q (w 0x229c3b487d30b52 0x229e28a850a8b53 0x22a6355808503a5 0x3344342808911d1) (w 0xe2c32d82b1008a 0x1b741db87c31152 0x1f34091811d0242 0x702454c7d1024a))) (q (q (w 0x1b7445481d302b2 0x1f4c3a68121023a 0x56428d41c18b52 0x33462948c769153) (w 0x7060e081d50b51 0x1b74671c18d03a5 0x2aa2672cc75023a 0x33940ea4ce788ce)) (q (w 0x10ba0e0c5a90382 0x89e2088415044e 0xea447a89ff07bd 0xea44ff442f874a) (w 0x12fa2d4c3dd07be 0xf9c26cc4bb09b2 0x14f429f855d0c4e 0x33a6022816299cb))))) (q (q (q (q (w 0x1b6c3e287831461 0x160467480bd151e 0x246c29980450ab6 0x1c3c1db87c30ed2) (w 0x246e3a6872f0382 0x45c5b18c250d09 0x118c21087cd0a16 0x1bb41f186350822)) (q (w 0x2b541d683af0742 0x1e143e384db1552 0x2fc20287c3076e 0x71c0d2810499d3) (w 0x18bc67487cf1346 0x156c31f85470b02 0x14cc1db8045017e 0x18020d2c6ab0f86))) (q (q (w 0x1a1460c808b1106 0xfb41948b630f96 0x10cc376850b07c6 0xeb457483af0742) (w 0x2aa456a845b0716 0xedc3c287c709b6 0xfb63e487c30a66 0x57c0e38bb119c9)) (q (w 0x2ca2300c139008a 0x14ec03d804711fe 0x160430080bd0abe 0x18f42ad89950a8e) (w 0x6941f687cf0272 0x11436d87c50f06 0x1aac3e18533076e 0x1d343b4891b09e2)))) (q (q (q (w 0x1f4c0e0870f0e5e 0x7f452d85e2834b 0x14c0a641c183f2 0x2942c381b687db) (w 0x161e0e286db0f8a 0xb1c1ee41a5834a 0x1cbe1d5851c8c03 0x1aac441c3ab0105)) (q (w 0x2ca646c83da9237 0x69448dc91b0fa5 0x2ec60ca8cc6834b 0x27fc663c3a715a9) (w 0x33ae28483da99d3 0x33b623d83f3083d 0x33be0be81870db9 0xd1e2ac85cb068d))) (q (q (w 0x12fa2acc2bf182d 0x14cc5c745cb87ca 0x18bc1f280c4971f 0x108c429863f171e) (w 0x11436d87c50f92 0x1f4429981a502b6 0xe2c42d40c58e9a 0x326c11f82e2971f)) (q (w 0x8fc57442e38ac2 0x305e2b08c9b15aa 0x139c21e823f0a1d 0x139c5ff4cf182d2) (w 0x50416b4cf38166 0x140c17f84d699eb 0x2c6c23042ff89fe 0x3064228826f1637)))))))))) (q (q (q (q (w 0x1186137846099ef 0x33ba67cc045197d 0x1f1c26d8c17162e 0x18dc67b4cef8f0a) (w 0x33bc3e783e50c7a 0x11436d87c50d56 0x1d340718489034a 0x4f431384d899df)) (q (w 0x239408288e70a7e 0xf9431e8527132a 0x1b6c3e287830f9e 0x1bb209ec0e3008a) (w 0x136c0e08ad50742 0x18d4355813d0383 0x13c43c287c70f92 0x4f63e587cd022e))) (q (q (w 0x228a473c5330ae1 0x18dc2284cf782b6 0x151267dc3e50c7a 0x45c1528853173a) (w 0x11f438787cd0f56 0x1d34022847f08e6 0x71c4454b9d8a66 0x1eac06282a510a6)) (q (w 0x11e424184850f9a 0x1d3429980450e1e 0x11444340c58fa2 0x109a67fc74d19fb) (w 0x3284281830104e2 0x33dc61a8cdd10b6 0x18ac4728cff038e 0x1e0c3e488530a4e)))) (q (q (q (w 0xedc0d280450db6 0x1d343e887c30a66 0x222c2b58cfe99bb 0x1f343d58117054a) (w 0x31466e84750902 0x1f2c3a680450fa2 0x3161db87c3173a 0x7063c287c70381)) (q (w 0x14fc22d8a750b45 0xe2c17e88630a3a 0x151442e860b0c6e 0x1f3c4298cd90c7a) (w 0x11436d87c50f06 0x15ae3e4874d0a66 0xa942b581c10d55 0x120c24287cd0f56))) (q (w 0x2e743e584790c82 0x1f4c06283b70f86 0x17e411341c18ed2 0x33bc09e42278a7e) (w 0x4f63e5874d0f92 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(2,1026919682631073931),(4,1026919682631073939),(6,80274013634576),(7,45195780318025012126024906445628309521),(9,1950097124108599303),(11,12987016787981905813536),(12,7822338328240803946633),(15,7674746351356946350225),(20,139104596926637),(31,1581151),(34,516155),(36,299616854830487293131156373538),(38,120960440311955),(43,873799495061749898),(45,65289816507438526236926088),(60,626464155521392693811075334200),(66,120958695678109),(73,9799024675),(78,106663836270730),(79,106664104706186),(80,106664641577098),(81,15234908298),(82,26911473698),(83,106663970488458),(84,106664238923914),(85,106664775794826),(92,107214464712872),(98,626472621544323743710278328352),(99,1324114369164140550),(102,8560329705973257543854),(103,126455515512999),(105,100953423491564415601991750),(109,136905573990569),(110,1049453074199019665),(114,450391851661615138),(115,477436539975327778),(116,12550791341),(118,9335169523209788121261),(122,837765199746654346),(123,1053937981860438154),(124,1053944579064422538),(134,12550848575),(136,12416393279),(155,11437260581316103290899),(158,344407132292011894888435502536326975594543),(161,1139544311555645621),(165,96217066455142),(166,837769598330101906),(167,1089971177462849682),(168,8929061902373466046630),(180,1139547610493149365),(194,9335169527061702672557),(203,9187406391946964574286),(209,1139547609419415733),(210,117660227911766),(212,102816619511955),(216,139104932995265),(218,6711361570),(220,8265069165717538734161),(223,13208386729564038815782),(224,67707741969676176252911648),(236,102816753819818),(247,14794739153262386675778),(265,247614002861602096447494873094),(266,12027736546106405347334),(269,1040450275608510671),(270,119311374598343),(271,599232500292505206097327014088),(275,886401340035455313957731221538),(280,111225898316026438285582384),(283,106389641527148872540094481),(289,139102986313901),(291,2028466291749516073564784185065478),(293,139104932954293),(295,1486237360290627659),(296,3724368744495445259213762556098501381221564482),(299,129207717552333),(305,981897982156300426),(306,1053955576194228362),(307,1053962173263995018),(315,9187573047126564462797),(329,972895731106586831),(361,1540284404713799705),(363,1139544311555596466),(364,9039931532844889342146),(365,916177787583101432530488442964),(366,12322848430735546228806),(368,1139544311555875029),(369,76473745663680668939780273),(374,1089990970954121427),(375,981902380739747986),(376,1089988771796639890),(377,1089990970819895442),(378,1089990970954113170),(383,113652751997893262736949304),(391,120960843423901),(394,134704940097693),(406,122408203798455938494070850),(411,100949254004974105169363023),(419,2434136767347830231678982132613144),(422,8412692696941886718105),(437,1117015867454570648),(439,511805949951477851509452113648690531991618),(456,30226576990133590396829762),(474,1135028616763613340),(475,1835103),(476,12322888965331752706065),(482,21270102383924464616588045829473239072),(486,101251116484464441448595488),(499,194620672491619),(500,194621209362531),(501,194621209395299),(502,950361788171845811),(503,139104060121269),(504,16242229475),(505,16242262243),(511,16711983320),(531,36573880323514957749043234),(533,279807093454690238819551412241),(534,4427691511732970782754),(535,75264044999739703767351453),(541,1540294300586934359),(542,1080992019110232232),(543,74962293209714411527602344),(546,2454451368833296749082463590277145),(555,9335174031210683580598),(559,32947139744653367101161538),(560,200118633341003),(566,1121529912375042229),(567,1080994218401956012),(568,1135039063399170220),(585,15906332845),(594,1121523315305357481),(597,130307833077937),(601,12322906978081263190095),(610,136355885244595),(619,204517015437396),(620,13726043988680449474610),(628,1080977166776803345),(629,1117027414004367540),(630,118207701663768),(631,9298276039463032750258),(633,139104060448981),(637,911162559004888571988586995760),(649,9187577554574884929689),(659,233105055793214),(666,1751936541212688390),(667,316949223900415307494430392345),(668,91277699689437103546294314),(669,1823994135250616326),(670,26039058466),(671,27448344610),(672,125908444364895),(673,7084382990303103352984),(674,38689205319407381120532512),(675,3547439),(676,12885680192),(677,132504104657065),(678,111225640025577860217970735),(680,3514641),(682,3318049),(683,26643038242),(684,8892357580805304238225),(685,237503102304318),(686,3187043),(687,27112800290),(688,1139547611231617208),(689,3186983),(690,76171477315281164759933111),(691,9150404751430072582169),(692,73450729886136926427529384),(696,166584602312766),(698,316946806048744553038219698214),(699,75264635363109006095352008),(700,163354646046384696539016463816118745096239),(701,963883579753971807),(702,31435871654545605244936239),(704,3547447),(705,3350841),(706,1531947),(707,14362878038),(709,9799024707),(711,299615645461891771489036132384),(713,6511279919121860237235804839477280),(714,3547457),(715,316947410474810426097557692478),(716,247613398103517356855681761286),(717,12618036868861905264719),(718,3318091),(719,14942313105852063088706),(720,9799024741),(721,15052993570294320398402),(722,1139547610761994457),(724,9187505493131415535773),(725,3689754181594428039202),(726,126453636218982),(727,3023183),(730,3481935),(731,3514703),(733,3187027),(734,16980336797),(735,3383639),(737,3449175),(739,3514711),(741,13651108587333000773682),(742,68625776815219043325679982822327705674),(743,3416411),(745,3514715),(746,6288084295701141292350960977764402),(747,500915750973232424705161973518060919259202),(748,133050705985650),(752,3023201),(753,76473745596115677668245698),(755,131951194357872),(758,2941263),(759,106114214731921),(761,1139544312227061971),(762,10470178954),(763,8633913996085943459883),(765,2973999),(767,2974043),(768,132506252443793),(772,136349240868984),(774,13614273653677386039352),(775,2596428235151315392007591835336736),(776,2454451367624149564049094705676313),(777,1099011914909311159),(778,13893132383),(779,3383667),(780,2353044269853599608671035514503206),(781,35063092006408789468790858),(788,128652659474538),(790,287236849347507371761057022026),(791,3449191),(792,138552290304087),(793,15369126026),(794,15705358563),(795,3416427),(796,4169401060405654708286),(797,12550856851),(798,228707009282110),(799,230906032537662),(801,76473708765688922161709228),(802,4169401060405654708298),(806,911181903773496907051444265040),(826,83572682735640),(846,76473450448213247966978242),(864,1878064824006098994),(865,112443752355270242096283730),(867,83572145438744),(869,1116978479696191577),(871,1121515066820534441),(873,1562800753113423946),(874,9150675058121249792105),(876,113259496685646),(878,963869287847886934),(880,119856566452314),(882,1008912431483453486),(883,102266997989522),(884,1035947775424774239),(886,9003105606939157643476),(888,1026919683100868776),(890,139104395952333),(892,75264044999737504878420162),(894,8486331036855090684078),(896,138550546104488),(901,9150639029324163661929),(906,139103322202320),(907,8892357587951592947865),(913,1035926881885814886),(919,139104060448925),(968,176480206962750),(1045,1094495120471548102),(1046,8264925050529462878257),(1047,200118431989836),(1048,864786795631353905),(1049,12322934001327489499206),(1050,196819561537603),(1051,196819561537571),(1052,1026942225639678146),(1053,34760233299147434503102514),(1054,69823878766432928203858114),(1055,9150621011627119288416),(1056,9150621011629736509529),(1057,9150666047626010296409),(1058,3449209),(1059,13909421554458692288560),(1060,96718234961208694821560337),(1061,119861130412127),(1062,105565331505215),(1063,2454458798286699685742532838498321),(1064,113643491678320666228744217),(1065,227057741840446),(1066,8412706209940664647889),(1067,626472924403071551763864158402),(1068,38690090862203211029659704),(1069,38689205319407381657403424),(1070,38689205319405182097276960),(1071,8855473062466563088465),(1072,3689727158896883679266),(1073,1630361895557636173),(1074,3481959),(1075,316947410622438425180156444710),(1076,36574286196931022201487422),(1077,1026940026280878283),(1078,16980344949),(1079,202868486029374),(1080,38689795660254835611516976),(1081,120956816400531),(1082,120960977592459),(1083,133603213631658),(1084,490950640211165218),(1085,792320314938127972791786790944),(1086,235304079048766),(1087,106389641527148872540037137),(1088,105565599940671),(1089,16980385949),(1090,8634085135073625366571),(1091,11142315339769518096431),(1092,102266258858047),(1093,68457696234288978104637167672406442016),(1094,139104395952301),(1095,837771247731761298),(1096,1139544861848199306),(1097,1616826354845016102),(1098,1080970025589129360),(1099,1026944424864342210),(1100,1121523864993988761),(1101,12550774923),(1102,123709018415257),(1103,132506252411087),(1104,9335174022963675128002),(1105,10268360758),(1106,96217535791182),(1107,9335174027911947329752),(1108,139102986379445),(1109,100067302817846),(1110,819708463931637806),(1111,981902378188660782),(1112,1053962723153567882),(1113,16912629806),(1114,3514721),(1115,2892097),(1116,11437260581316103331878),(1117,132504104665257),(1118,132506252411081),(1119,232756908816962648371146121258),(1120,3449143),(1121,1008911882130563130),(1122,1008926176184377434),(1123,138553096585311),(1124,16912629898),(1125,105562915291200),(1126,123155101335648),(1127,102264380407866),(1128,68917073748282960456048834),(1129,9335079445721628926146),(1130,1139547610023682261),(1131,9335079445721024839833),(1132,9335079445721964413122),(1133,15906381997),(1134,139102986444973),(1135,123709756661965),(1136,7932919673354252394550),(1137,1139536065151590594),(1138,3481903),(1139,1364644019715973182),(1140,36573585135081780064796704),(1141,2072805),(1142,123155100991566),(1143,9150566928848098377817),(1144,9335151502766045298844),(1145,6862837375892594237487),(1146,8412728724089973891266),(1147,1135039063399211201),(1148,8301989711202151415872),(1149,981902378725531702),(1150,125908712865887),(1151,1666466560019677234),(1152,981902376712265752),(1153,14765744323),(1154,111829918476942290041921591),(1155,28714386544808844065030176),(1156,2810167),(1157,16980418780),(1158,76472860111866094232944834),(1159,100065357152310),(1160,1116992769656299574),(1161,4722789855322700111910),(1162,1950092726733496358),(1163,2810191),(1164,12953444525),(1165,15101247574),(1166,9335079443522806939842),(1167,9150593984536427307062),(1168,626472924476817990714052501698),(1169,9150593972441799458873),(1170,38689094494803559316799526),(1171,1135013221050490926),(1172,1139534415548604610),(1173,14315123807345938333762),(1174,2892079),(1175,10268786742),(1176,105562914799680),(1177,8486511180284925698087),(1178,1139547611231699122),(1179,139103322202322),(1180,3383631),(1181,8265123242997524987979),(1182,2842967),(1183,76473745654665222408388792),(1184,1508763056686546982),(1185,1117010363989803073),(1186,1139547611231748312),(1187,136352327802993),(1188,76473450448213247161598146),(1189,8301989706254349369408),(1190,136355549806721),(1191,136354475802753),(1192,1117015865105063990),(1193,16174817453),(1194,12953510041),(1195,1139544861982859477),(1196,8486484121853924925523),(1197,8929260079443331440723),(1198,13208413754460270542886),(1199,12550791307),(1200,95667310641198),(1201,8634085096041432768608),(1202,1117019166458519654),(1203,16309330130),(1204,16711983288),(1205,3481969),(1206,9150593984535890436142),(1207,1035935120370294823),(1208,128657558978707),(1209,1116994424628682904),(1210,792320313167227027617648738321),(1211,14698496083),(1212,3449203),(1213,8486484158686758821927),(1214,1670869550373462066),(1215,12550750259),(1216,1794243),(1217,15200693644016407478328),(1218,38689574245281106435366974),(1219,12550873269),(1220,12322888963682485272655),(1221,1531955),(1222,67707852753721205614714937),(1223,981897980679020598),(1224,6643924998),(1225,13872496542762679066649),(1226,3416435),(1227,11142315339769518088230),(1228,9150639008432972570679),(1229,1532051),(1230,1116976274834137143),(1231,9150422825756194070571),(1232,15101239504),(1233,11437499272096421175334),(1234,15369625702),(1235,96718234826095207838384153),(1236,14161502355),(1237,13208332681418425950255),(1238,31133455732201210855743526),(1239,132504104665261),(1240,792320315233275877971072516128),(1241,111225898279992692725637137),(1242,981902378792992863),(1243,16980476021),(1244,139104060407925),(1245,1116999922856960055),(1246,13651108582383788974135),(1247,76472970792326687528386754),(1248,1117027414004408500),(1249,139102919475357),(1250,139102986346675),(1251,139102985822317),(1252,916185046192899940984959098978),(1253,3481963),(1254,13355929156954310008879),(1255,8412728729037172129949),(1256,599230684468377668925912498208),(1257,139104395944141),(1258,2596428235151942711924780267995153),(1259,106115154444457),(1260,16980344941),(1261,9187505488733838868674),(1262,8412728727938734350530),(1263,1085491220020134095),(1264,13892730926),(1265,977395481839009937),(1266,1121530462131069129),(1267,1080959577744744497),(1268,1080943079768596527),(1269,12550815787),(1270,3023191),(1271,1080983771698561119),(1272,9150449786876590481433),(1273,133605361377482),(1274,68917073748282960992862402),(1275,75264044999738604926877890),(1276,1053962723422486666),(1277,1103501219409182857),(1278,8412728726839155589314),(1279,9187505493132019597506),(1280,105564525297722),(1281,12953518129),(1282,7084387452663326171179),(1283,76171514204266814009647305),(1284,8412728729038447247554),(1285,105565062168634),(1286,113643749955257344492765209),(1287,133605428519127),(1288,8634112159971199967296),(1289,7084382990303170535576),(1290,14765744267),(1291,1026919682631073948),(1292,136904768684149),(1293,136903694680169),(1294,136903694032953),(1295,1532043),(1296,129207314825355),(1297,1914089222441615402),(1298,981897978263453791),(1299,995414279334830278),(1300,564568668145920504555739144386),(1301,1013428677844287695),(1302,125908712800351),(1303,139104395993293),(1304,30225580726326077035921414),(1305,247607957310063223079140909090),(1306,8929210537655790026898),(1307,1116998822675251352),(1308,954862087586381970),(1309,8892357587952331268290),(1310,1117012568180719711),(1311,981897978665754648),(1312,9298280542513307254996),(1313,15101264077),(1314,1117016417008984216),(1315,16711688375),(1316,15101296841),(1317,139104060383445),(1318,68917073725758914401157277),(1319,117661905633432),(1320,117661570195551),(1321,1094495119531753624),(1322,138553499058305),(1323,16308986039),(1324,15772115119),(1325,133605831188693),(1326,15772115083),(1327,139104597319899),(1328,35365286531782856464203842),(1329,1094498968359362743),(1330,123709823754385),(1331,1504264404458922058),(1332,2028466290842674116885172300431366),(1333,916185041101089603360561643579),(1334,1116991675178483832),(1335,38689205292383034577305632),(1336,247615514129579597174357114886),(1337,8412728726838417309849),(1339,76473561164708137047490754),(1340,316941969755165787161733890065),(1341,103367400792108542938767439),(1342,9335174027362258616537),(1343,13577312604388730871887),(1344,1094503914618151051),(1345,871548477747684348346489184288),(1346,871548477747684348347361263641),(1347,139104530170069),(1348,819754099772031030),(1349,1013431425952038966),(1350,1094498968963268755),(1351,4722789855323237048370),(1352,38690090763106424826773529),(1353,29319919527920163474620441),(1354,69521204589670402503540930),(1355,111225898279994891749154864),(1356,616567892894588977933727752392),(1357,111225898279992691517685777),(1358,8486331036855090659496),(1359,13208413754460270772294),(1360,316941969976585270539126980640),(1361,1121530463808970968),(1362,9187564034979104710865),(1363,136351723896952),(1364,139104933011692),(1365,1139547611231781084),(1366,1058469622188753101),(1367,614085967264501865862003212471),(1368,9298276039463033012434),(1369,102266258841655),(1370,1121520015294005401),(1371,34760417753075723381891146),(1372,100949475365906288218857546),(1373,139102919409821),(1374,1581105),(1375,1121530462130938039),(1376,450396249506594822),(1377,133605831123122),(1378,2028456387322359838346025126608914),(1379,14631510227),(1380,34458297014653207179313158),(1381,123708816728209),(1382,316949223531381346828437291040),(1383,1008905284121591904),(1384,139102986576077),(1385,1286237),(1386,139104933011676),(1387,139103322112205),(1388,139102986543307),(1389,14765744211),(1390,626472924218563573681246240962),(1391,133605428519125),(1392,1508769654561849426),(1393,1581113),(1394,2170475350252355925755882562535503),(1395,1589435),(1396,9335079443521531822237),(1397,100616992014382),(1398,792320313167227027617715789841),(1399,2028466291749552967052931537059858),(1400,1666466560019808338),(1401,4132543606553617956898),(1402,284758853980834210783664201807),(1403,129207382008015),(1404,120960977674453),(1405,14765744203),(1406,124526480408516941180502096),(1407,75264524592566523171348689),(1408,8265136760399987286172),(1409,14697603155),(1410,12953493657),(1411,103371422700298190545748056),(1412,12618090910408166268998),(1413,1540279456911450119),(1414,139104597401773),(1415,8892393620597372199057),(1416,13355924648408021327914),(1417,827016490278240978391689519178),(1418,9335174029561080512725),(1419,139104597450925),(1420,869296444452053046),(1421,504463088360718370),(1422,139104597254357),(1423,1040450275608510665),(1424,1053941280395296874),(1425,8929206035155875692742),(1426,14698619093),(1427,118761684885575),(1428,9335079445721628868802),(1429,16711688345),(1430,16174817425),(1431,76473229087284363116740802),(1432,133605831155925),(1433,14698561629),(1434,129207382007947),(1435,9335115476168116601026),(1436,12550856885),(1437,124524082079557739037982752),(1438,8892357587952868163778),(1439,279806186981740511474531975202),(1440,139102986641621),(1441,8892357587952868188354),(1442,1089990971021205705),(1443,8929264583050610270409),(1444,1666466566462398514),(1445,130306893635789),(1446,16617195862012337906097615703833329682),(1447,68917073748281861346967709),(1448,8634067138824441004170),(1449,599233709292125307270466224332),(1450,626472924513747514806054297794),(1451,25032425506),(1452,990912329109119178),(1453,31737992514565309171515426),(1454,9335174022963675136194),(1455,136901546647641),(1456,136905572950073),(1457,9187505488733100589209),(1458,136902151110809),(1459,76171514204269013838307544),(1460,9298280542513911234761),(1461,13651730146204790308946),(1462,139103993299117),(1463,139104530170037),(1464,1121523865061171353),(1465,139102986543277),(1466,139104932823221),(1467,1090000867967975594),(1468,38689906390261073732845630),(1469,981904030141407378),(1470,139104530301109),(1471,139103993299149),(1472,1121523865061089449),(1473,1121523315305275561),(1474,2974031),(1475,1062978719843696715),(1476,10537345171),(1477,16174817455),(1478,299615645461891783585207672888),(1479,66797874337091978355261472),(1480,12953428113),(1481,1013431424408330294),(1482,13355929156954645700650),(1483,222109201481812),(1484,1630427866859126826),(1485,1103514961828012178),(1486,5132031526226730721066784637067296),(1487,13020586122),(1488,1950092726733496362),(1489,1139533865859899488),(1490,8966135548799832473746),(1491,1094498968963571890),(1492,73450582456316567458594962),(1493,119861196963930),(1494,8043465016613079097377),(1495,12282052694),(1496,1121530462734917785),(1497,3984978645767281836079),(1498,1089991520709853330),(1499,117659959230603),(1500,911162559004888579685101207569),(1501,1089992620221554834),(1502,1135023668021756098),(1503,11142585555746422120490),(1504,8412728726288862822557),(1505,9335174022962467061855),(1506,14630510679),(1507,13651113095330943262770),(1508,1135012666797334575),(1509,138554572283969),(1510,8929251051358054056050),(1511,6863008549519725232191),(1512,106115154485424),(1513,873801143456776330),(1514,106665178448010),(1515,837768498281513018),(1516,1139547061408850093),(1517,12550807725),(1518,1139547061408858292),(1519,864790096045736000),(1520,105564861513792),(1521,8486466149785069477952),(1522,995415378779332754),(1523,986406528444915883),(1524,5030631862445970800566977033601070),(1525,1121514518809747640),(1526,9187532497135450030186),(1527,100949253964441708053258310),(1528,11745247248),(1529,123708816728212),(1530,12416622749),(1531,1761343),(1532,71637267540893617756922050),(1533,138550680338495),(1534,1089973926577488018),(1535,1139544862251368620),(1536,1974499),(1537,8486321992267675230262),(1538,1135030815786868892),(1539,136902151110825),(1540,8412728724089973784721),(1541,9335115476167445512386),(1542,26599578134329822517215302),(1543,1896078671618916402),(1544,3579082729848245248025),(1545,72846193360509896266252482),(1546,139104395952305),(1547,76473745663674069454094493),(1548,13355929156955920621615),(1549,1508739963251187750),(1550,75264229494205887253414082),(1551,138555109933185),(1552,76473561164692741804105885),(1553,1121502422369714342),(1554,3579091724402445123609),(1555,9150422813659485626426),(1556,76468727491683501327499312),(1557,1013431426891563062),(1558,1117015863091470423),(1559,12953510069),(1560,1121523865061171383),(1561,106115154436265),(1562,1117015867252736089),(1563,9298028309594804420776),(1564,1080981022584717456),(1565,7896134288640320413774),(1566,70428415467721786926940354),(1567,8634085116382599127127),(1568,8929233021562488823895),(1569,8560298174177856389209),(1570,13020651695),(1571,1080994218401956011),(1572,8855364996965891448886),(1573,7121262966551994310710),(1574,1026944424797028509),(1575,68917073743778261719703746),(1576,8412728725739174199490),(1577,4624946526731039330177480918401192),(1578,1139532216457936950),(1579,68917073748282960992985282),(1580,9150454355355390812312),(1581,139103322202314),(1582,12953444497),(1583,1135020365459497041),(1584,13208337187767973437478),(1585,124806650757288),(1586,1135033563759697991),(1587,846827157684265896781592322130),(1588,106664910217354),(1589,7600716159787146600519),(1590,1135043460975173737),(1591,8412557571359201657000),(1592,8929151952371149840465),(1593,106115221545129),(1594,136902151102633),(1595,113643749955257346237980728),(1596,1099011914909573335),(1597,1026923531660001448),(1598,12618117945200271351833),(1599,136903225057464),(1600,76473708765688922161709233),(1601,2332742055024220950795652145274959),(1602,11437499273745889951799),(1603,100065759191064),(1604,121506236194840),(1605,100615515619352),(1606,810742502202212376),(1607,68915929865476964667949194),(1608,623995229164649726271867469996),(1609,927840490828922958),(1610,8486430115490425069607),(1611,1035913679893553191),(1612,102266259095598),(1613,1139547611231748280),(1614,102266795712559),(1615,5132066196709962170068373419524290),(1616,36573585135079581041541152),(1617,1139534415615557826),(1618,68915413320611903080366096),(1619,9335079445721964413084),(1620,9150620988537844391975),(1621,1094502817254269129),(1622,1094495120404390089),(1623,827014676889007141744320053327),(1624,8855301942176215605295),(1625,747786514375139104973186793519),(1626,136355549028417),(1627,138555110088899),(1628,113261912113215),(1629,9150688561780017922200),(1630,6863017558368784269427),(1631,38689574254272361227747375),(1632,8412557571358731878568),(1633,1914089222441812010),(1634,963229180482502800010052812884),(1635,1139547611231690957),(1636,68917073725759463754014865),(1637,8412728714190879137937),(1638,111225898279992691517825041),(1639,8966135553199758000274),(1640,13872496542763753201720),(1641,1121529912375124149),(1642,68917073730263064254103705),(1643,626472924403071551764199841986),(1645,9187564041576979857602),(1647,8412728728487013359761),(1648,8412728728487013326993),(1649,16711688373),(1650,916111901088998416896095567906),(1651,1139547611231772845),(1652,76473745663674071534739650),(1653,1121531012490952889),(1654,1089998668676251814),(1656,626472924366146514227314466984),(1657,1139547611030438069),(1658,1139544311555612853),(1659,12282175574),(1660,4722848419710780178479),(1661,316947410622438425180424880170),(1662,1360145915297792047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239c2b5cbbf02a1 0x17e608b851b09ce 0x17940b485470ad5 0xe2c57480170866) (w 0x5bc3558c170bf2 0x45c152859310f6 0x11d424087cd0f56 0x70438780e3027a)) (q (w 0x1f1c5ce87cb018a 0x6943a680450f0a 0x1da43e18533076e 0x33dc34240c58fa6) (w 0x6943e180c50116 0x52454640c58ed2 0x31648d80c4827b 0x5420b4c24d1399))) (q (q (w 0x139c0a840c98192 0x15ae1838a5e8383 0x23622c9c9ff07b5 0x2e4436e45f98586) (w 0x694062817b02fe 0xc82320c0c503a6 0x26aa473c1dd03c2 0x2d7c25e491b841a)) (q (w 0x19641528668939b 0x2f6c0e844e989d2 0xc2c11f836894eb 0x19e21b4c50f0a1a) (w 0x19f22b3c99d0ace 0x19da4cec99d13e2 0x323a4f8c67d037a 0x1bb2546c0b9000a)))) (q (q (q (w 0x1bd41014b5f89b6 0x2fc4894b9d95d2 0x2efe15788609227 0x2b52647c3770639) (w 0x3dc0d74cd9923a 0x2f364018bcc99bb 0x33be33681730ca1 0x232a54bc117152d)) (q (w 0x5a4b0c961037a 0x6ca2f0ca970bc2 0x33fe3788cf7951a 0x34063e185330ed1) (w 0x1442681c29b10c1 0x306c4c44d0582de 0x1b240da4c1b817e 0xfdc27e4d078ea6))) (q (q (w 0x11a453e4d0987f6 0x342e0cf81b494fb 0x1b6e3e286db0369 0x143a3e2c0091949) (w 0x5cc4144ca589ca 0x343e1c788609a1b 0x342a4cfc99f1035 0x2b32685c6c50e6a)) (q (w 0x1922688c52d022e 0xee44094d13811a 0x63c26f850e9a2b 0x166e2df859a831f) (w 0x140a2dfc0bf18c1 0x318629981730666 0x16b268bc20d0829 0x1ef268cc0070016))))) (q (q (q (q (w 0x147268dc72d02e6 0xa8442e4d1d8742 0x242f34d1f8662 0x4ac32c4d21800a) (w 0x1ff43cd88609a47 0x166c3054d258de6 0xccc15284230936 0x1324029888e8b37)) (q (w 0x1ec29d4d27898e 0x34a626f850c8a77 0xe1a695c22310c1 0x130c2864387859a) (w 0x34b607d8a8c8987 0x1bc2697c0bf037d 0x34c64758643025e 0x206a699c9d902d1))) (q (q (w 0x34d640e88170362 0x16fa69bc33310b1 0x134c69b4d398846 0x38c40d4d3b82de) (w 0x1bc46674d3d8ebe 0x350629788229a7f 0x350e3a588870f6d 0x35163ad80e3102d)) (q (w 0x351e05780b30265 0x31ba479c8f30eb5 0x46432c4a7594ea 0x327464c4d498f72) (w 0x4440e94c9d821a 0x352e09487008223 0x30626a6c3330d79 0x138c5ff4d4f87ca)))) (q (q (q (w 0x22c3bb4d518166 0xda456a4d538d26 0x318c69f4d5589b6 0x143704d3f8012) (w 0x1ffc6904d578012 0x3566106880e9a43 0x356e34183450f79 0x1d7a6abc7d71aad)) (q (w 0xd143234d5d868a 0xf446ad82a70cda 0x5f40d14d5f879e 0x23ac6378cf69ac3) (w 0x198e33187c498df 0x1f1633880890c91 0x20a267bc4230ee5 0x19ea6b1c699068a))) (q (q (w 0x317c1e94d5d9aba 0x1a6419a87d29acb 0x49c0988d209acf 0x358e6b18d649ad3) (w 0x210a6b5c12d180d 0xf3c1e88d5b054a 0xcd43474d6d8786 0x35c6071881c9adf)) (q (w 0x285a6b9c0890d31 0x1143b04d758d66 0x19b468a87d09aef 0x20c18980589a2b) (w 0x1bc449a431380fa 0x2cc659886ec9af3 0x9c4422830106dd 0x18fc2118869055a)))))) (q (q (q (q (q (w 0x6121b7cca110b6 0x30042b241858166 0x31ea2b4c4750ad2 0x10742684d7b830a) (w 0x105c261441d9846 0x30c420d882a8987 0x5ac192841e8837 0x130c63c841b0a0a)) (q (w 0x2172192c2e5083a 0x5ec648441b854a 0x1eec153866a883b 0x308e6b887608987) (w 0x1bc2618c2a50f7d 0x214c4c14c7991d6 0x131c1928ac69307 0x326c2b084171aaa))) (q (q (w 0xa45ff432589b6 0x324621189828053 0x146c27583070705 0x324c20d8d209aab) (w 0x35f607f81329ae3 0x21be08c886f1535 0x21c24d9c4231365 0x33c0a848718846)) (q (w 0x6041718b64819f 0x1bb40f48cd89aff 0x105c1af8359098e 0x158426d8d7f0866) (w 0x27521afc1811936 0xf944e444178232 0x2cd45dd8a209393 0x79c12e80569443)))) (q (q (q (w 0x1a4c19a87cc9777 0x30fe61f87ca99b3 0x35fe33d83350e99 0x360633883350d55) (w 0x1aa207ac02101e9 0x23226c1c6b90c72 0x5ec1894d8580ca 0x74c6c3c0650302)) (q (w 0x260a6c5c6bf1b13 0x363e2118d8d808a 0x16b430488cf0bce 0x364e03283129b23) (w 0x13b2658c1031961 0x17c6454d9580c2 0x35a60968d689917 0x26226cbc007175d))) (q (q (w 0xefc5f749898782 0x33362988ccc97df 0x1c5a6ccc1b10309 0x14c443d471783e2) (w 0xeee1dd8a8290f7 0x25d2118c5290461 0x14a44d94975837a 0x2a0e1d1851a9367)) (q (w 0x10b2503c1fb140d 0x25c072442d87ee 0x213e044884e81cb 0x28ca22fc3f908bd) (w 0x70c4894a338132 0x34460e18d109227 0x32ca58dc3f91635 0x70c2be4cb3808a))))) (q (q (q (q (w 0x275629789d48afb 0x2b32657c3bd195d 0x2645184acd8376 0x3e04b800e9463) (w 0x1c5a64ec5251939 0x114642471783f6 0x21ee0de887a990b 0x2a0a1ddc52b0775)) (q (w 0x8ec5034d9b89c2 0x2a5e2988a96940f 0x2b321dec3bd1075 0x14c42f0483b8a5a) (w 0x2b360e18c1a8bc3 0x1ef22cdc52f0b35 0xa9c1454c1b9a2a 0x36760118bb49a2b))) (q (q (w 0xbc418281fd16a1 0x1402b4b5193f2 0x36746348bd29b3f 0x6aa5e9c98100ca) (w 0x2f7407f80f71a62 0x3f45464c699672 0x5ec0768cfe81fb 0x7545238c6902fe)) (q (w 0x40c4758a1f03a6 0x38c35b40ed9b16 0x46421189d4951b 0x1d6c3ab875f0ca6) (w 0x1d7c4d9865298d3 0x1144b5875b0eae 0x177e1e7885b0bbe 0x34c66b8804517ad)))) (q (q (q (w 0x213c22e84290091 0x19ec08c842b13aa 0x1b243a9875f0ca6 0x1d643ad87470eba) (w 0xac4006442b808a 0x242c6908009000a 0x21741c5884f91ba 0x34c2215c42b10b6)) (q (w 0x30d42158b91005a 0x22433d442b8786 0x364c3e249d58ca6 0x34dc2698bfe9a63) (w 0x2e445eb8a6d008a 0x6042158d310c82 0x74c0b7817f02f6 0x3642215c0ed1b16))) (q (q (w 0x30a40138c930902 0x1940ea81130266 0x34845eb8c35008a 0x5bc0bf817b0302) (w 0x40c2158bd903a6 0x10ae0768d8b0786 0x1422d8d4f0b59 0x11d448585170012)) (q (w 0x216c26986370716 0x2c840228d370c7a 0x2f5c53686dd179a 0x30d40bd817f02de) (w 0x10ac23981d30302 0x35c61e18d8b01da 0x2cb4332845b1a9d 0x18dc04484750a32))))))) (q (q (q (q (q (q (w 0x34dc31e8d7109a6 0x2f345908c8d008a 0x254c5eb8a6d0dba 0x5bc0bf817b0302) (w 0x362c215847303a6 0x1946cf40ed81da 0x351c5e8442b8172 0x3b652380ec97a3)) (q (w 0x105a5ddcbbb0709 0x34543a54d718846 0x46467e4d918ca6 0x203c1dc87b89b3b) (w 0x368622986349b3f 0x75450f80fb01ed 0x5fc0e94da390ee 0x21741c5884f1b4b))) (q (q (w 0x31a40228bd10bbe 0x40c6c580ed1b46 0x1d3c55d86a28bbf 0x1d2c6c88245049a) (w 0x176c49c80450eb2 0x13a442e84e907a6 0x3b46d185df0902 0x30d22efc1031b16)) (q (w 0x4b44eb484f92aa 0x40c016848693af 0x74c0c08d3097a3 0x30bc1e1884f0bbe) (w 0x31a625081d48bbf 0x34dc2698d318a32 0x29b402281d302de 0x254c2a586dd17ae)))) (q (q (q (w 0x3b46d18c2f0bbe 0x13222efc1031b16 0x242c378842b1a76 0x120464986390716) (w 0x1146318d2117a2 0x1904536833317ae 0x177c5c889d7165a 0x30bc07681031b46)) (q (w 0x140460d442b9b16 0x176c2ee8939108a 0x2c341c584d30796 0x5fc0ea813316da) (w 0x11f427481d302de 0x10ac239884f08f6 0x177e08183c31b16 0x9c2d68abd0b35))) (q (q (w 0x29b469080651926 0x177c3208b9113ae 0x11ec23e847314ae 0x10ae61780ed0856) (w 0x75c1af832505c5 0x10ac0c181b112d2 0x3b66c583c301da 0x3b20c1cd7d03a9)) (q (w 0x16bc4c440ed80d6 0x6e43f4883f0936 0x1fac23e847b0f5e 0xb8e081882d19f2) (w 0x1bb2192c0ed0fe5 0xe5c1eb435f872e 0x166e0f484c68857 0x38c6a281190ccd))))) (q (q (q (q (w 0x190601388cc8bbf 0x211a427c3e50779 0xcec4d085030532 0x208c63682030232) (w 0x1ea4414866f0d32 0x5bc6c38c051016 0xc945228bd303a6 0x26841b648478fa6)) (q (w 0x120416549a187be 0x74c6c38c051342 0x25545228bd3108e 0xb2c4d04847864a) (w 0xcec6c64b6d948a 0x1f4c34c876118da 0x74c0b788231052 0x1d32423c955108e))) (q (q (w 0x8c51a4bd1984e 0x12045b6803703f2 0x28d6081806512aa 0x12045b68d931809) (w 0x74c0bd8955146a 0x74a192c325108e 0xc945c889d7186e 0x7540bd8d4a864b)) (q (w 0xc96192854b03a6 0x260a1c0c0230701 0x21541ee484798da 0x25561ae8b3c90ab) (w 0x291c1924a3587b6 0x34ee10687d8864b 0x33026a5c31f0876 0x2f74640846701fa)))) (q (q (q (w 0x239444340fd91d6 0x1145ec85270fd6 0x35d2660c751159e 0x134c28d8d878756) (w 0x2f5c19d804510b2 0x363653686dd191a 0x36461ed89c10a35 0x13ac6c68bd90051)) (q (w 0x3f46608d910746 0x5fc0c081d50226 0x30bc07681d302de 0x361c6c84cc1864a) (w 0x152c4a980ed159e 0xe5c4944d8d985e 0xc946c68cc09b27 0x3ec20e4325948e))) (q (q (w 0x2a6a20ec14710ee 0x1d2c211860d8c1a 0x12043df4cc18eae 0x1d8465f881c9b1b) (w 0x309c6608652997f 0x33063a6875f0eb6 0x191c3478bb90d05 0x368e15489889773)) (q (w 0x369e33688130f7a 0x31b43df833b0c19 0x1f4c41486990cde 0x32fc23d847d1046) (w 0x44c61b81271aee 0x74c0b78181083a 0x10761928da503aa 0x4a45eb8cf91641)))))) (q (q (q (q (q (w 0x74c0ea817b0226 0x369420e84730ad2 0x1e0a20ec3250206 0x278c00f456991ce) (w 0xcec348460d87be 0x3ec63748e78f96 0x278e617887703aa 0x1d44567812705c5)) (q (w 0x333a171c7c30fda 0x1f0e31a806502ce 0x12043a582a90965 0xe5c49c874f0f86) (w 0x49c46e862b0ca6 0x1d645eb867b141a 0x5bc3a6875f0eb6 0x754171802909a6))) (q (q (w 0xc946178da513c6 0x10740e9818101da 0x206c47388588967 0x5bc259804519f2) (w 0x134c08981d30302 0x12ce20e81d50052 0x33023e1cbb90d25 0x2ee60898bd7024e)) (q (w 0x1ef43da88510d05 0x368c33648518f72 0x1f0a61bc8211026 0x1f0e4288c37141a) (w 0x1f443e68c770f91 0x182c31585b50f86 0x2c3426988530a4e 0x11408981030266)))) (q (q (q (w 0x297c1d186ec8f87 0x1c5466748518a36 0x1384378800918a6 0x318c05c88510806) (w 0xb8c5dc87c3024e 0x74c0ea816f0302 0x11f452b8c2f01da 0x107419284b308f6)) (q (w 0x242a171cda50206 0xd7e201820106be 0x2b0c66783971679 0x2e41af86f10012) (w 0x254c2a58c01159e 0x3b420e8c2f05c6 0x211c4114009864a 0xb8e19987d281db))) (q (q (w 0xc963a683330ea1 0x1a3a1afc33b0d25 0x326220ec7c90676 0xb8c3f944b388f2) (w 0x138641687ec85c7 0x4620880110425 0x84e31a8b3909dd 0x1d3640781190cc9)) (q (w 0x1f0e0f281f5155d 0x3460a880d1019d 0x2492423c6cb0d5d 0x32b41ef48518812) (w 0x2a52557c34f180a 0x2ab61728aad13fa 0x33f2064c0af0191 0x2c7c1014ac38a8e))))) (q (q (q (q (w 0x2ce66178d74963f 0x3f2064c17f0191 0x75461781d302fe 0x35ea07eca571b16) (w 0x3f452b854b11d6 0x13ac01440fd9b16 0x100437884c89773 0x30de586851918c6)) (q (w 0x2664c806b0011 0xcec6c74c6f81fa 0x2f5c6908a6d0e46 0x5fc48c8c8d0dba) (w 0x74c0b7817b0302 0x2b3a0bdcc6f01fa 0x60636e8a6d0666 0x20843e683330fd9))) (q (q (w 0xc96192875e8dbb 0x2bf263bcae31921 0x12146494cbf854a 0x108c4298afd054a) (w 0x1c8c5368d21008a 0x24646198bd70dca 0x31bc08180fd185e 0xd140318c8c9983)) (q (w 0x246461986e514da 0x5ec0818cc1185e 0x11463b417b98de 0x32366c383da98ef) (w 0x2f5c5368c770652 0x30bc48c8c330e46 0x5ec6c58c6f01fa 0x30bc48c8d2082f7)))) (q (q (q (w 0x30cc69040c98192 0x5ec0648cf51232 0x362c637847f0c6a 0x2af467e40c981fa) (w 0x32423c8c6e81fb 0x32040bf89e28193 0x2461781d503a6 0x5ee1d586a28013)) (q (w 0x220bfc3ab1b21 0x266c580c908f6 0x278e28e827f13f9 0xf740ea84ab0a39) (w 0x120c0044c338756 0x2606484750192 0x3260f881e90f85 0x163a3e1c2a51311))) (q (q (w 0x179c33a8c6f82ee 0x232263bc5ad1196 0x5dc33a4c81804e 0x35c432a4cc19196) (w 0x33e60de87730eee 0x33e4383817717d1 0x31da5f4c9f10786 0x22432a4c77804e)) (q (w 0x21ec67b850299f3 0x17942ee8595108a 0x2345f845dd87a6 0x35c60328cf797c2) (w 0x35ee3a2808b0cf5 0x84e0a38a810425 0x361e645808b1195 0x15a6c7c63b12c1)))))))) (q (q (q (q (q (q (q (w 0x84c65b80a30aca 0x21a418088608427 0x15962118835106e 0x179a6c8c0630189) (w 0x19463b4da5804e 0x1954013896098ef 0x31da6d4c08900ca 0x243838be90012)) (q (w 0x17c00489f11b52 0x1da4031867c9b53 0x246d48333068a 0xa94016870c9b53) (w 0x22c0bb8be90c22 0x6f438c800913e2 0x25b25f4c05f1b52 0x36a40de8be900d6))) (q (q (w 0x121436c4be98786 0x33042d68611054a 0x17c4af863b0cea 0x2fa60048be91ae2) (w 0x184415284850e95 0x1143ab867b02ee 0x2fa43a2888100be 0x35ea308c009008a)) (q (w 0x245f4861100be 0x257c2f34611808a 0x6f438e8be980ca 0x11430887770eb6) (w 0x3ac63d46118012 0x5dc32340eb835e 0x31ee211858f082e 0x1a3c42f81770bb9)))) (q (q (q (w 0x27a2eec02718f6 0x217e0d781ad028a 0x31dc32a4c7b8016 0x43b98423082e) (w 0x240358c350bba 0x105e30880010786 0xe14166838b1541 0x17c20b45dd8712)) (q (w 0x17942ca887a882f 0x20dc1fc88609543 0x18bc2a682ab106a 0x214c31f860b1116) (w 0x191a41bc423022e 0x234045805f004e 0x31de67c867c9117 0x222e445805f004e))) (q (q (w 0x232a20bc009082e 0x330620b800900ca 0xcf41b784d510d1 0x153441a883707f2) (w 0x21c4305862f055a 0x108c08b88530c7e 0x20de1998bae8a9b 0x20dc2c781771915)) (q (w 0x1942d6458f8002 0x184466084170b1e 0x20de0458c8a8b1f 0x105e20b8cc10b1e) (w 0xe340138bbf0cd1 0x1bcc650885b04e2 0x163e3ee87fd0f36 0x56c19988a31085))))) (q (q (q (q (w 0xc7406248438786 0x163c1c58a14977f 0x105c308884310b6 0x210e03285e68b1f) (w 0x36922c7c4170b1e 0x163c046866900ca 0x105e00484170eee 0x105a2c7c4850f69)) (q (w 0x18bc2b24cc1805e 0x214c3158d090c7e 0x1b2e03186ca8acb 0x29aa6d4cb5705fd) (w 0xb94348869507ca 0xe0c1228261059a 0x1b2c6ae83a1070a 0x18f44ca863700c6))) (q (q (w 0xaac15685649b57 0x217a2b2cca110b6 0x32442f4dad8f0a 0xf0c2b283331b5a) (w 0x36bc63d85ac9b5f 0x36be031867498f7 0xccc1a280c500d2 0x106c2c745658aca)) (q (w 0xccc6c888408b1f 0x2463d85650b1e 0x330420b86110786 0x163e4c08bd48acb) (w 0x29c055806f0339 0x1be0648daf00ae 0x159420b80091ae1 0x105c01788428193)))) (q (q (q (w 0x2d5c26c40c98192 0x3cc412881b07ca 0x6b40d78135028e 0x201437d863d132a) (w 0x217c3908813037a 0x109468744178f4a 0x8dc24d854505fa 0x214c30585db0562)) (q (w 0x1596013866c884b 0x1e8c37d87e1084a 0x20840de8117100a 0x109639080090ef6) (w 0x20cc228840d1249 0x9843de881b133e 0xe841c2824504ba 0x16dc31b86bd084a))) (q (q (w 0x45c0de887d0c7a 0x243bd88210e42 0x1dec20b88131052 0x32455380c90012) (w 0x217a20bc95f081b 0x105e06484170f4a 0x2cfa019c0330819 0x5c24d838f071a)) (q (w 0x1bec01987bd054a 0x182c2ed88050f46 0x114410881310a6 0x3243f084170ebe) (w 0x103408d8564881b 0x32441080090ef6 0x83416e8390881b 0xbf443e85b71a3e)))))) (q (q (q (q (q (w 0x106c42985db002e 0x27244124425808a 0xe0c13082e51036 0x10940628829070a) (w 0xcc3de80170716 0x18dc4ca840d06e6 0x1e8c429863d0bb6 0x20844098009100a)) (q (w 0x32420b875f008a 0x1822019c0c9154e 0x2343368065004e 0x24064877b0066) (w 0xa9c1268c0c8067 0xb5423b876717c6 0x1dd401386550ed2 0x1dac3b4833314ba))) (q (q (w 0x11dc35440c98ef2 0x6f41998597081b 0x1a7c35a86ab0d76 0x11dc6a587ac882f) (w 0x6f4199887d0b8e 0x105c38887c10fbe 0x29e220bc47914ae 0x1c34327820d049a)) (q (w 0x1c644b6871b0e1e 0x13aa212c3c3037a 0x146c0d68155062a 0x176c42d8d650716) (w 0x11dc019431590a6 0x11e421283148acb 0x17c61a80270aca 0x2452b80c9082e)))) (q (q (q (w 0x1eea18ac3c30066 0x11cc18a4417841a 0x1e444ba43158066 0x11e43888425837a) (w 0xc54343865d02ee 0x24064802700be 0x3260358a570066 0x1ba18ac0091b1d)) (q (w 0xb542e5456580d2 0x1e8409a85ad0b97 0x6b400587850f32 0x241e1856510be) (w 0x32418a863f12f2 0xcc23c803308e6 0x18ec370431594ae 0x2042064c3150192))) (q (q (w 0xc5621d831f082e 0x31220bc4730065 0x17c34c4611991e 0x171c308885a8c77) (w 0x314199888110fa 0x11e4064806b0012 0x34ac58446118066 0x210e23c80328f23)) (q (w 0x13f460c81c710a1 0x1474269845b1a6e 0x214c31583330a36 0x38c022863d0c6e) (w 0xe2c3f184730fb6 0xccc3a7804510b6 0x1f643b580c50966 0x1844004803300d6))))) (q (q (q (q (w 0x11cc3ba40c98192 0x940018bb48967 0x21464af885e8c23 0x15924b6c0031441) (w 0x27243ba4565943e 0x11cc1c589790c6e 0x1de442d863f0c7a 0x15945e94a218ee6)) (q (w 0x159606483c30012 0x209c6118cfb1039 0xe2c1c28245102a 0x15944408c9910b6) (w 0x319a53cc0c90012 0xe0c1c282cd04b6 0x21f442d85c70716 0x2322553c881018a))) (q (q (w 0xe0c1c282e704c2 0x220453c8aa7171e 0x29e600480c90aca 0x3141a280630d31) (w 0x19d2553c0090666 0xd141c4806304c2 0x2cfe19980c500d2 0x29e62b28aa714f1)) (q (w 0xe14166824514d5 0x25e431b838b0706 0x18fc31e885b07ca 0x20544138761103a) (w 0x319c0624a6b9aee 0x98412d88c905ce 0xe2c1c18385059a 0x35dc43e885b0b8e)))) (q (q (q (w 0x24064856514d6 0x1a4017806e85cf 0xb9c2b28333018a 0xb9e53c80090786) (w 0x1a3c34a89c90d21 0x27240318bbe9393 0xe0c03c82cd02ee 0x324510885b0716)) (q (w 0x18fc4bc887d0b8e 0xb9c239863d0c6e 0x242b288810066 0x18c6d588409393) (w 0x2444083c300de 0xe84365406380d2 0x1be19980c50706 0xccc1a280630189))) (q (q (w 0xb9c2b280091392 0x18e01984790192 0xc6c632825d1191 0x314199887d0b8e) (w 0x2f8c3b342e79102 0x84c42182e68acb 0xe1416682eb05ca 0x32403180090706)) (q (w 0x18d41ce8ab08427 0x3141728b3f0d96 0x18c52b885b0666 0x24109838b0192) (w 0x18c52b80091102 0x171c5df42139086 0x295c44082e510fa 0xccc1c182cd0012))))))) (q (q (q (q (q (q (w 0x295c1c182e5018a 0xb9e00480c900c6 0xccc06282e500dd 0x2204173838b10b6) (w 0x324031821314ae 0x18e01984790012 0x1dcc3a28d4f0ef1 0x22c323406f8eea)) (q (w 0x222c6c340c9811a 0x18e031800900ca 0x306a109cd130d49 0x149c2da806b0062) (w 0x243bd81bd0c12 0x182401380630e42 0x194019847900c6 0xe764ee83b685cf))) (q (q (w 0xf5a365c3c10d51 0xedc420c3850522 0x220640589fc9087 0x222e3f183bf0f7d) (w 0x27263ec83bf0f69 0x27760fb846514ed 0x28863ee83bf0f71 0x1afa1dfc3bf0cb9)) (q (w 0xc40534a6b8732 0xe740ac8509033a 0x185401f805f00ca 0x15a1cec6350992) (w 0x19430a839d0062 0xe7401880a0873b 0x18ca1cec0650c2a 0xe76032839d0062)))) (q (q (q (w 0xf065d783c10db1 0x4f41e0802f090d 0x11f41cec39d0c6a 0x18c631880c494f3) (w 0x9841c28a81072e 0xfc1db80650782 0xe76035839d14f2 0x1ac42580311369)) (q (w 0x5dc307439d873a 0xf0629285210846 0x14961db88d907ad 0x5260a482e909a1) (w 0x183e46c80b517fd 0xe241c2839305e1 0x2cc6aa49b5876e 0xedc1cb851d08de))) (q (q (w 0xc9a53cc3d715a2 0x297a540c1e903ca 0x11ba4e0c0b31382 0xe5c28e89c115ee) (w 0x210c553c3b711be 0x210e1db8397073a 0x237c42189ff1081 0xedc1cb890b1206)) (q (w 0x2d2c22a846e9083 0xe5c1c2851d1382 0xe5c1ed839d076e 0x22c42bd4843876e) (w 0x240c4ff825704b2 0xedc1cb83851216 0x2104035884307b6 0x361412bc3b7072e))))) (q (q (q (q (w 0x17c0ce425990ea 0x67605580a700ae 0x9641cc82570d7d 0x8c4da4257876e) (w 0xe7412cc0650af6 0xb2a12bc06b04ae 0x2f145d7439d940e 0x212a420c2570062)) (q (w 0x95c420884380d6 0xeda420c47704af 0x21d6420884b0e2a 0x18c2458c3dd076d) (w 0x8c01089b510ee 0xfc42580650af6 0x15ea43ac8751082 0xe4c18180650702))) (q (q (w 0xe4c1ed83b71096 0x29442a088751476 0xedc420884b04ae 0x28542bd425780d6) (w 0x19622bdc84b00ca 0x236444543bf877e 0x1ac12c884a9083 0x15ea12cc2570902)) (q (w 0x18c22bdc259141e 0x15ec1cb8a5700d6 0x120412c803f076e 0x95c240884304ae) (w 0x96653c83b684af 0x9622bdc16f1909 0x366c47a42599476 0x201c3d282028c63)))) (q (q (q (w 0x2a02421c351069e 0x202c468487586a2 0x237e501849690ef 0x26d6003800b1449) (w 0x27061a4890b165d 0x280e32480870ce1 0xe5c40587a913e9 0x26d442049f5876e)) (q (w 0x22c44fa8841945a 0xf641db48b1876e 0xe4c5de43d99162 0x2a041db83d9072a) (w 0x242c29243939162 0xedc5408393072e 0x10ac1db43939162 0x26d4292888a87b3))) (q (q (w 0xe4e4588393145a 0x212c5288a0907b9 0xe4e1db83930a82 0x1922215c33b0d05) (w 0x273c35f4525810e 0x27d63d4880b1163 0x100c3074a15876e 0xedc50a88d908ee)) (q (w 0xedc1ee83930c2a 0x285603388c88c1f 0x289633480870d25 0xe4e307847d0725) (w 0x183e1cc86b31411 0x18d253ccb4106d9 0xd3c1ef4af78902 0x212c59fc3b70726)))))) (q (q (q (q (q (w 0x22bc08b84449697 0x24044f786e90f96 0x152459f88fb0fa2 0x11f4242803f113a) (w 0x2f145a584770902 0x11161c98257076e 0xeda374c11b0781 0x1b2c35547d194d6)) (q (w 0x29241a783990d97 0x11141c983b707be 0xf6247dc481115f 0x11dc45743d9954e) (w 0x2ac41be8a529203 0x22745248635072e 0x7e412b83b708fa 0x23ec22288af0726))) (q (q (w 0xedc5358a4886fb 0x11121c9c4450726 0xdf448088af07b2 0x2a0441e437d8726) (w 0x150c26443939056 0x25a21ecc50f01b6 0x111605b80b10332 0x1cb43288ccd0e79)) (q (w 0x1e145e188c68a87 0xd445e2884b11fa 0x20f61be83b707be 0x95c504803f0889) (w 0xf7c1b2836107ba 0x260441e837d076e 0x21041db437d907a 0x222c22d85f2888b)))) (q (q (q (w 0x2ec4e48499083e 0x164448383c112d6 0x46c51f8849010e 0x28841df832700c2) (w 0x2d14161823d046a 0x15240b984450582 0x212c14c8521007e 0xedc1ea8257131e)) (q (w 0x1ba212bca3d06fa 0x222a1dfc37d0532 0x2d1411e850b09b6 0xedc1ea8257088a) (w 0x302a12bc84b06fa 0xdf41ed89fd04fe 0x95c4da8a2d1096 0x2922222c3b71116))) (q (q (w 0x95e1db844504ae 0xedc1ea86151451 0xefc3ff444586fa 0x21c2228807134a) (w 0xefe1be83b7056e 0xdf41db82b90cdd 0x223c0e943bf877e 0xefc01f8548888b)) (q (w 0x18464443bf84ae 0x14941e043bf877e 0x1842a489e71912 0xeac14c803f090a) (w 0x234c15b87ff134a 0xedc1ea82b90c2a 0xefc469880706fa 0x18541be83b707aa))))) (q (q (q (q (w 0xacc440403f84ae 0xeda15cc37d076e 0xae41ed43bf87b6 0xfc1db82570c2a) (w 0xefc48589fc8573 0xacc30a803f0572 0xfe1be83b704ae 0xe8c28d830d11a5)) (q (w 0x95c47e88f50fa6 0xdf45e28785076e 0x27f4469403f807e 0xc4410d8a988573) (w 0xefe1a883ff060a 0xa4a1e0c48104ad 0xad41e08577060e 0x18541ff88f5056e))) (q (q (w 0x95c01f83b706a2 0x23642f1429386fa 0xa4c47e87850fa6 0x95c15982b5007e) (w 0xfe1be83b7178a 0xeda149c235064d 0xfa1e0c03f112e 0x202c3d483c10fa2)) (q (w 0xb7c4f182588783 0x240c485838305ca 0xdf41db83c1072e 0x32b45034259807e) (w 0xffc1be83971412 0xf6c1db83511502 0xfc1db825906a2 0xedc1cc86cb04b3)))) (q (q (q (w 0x1e741014521807e 0xe5c3d445498ffe 0xe5c43b83b7007e 0xdf41db803f0a42) (w 0x29442a088968a43 0x148412c803f076e 0xfc148838484b3 0xfe1be82590a42)) (q (w 0x7ac0f4800b1749 0xe5c481892884b3 0xfe23e803e8523 0x2dc05880b50e01) (w 0x148605f881486fb 0xedc1e0829104ad 0xede47588d284af 0x1c9a01fc03f04ad))) (q (q (w 0x14a44114257933a 0x1db41a289828783 0xfc12b877b0cfa 0x295404683d08a83) (w 0x164601f87f30efa 0x17ce32e808d0ed5 0x1daa30ac08d0ccd 0x22c34846cb975a)) (q (w 0x22f44e746e98eea 0x20f635f880b0fa3 0x21060fb81f90761 0x261230ac6150fd5) (w 0x21c32f4849859a 0x184064c0c90d12 0x21de0978c069097 0x11d43df88491529))))))))) (q (q (q (q (q (q (q (q (w 0x2104022838b103a 0x11cc41e8a550fc6 0x317c2c8866e9103 0x317c14545918fe6) (w 0x2cb4445c03f0f7e 0x9341bd85d10b6a 0x11cc54a881d059a 0x1efc3f1888108ea)) (q (w 0x20f4420838b0fe6 0x15c408545d1807e 0x3722b8c03f017e 0x9f409884af16ca) (w 0x10e45c040dd8502 0x22064b38b1e907b 0xf7a44bc20517dd 0xba40a648af8586))) (q (q (w 0xffc60e850a918f 0x16a2469c3a50752 0x18a247dca9913ca 0x13c37348fd804e) (w 0x15de1ff85769203 0x86463f84c10199 0x234c44083df0866 0x3361d283a9139e)) (q (w 0x8662858419098d 0x131c264818d118d 0x301a463cabf0a1e 0x332367c1930d9e) (w 0xc9a066c48307fe 0x11ec40e48d38432 0x22041668907930a 0xe2c35f83a50752)))) (q (q (q (w 0x14c43f187bf008a 0x1732494c5d11046 0x9c2c845cd807e 0x19c46485cd0bb6) (w 0x1fcc23d881d049a 0x1f8c3df838b1252 0x16462e888230efa 0x182c66688af0cdd)) (q (w 0x1efc0228c6d10a6 0x24a601f88230a62 0x46c34c859515d9 0x19bc030816f0ab6) (w 0x1141ef8c0918fe 0x24a41d288230a62 0x164435f880b139e 0x164601f85d10efa))) (q (q (w 0x151404580610d31 0x1fcc152803f0716 0x14c43df80450b22 0x16462e888230efa) (w 0x20a41668529120d 0xe941d480cd1102 0x1f8c022838b0d7e 0x3363df85d11046)) (q (w 0x9c33780611ae5 0x176c00b80671192 0x11ec40e824d0b9a 0x1f8c1c580cd0fe6) (w 0x3363df85d11046 0x23ec2e6c3c11051 0x116408c84c11226 0x8464c84870046))))) (q (q (q (q (w 0x23dc3a188c9005e 0x19bc40a882300d6 0xc9c17483a51812 0x202c4e783df046a) (w 0x17440cf86bf007e 0x22e2260c0cd0b22 0x16044598571017e 0x11403587430ab6)) (q (w 0x3504174803f102a 0x130442087f3152a 0x532066c5d1019a 0x15c454444c18012) (w 0x362c3918b2101c6 0x21dc23c89531932 0xfc0cf804508ea 0x35a46b5801e8b23))) (q (q (w 0x18e445a83cb09d2 0x1c8a00fc03f10fa 0x17466718d6b1722 0x1afa45cc19118e5) (w 0x23de40580cd169e 0x207431a88491561 0x11d431c882291f7 0x23ec3f987bf008a)) (q (w 0x29543f187bf008a 0x241e239882291f7 0x1141c588fb0c72 0xc2c3f987bf0652) (w 0x2a4a47dc8f7019a 0xe2c1ac8699008a 0x1fcc3be88fb0652 0x23ee01f88f7019a)))) (q (q (q (w 0x2104494c06106e1 0x263e066830b11ee 0x338c2c886451045 0x1f8c40e824d0716) (w 0xf3444545918f7e 0x37462f866f0112 0x9341c585911a82 0xfc3df87e3103a)) (q (w 0x3761ac86990652 0x1fcc6718473003d 0xca4022838b0f7e 0x350200fc80b1072) (w 0x3743f9801f08e6 0xec447d898f06b2 0xc2c47b88410fe6 0x261435b401f819a))) (q (q (w 0x1ac5d240cd808a 0x33435640dd80ce 0x8d419382cd0d52 0x23ac46c838b07be) (w 0x1ef21e6c01f0756 0x1af22c8c7670a5a 0x1daa322c6a50a5a 0x1912420c7e10a5a)) (q (w 0x32d43bb488b8756 0x222c1e648f7928e 0x2a1434843cd803e 0x261445a87eb1036) (w 0x216a47dc03f10fa 0x251e01f87d511de 0x356c4c7ca930d05 0xe2c3d7876700c2)))))) (q (q (q (q (q (w 0x26d601f8045134b 0x2a4a47dc38b11f5 0x1dac3ea868711de 0x1ba43f548ef807e) (w 0x23bc47d89850dd3 0x23ee030894f0716 0x18d406e82cd136a 0xf340cf804508ea)) (q (w 0x22d46b686ae936b 0x253c01f804510fa 0x20cc35749c980c2 0xb3419382050d72) (w 0x11443e80cd0b6e 0x1ba2066c03f049a 0x1ab406689e580c2 0xe2c4a786a91392))) (q (q (w 0x2692066c9b5079a 0x279400b49a5807e 0x261445a87eb102e 0x253c01f838b10fa) (w 0xebc1d68881059a 0x251a440c045134a 0x1f5403089478d96 0x253c022838b1102)) (q (w 0x7c06689b5079a 0x35b44528c98819b 0x1ef40cf80450a9a 0x1a0a2a6c03f0f72) (w 0x22d42a6808b00c2 0x1ebc3b387b510fa 0x253c022838b062e 0xf3402288fb007e)))) (q (q (q (w 0x18d406e82cd136a 0x1342066c19f019a 0x1ae206ecba5009e 0x1654352856710f6) (w 0x1ac01f80450ab6 0x11fc64c847300c2 0xf3601f80cd033e 0xf342a6c47311ed)) (q (w 0x20fc6d443cd819a 0x1b8c3f284730fda 0x1ac49148818fe2 0x11ec429862b1102) (w 0x253c06680450962 0xf3401f801f0756 0x22060fb8b00879b 0x22d423980611ad9))) (q (q (w 0xf0c4a7838b10fa 0xfc20b48a5807e 0x33402288a4882f 0x328c35743cd879a) (w 0x23ee50186a4914b 0x7e460489a580c2 0x229444083df03f6 0x244a0fdc3cd003e)) (q (w 0x1ac64c8733022e 0x1fb401f819f08fe 0x1db423d87e908e6 0x33400f81fb0756) (w 0x36520fdc0cd0a9a 0xf0c045884b004e 0x15021e6c3cd03f6 0x1dec3bb842300c2))))) (q (q (q (q (w 0x105c1e183cd0ee6 0x7ec239847b0a9a 0x2d72066c045019a 0x142c1ff88d9047a) (w 0xc1447841fb89b6 0x3340fd84db11a6 0xb8447843cd803e 0x7ec26d83cd0c6a)) (q (w 0x1b9a0fdc01f019a 0x18d461e84c905d2 0x67c0fd8ae90866 0x136c28583ff0ac2) (w 0xfba0fdc01f019a 0x1ac22b819908a6 0x14bc29987768333 0x32463b876c85c3))) (q (q (w 0x7ec0308198879b 0x33426d80db0ac2 0xba426040cd803e 0x259c40385290992) (w 0x23642a480b707fa 0x66601f83a70746 0x7ee3de85290f71 0xff640d8529102d)) (q (w 0x105e3f085290fb9 0x1306030806b146d 0x150600f8d310199 0x3342a0802903a9) (w 0x14ac3de4541803e 0x14ac536454d8f5e 0x4a46ba46e7959e 0x212e0308a36900f)))) (q (q (q (w 0x150427184c10199 0x14ac3f54541803e 0x67c64c80e3133e 0x14ac3ea48a5807e) (w 0x4a425748d38fc2 0x6642018202936b 0x203a0ccc3a3074e 0x30da4e4c8130a52)) (q (w 0x279605b80b10806 0x212c05180271129 0x11cc0cf80dd00ce 0x27be2a080cd08fe) (w 0x11141f7845305ad 0x27bc17481d31096 0x67c00f80cd0a82 0x14a4154866c85af))) (q (q (w 0xb5e03582d685d3 0x10cc20c8a270405 0x2c3455486350502 0x36c463818d18c6) (w 0x136c2b083ff0a16 0x7c0cf80cd05ae 0xa061a788d8819b 0xb5e18588811251)) (q (w 0x33400f88eb0502 0x131c0718b988833 0x11e416684d31932 0x18f44c288590c6e) (w 0x24ec3d7819f008a 0x1a240bb803f0fd6 0x1f9c3f8876d069a 0xebc06683290716))))))) (q (q (q (q (q (q (w 0x7c20c83ab129e 0x1cb460886828a83 0xf8c06e484b8ece 0x9344c28451059a) (w 0xd3437480e31096 0xe2c194885b033e 0xfc022863d0c6e 0x259c42487fa81bb)) (q (w 0x1ac06e48498f66 0x21240cf84791932 0xfc1c58045129e 0x7c2a083ab075e) (w 0x23ba06ec419019a 0x11cc06e87d7069a 0xe2c20c83ab075e 0x376066801f008a))) (q (q (w 0xe2c42482810d5d 0x23ac1404541808a 0x7c06686af1093 0x1141c58d831097) (w 0x231e06680dd0652 0x1ac09a8a8f0e65 0x216416684d30996 0x1ebc022838b130a)) (q (w 0x5dc477c03f0fd6 0x1fa2494c7f10d12 0x5dc494847b1922 0x1db43f6834d0d12) (w 0xca402287e70fe2 0xeac06e88f7019a 0xfc00f88c7075e 0x18e44c787669253)))) (q (q (q (w 0x23dc194885b1aa6 0x18e43ff4967807e 0xca44b3834d0f66 0x334022838b1252) (w 0x7c46383af01ba 0x1f541a689468fff 0xeac1d787ff0fae 0xe2c06e88f7118e)) (q (w 0x376066801f008a 0x1cca3ffc567039d 0x1fc400488ef02ea 0xfbc51b48c7807e) (w 0x26d2477c1d318d2 0x33d4567492988d6 0x11d447786350a96 0x20e411f89290756))) (q (q (w 0xebc3f3834d0406 0x334185884b0756 0x662425c01f01ba 0x25342a04199869e) (w 0x33406e884b0332 0x1a222a0c19f003e 0x15045748357118e 0x212c0cc894d0fce)) (q (w 0x3740668329033e 0x11cc0cc4357803e 0x146422d88de8333 0x214c269816f0c16) (w 0x1fa441f88691922 0x11cc4a687ed08f6 0x1141ab81990fe2 0x3740668329033e))))) (q (q (q (q (w 0x3320ccc03f003e 0xb5e0cc83c305ae 0x7c1abc06b11dd 0x23ac1d7834d01ba) (w 0x150606682d7003e 0x75451b84e30051 0xd342a0894d0012 0x33416b83af11d6)) (q (w 0x6641e1801f01ba 0x114c2644541807e 0x28dc27183ef02a6 0xf0c4a6800903a6) (w 0x11cc4f2834d007e 0x6642a082d7075e 0x66606e80cd003e 0x1f5431c83570fb9))) (q (q (w 0xe2c20c83af069a 0x1eb406e8329008a 0x7c06687d70502 0xc2c47840dd8332) (w 0x37426d80cd06a2 0x23ac5744199803e 0xd5400f819905af 0xec200fc0cd01ba)) (q (w 0x7cc0fa8cb710ea 0x7c6cb8258819b 0x1df200fc317033e 0x149206ec8290a5a) (w 0x19c33885f5004e 0xd5e08d866e8333 0x9c1d8c0671195 0x114e01386748833)))) (q (q (q (w 0x2a522a0cbcb0ef9 0x1cf23f3c3050616 0x1fca425c80f017e 0xc442bb48759a82) (w 0x237e00f8d06918f 0x23be1a280610cf9 0x195465882a90ae9 0x1840cc45758eee)) (q (w 0x237e57388de8333 0x23c65ff802918b1 0x35e244ac895146d 0x1b4c1bd494798c6) (w 0x2a3a369c03f049a 0x6ec2968967807e 0x298c48787651376 0x134409a80070016))) (q (q (w 0x263e3d281eb03d2 0x74a4dac353146d 0x2a044da837100ee 0x136c4c781f503e2) (w 0x3340a18a63098e 0x237c0f581e90e92 0x1f9c10f401f803e 0xfc18d4077803e)) (q (w 0x50e01f83d2819b 0x21fa18dc03f079d 0xfc1bd4371807e 0xf3e01f83d086f7) (w 0xc7a1e5c03f0795 0xfc190431f807e 0xc7601f831c8643 0xa32145c03f0515)))))) (q (q (q (q (q (w 0xfc144428d807e 0xa3e01f828e8513 0x8da1e8c03f10b5 0xfc5484237807e) (w 0x214e01f885287a7 0x156a42cc03f10b1 0xfc31f455b807e 0x18f601f863c8c7f)) (q (w 0x149a42dc03f10f9 0xfc3164527807e 0xb7601f82dc8c5b 0x2128c03f04a1) (w 0xfc5894001807e 0x217601f885c90fb 0x219a2eac03f0ba9 0xfc5bc4867807e))) (q (q (w 0x237e01f8c2490ff 0x21a22a2c03f0a89 0xfc45f4869807e 0x263e01f8c98917f) (w 0x328241dc03f1075 0xfc47449b5807e 0x249601f892491d3 0x2b32489c03f1225)) (q (w 0xfc6af49e5807e 0x288601f8d6293df 0x3442513c03f1ad9 0xfc1b74a29807e) (w 0x3b601f80ec86df 0x21ba516c03f1921 0xfc6a5486f807e 0x28fe01f8d14947b)))) (q (q (q (w 0x15a24c1c03f1305 0xfc0044569807e 0x18e01f80628013 0xc52212c03f0849) (w 0xfc0194315807e 0x106e01f841a8067 0x21c21e2c03f0789 0xfc2ee4871807e)) (q (w 0x1e601f80788bbb 0x1aea01fc03f05cd 0x6c441342e78756 0x209a528c52f103e) (w 0x200c42b4a5385ce 0x282403b48578f42 0x139442b851680ef 0x294c60a882690af))) (q (q (w 0x304c66b84ae94d7 0x7e442b4a859476 0x2a1453e89fe90af 0x294c53588571826) (w 0x215e40187a1104e 0x80c2cdc1eb0b35 0x242c55584db08d2 0x29f62e3831e94d7)) (q (w 0x2cf2542cc01098d 0xd84535859b1016 0x133656384cc951f 0x29ac3d484031679) (w 0x1ea2547ca8f06c2 0xffc1608a3b14d6 0x29ae54783d7151e 0x2a3e535835b07ad))))) (q (q (q (q (w 0x137454784a30a15 0x29ae42b8a6b06b6 0x284c25749f593ea 0x27d43e883b49427) (w 0x1f4640587a914d6 0x29ac3e883611161 0x22f23e8c80b0f52 0x1f44458ca0906c2)) (q (w 0x1f4653587a91016 0xe8c1cb8c010dd9 0x10dc46c46ed89b6 0x1bb41a883ff0a16) (w 0x29ac3e884db0b36 0x2bfc1eb459b90ae 0x1bb648183ff1826 0x27d61268caf0f95))) (q (q (w 0x29ae0c9818d0e01 0x2d12547c42d0935 0x2ba435d4a91872e 0xcfc1a185a29527) (w 0x93407188be9533 0x2a9e45b8142917f 0xefe15a83bf11e9 0x23d41ed83a50d75)) (q (w 0x2ac63d088030df2 0x2ac65588b5d104d 0x107a55fc7a11006 0x2b3621a8b83043a) (w 0x182c1e782750931 0xb62576c2ab0bb6 0xb66288850f086e 0x2bfe14d838f079d)))) (q (q (q (w 0xbe617c80470b31 0x20ba2cccaa712e9 0x14744134aa781c6 0x1762580c38b08b6) (w 0x2c7e02e8b13804e 0x22c04686950cd6 0x216c45a83ca967f 0x20925a5c52b0666)) (q (w 0x1f3c5698b4b1656 0x1a5402f8061193a 0xbc01880890986 0x2cfc3bc80270cd6) (w 0x2cfe02e85d895a7 0x1a540448b130cd5 0x1f2569cad3167e 0x1aec569804b8096))) (q (q (w 0x2d5e1d5882695a7 0x2de656987ef07ba 0x1e845bc88390105 0x2d5c1ed4b799006) (w 0x2b4e56987ef16f2 0x2d5e022810d0eb9 0x1eea569cad30d75 0x2e6c28d4b79854a)) (q (w 0x2c761868b1c9707 0x2a4a5c7c2ad10c1 0x2092549c7a11006 0xa3a528c52b14a2) (w 0x2e6e2e28b998b6a 0x282a5d6c43b0ed5 0x18d2505c04f008a 0x2e0c0d64bb58906)))))))) (q (q (q (q (q (q (q (w 0x28060228a009707 0x232a5dec5af0515 0x28065008a0b0042 0x282e4c4891714f5) (w 0xc7a065c0cb1599 0xeac3524bbf9212 0x17fe2ff844a9787 0x16a2572c3e515c9)) (q (w 0x3743d489ff0576 0x1afc52a85411016 0x202c5b389de978b 0x15043e884b1178a) (w 0x1afa5e5ca5501ba 0x2f2c21b82b7149a 0x295440587a901ba 0x98a526cbc50a82))) (q (q (w 0x424000426384f2 0xb545708bee9797 0xf5c26987e30532 0x202c5b3850b0dda) (w 0x1efc1068bc50962 0x20541f287d3149a 0x1f44239881d08ea 0x1bb652a80dd0a82)) (q (w 0xe2c5048c830fc5 0x1bb421084a307ae 0x2da440a881d07ca 0x29343df847508e6) (w 0x12c440587a90fa6 0x295406e85410fa2 0x2a941eb44a3978a 0x11d454a80771826)))) (q (q (q (w 0x1f442588b6908ee 0x1ea406e8bc50946 0x37652a85411016 0x128e5ef8533159d) (w 0xb843f685310ed9 0x1de42bc872685c3 0x1dbc3b187730eea 0x1fbc2bc87328a83)) (q (w 0x1f943c487e90fd6 0x15e429985408af3 0x2c405a84a28a83 0x14cc3b24579816e) (w 0x146406e46ed8f16 0x1de429688248ec7 0x37444589de8fa3 0x15224efc8f7129e))) (q (q (w 0x23e617088f90a62 0x29363f485330ee5 0x295640f85310ef1 0xb82552c5310d71) (w 0xeac55280dd1786 0xb8406e83d7154b 0x2a0e2728a8296d3 0x2f0e3f585330ee9)) (q (w 0x1bc1f285330fdd 0x2f0c0718a4d089a 0x14cc393406f9186 0x147406e4bc58e66) (w 0x2a9655280dc97ab 0x1d6a5b4c47716d1 0x178c4ef4c078272 0x80406e81f50746))))) (q (q (q (q (w 0x2da415a82b311f2 0x178e23b82e1050a 0x277e272839b0a35 0x2da63f785330ef1) (w 0x304647b836105c1 0x1dd260ac5e308ee 0x2f7a60dc81b0a5a 0x232a5efca6d0a5a)) (q (w 0x128a60ec6090a5a 0x30962a0818702fa 0xb8414282b311f1 0x1dc43b2820291f3) (w 0x2d722a4c5490a62 0x23e42a481ff03e6 0x11dc47b82e106b6 0x178e60a85e301ba))) (q (q (w 0xc34185851b01b9 0x1d6c29887448ee3 0x1dac29887dc91f3 0x1da429887cc982b) (w 0x250e4a18768986f 0x178c3b385330f5d 0x1bc561860298b3 0x2cc2037cbc3033e)) (q (w 0x231457a8b6909b6 0x31644a7832901ba 0x184407b4b319a02 0x136c28a8b5298c7) (w 0x128c0c3888e98cf 0x24d4263815300a6 0x5bc612894f01ba 0x12244a784f10a1a)))) (q (q (q (w 0x4600847308ea 0x230c29182e108f2 0x6bc3088890911f 0x253c170847318ce) (w 0x2f12308c0dd0bc6 0x3342e485810baa 0x131c3098135059a 0x223c0b78611126a)) (q (w 0x148c2358c670a1a 0x253c19485e301ba 0x83423c8c0108e6 0xb8423a8a4d1a02) (w 0x318c0d745d598b2 0xb8423c8473015a 0x18445ed84a28c23 0x374125876309b6))) (q (q (w 0x1ba125c5d5129e 0x44c12588c31552 0xd5459885d5095e 0x3740fb81f9047e) (w 0x11d45268c01129e 0x11e400084731786 0x180a037c52305c2 0x148c126844b122a)) (q (w 0x2cdc46241f787ca 0x1bb42bc81f7047f 0x11a42398bc318b2 0x293405f811301ba) (w 0xb8423c800108ea 0x11e437e8bc50a46 0x8fa0fbc2e108ea 0x18744e5844b049a)))))) (q (q (q (q (q (w 0x12bc0fb81350976 0x80c5b4846907ca 0x139426d85050a12 0x15e44a780dd09a6) (w 0x11d45268c590dda 0x1bc17084731786 0x80c5928b3083ef 0x7dc3b1846913b6)) (q (w 0x15e44a780dd00de 0x11d45268c010dda 0x1be17084731786 0xb844a785a5095d) (w 0x7de06e806f08b6 0x148c05f81390c31 0x8fc0688bc4847f 0x148c00088c301c6))) (q (q (w 0x29345b483e50226 0x12ec5d0862081a3 0x92e0898523026a 0xb346808355137d) (w 0x12e448d8245118a 0x265431784511622 0x4142b6856f0c6e 0x92c37e8bc5017e)) (q (w 0x462c86ed0af2 0x134c089852308f2 0x136c5b483e50a12 0x1bc22d81f70ec6) (w 0x11d4526894f01ba 0x92e17084731786 0x136c28481af01a1 0x134c06e894f09ce)))) (q (q (q (w 0x7dc037845b0ec6 0x11d423c84731786 0x1be12580e105c2 0x1ba068cad10591) (w 0x156452582e1093e 0x374376857900de 0x20e411d80d105c2 0x3742bc86ed00de)) (q (w 0x27fc60d406f8bc6 0x1642068c06f0f32 0x1bc2f1878113fe 0x8ee42b87d083ef) (w 0x14b4409879513fd 0x3072125c06f0ee6 0x2cf2164c0070016 0x12e6164849f9682))) (q (q (w 0x7d4037869d01b9 0x240c3c342018402 0x1e1423a824b1416 0xa6419481f71476) (w 0x252c29682bb1086 0x1bc1ea84890582 0x175648580dc8b4b 0x175411d82010b49)) (q (w 0x12e2100c06f07aa 0x175410084b10b36 0x80603780dd07aa 0x95a25cc83b0cd9) (w 0xe5c5a942578ace 0x14741c5837a8acf 0xb542e0845b0b9e 0x21041268a7b15ea))))) (q (q (q (q (w 0x27f412589430ace 0x1644037832901ba 0x92e60d82c90bc6 0x2dc05880b517bd) (w 0x11cc23a824a8b23 0x1dc406e8591145e 0x2ada125c06f0476 0x11d43c38d19049a)) (q (w 0x7dc4ff80d10f0a 0x92c1a8823b0652 0x24f453d40d180de 0x93416a87f706f6) (w 0x1fec3eb84750716 0x3443d9890b0f8e 0xca42f180dd0ace 0x92c1a8823b0ee2))) (q (q (w 0x1bc06e8a2f00de 0x8041ee40d188e6 0x12c42cd888b00de 0x34603780dd01a2) (w 0xd6c1a88bb516bd 0x37403780d111ee 0x203a0fbc3730882 0x303419b85650a62)) (q (w 0xd4461b83290bc6 0x934068806f11ee 0x17142da887c8403 0x8ee12682d5063a) (w 0x14c42488af50ee5 0x16d424182010476 0xca42f1831d0b8a 0x30dc0fb8a5505aa)))) (q (q (q (w 0x34403788f706a2 0x80660483dc83ef 0x38407181af11f1 0x34429181f70002) (w 0x80465881068477 0xc742e485470476 0xd4461b832905aa 0x15241d381f303fe)) (q (w 0x34460888f706b6 0x7dc00080dd00de 0x331c06e41f78a46 0x23dc608835b0a92) (w 0x7dc52a80d100de 0xe9c1c241f781a2 0xd6c608854901ba 0x2b64068806f11ee))) (q (q (w 0x3741d381f7182a 0x23dc1ad8c110a92 0x1ee20fbc0d100de 0x8ee2f187670a62) (w 0xe9c2988b7f102d 0x304447b835b0a92 0x8ec0fb80dd00de 0x2dfc3ba424b81a2)) (q (w 0xe9c11d81f70496 0x23dc608835b0a92 0x1be06e806f01a2 0xb82068c3ab07b5) (w 0x11fc00041f7954a 0xcdc1f28ae08497 0x1bc1ed454985aa 0x2ca20fbc1f705c2))))))) (q (q (q (q (w 0x145450942e1915e 0xf9405f89ac8acf 0x2f145e18a4d02e2 0x169629985230d12) (w 0x224a2e4ca810f09 0xf945f5841502de 0x11d43b98a95017e 0x148c00085e30eea)) (q (w 0x17560378327040a 0x180e5518c3d0a15 0x1644308c8bd1651 0x1bc06e894f0592) (w 0x141c2b342c983ee 0xffc49f8a3b1826 0x37427284e700de 0x340406886aa8acf))) (q (q (w 0x2a522c8c06f01ba 0x1752309ca8108ea 0x184c2398b470b4a 0x12c429184790002) (w 0x159c5e28327040a 0x2a0403085e30c06 0x16442b3c06f00d6 0xb340fb82d50592)) (q (w 0x136c542459186e6 0x169606e859b16d2 0x7dc16685910592 0x34449b86ac8593) (w 0xb3416480dd00de 0xe2401182648b23 0xe0c1cf85e308e6 0x164446285d581ba)))) (q (q (q (w 0xb260fb82cd0592 0x7da2c8c47313f1 0xf9430d45d58baa 0x11d42858a4d09a6) (w 0x25145b48bc308b6 0x118c122894f00de 0x1bc285461381ba 0x14541c24619929e)) (q (w 0x145606e86130c32 0x10e448e8b750945 0x7dc2358515086e 0x1bb42bc894f0592) (w 0x10dc59b451581ba 0x3743768579129e 0x3741cf851c8c27 0x14403582f08c33))) (q (w 0x1444000816f0a82 0x148c23a847308f2 0x1bc4a284f10912 0x7e42a0c0dd129e) (w 0x1bb42bc861915ba 0x184c46180dd129e 0x18660fb85d50a2a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(2,1026919682631073931),(4,136352395354240),(6,80274013634576),(7,45195780318025012126042923592916860945),(8,487301631484064890391735115939970007236679),(9,1950097124108599303),(11,12987016787981905813536),(12,7822338328240803946633),(15,1094496220117393614),(20,1139544862251368625),(25,9150666050926625685601),(31,1117019163707048033),(34,516155),(36,299616854830487293131156373538),(37,1286291),(38,120960440311955),(43,873799495061749898),(45,65289816507438526236926088),(49,9150620989088137683041),(55,14564196481),(59,4665518777508030118012423333544130),(60,76472675234545006165868600),(66,120958695678109),(73,9799024675),(78,106663836270730),(79,106664104706186),(80,106664641577098),(81,15234908298),(82,26911473698),(83,106663970488458),(84,106664238923914),(85,106664775794826),(92,107214464712872),(98,117660630597718),(99,1324114369164140550),(100,1008889889078911009),(101,75264155684703897294135465),(102,1540279456911474758),(103,599232499111769452597506064552),(104,139103322177693),(105,100953423491564415601991750),(109,136905573990569),(110,16913006721),(114,54979474079787),(115,477436539975327778),(116,12550791341),(117,1026923531659968651),(118,5111781310923741751129992828796984),(122,102266259734699),(123,1053937981860438154),(124,1053944579064422538),(126,1360193197519101999),(134,12550848575),(136,12953264191),(155,11437260581316103290899),(158,1094498968963309715),(161,12987084341976047943712),(164,1094498968694874259),(165,96217066455142),(166,837769598330101906),(167,1089971177462849682),(168,8929061902373466046630),(180,109411771653779054783848495),(189,1139534415615443002),(191,9335169527060628930717),(192,74961665921321318558793817),(193,8855504614606821982352),(194,1139547061408899245),(199,1121529912375025817),(203,9187406391946964574286),(204,118207969501217),(206,9150458864453045862538),(209,1139547609419415733),(210,117660227911766),(212,102816619511955),(216,139104932995265),(218,6711361570),(220,8265069165717538734161),(223,13208386729564038815782),(224,626472924550667999259517182118),(236,102816753819818),(247,14794739153262386675778),(251,16107700353),(253,1117024662808698958),(256,8412728728488221622417),(265,864776900026572833),(266,12027736546106405347334),(268,75264635376620353927921863),(269,1040450275608510671),(270,119311374598343),(271,599232500292505206097327014088),(275,886401340035455313957731221538),(280,13577348635934797389872),(283,12987016787981636993041),(285,131954281291854),(287,21436154476303134535663187721095340074),(289,139102986313901),(291,2028466291749516073564784185065478),(293,15771090990),(295,1486237360290627659),(296,454634856505781752285016908601761049657410),(299,1116998272919207993),(300,133603750527158),(305,995415378242396298),(306,1053955576194228362),(307,1053962173263995018),(315,9187573047126564462797),(320,76472970819354333613318338),(324,1504246261309063238),(325,183623811194954),(326,183623811194950),(327,183623744045126),(328,16980386011),(329,972895731106586825),(348,76472970819351034407256258),(356,12885958739),(361,1540284404713799705),(363,1139532215182966941),(364,616566985757439349450776002744),(365,916177787583101432530488442964),(366,1504253408134668358),(368,9335079445721628819601),(369,1135030265761964121),(371,1139543761733001330),(372,9150233649832362909775),(374,1089990970954121427),(375,981902380739747986),(376,1089988771796639890),(377,1089990970819895442),(378,1089990970954113170),(380,247616118444883924502450552838),(383,113652751997893262736949304),(391,120960843423901),(393,98966583836818),(394,103372086837123639960862807),(397,12987084341976316444704),(398,188022394642514),(399,188022394642502),(400,188022327492678),(402,9150593984536695742522),(406,122408203798455938494070850),(411,100949254004974105169363023),(419,2434136767347830231678982132613144),(422,8412692696941886718105),(427,1134986278518399025),(431,8855121769051915493463),(436,75264635291046463315312792),(437,1117015867454570648),(439,174244678749431240544524034147955868418080),(440,12987016787981636935697),(445,1558296054712647754),(446,2064613),(448,120960977617035),(451,120960977551443),(456,30226576990133590396829762),(457,601708682971479263127449272524),(462,623997044361407779714067169424),(472,118210386018368),(474,1135028616763613340),(475,1139534415280070850),(476,12322888965331752706065),(477,12987052816778052313120),(478,4243192539750364536882),(479,5050914271445196666375578582638786),(480,138554572284025),(482,2596448044912654345107853088849952),(485,12987084341976316444752),(486,1008911879848984609),(487,12987084341976316379168),(488,4722803382616941117472),(489,4722911452513108901913),(492,616567893005251421378190950552),(499,194620672491619),(500,194621209362531),(501,194621209395299),(502,950361788171845811),(503,139104060121269),(504,16242229475),(505,16242262243),(510,1117024664687747178),(511,16711983320),(518,16174514254),(523,1117024663614005338),(524,118210386075712),(525,38689795628726339617931296),(526,8486466127797655748697),(530,4722659247634904252433),(531,36573880323514957749043234),(533,7600743172038122463310),(534,540489686490611746),(535,75264044999739703767351453),(541,1540294300586934359),(542,1080992019110232232),(543,74962293209714411527602344),(546,869296994879168658),(553,83572682792984),(555,9335174031210683580598),(559,4021867640762111950914),(560,200118633341003),(566,1121529912375042229),(567,1080994218401956012),(568,1135039063399170220),(585,15906332845),(591,76473450448213248168370370),(593,8265006135117924860033),(594,1121523315305357481),(597,130307833077937),(601,132504036917312),(604,74958713771164452752982032),(608,136353871831220),(609,8929151952371149709393),(610,136355885244595),(614,9003105606939157668018),(619,204517015437396),(620,13726043988680449474610),(624,8855446057364291846193),(628,1080977169931051089),(629,1117027414004367540),(630,118207701663768),(631,9298276039463032750258),(633,139104060448981),(637,911162559004888571988586995760),(649,9187577554574884929689),(650,1067476271687532673),(656,1135033553625931815),(658,702640711069343769),(659,28455206974),(666,1751936541212688390),(667,316949223900415307494430392345),(668,91277699689437103546294314),(669,14942272563558670942214),(670,26039058466),(671,27448344610),(672,596757224898187165147755192379),(673,911196412064095052748571549750),(674,4722803382616404246560),(675,3547439),(676,287236849679589296934451019855),(677,132504104657065),(678,1117015866715676750),(680,3514641),(682,3318049),(683,26643038242),(684,8892357580805304238225),(685,28992077886),(686,3187043),(687,27112800290),(688,1139547611231617208),(689,3186983),(690,8486466157489234174016),(691,616566985388499963826395947123),(692,22952984643),(693,1139534415481446611),(696,4722830387719816208426),(698,39880734452756798085531383875877855270),(699,9187577558973267247304),(700,125909115338881),(701,1396217597028425783),(702,3837386676579871416367),(704,3547447),(705,3350841),(706,1531947),(707,14362878038),(709,9799024707),(711,120409073795210),(712,1085487920814080138),(713,9187505493132220924098),(714,3547457),(715,316947410474810426097557692478),(716,2596388616234354981376979225542673),(717,136905372737650),(718,3318091),(719,14942313105852063088706),(720,9799024741),(721,15052993570294320398402),(722,9187564031679159869554),(724,9187505493131415535773),(725,3689754181594428039202),(726,126453636218982),(727,3023183),(730,3481935),(731,3514703),(733,3187027),(734,16980336797),(735,108202698242195238399959087),(737,3449175),(739,3514711),(740,14497112150),(741,111829881547431942942285874),(742,138555110064257),(743,3416411),(744,1121522764005646438),(745,3514715),(746,120410617675905),(747,500915750973232424705161973518060919259202),(748,133050705985650),(750,66196141685020810497679392),(751,594281947880267333963476230187),(752,279807093454708262015361998880),(753,13893107841),(755,131951194357872),(758,2941263),(759,106114214731921),(761,8043645186437167136801),(762,10470178954),(763,8633913996085943459883),(764,76472970819354333076275345),(765,2973999),(767,1562808451506913354),(768,132506252443793),(769,616567892931419408538531381442),(772,136349240868984),(774,8301971678660090069137),(775,1013431426891710658),(776,9335137994166656237762),(777,72846488544446071862460545),(778,8634085111984552419361),(779,3383667),(780,1008926725940658305),(781,35063092006408789468790858),(788,128652659474538),(790,35063091961364546388115530),(791,3449191),(792,76473524235189542268297410),(793,15369126026),(794,15705358563),(795,3416427),(796,4169401060405654708286),(797,16912932888),(798,27918336062),(799,28186771518),(800,123155101392992),(801,76473708765688922161709228),(802,136352328024193),(806,911181903773496907051444265040),(817,810742502202146832),(826,83572682735640),(864,1878064824006098994),(865,112443752355270242096283730),(867,83572145438744),(869,8043645190835213647905),(871,136903694753961),(873,3948017612972844777551),(874,9150675058121249792105),(876,113259496685646),(877,14362001466),(878,9150666047630171045977),(880,119856566452314),(882,1008912431483453486),(883,9150593965844059193473),(884,8634085138375918829601),(886,123158390112385),(888,1026919683100868776),(890,139104395952333),(892,75264044999737504878420162),(896,138550546104488),(901,9150639029324163661929),(906,139103322202320),(907,132506252288153),(913,1035926881885814886),(919,139104060448925),(934,8855473062466562695215),(968,465525387628749518235464580135478538813474),(993,12322934004627232448591),(994,702645114417979425),(1011,69521389057112788866498754),(1023,6490985146439753263439996122431520),(1027,8892199937224012529820),(1045,1094495120471548102),(1046,8264925050529462878257),(1047,200118431989836),(1048,864786795631353905),(1049,12322934001327489499206),(1050,196819561537603),(1051,824234604621209633),(1052,1026942225639678146),(1053,544971292731113504),(1054,1121528812863414441),(1055,9150621011627119288416),(1057,8302012232500166361208),(1058,3449209),(1059,1117015863360421977),(1060,9335065932723790733506),(1061,8855473083357954695207),(1062,105565331505215),(1063,34760565381073157921366066),(1064,106665178751151),(1065,27717009470),(1066,8412728728488691572948),(1068,4722911482202137542712),(1069,28723642430),(1070,4722803380417380991008),(1071,106665178751114),(1072,3689727158896883679266),(1073,1630361895557636173),(1074,3481959),(1075,38689869460746876463071270),(1076,4464634545523806371902),(1077,1026940026280878283),(1078,16980344949),(1079,38689795660246588066226193),(1080,38690090848697359413002288),(1081,120956816400531),(1082,138554573062273),(1083,136905372475561),(1084,490950640211165218),(1085,11806425149669892284448),(1087,4722888963654916128830),(1088,1008927827197239452),(1089,16980385949),(1090,8634085135073625366571),(1091,11142315339769518096431),(1092,102266258858047),(1094,139104395952301),(1098,74962256122557184735379600),(1099,12323321316393806856271),(1100,1121523864993988761),(1101,12550774923),(1102,123709018415257),(1103,132506252411087),(1104,9335174022963675128002),(1105,10268360758),(1106,74962034901235487602073643),(1107,9335174027911947329752),(1108,139102986379445),(1109,100067302817846),(1110,819708463931637806),(1111,123709555286161),(1112,75264524628598619060789442),(1113,16912629806),(1114,3514721),(1115,2892097),(1116,106114617516185),(1117,132504104665257),(1118,132506252411081),(1119,264946674421302481895047954479),(1120,3449143),(1121,1008911882130563130),(1122,1008926176184377434),(1123,75264487744115471537578184),(1124,16912629898),(1125,105562915291200),(1126,123155101335648),(1127,102264380407866),(1128,68917073748282960456048834),(1129,1117015867520983130),(1130,1139547610023682261),(1131,9335079445721024839833),(1132,9335079445721964413122),(1133,15906381997),(1134,139102986444973),(1135,436884901674221593),(1136,7932919673354252394550),(1137,1139536065151590594),(1138,3481903),(1139,8634040080387332194393),(1140,4464548965584470523936),(1141,2072805),(1142,123155100991566),(1143,7932964709350526099520),(1144,626472622282310626644432699544),(1145,8855274904080005603375),(1146,8412728724089973891266),(1149,864776900563828769),(1150,128652659531882),(1151,1666466560019677234),(1152,12483764403),(1153,14765744323),(1154,111829918476942290041921591),(1155,16913358960),(1156,2810167),(1157,16980418780),(1158,76472860111866094232944834),(1159,100065357152310),(1160,1116992769656299574),(1161,576517380843634735),(1163,2810191),(1164,12953444525),(1165,108202661326189092844003375),(1166,9335079443522806939842),(1167,9150593984536427307062),(1168,626472924476817990714052501698),(1169,9150593972441799458873),(1170,4722645732437975711782),(1171,1135013221050490926),(1172,9335137996364538454189),(1173,14315123807345938333762),(1174,2892079),(1175,10268786742),(1176,105562914799680),(1177,8486511180284925698087),(1178,1139547611231699122),(1179,139103322202322),(1180,3383631),(1181,8265123242997524987979),(1184,1508763056686546982),(1186,1139547611231748312),(1187,76473745663674068514472104),(1188,76473450448213247161598146),(1190,136355549806721),(1191,136354475802753),(1192,1117015865105063990),(1193,16174817453),(1194,72846193360509896333213849),(1195,1139544861982859477),(1196,8486484121853924925523),(1197,8929260079443331440723),(1198,13208413754460270542886),(1199,12550791307),(1200,864786795765776447),(1201,8634085096041432768608),(1202,1117019166458519654),(1203,576494840922431538),(1204,16711983288),(1205,3481969),(1206,1090000317138518155),(1207,1035935120370294823),(1208,128657558978707),(1209,1116994424628682904),(1210,96718788228417968880746513),(1211,14698496083),(1212,3449203),(1213,8486484158686758821927),(1214,1670869550373462066),(1215,12550750259),(1216,1794243),(1217,4722911475605067776056),(1218,38689574245281106435366974),(1219,12550873269),(1220,1504258906229702735),(1221,1531955),(1222,67707852753721205614714937),(1223,12483674158),(1224,6643924998),(1225,13872496542762679066649),(1226,3416435),(1227,11142315339769518088230),(1228,9150639008432972570679),(1229,1532051),(1230,1116998270905163831),(1231,9150639005139001606187),(1232,9150598488137800417432),(1233,11437499272096421175334),(1234,968379483471085601),(1235,96718234826095207838384153),(1236,14161502355),(1237,13208332681418425950255),(1239,132504104665261),(1240,792320315233275877971072516128),(1241,111225640025575111036100625),(1242,4464548963385447268384),(1243,16980476021),(1244,139104060407925),(1245,1116999922856960055),(1246,13651108582383788974135),(1247,76472970792326687528386754),(1248,626468692572330522961732239554),(1249,139102919475357),(1250,139102986346675),(1251,139102985822317),(1252,1117024664419311718),(1253,3481963),(1254,111834825621627465345155122),(1255,8412728729037172129949),(1256,599230684468377668925912498208),(1257,139104395944141),(1258,6862873421734660751393),(1259,106115154387089),(1260,16980344941),(1261,9187505488733838868674),(1262,76473561160204537420161218),(1263,139104932815061),(1264,13892730926),(1265,626466576952146197360676577474),(1266,31133049948876931300982831),(1267,1080959577744744497),(1268,1080943079768596527),(1269,12550815787),(1270,3023191),(1271,7140022261010161706786314215194656),(1272,864786796167815192),(1273,133605361377482),(1274,827014676889547573699134742603),(1275,75264044999738604926877890),(1276,1053962723422486666),(1277,1103501219409182857),(1278,8412728726839155589314),(1279,9187505493132019597506),(1280,12885426239),(1281,702645114417717281),(1282,7084387452663326171179),(1283,1135044011537080521),(1284,8412728729038447247554),(1286,113643749955257344492765209),(1287,133605428519127),(1288,8634112159971199967296),(1290,16913195146),(1291,1026919682631073948),(1292,136904768684149),(1293,136903694680169),(1294,136903694032953),(1295,1532043),(1296,7140032177226189380179675566579744),(1297,1914089222441615402),(1298,8855121781696299016225),(1299,7140022271288023457899419850735648),(1300,4464621008333423632416),(1301,1013428677844287695),(1302,38690090848697359949873208),(1304,3689646084756601200646),(1305,30225580726326077036027943),(1306,8892357587952868016281),(1307,1116998822675251352),(1308,954862087586381970),(1309,8892357587952331268290),(1310,103371644061172647422779471),(1311,1504255607157899281),(1312,9298280542513307254996),(1313,15101264077),(1314,1117016417008984216),(1315,16711688375),(1316,15101296841),(1318,1035951072483483750),(1319,117661905633432),(1320,1089977221353717857),(1321,133056008265842),(1323,16308986039),(1324,15772115119),(1325,133605831188693),(1326,15772115083),(1327,139104597319899),(1328,35365286531782856464203842),(1329,1094498968359362743),(1330,123709823754385),(1331,1504264404458922058),(1332,2028466290842674116885172300431366),(1333,1135044008248549548),(1334,1116991675178483832),(1335,38689205292383034577305632),(1336,247615514129579597174357114886),(1337,8412728726838417309849),(1338,68915893003520612515602600),(1339,76473561164708137047490754),(1340,76473708666597084633825432),(1341,103367400792108542938767439),(1342,235851150450758),(1343,13577312604388730871887),(1344,14497276099),(1345,139104932864213),(1347,139104530170069),(1348,819754099772031030),(1349,1013431425952038966),(1350,1053928078671470635),(1351,7464243683065815785373643538038818),(1352,76473487328188397346496713),(1353,1139543761464393842),(1354,69521204589670402503540930),(1355,111225344855148633803726895),(1356,123314123386405014953541657),(1357,111225898279992691517685777),(1358,8486331036855090659496),(1359,13208413754460270772294),(1360,13023910258534722691104),(1363,13429720619805338624043),(1364,139104933011692),(1365,1139547611231781084),(1366,40380067307745012927016967075641491650),(1367,9298253511568553222300),(1368,75264561522086765540163698),(1369,102266258841655),(1370,1121520015294005401),(1372,100949475365906288218857546),(1373,139102919409821),(1374,1581105),(1375,1121529363223404658),(1376,450396249506594822),(1377,1950117466483327023),(1378,2028456387322359838346025126608914),(1379,14631510227),(1380,34458297014653207179313158),(1381,123708816728209),(1382,616563963369094326633557729446),(1383,1008905284121591904),(1384,139102986576077),(1385,16241279009),(1386,139104933011676),(1387,139103322112205),(1389,14765744211),(1391,133605428519125),(1393,1581113),(1394,2332742055024220923773504356761679),(1395,1589435),(1396,9335079443521531822237),(1397,100616992014382),(1398,124524082295749764014538784),(1399,2028466291749552967052931537059858),(1400,1666466560019808338),(1401,4132543606553617956898),(1403,15705333967),(1404,120960977674453),(1405,14765744203),(1406,124526480408516941180502096),(1407,106390194929469433955590176),(1408,133048558264413),(1409,14697603155),(1410,12953493657),(1411,103371422700298190545748056),(1412,12618090910408166268998),(1413,1540279456911450119),(1414,139104597401773),(1415,8892393620597372199057),(1416,13355924648408021327914),(1417,133050706042994),(1418,9335174029561080512725),(1419,139104597450925),(1420,869296444452053046),(1421,61579966644258),(1422,16980320469),(1423,133051175805042),(1424,1053941280395296874),(1425,8929206035155875692742),(1427,118761684885575),(1429,16711688345),(1430,16174817425),(1431,76473229087284363116740802),(1433,14698561629),(1434,129207382007947),(1436,869295344940548252),(1437,124524082079557739037982752),(1438,8892357587952868163778),(1439,133051175747698),(1441,8892357587952868188354),(1442,1089990971021205705),(1443,8929264583050610270409),(1444,1666466566462398514),(1445,4464548965584940433470),(1446,16617195862012337906097615703833329682),(1447,68917073748281861346967709),(1448,73148646149317541103812746),(1449,599233709292125307270466224332),(1450,626472924513747514806054297794),(1451,133053121708095),(1452,990912329109119178),(1453,31737992514565309171515426),(1454,9335174022963675136194),(1455,76473745663672971553325268),(1456,136905572950073),(1457,9187505488733100589209),(1458,136902151110809),(1459,76171514204269013838307544),(1460,1089994268011929714),(1461,13651730146204790308946),(1462,614090803336724210853124178064),(1463,139104530170037),(1464,1121523865061171353),(1465,139102986543277),(1466,139104932823221),(1467,1090000867967975594),(1468,8929151935878408183889),(1469,981904030141407378),(1470,139104530301109),(1472,1121523865061089449),(1473,9335142493365686681746),(1474,2974031),(1475,1062978719843696715),(1476,10537345171),(1477,16174817455),(1478,299615645461891783585207672888),(1479,279804675603033005060243603490),(1480,12953428113),(1481,1013431424408330294),(1482,13355929156954645700650),(1483,222109201481812),(1484,233651523108934),(1485,188571546370118),(1486,76473450448206100000424093),(1487,13020586122),(1488,1950092726733496362),(1489,1139533865859899488),(1490,8966135548799832473746),(1491,1094498968963571890),(1492,73450582456316567458594962),(1493,119861196963930),(1494,103371201222221288081907776),(1495,12282052694),(1496,1121530462734917785),(1497,3984978645767281836079),(1499,117659959230603),(1500,626472622208523650350869545137),(1501,8117553794562399854738),(1502,202865264681034),(1503,170979964411974),(1504,8412728726288862822557),(1505,1053965470992965738),(1507,13651113095330943262770),(1508,1135012666797334575),(1509,1360182749138649126),(1510,1089970077414260850),(1511,6863008549519725232191),(1512,9150548933144977547322),(1513,1089991520709730487),(1514,129757137600641),(1515,837768498281513018),(1516,1139547061408850093),(1518,1139547061408858292),(1520,105564861513792),(1521,8486466149785069477952),(1522,995415378779332754),(1523,986406528444915883),(1524,1080966727188471920),(1525,1121514518809747640),(1526,9187532497135450030186),(1527,12322906976431257542726),(1528,11745247248),(1529,123708816728212),(1530,12416622749),(1531,1761343),(1532,71637267540893617756922050),(1533,138550680338495),(1534,1089973926577488018),(1535,1139544862251368620),(1536,1974499),(1537,8486321992267675230262),(1538,1135030815786868892),(1539,8855274888140710928435),(1540,8412728724089973784721),(1541,9335115476167445512386),(1543,1896078671618916402),(1545,72846193360509896266252482),(1547,76473745663674069454094493),(1548,13355929156955920621615),(1551,138555109933185),(1552,76473561164692741804105885),(1553,1135035761440448555),(1555,9150422813659485626426),(1556,76468727491683501327499312),(1557,1013431426891563062),(1558,1117015863091470423),(1559,12953510069),(1560,1135020363379122257),(1561,1139539363686260893),(1562,1117015867252736089),(1564,1080981022584717456),(1565,7896134288640320413774),(1566,70428415467721786926940354),(1567,8634085150470546735193),(1568,8929233021562488823895),(1569,8560298174177856389209),(1570,13020651695),(1571,1080994218401956011),(1572,8855364996965891448886),(1573,7121262966551994310710),(1574,1026944424797028509),(1575,68917073743778261719703746),(1576,8412728725739174199490),(1577,4624946526731039330177480918401192),(1578,1139532216457936950),(1579,68917073748282960992985282),(1580,123158188269646),(1581,139103322202314),(1582,12953444497),(1583,1135020365459497041),(1584,113643491624268673533354039),(1586,1135033563759697991),(1589,7600716159787146600519),(1590,1135043460975173737),(1591,299615645461891771488432029721),(1592,8929151952371149840465),(1594,136902151102633),(1596,1139509673785131176),(1598,12618117945200271351833),(1599,136903225057464),(1600,16912629905),(1602,1396179110363332663),(1603,100065759191064),(1605,12282052632),(1606,9335065929972528283816),(1609,927840490828922958),(1610,8486430115490425069607),(1611,1035913679893553191),(1613,1139547611231748280),(1614,12215238719),(1615,5132066196709962170068373419524290),(1617,1139534415615557826),(1618,1139547609419653304),(1619,9335079445721964413084),(1620,9150620988537844391975),(1621,1094502817254269129),(1622,1094495120404390089),(1624,1080969473349263407),(1625,91282533493058972573630511),(1627,138555110088899),(1628,113261912113215),(1629,9150688561780017922200),(1630,6863017558368784269427),(1631,1020120927506570782151277215823),(1633,1914089222441812010),(1634,963229180482502800010052812884),(1636,68917073725759463754014865),(1637,8412728714190879137937),(1638,13577312602188029632529),(1639,8966135553199758000274),(1640,13872496542763753201720),(1641,1121529912375124149),(1642,68917073730263064254103705),(1644,8855401009271242760281),(1645,9187564041576979857602),(1646,1053945128820244618),(1647,8412728728487013359761),(1648,8412728728487013326993),(1649,16711688373),(1650,916111901088998416896095567906),(1651,1139547611231772845),(1652,76473745663674071534739650),(1653,1121531012490952889),(1654,1089998668676251814),(1655,9150404794861318774800),(1656,626472924366146514227314466984),(1657,1139547611030438069),(1659,864787345521254433),(1660,7084198295981418356761),(1662,1360145915297792047),(1663,1026923531458674856),(1664,1008923977161121878),(1665,247617327407619549125874827298),(1666,136904768684089),(1667,1523770),(1668,1693423836756484184),(1669,12550848566),(1670,1135043449901752375),(1675,13208332681419566997542),(1676,15436636262),(1677,9150512902143969075257),(1678,139104060399773),(1680,1080962878159519856),(1681,8892258482369631731728),(1682,1080925488857841736),(1683,9003105606937009922230),(1684,1121529913448792245),(1686,1026919682966642856),(1687,108203104088588605979025455),(1689,896345061117755271947678605359),(1690,1053948423730757738),(1692,886401642303803698614343491631),(1693,8486484108109022879815),(1694,9150639005135377129515),(1695,73450656238788712510881960),(1696,138554572284001),(1697,747786513489713412629932146735),(1698,8855491099955487432747),(1699,1080963428250927248),(1700,8855364976073895190575),(1702,1116978476005138519),(1704,1139544312495554741),(1705,8855301930079440609313),(1707,981883686357368922),(1708,8855473044873370263623),(1710,9150422813660022513722),(1712,1139547609419407541),(1715,1135024764042879065),(1717,136902151053457),(1719,8486186877131357364311),(1722,98967590600860),(1723,16912957503),(1725,7084387477404552478753),(1726,8855504605810728960144),(1727,7896044216647773003834),(1728,963856092365594713),(1729,72543149938050993176117310),(1732,12953510045),(1734,16913326158),(1737,139103322202306),(1738,14429536280),(1739,13087727702),(1740,1139543762806513837),(1741,139104530211029),(1742,11142342386106293936145),(1743,827016490278240978391890845713),(1744,15906685155),(1745,12322934004626561294353),(1746,131951194415216),(1747,827018908129880225243970019415),(1750,963873136876535894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b441e80eb0141 0x251428889a917fa 0x175428a86130c32 0x253c0fb806f01ba) (w 0x230a28ac6ed0af2 0xbcc0298541035a 0x253c0378945060a 0x14540fb8bd501ba)) (q (w 0x87e10f82ec8a83 0x2aac28b82ed89ca 0x145403785e301ba 0x7dc2a08431086e) (w 0x2aa410f45d5929e 0x10dc21885d5060a 0x1bc2f180dd0a82 0x87e28a894f03ee))) (q (q (w 0x80c251830516e9 0x7dc06e84370872 0x10c64a786ed0af2 0x9341f28a190c35) (w 0x1bc4a28b690947 0x29322a0c0dd129e 0x2f0c218854108ea 0x116c235846908c6)) (q (w 0xb240fb80dd043e 0x7da10fc515118a 0x1084285443188ea 0x18b468084d315ca) (w 0xf945ea838b0ace 0x1bc2398bc3049a 0x10c452688c50592 0x14544a7821f0b4a)))) (q (q (q (w 0x180c680456783ee 0x17f4317840f041a 0x186c225842109a6 0x2f0c12683e50a82) (w 0x29342b3845b08c6 0x231410f85a50862 0x3744a786ed0a2a 0xb240fb806f0bc6)) (q (w 0xf942ff837a843f 0x1e643c38d19049a 0xf5c1c588d9072e 0x116c20084370952) (w 0x34435a443188c6 0x10c422d84a308ea 0xb2410f859b08ea 0x128e06e806f03ee))) (q (q (w 0xb2421888a71825 0x10043c3859b08ea 0x87c06e806f03ee 0x37410f8a830946) (w 0x128c3cc8c9e8947 0x11d421884630802 0x7dc164821f0b36 0x304a218c0dd00de)) (q (w 0x10c41cb890311aa 0x87c06e806f0802 0x13944ab443183ee 0x128e239879888c7) (w 0x172449b87870a92 0x100c60981e90f2a 0xf5c14c851709a6 0x18b2231c4630b36))))) (q (q (q (q (w 0xb241f286ad049a 0x7dc2cd806f01a2 0x134c10f83970716 0x1bc06886b501ba) (w 0x11cc35b80dd043e 0x87c218846301a2 0x146406e806f03ee 0x7dc23a843101ba)) (q (w 0x7dc068864483ef 0x7de06e806f043e 0x87e003800b0019 0x1842164c8a7095d) (w 0x178c3d98c590f02 0x37403781f70476 0x3764298b3a80df 0x32cc3ab89130e49))) (q (q (w 0x8ee16a832083ef 0x1092218c84d0001 0x2c5c6494463810e 0x12a641e84db08da) (w 0x145616a806b0f55 0x145628a89b710fd 0x142c28b84371239 0x12bc2318d228a83)) (q (w 0x5bc0c485070d06 0x12ec6498135153a 0x1eb42a084d309ce 0x6f431f89790a2a) (w 0x11e43db870d07ca 0x1ed43d9878108e6 0x12a625487bb107a 0x142c21b8c210d51)))) (q (q (q (w 0x3584649846b0f02 0x9bc58d4515907a 0x18dc0718c1908a2 0x1c322a0c0450c7a) (w 0x1edc1f2854108f2 0x150636b848908e6 0xb2409a85071539 0x25e409585590976)) (q (w 0xf94231863f0cb2 0x14743d984730f6e 0x3a438681bd08d6 0x136c3dd85410e96) (w 0x1ed428a84d309ca 0x1e0441e8d611926 0x11ac60584a88593 0x1e0441e8d611926))) (q (q (w 0x5bc28884370f66 0x1bc23a87670592 0x2ec0a842c988ee 0x11431f862f0822) (w 0x5463dd83e50e96 0x118e25d89790c7d 0x2a743868135037a 0x1edc1f2815101d2)) (q (w 0x624288842108e6 0x324c3da82c90d06 0x1eec269883d1ac2 0x11d43b3851509b6) (w 0x259a0a8c47700de 0x12ec269850f02de 0x6ec31f89790272 0x11dc0a887670e5a)))))) (q (q (q (q (q (w 0x3842b842c980de 0x1ed423c81af0e1a 0x1d9c39681bb00de 0xb243a5847502a2) (w 0x65a164c4770f76 0x158426d83d9162e 0xb220cbc47702a2 0x18d40cb87bb07ca)) (q (w 0x11d423b87b50882 0x65c23987b6832f 0x764287419788ee 0x214c30542c989ce) (w 0x82c20743d98936 0x12a668d87668417 0x13ea28ac11b0931 0x13ee29380dd12d6))) (q (q (w 0x1ba2a0c5c70641 0x45c06e454983a6 0x15e61d588dc8acf 0x18f22cdc9f50515) (w 0x87428845a58d82 0x17565118526843b 0x28d22f1cd2d035d 0x3122fec717139e)) (q (w 0x17fe3c2858715ce 0x6960d2819f0db5 0x149a309c18d1a51 0x2d8c2b046199396) (w 0x188615883ce8c37 0x2364316c363115d 0xa940a1464599c2 0x1b062698bc68d3b)))) (q (q (q (w 0x175236dc5b710b5 0x156425745d5849a 0x150e2a187268ddb 0x1c9237ec3ab0d41) (w 0x23ca3b1c045021a 0x177e084810b0bbe 0x1dca127c26b049d 0xcc42d14771953e)) (q (w 0xa0428e47858656 0x1f1e36d83368f67 0xa76151829d0b45 0x7540e980d71a59) (w 0x1f460ea806e8547 0x1fde1068a7d10b5 0x332420c2c11411 0x30420a484d94e2))) (q (q (w 0x35c690485787d6 0x146c0e981d502b2 0x208c03783ab0af2 0x27022bcc7ed0d72) (w 0x120c019487d869e 0xca450d840e9117 0xf9431f87f70c5e 0x1864228488f841a)) (q (w 0x1d7c0b987448c33 0x41608b81049123 0x77c0f1844b0f2d 0x229e54988269127) (w 0x1d7440c80e31249 0x23165de84989187 0x74c06b81591799 0x1d4c0da48d583aa))))) (q (q (q (q (w 0x74c4c382a291ef 0xb9c1eb48f9835e 0x24f615181ae922b 0x2cba49fc1d302a6) (w 0x2b9a1b1c35d06c6 0x273421d49438f0e 0x170c4c086e105aa 0x18f431f894b932a)) (q (w 0x17640508167026a 0x16ca4a7c147028a 0x34622d8c5b11296 0xaa42d889890906) (w 0x2fc436c84790bce 0x4d40de896113c2 0x51c2ec80a102ce 0x16c60a288cb175e))) (q (q (w 0xf7c190829518d5 0xcd430f878b0b8e 0xf941de84bf0652 0x16c44a7429585aa) (w 0x1bc45c88549077b 0x120c2408435006e 0x1b8414a8d19083e 0x59c09f81351302)) (q (w 0x51c2ec80a302d6 0x51405081e50c66 0xef20f2cbaf1916 0x143421e89d700de) (w 0x17044ca84bd09a6 0x1b6401b820d0642 0x4d423d847d0b5a 0x1b8416a81f102ce)))) (q (q (q (w 0x2ebc0a385d91302 0x18a4050847f08e6 0x12ea0f2c14503ca 0xf94231429592f2) (w 0x1ed42e587aa877b 0x107e3d687bb0f6e 0x191a21ac9630fd1 0x2c0c18e4463866a)) (q (w 0x16c631f85c307a2 0x164e4e78acb0b25 0x1da211dc20d0475 0xe9c5b945b3975a) (w 0x11a415f84ae8c67 0x90403a89fb003a 0x226c378401d81be 0x1f7c5e387da80eb))) (q (q (w 0x9065e386b681bf 0x4fc02f81450625 0x213c38842bf8d7e 0x1c7c387871b0e32) (w 0x1c460de8a008de3 0x1c6633287f70cb5 0x1c4438dcba10ab5 0x3cc23a8bd30de2)) (q (w 0x7408981af01c2 0x20f4037850d0652 0xafc07581b10872 0x4d44b4847900d6) (w 0x1c0b58167028e 0xc40f2401d83ca 0x1bc388885a81d7 0xafe66c87ec81e7))))))) (q (q (q (q (q (q (w 0x121a286c16714e9 0x32c00e8007188a 0x51c1f981e50a1a 0x2b3403a40cb80d6) (w 0x14364f68ccc80eb 0x1f643da86650876 0x199a378c7731022 0x2194666840f07ca)) (q (w 0x8342e28a0112d6 0x226e0378a3d0fee 0x226c3d6884f0f6d 0x19ac2868314909f) (w 0x213c3dd87df0ef2 0xb5406f450d8de2 0x214424340df897a 0x876003821d19da))) (q (q (w 0x182c287861711fd 0x256c3788ccd0652 0x203c40887b50cca 0x257c0f244bd8ee6) (w 0x193c666870c8c2f 0x18f43888a010c2e 0x37c30e899512d6 0x1084037802709a6)) (q (w 0x3ac4b480cb043a 0x5ac0f2801d00d6 0x185e0a3813502ce 0x185c28783290a19) (w 0x1ac10e8421097a 0x9c4b480cb02d6 0x59c00e80eb03ca 0x223a286c135028e)))) (q (q (q (w 0x205c38e87b90e22 0x12f4037850d17d2 0x5ac035821d0842 0x79401389690196) (w 0x51c0b3801d01d6 0x16bc19b450d826a 0x1de43358c71199a 0x20643dd87df103e)) (q (w 0x108401384bd0a1a 0x3ac4b480cb043a 0x5ac0f2801d00d6 0x1d409a814702ce) (w 0x1ac075896907e6 0x4fc0b3816b03ca 0xaa45de4075828e 0x1f0432d824d199a))) (q (q (w 0x1f2c3e687690f56 0x32c10e842100ea 0x51c075802712d2 0x1ac00e816b02ce) (w 0x2f4c0f28a5d03ca 0xbca00ec14700d6 0x2f244114075860e 0x3ae1ad8ca48197)) (q (w 0x4fe27481b90fd9 0x267c452852b0ea1 0x15340d887be828f 0x796154828c82d7) (w 0x11b210ec22b0859 0x5060a084df099a 0xc1e0c483650a21 0xc7a1f9c4750f39))))) (q (q (q (q (w 0x56c65c446d866a 0x43438244bd890a 0x1140ad81c3097a 0x6b40a289e0897b) (w 0x1c0c38680450e0a 0xc446744cd897a 0x740d644df8e96 0x11403284df09d3)) (q (w 0x1d8c38885230012 0x22aa266c4bd099a 0x133225ec4cd097a 0x1e0442844df890a) (w 0x133425e80450e96 0x136c01444bd89be 0x34842948a6c899b 0x143660f800889bf))) (q (q (w 0x152c4a98c2f0dcd 0x14a435c454d8362 0xb3406645af8d7a 0x28c0f48a628c2f) (w 0x172c3b5461d813e 0x1dd43b987690ef2 0x1dcc1de87788c9f 0x2e0a1dec06f0eea)) (q (w 0x304a32dc3831352 0x6ca378c39713fa 0xe14012851b098a 0xc6a012c3970706) (w 0x740b647058666 0x205c3768666803b 0x5b63cc8117022a 0x215230bc20d0c2d)))) (q (q (q (w 0x2922186c3db061a 0x45c6a246ed8756 0x1c76528806e8e1b 0x131a3b4c3491085) (w 0x6c40cb47ab89b6 0x5ae0b5806e832f 0xf72421ca6b00dd 0x70c29c484f8756)) (q (w 0x188629786208a73 0x1a722a6c54d00dd 0x14ac031469d8a5e 0x7fe0ff89dc80c7) (w 0x412428c52f15d9 0x11e44454105837a 0x222e5408a9490ab 0x30f2447c3ff16cd))) (q (q (w 0x23ac605489b9502 0x22ae5c684bc914b 0x1f9a47fc4bd1a85 0x11445f47e783f2) (w 0xb660f482d8917f 0x21c24a5c3f715e5 0x78417c48718a52 0xef650083bc85f3)) (q (w 0x15d21e2c5330789 0x2a0403b45759402 0x5b6089816c80ef 0x3b2176c50505d9) (w 0x14b403c40ed8782 0xf0642185cc80f3 0x7fa031c4f100c5 0x14a451641ff83e6)))))) (q (q (q (q (q (w 0x15c60e185708a5b 0x33c23f3c1f50fcd 0x14bc20d484382fa 0x253e1ea89e28837) (w 0xbb20b6c7fb02d9 0x13c407642ed89b6 0x255e242800081db 0x104210ac40b0429)) (q (w 0x2fe41c2496187ee 0x42a3d9c3970f66 0x1bc24b1c44f0bf6 0x153400442df85be) (w 0x2534004450d8a1a 0xba42bc450d8a1a 0x242c57c8b3c85d3 0x34ec3e0454d9206))) (q (q (w 0x2ce22cdc59b051a 0x33fa2a5c9530a96 0x36242a546f191d6 0x1f746d187d88a97) (w 0x7524c3c7c10cba 0x26a646e83a31772 0x74c06b88dd09bd 0x30bc28683ab03aa)) (q (w 0x14362a580090b9a 0x26b63ad85290ebd 0x152c004850d0b5d 0x20b40844009948e) (w 0x152e36d8da28a1b 0x1f8a416c6db0b35 0x26224dbc81d049a 0x197a4a0c20d1282)))) (q (q (q (w 0x37c4ad49c1822a 0x50a06fc5a5132a 0x1d424adc3171ace 0x137410c49cd9af6) (w 0x19ec0bb875e8433 0x27760ba885893af 0x13ea4f1c9db1701 0x224439249ed8236)) (q (w 0x1ddc0b988209123 0x106c41049f58e7a 0x282e45a885a93f7 0x299c0dc4a13944e) (w 0x38c58841b98516 0x2c445c2828e9433 0x288e213894a9437 0x2572516c20d0199))) (q (q (w 0xc822f6c28d0bda 0x1ee2484c1651212 0x6c02d4a2f9ab2 0x16e5b18b708037) (w 0x2472062c5870189 0xb3418e458791d6 0x84e10986ae948f 0x292e3bb82a50ecd)) (q (w 0x1d6a185c30b118d 0x78c56448c7854a 0x77c1284a4d8136 0x2946144825184da) (w 0xb0e2d482c30b25 0x33222c9c0e11621 0x29565658c5113fa 0x227e1a8889f00ed))))) (q (q (q (q (w 0x644539801b11b1 0xe8c1d580af0162 0x2f644d4401b874e 0x29760598397003e) (w 0x147a531c11913c9 0x12b421e4a6799d6 0x26c440d44ad847a 0x1a9a4d8c7750e76)) (q (w 0xe9c05a82030756 0x29ae21982430746 0x2b453584ad07bd 0x29ae59187ce895b) (w 0x3fc55482e70485 0x4e44be890494eb 0x134c02286ad0d42 0xe5c1d5816f0a16))) (q (q (w 0x74c00484ad0486 0x4e42d2497d94ea 0xeac35686a105aa 0x14642698243072e) (w 0x29f6037804501fe 0x19c4170852501b9 0x2d408986a70d4a 0x1bc02282430756)) (q (w 0x29f4288816f060e 0xc1e53a897d095a 0x90c1d581af0d45 0x312183c30701f6) (w 0xc1e07d8307035e 0x2c8c46c823507bd 0x2aa418383170b92 0xe5c1d180ff016a)))) (q (q (q (w 0x13ac28c43078486 0x3fc12183a3060e 0xae400f40ff8166 0xe9c05a8a8101fe) (w 0x149a07fc243072e 0x93414542439732 0x8341f28a9e895b 0xeac3598ca68a4b)) (q (w 0x7541838a3692fb 0x10253ac0090166 0x236200cc12d0032 0x136c06d40418866) (w 0x29f607187b681b7 0x26b41fe82e9117d 0x2451b4417882e 0x1a1c0b8876a9507))) (q (q (w 0x146c0ac8a82950b 0x36e06d89469527 0x1de440f8ccd0cd5 0x149c4e5844a928f) (w 0x1bc3b58775049a 0x14561548514952b 0x1f7440b85cb101d 0x126254ec7cd103e)) (q (w 0x13a45ee4aa3822e 0x1f62249c0b30926 0x1f843ed87c10a4a 0xb544c585a489d3) (w 0x124e52b84928f83 0x103a4c5c0090219 0x2435240118022 0x2a960ba81770d42)))))))) (q (q (q (q (q (q (q (w 0x27ee3de89fb0fe1 0x19b24f9c9f3003d 0x19c255bc7f1011a 0x9cc2254aa5954a) (w 0xeb4543426b84d6 0x2b26693850e950f 0x19c4357808b0d49 0x1d641f28756959b)) (q (w 0x2b76601873a95b3 0x14e2570c33310b9 0x273c1ee4ae581c6 0x2bce2db828e95db) (w 0x18fc224862f1235 0x83436d828f0ae2 0x1bc5f182428893 0x18b450442439402))) (q (q (w 0x1dd4126824295eb 0x27fc1b442438ed6 0x186e26d861b0ac2 0x2be6153808910b9) (w 0x16aa58bc0091195 0x14b22d5c3f904de 0x44c06e4b2582ee 0x10bc37c83da9653)) (q (w 0x37e06f863c885f 0x2cc633285cb0ccd 0x372405c8eb1015 0x31bc34449e793ce) (w 0x21e61398878966f 0x40259cc5c70639 0x1dda59dc1cf0226 0x2d063b68655046e)))) (q (q (q (w 0x2d9e037852b1a69 0x26d25b4c0270be9 0x45c0e2871109f6 0x2dce03285f489f7) (w 0x22de43d88b70d39 0x2dfe1ee8cd507b5 0x127e35386b3093d 0xc7c10684750d69)) (q (w 0x11e434f4b818b8e 0x1a8423a86b5017e 0x2e042bf81630012 0x1af40ba84770d52) (w 0x2435085230362 0x127a2bfc32900de 0x19c234fc71712fa 0x33a42d7869f0afe))) (q (q (w 0xdea2bfc6a70d66 0xe2c2e786b7049a 0x127c2e084730d52 0x1aec16a843b08ee) (w 0x127e35683290afe 0xa064fe82810de9 0x1a9c359849f0d56 0x127c1cb854c893f)) (q (w 0xe9c5688b5c893f 0x1acc24f85af13fe 0x19c304449f8d4e 0x170643986088aff) (w 0x173e333811b0ee9 0x19c6ca80890019 0x1aae1a883de8d3f 0xc9a149c2931115))))) (q (q (q (q (w 0x8664ed82030432 0x233a193cd6f0fd1 0x2e060328873805e 0xf2559cab30ec5) (w 0x14dc3f84015802a 0x337a01ec7330d12 0x6b43ae4b838756 0xbc2ec4b85808a)) (q (w 0x2e14022875d028a 0x2439f414596ae 0x51438f81c30e22 0x6b4401893e828b) (w 0xf6c53289fe927f 0x2e1667182a296af 0x1c744128ab10fdd 0x2ac63d088030a52))) (q (q (w 0x156a46ac8d50a35 0xeac46a4b8d828a 0x1fbc41386bb12a6 0xb9c28e4bad8e3a) (w 0x64c0c68bcc976b 0x2ed65da846703a6 0x1eec6388113117d 0x2f3455881d51722)) (q (w 0x20640e98193031a 0x207c2948825176a 0x1c743f78827175a 0x1f7c49f875d0e3e) (w 0x2e342a38886975b 0x14ec2af4887828a 0x156c2a38109017a 0x28ce5198162976b)))) (q (q (q (w 0x44c0eb816f12ce 0x1bdc2ad8581176a 0x1cfc0a288010f3e 0x1d745d687df0012) (w 0x23525d6c71f127e 0x1514413838b11ba 0x2ed60a2871d15a6 0xa942618b2d103d)) (q (w 0x207a5dac285176a 0x282451a4bb988e6 0x200c4714a358e2e 0x22c466d48e38f42) (w 0x1fbc47188269163 0x1eea471cbad176a 0x2ef64718bb588fa 0x1d7408c8ab1110d))) (q (q (w 0x11dc40f48879032 0x1c7c5de88871563 0x221e47187bb127e 0x209c1d08b9111a9) (w 0x2eb4443866b0d76 0x17401885d8910f 0x1c7c0a285668bb3 0x5dc045806f11ab)) (q (w 0x282a471c8870ef2 0x24fe443806f028a 0x260c180822b1445 0xc6c0a1827110b2) (w 0x5143cf86f7127e 0x1de40bb808b00de 0x1a544718345110e 0x2186428886091c7)))))) (q (q (q (q (q (w 0xf44429833f0686 0x20043cf86f7022e 0x22c037871f028a 0x24fe44387790d2a) (w 0x340a505c6f70a7d 0xf442a2833f0686 0x1bdc23b87bb1447 0x1bc0a288010f3e)) (q (w 0x221c3bc86950116 0x1d7249fc93f103e 0x113c07080e3035e 0xd0c1c8826d04ea) (w 0x1a54400879f067e 0x149c4e5893f06e6 0x1bc0a2871f1032 0x22345e6426d910e))) (q (q (w 0x1cfc41e88271ac2 0x209423a88110ae2 0x1bc38f881901c6 0x1bd44134275910e) (w 0x1aec5ce8826907b 0x1e84401834b06aa 0x209c0e0851a8697 0x230c39f816f0176)) (q (w 0x22c0a288df039e 0x1bc5c685950ef2 0x7060cf871f110e 0x209c58e847716a5) (w 0x209413a834b107a 0x1f3c4f1865a84eb 0xe0c23482cd145a 0x22345e68439095e)))) (q (q (q (w 0x209c5ba84770f76 0x200c08984751022 0x216c2e388250f42 0x217414c82750eba) (w 0x1de4045806f028a 0x24921a5c38b110e 0x5bc00e80bb0b0a 0xd2c46f81cf0e7e)) (q (w 0x51413682750eba 0x1de4045893f0716 0x165447188250d2a 0x1c7c443806f171a) (w 0x6a45dd41cf88e6 0x2ec3dd892501c2 0xe2c580801d152e 0x149c4b58779022e))) (q (q (w 0x221c03781450e3e 0x2a6420d8bb48353 0x6a43ae81c10a7e 0x237c428816f0e7e) (w 0x207c08b856710a6 0x20043cf86f7039e 0x22c037871f028a 0x209444387790d2a)) (q (w 0x6a649f838b11c6 0x167c54c82a110b9 0x706045855f0a7e 0x5c40e7c5671561) (w 0x1bc0a287790e3e 0xe3c0e087bb110e 0x20043cf86f7071a 0x1bc3bc808b028a))))) (q (q (q (q (w 0x1bdc51141c1910e 0x22c0a288010f3e 0x221c03787790d2a 0xca40cb882684db) (w 0xf0c4e883d1104a 0x1c7c0b88567103e 0x1bc3bc808b028a 0x1f7c0e0826d110e)) (q (w 0x2e3a0e0c1a90d2a 0xf4442e838d071e 0x1e7c37b8477103e 0x22c03781451002) (w 0x9b63ef88870ef2 0x1bdc08b885310c1 0x1c7c0a288010f3e 0x221c3bc808b00de))) (q (q (w 0x209a13ac343067e 0x209413a881f02a2 0xa141368329068a 0x1cfc0d488870d2a) (w 0xa842d141518382 0x2a641e8885d071a 0x70642d88b515fe 0x5143cf88011416)) (q (w 0x5443dd87df00de 0x1de434a808b0352 0xd142cc4151910e 0x3720d4c08b02ee) (w 0x1de408a806f028a 0x31a136c71f110e 0x1ac2b187cf1312 0x239429e80150212)))) (q (q (q (w 0x216c29385510b6e 0x1eec13681710e7e 0x51440086f708fa 0x21c38f811500de) (w 0x221c3bc86950cd6 0x546388bb8802b 0x2b4c46a401588fa 0x207c443806f0ef2)) (q (w 0x19458940c788e6 0x31c0b8873f04db 0x221c3bc8695002a 0x38c0e3871a802b) (w 0x20640a2806f0eba 0x221c3bc871f002a 0x151c0a28108802b 0x2ec38f806f171a))) (q (q (w 0x1cfc0b78015003a 0x1a540bb882502e2 0x19aa00ac8870ef2 0x1cfc00a811504da) (w 0x221c3bc871f02e2 0x19c3e740158d2a 0xca44088b130fee 0x207c16383df08ea)) (q (w 0x544ba85670cd6 0x2e342ca877915a6 0x514443806f0e3e 0x73a00ac1510fde) (w 0x1bc3bc8ad3028a 0x209200ec71f110e 0x1eec00e8177157e 0x1a540a887ef002a))))))) (q (q (q (q (q (q (w 0x209a00ac8870ef2 0x200c4ba866b0c8a 0x543bc871f0f42 0x1bc0a288530b1a) (w 0x5200ecad3110e 0x20940b9873f00be 0x7600e88870ef2 0x741b28a5307b5)) (q (w 0xccc18f401d802a 0x2d6c1ec40c7841a 0x73e58f801482a3 0x188411b82fd02a1) (w 0x176c08a82b110a2 0xb641c1415190a6 0x1f3a11bc51d08d2 0x20ec199873f00d6))) (q (q (w 0xe2c1948237104a 0x454401854510ba 0x10940a8881f02de 0x1fbc56981cf0cd6) (w 0x221c0378779003a 0x1e7c40081450e3e 0x130a11bc8270dee 0x1fbc0e782370bb2)) (q (w 0x12b200ac015003a 0x743f787bb0986 0x216c2db81cf0fbe 0x514443806f002a) (w 0x54440f881908ee 0x514400879f0dee 0x2b4c3f7806f0e3e 0x19ac4438779003a)))) (q (q (q (w 0x2c045514015839e 0xac442985450c16 0x19ac00a8473103e 0x743f78ad3039e) (w 0x1c7c443806f0ef2 0x7623f8015828a 0x54600a802f167d 0x520e7c479103d)) (q (w 0x5d40b14237890a 0x9d619d831e84db 0x1aec3d088031705 0x51406e811b0cd6) (w 0xdd414442d98a62 0x1eec44b8b228697 0x542418485162a 0xd143e7882506e6))) (q (q (w 0x20640a886951882 0x16d41e18827003a 0x51442e83290a4e 0x5462448ad30e3a) (w 0xb74431840714fd 0x8941c842dd88ba 0x34c17e88010f3e 0x1eec16e838b10ba)) (q (w 0x1f7c2418811090a 0x151440c801502a2 0x149c2da89cb15a6 0x51438e88530c16) (w 0x11e400a40d3803a 0x207a069c0d3103e 0x5423c848516f2 0x120c00a40d381a6))))) (q (q (q (q (w 0xd9445383da82a3 0x209406e81710d2a 0x5140e2883b00de 0xb7606987ef15a6) (w 0x1e8425588a5104d 0xc543ef440783aa 0xadc5a1854d0f9e 0xca40a887a11006)) (q (w 0x10e606987ef07b6 0x209436a82571305 0x1fbc0a2835b06ba 0xca4037815101a6) (w 0x19ac08d82dc8987 0x10e440f84c31812 0x200c41388d907b6 0x56c06987ef0f42))) (q (q (w 0x1bc42d85c70ef2 0x1aea16ec145080e 0xb743d0880315da 0x29aa16ec0d30fde) (w 0x54440887df066e 0x209c1738a48880f 0x7406987ef05ba 0x20945928694803b)) (q (w 0x1e8440189ff14e6 0x204406987ef028a 0x1cfc004877902a2 0x229216ec329003a) (w 0x12640b7845b18fe 0x1de456987a101ba 0x1bc429860b0532 0x51400e873f0012)))) (q (q (q (w 0x30241ad8b1485cf 0x200c173811b0cd6 0x54406987ef0f42 0x7439f80090ef2) (w 0x5dc16c42e78912 0x1b544a386450d2a 0x200c24482e7104a 0x182c3bc8ad30f42)) (q (w 0x1bc06987ef10a6 0x51400e873f0012 0x73c0a882370f76 0x2b4c16c42e7802a) (w 0x243bc80d30fde 0x1a5216cc01d0e7e 0x108c0bb89470c8a 0x34c3f787a11006))) (q (q (w 0x243bc81511022 0x8dc3dd801d0e7e 0x9144fb435b8912 0x83419b82890fbe) (w 0x1e8440183510f9e 0x54440882370f76 0x1fbc00a847f1032 0x8e4203415181a6)) (q (w 0xf5c28888d9072e 0x3ac23f881902a2 0xb640b7835b104a 0x1fbc00a87a11006) (w 0x214c30582e701a6 0x24037885b0b6e 0x8dc3dd801d0e7e 0x7600a81cf028a)))))) (q (q (q (q (q (w 0xb9c06989150fdd 0x7f41d38200828b 0x1e844018c7105ba 0x7411b80d30fde) (w 0x209c00a81cf028a 0x242418706802b 0x34e6588cfc803b 0x6fc492848f1635)) (q (w 0x1864137852710ca 0x2cbc34c414587ca 0xd241a786810d1a 0x73e436886882a3) (w 0xd3c46c84bd0652 0x1a3434184770d26 0x1a3c1a886970d02 0x80634184810d32))) (q (q (w 0x26fc462824d0d0d 0x191c26281190552 0x299422d827b035a 0x1a6446c88f10a3a) (w 0x1a44340868d0012 0x1a5c34985290cee 0xaa44ec88c4846f 0x2b2c3384239822e)) (q (w 0x14a412682390c8e 0x9466e42398cfa 0x236431982390d0e 0x1a4c33b86910d2e) (w 0x5442418475046e 0x1a3434089fd0402 0x9634c8351069e 0x1a3434087b30d31)))) (q (q (q (w 0xaa408c88be846f 0x120c33b86f50d26 0x19ec0a886910402 0x191c11b8687004a) (w 0x1a0446c89fd14ca 0x9634c834f0d1a 0xca434c88d9039d 0x1a4c3468681069e)) (q (w 0x9434783510d2e 0x6ec4c5867c804b 0x19e20a8c0450cf6 0x96012815100d6) (w 0x1a0434689490d31 0x1a3434089fd004a 0x1b6c5f74025869e 0x73e31286c282a3))) (q (q (w 0x9434c80d10ce1 0x2b540208944804b 0x8066568a088083 0x1b3c53a82c90de1) (w 0x80400f4237970a 0xe7454882ca8403 0x2c3431a423984fa 0x10426d80db1592)) (q (w 0x1a0a137ccd30012 0x83c14642c9805a 0xcac1e3837b14d2 0x262216cc3310792) (w 0xb7642d85b70792 0x91a173c34b0795 0x1574147824d10ae 0xb9c150829b1256))))) (q (q (q (q (w 0x3cc29388b510ca 0x83416782d50e22 0xd2601580c8848f 0x19dc07985b7048d) (w 0x1a2c33f86730692 0x91e34481c50a66 0x1a141a5c02709d9 0x91e0648247069f)) (q (w 0xd244f882dd069d 0x1a240e28533048e 0xd2c06442478192 0xe3c14d83ca85bb) (w 0x83c18c8a710693 0x14cc3458673040e 0xf24585884c8633 0xa6e14482a10536))) (q (q (w 0xa6c126847b0d21 0x176c2db85c70632 0x19cc643885310b6 0x1a3c34485330d16) (w 0x91e16e8685048e 0xc7214dc06508a5 0x16dc2e385d305b2 0x1a1433a885b0086)) (q (w 0x321c34586730696 0x259a16cc5330536 0xbcc5f58139133a 0x2ba41d68157002a) (w 0x20c189807d003e 0x1a3416c8003176e 0x19e429981c50d02 0xa141b9829b190e)))) (q (q (q (w 0x91c3408ae7139a 0x1a240e286710536 0x5203ec6990192 0x1f4164415788ae) (w 0x16f434c407d8192 0x19c403e8687048f 0xb265d380148537 0xb6609c8adb0b49)) (q (w 0x1a24123834b0f89 0x1cf42978732848f 0xc66475893c85bb 0x6b418c815303a5) (w 0x1f7429787d48633 0x1fb453187ae869f 0x1c4c3f487330cbe 0x2444a435b827e))) (q (q (w 0x2fc0ba868e873b 0x108c01e43c79952 0x1fc449987e90fda 0xa9c537403d929a) (w 0x5545ff43c9841a 0x50a0aac1ad0c86 0xcec3f044078a56 0xc7c19082d50d0e)) (q (w 0x351429788848873 0x51e4c781470362 0x16a2229c52f16cd 0x34d222bc3a51476) (w 0x1842261c06f09e2 0x153430842818502 0x2efc0b144c5872e 0x11d440680bf041a))))))))) (q (q (q (q (q (q (q (q (w 0xa043db8329034a 0x148c0ba84770c22 0x1e6403780090e76 0x13b622987eb0ff6) (w 0x1c5c30888d912a9 0x308c27686910a63 0x1e6408184c3133e 0x205c22987eb0ff6)) (q (w 0x299a261c0e1035e 0x29d40ea8d7d07aa 0x15240c98bed1722 0x1fec5ae806f0206) (w 0x20743cc848907fa 0x2cac22987eb0986 0x1bc261848907fa 0x1bc0a38c2287fb))) (q (q (w 0xb540d241478206 0x2fc23a87568987 0x12b42dc858102c6 0xa641ae867b02ea) (w 0x184429183dd167a 0x13143a784770e96 0xda1aec7490eaa 0xd72276c009176e)) (q (w 0x40c4cf89ad02f6 0x38c03780090bee 0xb54369417b87fa 0x25145918015034a) (w 0xf543a7823d046a 0xe2c1cb83a311b2 0x8d614c87550e92 0x1d3c25689170875)))) (q (q (q (w 0x6945558015070a 0xca41a8886b04fe 0x29241ed8c390596 0x1d2c14c823516ae) (w 0x5ec0d888a116ba 0x1bc00487490eaa 0x3840d783fd01c6 0x8d600f8b4282f7)) (q (w 0xd7605b80b10e01 0xff61ff847500ed 0xffe03780090e85 0x5ee0bd85851845) (w 0x3840bd81af028d 0x1cf42948740828f 0x1faa0bdc06f0012 0x54c63c445388a6))) (q (q (w 0x1bc097812903a6 0x4bc0a987008a67 0x14cc0e9806f0252 0x6bc480453380de) (w 0x1bc0e983c101f6 0xc6403745338a66 0x14cc03781d31202 0x20ac23b801e8a67)) (q (w 0x14ce29987d08a9b 0x14ae3a8852b0ebd 0x15460378877183d 0x158e0378ce3183d) (w 0x1bc2a889530e01 0x8d40d245518ac6 0xa3c1f2820d002a 0x241b9824d1622))))) (q (q (q (q (w 0x26240d2423580de 0x241ee8b430532 0x134400a456380de 0x246c16683e50b0b) (w 0x314419481a5145a 0x158c420839507be 0x11dc3df82350fc6 0x18dc2e1862f0b6e)) (q (w 0x14e42b6856f0ae6 0x14cc0048635102a 0x1ea40a385510226 0x1f44094835d07fe) (w 0x8d623a881d00de 0x10321aec4770f01 0x13b21cac2350756 0xb1c140861114e6))) (q (q (w 0x1bc23b83dd0576 0xe54485835d0206 0x5640e842bb846a 0x254c0c586e6872b) (w 0x103603781b103a6 0x5ae15d847702d5 0x75215dc5b71311 0x11322a8c06f025e)) (q (w 0x2fc1f2810b0bf6 0x129c0ea45638a46 0xb3419044a780de 0x24a437384e3099e) (w 0x69410685bf0842 0x170c31788d3174e 0x258c00a856f049a 0x259405f85630216)))) (q (q (q (w 0x14cc0a385230c6a 0x244a8845302d6 0x8d403781b10aa2 0xb541bd44a7894e) (w 0x129e23a84a6899f 0x134c0d6823f0a55 0x11d44b283e50a32 0x244a884530a66)) (q (w 0x2df400a81470226 0x129c22d81290dce 0x8d403781b10aa2 0x14641ca86e6847f) (w 0x12c403781b11b32 0x26bc2068972872b 0xe5400a8b7d0dce 0x1544253845b047e))) (q (q (w 0x1bc11a81b10012 0xeac40387d0847f 0xe56037851d16fa 0x2ecc1268c5b1aad) (w 0x2c840028bd704ca 0x12841ca4005850a 0x9963e88235047e 0x2c1427686a70501)) (q (w 0x142558285109e 0x44c0818533035a 0x100422d846b08d2 0x5ac11f87d10262) (w 0x74a002c06f046a 0x13cc28c84eb07de 0x1bc11a823f0362 0x240a002c265000a)))))) (q (q (q (q (q (w 0x4bc3e8416b872e 0x1aba002c06f000a 0x14bc3a8412f8a5e 0x4bc35c42358eb6) (w 0x23045718160825f 0x2400282dd0ade 0x51c291810700de 0x133400a82350272)) (q (w 0x14004894d05ba 0x14cc3e881ad0226 0x133400a423f80de 0x235c20b81fa84cb) (w 0x49c46e8259072e 0x2426f819b1352 0x1bc1e18113000a 0x2e4629419b81ae))) (q (q (w 0x139428483df060e 0x74c06b81590336 0x1f4401481ad047e 0x14cc081806f11d6) (w 0xf040e94029800a 0x8fe002806f0337 0x223c47a820109d9 0x141c1ef83db0622)) (q (w 0x1ea408184030a12 0x49c43a85cd1656 0x14014823f03a6 0x28c40b0439580de) (w 0x20ac11c420f841e 0x17341a883df07b6 0x83c0d243ef90ea 0x1d844db820507de)))) (q (q (q (w 0x148c0ef857903ca 0x20241ff806f0012 0xa14002866f1a82 0x113c2488578841f) (w 0x35040a3820f0516 0x1d6a107c005103a 0x6fc4d185630916 0x205426480bf002a)) (q (w 0x83c3df84810c6a 0x6ac0e9816f072a 0x16dc11f80fb024e 0x15cc31b88c10c5e) (w 0x44c083856d0ade 0xffc29981470a46 0x14014881d00de 0x1612002c06f03aa))) (q (q (w 0xa616683e3096e 0x51e690852f159d 0x51a0d5c8eb1141 0x4b60378127025a) (w 0x299c18383ab093d 0x6fe06b8d7d0266 0x1722107c3a1025d 0x2d5a11fc1a506a2)) (q (w 0x74a183cb5d0bf2 0x1e2a0dfc1d5037e 0x137a1cac79d0a5e 0x2c605b80b1016a) (w 0x24221f7c3990105 0x8fc291820d05aa 0x5ac09c80bf0f0e 0x1ea400a87950f02))))) (q (q (q (q (w 0x1114268847b08fa 0x7a40f580050e92 0x1bc004872b0016 0x7c41a8888a847f) (w 0xc643d443ff83d2 0x13b211fc06f047e 0x40c1e0806f1722 0x1524002847d062e)) (q (w 0x80411e8a408783 0xf7c23e87e700ee 0x100e1a8847b07b6 0xdf420183c10349) (w 0x8fc002806f0012 0xc1c08181be86fb 0x23ac037837d047e 0x6fe002847306fa))) (q (q (w 0x140df84730b99 0xdf62398004847f 0x6fc1e0c3ab0b5d 0x32ea201c23f06fa) (w 0x2994524851b13fa 0x2dc0df840307b6 0x1f44081837d1a8e 0x14a43ce40b7847e)) (q (w 0x6fc1be80b70f4a 0x14a4251879c816f 0x146a11fc4410f4a 0x2dc51b43c18782) (w 0x2de0378009037e 0x1bc00d836307b5 0x8fc05b80b10b9a 0x29740d2401b800a)))) (q (q (q (w 0x4cc6be89e50a3a 0x1f4408180090226 0xba40bd89c90036 0x191403788d703f6) (w 0x8fc05b80b10b9a 0x1423d83c3000a 0x1bc05b8b2b06fa 0x64c0c681468037)) (q (w 0x7c55540b180de 0x144406c8146816f 0x2c44ed80d98346 0x14200846708ca) (w 0x6c1be839510ea 0x2c406c887482f7 0x14741d7812e81b3 0x2c44b480d913b6))) (q (q (w 0x6c1be8875072a 0x16c51c412f82f6 0x276c1d980751136 0x2ddc13182790006) (w 0x2c3407d851d09ca 0x2dc09780b3016a 0x11f423d87d102f6 0x1443a839500de)) (q (w 0x147202dc37d0036 0x2c405bc467041e 0x16c002887503a2 0x4be037801b06fa) (w 0x3ec5bb8261006d 0x2474096835501b2 0x146428e8aa909ce 0x11f4475812f02f6))))))) (q (q (q (q (q (q (w 0x21d41ca810300b6 0x16e002801b06fa 0xdf443a80b70009 0x3ec5bb40b78036) (w 0x174c1bd824503aa 0xd3c16a89050c3e 0x147400a838b016e 0x2c3423384d309b6)) (q (w 0x240d2800505ba 0x21d402d8319046a 0x16e1be801b00de 0xdf402d80b103a5) (w 0x253202dc06f0036 0x1400d805b08e6 0x423c894c800b 0x74a00dc523000a))) (q (q (w 0x47409084df02b2 0x1400087d1024a 0x6c1e0806f0a46 0x1400087d1024a) (w 0x33ca00dc06f0a46 0x31d4646805b8362 0x148c00280010036 0x4740a340b180de)) (q (w 0x463a8ce303aa 0x6c40378523000a 0x205bc06f0036 0x1bc29180051232) (w 0x14244be851a81b3 0x3640e980b106c2 0x6e037801b016e 0x6c29180050495)))) (q (q (q (w 0x49408e819a8037 0x1bc29180050002 0x298a002c7d10036 0xa6c33e401b8552) (w 0x2c6044867480df 0x205a05bc00507b1 0x1dc43bb40d98e16 0x476577828a81f7)) (q (w 0x52090c00512cd 0x138c00a412d85ca 0x51e2648014825f 0x520acc4c70029) (w 0x12c40a7417b8996 0x66e25882f2829f 0xc6a0a1c0050285 0x136c00a41a3800a))) (q (q (w 0x7460028500837f 0x13f20fdc0050a05 0x1427f420f800a 0x8fe25882f0846b) (w 0x52125c4b105e9 0x1424c426385d6 0xb96002849485bb 0xf3a174c005092d)) (q (w 0x141e542eb800a 0xbce26e801485e3 0xfc217ac0050935 0x14537431b8962) (w 0xd5600283d0869f 0xf4a1b1caab0029 0x366c00a437d800a 0x9de13b8014872b))))) (q (q (q (q (w 0x214a1e0c4b11645 0x1442c43cb800a 0xf46002855a879f 0x18f21e9c0050c7d) (w 0x1442d43d9800a 0x1006002852687e3 0x52201c0051309 0x2aa400a440d94b6)) (q (w 0x114e2588b46882f 0x52233c4b116a5 0x12c450344699242 0x12462588b448917) (w 0x5224ac0050b2d 0x1442e44979752 0x126e00288668933 0x2a6a24fc00510fd))) (q (q (w 0x24d400a44a1800a 0x12ae2778014894f 0x61225bc0050a89 0x32dc00a41858962) (w 0x13260028536898f 0x52265c0051419 0x2e9400a44cd9936 0x136e656801489a3)) (q (w 0x5226eccab0029 0x158400a44df95aa 0x139e60b801489c7 0xbfa275cccf0029) (w 0x1449242ff800a 0x13ce0028d0889df 0x244a27ec00512e9 0x144f744ff800a)))) (q (q (q (w 0x140e0028a268a03 0xdba283cd510029 0x12c4067436f800a 0x1426002886e819f) (w 0x52291caad0029 0x12c46cc4527955e 0x14ae0028a208a53 0x1092297c0051305)) (q (w 0x12c418a4425800a 0xce0028032862b 0x520a4c1490029 0x142ee413d827a) (w 0xfe002803e8a67 0x520bfc4b102fd 0x142b8401f803e 0x151600287fe8a6f))) (q (q (w 0x522a4cadf0029 0x142ba455194ae 0x158667380148ab7 0x521c9c3930029) (w 0x12c44b6425984b2 0x15b60028afe8ac7 0x33b22b7c005151d 0x12c45a845718962)) (q (w 0x15d669f80148ae7 0x7da06ec00501b9 0x2d7c00a41f7800a 0x165e3d580148af3) (w 0x1fda2ccc9450029 0x184c00a45af800a 0x16f600286188b73 0x21522e6c0050ba9)))))) (q (q (q (q (q (w 0x143e345d5800a 0x177600287048bb3 0x1c622d8c0050b61 0x144ad45f9800a) (w 0x184e258864e8bf7 0x107a30cca0f0029 0x12c41de441f8962 0x187630e8014877b)) (q (w 0x152a2d2c0050b49 0x12c403a454b800a 0x5060a0801480eb 0x20b230fc4b11539) (w 0x145094633800a 0x36e06d80148c7b 0x5231fc9f30029 0x144f6464396de))) (q (q (w 0x145600285148c9f 0x1f0232dc00513b9 0x144d8466b800a 0x19de0028b288ce7) (w 0x52342ca870029 0x140d4461b8c36 0x159e00285668353 0x52345c00513cd)) (q (w 0x1422442198432 0x13ee00284fa8893 0x37e258800501bd 0x2a8a0e0c0050381) (w 0x1459d4695800a 0x18c631880148d2f 0x5235dc00515f1 0x1457046d399d2)))) (q (q (q (w 0x51600281448dab 0x520a8c00502a1 0x80400a40418082 0x8e625882388403) (w 0xb9a137c26f0029 0x141a442e7800a 0xb6600282d88693 0x552002c0050791)) (q (w 0x153400a41558962 0x560c780148793 0x19520c7c8311795 0x2bd467044b199de) (w 0x1b6e0458cf88a9b 0x2c420ddc1bb1401 0xbc50a46e787ca 0x5c409046f18632))) (q (q (w 0x16f41f2814a8def 0x1b6412681af01c2 0x52e37881bb090a 0x52c3708be7035d) (w 0x4d437b8d948297 0x16140f4809e8e03 0x6ec0a587010366 0x52e05186f11196)) (q (w 0x19c0a58a590c51 0x1bc6035890e8297 0x52e4af814b00ce 0x1c0620083e51985) (w 0x1c163ea83330fc1 0x173639d85cd0e59 0x126e3ac849b0ead 0x87616e821d05d1))))) (q (q (q (q (w 0x1f5435682c30cb9 0x1e1c3eb86cb010e 0x210a365c6870ed6 0x34bc39240af815e) (w 0x1f2383c7590eae 0x4e41de407d8116 0x34bc39343bd8e4e 0x1d2a385c7730eea)) (q (w 0x1c4e3ad87510836 0x5c438bc1390241 0x5ec26983ce8e33 0x1c7620d873c8e37) (w 0x10ec38fc5c307a5 0x2e4c04186a08e7f 0x108425747558d42 0x5bc43683ce8ebb))) (q (q (w 0x1a823b8c32903a6 0x31543a147799576 0x1bf637e87328f3f 0x18e43d0c4810e59) (w 0x1d041a2852d0e72 0x5bc625873d19c6 0x19440e981d5165a 0x1d8c04580890e4e)) (q (w 0x1bf633c86fd0716 0x1cf41588b4b1145 0x65458c874112a6 0x1d8c046872703a6) (w 0xeac39986fd0716 0x9c49747ab8d42 0x20c37e87ab0ca2 0x1eae3a186fd8d42)))) (q (q (q (w 0x5ea06bc0d71511 0x116c25747b3826a 0x1f0662783da8f77 0x273c1d482b518a1) (w 0x10bc2d442b58f82 0x1f061cc801e885f 0x28dc28e846514e5 0x1f1e1d583db1866)) (q (w 0xf0c1098d4d06a9 0x1f4641d876c8f9f 0x6ec3e8833306a9 0x4ac09482130d7a) (w 0xe5c1d0838b0226 0x1f5e08a89e48fa3 0x1f7e3de866d054e 0x16fc3f3c8650801))) (q (q (w 0x1f7c16284af0842 0x254c0e187bd0ef6 0x6943f887211026 0x11d423c847702b6) (w 0x11243f4472188d6 0x1f7e0dd87eb0f5e 0x18bc14c875d0825 0xe2c10683d31696)) (q (w 0x56c21880bf0376 0x1aa435a846b08f2 0x1c844a984310fbe 0x11cc23b847908ea) (w 0xe840ad81a50fa2 0x104e05a891d072e 0x13c25785e309a1 0x4b426e84db0592)))))))) (q (q (q (q (q (q (w 0x56c48e8c010826 0x11ac05a80ad0166 0x105c235851d1302 0x5bc34b441388d6) (w 0x4ac69685110caa 0x12dc14c82a7095e 0x10dc05a80ad0166 0x19da26dc3d10b2a)) (q (w 0x10dc23584af1a0a 0x47c27f843089bb 0x13f208fc15b0226 0x11e4288843102de) (w 0x1db426e85590cbe 0xe6c0ad819709b6 0xe5c353891d086e 0x11ac05a838b0742))) (q (q (w 0x14a40dd83d10b2a 0x5c433b439b8826 0x68c25786890eda 0xe6c194883916c6) (w 0x1a9c48e8437073e 0x11ac1c583a1072e 0x6ec1e585db016a 0x2c3a1cdc4130a52)) (q (w 0x84c1cd42c5858a 0x1a9c48e8437058a 0xe841cb846b016a 0x11ac28e84130a52) (w 0x1dea1cdc413030a 0x47c3f44413956e 0x104c23a83cf0666 0x56c0d281290376)))) (q (q (q (w 0x4a6235851909a6 0x11cc23b84750fbd 0xf3a294c15b0862 0x6ec20985290666) (w 0x69409481d508f2 0x11ac28c84d302b6 0x6b409a81208253 0x11e4080802701f2)) (q (w 0x4a4095847308d6 0x25f2094c9530376 0xca41e742c18582 0xeac35e82c107be) (w 0x134c4a981bb0252 0x4a6235851d0a32 0x156628e8477003d 0x4a42cac46b030a))) (q (q (w 0x11f40fb41298736 0x2d2c25485470076 0x11d43b985af07a2 0x2b9c04183330716) (w 0x12c41098413011a 0x2a423c8431004e 0x6944ce81bb00ba 0x248c1cd89bb0b2a)) (q (w 0x14c40ad89530252 0x2d44a9899d1376 0x14c436541298252 0x2d72209c1b10f0e) (w 0xb063538cdb0582 0x2b34013805d0151 0x1a9c09481b10426 0x1e042c981008427))))) (q (q (q (q (w 0x87c4e5812b08ee 0x1e5404683e50802 0xfcc251878b0eca 0x105c0d884890f0e) (w 0x10dc162410188d6 0x87c574888c843f 0x69210fc46b016a 0x11cc25780df0922)) (q (w 0x134c21b841708ea 0x14c603081a48963 0x146426985a505aa 0x22c03786530272) (w 0x11ac20b815b011a 0x40410f85f315ce 0x6c41cd82130376 0x114c261408d8252))) (q (q (w 0x47c3b984538b4a 0x2d8c28c84d30962 0x2d40ad83af15d2 0x4e436d806f0be6) (w 0x87c573808d0e8a 0xe6c0dd82130202 0x4a423584170362 0x1fa2046c2130106)) (q (w 0x134c258811f08a6 0xebc5748b630a32 0x1d4406481390106 0x2b9c046876d0faa) (w 0x56c1098101043e 0x105c0d881bb016a 0x2361cd812908d6 0xd743ca84950349)))) (q (q (q (w 0x336c194835107e6 0x104c16083ab07b6 0x6c40dd8417011a 0x2d40ad84890252) (w 0xa52046c39b08d6 0x1d241f283d30272 0x12241f984a30f2a 0x1cba080c1b10376)) (q (w 0x2b943f4411f88d6 0x137426d876c8253 0x84e0cb81b108d6 0x9341f289eb0b79) (w 0x128c3ca8101029e 0x84c574800b0f0e 0x56c23a851909a6 0x6ec04680b50166))) (q (q (w 0xe6c23584170362 0x65c446838b023e 0x8141e081a48203 0x1fac3f48151066e) (w 0x100425b85b50faa 0xe2c235841708e6 0xa6423a8197075a 0x2341cd815b0202)) (q (w 0x223408f81b10376 0x53e1aa878a8203 0xf4c1aa85c3160d 0x404194814f13b6) (w 0x47c446838b075e 0x2d40d884170376 0x406046839b08d6 0x47e3af8ae51025)))))) (q (q (q (q (q (w 0xf220a7c1010309 0xca40d2801f042e 0x1db45ce83550bba 0x176c34280b50eca) (w 0x14741c583ab0796 0xe6c046846b029e 0x6920cbc15b0376 0xa642ac82eb0a52)) (q (w 0x8d433b8421095e 0x21142ed819702e6 0x2341cd83d30796 0x134c28e83ab0716) (w 0x6ec235814f0a32 0x6920cbc15b08f2 0x1ef400f84210b7e 0x84e0ad8477058a))) (q (q (w 0x19b408a8ae50369 0xf4c2a3862f0426 0x206c4098b9d07a2 0x201437d87a50ef6) (w 0x56c23c8431032e 0x1a14080839b016a 0x6ec235814f0a3a 0x4064a9847308ea)) (q (w 0x6ec06e87cf0ed9 0x258405f8226829f 0x122423c8431017e 0x6ec1e9862f02b6) (w 0x146426984bb0132 0x6ec1e9897908d6 0x11dc3db409992a6 0x1414176889a832f)))) (q (q (q (w 0x694277816d086e 0xa140d7866b01c2 0x139421880bf032e 0x1f6c28c80e909a6) (w 0x56c04c83e515b2 0x13c44a981bb08d6 0x404352839b08e6 0x4040c286b512a6)) (q (w 0x134c23982408133 0x25e435a846b0a32 0x40404c813907a6 0x26623a89530376) (w 0x10c42c080bf02c5 0x11d42d6847907a2 0x56c003800b1376 0x26420b89530376))) (q (q (w 0x109433640e988d6 0x18bc3bd88130426 0x1d9a0b6c1bb07a6 0x110433b81858486) (w 0x65c33b84b2832f 0x1084257847701fe 0x5b41e782350652 0x2341cd83d3108a)) (q (w 0x11e421884d30376 0x3a451d88d908ea 0x2d428e85190622 0x56c04c846b082e) (w 0x22744ce40ff92a6 0x3a446c8a3b01fe 0x26420b8953016a 0x11ac28e85190622))))) (q (q (q (q (w 0x7c3e781a4816b 0x248c1c581bb08ee 0x10fc4a9812b02b6 0x146418883b304fa) (w 0xe6c05a8881015a 0x11ac20b81010a3a 0x53c0d240e98132 0x4ac0748477003e)) (q (w 0xecc13e843f0226 0xe2c18880b51102 0x26428e8519082e 0xe6c046810112a6) (w 0x2360ad80ad08d6 0x26602283190ead 0x7a056c2ab05e1 0xccc29640b588fa))) (q (q (w 0x3fe57189a281d3 0x321c0904101817e 0x5bc33d81390012 0x23e400481d30dfa) (w 0x1d3a095c68d00de 0x53e090873f0272 0x2c1c21d83710cb9 0x1d420b6c5c7116a)) (q (w 0x11464e8c5d13aa 0xcd43a841978012 0x1604571814f190a 0xc6437e819707a2) (w 0xe842ff812b0012 0x22c583414f8756 0x2d343d741978b66 0xc841bd807b005a)))) (q (q (q (w 0x1f9437185c70ba6 0x1db416a80c907e2 0xcd419c832f0faa 0xe842ff812b008a) (w 0x84e1d5814f0716 0x114109871f032d 0xeac0a783a10256 0x65e1d5814f139a)) (q (w 0x217c64e86f70df9 0x6b409a80270056 0x250c03e878b0192 0xeac1d0812b032e) (w 0x3243b28ae68193 0x1b6a064c14f032e 0xeac037876d0832 0x2fd4189412b8192))) (q (q (w 0x53e064806703a6 0x1c620cbc0671199 0x1ac3d54213808a 0x1e2c57389cd0426) (w 0x53c037812b0116 0x1a94064c3ab0192 0xca40dd873e8257 0x53e2ff8acd07be)) (q (w 0x53c3d5802716e5 0x2b3435386b31812 0x1ab417089fd1406 0xe9c0958a030d66) (w 0x1a9c56683a3072e 0x12b8192 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(2,31133418919791602167971857),(4,1581239),(6,80274013634576),(7,45195780318025012126042923592916860945),(8,59485062437019639940397353020015870024),(9,1950097124108599303),(10,1121515066619011186),(11,12987016787981905813536),(12,64080743203950998997770385),(13,34155954825249060334985233),(14,127005874454574),(15,995415378846400626),(18,123709487775768),(20,97863179329587),(25,1117024664419754081),(30,41210936217157393093392554652414230575),(31,136354878382177),(32,626472924034096136243490865266),(34,516155),(36,299616854830487293131156373538),(37,1286291),(38,120960440311955),(43,873799495061749898),(45,1139547610627449013),(49,126456119107681),(55,1008911879848075288),(58,1103501769634365555),(59,569521335145023207765188395208),(60,76472675203001665288912952),(62,8264825945497660825633),(66,120958695678109),(70,139104395567159),(73,9799024675),(76,1139537162514776127),(78,106663836270730),(79,106664104706186),(80,106664641577098),(81,15234908298),(82,26911473698),(83,106663970488458),(84,106664238923914),(85,106664775794826),(86,12987016787981905887309),(87,9335174029561080242357),(88,5608467799826111930385),(90,1058467423098429554),(91,508963937866727472),(92,107214464712872),(98,14362820694),(99,12618117938603604238415),(100,9335047883136546267169),(101,1135039060378001455),(102,1540279456911474758),(103,569508639911113083534869594227),(104,139103322177693),(105,91282754682830183748558895),(107,6826115061372641706038),(108,9150666053128802877545),(109,76473745596113477034147954),(110,292768064398032928),(111,579425459663488706752232800306),(114,54979474079787),(115,477436539975327778),(116,36574175471427284665614392),(117,1139547610023633080),(118,76171182108771459246047288),(121,28724166703),(122,102266259734699),(123,1053937981860438154),(124,1053944579064422538),(125,886437612163876186140134916160),(126,1360193197519101999),(127,11437850583653882978342),(128,93698871981316798882963503),(130,11142342363015744405542),(134,12550848575),(136,12953264191),(142,55497297290311987246705503496892071954),(143,6125901788082387373775800200724527),(144,34088619008050),(148,6125857220424669676987534625079343),(149,9335047902377999753249),(150,120410953375858),(151,139104664068210),(155,11437260581316103290899),(158,1017933924591100018),(159,1080987069696835665),(160,9187496482082192269426),(161,1585320401054597152),(162,2332747007691072294873394737102882),(163,134155586650226),(164,1017931725567844466),(165,14429937839),(166,837769598330101906),(168,3948013103325702045758),(170,76473708756678421217902707),(171,9335174026812032729202),(172,134155586912370),(180,109411771653779054783848495),(181,139103322202307),(182,71284395073523871631597069622498222105),(189,134154512908402),(191,9335169517711760007283),(192,74961665921321318558793817),(193,8855504614606821982352),(194,70730646931632093450993728),(199,91280983714334314741612582),(203,123159731847264),(204,118207969501217),(205,981901281160478835),(206,9150458864453045862538),(209,1585320401323098144),(210,14362787926),(212,36573585072016539659739153),(213,1139547610023583938),(216,139104932995265),(218,6711361570),(220,100953571006987253626560586),(221,12885418039),(223,139104933027954),(224,8275470735617547397922289581555737),(231,122115158912187275493933138),(232,1693419988130136120),(236,102816753819818),(242,1504264403250888721),(247,14794739153262386675778),(251,91282533493061179851276335),(253,1693419987324829752),(255,1139544861915750605),(256,564568668145915997657375457394),(261,13208337187768711700553),(263,1693419988130267224),(265,517949695235383321),(266,98531328466168114862940166),(268,5050891988524120545103512388255858),(269,1040450275608510671),(270,111225603132089712731619362),(280,13577348635934797389872),(282,1693419988130267192),(283,626472923923402156053005557912),(284,5050914270538354700687120524247155),(285,12618090917005437362255),(287,963886882650996851),(291,8265127751547974066200),(293,981902380672106611),(295,1486237360491970635),(296,454634856505789181738788928763192979030086),(299,1116998272919207993),(300,107214867447922),(305,120410684416114),(306,9335174029561348628594),(307,1053962173263995018),(309,1630361895557537869),(310,11437526295343385591833),(311,5132066192780510462386771689160818),(314,1540297598853234713),(315,9187491979034468393074),(320,9335137994166656229570),(324,1504246261309063238),(325,183623811194954),(326,183623811194950),(327,183623744045126),(328,16980386011),(329,8486475169637500330190),(333,1008889883777048600),(334,123314603015258981840576578),(337,125357279051947),(346,8412728725739107008669),(348,76472970819351034407256258),(349,1932100870829899855),(351,8855446079355061403737),(353,9187505493130475708561),(356,1017933926738837618),(361,1540284404713799705),(363,1139532215182966941),(364,66499000275189672247255095),(365,916177787583101432530488442964),(366,1657386792527724592),(367,5132046385739881909824718265483458),(368,9335079445721628819601),(369,1135030265761964121),(370,1657386792527921232),(371,7140235153751439452691640003190854),(372,1657386792527921200),(375,981902380739747986),(376,1585320401323098192),(377,136905641074802),(378,1657386792259289136),(380,30226576958603994689978374),(383,13873626949019069382712),(387,9335174022963675021457),(389,9187559539076595622088),(390,1103507268132634843),(391,120960843423901),(393,98966583836818),(394,103371644007129452095668311),(396,16980123835),(397,15436898419),(398,188022394642514),(399,188022394642502),(402,9150593984536695742522),(403,8486511163792654278743),(406,122408203798455938494070850),(419,2434136767347830231678982132613144),(420,12986944727089064566861),(421,118207701721112),(422,8412692696941886718105),(423,3579064714900986708000),(426,436899747295903776),(427,1134986278518399025),(429,4868347825001918953402195382108247),(431,8855121769051915493463),(433,1139547610761887858),(436,75264635291046463315312792),(437,1117015867454570648),(439,20106885910747251276235142890544152608),(440,12987016787981636935697),(446,544969643463688217),(448,120960977617035),(451,120960977551443),(456,30226576990133590396829762),(457,571997215002210520882378014834),(458,139103322153074),(462,9150666030585056788624),(472,118210386018368),(474,1135028616763613340),(475,1139534415280070850),(476,12322888965331752706065),(477,12987052816778052313120),(478,579425458704555253046377447483),(479,5050914271445196666375578582638786),(482,299615645240530842604924239904),(483,614087779435475878840921088039),(485,3383358),(486,1008911879848984609),(487,544999332492329016),(488,3539006),(489,3440702),(492,3407934),(499,194620672491619),(500,194621209362531),(501,194621209395299),(502,950361788171845811),(503,15101288605),(504,3506238),(510,616566985646781405756172910792),(511,9187514500331140137155),(512,3473470),(513,3948017612972844769342),(515,12987052816778656350240),(518,124259646742642),(523,139104932954226),(524,118210386075712),(525,4169401058206027333664),(526,8486466127797655748697),(527,7505070978810781986970028349177906),(530,292764765259038737),(531,36573880323514957749043234),(533,7600743172038122463310),(534,540489686490611746),(535,9187505493131348426909),(538,8634112177563386011744),(540,103372308143979643743690822),(542,1080992019110232232),(546,869296994879168658),(548,32342566095827117042753583),(555,75264524628598619060584605),(559,4021867640762111950914),(560,200118633341003),(561,5608458770086332391440),(563,579422437386274564424498511987),(564,626472923923375135006473601138),(566,1540284404713701401),(567,1080994218401956012),(568,1135039063399170220),(581,1135044009322422387),(584,981902930294153331),(585,139100771770541),(586,34760417753075723381891134),(587,68312389450507019835555954),(588,436897547735777312),(589,579425458482892557694504747046),(591,522480785270915134),(592,13577312602188029493265),(594,1121523315305357481),(595,1139547610090455154),(596,9150512907648506642489),(597,9298276030114096889970),(598,1504261105521393743),(603,436899746759032864),(604,74958713771164452752982032),(606,639039),(608,136353871831220),(610,9335137994166656262338),(611,138555109695602),(612,36573843357957120254591001),(613,13872496542762007986201),(614,1139547610493157490),(615,12765664863547799822410),(616,8338874179505261527154),(619,204517015437396),(620,13726043988680449474610),(623,139104932823154),(624,8855446057364291846193),(625,1139547609419415666),(627,76473745596101382674554994),(628,59487983428382150590640564383324520527),(629,8338910223695174844530),(630,7896134311185476681872),(631,279249568330498086),(633,206716307021912),(637,36574175444396339576037408),(638,11806208971939372072977),(639,56628540211247),(640,871584748658467005220858331168),(641,871584749913088801011032358944),(643,1139542662825025650),(644,4169432578454475628561),(646,6125842350033990642884360758747174),(649,9187577554574884929689),(650,13577312604387052888081),(656,1135033553625931815),(657,39050737894959411722875859976398061682),(658,886401642377635721902182555727),(659,9298172441276762521714),(661,871585959134056320822714048544),(662,4464621029226359275576),(663,544992735422562360),(664,12215066710),(665,8080583684741732687904),(666,1751936541212688390),(667,56628540203050),(668,11142297321521979711530),(669,14942272563558670942214),(670,26039058466),(671,27448344610),(672,235851083300934),(673,911196412064140109638250856502),(674,792356585258758908656197435424),(675,3547439),(676,120960977641586),(677,4169428079254035742737),(678,8412728727937257513105),(680,12550856818),(682,3318049),(683,26643038242),(685,594269252609454745176567570470),(686,3187043),(687,27112800290),(688,1139547610694393970),(689,1058466323317743731),(690,8486466157489234174016),(691,4169256928722756689952),(692,22952984643),(693,1139534415481446611),(694,12986944727088460570656),(695,911160140858051893006644412450),(696,1044962120431878259),(697,70730241085243671257890931),(698,68916815462319288170643570),(699,9187577558973267247304),(700,76473745587107379573063794),(701,1396217597028425783),(702,3837386676579871416367),(703,136353871380600),(704,3547447),(705,3350841),(706,124258908258418),(707,1139532216458084546),(709,9799024707),(711,120409073795210),(712,1085487920814080138),(715,1139547610090717298),(716,1139547610493419634),(717,100953940049995807582715983),(718,3318091),(719,14942313105852063088706),(720,9799024741),(721,15052993570294320398402),(722,522480784197009458),(724,9187505493131415535773),(725,490941842641739810),(726,126453636218982),(727,463919145969901630),(728,8080110801832989147168),(730,3481935),(731,3514703),(732,1121523863517569138),(733,3187027),(734,481939041164967978),(735,108202698242195238399959087),(736,9150575938799890677880),(737,3449175),(739,3514711),(740,14497112150),(741,111829881547431942942285874),(742,579418204780369403677260562474),(743,8633940996796946661425),(744,1121522764005646438),(745,3514715),(746,136351724200033),(747,500915750973232424705161973518060919259202),(748,32342566113845914806902846),(750,12987052816778924843040),(751,747788327911460538985312804902),(752,279807093454708262015361998880),(755,131951194357872),(758,36574175471417938279972902),(759,106114214731921),(762,10470178954),(763,8633913996085943459883),(764,69521130482871455388778512),(765,106394769969700992501547040),(766,8892357587951122882713),(767,1753174),(768,132506252443793),(769,616567892931419408538531381442),(772,136349240868984),(774,8301971678660090069137),(775,1013431426891710658),(776,9335137994166656237762),(777,7505070978810781986962331767668786),(778,8634085111984552419361),(779,12618523262569463603279),(780,120960977657970),(781,5132066192780362879432480383238258),(782,6899906536317224304754),(783,7505085835300621971024521898885170),(784,12987016787981905428497),(788,128652659474538),(790,123708548259985),(791,3449191),(792,76472970819347735872290930),(793,70730646931632084994351166),(794,15705358563),(795,3416427),(796,4169401060405654708286),(797,16912932888),(798,614090802635468652944632037408),(799,995413728974946418),(800,123155101392992),(801,139102986346610),(802,9335079445720152088721),(806,911181903773496907051444265040),(807,299615644945346908628552253457),(813,4464634531777159290905),(817,810742502202146832),(825,6490985162157264901172992024117280),(826,83572682735640),(834,139102516387954),(837,72541969292369486036795424),(842,13577312604387119996975),(846,12987016787981637378080),(847,968353093983674401),(853,136904298914000),(861,3579064710501731868689),(864,13651694059682874056754),(865,112443752355270242096283730),(867,83572145438744),(871,136903694753961),(873,76473745596118427319681138),(874,4464548962835691454496),(876,113259496685646),(878,9150666047630171045977),(880,119856566452314),(882,1008912431483453486),(883,109412029908202684592807978),(884,8634085138375918829601),(886,139103322054813),(888,118207299010614),(890,139104395952333),(892,75264044999737504878420162),(894,139100435169313),(896,4243237584543737692202),(898,9150593986729276547159),(899,7261682063565781206096727329161263),(901,7261682063566002567025611843829807),(902,72544183090809514660061227),(904,12885418031),(905,594278926303777227467062198304),(906,139103322202320),(907,517948045967949879),(909,63475173115656505253150776),(910,594266228560839708080760864800),(913,1035926881885814886),(927,517963990832963646),(934,8855473062466562695215),(938,15100985398),(945,12214329398),(948,1013429227600052344),(952,9335043412525019242558),(956,1139531115805458486),(962,123314123386405015691821122),(968,465525387628749518235464580135478538813474),(975,121510733201462),(976,127005807460406),(981,12214255649),(985,134154512384051),(989,1085495067505197165),(992,8302030246898272804978),(993,12322934004627232448591),(994,702645114417979425),(995,5132063716900431792546479594700957),(1003,255041945181199826715679252497),(1011,2940990),(1029,229),(1047,200118431989836),(1049,12322934001327489499206),(1050,196819561537603),(1051,824234604621209633),(1052,1026942225639678146),(1053,544971292731113504),(1055,9150621011627119288416),(1058,3449209),(1059,1117015863360421977),(1060,9335065932723790733506),(1061,8855473083357954695207),(1062,56826525286097205461726660409856114694),(1063,139103322112157),(1064,15200626076826045120544),(1073,1630361895557636173),(1074,3481959),(1078,16980344949),(1080,4464621029225822404656),(1081,102266326630458),(1084,490950640211206178),(1085,11806425149669892284448),(1086,76473229073770815791227074),(1089,16980385949),(1092,102266258858047),(1093,8486475169637500305608),(1096,9150449853955188408377),(1097,199027308986435),(1100,1121523864993988761),(1101,8597218685024632193230),(1102,123709018415257),(1103,616566985831280376638865072328),(1108,139102986379445),(1109,36574175471422336863297592),(1110,819708463931637806),(1111,123709555286161),(1112,9187564041576979849410),(1113,16912629806),(1114,3514721),(1115,279803768576604373966018437152),(1116,106114617516185),(1117,132504104665257),(1118,132506252411081),(1119,32342123342444150420537391),(1120,3449143),(1123,8855274878243026100282),(1124,16912629898),(1125,105562915291200),(1126,123155101335648),(1127,102264380407866),(1128,68917073748282960456048834),(1131,9335079445721024839833),(1133,15906381997),(1134,139102986444973),(1135,436884901674221593),(1136,7932919673354252394550),(1138,3481903),(1139,8634040080387332194393),(1140,4464548965584470523936),(1142,123155100991566),(1143,7932964709350526099520),(1145,8855274904080005603375),(1146,8412728724089973891266),(1147,12482723874),(1148,15302402235),(1149,864776900563828769),(1150,128652659531882),(1151,91282533384974781815062575),(1154,111829918476942290041921591),(1155,16913358960),(1158,76472860111866094232944834),(1159,100065357152310),(1160,1116992769656299574),(1164,12953444525),(1165,108202661326189092844003375),(1167,9150593984536427307062),(1169,9150593972441799458873),(1171,1135013221050490926),(1173,14315123807345938333762),(1174,2892079),(1175,10268786742),(1176,105562914799680),(1177,8486511180284925698087),(1179,139103322202322),(1180,3383631),(1181,8265123242997524987979),(1184,3837386685927331061798),(1189,504460889471647778),(1191,76472970819352134455795906),(1193,16174817453),(1195,13892042798),(1196,8486484121853924925523),(1198,13208413754460270542886),(1205,3481969),(1207,1035935120370294823),(1208,128657558978707),(1211,14698496083),(1212,3449203),(1213,8486484158686758821927),(1214,139103322218696),(1215,12550750259),(1216,1794243),(1219,827016490278295077665666449487),(1220,1504258906229702735),(1221,12953542719),(1222,67707852753721205614714937),(1223,12483674158),(1224,6643924998),(1225,13872496542762679066649),(1226,3416435),(1227,11142315339769518088230),(1228,9150639008432972570679),(1229,1532051),(1232,9150598488137800417432),(1233,11437499272096421175334),(1234,968379483471085601),(1235,96718234826095207838384153),(1237,13208332681418425950255),(1241,111225640025575111036100625),(1242,4464548963385447268384),(1243,1135035763588194379),(1244,139104060407925),(1245,1116999922856960055),(1246,13651108582383788974135),(1248,8264789916149141086255),(1249,139102919475357),(1250,139102986346675),(1251,139102985822317),(1253,3481963),(1255,8412728729037172129949),(1257,139104395944141),(1259,9150422813657874776121),(1260,16980344941),(1261,9187505488733838868674),(1263,139104932815061),(1264,13892730926),(1266,31133049948876931300982831),(1268,1080943079768596527),(1274,9150666030035837517881),(1276,1053962723422486666),(1277,614090803299794646622169186336),(1278,8412728726839155589314),(1279,9187505493132019597506),(1280,12885426239),(1281,702645114417717281),(1282,7084387452663326171179),(1284,8412728729038447247554),(1288,8634112159971199967296),(1290,16913195146),(1291,1026919682631073948),(1292,109411734719758510718410799),(1293,32342381646400779262148650),(1294,136903694032953),(1295,1532043),(1298,8855121781696299016225),(1300,4464621008333423632416),(1301,1013428677844287695),(1302,12618036865563303231567),(1303,8855473096552094556231),(1304,3689646084756601200646),(1305,6287794585089438593128317122404399),(1306,8892357587952800907417),(1309,8892357587952331268290),(1310,103371644061172647422779471),(1311,1504255607157899281),(1313,15101264077),(1314,1117016417008984216),(1315,188030649040983),(1316,15101296841),(1317,8855365002463449587776),(1318,513468638280433670),(1319,117661905633432),(1320,55497419007054343473973257905663180870),(1322,8412728725738234290321),(1327,139104597319899),(1328,35365286531782856464203842),(1330,123709823754385),(1334,1116991675178483832),(1337,8412728726838417309849),(1339,76473561164708137047490754),(1340,76473708666597084633825432),(1341,103367400792108542938767439),(1342,8634004010904221769771),(1343,13577312604388730871887),(1344,14497276099),(1345,136352395329688),(1346,8043645190834743615543),(1348,819754099772031030),(1349,1013431425952038966),(1350,1053928078671470635),(1353,9335169514963853582488),(1354,579421831926763132888407343166),(1355,111225344855148633803726895),(1359,13208413754460270772294),(1360,13023910258534722691104),(1362,85772108505145),(1363,13429720619805338624043),(1369,102266796621887),(1370,1121520015294005401),(1372,100949475365906288218857546),(1373,139102919409821),(1374,1581105),(1376,450396249506594822),(1377,1950117466483327023),(1378,2028456387322359838346025126608914),(1379,14631510227),(1382,1008911880117485601),(1383,1008905284121591904),(1384,139102986576077),(1387,139103322112205),(1388,8634112156672665083962),(1389,14765744211),(1390,8634112154473641828406),(1393,1581113),(1394,91277847448039477437923375),(1395,1589435),(1397,100616992014382),(1400,1666466560019808338),(1401,235850546364486),(1403,15705333967),(1405,14765744203),(1406,124526480408516941180502096),(1409,14697603155),(1410,12953493657),(1412,12618090910408166268998),(1416,13355924648408021327914),(1419,100615112966208),(1420,869296444452053046),(1424,1053941280395296874),(1427,118761684885575),(1429,16711688345),(1430,16174817425),(1432,7505070978808051422927532427984912),(1433,14698561629),(1434,129207382007947),(1435,37221467107853044957138850601087918112),(1436,235851150450770),(1438,8892357587952868163778),(1440,871582331471090706600543387680),(1441,8892357587952868188354),(1444,1666466566462398514),(1445,4464548965584940433470),(1447,68917073748281861346967709),(1450,626472924513747514806054297794),(1451,9187505493132220842129),(1452,990912329109119178),(1454,9335174022963675136194),(1456,136905572950073),(1457,9187505488733100589209),(1458,136902151110809),(1460,10470178961),(1461,13651730146204790308946),(1462,614090803336724210853124178064),(1464,1121523865061171353),(1466,139104932823221),(1469,981904030141407378),(1471,8412728728487886078105),(1472,102266863738938),(1473,9335079445720152121489),(1475,1062978719843696715),(1476,10537345171),(1477,16174817455),(1480,12953428113),(1482,13355929156954645700650),(1483,222109201481812),(1484,233651523108934),(1485,188571546370118),(1487,13020586122),(1488,1950092726733496362),(1489,1139533865859899488),(1493,119861196963930),(1495,12282052694),(1496,1121530462734917785),(1504,8412728726288862822557),(1511,6863008549519725232191),(1512,9150548933144977547322),(1515,837768498281513018),(1520,105564861513792),(1522,995415378779332754),(1527,12322906976431257542726),(1529,123708816728212),(1530,12416622749),(1531,1761343),(1533,138550680338495),(1535,1139544862251368620),(1536,1974499),(1538,1135030815786868892),(1539,8855274888140710928435),(1540,8412728724089973784721),(1543,1896078671618916402),(1545,72846193360509896266252482),(1548,13355929156955920621615),(1553,1135035761440448555),(1555,9150422813659485626426),(1556,76468727491683501327499312),(1557,1013431426891563062),(1558,1117015863091470423),(1560,1135020363379122257),(1561,1139539363686260893),(1562,1117015867252736089),(1564,1080981022584717456),(1565,7896134288640320413774),(1567,8634085150470546735193),(1569,8560298174177856389209),(1571,1080994218401956011),(1572,8855364996965891448886),(1574,1026944424797028509),(1576,8412728725739174199490),(1579,68917073748282960992985282),(1582,12953444497),(1583,1135020365459497041),(1584,113643491624268673533354039),(1586,1135033563759697991),(1590,1135043460975173737),(1594,136902151102633),(1598,12618117945200271351833),(1599,136903225057464),(1600,16912629905),(1602,1396179110363332663),(1605,12282052632),(1609,927840490828922958),(1610,8486430115490425069607),(1611,1035913679893553191),(1617,1139534415615557826),(1620,9150620988537844391975),(1624,1080969473349263407),(1630,6863017558368784269427),(1631,1020120927506570782151277215823),(1634,963229180482502800010052812884),(1637,8412728714190879137937),(1640,13872496542763753201720),(1645,9187564041576979857602),(1648,8412728728487013326993),(1649,16711688373),(1650,916111901088998416896095567906),(1659,864787345521254433),(1662,1360145915297792047),(1667,1523770),(1669,12550848566),(1670,1135043449901752375),(1675,13208332681419566997542),(1678,139104060399773),(1680,1080962878159519856),(1682,1080925488857841736),(1689,896345061117755271947678605359),(1692,886401642303803698614343491631),(1694,9150639005135377129515),(1698,8855491099955487432747),(1700,8855364976073895190575),(1705,8855301930079440609313),(1707,981883686357368922),(1710,9150422813660022513722),(1715,1135024764042879065),(1717,136902151053457),(1722,98967590600860),(1723,16912957503),(1727,7896044216647773003834),(1728,963856092365594713),(1729,72543149938050993176117310),(1734,16913326158),(1737,139103322202306),(1738,14429536280),(1739,13087727702),(1742,11142342386106293936145),(1743,827016490278240978391890845713),(1744,15906685155),(1745,12322934004626561294353),(1746,131951194415216),(1747,827018908129880225243970019415),(1750,963873136876535894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4820a7c0450e2d 0x2437e81d302de 0xc6435180450272 0x4ac06480090dfa) (w 0x85e01381968193 0x6da10fc7c50d5d 0x16d420041b78b12 0x125c02782c8844f)) (q (w 0x90e26987b28483 0xe4213ec79f0c31 0x1ce418e8a7b05a2 0x1cf423a87290e6a) (w 0x1ccc19482a50542 0x276c0d282710eaa 0x1e8414ac7370e56 0xd5424c83d30b86))) (q (q (w 0x1eac19487550e66 0xa5423e872c8543 0xd5424c83d30b86 0x1eac19487550e66) (w 0xb44180849e8583 0x167c16a81ce858b 0xb0456e82c50722 0x9c43948735055a)) (q (w 0xca43d5849906aa 0xf4c4bc87550e66 0x1cac4ed81a509e2 0x82a0e7c2a10e6e) (w 0x2b7416283910456 0x73c23b873c8417 0x12641aa82950e5a 0x1d5439983290f56)))) (q (q (q (w 0x1ce20e7c3d30b86 0x9c439487350416 0xca43d5849906aa 0xf4c31787550e66) (w 0xa9437a873c8417 0xe2c3a187a1052b 0x1d5439983550932 0x1cf2150c7ab0652)) (q (w 0x1eac20d82c188ea 0x1e843aa87330652 0x1e440d242c98ec6 0x1b1439a8257069a) (w 0x126439b872b0e52 0xf4c2e1838f071a 0x1ccc3b18355039e 0x1cc43d583290eaa))) (q (q (w 0xf3c115804885d7 0x1b1439a82eb0a5e 0x1d041c784990e52 0x1ccc3b18355039e) (w 0x1cc43d583290eaa 0x1d041aa838b0ee2 0x1ccc3b18743039e 0x1263d583290eaa)) (q (w 0xa143d0847d0415 0xe0a105c04906e6 0x1cb416487390c2e 0x1cac1a681a50416) (w 0x1ccc1aa838b0e6e 0x170c3d583290eaa 0x1bc2105c04907a6 0xdac03383230702))))) (q (q (q (q (w 0xd540e7838b0416 0x1d5439987ab0652 0x1cca024c7630092 0x1a841d78755052a) (w 0x2b742de41cf8092 0x95439d85f70542 0x2acc3818049048a 0x1cec2fb87008417)) (q (w 0xa0c39c845b08ca 0x73c396820b0902 0x1a841d78ab30532 0x126402487030e86) (w 0x1ccc3d583291566 0x1262024cd0b0eaa 0x1ccc3d58329115a 0x1243b181030eaa))) (q (q (w 0xbc67b88cc8093 0x338c5c88d74839f 0x1cb438e87328417 0xe2c28042558f56) (w 0xa564bc83d28507 0x1c4a150c1c91909 0x1eba164c7511afe 0x118c32f42eb9876)) (q (w 0xc460bb842485db 0xf12190c329041d 0x14ca19bc1730666 0x2ebc58b808b066a) (w 0x14dc497890f0cea 0x1c8a19cc9e10062 0x18a407183390902 0x29c0d98bd708fa)))) (q (q (q (w 0x2e7c04f80a90156 0xa1401889e111da 0xbd219cc05103d2 0x5bc2b3434d8842) (w 0xdae2a083f086bb 0x1fa171c2e31051 0x4e4607437b860a 0x16b446783e507a6)) (q (w 0x6fc2bb43818c52 0xf7c18288f48737 0xe8e40581e916fe 0x23d4182830307b5) (w 0x2dea181c80b03d2 0x22741ef83dd1412 0x202c02881e900da 0xc0c19183de875b))) (q (q (w 0x1afa1d6c303075a 0xf7c5bd8c4d0e2a 0xeb4035805103d2 0x15a181c3031016) (w 0x22c14284bd06ba 0x322c58b88cd0bce 0x12f424280010062 0xc0c02881e9050a)) (q (w 0x94c177435d88ee 0xd7452741fd83fa 0x243c0d6838084a7 0x4b412e8481173e) (w 0xb340f48285097a 0x2322177c35d00a2 0x99c13c827b0a3a 0x94c01882ef00a2)))))) (q (q (q (q (q (w 0x99e018826684a7 0x15d2129c47d04a5 0x92c05480a70156 0x1440f4825b04be) (w 0x92e405825300c2 0x94c03081fd04cd 0x24c20fec24b00a2 0x34089811516ca)) (q (w 0x6cc01688cf19fa 0xa1425e84850002 0x16c41e881810a8e 0x29c5cf80ab0c52) (w 0x974466809f0152 0x1840d2824b03fa 0x7a414284bd04a6 0x6ce1ae830300a2))) (q (q (w 0x6cc0fec3030671 0x92e4e2814c8367 0x15fc0b784e31191 0x2114460899302c6) (w 0x51c6ca84d307a6 0x23342d680bf09d6 0x7a45cf890f0146 0x2b1c1ae830300a2)) (q (w 0x12f424280010366 0x94e0188481050a 0x1d428d80311191 0x6cc129819b060a) (w 0xc241bd407580a2 0xb434f8a17047e 0x2a418188cd00ea 0x1440f480ab014e)))) (q (q (q (w 0x1a7c27541b39016 0x1d40f481b3173e 0xb423e84810c6a 0xc0c142805111da) (w 0x1d614b81fd0062 0x29520cdc19b003d 0x64445d41b39016 0x94e5d083d083fb)) (q (w 0x23d2101c80b0405 0x202c4fe425b9016 0x97e4058a3a84bb 0x29ca133c80b13fd) (w 0x202c53b42799016 0xa5e40589da84f7 0x11a2177c80b1685 0x202c59e43039016))) (q (q (w 0xce64058838860b 0x2d721aec80b16a9 0x202c5b1437b9016 0xeb640586f88703) (w 0x30221d7c80b11ad 0x202c60943b39016 0xf1640588d08783 0x33821e4c80b09cd)) (q (w 0x202c2d443f39016 0x10c64058cca8827 0x253a21bc80b0a45 0x202c1c9443b9016) (w 0x10fe4058b4e8727 0x273a15cc80b0571 0x202c2ba44539016 0xb8640582e088c7))))) (q (q (q (q (w 0x184203bc80b00ed 0x202c47c44699016 0x125e40585fc88d7 0xa8a251c80b18a1) (w 0x202c32242a39016 0x12ce4058c4c8963 0xb7a186c80b0619 0x202c06d42df9016)) (q (w 0x130e405889e81b7 0x186a161c80b0585 0x202c10c44db9016 0x13764058a348433) (w 0x18c2271c80b1705 0x202c45844e79016 0x140640586d289d7 0x336a282c80b16ad))) (q (q (w 0x202c13745239016 0xa06405828084df 0xc1a020c80b0081 0x202c2a643079016) (w 0x8de40582368a53 0xefa262c80b0989 0x202c10043bf9016 0x115e40584568403)) (q (w 0x2f0215ac80b0569 0x202c21745339016 0x150640587c6885f 0x94a2a6c80b18ad) (w 0x494000855981c6 0x1d4402287eb0226 0x25c449d412583aa 0xac0dc88cd0aeb)))) (q (q (q (w 0x1fac1f885b7005e 0x1fb43d78751008a 0x6e22bfc035024a 0xfc43f685b70aea) (w 0x23342bf810d1716 0x243f5802f0056 0xa32086c0350f5e 0xe2c26f411d823a)) (q (w 0x263c07185bc8373 0x1d1c02281e303be 0x1d603a821a8aeb 0xa540f081e31379) (w 0x16dc0ef828e8437 0x1c2405f84150be2 0x11d43c981dd03c6 0x105618c87a6852b))) (q (q (w 0x11e414a84770efd 0x78c0ee89aa852b 0x39e07385388aff 0x15fe0e187e70afd) (w 0x12043bf8b990801 0x77c0ee857f0f26 0xdaa0e1c7090386 0x70a2bfc1e103ba)) (q (w 0x12f42bf4589890a 0x11410d457f850a 0xd442cc87a68437 0x1e8c21087890ad2) (w 0x16d454f840f1066 0xf4c20085c30c5e 0x1dfc0f181df03ba 0x1e4c10d80450b12))))))) (q (q (q (q (q (q (w 0x86e3a382950f36 0xa24246847f1125 0x18bc2da89cb081e 0x77c0ee83d30802) (w 0x1e6c3c981c303c6 0xa562c4877f052a 0x86c14a84150375 0x1ca20e1c1c30906)) (q (w 0x137a10dc1c30aa2 0x15fc3c14295872e 0xc43bf44158efe 0x1ca420a80690b16) (w 0x11411344158386 0x77c0ee8415051e 0x86e10d84158e8e 0x12360e1806b0e51))) (q (q (w 0x1ca403280310b15 0x2e6c06645518386 0x1e0c0f081df03ba 0x15462a8877f091a) (w 0x154419a805f0cfd 0x12343c181c30e52 0x11d40aa45518f12 0x11ec3cb85750926)) (q (w 0x70c39484f10f4e 0x89c14441558436 0x6ac1bd877f0532 0x15440ed81df03ba) (w 0x1c440aa87a30f4e 0x1c240e187290012 0x108428587a282ab 0x33441a832909ea)))) (q (q (q (w 0xf4c2e384d30c5e 0x78c0ee83f1093e 0x1ca4004871103c2 0x5543c9821b0386) (w 0x55624687830e12 0x17144e580e508a1 0x40c3c681e303be 0x11fc2b4879702aa)) (q (w 0x70c394815500d6 0x2d820aac415033e 0x1694090873f09a6 0x76e01388ca8387) (w 0x76a0eec01f09bd 0xe3453041db80ca 0x7020efc155071e 0x299412e41e18a7e))) (q (q (w 0x2854013866e83c7 0x13f2113c0890437 0x12a42b34415810e 0x2a2c101448d8f72) (w 0xbdc499862d07e6 0x108c14e82a50a86 0x1cd439c853f10e2 0x254654883b0e56)) (q (w 0x1004472896b0212 0x159c12b848d022e 0x58a14ec155038a 0xa7439e884b13ea) (w 0xa760e283d31182 0x1ff40aa81bd03c1 0x7146a986930de6 0x716166817a837b))))) (q (q (q (q (w 0x11e4559831917f5 0x262c6bb41e18012 0x1d7c5e888aa85ef 0x6940b781e10eb6) (w 0x11408881d317ee 0x262c55984830132 0x2f3a04cc2f70012 0x74c04c818d0326)) (q (w 0x244c58ab31232 0x28045c088888133 0x2640dd80450e4a 0x1c3c0178dac808b) (w 0x2640228bf70e22 0x3bc032861c8223 0x93450d418d808a 0xf9410689f90dc2))) (q (q (w 0x27c31485ad03d2 0x38408884bd050a 0x3c4077848300ca 0x7ea077c18d008a) (w 0x8457540f18846 0x6bc07780990e22 0x2640dd8763008a 0x4d42698146808b)) (q (w 0x16d4126828e8133 0x1baa077c0450802 0x44604a809b1a2e 0x10420c6c3270f91) (w 0x101a0c9c0450fce 0x1141e841af8666 0x78619a81428377 0x2b12142c0450931)))) (q (q (q (w 0x270c41142f782aa 0x98e13183278d72 0x1140008559102d 0xc9e028832687e7) (w 0x1a4c3f682bf0d75 0x12665c486b8891b 0x12a63dc84ad102d 0x1141f885b70239)) (q (w 0x255c0b88414823b 0x114349802d0cd2 0x1ff45198160882b 0x1141e885810e7a) (w 0xd40008ae302aa 0xf2c2c684150eee 0x11424c80650e7a 0xd2416782f687a3))) (q (q (w 0x1fb415f82d308da 0x1ee434987fd0de6 0xfc42e383cb0bb6 0x5ea169c0450f9a) (w 0x5d463e84cb09a6 0x13c16982c31042 0x1a4c021800b00a2 0x171c1e5862b07a2)) (q (w 0x1f3419387dd07e2 0x13e022849900ce 0xbda028c0450919 0xc74167811d053e) (w 0x1ee43fe86f3063e 0x1143ee83f10b8e 0x47414c8412853f 0xa7c19d832f1042)))))) (q (q (q (q (q (w 0x1f34027866900a2 0x1bcc021800b00ce 0x1f7424c86930ffa 0x10e1e887b9064e) (w 0x1ae402180650e79 0x11405f826c8087 0x10c4cd875a809f 0x14656b84a28087)) (q (w 0xbcc1d9825b0595 0x2ec41ef8a4318fe 0x42208ec365032a 0x1140834109808a) (w 0x42e022810a820f 0x58a0b0c04502c1 0x1140af4163808a 0x596022816482bf))) (q (q (w 0xd5212dc1551581 0x114090429f808a 0xb3e022837c8243 0xf3a169c0450795) (w 0x11431c42f3808a 0xc7e02283d285ef 0xfc2197c04507b1 0x1142004349808a)) (q (w 0xdf6022840286ab 0x175a196c1550659 0x5541c843cb82aa 0x7be0aa81ee8723) (w 0x24aa1e7c1550b3d 0x5542d143d182aa 0xf660aa853487a7 0x21f8c0450929)))) (q (q (q (w 0x5542134001808a 0x100e022849e8803 0x12da20ac0451851 0x1142644427808a) (w 0x123602289b488db 0x28c224ac04511d1 0x55422f449982aa 0x127e02284ee88bf)) (q (w 0xdba25bc1550a75 0x3b21b7c155008a 0x11429640ed808a 0x13260228508897b) (w 0x360a277c0450a5d 0x11420d4509808a 0x14b602288708837 0x151203cc04500f1))) (q (q (w 0x1145a5452f808a 0x37602280dc8a6b 0x16ba29dc0450bbd 0x5541a34543808a) (w 0x15160aa8784868f 0x17622a8c0450b79 0x1142fc4559808a 0x1436022850c8ad3)) (q (w 0x152a2bac0450b49 0x114319454b808a 0x162602289fa8aff 0x193a2c5c0450c79) (w 0x11454a4593808a 0x167e022865a8b2b 0x19ca09bc045026d 0x1142b345a3808a))))) (q (q (q (q (w 0x1696022868a8acf 0x37a224c0450891 0x1140e040df808a 0x11405b415582aa) (w 0x70602286ba816f 0xf20a2c0450289 0x11416c403d808a 0x546022815085b3)) (q (w 0x1b520c7c045031d 0x11412945a9808a 0xb2602282c884a7 0x3a219bc045066d) (w 0x1141b540e9808a 0x16be022873e86d7 0x1c022d8c0450e25 0x11438d45b3808a))) (q (q (w 0x171602289968b7b 0x173224dc0450935 0x11412a45cd808a 0xb1602282c484ab) (w 0x70a136c04504d9 0x11414e41c3808a 0x6ec2c08162808b 0xa7639e80011096)) (q (w 0xc8c17982430241 0x5ac26242438652 0x1f61e1807c898b 0x76a0cdc19b17c9) (w 0x5ac48645d78012 0x15362a6887c8bb3 0xb7a222c0090889 0xadc1df42df82d6)))) (q (q (q (w 0xefe22b8522856f 0xc4a0cec0090339 0x2a9435e40038006 0x177e19c8b5888af) (w 0x1cf439986210ca1 0x17c629f83d28bc7 0x45408345f38412 0x1f4c6b380048bf3)) (q (w 0x44c4f28926800b 0x50c1718b6519c6 0x1f4c4c489390bb6 0x1400487430786) (w 0xbc4644143902a 0x22fec05d05c7 0x50c3be85fd0fae 0xa9c40a80050fa6))) (q (q (w 0x17c0024143880a 0x15ba002c1430e86 0xf7a0a1c2d30c16 0x2ce21e2c3db078a) (w 0x167c0908349096a 0x17446444b582ea 0x17f62e383488adf 0x1a3a308ca050ee9)) (q (w 0x3230bc6650112 0x5d434140b18162 0x2e2c000461b8f7a 0x18c601a80008c5b) (w 0xa8618f88c10541 0x18ce241847b01f1 0x67c2d080930369 0x26ea319c6330b43)))))))) (q (q (q (q (q (q (q (w 0x108c31582350632 0x134c23c85e705a6 0x1ea42cb87a502b2 0x18cc2d6861d121e) (w 0x56604f80a303d2 0x56411ac5370001 0x16b4070861d121e 0x5142d941598c66)) (q (w 0x38411a85ac8633 0x124c46442358c66 0x124e04f82350e56 0x179c2d9c117020d) (w 0x232c24980f708e6 0x239411a872b0012 0x27c070800106aa 0x9344c0878681ef))) (q (q (w 0x18a436c83e50aa2 0x56407b847f090a 0x18cc2d6809f01c2 0x1e1c1d085f481ef) (w 0x15443d4824d0a3a 0x18cc2d680e107ca 0x311c31484850db2 0x11fc04f81f308f2)) (q (w 0x17544be878a82b3 0x7c43d485970a3a 0x311c0ac825903d2 0x7cc051847f08f2) (w 0x232a04fc0f7013e 0x243a0acc0090b66 0xd5447281590a6e 0x407c84730bce)))) (q (q (q (w 0x16b407080f7013e 0x2bcc1a4409f8c66 0x28bc13a40f7841a 0x301c39e40f98d26) (w 0x1a74117842c82b3 0xe2c03c42358bb6 0x8d611a82f4885b 0x2a0a22fc45f05b9)) (q (w 0x320433744938c86 0x90401180a28a3b 0x4b40048ae70712 0x7c249438980ce) (w 0x1f140338b688b67 0x5ec1c4819a8bab 0x964342812f1152 0x74c2358a83088a))) (q (q (w 0x2411385d500ce 0x74c0428a82844f 0x19c28e80858192 0x89e2ea82270112) (w 0x19c018802d0019 0xc4a006c2270112 0x34113c06719c6 0x346b5820a8627)) (q (w 0xc058420b8626 0xe262c081648627 0x338c235c0670625 0x36006820b0f8a) (w 0xc4a105c0850d31 0xd2c033820b19c6 0x11aa105c00d0ce2 0x343388ce30696))))) (q (q (q (q (w 0x2c601880b08627 0x1a64235ca9303a5 0x82c058801f0626 0x3412380670696) (w 0x94344400d8786 0x65c5fa80028163 0x34357800d03a6 0xb8442481e2832f)) (q (w 0xf6c19185848417 0x482123c02d003e 0x91c189c13915c6 0x19c22288cf0146) (w 0x91c1898240848f 0x1eac03380a3119e 0x1682123c1970012 0x9c123832380ce))) (q (q (w 0x1af40ba8242848f 0x18fc1ed83510106 0xc4011800d0162 0x90e00487ab032e) (w 0x243d583130d45 0x147621f80828697 0x168629d80bf0e99 0xe642eac49108a5)) (q (w 0xd2c28e83db07be 0x90e0cb80070486 0xace15982b90d7d 0x1afa15cc1750979) (w 0x65c159834b80a2 0x90c1238103006e 0x2143d442438d4e 0x7a454083510b0a)))) (q (q (q (w 0x65c033844503d6 0x97c11c839c810b 0xf6c1ef83a50f82 0x90c04282b50a3a) (w 0x90e1238103032e 0x91c08184f10739 0x19c50f858e8567 0x844bf8120874b)) (q (w 0x163e00487ab02ea 0xacc2c78477006d 0x91c081800d0162 0xff416542b38486) (w 0xf7c11b82b7076a 0x1af41a883db1486 0x65c12183a5048e 0x76400142378566))) (q (q (w 0xad40e980370042 0x91c0818197046e 0x1da42e440218486 0xacc01081f303b3) (w 0x762010c197062e 0x1a9a0ecc1f3062e 0x84000814b010a 0xd440558a82810b)) (q (w 0x23220a5c02f00ce 0xbc0a5823781a2 0x32435f414b80ce 0x2140a582010487) (w 0xf6c1ef80210002 0x840008035032e 0x2140a5834a848f 0xace0cb80210002)))))) (q (q (q (q (q (w 0x1afc19489b90b3d 0x1af4159833904fe 0x52c123835104ba 0x3405880090f56) (w 0x2140108001032e 0x861c481ba801b 0x2161ed88af00ed 0x28aa0cbc1e307b5)) (q (w 0xf7c1ed82010746 0x317400041e386a6 0x2e62f780b88403 0x127a123c0bf02c5) (w 0x2b0c0dd427f9266 0x32159c7eb0ea2 0x284255400d80c2 0x44c0fb40a18146))) (q (q (w 0x340cc86a4856b 0x22c6ca419987de 0x19c00688cd1196 0x9c1e642b78332) (w 0x66400682b700c2 0xade26982f28333 0x1845d5807d0761 0x9c10b8199001a)) (q (w 0x3403083cc80fb 0x175400f407d80fa 0xce612e853307b6 0x195c03080870d8d) (w 0x3418b80070eca 0x3419c89a48697 0x21c3a243398696 0x14741f0434b8ca6)))) (q (q (q (w 0x3447d43898752 0xe24251400d80c2 0x3442787a9001a 0x20c1d483388713) (w 0x1f40cc800d0712 0x66623c8000801b 0x19c2fa884f1191 0x2a041708a148673)) (q (w 0x134c28d88c88713 0x2c03587ab0b3e 0xca41ea825d0ed2 0x9419c82bd0712) (w 0x9c006807d00c2 0x10c2f3400d801a 0x9740358258804b 0x1f61ee83db057a))) (q (q (w 0xc8a12ec01f07b5 0x2ac05042bd804e 0x90400f825908d6 0x243c3048175029e) (w 0xb411380a3119e 0x9c03580611b2a 0x11cc31440a180ce 0x14dc08b80e30bce)) (q (w 0x19c46785ad09fe 0x50c112828c8147 0x28a408b82a50836 0x179a055c3490b6e) (w 0x28c20280ab08ea 0x24c487800d0002 0x28420c802d0db2 0xac0358067004e))))) (q (q (q (q (w 0x1a4a049c2bd042e 0xca44c686830836 0x5bc00685111132 0x2ae02e86288147) (w 0x1dd430a8227804e 0x74c146c3c30dd2 0x12e02588fc857b 0x207448c81830a3d)) (q (w 0x205c15882f10716 0xccc0e8895309a6 0x6440c5881b1642 0x18ac15e816f032a) (w 0xd241698691116a 0x17fc02586670112 0x12e35b800d051a 0x1cec582808d1641))) (q (q (w 0x2074044c1fd0012 0x12c14282b1102e 0x206a0c1c2270cce 0x1843e583331656) (w 0xd041e541838306 0x65620d87b68317 0x205a0e8c0670c51 0x12c23c8485032a)) (q (w 0x31d448c8b20832b 0xd1440d881d00b6 0x6560ca81830d22 0x89e5c88d6b1641) (w 0x46419f834308bd 0x199c15883710c42 0x12c40e805b044e 0x11dc40b81830d22)))) (q (q (q (w 0x182c2ed81950002 0x11d440b419585a6 0x30fc2a1841b101a 0x60c02583c30f96) (w 0xe4a0cac1950f6e 0x7e614b821903f2 0x2fc10cc13902c9 0x60c00186b6844f)) (q (w 0x6560ca8ce303a2 0x8b413883010721 0x1c420381a31326 0x5d42a985db0c56) (w 0x1fe41b982d3068a 0x1a440ca881b0096 0x746004873b0306 0x7ec119814f03bd))) (q (q (w 0x18ac03881a31326 0x1f6c16985530bb6 0x5d402587f903a2 0x206c1a280090e76) (w 0x1c60c18691032a 0x1d640d681350241 0x65440d817500e2 0x2439d81830d22)) (q (w 0x60e1e78b9680e3 0x137c2cc84330b0d 0x6b609c81c2832b 0x246c0b281350051) (w 0x10b414f4029817e 0x74623f80008387 0x1eb20efc36909bd 0xc7c2e185af147a))))))) (q (q (q (q (q (q (w 0x8ce13281d4845b 0x179a132c4b70bd1 0xcc4128428d864e 0x83400b82a50656) (w 0x1d2c3a985b11572 0x203a128c75b0eae 0x2ae2158c7b50836 0x1c143de881b049a)) (q (w 0x100a15ec3330dba 0x56430f42f189a6 0xa12191c32f132a 0x247c12a4327855a) (w 0xcfe19285b08673 0x1ea21a1c33306dd 0xdbc3a043718b2e 0x15621c4c7390e6a))) (q (q (w 0x2084409881b054a 0xb9a1c9c7bd0fc2 0x204c1528a2d041a 0xb9e3de87e11042) (w 0x154406e89990e75 0x5c2ee87bc8747 0x42c3868108874b 0xec627988048753)) (q (w 0x125a1eac01b0cdd 0x12c43b043e18f52 0xff63a486530cf6 0x2fba203c2a50469) (w 0xfe41744419964e 0x182c203442d87ee 0x120e241800088bf 0xe962ee83a51041)))) (q (q (q (w 0x128e1fb83f914fd 0x1bca255c94b09dd 0x592279c095020a 0xb345b541a7834e) (w 0x182c19e818a8a3b 0xeec19e83ca8317 0x128c152841b002e 0x4e40b981608a3f)) (q (w 0xc7c460873902c3 0x16002866e8a67 0x68422684610aa1 0x14fc303862709b2) (w 0xf94226c31f12f2 0x8c443c82f488c3 0x1ac4118c423038e 0xf4a2a9c6b90d36))) (q (q (w 0x108419043d3844a 0x159a190c4af07ae 0x110423f80010462 0x26822c3c2d30c16) (w 0x12c40d983b31492 0xe5c5d141b38756 0x14fc31382fe8b1f 0x1e619480788b3f)) (q (w 0x12f22d7c4b104ad 0xe2c30c45c98652 0x1a7440745d5802e 0x12522f4c333018e) (w 0x62e169841b0316 0xb3406283331459 0x12561d089c30c32 0x1856409823b0fc1))))) (q (q (q (q (w 0xf2a30ec24d01ed 0x1a620f6c1ed04e2 0x73417a43cb87c2 0xf741948299097a) (w 0x73621183ab01a2 0x1d2a101c4e50405 0x137c3df43e1918e 0x165c23f863489cb)) (q (w 0x6fc18186028c3f 0x226c2854603825a 0x4b40df83030a17 0x18861d084de8607) (w 0x159c0b783c90d51 0xb4c30582348c67 0x15dc1668af0846b 0x108405145779116))) (q (q (w 0x1bac4d1841102e2 0x18bc46080950136 0x21b425d4639863e 0xf6c457860e8c7b) (w 0x4b413b81f88c7f 0x9de086800083f3 0xf72215c42b0f79 0xeb61e2860f075a)) (q (w 0x19ea322c4d30ae9 0xd84307464f896a 0x15c2307c63f0a0a 0x79405d8421040a) (w 0x23cc32981090942 0x292416542058eb6 0x12c3f5457187ba 0x1c603887ea8097)))) (q (q (q (w 0x324a32bc8b90e45 0x7b4213465b9172 0x247c1c441ed8556 0xd0419343898e7a) (w 0xd061c585e2864f 0x178e65485e91929 0x69e05f81a70a6d 0x4ec18c821104b5)) (q (w 0x1d4c05f81650936 0x1d6439287570d92 0x7b209dc31f1182 0x3c20f6c2d30c16) (w 0x1ed43de861b0856 0x190c2a040f18f72 0x1d2a12dc0090756 0xc663ab874f0476))) (q (q (w 0x9b43af449b8bfa 0x194a136c0bf0cf6 0x15063ab874b0036 0x1d6c33d82b90ebd) (w 0x12dc2af42b98eae 0x186e1c584268bfb 0x1d4409284e10251 0x197e2bd81d28253)) (q (w 0x19ae0dd85810ec2 0xde42ba89c7089d 0xcbc31b838b06ee 0xde6071853686ef) (w 0x357229bc52101fd 0x16840fb457580c2 0xd4000847703ef 0xb40dd85470012)))))) (q (q (q (q (q (w 0x14c22245a188fa 0x1682029c4a70b2e 0x4a403845a18902 0x17143b041298002) (w 0x19c60dd8547017e 0x1712339c53b0001 0xd0233bc1bb0a8e 0xd060048385005a)) (q (w 0x2b7413e80530711 0x22d41a082450aa2 0x1c439986350692 0x11f401a80010bee) (w 0x243a184810012 0x17f21a0c5a108ee 0x1ce406086c50e6a 0x1c401a80010cee))) (q (q (w 0x24398872508fa 0x3062d083410902 0x23743678b7517ad 0x5c194875f0716) (w 0x1d6c2d883e10316 0x22d43a9874b0eae 0x1842c543418692 0x8342518a508713)) (q (w 0xcc419582a5002e 0x162e03385ac8657 0x6342fec05d0b59 0x5c1c58b350b16) (w 0x325442580bf0836 0xd0407f847f0002 0xd240dd88b50b02 0xd0606084410012)))) (q (q (q (w 0xd061a083130ea1 0x162e2d68101119d 0x9c59a813f0c35 0x1604033858a8c37) (w 0x30430d867f8376 0x942345c47f0002 0x434580c50a6e 0x16dc1b9844108fe)) (q (w 0x6ec2c08349116a 0x106a128c0c10682 0x1a36411868b8666 0x11cc1a082510fe5) (w 0xa8c05980f484a3 0x3d66ae85b08167 0x3d407f83c71909 0xa8e0dd85810012))) (q (q (w 0xe2c3518b750005 0x197c3a5875b002e 0x433f80610546 0x16041a488b508fe) (w 0x19fc00042a38376 0x6ec2c085368683 0xf1e23f80010ec2 0x3fa151c0c10546)) (q (w 0x171c00483190bc6 0x6ec2c08349116a 0x1d3c4bd80fe8a6f 0x178e0dd85810012) (w 0x178c16a81ad0631 0x171c23f80010a6e 0x94415180c50692 0x24cc0e841ad8182))))) (q (q (q (q (w 0x6ec2c0800901fe 0x11ec23981ad0ea2 0x1efc3468828835b 0x197c03080f484a3) (w 0xa8e06081bb0b02 0xa8c243802f0ae5 0xa8e06081ad12e2 0x1d3c3a583e10959)) (q (w 0xe3419380108a6f 0x1ef41f28423071e 0x1ed43d887ad0f72 0x14da008c31f0c5e) (w 0x16041a485b70cbe 0x30415180710376 0xab417c42a3835a 0xa5c142829f04d2))) (q (q (w 0x134c166850b0652 0xf9406184bb097e 0x1b5c3dc813901fe 0x16043a587b50f62) (w 0x30e18f89790376 0x13c428582cd0d85 0x100c20c82da84d3 0x16ec311826909a6)) (q (w 0x15dc11083d103de 0x5c19482fd10c6 0x1d6c56c85b107c2 0xd2445a85b70ea6) (w 0xcbc31b831f12f2 0x1604061865f062e 0x6b403882a30376 0x24645ff40c38182)))) (q (q (q (w 0x160432f874a83df 0x1f0c3ad42698376 0x197c1a485b70eae 0x160406180c504d2) (w 0x3062061c0c10376 0x24cc0718145828a 0x4343f484350002 0x1c400487510dc6)) (q (w 0x6b4061832f0c6e 0x3d4030833e8187 0x207ac0c10626 0x233c4398027040a) (w 0x151c1a485b700ce 0x1d2c169860b0376 0x2dc4089834c840b 0xca410282c916ca))) (q (q (w 0x182c3ad85b107c2 0x30407a831305a6 0x197c3a840c38186 0x30e0dd85810186) (w 0xf4207ac06710e5 0xbf427a8863198a 0xc7c4bc8285084e 0x1eea102c32f0c6e)) (q (w 0xa1c329844b0262 0x10841028299054e 0x3d400087071356 0xc7c317800906e6) (w 0x1d5c3a9832f0c6e 0xd2445a83bb15b2 0x15d414240f5862e 0xad42574131824a))))))))) (q (q (q (q (q (q (q (q (w 0x1c1c21081310532 0x112c22d84790002 0x2407a874f049a 0x18bc0dd854700e2) (w 0x4941978637063e 0x3d63af8ad90e96 0x1d7c07a80c70189 0xd242e3874b0eae)) (q (w 0x6ec2c0865f024a 0x197c0d8876081eb 0x11d40dd858101ea 0x30e06181ad0182) (w 0xdbc19e81ed07a1 0x10441f5855d064e 0x108c23f8001017e 0x1ed43d887b90f7a))) (q (q (w 0x18bc22080c30182 0x98c2f340f5863e 0xd2445a861b0baa 0x7c030846a8263) (w 0x17a2098c0c10262 0x6b61a488b50b8e 0x208c40a89b30435 0x40d680c50262)) (q (w 0xb4c30580c308fe 0x644235413181ea 0x2374536819183a6 0xe2c41481ad8c86) (w 0x3d40988821002e 0x3d61a488b50186 0x11fc09f84e1016d 0x742098c7ed042e)))) (q (q (q (w 0x1fa409880c50b7e 0x3d43f6883f0f5e 0x3d6060831f0c5e 0x11140bd812f0981) (w 0x196a097c12d00ce 0x2c1432b4131960a 0x81608186e483db 0xd6c5c885ef159d)) (q (w 0x8160048b05040a 0x14e0298da1082d 0x86c08c85210211 0x85e0dd85471046) (w 0x1604106802906d5 0xa618f862f0376 0x1efc10b80c5102a 0x14c23f80010182))) (q (q (w 0x11cc23d80c301ea 0xe0c1c5850281eb 0x324a096c12d00c2 0xe2c46e85070322) (w 0x85e1a488b5074a 0x86e09f82a51b49 0xe2c10d85a90359 0x85c1a488b5074a)) (q (w 0xd2445a812d018a 0x3d4060823312e2 0x141c260412d8186 0x23740c88462835b) (w 0x6b406283a50716 0x6462838349116a 0x3d411980c1025a 0x1384159412d8186))))) (q (q (q (q (w 0x17bc54142178002 0x85c5c88acf0437 0x141c119812d021a 0x2086c0f50186) (w 0x44c087876119fa 0x151c004806d16ca 0x184295410f8376 0xd2445a86bf0142)) (q (w 0x2852050c251018a 0x4b667180610006 0xa946b58b911a41 0x31459585fb027e) (w 0x1efc35f8ce3025a 0x2860508349116a 0x4343f9810d0182 0x4b61bc8000821b))) (q (q (w 0x2c145c58bd70e46 0xa7a046c08d03fa 0x23461a831d1606 0x90406283490b8e) (w 0x18d40d880710012 0x325433b41fd88ea 0x16ca10bc0090e96 0x94623a808d0362)) (q (w 0x30d414f838b0925 0x1c40fe808d04a2 0x19da0fec4750362 0x98e3b082518a42) (w 0x7f423a8b8b0002 0x3d4038810d024a 0x109a061c0c30182 0x35c0ea40f58372)))) (q (q (q (w 0xe2c46e81d31152 0x3043998c49084e 0x243a180090186 0x17c206bc4730186) (w 0x1b1439a8741064e 0x218c12a82fd0e7a 0x3124213832f0c6e 0x1b3c544410d8e66)) (q (w 0x1c456e810d00b6 0x109c1c588dd0092 0x43600487331892 0x2412a89110e65) (w 0x16c2528a88824b 0x12446e810d024a 0x1ccc62484270716 0xd140e0410d8012))) (q (q (w 0x2c6459686790ca2 0x6c44a9874103a6 0x35c3968733021a 0x1d0c00480c10186) (w 0x312086c0090186 0x8cc3a085a9035a 0x1d0c00487331892 0xa0c23541258012)) (q (w 0x22d40e98b19165a 0x1ccc0d889530692 0x4343a181250012 0x2406080c301ae) (w 0x44c2bd81d68183 0xb4c2c0860b05ba 0x1e0415287490376 0x111422d847d0b0a)))))) (q (q (q (q (q (w 0x79c0f481eb08b2 0x2c003809f0f16 0x19da061c0c10f3a 0x1214000848112de) (w 0x304189874881af 0x8cc1c18190821b 0x1e0400b838b03d2 0xd2445a878b01ae)) (q (w 0x1e7406180710e92 0x35c050810d0182 0x1d243c580c300e2 0x30e23b80a18182) (w 0x43423981fd0f51 0x3043c580a10186 0x30e26982d88143 0x1ad408c80bf0211))) (q (q (w 0x142a086c6b90c92 0x8341a74119859a 0x129c1f68596824b 0x6ec2c082468323) (w 0x1d6c25885408373 0x325c07f41c18e92 0x11fc23e80010382 0x6ec2c08061018a)) (q (w 0xf6a0bfcb0502fe 0x75e0b583970a9a 0x7f60e983ab1525 0xf7c1ed849100ed) (w 0x1d6a03bc4bd0652 0x2c40ba8077190a 0x160423e83c302fe 0x1af435a81d70376)))) (q (q (q (w 0xe1203bc17f03fa 0xe5c186851708aa 0x3fc613831c83af 0x171c2f182d5017e) (w 0xa0e0dd85810692 0x1a3c409833b0969 0x11fc00081d70506 0x1de0bf8077018a)) (q (w 0xf6c0cb83530739 0x4bc05a847f04b2 0x11b205ac0770012 0x28bc4d5412f8846) (w 0x11fc086800082ff 0x96c0dd85470962 0x24640f6410d80ee 0x2412c810c832f))) (q (q (w 0x150a0ebc0a100ee 0xa641ef82838652 0x18ac06280f11312 0xa1e1a482d30b6e) (w 0x96c0eb82978d6a 0x2405a847d04b2 0x162a05ac0a100ee 0x75e1d780070016)) (q (w 0x1d2415c8329076d 0x6ec2c081d70626 0x1e620ebc0350002 0x2a0a06bc74901ae) (w 0x75c28380d7075e 0x2c842928a6c83af 0xa8e48c88b90262 0x65a15ac3130a81))))) (q (q (q (q (w 0xc4c0e042a38546 0x31419182a30002 0xc7c3178b0500c2 0xa8e14881d70012) (w 0x14414884911945 0x14421d83da8593 0x108c38340518592 0xc4c3ad87570ebe)) (q (w 0xb2618f862f0012 0x7cc015897d0ae1 0xdf435b42d983e2 0xca41ed80d10716) (w 0x3c427482d5063a 0xb6402880c50646 0xa4415182c90002 0xb4c31583490b8e))) (q (q (w 0x75c004831f0c5e 0x65c106813080a3 0xdb416680cd090e 0x237406283290bb2) (w 0xe5c12083db1492 0x241a485c70c6a 0x1440d642a3872a 0x355c1548558835b)) (q (w 0x4c45908d210cc6 0x4c648c88b9032e 0xb560dd85470a75 0x2fc406874d19f9) (w 0x4c400081c105aa 0x12c20e0c1bb0a8e 0x2e60e08b910172 0x1a420e0cbd10571)))) (q (q (q (w 0x2a0a15cc81b04ea 0x6b406280b98172 0x75c02885070546 0x9ba05ac0a1016a) (w 0xd4410583db0472 0x13b20d6c3ff0d56 0x11f40d681d788fe 0x742137c3071656)) (q (w 0x1c00582590b16 0x240dd858104de 0xb6e09c863c84df 0x8b61ed83290459) (w 0x328c237823d06b9 0x448c822d074e 0x134c0048323056a 0x31418c813901be))) (q (q (w 0x8cc14885c7060e 0xd241bd81ab035a 0x172c06240df84de 0x1e1c0ec87990272) (w 0xa4406f87490f2a 0x9bc18f89790466 0x2d605080b509e2 0x186421b83990a4d)) (q (w 0x1d7c69c874a8357 0x7440d6c75b0eae 0xc7c31780c503b3 0x128413a8646845b) (w 0x20a410680f90846 0x64c1088a4c81f3 0xc7c317842312ba 0x6ec2c080bf026e))))))) (q (q (q (q (q (q (w 0x293401c801284eb 0x19a448d898909fe 0x2fc09b87b9145e 0x6c33640138b02) (w 0x6ec00982750f7a 0xc7c31783490b6e 0x18fc14180f08027 0x11fc00080130a52)) (q (w 0xb4c31580c50882 0x11f41e381ab045a 0x260405080b5102a 0x13c21186928037) (w 0xa6419483de8073 0x108c0ba82f509de 0x1afa116c2d30c16 0xe720a5c0610296))) (q (q (w 0x52c1a08061004e 0x408081ac8297 0x52c062881508fe 0xc7c31781bb0b02) (w 0x1f40f1839c8203 0x1f6080801f08fe 0xc7c3178c6512b9 0x2fc21886b91052)) (q (w 0x6b408084410026 0x31418f862f0002 0x6c23f881500fa 0x40623e80a1016a) (w 0x1f408082871029 0x2d400d80a108fa 0x116446d84708037 0x2c0f381f3013e)))) (q (q (q (w 0x6c03ec1eb000e 0x8b4348401b816a 0x2fc33b881b102e 0x151c01681f6813f) (w 0x2401a80010376 0x16b429286088203 0xbc14686d90c52 0xc7c31782c90002)) (q (w 0x2fc16a414b80ba 0x205402e82e30002 0xb2445941e38a52 0x2431a824100ce) (w 0x27c091800083e7 0x3c40ea811301f2 0x171c0f980c50382 0xb4c315860b0692))) (q (q (w 0x27e40a81e30202 0x31943f182a902a1 0x208c091c66f0f7e 0x314015881d03c7) (w 0x16fc3db41f380c2 0x6b405f867701b2 0xc7c31781f30002 0x40403080c5013e)) (q (w 0x8b4414409f902a 0x2c40ea81131046 0x2c640a83c3013e 0x182c62e8abd01f1) (w 0xb4c315810101e2 0x171c05880c5013e 0x83415c812d0692 0x3c40e083490b8e))))) (q (q (q (q (w 0x40404f80b1018a 0x27e40a82d30c56 0x2d4050801b0f52 0x2c647984fe8037) (w 0x58a07cc0bf01fe 0x40e980bf02de 0x4060dd858108fe 0xa2c0b1c45b170d)) (q (w 0x4059874d05ba 0xd242db831b08fe 0x1ed415482d30c16 0x203c307866508fa) (w 0x6ac0eb40b38202 0x11f43078b2b0166 0x1aac11c83da8167 0xd44042410186a2))) (q (q (w 0xd242e38319018a 0x4042a080c4810b 0x2fc07f875b010a 0x6ec2c0847f0002) (w 0x1832042c0b308fa 0xecc2dc8463024e 0x301400f830b087a 0x47416185051ad6)) (q (w 0x49e1a8825c823b 0x3140148d4909fd 0x11fc000811d024e 0x2054059847d010a) (w 0xd841d6407d80fa 0x25c40364085878a 0x19ac31a80090482 0x1b603e8b2b010a)))) (q (q (q (w 0xd40dd85470ce5 0xd401680010a42 0x19dc35b403580fa 0x1d8462e8001017e) (w 0x2072042c07d0586 0x40406283230246 0x1b401a80850012 0x368c41140b380fa)) (q (w 0x49c06287bf0cde 0xd242db80850166 0xd640a803500da 0x28405a801b0f52) (w 0x1b62a1874a8037 0x21640d804f0d21 0x160403683790112 0x2265c580010376))) (q (q (w 0x1d5c189825b0d69 0x11dc19480c50112 0x28423984690502 0x4b43cc40b38036) (w 0x1d243ca847308f2 0x2ce00d80b3016b 0x1d62080c4730035 0x19dc40e411d8892)) (q (w 0x2fc03080c5023a 0x11dc5c587bf0002 0x10fc45e84528247 0x19dc042412785de) (w 0x6ec2c080bf04da 0x2054091862d010b 0x2cc00d81010247 0x40608e87568167)))))) (q (q (q (q (q (w 0x40435a83791039 0x130c00080c50f7e 0x11dc27583b51716 0x6c423983bf0a46) (w 0x6c05980b50203 0x193c3af401b8142 0xda059c0c517a2 0xbc00040378206)) (q (w 0xae0158000805f 0x4ca05ac103090d 0x40c326411d8206 0x4ce5f08000825b) (w 0x2067c103019d 0x22e400041ab9232 0x7ce081850c83af 0xd6a0fbc1030b49))) (q (q (w 0x40c276422d8206 0x63e081818e8473 0xfca0e7c1cf0001 0x40c14e425d8206) (w 0x40e081812884eb 0x2094c61f0001 0x7b400041ef83de 0x65e0cb800083db)) (q (w 0x2140c2d90001 0x31d400041318262 0xa0e00685fe8003 0x2642143c03b0211) (w 0x257409b81930422 0x64e2838190826f 0x29c054811d03a9 0x185c08ec05d0062)))) (q (q (q (w 0x65e0cb86168423 0x87c14ec3a108d5 0x182469c85e6843f 0x17458285ef1926) (w 0x3c215acb91004e 0x18bc15a8c350a86 0x34169831f0c56 0x4a15ac0a10506)) (q (w 0x6ec058858101fe 0x17b430440b1817e 0xa0c36c820d0bce 0x1aa215cc05d017e) (w 0x2aec0ea811313ca 0x87c14182b904c2 0x11f405082b5027e 0x9c2fe426183a2))) (q (q (w 0xa7614e86b4856b 0x74c1d080730101 0x1ce130829d0d6a 0x324c21182d3197d) (w 0x17bc0c08a6d1a42 0xa0c0068b05040a 0x16fa0e9cb910142 0x16dc17380f10072)) (q (w 0x18ac2c085c30c5e 0x6ec18f83490bb6 0xe661a803d05a6 0x2401c81d30161) (w 0xe60508283001a 0xccc0ea81130829 0x1fa4409880f0f6a 0xa0c0e880730072))))) (q (q (q (q (w 0xe623e84410142 0x1a6201ec0270add 0xf44148823025e 0x28414181d1017e) (w 0xf543df403d8072 0xa0c01e81d11046 0x205401c847d0142 0x16040d340398072)) (q (w 0x11cc01c403d8376 0x1d6c3e1874a8073 0x160402980ff00e7 0x6c41a485b70376) (w 0xa43d740b1817e 0xa0c01c847d0162 0xe401585d10142 0x46718c928163))) (q (q (w 0x6ec2c080f881e3 0x3e4595861681f3 0x744058822d00a6 0xa0c00481b108fa) (w 0x1d4201cc0390142 0xf440a405380e6 0xe40e88761007b 0x3241f282da8073)) (q (w 0x340a5829d0382 0x1ce141831f12f2 0x7b2029c0530ead 0x29b40c08afd0846) (w 0x87c09f81d7051a 0xb4c03985070056 0x1c400681ab0c5a 0x28401780390c62)))) (q (q (q (w 0xa0c15d834880e7 0x1efc015813f0b5a 0x18c4039862d12e2 0x1ce050802f0072) (w 0x7bc09c86c10e45 0x18b402d82330356 0x618f89790002 0x14c0008971021d)) (q (w 0x1cc1a4862d0b6e 0x18c40388283001a 0x9a2000c0390142 0x18bc00483230a4a) (w 0x4c4235405b863e 0xe2c0cb805b0a0e 0xe4c100813f0a6a 0x9dc0388283001a))) (q (q (w 0x28431680010c62 0xa942cd405b8072 0x16c11980f10646 0x9dc00681ab0c5a) (w 0x18c400083490b6e 0x16e01c80090142 0x4038820103c5 0x16c31682830c62)) (q (w 0xa72000c0a10072 0x40388379056a 0x1b43ab405b8072 0x34016805b064a) (w 0x14a02dc0a10506 0xb41a485b704a2 0xe4038800100b6 0x16e59680a10506)))))))) (q (q (q (q (q (q (q (w 0x28406b811d043d 0x1b602d80010072 0x1b404680850539 0x1b601c80710002) (w 0x38c1bc874d04a5 0x16dc10f808d00a6 0x284141806d0692 0x16c01c80710002)) (q (w 0x1c4338800080a7 0x14c02dc8150072 0xee41bc865280a7 0x2ca036c3490b6e) (w 0x160432f82c9011a 0x47404240738376 0x185a058c0d70422 0x40c058808d010a))) (q (q (w 0x40dd8547005a 0x216050803900e2 0x141c1bc821b0e45 0x1cc18f862f035a) (w 0xa0c0008085001a 0x2e4401c80710142 0x93451f4073965a 0x40c03687d90cca)) (q (w 0x151c042821700e6 0x14c1a485b70376 0x1c400080a10506 0x4ea029c05b0072) (w 0x240d882330cbe 0x14c13181bb0b02 0xa0c01c80710002 0xe623d80018142)))) (q (q (q (w 0x157a029c4830001 0x1b6047805b8aaa 0x1ce21982030a1d 0x105a01dc03b19f9) (w 0x23e60c808588b6 0x1a8c55d8023119d 0x25c40dd854701fa 0x4240805300e2)) (q (w 0x14dc3a840a18072 0xd242a385b701fa 0x120423a80a10376 0x4029803900e2) (w 0x151c07e40018ec2 0x1c400080a18376 0x302000c0530072 0x24000872b0f56))) (q (q (w 0x168414b810d0003 0x6c006807704b6 0x76414140398002 0xf40e840538036) (w 0x168418f862f00a6 0xe623d84730072 0x408080df00f9 0x96201cc03908f6)) (q (w 0x1ea4000800900ee 0xe623d84730072 0xf600081b104dd 0x401e847300f9) (w 0x2e201cc47b0072 0x168402885070546 0x6c14180010072 0x2340fe86b4807b))))) (q (q (q (q (w 0x11a41948089101a 0x401c85a1007a 0xa0200dc01b0506 0x1e643ca83790332) (w 0xe42d0801b0e92 0x48c04f401b8002 0x1ea400d80010072 0x364c000401b8036)) (q (w 0x14615484ac807b 0x194c258820b0165 0x41a485b700a2 0x16843a580390eb2) (w 0x6423140538e9e 0x82c5c883b3148a 0xe5402886530962 0xf43a780530a0e))) (q (q (w 0x16843ac875b0e96 0x401c83490b6e 0x1972029c3130033 0xfa2038c7dd1b3a) (w 0x38c0388b1104ca 0x25405e86a90d6e 0x151c2d084b105aa 0x101419786370376)) (q (w 0x30cc241803d0032 0x401c801b00a6 0xe402985071506 0x6423a801a8033) (w 0x1d2432f84d08033 0x640f581e90016 0x6600481bb0b02 0x6440e403d8ec2)))) (q (q (q (w 0x120c00d40198072 0x134c0e2831c8037 0x239c16784cb026a 0x171c169862b034a) (w 0x62029c6910692 0x151c01e801b01fa 0x7c17740198376 0xf61b28a428037)) (q (w 0x1d2c32980510e9d 0xa442d087590eb6 0x6418383490b6e 0x160432f80010072) (w 0x6401c82330376 0x2072038c76100a3 0x8e201cc0510072 0x2cac189848303f2))) (q (q (w 0x14401a85a10c1e 0xd603880010032 0xe403880a10401 0xaa425687e280e3) (w 0x16dc3df866f1046 0xd401c80710692 0x40201ac5a100a2 0x64000803508ea)) (q (w 0x7ac1898596806b 0xd400c874903d2 0x43aa80350f52 0xa0c0c540018012) (w 0x31c141400981d2 0x1d9c1a4818b0b8e 0x1dcc3b687771496 0x1d2a00cc0010ede)))))) (q (q (q (q (q (w 0x1d5c3ad83e10012 0x640b987530ea2 0x56c02281d08013 0x4e40b98120806b) (w 0x110400c80090073 0x2aec30a400988fa 0xa0c35e8ab9048a 0xd242db85c7006a)) (q (w 0x1fc43de88211026 0x423e80090ef6 0x18ac2cf400988e6 0x70a00cc17305a6) (w 0x7dc35c80930dba 0xc7201ac1731452 0x29431184d705f6 0xccc07486eb00a3))) (q (q (w 0x2aec357407187ee 0x292c0c5876680ef 0x1dbc3b9876d0eee 0x56c02284410002) (w 0x250203ec1d108fa 0x292c3b38423017e 0x43b9876d0eee 0x171c03882748113)) (q (w 0x407984ef05e6 0x224199817302b6 0x11f40e8807d0506 0x8342be40098012) (w 0x1fa43f687af107e 0xa0c04481730012 0x260e8847d00fa 0x43bd815b0089)))) (q (q (q (w 0x2244f282828113 0x208440982a5022e 0x243bd87f10f7a 0x11cc000847d03a2) (w 0x226000877c8013 0x5cc141833301d9 0x1fcc004807d0112 0x2600488290012)) (q (w 0x2203ec0930649 0xb84329400988e6 0x1d6c25e811b0652 0x43a2883b08e6) (w 0x3441d58078811b 0x1d5c448808c80f3 0x240ad80010e92 0x4b42d784bc811b))) (q (q (w 0x2563b287730eee 0x25404fc17300f1 0x34442783290532 0x256169860b02b6) (w 0x33444d1809902bd 0x6ec2c082d30c56 0x108c05f841107c6 0x1d9a04cc31f0c5e)) (q (w 0x95c1d784b10ab6 0x1ddc05f84230132 0x2860ad87650ee6 0x2540508a290d71) (w 0x2404684730002 0x174465408d83a2 0x4514877c812b 0x23448381d1011a))))) (q (q (q (q (w 0x40508744811b 0x1d241d781ac8143 0xc7c31781390166 0x2ce2e486928163) (w 0x2ca05cc3af076e 0x6b400982e10962 0x13c18f862f0172 0x2c412c81bb0b02)) (q (w 0x11040ad80bf02be 0x16040468283001a 0x74405081730376 0xca415b40138012) (w 0x1ad406883ab0a36 0x2405081730026 0x224009c47303a2 0x5cc0dc81d0811b))) (q (q (w 0x4e0098815011a 0x213c34283b30cd9 0x1e9406e86bd0236 0xa644ec8694811b) (w 0x74435e884f0756 0x2084000877b0012 0x20a400982d30c16 0x226a004c4730026)) (q (w 0x4e288850f1692 0x562b0801501b5 0x28626f8303003d 0x1d5a058c0bf02c9) (w 0x3392059c6c901ce 0x2cc09c80b10dd6 0x6ec2c08547022e 0x30618f89790173)))) (q (q (q (w 0x159c0b784db09bd 0x1d1411387728193 0x35e0dd85810002 0x36e1fd83f50975) (w 0x2cc30286390aad 0xba41fc8273105e 0x56c0518421016e 0x6ec2a382d30c16)) (q (w 0x16fc3d840a3822e 0x69406083f70fea 0x56c4d385670146 0x18bc169858d09e2) (w 0x592051c0d7063e 0x56c051884b02b2 0x1d9a051c1bb0b02 0xa600087730052))) (q (q (w 0x3260648465082d 0x32406bc17f101d 0xf8c05081a50052 0x11f4051815704b2) (w 0xc7c317844102b6 0x1d9a051c00903a2 0x1dcc3b687770f86 0x3261a485b70002)) (q (w 0x1d2c54b81631571 0x14e407082190ea2 0x37e08b831b017e 0x110406f87f50171) (w 0x37e141800909e2 0x1d6c42581c91345 0x182c0ad80c901be 0x6ec2c0854705a6))))))) (q (q (w 0xc7c4bc83490b6e 0x11f4051828303a2 0xd8c1b382d68193 0x2a5c14d845b002a) (w 0x1fa435a87b50116 0xb4c305811709fe 0x56c12c82830052 0x55c1f180d70012)) (w 0x28c141847d0192 0x56c0e8831f0c5e 0x158012 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,98966583836811),(2,76170222490760163394969632),(4,1117021915640709175),(6,1761313),(7,45195780318025012126042923592916860945),(8,2765619113909768324651338066499130726038487072),(9,7505108117011886765905584742883378),(10,76473413586253047188111415),(11,12987016787981905813536),(12,36574212369420679503077410),(13,72846082648517507167043698),(14,127005874454574),(15,995415378846400626),(16,3691397158),(18,16107257968),(21,1187886),(23,1138734),(25,1117024664419754081),(26,42041865998558593262277939124433707040),(27,113259362467887),(28,544998781192986679),(29,91277847348960285098778641),(30,136904298832025),(31,136354878382177),(32,76473745609629226134683762),(33,16107331696),(34,614090803521155609590000640032),(36,119309226369078),(37,128657893703713),(38,120960440311955),(39,11437526317883374034969),(40,103367474628629381480374306),(41,4746613740603038169623582967529527),(43,873799495061749898),(45,19395280930),(49,126456119107681),(54,3689637063811974496272),(55,1008911879848075288),(56,56829162073630848244487627418270097464),(57,626472924107896618388603551928),(58,127008090284239),(59,1139533865725542496),(60,9335065897532974964792),(62,74961665795207882796113978),(66,139104931954797),(68,16912957504),(70,5132063715989863251248070200328224),(71,896345062187697962217592283183),(73,123159732002961),(74,105563385053248),(76,36574175471406391864254511),(78,106663836270730),(79,9335065897532974964791),(80,76473745605120128278085746),(82,26911473698),(83,106663970488458),(84,106664238923914),(85,128653129236586),(86,12987016787981905887309),(87,9335174029561080242357),(88,1396172513025081391),(89,6125857208939837515174258799935535),(90,1080992568866095151),(91,62129386946608),(92,503656122120693068906566349089952118530095),(96,38219077704142980771930090935165575215),(97,9039895508439943045175),(98,14362820694),(99,12618117938603604238415),(101,1135039060378001455),(102,1540279456911474758),(103,569508639911113083534466506799),(104,139103322177693),(105,91282754682830183748558895),(108,9150666053128802877545),(109,203417369485362),(110,35737886392352),(114,54979474079787),(117,1139547610023633080),(119,58829979639878),(121,28724166703),(122,9335173960282921369632),(123,56630687948874),(125,886437612163876186140134916160),(130,11142342363015744405542),(131,166029477404714),(132,166029477404710),(133,166029410254886),(136,1612415116274950179),(140,75264635318065312367755347),(143,6125901788082387373775800200724527),(144,3758546994),(146,31133418919791602235465760),(147,1085491219684409501),(148,9335174024062179360814),(149,9335047902377999753249),(153,105562914684974),(155,59489240657967762829129615321139175462),(157,579425458483194323610227916847),(158,1017933924591100018),(159,1080987069696835665),(160,9187496482082192269426),(161,36271944012010680888983586),(162,60149899551322165053750055607673864226),(163,134155586650226),(164,1017931725567844466),(166,837769598330101906),(167,63225878478903),(168,481935193277063238),(170,123314123386406114666217497),(176,11437526324481114988599),(178,170427993702438),(180,109411771653779054783848495),(181,139103322202307),(182,71284395073523871631597069622498222105),(189,134154512908402),(193,4317051578586774470728),(194,70730646931632093450993728),(198,8486511197880870289497),(199,11142698190821445197862),(200,76473745587089785239273586),(201,626472924366164551715769466994),(202,76473745609625927599800434),(204,1974318),(205,8154442781860782784658),(206,1116999372497895562),(209,1585320401323098144),(210,14362787926),(212,36573585072016539659739153),(215,12987052816778589241376),(217,76473708689112332649078929),(218,6711361570),(219,3309632),(221,432),(222,594257162170635459568094158895),(223,139104933027954),(225,76469022639588679740751904),(230,7464553199811563294391407538085921),(231,1008911879445528609),(232,1925166),(237,105565398376512),(238,9335174017465445892210),(239,626472924513693461711967944818),(240,12986944724889504055321),(241,623994323835492708184163704919),(242,1504264403250888721),(249,91282164170829999760597030),(251,8855085709464812511264),(253,1693419987324829752),(255,1139544861915750605),(263,1693419988130267224),(265,517949695235383321),(266,98531328466168114862940166),(270,111225603132089712731619362),(280,7464226349789387355821756234801186),(282,2434168957718266375670545084858400),(283,1013428673951449226),(285,12618090917005437362255),(287,963886882650996851),(288,8338914727845095194738),(289,995381289757335585),(291,1396172513092231215),(293,9335043395481851289746),(295,1486237360491970635),(296,9298194899891741188143),(297,3221610538),(298,8855446074959027961910),(299,1116998272919207993),(300,107214867447922),(302,8855491059270000443439),(303,1085491219483205826),(307,1121520016837673154),(309,1630361895557537869),(310,767597784620625276638343913519),(316,1013429226861772953),(317,9335151509363584729282),(318,986406528108871734),(319,69521499588894111385903146),(321,704545),(322,53332220182560),(323,11142198237931459846161),(324,1504246261309063238),(325,183623811194954),(327,183623744045126),(328,16980386011),(329,8486475169637500330190),(330,1139547610023682162),(335,53332488683552),(336,517949695235383329),(344,72544035606949261717733408),(345,8634085135073625374767),(346,126454106038374),(350,3724562048144186147649983250289886297890431063),(351,8855446079355061403737),(352,127005807738934),(353,1121520015293784209),(354,517967839459205205),(359,66524144877593),(361,413),(367,76473450434699150415782092),(370,1657386792527921232),(372,1657386792527921200),(373,8265105228602035347534),(374,8264825971336050040848),(376,134697892724818),(377,66528238829624),(379,508960090381549647),(383,13873626949019069382712),(386,1085491220020101314),(387,1139547610023477393),(391,120960843423901),(392,4464404825654161514513),(394,103371644007129452095668311),(398,188022394642514),(399,420),(400,7626782769406889015699237510258804),(401,4868357730336064831845895062315120),(405,4103816289599820338179000673535831432927764512),(406,14942407690241203429452),(407,416),(411,36574175444400187866800160),(412,74962256262186367517638710),(417,299615948062349129859136675872),(419,297135835857889432578000748568),(420,428),(421,7084387473003888517145),(423,3579064714900986708000),(426,424),(427,1134986278518399025),(431,8855121769051915493463),(433,1139547610761887858),(436,75264635291046463315312792),(437,5839142982),(439,299615948062349129859136684064),(440,1121520566123651186),(443,76468801323698542023688234),(444,481941788937347119),(445,1139547610023592130),(446,481935743771099215),(448,1121515617918664857),(451,120960977551443),(452,74962256221649565509189664),(456,3689767698990916796488),(457,5030631863655118179298559530901591),(458,139103322153074),(461,76473745650164371560136818),(465,41210814428603631377170854271051448352),(466,871584749913088770774127009824),(468,91282754872004455023632422),(471,1139534414675984537),(472,206724829847640),(473,1013426478418247825),(476,12322888965331752706065),(477,12987052816778052313120),(478,579425458704555253046377447483),(479,1121528813467484317),(480,8892344074404938547394),(484,9335174004269225582706),(485,1135039612349292568),(486,1008911879848984609),(487,1824012830304206920),(488,1747451636638908488),(489,15052993573043636371527),(492,213857293451270),(496,8855364999164914704442),(499,194620672491619),(500,194621209362531),(503,15101288605),(504,4243215057748501389391),(510,1013412174632255504),(512,4464585000429071990818),(515,68462706006797076615730139077420531744),(518,124259646742642),(521,1121520016233611421),(523,139104932954226),(525,508960090113040416),(526,8486466127797655748697),(527,7505070978810781986970028349177906),(530,292764765259038737),(531,53332488618016),(533,9150512885652033036366),(534,202317723639856),(535,1121520016166502557),(536,1013416579323601041),(538,8634112177563386011744),(540,103372308143979643743690822),(550,7342529416892083051268122754900002),(553,1013431425616593053),(555,136349912072249),(559,8356649896469834682729152039370784),(560,7342529416892083051269772156559394),(561,8043744285425212391538),(563,579422437386274564424498511987),(564,1139543211977146562),(577,1892398),(581,1135044009322422387),(582,544988887132012576),(586,56829628811708835489686288522787168335),(587,1085491218274820249),(588,450392402021474310),(589,69521278336101100448047162),(591,26391433527334),(593,1657386792058101839),(595,1139547610090455154),(596,100954161428932486692036688),(597,36574138573430588810133538),(598,1504261105521393743),(600,1139534413803233425),(601,123709756555421),(603,1824007880823816198),(604,74958713771164452752982032),(606,544997684231733304),(610,139104395993307),(611,138555109695602),(612,508963937799495697),(614,1139547610493157490),(615,12765664863547799822410),(620,13726043988680449474610),(621,626472923665098192828168077426),(622,1085491219952844953),(623,139104932823154),(625,1139534413803266193),(626,1121517267319668814),(627,9335065926126049706098),(631,66527433523256),(633,11142914320168420458531),(637,36574175444396339576037408),(638,11806208971939372072977),(639,56628540211247),(640,9335174021313870708850),(644,8855364982672240377944),(645,75264635318065312367788238),(649,9187577554574884929689),(650,13577312604387052888081),(654,13651730146211232899170),(655,7464798280505647108667500210544672),(658,886401642377635721902182555727),(662,544997684231667760),(663,96723215973969593341706272),(664,12215066710),(665,69519949787682791498457147),(666,544988887400505424),(670,26039058466),(671,27448344610),(673,56630755123279),(674,15052993577442018517068),(675,3547439),(676,120960977641586),(677,508963388580814865),(680,58830449360938),(681,911196410219145904909558751289),(684,3948067152569081397327),(686,3187043),(687,27112800290),(689,1058466323317743731),(690,8486466157489234174016),(691,508942495779250208),(692,8486466123397394456592),(693,1139534415481446611),(694,12986944727088460570656),(695,16912687242),(696,8855450586256848289936),(699,61481845719324408449308839558192717922),(700,76473745587107379573063794),(703,8634112174271494750287),(704,3547447),(705,3350841),(706,124258908258418),(707,581868392639600158135044816928),(708,74962256262181963698995232),(711,139103053766752),(712,1085487920814080138),(713,36574175408367542556950545),(714,70730204092622452745166912),(715,1139547610090717298),(716,1139547610493419634),(717,100953940049995807582715983),(718,3318091),(721,792356587177400500631468638240),(724,544988887064903712),(725,490941842641739810),(726,126453636218982),(730,3481935),(731,3514703),(734,7748434218219788238904),(736,9150575938799890677880),(738,1360145915297783846),(739,3514711),(741,111829881547431942942285874),(742,70729761325728686972256298),(743,8633940996796946661425),(745,3514715),(747,12282110016),(750,12987052816778924843040),(751,8080651302515938771138),(752,279807093454708262015361998880),(755,131951194357872),(760,450406147326279714),(761,31133529582237247668281378),(762,10470178954),(763,8633913996085943459883),(764,1360122824748253201),(766,126454105981030),(768,132506252443793),(769,626472924402990479822806335602),(776,8633941019883402027051),(777,7505070978810781986962331767668786),(778,846825948758500339643409162319),(782,481941791085092943),(784,1139547609620521074),(788,128652659474538),(791,3449191),(792,1695790),(793,42041886196779207040713042369335124000),(794,15705358563),(795,3416427),(797,16912932888),(800,123155101392992),(801,139102986346610),(802,134697892593714),(826,83572682735640),(837,4464621025927757422624),(842,13577312604387119996975),(846,12987016787981637378080),(876,113259496685646),(878,9150666047630171045977),(880,119856566452314),(883,109412029908202684592807978),(886,139103322054813),(901,7261682063566002567025611843829807),(938,15100985398),(956,1139531115805458486),(981,12214255649),(1049,12322934001327489499206),(1051,824234604621209633),(1053,544971292731113504),(1055,9150621011627119288416),(1059,1117015863360421977),(1061,8855473083357954695207),(1062,56826525286097205461726660409856114694),(1063,139103322112157),(1064,15200626076826045120544),(1073,1630361895557636173),(1074,3481959),(1085,11806425149669892284448),(1089,16980385949),(1096,9150449853955188408377),(1102,123709018415257),(1114,3514721),(1115,279803768576604373966018437152),(1119,32342123342444150420537391),(1126,123155101335648),(1127,102264380407866),(1135,436884901674221593),(1136,7932919673354252394550),(1138,3481903),(1143,7932964709350526099520),(1147,12482723874),(1149,864776900563828769),(1150,128652659531882),(1151,91282533384974781815062575),(1154,111829918476942290041921591),(1167,9150593984536427307062),(1169,9150593972441799458873),(1174,2892079),(1177,8486511180284925698087),(1179,139103322202322),(1196,8486484121853924925523),(1205,3481969),(1211,14698496083),(1212,3449203),(1213,8486484158686758821927),(1216,1794243),(1219,827016490278295077665666449487),(1222,67707852753721205614714937),(1228,9150639008432972570679),(1232,9150598488137800417432),(1233,11437499272096421175334),(1235,96718234826095207838384153),(1243,1135035763588194379),(1245,1116999922856960055),(1248,8264789916149141086255),(1249,139102919475357),(1253,3481963),(1257,139104395944141),(1259,9150422813657874776121),(1263,139104932815061),(1268,1080943079768596527),(1274,9150666030035837517881),(1281,702645114417717281),(1288,8634112159971199967296),(1292,109411734719758510718410799),(1294,136903694032953),(1298,8855121781696299016225),(1300,4464621008333423632416),(1303,8855473096552094556231),(1310,103371644061172647422779471),(1313,15101264077),(1315,188030649040983),(1316,15101296841),(1317,8855365002463449587776),(1327,139104597319899),(1340,76473708666597084633825432),(1342,8634004010904221769771),(1343,13577312604388730871887),(1346,8043645190834743615543),(1350,1053928078671470635),(1359,13208413754460270772294),(1360,13023910258534722691104),(1363,13429720619805338624043),(1370,1121520015294005401),(1372,100949475365906288218857546),(1373,139102919409821),(1382,1008911880117485601),(1384,139102986576077),(1388,8634112156672665083962),(1389,14765744211),(1390,8634112154473641828406),(1394,91277847448039477437923375),(1395,1589435),(1403,15705333967),(1405,14765744203),(1409,14697603155),(1412,12618090910408166268998),(1416,13355924648408021327914),(1432,7505070978808051422927532427984912),(1433,14698561629),(1435,37221467107853044957138850601087918112),(1440,871582331471090706600543387680),(1462,614090803336724210853124178064),(1482,13355929156954645700650),(1522,995415378779332754),(1529,123708816728212),(1536,1974499),(1548,13355929156955920621615),(1553,1135035761440448555),(1557,1013431426891563062),(1558,1117015863091470423),(1560,1135020363379122257),(1562,1117015867252736089),(1564,1080981022584717456),(1565,7896134288640320413774),(1567,8634085150470546735193),(1569,8560298174177856389209),(1572,8855364996965891448886),(1583,1135020365459497041),(1584,113643491624268673533354039),(1586,1135033563759697991),(1590,1135043460975173737),(1598,12618117945200271351833),(1599,136903225057464),(1600,16912629905),(1602,1396179110363332663),(1617,1139534415615557826),(1620,9150620988537844391975),(1624,1080969473349263407),(1630,6863017558368784269427),(1640,13872496542763753201720),(1650,916111901088998416896095567906),(1662,1360145915297792047),(1667,1523770),(1670,1135043449901752375),(1678,139104060399773),(1682,1080925488857841736),(1689,896345061117755271947678605359),(1694,9150639005135377129515),(1698,8855491099955487432747),(1728,963856092365594713),(1734,16913326158),(1739,13087727702),(1742,11142342386106293936145),(1743,827016490278240978391890845713),(1746,131951194415216),(1747,827018908129880225243970019415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d143ad81170165 0x6ec2a380010ea6 0x28e1a880128053 0x6ec2c080b10ee5) (w 0x13c406040b18272 0x2ce18f897901b6 0x2c4059884b02c9 0x56c00080290272)) (q (w 0x7440dd85810882 0x8f41bd40298012 0x7fc133839b0b32 0x5401481bf04b2) (w 0x82004c00902b6 0x1740e74015817e 0x205406584fe8043 0x11cc004800103a2))) (q (q (w 0x36c29f81548013 0xa609c831f12f2 0x19ba058c8df0d31 0xbc04a40b3884a) (w 0x106c04ac3450cfa 0x1dec3b687770ece 0x32608d80dc8183 0x1db43bb868b0ecd)) (q (w 0xac50140d78ef6 0x386017856e81bf 0x1db404988ef1681 0x435240e78002) (w 0x3b605e816481d3 0x159c37986dd0955 0x8ac27740f182e6 0x3c43f686dd0b52)))) (q (q (q (w 0x5cc0ad81a50ace 0xe04039851081e3 0x1ae4049866880e7 0x3f608b82e881f3) (w 0x12fa004c47b0011 0xc7c4bc813912ee 0xf8408b823481ff 0x1b243a2875b0e96)) (q (w 0x40e22980828203 0x12fa080c0010201 0x292c50884271606 0x43618f89790eda) (w 0x206c3db851f1019 0x182c2ed87eb102e 0xe940d2410f85a6 0x2b6c25f411d8712))) (q (q (w 0x48e09c831f12f2 0x1aba096c5331025 0x48c1c583a1023a 0x56c087812d07ca) (w 0x18c408682d30bb6 0x40048d070272 0x37447e85ce825f 0x694033801302de)) (q (w 0x203434e83290656 0x176c3f588170f6e 0xd242db82d30c16 0x4e1b9831f12f2) (w 0x8a41e7862509b1 0xe2c213829f04d6 0x12fc25d812305f6 0x4e406d832f0c6e))))) (q (q (q (q (w 0x4c6278831f12f2 0x46c34782b50cc9 0x53c3da845f02e2 0x4c404d83e5101e) (w 0x48a04dc4f105a6 0x4c04d84350b1e 0x56c000810d025e 0x341c31880090272)) (q (w 0x134c19481188027 0xef4309869d097e 0x3043bb87671422 0x25e416985db0eda) (w 0x8240a8409b863e 0x13e40b887e1068e 0x4434e82a5029e 0xbec06d82d30bb6))) (q (q (w 0xc7c4bc84bb097e 0xcbc31b88630272 0x460ad812d07ca 0x4600883370725) (w 0x1ee4060c3bb1a49 0x47443180111042 0xcbc31b82d30bb6 0xf9425d84bf05f6)) (q (w 0xc7c4bc815b025a 0x248c0a740118272 0x460ad810f0022 0xa4348802f0155) (w 0x1fac37787b70fb6 0xa14049813e8157 0x107c28583290d52 0x1892086c31f12f2)))) (q (q (q (w 0x69426c8331079e 0x5c19488630a16 0xbec269810d0d3a 0xf9425f84bb059a) (w 0x18dc16985db02b6 0x25e409c80db065e 0xf4a086c4f1063e 0x14fc2b68151071a)) (q (w 0x1ed43ec82a5002e 0x176c08686eb0562 0x25e409c80db05a6 0x203a086c0ab063e) (w 0xcbc31b86f308c2 0xc7c4bc813901b6 0x53c4c6850a821f 0x12ec0d282cd09a6))) (q (q (w 0x1f5421a85cb097e 0x2ac087810d0fd2 0x4c04d801109e2 0x25e40ad80010c62) (w 0x341c09c8009063e 0x176c59980168023 0xf9425f82cd05a6 0x1efc09c831f12f2)) (q (w 0x18c4411881d102a 0x1fcc68380090022 0x38434c40138022 0x1bfc3df87e30052) (w 0x341c00880130c62 0xf32008c0110fe6 0x44009c02b0042 0xbc428d40118002)))))) (q (q (q (q (q (w 0x2b641cb8937059a 0x863b080110012 0x53a014c2910021 0x84c34c409b9a1a) (w 0xa4000877d01c2 0x39437340218042 0xcbc31b86310e96 0x1d3c3ac87570ea6)) (q (w 0x142a014c0090042 0x17cc54f40ab86a2 0xb3417d80ab0ef6 0x184c25f84d308ba) (w 0x1dd450883bd0b2a 0x1b343b987770ece 0x4e406d862f02b6 0x173a072c31f12f2))) (q (q (w 0x42d186b709c6 0x1e64169858d02b6 0x34435b410d8012 0x69208cc00906a2) (w 0x1f6c08681190476 0x171c0ad87b7101a 0x1362086c0090692 0x36c05286230072)) (q (w 0x4e418f897907ca 0x1b7c37386d68073 0x56c0968039012e 0x144a01cc32f0c6e) (w 0x103c0b78a850842 0x107c2e5820d029e 0xb3426980ab034a 0x56c1f284bf0976)))) (q (q (q (w 0x4e418f89790c5e 0x25641c5837c814b 0x1a3c0d2836507b6 0x1f640b781710146) (w 0xe4052814f0f6a 0xc7c4bc815b021a 0xa431880e50272 0x400480110042)) (q (w 0x205c0b0810e8073 0x160400080e50072 0x8400880090376 0x205201cc6310052) (w 0x2074008809b014a 0x401086310efa 0x8601480090072 0x166c4c382a91661))) (q (q (w 0x126c09c841f0056 0x56c14883230c62 0xc7c4bc83490b6e 0xa0c00680110012) (w 0x152c33740118042 0xac01288150f7e 0xa0c0088631005e 0x2fc1d440118042)) (q (w 0x151c00087570e8a 0x8600880090376 0x1c2c572848f1831 0x1dcc3bb87751422) (w 0x2e440b402582b6 0x944bc813901b6 0xcbc31b80110042 0x6ec2a3831f0c5e))))) (q (q (q (q (w 0x206c27880010012 0x8401288171452 0x18bc19786370022 0x240dd8547063e) (w 0x71c4d140298002 0x25ea01cc0bf15ca 0x2f422d84b71a3a 0x45c082821d0abe)) (q (w 0xe440785330d6a 0x9401480e309e6 0x4010813901b6 0x151c169860b02b6) (w 0x25e431781bb0b02 0x241978637063e 0x943a240298022 0x18bc0dd85470002))) (q (q (w 0x241978637063e 0x56c09d40258022 0xa0c15080110012 0x2052014c0250052) (w 0xa4010881d0072 0x151c2c08011004a 0x1daa008c0090376 0x544122844301fe)) (q (w 0x8bc1128a7f1066 0xd242db82d30c16 0x120c00840218eee 0x4e0008012804b) (w 0x402014c09709e5 0x1d4201cc4050902 0x1d240398039007a 0x1d6c43d889102de)))) (q (q (q (w 0x43a282d30b1a 0x28a44d3867b0ec2 0x56c00087450eb6 0x94169858d0022) (w 0xe4422e8b948073 0x5c01082fd06ee 0x12043b38a4b0d3a 0xb4c2ed80110eda)) (q (w 0x25e406d832f0c6e 0x1dd40718777063e 0xe409c80010012 0x220c3524021804a) (w 0xe5c0618a5e807b 0x401e802080e7 0x205c08b85a28043 0x26e08b8cfc812f))) (q (q (w 0x27a2051c1bb0a8e 0x208441d80f10126 0x56c04b80a30d72 0x296169858d080a) (w 0x25e409c80db19c9 0x6ec2a38029063e 0x11c32285188157 0x87405e845b07b2)) (q (w 0x182c08b81050a7a 0xc7c4bc80db05a6 0x38c0dd85470052 0x8fc4e140478272) (w 0xddc26740b993be 0x69405c87dd049a 0x1ee42fc86690126 0x11c35c80430902))))))) (q (q (q (q (q (q (w 0x29427880ab01c6 0x6ec2a3840502b6 0x30e09c83490ba6 0x20ea023ca29008d) (w 0x1ae441084e31962 0x56c04b80470f3a 0x12a2072c2d30b1a 0x213c21787dd0532)) (q (w 0x11c3ce86b900e6 0x30c07284f10156 0x4420280010042 0x2401283490b6e) (w 0x11e04480218072 0x29427884071b19 0x182c00884050fe6 0x32c01482d31046))) (q (q (w 0xe401080470002 0x9400481bb0a8e 0xe641b283da8023 0x1f8c0088d0d0d32) (w 0x4142af80bd096e 0x1afc411887b134e 0x11c014881d01c6 0xe409c80db0042)) (q (w 0x6ec2a382d30b1a 0x24012831f12f2 0xc2402a823e8023 0x861d089c30102) (w 0xf6426a822307a1 0x24145848535015a 0x843b5837700f6 0x176c19982cf0cfa)))) (q (q (q (w 0x25e41a485c705a6 0x4e43b786cd063e 0xe625b81b68043 0xe844e1804d0171) (w 0x1b343bd80390ed6 0xf43b640398d4a 0x3b435280390042 0x1ddc3ba813901c6)) (q (w 0x6ec2c080010e8a 0xa0c0068009004a 0xa447b40218022 0x940dd85470042) (w 0x8600880210542 0x843b040258112 0x9415080108043 0x56c0c940118042))) (q (q (w 0x1782010c0110012 0x137c20b838b08b6 0xaa4223828a804b 0x6201cc5f90a2a) (w 0x2541b7403d8846 0x1dbc3b9876d0ef6 0x6440d40478002 0x1363fc86ef01b2)) (q (w 0x1994330864b0079 0xdba02ac83b0236 0x1ad435788470d62 0x1ce02a80610126) (w 0x19b41a3811b11bd 0x1af40a880930412 0xe24152856d071a 0x1fc42c487e10f7a))))) (q (q (q (q (w 0x18c403988051026 0xb4c2ed81a50482 0x56c31a8047009a 0x62039c0090022) (w 0xcdc37187e5107e 0x9141c3836a80f7 0x4741068ab90716 0x1fc42c487bd057a)) (q (w 0xc5c318807b1026 0x440ad804700e6 0xd242db82d30bb6 0xe3406040478012) (w 0xe243ee87b9071e 0x18d400882410c62 0x20840ad87ed0bb6 0x1ce023800905a6))) (q (q (w 0xbcc13883010801 0x1b742ee81af18c2 0x20844fa8073034a 0x1bcc40787770fda) (w 0x18ac2ed815b008e 0x95a023c00105a6 0x1dec04c83430a62 0x56c3b787730eda)) (q (w 0x13408b811e80e7 0x341c00880731452 0x11c00481bb0a8e 0xd4410404d8002) (w 0x11c02687770fda 0x4e00980358002 0x4da023c02f0bcd 0x1dcc3bd80bf0846)))) (q (q (q (w 0xc7c31781bb0b02 0x5cc03882f2809b 0x9fc08f8c610666 0x440ad804d022e) (w 0x6ec2a382d30c56 0xa0c00083490b8e 0x12c683801301c6 0x2b92026c009006a)) (q (w 0x13440787770396 0x151c01a804b0026 0x240008d070376 0x3a201ac4830027) (w 0xd407988b501ce 0x35a026c0010ef6 0x56c02681a50902 0x16aa026c0010026))) (q (q (w 0x2f41f483a3096e 0x41410e855f0bd6 0x1fc469e853f08be 0xa408b8a29100a) (w 0x6ec3058547009a 0x240ad803505a6 0x10140008d070022 0x3e4078404d8026)) (q (w 0x20844fa8483084a 0x40ad804d0eee 0xe42026c013080a 0x38c0b4844f0492) (w 0x1c422e818280e3 0x13bc17984290602 0x1b2038c32f0c6e 0xbdc6ce807102ea)))))) (q (q (q (q (q (w 0x6ec2a384810ece 0xccc3b786cd0096 0x83a036c2830eda 0x134c24f8c19091e) (w 0x16140bd815d07c6 0x18dc169862b0b7a 0x1ce09a80e3065e 0xccc1d8805105e5)) (q (w 0xd242e382d30c56 0x21342d5405182e6 0x10a410a845d065a 0xfa417f8c1908a2) (w 0x157c2f585a70c4e 0x18ac02887e50a7e 0xcbc31b83490b8e 0x151c0718105017a))) (q (q (w 0x14616981730376 0xccc251807105ed 0x242038c2d30c16 0x1f9402d8499059e) (w 0x2f4028803900e2 0x1b40148173020a 0xb4c3058283080a 0xd242db81bb0a8e)) (q (w 0x1dea02dc04b01c6 0x151c01a805b0136 0x4c0008d070376 0x24026804b0022) (w 0xd602180468027 0x1ddc01a81cb04b9 0x341c004804d0026 0x292c07a40138002)))) (q (q (q (w 0x1361ac8074808f 0x16e01084830c69 0x1d6009806d8012 0x240098af70041) (w 0x1ec023876c80f7 0x11e00080110026 0x5bc01283c90d5d 0x1422040c5670c66)) (q (w 0x65455d838b0652 0x116c3ee824506c6 0x1ee460c8b110aa2 0x20440b87ed1a8a) (w 0x1ec023832f0c6e 0x440ad82591a0e 0x4c010863507c6 0x23a023c00900ea))) (q (q (w 0x11c025832f0c6e 0x4c01083e300ea 0x4e68380110012 0x20a44048c6d0031) (w 0x6641186ff0022 0x11e00080130efa 0x34342b340758906 0x1d4411877d00f7)) (q (w 0x222047c0010026 0x1c402840918026 0xa468682831052 0x10143be81bb0a8e) (w 0x240258075008e 0x40088d070026 0x1fcc0098823011e 0xd5c05840478026))))) (q (q (q (q (w 0x24435f80e10126 0x26da028c0131046 0x319455c836b15b6 0x5c1c58051034a) (w 0x205441186310f7e 0x16dc16985db02b6 0x120c00480130692 0x2052028c0130fe6)) (q (w 0x208c08b881d15ca 0x4c68381bb0a8e 0x1c600480510122 0x114425b824f0509) (w 0x2f40d283e90a8a 0x414026859d0aba 0x1efc2af853d0a7e 0x117c40e88091846))) (q (q (w 0x2c442885470c6e 0xb4c0dd832f0dfe 0x4c683801102b6 0x1014004804709e2) (w 0x144048811700e2 0x4c3f980131046 0x22c070806e808f 0x724090404d8fe6)) (q (w 0x208c08280bd0932 0x151c02580e31012 0x341c009804d0376 0x11c00080910012) (w 0x3ec22182888027 0xaa417280610aca 0xebc25887670caa 0x120c3b984230eca)))) (q (q (q (w 0x11e000877b0eee 0x19c0a3801f0495 0xcec0d286310482 0x95c66884bd09a6) (w 0x18d43b980470cfa 0x1ddc0ad877b0906 0x182c00980110eea 0xd242db82d30c56)) (q (w 0x4004831f0c5e 0x1df4004805b008f 0xbc2fa404d8002 0x1460b584b300ba) (w 0xeac25880550b81 0x1e940a685bc80bb 0x1740f4800b1376 0xd401786430652))) (q (q (w 0x4424183ab01a2 0x40ad8013009a 0x1ae402a86bc8017 0x134241800b0056) (w 0x234410400b8022 0x1ac434d803c80ab 0x15403c86b90d6a 0x4241800b04ae)) (q (w 0x4c0ad8011009a 0x62005c00900b6 0x66026800b0906 0xb0c0b880c90cdd) (w 0x1afc3d488230d32 0x2c026801301c2 0x367432a400b8032 0xf63b284b10033)))))))) (q (q (q (q (q (q (q (w 0x367432a81b30d49 0x43b287770eea 0x441ca800b1a0e 0x12e202ac0130012) (w 0x151c2588cb10bf2 0x28a43d2405b8376 0x6cc35c405d8f3a 0x14bc2b389e900c3)) (q (w 0x38c02e805b04ae 0x16342a38055012e 0x41ca82d30376 0x4c683801102b6) (w 0x22402ac0090016 0x2c02a882300f6 0x18d4280804080ab 0x440ad802104b2))) (q (q (w 0x16e00480550026 0x290c165405d8112 0x10bc209836518fe 0x1afc34c816f0862) (w 0x163400989a70ace 0x16c005805505a6 0x1ea402d882300ba 0xe4337400b80b6)) (q (w 0x6cc06f4055903a 0x7342e0405b8962 0x1761d5802f0bfa 0xa0c35485590d69) (w 0x227465183dc80cf 0x1ab435b80670532 0xb4c305805100ba 0x1bb45b6405d8906)))) (q (q (q (w 0x3ba038c00d1406 0x205c3ee87b9145e 0x16c038805100ba 0xa0c0368047072a) (w 0x4400984830c62 0x56c12c800b0012 0x14607080478022 0x1a62029c15b00a5)) (q (w 0xac02dc66f010e 0x11c005804d00a2 0xcec5238072808f 0xf412b867d0242) (w 0x4c683815b0ef6 0x3cc2e387750eee 0xa0c00081bb0a8e 0x4400480470016))) (q (q (w 0xdec1d98018807b 0x341c0088395007a 0x1dd43bb87650026 0x11c00081bb0a8e) (w 0x66000877d0012 0x151c0d98cfd0d6d 0x96201ec1170376 0xf2026c15b0022)) (q (w 0x2b4413c403d872a 0x14c1d5884f01a2 0x344cc881b0d6e 0x213c568857080a3) (w 0xe435440538756 0x280a02ec0530c92 0x1741d784e7109e 0x44683803d00a2))))) (q (q (q (q (w 0x182c00080f30b6e 0x4c0dd854705a6 0x6402680090016 0x116c13d400b808e) (w 0xa64020869506c2 0x840df837b0c6a 0x64008804d0016 0x11c00982d30c16)) (q (w 0x1e74030400b8012 0xf6658825c8043 0xf41d9837b0041 0x41ca800b0f3a) (w 0x4c68380110012 0x33f440e400b808e 0x6ec2a38d07022e 0x6402380090016))) (q (q (w 0xe0a005c00b1046 0x461cb89d305be 0x1dca009c1990015 0x4c3a2837908ea) (w 0x4004800b0eea 0x8623a800a8033 0x206c37d84611025 0x5cc6428d06807b)) (q (w 0x10600c81bb0b02 0x1d44329807d0385 0x13623b800a808f 0x199c32c8d330cb9) (w 0x56c0498241003e 0x70a00fc0130012 0x24cc2e240518666 0x7c0d280510fd6)))) (q (q (q (w 0x240ad8635009a 0xcbc31b81bb0a8e 0x4c2128041008e 0x2c23a801902e6) (w 0x160412386b4803f 0x5cc00f80130376 0x7e00584750032 0x1060ad8ca90b89)) (q (w 0x151c009881b0ebe 0x84004801f0376 0x5cc1238756803f 0x33f2023c1bb0b02) (w 0x12c0dd85470396 0x72c57286b4809b 0x7c026804680a3 0x8400c80130012))) (q (q (w 0x6ec2a380408043 0x12c01084750ebe 0x4c0058009003e 0x1d5c02783fc803f) (w 0x1ad2010c01f0026 0x8403c86b706f2 0x6ec2c08173084a 0x640098009003e)) (q (w 0xc12020c00b08ea 0xeac023c0d1061e 0x2c00f86bd0097 0x19a020c0410f4a) (w 0x11dc05f8497050e 0x1d5c010826d0e9e 0x131400987490eb2 0x6ec2c085470082)))))) (q (q (q (q (q (w 0x860058009003e 0x8404f80510d6d 0x151c00c80410026 0x66004801f0376) (w 0x62010c34b0cf5 0x29e200cc00b08ea 0x11a41d584971492 0x3400c87a50d7a)) (q (w 0x66005801f0082 0x51200fc60303b9 0x1dcc50880e3017e 0xcbc31b86cd0eea) (w 0x1360a78d068083 0x33f200ac1390029 0x13400a880d038e 0x151c00480010082))) (q (q (w 0x560098d070376 0x54c20b849d0999 0x18d400a84a70322 0x64005800902b6) (w 0x1d8400ac00b08ea 0x54128881c8033 0x11d400980190012 0x2e3a180098016)) (q (w 0x1cea009c0090ea9 0x1c9c392873d0146 0x11f431880010012 0x660008610802b) (w 0x2cda016c02d01a5 0x1063f687e9186a 0x13601880650c51 0x233a027c6410799)))) (q (q (q (w 0x134018802d00ca 0x11f400a81bb0a8e 0x5623b80010c62 0x1922016c9c10565) (w 0x19b2018c177084a 0x2a9a026cd3d0bf2 0x13dc07e80b704e6 0x17ac30383e70976)) (q (w 0x25e4083853f0342 0x6ec18f860b0a8e 0x14608b856705a6 0x1fb202ec11704a5) (w 0x43f5876d0146 0x19e5f284de80c3 0x159a036c1890791 0x1ce02b85e702de))) (q (q (w 0x1d62a2858302f1 0x2ad203cca8d00b9 0x8842f8407b8312 0x1c9a03ec8630aee) (w 0x21e000800900d6 0x1d0419c88e104a9 0xca044c0150012 0x226044808d8906)) (q (w 0x1cd43628add00f9 0x25e417e873b0092 0x241978637063e 0x9542138483002a) (w 0x5462481d10112 0x2bec398407d8012 0x1cf439c85591572 0x109c2db838b0906))))) (q (q (q (q (w 0x1cec03e80c50692 0x243968c4903a2 0x78431d407d802a 0x30c2044c2d30bb6) (w 0x2260628089002a 0x30ea047c06b00f9 0x24600a828500be 0xbac14f82c50be1)) (q (w 0x24415682ab00be 0x1b5c3d887b507ca 0x31403e84830f6e 0x24600a81d1011e) (w 0x156455c8afb0d0d 0x120c02f8c3f031a 0xa9406283490b6e 0x106c00b81e10716))) (q (q (w 0xb4c2ed8091054a 0x1f40e8808f018a 0x17c15f8542802f 0x31400a87b9101e) (w 0x120c03e801700d6 0x240358732802f 0x1a240bb81fa80fb 0x1fc441f805f185a)) (q (w 0x1fcc4e186ae811f 0x8ec1b587d5059a 0x543d787e9041a 0x31424183490b8e) (w 0x2da00bc01700fa 0x1f608b8567143a 0x24632880930d41 0x13ec3a0804900f9)))) (q (q (q (w 0x1c9c00a80171892 0x1f6004873d0002 0x29f43a5409580d6 0x543544097802a) (w 0xcd402f867c8133 0x5400087670836 0x26e04a80c500fa 0x14204fc03300f9)) (q (w 0x1b5c3d8805d01c6 0x14600a874b0f7a 0x45c27d86fb0469 0x27c2028051054a) (w 0x5b2028c09b002e 0x9c62186830172 0x32f406a809d00be 0x1aa40578065019e))) (q (q (w 0x407987810f7e 0x5c2b3816f002a 0x78403a409f818a 0x159c42882a50836) (w 0x45c169860b085a 0x11ec04b810680eb 0x22d42a38075013e 0x14427880f30376)) (q (w 0x254062809b022e 0x1f400b80090002 0x17e4013866880a3 0x43bb85631a8a) (w 0x2542f381bb0a8e 0x2560288043002e 0x2543ee805f0379 0x1f402887770f72))))))) (q (q (q (q (q (q (w 0x14600a80170002 0x1ccc0bb805f0d11 0x9c0f9407d8ace 0x33c65e80a70176) (w 0x1943f6878b015e 0x18204ac0090e66 0x1f43f8809508f6 0x6ec2b3854702de)) (q (w 0x1d443b687ed0fe6 0x24000801700a2 0x1c9c0348132802f 0x1df2028c0090002) (w 0xccc3bd806981ea 0x1440628565069e 0x43938a4b003a 0x7600b80150012))) (q (q (w 0x312412a85930121 0x743a08009002a 0x9f40ee401d8012 0x7400580150012) (w 0x1d0a00ec06b002e 0x31242d4874101ea 0x31400b80150012 0x120c0198051803a)) (q (w 0x17c0b381de80fb 0x7440df8635028e 0x14403e80890123 0x762418017003a) (w 0x1cb402280250e85 0x5400480010e4e 0x11600e801700d6 0x4940058025123d)))) (q (q (q (w 0x1c9c3968c490e72 0x5c00a80090002 0xcc02280c5003a 0x452580688067) (w 0x1460198015002e 0x543c080810f7d 0x22d403a4069802e 0x1d6004800101e6)) (q (w 0xcc278805100d2 0xce00e8045018a 0x151c6ce85d70ca9 0x13ec3a040458bca) (w 0x14600a80091892 0x1a600e808700d6 0x1f62eb8cb1117d 0x2439680250015))) (q (q (w 0x21c034800b802a 0x1392012c017003a 0x1ac0124069802a 0x1d9c03e8744804b) (w 0x240008727002a 0x21e23d877480fb 0x17c33e804503c1 0x1c9c525847b0eea)) (q (w 0x5400480010e8a 0x940628033003a 0x14600e8051008b 0x11ec02ec09700b9) (w 0x11ec2d4881a8113 0x17942a3810701c6 0x30b445b869d13ae 0x14404482a500be))))) (q (q (q (q (w 0x45c01280c50066 0x2a019c01d008a 0xcc00e8045002e 0x68c0b78aa08017) (w 0x1b41c5836905d6 0x1efc0df809900d2 0x9400b80150f02 0x2c019801d008a)) (q (w 0x11401984f100ea 0x2e00e8025018a 0x24005808d0e79 0x1ac0488822803b) (w 0x7400b80090e7a 0x1cf200ec4830016 0x4fa012c00900d6 0x3142f385a9004e))) (q (q (w 0x2c0218821004a 0x2844114033802a 0x5400b879d0066 0x369433440338016) (w 0x3141aa85b51b3e 0x5400580430066 0x78449685f88067 0x3514013813f0cd2)) (q (w 0x17c2f3869308f6 0x740198025018a 0x2c39e87770086 0x2e00a80090002) (w 0x18ac047806b0189 0x1db4004873305a6 0x2443f9401d8002 0x243998017003a)))) (q (q (q (w 0x1ccc035800b0fda 0x10200ec0090016 0x1ccc3f8806b00be 0x4005876d0012) (w 0x2043f94025803a 0x1db43c58017002a 0x7400587ed0002 0x762418017804a)) (q (w 0x7400580610ea1 0x4c005c01708f6 0x219429287be802f 0x205440e882906aa) (w 0x5400581d10522 0x7600b806b018a 0xc52012c06b002d 0x28f2019c7ad0856))) (q (q (w 0xcc1068615083a 0x94062805f0872 0x5400e83490b8e 0xd7c2a1401d802e) (w 0x5c03580c500be 0x208440780150f72 0x1474149401d803a 0xd442bb83d70916)) (q (w 0x2b74615831f12f2 0x54004806b03a2 0x1efa019c00b003a 0x3da020c0150522) (w 0x3141cb8385048a 0x2c02083ef0d7e 0xfbc35a40338066 0x1b62019c00b0066)))))) (q (q (q (q (q (w 0x19401786e10476 0x171c009806b018a 0xcc00580150692 0x2403587388083) (w 0x20341038150808b 0x46c15481d10286 0x114062802b0cca 0x1bac000877309e2)) (q (w 0x1043ec80150f6a 0x7601a801d0066 0x15e2015c2950d7d 0xbc0ce4033872a) (w 0x74431a813d006b 0x131a020c01d002e 0x2c00e804102d6 0x2604259802a8083))) (q (q (w 0x10600e800b0082 0x5c01ac0650069 0xa6402f89a0808b 0x1e1c3cc806b0ab2) (w 0x7c46cb87810f2a 0x5400581d1008a 0x8da022c0170082 0x62402c8bf304ce)) (q (w 0xbc20980571872 0x2c00a80650586 0xcc0a4819a80a3 0x18d4094839509be) (w 0x50402886bf03a2 0x7400581d10c6a 0x11400a80170082 0x7a409487a88067)))) (q (q (q (w 0x76022801d0066 0x1b642d685590189 0xa64314806b0dc2 0x54032802f0826) (w 0x63c20581e4805f 0x76c26486548067 0x1d9c3b9877b0846 0x10600a80010eee)) (q (w 0x194022c0270339 0x5425986a880a3 0xaa429640618016 0x1a61f786bd0c92) (w 0xe641c28023006d 0x32c4034800a806f 0x18435a8001003a 0x7400b8051006e))) (q (q (w 0xdc35c80150016 0x7400a800b00a2 0xcc2644037802e 0x1dcc0ed80338caa) (w 0x5400087770ece 0x194013807280c3 0x274035856280d3 0xe5c05a84df197a)) (q (w 0xfbc0b786bf015e 0x184034806503ee 0xdc1aa88e50b6a 0x5c00e80150016) (w 0x18622b8566806f 0x8c2034c051002d 0xd544b5881503c6 0x161c02986b480db))))) (q (q (q (q (w 0xa46d3806d016a 0x25ac47285b5085a 0x5400583550ace 0x31400e80011962) (w 0x14c2a94025804a 0x374220882312d6 0x203c410825d06aa 0x1a465880250eb6)) (q (w 0x5400580010082 0x9601b8017003a 0x5bc1bd80eb0765 0xa616185670d7e) (w 0x2c16180e90d72 0x132201bc025003a 0xcc3b940698816 0x5400087770ece))) (q (q (w 0x104c63f81028067 0x42403486b480db 0x1b4324809903ca 0x5bc0008cb10016) (w 0x23942da803303ee 0x74012803706aa 0x1ae40298822804b 0x540058037004a)) (q (w 0x14b42cb87a4804b 0x213c194829907e2 0x5ac3c386a701a2 0x1ac08b80c50f52) (w 0x1d943ce87810f2a 0x5c01281eb03d2 0x2c00a8001003a 0x21a012c483003b)))) (q (q (q (w 0x23942eb86551b3a 0x74012801706aa 0x15201bc0010e8a 0x11ec04188ff0756) (w 0x1840328057004e 0x5bc4b588e500be 0x3cc2b383550b6e 0x7400a800b0002)) (q (w 0x9401b8117002e 0x32c423d825c802f 0xde3ad8001003a 0x9400b80431b4a) (w 0x195416186a4802f 0x1d1423d87751b3a 0x2394005801d0002 0x14e012801706aa))) (q (q (w 0x1e432980390eb1 0xa4036847b00ba 0x74029856702de 0x407985b70016) (w 0x5c1aa88e512d6 0xb0c35c4029804a 0x9400b8029006e 0xaa403e400b8016)) (q (w 0x1d9c32a876b0eea 0x1e6200bc0150002 0x1d94012c47b0146 0x120c3ce87490002) (w 0x1eaa005c01d0016 0x76004800b00a2 0x4014c05f0799 0x74004800b0f56))))))))) (q (q (q (q (q (q (q (w 0x2402087aa806f 0x17c3d540398016 0x14e02f8a028083 0x2c00480350f55) (w 0x5402f807080ab 0x2400587ab0072 0x1efc264866e8073 0x10202bc01518da)) (q (w 0xe402b405d8012 0xe601b8055003a 0x2b3202ac07100b5 0x186000805780be) (w 0x5a02ec05d0015 0x447d847b07de 0x17402a80178016 0xe400e80370906))) (q (q (w 0x369200ec00b002a 0x17c51240378086 0x1eac0008777006e 0x7600e80090016) (w 0x175c01bc08b009d 0xa402f806f00ca 0xe600487ab0002 0xe416183070d7d)) (q (w 0xba021c00b003a 0xe400487ab03a2 0x16c0958570805f 0x164000803317e6) (w 0x1ec032806d02fa 0x104c61c80090f56 0x16d447280430072 0x5400e800b06aa)))) (q (q (q (w 0x2c01c83ef005e 0x28943bb402f803a 0x118c00180a88067 0x1b40be8187001a) (w 0xfbc03d802f00ca 0x2c3d5801d0072 0x401040038012 0x1fc1d5805a8043)) (q (w 0x1640018483002e 0x104c61c806d02fa 0x4019801500ca 0x1eac00e803900f6) (w 0x23ec00580430012 0x7401c804300f6 0x2400587ab0002 0x1c41b878a8007))) (q (q (w 0x3443d440178eca 0x7c4006805d06da 0x1eac001801703ea 0x1a9c000800b0012) (w 0xe641bf400d8006 0xdc411d8282802f 0x7ac3ca83490b8e 0x1e2c00b87870f02)) (q (w 0x5e0f481e70116 0x1a0400b80250905 0x1e7400a800d00be 0x1d9400487ab0e92) (w 0x1a9c001800b0002 0x2e0cc80038006 0x1b9c12287790e61 0x2b7439d85f708a2))))) (q (q (q (q (w 0xd544e5874308e6 0xc004872d0e72 0x11cc001400d802a 0x1d7c402803c802f) (w 0x272c001848900c6 0x1dc3f9401d86aa 0x1fac0718451048a 0xd544e58751086a)) (q (w 0x3e007848c804b 0x38c017c5f90c91 0xce0dd85470d6e 0xf6000804d0ef5) (w 0x3400b801d0049 0xfc006401d8016 0x10d450c87ea801b 0x1d443d787d508e6))) (q (q (w 0x541aa89cb0006 0x540008184804b 0x1a0c18886588087 0x740068024809b) (w 0x3600184750016 0xb200ec4750005 0x144024402588e6 0x2400182c707be)) (q (w 0x8c2ef402d801a 0xf7418283db033a 0x8e001839900ca 0xe0c008856b08cd) (w 0xc4e9839708e6 0x8c35f8015001a 0xfc2008c00d0026 0x1dac3b9867d0676)))) (q (q (q (w 0x12600a80010ece 0x13e32989d709f9 0x15605981770795 0x11cc42782990afd) (w 0x125c024804d00aa 0x3140168003002a 0x2c006801300d6 0x18743ac40498022)) (q (w 0x543a5874f0eae 0x1662fc8646809b 0x3a423980330099 0xc03580c50092) (w 0x34009800b005a 0x31f433e40498022 0x12c02a405d8ed6 0x49c062805d00ab))) (q (q (w 0xb40018001092e 0x441a485c70016 0x17c0274011801a 0x6ec2a3802e80c7) (w 0x38c23d86b6805f 0x440748063005e 0xb4169858d0092 0x3600680130016)) (q (w 0x6ec2a384730079 0x2c006802d0006 0x40118028801b 0x4600487ab0bae) (w 0x243d585d70051 0x125c02e40138002 0x3cc2e380110026 0xa0c00180010ef6)))))) (q (q (q (q (q (w 0x1ba009c00d0016 0x4011c05f006e 0x2400687ab00ca 0x4ac023402d8026) (w 0x16c00184970002 0xc24b801300a2 0x2400687ab005a 0x2403087aa8027)) (q (w 0x32016c013001a 0x1802017c0090082 0xbc47d80030486 0xb4009800d0002) (w 0x4e26e88fa801b 0x1a0c32383b90d1d 0x2b74226873a805b 0x12241aa89cb08e6))) (q (q (w 0x1cd4362872509e2 0xb040048003001a 0xbe00480030912 0x19d42d683350a85) (w 0xb441c840378db2 0xc5418e82af04e2 0xbac32c829f050a 0x541a485c70f62)) (q (w 0xbb42b44041818a 0xa9c0f0802c808f 0xdc0138041008e 0xd542da82d30bb6) (w 0x92016c0c5002a 0xb43b688cd004e 0x1ac03280030002 0xefc01c805f08ea)))) (q (q (q (w 0x2c017800d0006 0x1ad423086b6805b 0x1a8c1aa89cb0d62 0x44427880030912) (w 0x3141aa88650132 0x34016801700d6 0x3ca006c01d005e 0x1cb400084950b8e)) (q (w 0x760068009002a 0x17e408481a9001d 0x1cd43288115054e 0x151c169854f0e82) (w 0xdd4147400f8376 0x247c10685dd019a 0x171c0078093018a 0xd541a485db0b6a))) (q (q (w 0x4393873105a6 0x1ccc3a080150e5a 0x743a1400f8012 0x1d04399800b001e) (w 0x1d5400486a10012 0x1ac007c0090e72 0x1db40638772803b 0x171c00087670ef6)) (q (w 0x7406280150692 0xb601f800e803b 0xc02880250015 0x76016801d001e) (w 0x83c22d84091831 0xf0426983210652 0xe5c2a4851b04be 0x44c3be8003001a))))) (q (q (q (q (w 0x643ba810b020e 0x18ac00087450ee6 0xf41aa89cb05a6 0x11cc02881bb0a8e) (w 0x16200cc0030332 0x13c35b803101c6 0x16342a3803d0032 0x14425982d30376)) (q (w 0x3c239819909ba 0xf200cc003003a 0x14400d804300aa 0x11cc0dd8547006a) (w 0x6400a8003003a 0x18a00cc00f001a 0x144169858d0066 0x11cc00c80e90016))) (q (q (w 0xc23a8003001e 0x317c08a88be801f 0x663f1881d0cde 0x19400080230021) (w 0x15c00780090f56 0x2400787ab0002 0x12cc02880128023 0x1eac00180010022)) (q (w 0xa2008c009001e 0x243d5800100a2 0xec2564013801e 0x3cc0dd85b70a8e) (w 0x1d9c3b587750caa 0x16a00dc0150002 0x144010801b0096 0x11cc0088497006a)))) (q (q (q (w 0x2400787ab0026 0x11402940118006 0x1eac00880e900ca 0x1d0a007c009001e) (w 0x24006800f0c42 0x173404287428023 0x2400a800d001e 0x1cc400580170bee)) (q (w 0x2435080090022 0x1ac1dc80c48023 0x543b385d70caa 0x4400184750ee6) (w 0x1db41aa85b50002 0x18843df40018002 0x4e006800f002a 0x6e02f8027006d))) (q (q (w 0xe400d80051029 0x1ac31080c5027a 0xc600801508ea 0x4c006800f0022) (w 0x3400786210fe6 0x1abc6c0829e800b 0xe2c1cf84db0312 0x44035803909be)) (q (w 0x1afc002800f001a 0x7c3b04005800a 0x540068003001e 0x4c02680c48027) (w 0x4e002800308e6 0x207407185f90cdd 0x4239801f0126 0xc00581bb0a8e))))))) (q (q (q (w 0x6e007800d002a 0x6200ec0670b2d 0x400184731902 0x4400a8065000a) (w 0x6c00e87bf0fe6 0x1423986350026 0x1940068003001e 0x11d400880150016)) (q (w 0x10342bc40018006 0x7c0df851b1802 0xc007800d002a 0x14000800b8d7e) (w 0x41df802a8003 0x2c0068003001e 0xc0078001077e 0x7a42c880028003))) (q (q (w 0x160008015000e 0x1e1c00b861d0f31 0x543c08795000a 0x4395806b018a) (w 0x600184750012 0x2b9c0004003833e 0xe00181b48003 0x2002c6d10001)) (w 0x1400140018f1e 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h79 h80 h95 h111 h123 h125 h128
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
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4147,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3808⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R u98 Z1948 98),(R u127 (R u119 Z2849 119) 127),Z3927⟩,⟨(R (R Z1126 u70 70) u94 94),(R u34 Z2134 34),(R Z3094 u59 59),(R Z4016 u62 62)⟩,⟨Z1426,(R (R Z2324 u77 77) u111 111),Z3579,Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4163,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1799,Z2647,Z3841⟩,⟨(R u82 (R u65 Z864 65) 82),Z2016,(R u119 Z2889 119),(R Z3944 u14 14)⟩,⟨Z1213,(R (R Z2196 u11 11) u59 59),(R u63 Z3235 63),Z4032⟩,⟨(R u30 Z1452 30),Z2365,Z3639,Z4098⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R u98 Z1840 98),Z2700,Z3884⟩,⟨Z936,Z2054,Z2946,Z3981⟩,⟨Z1265,Z2240,Z3333,Z4048⟩,⟨(R u63 Z1568 63),(R u63 Z2399 63),Z3718,Z4114⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z1898,(R (R Z2779 u22 22) u62 62),Z3910⟩,⟨Z1023,Z2093,Z2997,Z3998⟩,⟨(R (R Z1364 u11 11) u59 59),Z2266,Z3496,(R Z4064 u62 62)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z2487 u80 80) u128 128),Z3762,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4151 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1752,Z2598,Z3823⟩,⟨Z795,(R Z1979 u55 55),Z2859,Z3931⟩,⟨(R (R Z1154 u7 7) u55 55),(R u98 Z2152 98),Z3113,Z4020⟩,⟨Z1430,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3603,Z4085⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4167 u62 62),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u34 Z1810 34),Z2664,Z3854⟩,⟨(R u82 Z902 82),Z2021,Z2897,(R Z3949 u14 14)⟩,⟨Z1223,Z2223,(R u63 Z3269 63),Z4036⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),Z2370,Z3661,(R Z4102 u62 62)⟩⟩,⟨⟨(R u1 Z426 1),Z1855,Z2719,(R Z3896 u14 14)⟩,⟨Z948,Z2059,(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨Z1277,Z2250,Z3341,Z4052⟩,⟨(R u30 Z1618 30),Z2453,Z3724,Z4118⟩⟩,⟨⟨(R u75 Z554 75),Z1905,Z2793,Z3914⟩,⟨Z1051,Z2106,Z3013,Z4004⟩,⟨(R u75 Z1375 75),Z2271,Z3524,Z4068⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2512,Z3773,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4155,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1766,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R (R Z799 u14 14) u15 15),(R u119 Z1987 119),Z2873,Z3935⟩,⟨(R u119 (R u71 Z1171 71) 119),(R u98 Z2160 98),(R (R Z3122 u123 123) u128 128),Z4024⟩,⟨Z1437,(R (R Z2354 u14 14) u62 62),Z3617,Z4090⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),(R u34 Z1814 34),Z2678,Z3864⟩,⟨(R u82 Z909 82),Z2031,Z2912,(R Z3953 u14 14)⟩,⟨Z1228,Z2228,(R u63 Z3273 63),Z4040⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),Z2376,Z3682,Z4106⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z1877 u5 5),(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨(R u82 Z997 82),Z2067,(R (R Z2964 u123 123) u125 125),Z3990⟩,⟨Z1286,Z2255,Z3397,Z4056⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z2459,Z3738,Z4122⟩⟩,⟨⟨(R Z590 u11 11),(R u34 Z1916 34),Z2805,(R Z3918 u14 14)⟩,⟨Z1064,Z2114,Z3071,Z4008⟩,⟨Z1400,Z2275,Z3540,Z4072⟩,⟨(R u98 Z1730 98),Z2538,Z3791,Z4139⟩⟩⟩,⟨⟨⟨⟨Z186,Z4159,Z186,Z186⟩,Z1780,Z2623,Z3835⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R Z2883 u55 55),(R Z3939 u62 62)⟩,⟨Z1192,Z2172,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4028⟩,⟨Z1441,Z2359,Z3632,Z4094⟩⟩,⟨⟨Z372,(R u98 Z1828 98),Z2691,Z3880⟩,⟨(R u82 (R Z916 u66 66) 82),Z2046,(R (R Z2933 u59 59) u61 61),(R Z3957 u14 14)⟩,⟨Z1248,Z2232,Z3322,Z4044⟩,⟨(R u63 Z1557 63),(R u63 Z2388 63),Z3688,Z4110⟩⟩,⟨⟨(R Z509 u66 66),Z1887,(R Z2751 u125 125),Z3906⟩,⟨(R u82 Z1009 82),Z2083,(R (R Z2991 u26 26) u62 62),Z3994⟩,⟨(R u82 Z1329 82),Z2259,Z3489,Z4060⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z2483 u80 80) u111 111),Z3756,Z4127⟩⟩,⟨⟨(R Z617 u80 80),(R u98 Z1936 98),(R u127 (R u119 Z2841 119) 127),Z3923⟩,⟨Z1075,(R u34 Z2122 34),Z3087,Z4012⟩,⟨(R (R Z1418 u20 20) u26 26),(R u13 Z2285 13),Z3574,Z4076⟩,⟨(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3800,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2587 82) 98),Z3809⟩,⟨(R (R (R (R Z721 u70 70) u77 77) u80 80) u94 94),(R Z1955 u70 70),(R u127 (R u119 Z2850 119) 127),Z3928⟩,⟨Z1129,(R u98 Z2145 98),(R Z3096 u59 59),Z4017⟩,⟨Z1427,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3587,Z4081⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4164 u62 62),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u34 Z1800 34),Z2652,Z3847⟩,⟨(R u82 (R u65 Z866 65) 82),Z2017,(R u119 Z2891 119),(R Z3945 u14 14)⟩,⟨Z1216,(R u75 Z2200 75),(R u63 Z3236 63),(R Z4033 u62 62)⟩,⟨(R u30 (R u13 Z1453 13) 30),Z2367,Z3641,Z4099⟩⟩,⟨⟨Z406,(R u98 Z1841 98),Z2706,Z3885⟩,⟨Z937,Z2055,Z2947,Z3982⟩,⟨Z1268,Z2241,Z3335,(R Z4049 u62 62)⟩,⟨(R u63 Z1571 63),Z2435,Z3719,Z4115⟩⟩,⟨⟨(R u75 Z548 75),Z1900,Z2781,Z3911⟩,⟨Z1038,Z2096,Z2998,Z3999⟩,⟨(R (R Z1366 u11 11) u59 59),Z2267,Z3498,Z4065⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2488,Z3763,(R Z4132 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4152 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1754,Z2604,Z3826⟩,⟨Z796,(R (R Z1982 u7 7) u55 55),Z2870,Z3932⟩,⟨(R (R Z1155 u7 7) u55 55),(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128),Z4021⟩,⟨Z1432,Z2329,Z3613,Z4086⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u34 Z1811 34),(R Z2670 u20 20),Z3858⟩,⟨(R u82 Z903 82),Z2025,Z2901,(R Z3950 u14 14)⟩,⟨Z1224,Z2224,(R u63 Z3270 63),Z4037⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z2371,Z3665,Z4103⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1860,(R (R Z2721 u55 55) u61 61),Z3898⟩,⟨Z952,Z2060,(R (R Z2961 u123 123) u125 125),Z3986⟩,⟨Z1280,Z2252,Z3349,Z4053⟩,⟨(R u30 Z1620 30),Z2456,Z3726,Z4119⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R u34 Z1906 34),Z2794,Z3915⟩,⟨Z1057,Z2109,Z3015,Z4005⟩,⟨(R u75 Z1381 75),Z2272,Z3536,Z4069⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2513,Z3774,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R Z113 u7 7) u11 11),Z4156,(R (R Z113 u7 7) u11 11),(R (R Z113 u7 7) u11 11)⟩,Z1768,(R (R Z2619 u55 55) u59 59),Z3831⟩,⟨Z830,(R u119 Z1990 119),Z2878,Z3936⟩,⟨Z1182,(R u98 Z2161 98),(R Z3123 u128 128),Z4025⟩,⟨Z1438,Z2356,Z3618,Z4091⟩⟩,⟨⟨(R u71 Z342 71),(R u34 Z1815 34),Z2681,Z3866⟩,⟨(R u82 Z910 82),Z2039,Z2920,(R Z3954 u14 14)⟩,⟨Z1231,Z2229,(R u63 Z3274 63),Z4041⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),Z2377,Z3683,Z4107⟩⟩,⟨⟨(R u65 Z452 65),Z1880,(R u119 Z2727 119),Z3902⟩,⟨(R u82 Z998 82),Z2070,Z2965,Z3991⟩,⟨(R u82 Z1316 82),Z2256,Z3432,Z4057⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2460,Z3739,(R Z4123 u62 62)⟩⟩,⟨⟨(R u75 Z594 75),(R u34 Z1917 34),(R u127 (R u119 Z2834 119) 127),Z3920⟩,⟨Z1069,Z2115,Z3082,Z4009⟩,⟨Z1401,Z2276,Z3542,Z4073⟩,⟨(R u98 Z1731 98),Z2539,Z3794,(R Z4140 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4160,Z187,Z187⟩,Z1789,(R u119 Z2626 119),Z3837⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,(R Z2884 u55 55),(R Z3941 u14 14)⟩,⟨Z1202,(R Z2191 u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4029⟩,⟨Z1444,Z2361,Z3633,Z4095⟩⟩,⟨⟨Z373,(R u98 Z1836 98),Z2693,Z3881⟩,⟨Z917,Z2051,(R (R Z2934 u59 59) u61 61),(R Z3958 u14 14)⟩,⟨Z1251,Z2233,Z3325,Z4045⟩,⟨(R u63 Z1560 63),(R u63 Z2390 63),Z3697,Z4111⟩⟩,⟨⟨(R Z510 u66 66),Z1892,Z2753,Z3907⟩,⟨(R u82 Z1011 82),Z2086,Z2992,Z3995⟩,⟨Z1341,Z2261,Z3491,Z4061⟩,⟨Z1659,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3758,Z4128⟩⟩,⟨⟨(R u13 Z637 13),(R u98 Z1937 98),(R u127 (R u119 Z2843 119) 127),Z3924⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3091,Z4013⟩,⟨Z1421,(R Z2297 u61 61),Z3575,Z4077⟩,⟨(R u98 Z1737 98),(R u34 (R u18 Z2561 18) 34),Z3803,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4149,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1746,Z2594,Z3813⟩,⟨(R (R (R Z723 u70 70) u80 80) u94 94),Z1958,(R u127 (R u119 Z2852 119) 127),Z3929⟩,⟨(R Z1151 u55 55),(R u98 Z2148 98),Z3111,Z4018⟩,⟨Z1428,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3601,Z4082⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4165,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u34 Z1801 34),Z2653,Z3848⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2019,(R u119 Z2892 119),(R Z3946 u14 14)⟩,⟨Z1217,(R u75 Z2205 75),(R u63 Z3246 63),Z4034⟩,⟨(R u30 (R u13 Z1455 13) 30),Z2368,Z3644,Z4100⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z1852,Z2707,Z3886⟩,⟨(R Z938 u20 20),Z2056,Z2948,Z3983⟩,⟨Z1273,Z2242,Z3337,Z4050⟩,⟨Z1606,Z2446,Z3721,Z4116⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z1901,Z2787,Z3912⟩,⟨(R (R Z1044 u5 5) u22 22),Z2102,Z3003,Z4000⟩,⟨(R (R Z1367 u11 11) u59 59),Z2268,Z3500,Z4066⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2499,Z3764,Z4133⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4153,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1763,Z2610,Z3828⟩,⟨Z797,(R (R Z1983 u7 7) u55 55),Z2871,Z3933⟩,⟨(R u71 Z1158 71),(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128),Z4022⟩,⟨Z1433,Z2330,Z3614,Z4087⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u34 Z1812 34),(R Z2671 u20 20),Z3860⟩,⟨(R u82 Z906 82),Z2028,Z2904,(R Z3951 u14 14)⟩,⟨Z1225,Z2226,(R u63 Z3271 63),Z4038⟩,⟨(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2374,Z3668,Z4104⟩⟩,⟨⟨(R u65 Z441 65),Z1866,(R (R Z2722 u55 55) u61 61),Z3899⟩,⟨(R Z964 u67 67),Z2064,(R Z2962 u123 123),Z3987⟩,⟨Z1282,Z2253,Z3357,Z4054⟩,⟨Z1623,Z2457,Z3733,Z4120⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),(R u34 Z1910 34),Z2799,Z3916⟩,⟨Z1058,Z2111,Z3016,Z4006⟩,⟨(R (R Z1389 u95 95) u123 123),Z2273,Z3538,Z4070⟩,⟨(R u34 Z1719 34),Z2525,Z3787,Z4137⟩⟩⟩,⟨⟨⟨⟨Z146,(R Z4157 u62 62),Z146,Z146⟩,Z1769,(R (R Z2620 u55 55) u59 59),Z3832⟩,⟨(R u18 (R u1 Z833 1) 18),(R u119 (R u71 Z1994 71) 119),(R Z2880 u55 55),Z3937⟩,⟨Z1190,(R u98 Z2163 98),Z3220,Z4026⟩,⟨Z1439,Z2357,Z3619,Z4092⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R u98 Z1826 98),Z2682,Z3868⟩,⟨(R u82 Z912 82),Z2042,Z2922,(R Z3955 u14 14)⟩,⟨Z1235,Z2230,Z3317,Z4042⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2380,Z3684,Z4108⟩⟩,⟨⟨Z486,Z1881,(R u119 Z2729 119),Z3903⟩,⟨(R u82 Z1000 82),Z2076,Z2968,Z3992⟩,⟨(R u82 Z1323 82),Z2257,Z3473,Z4058⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2472,Z3741,Z4124⟩⟩,⟨⟨(R u75 Z600 75),(R u34 Z1922 34),(R u127 (R u119 Z2837 119) 127),Z3921⟩,⟨Z1070,Z2116,Z3085,Z4010⟩,⟨Z1404,Z2281,Z3543,Z4074⟩,⟨(R u98 Z1732 98),(R u34 (R u18 Z2551 18) 34),Z3795,Z4141⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4161 u62 62),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R Z1794 u67 67),(R u119 Z2633 119),Z3839⟩,⟨(R u82 (R u65 Z859 65) 82),Z2014,(R u119 Z2886 119),(R Z3942 u14 14)⟩,⟨Z1210,(R (R Z2193 u11 11) u59 59),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4030⟩,⟨Z1446,Z2362,Z3635,Z4096⟩⟩,⟨⟨(R Z378 u7 7),(R u98 Z1837 98),Z2696,Z3882⟩,⟨Z934,Z2052,(R (R Z2935 u59 59) u61 61),(R Z3959 u14 14)⟩,⟨Z1254,Z2235,Z3327,Z4046⟩,⟨(R u63 Z1562 63),(R u63 Z2394 63),Z3706,Z4112⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z1893,Z2756,Z3908⟩,⟨(R u82 Z1012 82),Z2088,Z2994,Z3996⟩,⟨Z1343,Z2262,Z3493,Z4062⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3760,Z4129⟩⟩,⟨⟨(R (R (R (R Z718 u70 70) u77 77) u80 80) u94 94),(R u98 Z1942 98),(R u127 (R u119 Z2846 119) 127),Z3925⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),(R Z3092 u59 59),Z4014⟩,⟨Z1424,Z2307,Z3577,(R Z4078 u62 62)⟩,⟨(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),Z3805,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4150,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1751,Z2597,Z3817⟩,⟨Z794,Z1959,(R u119 Z2855 119),Z3930⟩,⟨(R (R Z1153 u7 7) u55 55),(R u98 Z2151 98),Z3112,Z4019⟩,⟨Z1429,(R (R Z2327 u77 77) u125 125),Z3602,Z4084⟩⟩,⟨⟨⟨(R u79 (R u71 Z328 71) 79),(R Z4166 u62 62),(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,(R u34 Z1802 34),Z2655,Z3849⟩,⟨(R u82 Z901 82),Z2020,(R u119 Z2895 119),(R Z3948 u14 14)⟩,⟨Z1222,(R (R Z2217 u111 111) u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4035⟩,⟨(R u13 Z1464 13),Z2369,Z3651,(R Z4101 u62 62)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z1854,Z2710,Z3895⟩,⟨(R Z941 u20 20),Z2057,(R (R Z2959 u123 123) u125 125),Z3984⟩,⟨Z1274,Z2247,Z3339,Z4051⟩,⟨(R u30 Z1617 30),Z2448,Z3722,Z4117⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z1903,Z2788,Z3913⟩,⟨(R (R Z1048 u5 5) u22 22),Z2103,Z3004,Z4003⟩,⟨(R u75 Z1370 75),Z2269,Z3517,Z4067⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2511,Z3765,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4154,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1764,(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1984 u7 7) u55 55),Z2872,Z3934⟩,⟨(R u119 (R u71 Z1165 71) 119),(R u98 Z2158 98),(R (R Z3120 u123 123) u128 128),Z4023⟩,⟨Z1436,Z2331,Z3616,Z4089⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R u34 Z1813 34),(R Z2673 u20 20),Z3861⟩,⟨(R u82 Z907 82),Z2029,(R Z2911 u128 128),(R Z3952 u14 14)⟩,⟨Z1226,Z2227,(R u63 Z3272 63),Z4039⟩,⟨(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2375,Z3680,Z4105⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z1874 u5 5),(R (R Z2724 u55 55) u61 61),Z3900⟩,⟨(R Z966 u67 67),Z2065,(R Z2963 u125 125),Z3988⟩,⟨Z1285,Z2254,Z3392,Z4055⟩,⟨Z1631,Z2458,Z3735,Z4121⟩⟩,⟨⟨Z565,(R u34 Z1911 34),Z2802,(R Z3917 u62 62)⟩,⟨Z1063,Z2112,Z3017,Z4007⟩,⟨Z1394,Z2274,Z3539,Z4071⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2537,Z3789,Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u20 20),Z4158,(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,Z1777,(R u119 Z2621 119),Z3833⟩,⟨(R u18 (R u1 Z836 1) 18),(R u119 (R u71 Z2000 71) 119),(R Z2881 u55 55),Z3938⟩,⟨Z1191,Z2170,(R (R Z3224 u125 125) u128 128),Z4027⟩,⟨Z1440,Z2358,Z3620,Z4093⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),(R u98 Z1827 98),Z2690,Z3875⟩,⟨(R u82 Z914 82),Z2045,Z2932,(R Z3956 u14 14)⟩,⟨Z1247,Z2231,Z3318,Z4043⟩,⟨(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R u63 Z2385 63),Z3686,Z4109⟩⟩,⟨⟨Z491,Z1886,(R u119 Z2730 119),Z3905⟩,⟨(R u82 Z1007 82),Z2077,(R (R Z2990 u26 26) u62 62),Z3993⟩,⟨(R u82 Z1328 82),Z2258,Z3488,Z4059⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2482 u111 111) u128 128),Z3745,Z4126⟩⟩,⟨⟨(R u75 Z601 75),(R u98 Z1932 98),(R u127 (R u119 Z2840 119) 127),Z3922⟩,⟨Z1072,Z2117,Z3086,Z4011⟩,⟨Z1413,(R u13 Z2283 13),Z3572,Z4075⟩,⟨(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3799,Z4142⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4162,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R Z1795 u67 67),(R Z2644 u123 123),Z3840⟩,⟨(R u82 (R u65 Z862 65) 82),Z2015,(R u119 Z2888 119),(R Z3943 u14 14)⟩,⟨Z1212,(R (R Z2195 u11 11) u59 59),(R (R Z3229 u94 94) u128 128),Z4031⟩,⟨Z1447,Z2363,Z3637,Z4097⟩⟩,⟨⟨(R u71 Z389 71),(R u98 Z1839 98),Z2697,Z3883⟩,⟨Z935,Z2053,(R (R Z2938 u59 59) u61 61),(R (R Z3960 u14 14) u62 62)⟩,⟨Z1262,Z2236,Z3328,Z4047⟩,⟨(R u63 Z1566 63),(R u63 Z2396 63),Z3716,(R Z4113 u62 62)⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z1894,(R (R Z2778 u22 22) u62 62),Z3909⟩,⟨Z1021,Z2091,Z2995,Z3997⟩,⟨(R Z1363 u59 59),Z2265,Z3495,Z4063⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3761,Z4130⟩⟩,⟨⟨(R (R (R Z719 u70 70) u77 77) u80 80),(R u98 Z1943 98),(R u127 (R u119 Z2847 119) 127),Z3926⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),(R Z3093 u59 59),(R Z4015 u62 62)⟩,⟨Z1425,(R (R Z2323 u111 111) u125 125),Z3578,Z4079⟩,⟨(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),Z3806,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
