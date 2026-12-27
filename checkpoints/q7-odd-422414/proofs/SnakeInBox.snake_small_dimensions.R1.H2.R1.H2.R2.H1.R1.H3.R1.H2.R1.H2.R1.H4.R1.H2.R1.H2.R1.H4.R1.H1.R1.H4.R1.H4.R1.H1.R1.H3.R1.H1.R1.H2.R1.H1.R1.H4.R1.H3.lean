import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1314592 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1531963) (lf 12987084341976450662480) (lf 3391851)) (node (lf 113811198828687) (lf 7047094345) (lf 1941613) (lf 102264782405656)) (node (lf 51129237069837) (lf 53331750412365) (lf 16712106216) (lf 12482797626)) (node (lf 129204361715851) (lf 1777753) (lf 3408175) (lf 133056342933606))) (node (node (lf 40133852274697) (lf 12685107381) (lf 893029) (lf 3424627)) (node (lf 14027202705) (lf 50033081278475) (lf 13577380161132188991536) (lf 13087506460)) (node (lf 10671562897) (lf 132505178595529) (lf 1711431637323710524) (lf 15033983072)) (node (lf 1433647) (lf 136904298930389) (lf 3547567) (lf 1433647))) (node (node (lf 11476885643) (lf 1630403) (lf 127558852821190) (lf 3441021)) (node (lf 48929945346057) (lf 6241755211) (lf 1666396741031444562) (lf 119857371365406)) (node (lf 1417385) (lf 63228026200147) (lf 3227907) (lf 15369617486)) (node (lf 62125695639569) (lf 14698569883) (lf 3490127) (lf 62125695639569))) (node (node (lf 43433863553039) (lf 1630279) (lf 136905372803273) (lf 102264245534736)) (node (lf 85232590957988797898440714) (lf 44535523139655) (lf 1103514964915290292) (lf 16107044899)) (node (lf 7046832169) (lf 7852433429) (lf 3522845) (lf 128657893703776)) (node (lf 1990837) (lf 121510733389981) (lf 3473761) (lf 1990837)))) (node (node (node (lf 1204363) (lf 11584834534455803985946) (lf 15101272273) (lf 3244397)) (node (lf 7600842271574581174410) (lf 14564270279) (lf 7584194637) (lf 119856968712216)) (node (lf 12684861595) (lf 53331750412305) (lf 1990875) (lf 123157785346106)) (node (lf 4094042157) (lf 66526963769417) (lf 3522863) (lf 136355146301546))) (node (node (lf 1006739467) (lf 12684992669) (lf 1941733) (lf 3375481)) (node (lf 5570256915) (lf 99740291233316286277107722) (lf 132506789224625) (lf 15369207836)) (node (lf 10537345169) (lf 132505178595473) (lf 974943) (lf 15436636262)) (node (lf 1360121175480811534) (lf 9150593986187708924056) (lf 3260741) (lf 1360121175480811534))) (node (node (lf 15944059559947) (lf 630857) (lf 62129454243881) (lf 3359103)) (node (lf 118757524668552) (lf 7315628109) (lf 16309313747) (lf 126454441230366)) (node (lf 1876141) (lf 16309199059) (lf 3350935) (lf 133054732320846)) (node (lf 11879702697) (lf 53332555816989) (lf 3293523) (lf 11879702697))) (node (node (lf 43433863667727) (lf 12027736542807803314182) (lf 9150666052578913616040) (lf 123154966773776)) (node (lf 102815008776339) (lf 12322848423588720590862) (lf 7986896999) (lf 11677491246)) (node (lf 1908905) (lf 14295916693) (lf 3473695) (lf 15435874405)) (node (lf 133053390684306) (lf 1008927826794610844) (lf 3162467) (lf 133053390684306)))) (node (node (node (lf 1543626759) (lf 1532059) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 26939175854093) (lf 15638077641) (lf 132507057873069) (lf 126454038577176)) (node (lf 10551960982613777399830) (lf 62128917192777) (lf 1794235) (lf 128655343566906)) (node (lf 11879686315) (lf 15101272277) (lf 3391803) (lf 11879686315))) (node (node (lf 2885902347) (lf 4228243487) (lf 57731273482311) (lf 3473785)) (node (lf 1728659) (lf 120410282221707) (lf 132506722107568) (lf 133051376877596)) (node (lf 1843357) (lf 132506252353681) (lf 1056889) (lf 16107724912)) (node (lf 96768768688270) (lf 12765570287955625000986) (lf 3342663) (lf 96768768688270))) (node (node (lf 112709673787531) (lf 1679555) (lf 66528037642281) (lf 3473791)) (node (lf 50029725442067) (lf 15906480331) (lf 7852679253) (lf 136350046027806)) (node (lf 1384583) (lf 16309182611) (lf 3547567) (lf 126458467762266)) (node (lf 16174686381) (lf 6510321741) (lf 3440987) (lf 16174686381))) (node (node (lf 113810124972175) (lf 15503843527) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 120409073901723) (lf 114912858267791) (lf 66528440295513) (lf 123156980039726)) (node (lf 58827831877675) (lf 16443482325) (lf 3195173) (lf 16107044965)) (node (lf 7852236853) (lf 6376087631) (lf 3408231) (lf 7852236853)))) (node (node (node (lf 1171591) (lf 4094124061) (lf 1089999767986790594) (lf 3506545)) (node (lf 10035389090457605750792) (lf 1663051) (lf 1080994217999302828) (lf 136349643374616)) (node (lf 10671571086) (lf 123709085573325) (lf 1711438234930479196) (lf 13825065027)) (node (lf 11879686285) (lf 16711950553) (lf 3244349) (lf 11879686285))) (node (node (lf 10403029131) (lf 581699) (lf 1612353544697692230) (lf 3219847)) (node (lf 954862087519248530) (lf 8043708269824413548682) (lf 64329148555347) (lf 102265185058846)) (node (lf 1008893188419813520) (lf 8855446076609906966672) (lf 8658034785) (lf 16644595832)) (node (lf 26941189333009) (lf 14832853195) (lf 3342667) (lf 26941189333009))) (node (node (lf 1171471) (lf 1745101) (lf 136905372803303) (lf 85771570872336)) (node (lf 50029859659787) (lf 15906611405) (lf 112434528969722038816768052) (lf 15033172003)) (node (lf 1892487) (lf 7852433491) (lf 3490065) (lf 136354072559706)) (node (lf 16174686353) (lf 123709890978005) (lf 3318163) (lf 16174686353))) (node (node (lf 113811198697611) (lf 1646665) (lf 15906726059) (lf 85772107743256)) (node (lf 8043618172539944263818) (lf 114363102478478) (lf 113643749955258445950812216) (lf 128654538260526)) (node (lf 90067113590792198824411146) (lf 14497235142) (lf 3326245) (lf 16643981413)) (node (lf 2007221) (lf 53332690018385) (lf 3211625) (lf 2007221))))) (node (node (node (node (lf 1138823) (lf 33539064422427) (lf 12987084341976316444752) (lf 3441003)) (node (lf 6420178585566483398790) (lf 7047159881) (lf 7584194667) (lf 10201096216)) (node (lf 51131384569869) (lf 53331750412361) (lf 16712106200) (lf 13087752250)) (node (lf 837765199746654346) (lf 66526963769429) (lf 3440943) (lf 136354877866086))) (node (node (lf 900812294115631238) (lf 12685107373) (lf 958565) (lf 3506547)) (node (lf 7674638247921714299016) (lf 58829174300683) (lf 13577380161132188794928) (lf 113260167282716)) (node (lf 1302681) (lf 114912858284177) (lf 1056887) (lf 1876035)) (node (lf 1360121175547961386) (lf 136903762026649) (lf 3178821) (lf 1360121175547961386))) (node (node (lf 13624369291) (lf 1663171) (lf 1908841) (lf 3473789)) (node (lf 48932092846103) (lf 6241787981) (lf 16443662547) (lf 123155906297886)) (node (lf 1482921) (lf 63228026183699) (lf 3260675) (lf 126457662455886)) (node (lf 11215841098488869093392) (lf 990912328639266970) (lf 3539279) (lf 11215841098488869093392))) (node (node (lf 25840603750411) (lf 56630151028807) (lf 136905372803241) (lf 9664225296)) (node (lf 87421711769739) (lf 52232104534087) (lf 1117027413064843444) (lf 16241279011)) (node (lf 7046897705) (lf 14564368595) (lf 3359007) (lf 131956428636256)) (node (lf 1532051) (lf 123709890928797) (lf 3490145) (lf 1532051)))) (node (node (node (lf 1597579) (lf 1414163272302936090) (lf 123709823844560) (lf 3309933)) (node (lf 7600842271574581174406) (lf 15638012103) (lf 7584194605) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 62127843434513) (lf 1990843) (lf 12483076154)) (node (lf 7315267629) (lf 53332287234073) (lf 3244337) (lf 133057014022256))) (node (node (lf 2885787659) (lf 851282596235411612) (lf 2007269) (lf 3408249)) (node (lf 1220755) (lf 120410416455883) (lf 132506990739664) (lf 126454307012636)) (node (lf 1286297) (lf 132506252353741) (lf 974911) (lf 15704342595)) (node (lf 11879702699) (lf 1794139) (lf 3293509) (lf 11879702699))) (node (node (lf 24740957921293) (lf 696393) (lf 66527500755017) (lf 3383707)) (node (lf 1269787) (lf 7315496973) (lf 1990867) (lf 128653464518686)) (node (lf 1876149) (lf 14295916691) (lf 3416479) (lf 136353267253326)) (node (lf 11879702673) (lf 6241869909) (lf 3342675) (lf 11879702673))) (node (node (lf 96216999387275) (lf 13893181639) (lf 1925227) (lf 9664503824)) (node (lf 120407194820755) (lf 12322848423038629232654) (lf 2039929) (lf 13087653934)) (node (lf 15637815465) (lf 14832836821) (lf 3490079) (lf 15436914790)) (node (lf 1482805) (lf 6510338139) (lf 3309923) (lf 1482805)))) (node (node (node (lf 4764852231) (lf 1548349) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 44533509398543) (lf 14027399305) (lf 132507057627309) (lf 128653061865496)) (node (lf 10551960982613777399822) (lf 53331750363153) (lf 133056612221114) (lf 131953878499386)) (node (lf 12684992683) (lf 16711885013) (lf 3473723) (lf 12684992683))) (node (node (lf 5033385995) (lf 1432179320012783646) (lf 13208400238713586335814) (lf 3506553)) (node (lf 15944596496403) (lf 129207314800843) (lf 1990771) (lf 136349911810076)) (node (lf 1253521) (lf 8855446076609906966728) (lf 1056881) (lf 16241279043)) (node (lf 1450033) (lf 12765570287955624935450) (lf 3424585) (lf 1450033))) (node (node (lf 95118293049483) (lf 1679561) (lf 62129453998121) (lf 3506559)) (node (lf 50031738724379) (lf 13758980237) (lf 7852679221) (lf 11677319203)) (node (lf 1892521) (lf 8929206032956583854226) (lf 3383707) (lf 128657491050586)) (node (lf 132503030833297) (lf 6510321693) (lf 3473755) (lf 132503030833297))) (node (node (lf 113811198713999) (lf 13893165191) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 120409073868947) (lf 113813078204559) (lf 66528306077785) (lf 11677769774)) (node (lf 58827831894059) (lf 16443416725) (lf 3227941) (lf 16108003440)) (node (lf 11363716799950966136852) (lf 6376087583) (lf 3424615) (lf 11363716799950966136852)))) (node (node (node (lf 13355835527) (lf 4094074909) (lf 1876069) (lf 3539313)) (node (lf 114908697059465) (lf 50033081294923) (lf 1974385) (lf 86871887822876)) (node (lf 10671595665) (lf 132505178595533) (lf 1711438234930479164) (lf 13826023502)) (node (lf 15906250925) (lf 16711885001) (lf 3277117) (lf 15906250925))) (node (node (lf 13624254603) (lf 614467) (lf 15638257891) (lf 3375485)) (node (lf 17044108140563) (lf 8634058123378647646346) (lf 13651122103080490647634) (lf 10603749406)) (node (lf 352291) (lf 8855446076609906933904) (lf 8657969249) (lf 119860592590926)) (node (lf 62125695688745) (lf 14832853147) (lf 3359055) (lf 62125695688745))) (node (node (lf 43431850270727) (lf 1876173) (lf 132506789404873) (lf 86871082516496)) (node (lf 50031738740763) (lf 15906480269) (lf 136905641320661) (lf 1876003)) (node (lf 126455515512966) (lf 5704933397) (lf 3522833) (lf 15033213024)) (node (lf 8855234388183685070992) (lf 123709890977997) (lf 3375457) (lf 8855234388183685070992))) (node (node (lf 96217938911367) (lf 5973286983) (lf 130307900137643) (lf 86871619387416)) (node (lf 8043618171440365453450) (lf 114363102445710) (lf 113643749955258445145505848) (lf 131953073193006)) (node (lf 90068884478223274941366282) (lf 1769682) (lf 3162411) (lf 16644874360)) (node (lf 16443220149) (lf 106390194929471084095537232) (lf 3309929) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 1414164371881812010) (lf 123709890961617) (lf 3457387)) (node (lf 7600770206283894702214) (lf 99135754527527676485877768) (lf 7315742797) (lf 13087473688)) (node (lf 10478164998020038606868) (lf 44535523123217) (lf 16712007896) (lf 113262180548666)) (node (lf 1053944578930204810) (lf 53332287332377) (lf 3457327) (lf 131957099724906))) (node (node (lf 900812294652502150) (lf 12685107357) (lf 1876195) (lf 3309941)) (node (lf 1543675923) (lf 99739700883462732043010058) (lf 13577380161131920359472) (lf 119857237147676)) (node (lf 1302673) (lf 132506252353743) (lf 1056863) (lf 1876163)) (node (lf 11142112670088899674126) (lf 136904298930377) (lf 3195205) (lf 11142112670088899674126))) (node (node (lf 13624500363) (lf 1728707) (lf 66528037642343) (lf 3506557)) (node (lf 48932092846101) (lf 7315529805) (lf 2007283) (lf 10604027934)) (node (lf 1876137) (lf 12470512450370236071954) (lf 3293443) (lf 128656685744206)) (node (lf 11879702701) (lf 1810525) (lf 3162451) (lf 11879702701))) (node (node (lf 25840603750407) (lf 43435608825863) (lf 8855486620552901755048) (lf 113259361976336)) (node (lf 120407060603027) (lf 12322848423588720623686) (lf 8121147507) (lf 16643981347)) (node (lf 1450153) (lf 14832804051) (lf 3408159) (lf 133055940280416)) (node (lf 1990843) (lf 123709890863261) (lf 3514795) (lf 1990843)))) (node (node (node (lf 1597587) (lf 1414164371814563866) (lf 63229100089443) (lf 3285391)) (node (lf 7600842271574514024582) (lf 13490512009) (lf 110016382146554406048989228) (lf 10201374744)) (node (lf 1302559) (lf 62128917192781) (lf 1925339) (lf 15369453626)) (node (lf 7315365933) (lf 66526963769369) (lf 3522869) (lf 136355548954736))) (node (node (lf 1812062219) (lf 4228341807) (lf 1892455) (lf 3424633)) (node (lf 1269907) (lf 129206509478091) (lf 132506990739632) (lf 128653330300956)) (node (lf 1286289) (lf 132505178579089) (lf 778303) (lf 15705071722)) (node (lf 97318524510351) (lf 50033349713947) (lf 3342661) (lf 97318524510351))) (node (node (lf 42333143965709) (lf 11953940565911115726914) (lf 66527500754985) (lf 3408255)) (node (lf 32437673631771) (lf 14027432139) (lf 2007157) (lf 131951999451166)) (node (lf 125356406571176) (lf 16309248211) (lf 3482023) (lf 123159932829786)) (node (lf 16174686383) (lf 6241869853) (lf 3359067) (lf 16174686383))) (node (node (lf 113809185431691) (lf 15503794375) (lf 59930565173323) (lf 15369109520)) (node (lf 102815008776331) (lf 114912858300615) (lf 66528440393833) (lf 113261375242286)) (node (lf 1400875) (lf 16443449557) (lf 3522847) (lf 15704342629)) (node (lf 4094107701) (lf 6510338127) (lf 3342691) (lf 4094107701)))) (node (node (node (lf 9597689991) (lf 4094124085) (lf 133606435250403) (lf 3457393)) (node (lf 44533509398541) (lf 15638143177) (lf 1080994218402152620) (lf 131951596797976)) (node (lf 10551960982613777367054) (lf 62127843385361) (lf 7852630109) (lf 133053390143546)) (node (lf 15906218155) (lf 14564368537) (lf 3506491) (lf 15906218155))) (node (node (lf 5033517067) (lf 1548465) (lf 1612353544764842082) (lf 3539321)) (node (lf 29139004497941) (lf 120410416439435) (lf 65428794531939) (lf 10603487262)) (node (lf 1843353) (lf 8265082710607389065360) (lf 1056865) (lf 16241942642)) (node (lf 26941189365777) (lf 121510733439179) (lf 3162443) (lf 26941189365777))) (node (node (lf 112710479093899) (lf 1745097) (lf 108807456308923179341512744) (lf 3539327)) (node (lf 50029859659795) (lf 14832771277) (lf 8121131093) (lf 12482723875)) (node (lf 1433735) (lf 1744981) (lf 3244301) (lf 131956025983066)) (node (lf 11879653521) (lf 6241820701) (lf 3490139) (lf 11879653521))) (node (node (lf 96217938911371) (lf 15503777927) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 6862900449933387776138) (lf 114363102478534) (lf 113643749955258445950943320) (lf 15369355310)) (node (lf 58827026554891) (lf 14564352199) (lf 3260709) (lf 16241279077)) (node (lf 1548469) (lf 6375989279) (lf 3457383) (lf 1548469)))) (node (node (node (lf 1630343) (lf 4094009373) (lf 827491) (lf 3359091)) (node (lf 11879456911) (lf 58829979623499) (lf 62129722695761) (lf 95667980976156)) (node (lf 1302685) (lf 114912858316945) (lf 1711438234930348092) (lf 14631329882)) (node (lf 12684992653) (lf 14564270233) (lf 3211583) (lf 12684992653))) (node (node (lf 10403045515) (lf 680003) (lf 15638257863) (lf 3391869)) (node (lf 17044108140551) (lf 1679437) (lf 1666396741098692706) (lf 13087522846)) (node (lf 811043) (lf 8855446076609772716176) (lf 3162371) (lf 123159127523406)) (node (lf 62125695688721) (lf 14698569931) (lf 3408207) (lf 62125695688721))) (node (node (lf 25840603766799) (lf 1876181) (lf 132506789404841) (lf 9663963152)) (node (lf 50031738707987) (lf 8707854109071898132620) (lf 136905641320629) (lf 15435874339)) (node (lf 1384489) (lf 7852466261) (lf 3244315) (lf 15369764960)) (node (lf 1532085) (lf 123709890977949) (lf 3408225) (lf 1532085))) (node (node (lf 113810124955783) (lf 7047028807) (lf 15772442827) (lf 10200834072)) (node (lf 1286173) (lf 113813011087502) (lf 136905641238745) (lf 133052584837166)) (node (lf 96218878664843) (lf 1769670) (lf 3244331) (lf 128658296356966)) (node (lf 66524279119897) (lf 12987084341976450695256) (lf 3342697) (lf 66524279119897))))) (node (node (node (node (lf 1597575) (lf 1414164371881811994) (lf 15101305049) (lf 3539307)) (node (lf 7600842263877932630150) (lf 14027399367) (lf 7315742765) (lf 113259898847256)) (node (lf 10478164998020038606860) (lf 62128917192783) (lf 1990891) (lf 119859250413626)) (node (lf 1417261) (lf 66526426865689) (lf 3506479) (lf 133056611369066))) (node (node (lf 1138699) (lf 12685058205) (lf 1908965) (lf 3252619)) (node (lf 1812127763) (lf 99740291179273090748661770) (lf 132507057660081) (lf 123155772080156)) (node (lf 1843359) (lf 123709085573265) (lf 1056831) (lf 15435874371)) (node (lf 1360121175547961358) (lf 136903761928345) (lf 3227973) (lf 1360121175547961358))) (node (node (lf 7453250302387237781643) (lf 1859779) (lf 62129454243913) (lf 3539325)) (node (lf 48932092846089) (lf 5436448781) (lf 16443662547) (lf 15369224222)) (node (lf 1482925) (lf 14698586323) (lf 3326211) (lf 131955220676686)) (node (lf 132503030849709) (lf 6510321755) (lf 3277139) (lf 132503030849709))) (node (node (lf 43433863536647) (lf 56630151012359) (lf 9150634525732254580904) (lf 119856431841296)) (node (lf 120407060603019) (lf 12322848423588720623630) (lf 8121147495) (lf 102266258800686)) (node (lf 1384585) (lf 16443416787) (lf 3440927) (lf 136354475212896)) (node (lf 1990803) (lf 995415378645057692) (lf 3539297) (lf 1990803)))) (node (node (node (lf 106662426919046) (lf 1548475) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 1187857) (lf 14564335817) (lf 132507057873101) (lf 15369175064)) (node (lf 17044242358287) (lf 62127843418129) (lf 1925307) (lf 126456320278586)) (node (lf 7315234829) (lf 66526426767385) (lf 3359035) (lf 136355683172466))) (node (node (lf 5033287691) (lf 4228341791) (lf 65427989127267) (lf 3449251)) (node (lf 14161240211) (lf 113813212455051) (lf 132506990543024) (lf 131951865233436)) (node (lf 15100780689) (lf 132506252353737) (lf 1720445434319323198) (lf 16107044931)) (node (lf 11879702671) (lf 12765570287955625001034) (lf 3211591) (lf 11879702671))) (node (node (lf 9887797121270329483274) (lf 1646787) (lf 66528037642313) (lf 3441023)) (node (lf 50029859676187) (lf 14832738507) (lf 8121131123) (lf 133051511095326)) (node (lf 1433769) (lf 14698569875) (lf 3514795) (lf 15369715802)) (node (lf 11879686289) (lf 6510321749) (lf 3391835) (lf 11879686289))) (node (node (lf 113809185431687) (lf 13490512007) (lf 59930564976683) (lf 126453501706256)) (node (lf 120407194820747) (lf 114912858300559) (lf 66528440393817) (lf 119858445107246)) (node (lf 58827026571307) (lf 14564368533) (lf 3178789) (lf 15705350250)) (node (lf 7852204085) (lf 6510338079) (lf 3359079) (lf 7852204085)))) (node (node (node (lf 13355786375) (lf 4094124077) (lf 1089997568963535042) (lf 3482023)) (node (lf 10035389090457605750796) (lf 15638012041) (lf 1067481769849749676) (lf 133051108442136)) (node (lf 10671579279) (lf 62128917192721) (lf 7852630077) (lf 136351925076026)) (node (lf 12685025453) (lf 15101272265) (lf 3522875) (lf 12685025453))) (node (node (lf 9597722763) (lf 1540272) (lf 1612353544764842054) (lf 3187075)) (node (lf 117110136316053) (lf 129206509461643) (lf 65428794531923) (lf 95668115193886)) (node (lf 1843345) (lf 8855378520966094717072) (lf 8658034801) (lf 16643981379)) (node (lf 62125695688749) (lf 14832853203) (lf 3244363) (lf 62125695688749))) (node (node (lf 918828891648401546) (lf 1876169) (lf 108807751456828358694338600) (lf 83572547584016)) (node (lf 32437673615371) (lf 15906513101) (lf 8121131061) (lf 13825064995)) (node (lf 1892527) (lf 5973385299) (lf 3375377) (lf 133055537627226)) (node (lf 16174686377) (lf 6241755165) (lf 3539291) (lf 16174686377))) (node (node (lf 113810124955787) (lf 8486430125394151096454) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 8043618172539944263826) (lf 936862535504150670) (lf 113643749955258445950943288) (lf 126455514972206)) (node (lf 58827831861259) (lf 14497235142) (lf 3309861) (lf 16242221170)) (node (lf 1482901) (lf 1843297) (lf 3539303) (lf 1482901)))) (node (node (node (lf 40133852209159) (lf 11658617006051033448476) (lf 860261) (lf 3391859)) (node (lf 14026940559) (lf 58829979639883) (lf 13577380161132188991568) (lf 102265050841116)) (node (lf 15100797085) (lf 123709085573321) (lf 1711438234393477180) (lf 15033172035)) (node (lf 15906349229) (lf 16711884953) (lf 3350935) (lf 15906349229))) (node (node (lf 13624270987) (lf 811075) (lf 15504007367) (lf 3416479)) (node (lf 1253401) (lf 5436448843) (lf 1666396741098692690) (lf 113260301500446)) (node (lf 10773348927599370633250) (lf 1728595) (lf 3195139) (lf 13825253454)) (node (lf 62125695672337) (lf 120410684874907) (lf 3457359) (lf 62125695672337))) (node (node (lf 43432789811215) (lf 1026937276964864194) (lf 136904835915977) (lf 95667175669776)) (node (lf 50031738707979) (lf 1695823) (lf 136905641074869) (lf 15704342563)) (node (lf 3825606697) (lf 7852499029) (lf 3490077) (lf 126458870415456)) (node (lf 1482899) (lf 121510733455517) (lf 3440993) (lf 1482899))) (node (node (lf 113811198697607) (lf 5973352521) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 33537051025421) (lf 1712209) (lf 136905574121688) (lf 136351119769646)) (node (lf 129204361732267) (lf 1720518) (lf 3359023) (lf 131956831289446)) (node (lf 66524279021593) (lf 12987084341976450695248) (lf 3359083) (lf 66524279021593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4633481bd0de1 0x1e4e18383ed05c9 0x1e5611c823f0865 0x97a3cbc13d0869) (w 0xa1c17c4799851e 0x139c219479b85fa 0x1e7e32585ee8f3b 0x1d9a2b1c64b0ac5)) (q (w 0x1a423d0c75f088a 0xe3434a47a3871a 0xbe23d2c78d0ec6 0x1d7a3d3c073063a) (w 0x18b23d1c7830f46 0x18bc30947a98c5e 0xa3c1d447ab8c5a 0x105620a84408f5b))) (q (q (w 0x15fa1cec39d04bd 0x18bc2ef457f8c96 0x139c27a462d8c5a 0x158c2ed47af888a) (w 0x14ba3d9c1150f63 0x176a3dac5530c92 0x192c32447b78c96 0x1eee29785db0f73)) (q (w 0x1e7c31447bd8802 0x11143d784330f7f 0x192c2c747c189ce 0x19ba3e1c5db0b1f) (w 0x196a3e2c77f062e 0x15342fa47c7862e 0x1ee63dc86288f93 0x5a423447cb8a5e)))) (q (q (q (w 0x1f3e16687988f9b 0x192c30747d185f6 0x15b23eac6490fa7 0x17942ac47d78aa2) (w 0x1f662bf860e8ab3 0x19523edc6530a5d 0x15b62b6852f0aa2 0x1f762c286170ad1)) (q (w 0x44a3efc3170801 0x1f4417e47e181b6 0xfac1f786c08fa3 0x1d341f986c28fc7) (w 0x5cc0d247e38fc6 0x1f9e35b86b90fcb 0x119a3f4c2710ea1 0xbd23f5c28b087a))) (q (q (w 0x1fbe18d87ed855e 0x14c426b82150a35 0x12c416b84ac8fe3 0x6ec22884a08fe7) (w 0xa1c147837c8377 0x74136815a8feb 0x17be3e985ee8fef 0x9dc3fcc31b04bd)) (q (w 0x1f7408947fb850e 0x1ffe22c84ac8ffb 0x200631e863f0bb9 0x154c31d480387fe) (w 0x20162f285e28aa7 0x1702403c6170b7d 0x1ec41ff45c18bca 0x173632585cc9013))))) (q (q (q (q (w 0x153c2ca480b8bb6 0x203e31f8590901b 0x20342ea48118aca 0x1c7638e800e901b) (w 0x3a409c5cd0c75 0xffc36148158e42 0x9342a485ac902f 0x9c417a48198af2)) (q (w 0x193e327852e9037 0x16121cec3950739 0x1dc39e45858a9a 0x2407b481d902a) (w 0xc6412f40f781f2 0x2c00680f481f3 0x1d741f5874e903f 0x12942a8861a9043))) (q (q (w 0x209630b86509047 0x69c413c5510b11 0x5f60be81b09053 0x15aa415c63f0c79) (w 0x5a40a6482d8a9e 0x153c2f183fe905f 0x20ce0e2814c9063 0x161a41ac0810361)) (q (w 0x153e2b581a70a9e 0x15e241bc5a30499 0x20ca2a4c13f0a92 0x137441745798392) (w 0x20be28185050856 0x20ce40a83eb0e39 0x20e60d3857f0bb5 0x1c7241dc34f06f5)))) (q (q (q (w 0x20f607880ed01d2 0x20fe07680750231 0x2106120824506fd 0x8da421c0810231) (w 0x20042014845839a 0x212632585ba908f 0x18fc2e7484b8bb6 0x213e13882fa909b)) (q (w 0x14c43c681cd0dfd 0x201c2b448518a66 0x1d9a42ac2e910a7 0x20a42bc5350a62) (w 0x216617d82f5007e 0x216e35b822f0dcd 0x216c118822d0d71 0x1bb41fa86b690b7))) (q (q (w 0x1b441f9875890bb 0x2186222843690bf 0x218e36883f50e95 0x3a432c6eb001d) (w 0x1c6c00748679082 0x1d7c1f786c890d3 0x1b3c20686ca90d7 0x21be206876090db)) (q (w 0x21c643683ef0eca 0x1d7205cc1f70171 0x1d32439c6c707de 0xdea43ac6a7019e) (w 0x119a43bc3950696 0x21e625784ad0522 0x21ee0fc84c503d1 0x1c3c36480cd0d55)))))) (q (q (q (q (q (w 0x15ac2f2865290fb 0x194e2b681148ad7 0x21fe213842b0a01 0x220614782950961) (w 0x1d322a6c54d0c29 0x126230ac6a7079a 0xcf2441c42905ae 0x17fa442c25504b2)) (q (w 0x221e31485ff8c96 0x222610c81730411 0x1872310c62f0c41 0x17fc31d488b8c96) (w 0x223e445860e911b 0x13ea2a9c5530c39 0x10a424b461d8c52 0x1cf41f8874c9123))) (q (q (w 0x14f631b853c9127 0x5d409f80010ade 0x133c368416f82de 0x225631f861e82eb) (w 0x12ba44bc88b0c51 0x18fc2f848998366 0x20ac308461f8c3e 0x2276266851a9137)) (q (w 0x164444fc63f0b01 0x228e11582369143 0x5040a188a583ae 0x1c5c0b986fe914f) (w 0xfac1f6873a9153 0xc8412f48939126 0x15462a885969157 0x14722cbc2190d49)))) (q (q (q (w 0x22b629283d30432 0x18ea20bc425082d 0x120428d48af8b1e 0xc5c0de84a49163) (w 0x16ea45ac5251167 0xfbc35f45bb8fa6 0xfd436147d387da 0xacc3e9c7d30e7a)) (q (w 0xfbc35e48b78fc6 0x1b3245cc00f102a 0xfbc35b48bb839a 0xfbc36548bd8de2) (w 0x185c30248bf8ec2 0x6c2460c5930c0b 0x6c2461c193032e 0x5cc23a48c582ca))) (q (q (w 0x232631f8600918f 0x232e40a83ed10d1 0x230610488c108e5 0x152c10985910411) (w 0x16462a882048a97 0x18023ecc7d90349 0xfb43844601913e 0xfac384489f8e0a)) (q (w 0x233607580e90e0e 0x1d42467c4810955 0x1d4a468c75f07d6 0x1712469c76107d6) (w 0x16d22e2c5a30c6e 0xa942d185b58c6e 0xc9420548d5849a 0x1f4040886491af))))) (q (q (q (q (w 0x236e241851e91b3 0xdec135839104bd 0x9ac1be48dd86fe 0xdf2470c39711bf) (w 0xd8c1b2840b05da 0x238e47088dd04be 0x17ca472c4830945 0x9c417e45f38c5e)) (q (w 0x23a61ed825e91cf 0x97a475c01d06fd 0xb543fa837b06d6 0x23be04082f891db) (w 0x119a478c26b05e9 0x23ce25584af02d6 0x23d61c8839704bd 0x97a47bc27306fd))) (q (q (w 0x120444c48f9874a 0x23ee1e081189133 0x230247ec3d911d1 0x133427f48c18a5a) (w 0x110c28248ff8886 0x12942f784369203 0x3e2481c5290a4a 0x20417e40f9863e)) (q (w 0x241619282f4863f 0x3a2c4c8230b11 0x14f42d146858d0a 0x97a29ec24d0002) (w 0x5cc46045a3865e 0x206640c813e9047 0x149424183cd0a3d 0x1d141f68760920f)))) (q (q (q (w 0x1bb41f686f09213 0x24362f286189217 0xff2159c2b305e9 0x86410447b18f62) (w 0x10fe21f8416921f 0x1592488c1df0af1 0x1ee427c49138c7e 0x139426787b98a5e)) (q (w 0x245e3dd83fc922b 0x14bc1d7884d0c99 0xfac29a83c71233 0xa6c150853c9237) (w 0x125e16c84968537 0xfea48ec1d70959 0x247e18382e71096 0x92490c48308e1))) (q (q (w 0x44200bc017051a 0x173a012c0db045e 0x110c25849139226 0xe8447c49238366) (w 0x168e19585a291f3 0xa7c492c0cf0765 0x12ac0cd8496924f 0x141c1a949298962)) (q (w 0x334088492b8a1a 0x9c41bf492d845e 0x24c61e383b2925f 0x24ce17d801910b1) (w 0x24d6021803d05f1 0xec449bc80b07f9 0x14bc2b581129273 0x178e48685e28ad7))))))) (q (q (q (q (q (q (w 0x24362238311093d 0x212e200884b05c9 0x56a49dc38d07f9 0x1934297493d82ca) (w 0x25061e98916927f 0x19324a1c3c7122d 0x18f6297863d0c7e 0x2dc064464d8a32)) (q (w 0x16b62d6824c816f 0x17d629788250be9 0x1ede32487b707f5 0x209624f85ef0865) (w 0x147a4a2c5510ca9 0x1eac24f4947915e 0x252e22289498f5e 0xbd24a6c2190d39))) (q (q (w 0x102a00dc2f90036 0x864103494f85fe 0x127c2f183fa92a3 0x2556192801a92a7) (w 0xdda4abc1d7046d 0xe6428149598702 0x25761cc840a92b7 0x1eba4afc12710b5)) (q (w 0x79442d49618f96 0x259640583fe92c7 0x102a4b3c3670a05 0x1ada4b4c2d905ae) (w 0x1f54297496b824e 0x102c09b83368fab 0x1e76222879c92db 0x14622d3c5a70499)))) (q (q (q (w 0x13bc4b7c49f1136 0x1f3422044f189e2 0x25c62ed83fe8f9b 0x25c24b9c0db0419) (w 0x14bc324c6490c96 0x11924bac3c70c97 0x25e6282897782d2 0x14ba2d5c5ab0499)) (q (w 0x9841bf497b87e6 0x25fe31684f492fb 0x14ba4c0c39906f5 0x76432f47b78f6e) (w 0x17162e2824c9307 0x14ba2eac5e50ba9 0x258437d4945928a 0xdea4b0c6f709ce))) (q (q (w 0x251410349858722 0xf1c324897a928b 0x25ee10982368c93 0x13d2487c16d121d) (w 0x9c41bb49878886 0x17c09b865e9313 0x173c31f85650226 0x18fe02f81128b9f)) (q (w 0x16fc4c5c26105d1 0x14bc328861706fa 0x215408945bf80be 0x17c32f461780be) (w 0x105e123841690ab 0x10fa055c0ab0171 0x10ac27040b98482 0xd4e1228352887f))))) (q (q (q (q (w 0x1faa15cc2430571 0x90413b44e1884e 0x10ae21584e284ef 0x1f3a15dc2430575) (w 0x109c23244e38486 0x11a6213846888cb 0x125224cc4290931 0x109c23344958852)) (q (w 0x1f3e03b88d888cf 0x5ea3f5c2451255 0x14dc3d7417b8276 0x115620f84548f5f) (w 0xaa211cc23904d1 0x8ec15342698476 0xa9611d82a4854f 0x1362154c41f08ad))) (q (q (w 0x108424644578846 0xd1611e8344891b 0x10420bcc13b02f1 0x4f42074411827a) (w 0x4f609e8412881f 0x24c2012c3f30049 0x14ec3ef441387d6 0x6ee29b81ba89b3)) (q (w 0x1f023efc2410ff5 0x210447647c18a6e 0x236629d891e8ff7 0x23723f3c85b0fcd) (w 0x4ec0b748dd9082 0xa6e11d829a82df 0x250a425c3ed1095 0x14ec4a948ed87d6)))) (q (q (q (w 0x24ae1f58938923f 0x238a30bc3f50c2d 0xfbc32448e39082 0x15162a280008c93) (w 0x22a3c5470001 0x1504000453f8a7e 0x62a180008a83 0x4fa2a1c56f027d)) (q (w 0x15cc09f456f8ae2 0x15ce2ba813e8ae3 0x7ca09fc577027d 0x167411941f38b1a) (w 0x15d62d2824c8467 0xa12126c5a90499 0x195429742858b66 0x14be328852e8aef))) (q (q (w 0x157a142c62f0509 0x16842ad455f8bca 0x15862d085608ab7 0x17a20f9c5a103e5) (w 0x18dc2bd458d8c6e 0x14fe31c853e8af7 0x15d22b7c6390add 0x189c2a045758c72)) (q (w 0x15c631385708a83 0x22cec6270b4d 0x18342b940018c1a 0x936306824c8ae7) (w 0x15122d0c5d90b91 0x17642d545458bb2 0x151e2cf85468b4b 0x103a208c23f0821)))))) (q (q (q (q (q (w 0x8fc09e440f847e 0x8fe20e8410827b 0x4f2207c41d081d 0x109420c413d883a) (w 0x10660b484e08823 0x53220ec247001d 0x1af400744e18e4a 0x169e394800e8b3f)) (q (w 0x3a2d4c731001d 0x1ce400745ab8d42 0x1726396800e8b67 0x23622ecc22d1111) (w 0x14d447645e587da 0x183629a86488bd3 0xbd2278c53709e1 0x120c24f462784c2))) (q (q (w 0x16f642685bc8c5f 0x66c0a084670961 0x18e647986379122 0x97a324c0d312a1) (w 0x194637586f5130a 0x1a7232ac50b12bd 0xd2432846a18262 0x194637586f504be)) (q (w 0x24fc40786490d41 0x1ca61f9896a8e4b 0x1bbc28586e70e4a 0x1bfc37b84e70caa) (w 0xb64257472592b6 0x14c44ad86fe8e5b 0x9fc40c47258e4a 0x25841f886ec9113)))) (q (q (q (w 0x258246cc32b0632 0x23b61c086ef0e52 0x1136225844d1031 0x146427a82170796) (w 0x1ed441586290a36 0x120439484e7127e 0x257c46c88ed11e6 0x142c21586e703d6)) (q (w 0x1bd437f837b0702 0x1bdc36986e90de6 0x1bbc32882bd04b2 0x19221e5c725099a) (w 0x1474323842b8aa2 0x130c4c083ca91b3 0x1f5425143cb8e4a 0x80e101847491db))) (q (q (w 0x1482498c5310dfd 0x20ac10483b308de 0xdea290c80f109a 0x1bec195895d080e) (w 0x130c32889310a66 0x1bea1e5c7250796 0x24e619587258a66 0x44a1e5c5090795)) (q (w 0x33c175885390a6 0x4c432f869d00be 0x44c35b4943826e 0x254e01f82ba92a3) (w 0x22424c2c2fb05ea 0x263625584b10336 0x1bec49086050a5d 0xd941bd498f8df2))))) (q (q (q (q (w 0x204c1d9499186d6 0x8641e680d30a3e 0x26561a489889327 0xbfc198885505cd) (w 0x265e1e6892690ab 0x1adc06785cf124d 0xf9434e83c5024e 0x8fc2a385ec8b9f)) (q (w 0x266e44d851a9333 0x206c376499d8946 0xb9a4cfc299053e 0x36c02f830b10a6) (w 0xa7c4c986a090a7 0xc6437d86ed0906 0x141c37c86510656 0x1be2350c50b0dce))) (q (q (w 0x1a841e58507133e 0x26862a882068d43 0xf3410c83b30bae 0x4c435b869d01b6) (w 0x1b9c32a86a1024e 0x116449446558a16 0x23b624188ec8d43 0x19544d1c5090ddd)) (q (w 0x26961a8837e8cab 0xc6413882fb0f9e 0xfc41f986ed0d6e 0x9d41bf49a78dde) (w 0x195428489a69353 0x1bfa32ac3cb0ca2 0x14cc37d85310d42 0x24e41e585070dea)))) (q (q (q (w 0x1bfa4d3c6550ca2 0x102c4d5c5310732 0x19543288939134e 0x1f6c41681108cab) (w 0x269e44d849e9273 0xba24d6c82b0a39 0xa6a02dc05b04ce 0xec41d9829b8686)) (q (w 0x20ac2f849af87e2 0x204e40983b09363 0x14724d9c5d50c31 0x26d610c80d31026) (w 0x26de37c850f0dcd 0x197a4d6c9ad127d 0x26da4dcc1370616 0x147428c82190906))) (q (q (w 0x1bd44c8825e936f 0x203c32449918dd6 0x16ec17249bb927e 0x114440c49bd893e) (w 0x11440c48818937f 0x128c28d87f1089e 0x2706307863b093e 0x17ea4e1c019001d)) (q (w 0x221c49045fb8b4a 0x221e267840d0f5e 0x21524e2c34706f5 0x1bba4e3c7db0b82) (w 0x16f442a47298e52 0x143c37c829f132e 0x1adc2df85bd92be 0x49c32f83370d3a)))))))) (q (q (q (q (q (q (q (w 0xbfc27281370262 0x1bf44c886ff0816 0x26da2dfc6ed0caa 0x33c26783cd1026) (w 0x4c4093869d0d6e 0xcfc2df88d70df6 0x195437e86ff06f6 0x33431f45bf9322)) (q (w 0x49c32f869d0d6e 0x1f5c409c1370262 0x13944e4c57710ab 0x4c44a6851a9397) (w 0x1bec24187b50c76 0x133c4e586ed11ae 0x144437c86e712be 0x26442df86ef0a1a))) (q (q (w 0x195437e86ff09ca 0x25361e689b48b7f 0x26d624584891031 0x272e07780eb10c9) (w 0x1bd412f83910b7d 0x273639485bf8dd6 0x120c222840d1049 0x235c4c486fb0dee)) (q (w 0xddc130812710ba 0x139420582ff068e 0x273428686f90722 0x195437e86ff0b7e) (w 0x264437586f504be 0x273626685028b7f 0x23623eac7d5093d 0x1bda46cc3cd096e)))) (q (q (q (w 0x16f435b49cf89d2 0x16f609881270d3a 0xcda4e8c33f06f5 0xcde37681370b7a) (w 0x1bd412f83a112d9 0x16f62df89910dd6 0x102c19b89c90dd9 0x1bac37a825f0742)) (q (w 0x14124b6c5bf1322 0x13a44b649c988b2 0x143c37389c90dee 0xe842de86550dfa) (w 0x16fc37586f504be 0x25ae4e3896a92db 0x25ac27489c90ded 0x16f44b686f9053e))) (q (q (w 0xcdc37686550dfa 0x1bd412f83a10816 0xcde2df89910dd6 0xf3422184cd12dd) (w 0x4c434e85050a06 0x25ae28786f90906 0x25324b6c2ff12be 0x8644dd88d9139a)) (q (w 0xe844a6c1310d3a 0x271c4b586e6938f 0xe8437d896d05fe 0x195437e833711ae) (w 0x97c1d089910816 0xcde2df86eb0dea 0x14143ed8459139d 0x1bb42de8813105a))))) (q (q (q (q (w 0x1bd412f83a112be 0x195437e85bf0dd6 0xcdc37785110dce 0x25ae4cd849e8b7b) (w 0x140c10c8443099a 0x120c098869d0a0a 0x1b9c2de88d70df6 0x1bbc28685110df2)) (q (w 0x264420582ff066e 0x1bd412f85bf0742 0x271437743378dd6 0x97c1d086ed07e2) (w 0x20922dec6eb0dea 0x1bdc130840d1202 0x120c1a3898906ee 0xbfc294850d0df2))) (q (q (w 0xe8446b86fb0816 0x16fc19b85bd0e52 0x1bac37a825f1322 0xec219bc6550dfa) (w 0xd4a2dec0cf079a 0x9641bd85bf8162 0x3ea394c655066e 0x110c255496d815a)) (q (w 0x17443d484f51323 0x92c1a245d1875e 0x151c2d885cb0472 0xecc009802d0152) (w 0x17422e5c793075e 0x5322e8c299059a 0x17141a247938dea 0x246614f89188b8b)))) (q (q (q (w 0x1eda4e3c0130471 0x58c22a47b7860e 0x11563dc84f502c7 0xbfc1848983095d) (w 0x260e27287da8f73 0x1144252815f09ed 0x274e2418518939f 0xe3434e812b0cfd)) (q (w 0x27561ff84010792 0x1bfc1838983100a 0x14740c6848c93af 0x444d7418d8a32) (w 0x1adc06789390226 0x197c09481210d3a 0x1b4c37983ff0612 0x4a6304848c8243))) (q (q (w 0x1236136845b0881 0xe0c1c681210cfd 0x175441684e50712 0x48637f8983100a) (w 0x13d428c8443119d 0x193c3d484cf0c13 0xbfc272893f1056 0x4844c1880507f6)) (q (w 0x4864eb86fb0dfe 0x24e6065833f0761 0x4824ebc40f0979 0x4b432f4121878e) (w 0x141c37c49d98612 0x1bec183864a93b7 0x277e24189da93bb 0x1bf437f89dd09e2)))))) (q (q (q (q (q (w 0x13c637d83070242 0x24624eec5c70689 0x2a41a249e193a2 0x12bc14884ac93c7) (w 0x276e4f089da93cb 0x278609086fd0702 0x8fc1a285a10bd5 0x104c1d784710152)) (q (w 0x146431d85cd0bfe 0x141c37c829f0b43 0xeba4f3c6fd0902 0xb924f1c41313c6) (w 0x1ee44e3c2e7138e 0x278c2e9880713d3 0x15d412685af0b8e 0x1ba437985a1090a))) (q (q (w 0x279c28386f9053e 0xe244f084e709de 0x1bfc09086fd0706 0x172c2f244ef89e2) (w 0x173428386f9053e 0xfec27385db1092 0x1b4c37483070f6e 0x13bc09086fd0dfe)) (q (w 0x16860ec84b089e3 0x14622e5c5070df9 0x245a2e9c48106b2 0x2a44cc45e589de) (w 0xebc238802d0026 0x17fc17282e70766 0xfec2ed88490b9a 0x20141fe47b7853e)))) (q (q (q (w 0x174c4ccc645100f 0xecc1d780a90b8a 0x171649b86e90de6 0x116e129845b1319) (w 0x1edc18183010b89 0x13bc36986e90902 0x139c28386f9053e 0x48437e85e50dfe)) (q (w 0xd1412589c68b8b 0x429f85c70b5e 0xebc01680130152 0x173417282e70766) (w 0x61fd85db1092 0x1be414f85c50f72 0x1bec2f284e70a0e 0x1b4c37484ef09e2))) (q (q (w 0xf1c09086fd0dfe 0xb613084408027 0x1152054c5090df9 0x15d42fc864f0f52) (w 0x48418184008243 0x58c27c424b899e 0x15d42fc816389ea 0x16942f589d6868b)) (q (w 0x133c27a844f08ab 0x13be32787a90c42 0x27040f68189043d 0x13c626789150a36) (w 0x92a29fc0e710c9 0x1f6c40286e90de6 0x1bfc054842d0936 0xf3c1e880130dde))))) (q (q (q (q (w 0xf4c4ec869c8497 0xb9401782688b8b 0x12f4218840d05d2 0x112c2ce85b70b8a) (w 0x1ba437984cf09ea 0x170432787a90c42 0x9a61e783d10fb6 0x1bcc18183070242)) (q (w 0x133c1e783d10dd2 0x92c13486f68243 0x1bbc28486fd0dfe 0x13c4251424b8026) (w 0x13bc2ce84830b32 0x92c37d87af089e 0x1bf426784f50242 0xf4c1e883cf0a12))) (q (q (w 0x1bfc36986e90de6 0x1ea43da80130dde 0x153449f882b0c9e 0x139405441218a5e) (w 0x1bbc37f81210153 0xd3c43241218026 0xf4c095869c8497 0x1bfc090838d0cfe)) (q (w 0xb2416084708243 0x926124816284d3 0x1472160c121122d 0x2a416042c99332) (w 0x2a600986ef0dfe 0x12f2160c38106f5 0x182c207818d0aa6 0xdf2181c5a50bd6)))) (q (q (q (w 0xaf412f840f84da 0x11ac16083470606 0x1ba437986f50dd6 0x1bbc1c183890702) (w 0xc0e21684cf0936 0x16bc25e846d13d1 0x146424084850aea 0x1f6c310882b0b82)) (q (w 0xc0c37c864f127e 0xe2437486f3085a 0xc0e37e84cf0706 0x6362d2860b0319) (w 0x11ac0c6830107fd 0xe0c1c486e90de6 0x12f2180c4cf0936 0xc0437c846d881a))) (q (q (w 0x1f6c310882b100a 0xc0c37b864f127e 0xdea180c6fd099e 0x4841808303869a) (w 0x2a400986ef0702 0x9841be43018dfe 0x1bba278c43309df 0x15d600985538a1a)) (q (w 0x1be42ccc4cf13a5 0x24fc41586fd0aea 0x1bfc09083010df6 0x48600986ef0a12) (w 0x48427283030df9 0x4c37780a90702 0x7e43c940138dfe 0x48605580c88153))))))) (q (q (q (q (q (q (w 0xdf2180c9910865 0x9bc12f430384ea 0x15d61c0837c84df 0xeca016c4430059) (w 0xcac19b42038406 0xf6c2d7c40b065e 0x12fa2e2c3370e52 0x144437345c7867e)) (q (w 0x174e3ed882d1026 0x1bc437f86fd09ca 0x1ea430445e58026 0x18fc2b285671056) (w 0x179437783cd019e 0x49c32f869d0d6e 0x133c27281370262 0xcdc19586ff0dfa))) (q (q (w 0x4c37885c50702 0x4c42e983e68acf 0x94c12a83970b5e 0x139400986f10ace) (w 0x26da2b3c6ff0dfa 0x1bbc098869d079a 0x24fc41584cf0bca 0x1bfc27285670df6)) (q (w 0x159e00986f10dfa 0xcfc2b2884d0b79 0xa1c06783770c7e 0xe5c284840b0dde) (w 0x14241f342878caa 0x1a7435b865f050e 0x9540988127026e 0x1bc42b3865504a6)))) (q (q (q (w 0x27441d840138026 0x159e1e983fe850f 0xf861f083df04bd 0xaa22e2c4cd0a01) (w 0x145423845d38bf6 0x14141ba83c28bcb 0x12ac4c682d10bf3 0x17ee20884590882)) (q (w 0x27c043803f0bf1 0x744e585fb0232 0x4c16f84590882 0x147a2fcc6eb0822) (w 0x8641ff85fb9002 0x47434e460987a6 0xc1c24186090c17 0x1be437885f90df6))) (q (q (w 0x1a722fcc5110dce 0x49432f47298236 0x182a3dcc3090f6f 0x20143dc83ff07a6) (w 0x17e437b84e90fb6 0x1adc37886ef0dfa 0x1a8437d45f98aa6 0x1bd417f83070c17)) (q (w 0x18241f0869c9003 0xa8c154817904f2 0x248423985fd0afa 0x134c25a85490ae2) (w 0x146428f81610312 0x1bac241849f0946 0x17fc36986f30dea 0x20ac2f0854d0bb6))))) (q (q (q (q (w 0x5e61e283ff0bba 0x9e635083b70ff5 0x192c13c81790df5 0x13ac37a842d1002) (w 0x9e61e286f90026 0x1f6c40287b907fd 0x1adc13c86f709d2 0x1bf42a985f9078a)) (q (w 0x262a13cc6ef0de2 0xa8e08c837d00b2 0x97a154c36309c5 0x97a2fcc39b0726) (w 0x10fa1d3c3a70746 0xb543cc46a183f2 0x1184282479986d6 0x117e22f85048f73))) (q (q (w 0x127a49bc43f0a05 0x1ed4307898b9202 0x92e12583769323 0x17c04c80c10229) (w 0x4b433f81b30cbe 0x146c109812b046e 0x1f5c0098503099a 0x1844415861b0ab6)) (q (w 0xa0c0b085d28183 0x1a74060849f0946 0x10041e983cf07a2 0x13ac37486f307fe) (w 0x3060098307085a 0xa0e282843d06f9 0x3042f0854d1315 0x4c4e486fb060e)))) (q (q (q (w 0x4c4e486fb0906 0x14fe072853e8183 0x2a60e880a90a01 0x11642fc81530fe6) (w 0x1bac06080130dea 0x14fc1e145d38df2 0xdd413a884b0532 0x110c34e844104c2)) (q (w 0x1534373849f0c12 0x120c20085e10a22 0xe042e986fb060e 0x1be437584110182) (w 0x141422184f08183 0x17cc206801304eb 0x30437b84e90c9e 0x14fe37c86fd0de2))) (q (q (w 0x10e417085e50979 0x176c2068401122e 0x193c31085f30f6a 0xe04274893f1192) (w 0x1bf406086f70a7e 0x1be413c86f10dde 0x120c4c840c18aa6 0x20044e486fb02f2)) (q (w 0x1bf400984eb085a 0xcfc26042798df2 0x193c310837b0a7f 0x9e437b84e9081a) (w 0x182a13cc6f90dfa 0xfec2ed87b502f2 0x4c275842d1002 0x1e641c083c50df2)))))) (q (q (q (q (q (w 0x245a0bcc6eb0dea 0x5e42e9c6f709d2 0xf1437e82790702 0x1bc437785530182) (w 0x118424f86fa8183 0xa4428241798886 0x127c42a861a84f3 0x144437385050886)) (q (w 0xbfc2a986f90906 0x4c2d7840b0df6 0x5e22d7c6ef0182 0x1ee437d89b90906) (w 0x1ed430786f90a0a 0x117c37b86fd09d2 0x1bbc2d783db066e 0x1bbc28680130182))) (q (q (w 0x193c31084ba82f3 0x5e41cc80128b5f 0x24e415140c18182 0x23fc24f417986f6) (w 0x20ac2f0854d0a32 0x137c28142a38bba 0x182e0fd843e8bcb 0x25c442485cd02f1)) (q (w 0x5e606083c70d6e 0x176c400c5cd050d 0xc1c0bc80db07fe 0xf1c00989c90df6) (w 0x143c37386f10182 0xc2408d865e82f3 0x26ec34e86b712ea 0x30437b86fd09d2)))) (q (q (q (w 0x46c06d82868237 0x1bdc27487db0baa 0xf1c28786e702f2 0x46e37886fd0182) (w 0x5e612a8259066d 0x1bf4287894d0dcd 0x46e08d80130182 0xa1e2328143087d)) (q (w 0xc1c24184b912dd 0x246414f86fb131e 0x1be437e80c1078e 0xc4242853c9097) (w 0x11dc238826704c6 0x116437b840d0866 0x17cc46484131096 0x24fc1a083430baa))) (q (q (w 0x1bcc48c87db0c9e 0x1bf400986d30dd2 0x3041e386f9053e 0x17fc49040318886) (w 0x25bc30784b50827 0x1bec1838483093e 0xc427486f708b2 0xa7c37e80130886)) (q (w 0xc606083c70df2 0x12d632282ff1061 0x1bc401885050025 0xbfc4de40318236) (w 0x173c1be895d04c2 0x110c22c86fb0906 0xa7c22f8505066e 0x4c060811b0df2))))) (q (q (q (q (w 0x17cc13a40318062 0x1bdc274840d0c9e 0x46c37c86fd0062 0xd0414d40318026) (w 0xc41c085e88237 0x10f41bf42758182 0x117e1d585bf0537 0xc400983930182)) (q (w 0x98419f837e8b9f 0x1734172884b875e 0xf1c1fd85db1092 0x1bec2d0865e90ab) (w 0x168617f83070612 0xa1242ac38110a9 0x15c400f826508a6 0x5ec2be85410b3a))) (q (q (w 0x1474106848b042a 0xd041a183ad0a32 0x1b4c37486f3096e 0x1ada00fc2a1053e) (w 0x99634e8215823a 0x7c1d880d301b6 0x1bac37a85f9057a 0x4c37e839f0cfe)) (q (w 0x17342f385510bbe 0xfec2ee882b0bb6 0xc41c080c1078e 0x12b448e80a8803f) (w 0x1b9c00f86fb091e 0x215414f86f90a1e 0x1bd42fc85cf0b42 0xc400982750dd6)))) (q (q (q (w 0x2014200401f8182 0x9d624f80a98c32 0xa161fe880b0765 0x1bc200fc01f0de1) (w 0xc41c083ad8bd2 0x7c37b86fd09d2 0xff4378401f8182 0x193a060c7b50bb6)) (q (w 0xe6400f44538c42 0x141c00fc0130062 0x12bc0e9865e8063 0x247a0e9c2ff0612) (w 0x15f618384b78906 0x176c424897d05c9 0x1e4c24981d307f6 0x74e1c084cb03c2))) (q (q (w 0x7c37a86eb0bf2 0x15f437d8463053e 0x1be41c083c70886 0x168400042e58026) (w 0x7c25986d30dd2 0x10bc20985da8003 0x104e183857d07f6 0x7c3f981d703a5)) (q (w 0x4c37586f50bf2 0x420986fb078e 0x1be414f8381078e 0x6378803105ca) (w 0xc61bd84c30a05 0xffa0e9c013003e 0x40e942e58bc6 0xeb4000c01f1346))))))))) (q (q (q (q (q (q (q (q (w 0xc1c31741d38702 0x7c0e989a2875b 0x146417f88ce83a7 0xf1c2ed863b07f6) (w 0x74c4ed801e8827 0x268c00086f1078e 0x214c32f4001803e 0xa7c08f812f0d6e)) (q (w 0x102c37386f907ce 0x1954129850b0a0e 0xa441d281790756 0x4c00f80010caa) (w 0x8da08fc01f1346 0xe94282412f8446 0x4c00f80010caa 0x43c1d8411f823e))) (q (q (w 0x10be3dc86fa83a7 0x7c32a83a5023e 0x150a000c0130002 0x7e09e80138b1a) (w 0x13a437b839308bd 0xa64313411f8dfa 0xe0408f85e8827b 0x34c39486b6823f)) (q (w 0xa6417a43a581b6 0x47e08f855288bf 0x56449780b110c9 0x13a437b82710fda) (w 0x1bb437786fd0bd2 0x12dc37d457d8002 0x17e42be82ff0636 0x437686f50dd6)))) (q (q (q (w 0x47c37c84430702 0x1bec17f84b68afb 0x13a437b84591036 0x1bac2fc82ab122e) (w 0xe0400086ed0dea 0xe0406044b78886 0x1be425b857c8183 0x47e37e86f1023e)) (q (w 0x1bdc25bc4e90bd1 0x17e415683811036 0x9922bec6eb0dea 0x1b9c02c86490fc2) (w 0x1bdc138850f05fa 0x1f5c2a887b509d2 0xbfc1fd85e70bb6 0x1bac2fc82ad0afa))) (q (q (w 0x437683810dea 0x15f6247825e84cb 0x9962a982650df9 0x174c2c6c2710881) (w 0x10441c080010dda 0x99637e86eb04ca 0x99201ac03511a9 0x254208fc6f1023e)) (q (w 0xdf2132c0590f9e 0x168637b859d84e2 0x174e37e85cf89d2 0x98437b840d0865) (w 0x1ca617a881b0c5f 0xcfc4c4862f06ed 0x18be39482991236 0xbe402c87e10429))))) (q (q (q (q (w 0x246a3f6c0010dda 0x1a743f6829913a2 0x20b428786e71376 0x214e37c87db1017) (w 0x110c00086ed0c5e 0x18be37e864f0be6 0x17960e885e50f25 0x214a42ac27306f9)) (q (w 0x120425586fb0906 0x13343da863b0a32 0x192a27fc62f09fe 0x1bb42e984ff05fe) (w 0x13fe378811f0002 0x174e41b85b5054d 0x56a317c9cd0a31 0x1bb2429c46308b2))) (q (q (w 0x154a2e7c0010b9e 0x6cc11b455389fe 0x18ba46ac213119f 0x141422c86fb0906) (w 0x1be42e787b50c76 0x154e08f86fd0aa6 0x10cc15a82610495 0x240442a840d0e52)) (q (w 0xffc17f86fd0df2 0x1ed432785db0be6 0x173c00086ed0a1a 0xffa125c6fd0dde) (w 0x92c37b45cf862e 0x47c37884ff0aa6 0x92e2f184a2823f 0x47c37f84e50181)))) (q (q (q (w 0x4376859d0dfa 0x13fe26789608183 0x260a2a9c6fd0702 0x18be37e84e51016) (w 0x201431782ff13a9 0x3042a986fd1306 0x1bbc08f86ff0de2 0x1ea44c384128aa7)) (q (w 0xffa209c64f0f6a 0x63628c818d058a 0x201441583890706 0x1bcc4c1893f0826) (w 0x126c23584e50dd2 0x1bbc37e86ff099e 0x143408f86f10aa6 0x104e058837e858b))) (q (q (w 0xaac12f8347125d 0x1bac2ce881b052a 0x139448b45538dea 0x202e267851c8c5f) (w 0x1bfa316c62d07f9 0x13cc278462f8c5e 0xe04160833f0976 0x18842f9840d0c5e)) (q (w 0x1bfc27286f70c9e 0xb1406086f90dfa 0x141c060c11f0de2 0x110c0d984a0823f) (w 0x120c162c501046e 0x17842a686ff0426 0x20ac28c84cd0a3e 0x13c637c84830bba)))))) (q (q (q (q (q (w 0x864310c12d0d39 0x115a317c50b0dce 0xff222bc5a50c4a 0x1bec378811f09e2) (w 0x247c17f899e89e3 0x146428f84ed0406 0x17342ff87b51056 0xff424185db0bba)) (q (w 0x139c2f446258df6 0x1bbc37c86250dee 0x142c28485070dce 0x13c627880c10de2) (w 0xc5c28f862f0cbd 0x120c2ee82a31056 0x18ea151c5070df2 0x18bc1d2851f1002))) (q (q (w 0x1b9c1ff83170cbe 0x120c28486ef0a16 0x1bec15185070df2 0x115a151c6ff0702) (w 0xdea0f8c1f106ba 0x7c428c435d86a2 0xa8c37841f18a3e 0x1682151c4f10182)) (q (w 0x167437643a589ce 0x197a22bc3810002 0x183c24f83170266 0x47c37c84830f6a) (w 0xe041c6867f074a 0x1bdc22280010dda 0x1bec37884f108ae 0xb44255411f8546)))) (q (q (q (w 0xc6c22c881b0547 0x1dc3f086b6874b 0x115e15782f900b2 0xdfc13981e710c9) (w 0xdd422f83ae89e3 0x1bbc22b84f1067e 0x1bac37a85f90a12 0x1f5c2e6850b0dce)) (q (w 0xc6c1fe85e70bb6 0x1bb437a86eb0bf2 0x47c06086f10002 0x117e15682f488af) (w 0x140a278c31b1155 0x11844c645a189b6 0x1f82312c25f0642 0x16403b86b70f62))) (q (q (w 0xabc28482f90dde 0x189418d885510ca 0x142c37385070b42 0x1bc437a86eb06ba) (w 0x1bb4060811f08ae 0xc8447844578002 0x20060eb87928c5f 0x9fc0f8846f0419)) (q (w 0x20ac2ed83b307fe 0x15942b1880f109a 0x1dc35b80db0fc2 0x142417c86ef00b2) (w 0x1b9c31282af057a 0xd7428585a110ca 0x12cc37486f30dea 0x1bfc28386f90dd6))))) (q (q (q (q (w 0x4376838110aa 0xc6c2d0862483e3 0x1bd4375850703e2 0xe0437f80010dda) (w 0x1bfc06086f108ae 0x6443241f1823e 0x1f443f7892f06a2 0x96437a86eb04e2)) (q (w 0x1bdc273891686a3 0x1bb408f86f106a2 0x3041c081f10002 0x206c4a982fa86a3) (w 0x139c3da435d84e2 0xd742d0c6f708af 0x141c1a883fd0bb6 0x1bb406086f10a12))) (q (q (w 0xd461c081f10002 0x4376892f0b41 0xfec12f85db0692 0xd4417f831b0642) (w 0x30437886f50dd6 0x7c400086ed023e 0xa643f643518702 0x147c10c82030d3a)) (q (w 0xffc17f88f30902 0x232442684eb0dea 0x139c2bb87d7127e 0x9ac4c242038dee) (w 0x80c17f82530b43 0x1ed42ed863b07fe 0x141c37386ef0df2 0x1bdc273850b0a12)))) (q (q (q (w 0x80e00086ed0b3a 0x263231bc2d10c6d 0x18dc47942a38546 0x2614145898c8c6f) (w 0xc8412985090a0e 0x1bc41a882028643 0x3060f8811f0182 0x9d208fc31b0c49)) (q (w 0x1634221855305fe 0x11cc486803483e3 0x14bc4c788c90a9a 0x1bcc274840d127e) (w 0x1bec24180010dd2 0x15d40f840358df2 0x437686f104e2 0x11d4017811283e3))) (q (q (w 0x1bda017c17701ae 0x1bec241803503e2 0x143437c83d1079e 0x1bc406083c70dde) (w 0x35e22c858c806b 0x139427486ff0dee 0x10cc221898c83e3 0xbec17c82610556)) (q (w 0xdfc17983c28407 0x44c065853f04eb 0x1bdc206820300b2 0x176c20082ff01ae) (w 0x1ed444a85f30fae 0xf1449f864f0aee 0x104401a81f10df2 0x3041e386ef0a1a))))))) (q (q (q (q (q (q (w 0x1bb437e86eb0de2 0xa9423842038002 0x12042da840d005e 0xbfc2558837068a) (w 0x13d420084430502 0x23243d487d70bb6 0x24fc32785770f6a 0x80c37f84cf0936)) (q (w 0xf441e786e90de6 0x7c437c85110dce 0x1bbc2868411006a 0x1bac37880c1078e) (w 0xbe00086ed0dfa 0x14143ef84430e51 0xdf41a383bd04e6 0x35c32785f306f6))) (q (q (w 0x10440f886f90dea 0x1bb437e86eb0a1a 0x9c42ba42038002 0x103422984bc8503) (w 0x1bfc26782810dee 0x7c401783810406 0xd437c80010dda 0xf1c377850d0822)) (q (w 0x1bf437586f10182 0x3041e9869d042a 0xf1c37785090de2 0xd4a017c0c10de2) (w 0xe4c1a9403586c6 0x7c6057892e8183 0x80e22082950f99 0x113c10ac97f0801)))) (q (q (q (w 0x3ac35b42818622 0x16406582650226 0xd162f184a484cb 0x1bf21a8c31709b2) (w 0x4c401744538a16 0xbd415684108a7f 0x13fa2a9c2530f9a 0xe6413886ff11e6)) (q (w 0x1bb4017817901f2 0xe0437586f50002 0x2584138855289ff 0x1bb4017817901f2) (w 0x1bfc37586f50002 0x174419f892e8aa7 0xbd415682d10c6e 0x13fc240864c8aeb))) (q (q (w 0x139426785530aea 0xe641cb88f50dfe 0x1bb4017817901f2 0x12cc37586f50002) (w 0x14fc34e86ef079a 0x240437f44ff8702 0x143c37c85990e52 0x24fc37385f31056)) (q (w 0xf3437d89bb0c9e 0x1bdc274869d0dde 0x14fc1f382cf1036 0x5e407c84ff0816) (w 0x1bb401786eb0dea 0x26ec37345538002 0x206c37b84e90a1e 0x1bd4017817901f2))))) (q (q (q (q (w 0x15d600086ed0dd6 0x15d437c85f50e51 0x13a42a984ab0886 0x1bbc34e881b0dee) (w 0x14fc1f382cf12d2 0x5e407c84ff0816 0x437686eb0dea 0x203410444ff805e)) (q (w 0xf0c2b682648aa7 0x139417a82f906ea 0x23d437f83db0556 0xbc0bc80f90732) (w 0x1bac37a80010dda 0xed41bb426589fe 0x5e407c826b05ea 0x1bac37a80010dda))) (q (q (w 0x102c01783db066e 0x1bac37a817901f2 0x99401780010dda 0xe5c205426589fe) (w 0x1bb40bc80f907ce 0x14fc37586f50002 0x99437e865504a6 0x99437e8509005e)) (q (w 0xbe13583768003 0x1bc2132c1271265 0x26ac00043378a6a 0x203c48786e6876b) (w 0x1be42b2850f08fe 0x250c067829f0c7e 0x97c35b869d059e 0x179427781270262)))) (q (q (q (w 0x76432f83b50816 0x1bbc37a86eb095e 0xf2c20b84630dda 0x1bfc22c8461066e) (w 0x429986fb0a62 0x97c1b28980859f 0xb3c1da840b12d2 0xcdc37a86eb08c2)) (q (w 0x14c437f85330df6 0xe6428242cf8002 0x1bfc19b82cf0797 0x26ba167c0010a62) (w 0x15941338263109a 0xf34067863f0c2e 0x49c09886b70d3a 0x116437b86d30de6))) (q (q (w 0xd5417f86ed0dde 0x1bfc37a86eb0b46 0x1bf4198865f0a62 0xb3c197832b0ca2) (w 0x429986fb066e 0x1bfc1d0850484c7 0x168c13180010a62 0x1bac29986fb059e)) (q (w 0x98e00083370dea 0x822133c1d11001 0x14d400042cf8aa2 0xcdc1da86f0866f) (w 0x1e4c0fc85028743 0x140a1dac4af03a2 0xed44b483e706e2 0x235c29886ff08c6)))))) (q (q (q (q (q (w 0x1bec19283a10262 0x1bc400082630a66 0x14c437f8505066e 0x24ca131c0010742) (w 0xc6447c433784e2 0x13be4078206876b 0x86440980cd0aca 0x1a7437685110dce)) (q (w 0x98c09386b70262 0x13fe00085350de2 0xf6c12f8533085d 0x1bd4375840b07b2) (w 0x1c92217c5350de2 0x14d4378842f064a 0x98c1d084ff1262 0x5ec10540018002))) (q (q (w 0x150c1d9857b0542 0x1a7426981c101a6 0x49408e851d0cbe 0x1bf4373885b078e) (w 0x1434283850f0dde 0x129424f86f90316 0x17342a6882b075a 0x176c2f085dd0aa2)) (q (w 0x1bcc18384010bce 0x5ee00085270da6 0x17e4156881b12ed 0x20ac28f84830df2) (w 0x1bac1e383fd0bba 0x1bec00085270dea 0x18220c5c2950702 0x47432f869d062e)))) (q (q (q (w 0x1b9c42d8483024a 0x149c28685110df2 0x235425242638002 0x17842a6830702f6) (w 0x98c37783c707fa 0x18820bdc0010a4e 0xc5c28b865f136e 0x8dc0d984a50942)) (q (w 0xa9a150c5270426 0xecc08385b90092 0x1a740e080d30a92 0x134c092811d0cbe) (w 0x143c37e86e710b6 0x122425286f90a0e 0x147417f84830916 0x1bb4150818b0a3e))) (q (q (w 0x17342a6882b02f6 0x176c2f085dd0ac2 0x1bbc1e383fd0bce 0x149c36986f304c6) (w 0x110c1c086fb0002 0x474112885a82f7 0xf4c2fd83fc8317 0x5ee0bd86f08743)) (q (w 0x10be09782210f25 0x120c26785cb0df1 0x1774415851f0a3a 0x62c34e83d307fa) (w 0x11a40b582370426 0x1bec00085270dfe 0x5ec14a83810de2 0x11a6287885a82f7))))) (q (q (q (q (w 0x26da244c001023a 0x13fe2938501099a 0x140429fc36d087d 0x8ce2b782328a87) (w 0x4b40ed81470a85 0x13fc37d456f846e 0xff42ee882b0002 0x149c2b7869d07a6)) (q (w 0x13fa2b7c0010702 0x11a408e869d07a6 0x20ac25184830df2 0x13642f085dd0a9a) (w 0x15bc0ea865f062e 0x6cc1c086fb0a4e 0x136227fc001046e 0x1e4a125c3170496))) (q (q (w 0x92c32f81d5039e 0x137428386f90906 0x1bec29384ff0a02 0x411b81b30702) (w 0x147226ec17b0de2 0x140227fc82b0b8a 0x13fc2ee456f887e 0x62c34e83d307fa)) (q (w 0xe0410980010a4e 0xb261e982c889ff 0x4293818b0d3a 0x149c4ce45758426) (w 0x1bc427f84dc8af7 0x20ac4db417b82f6 0x1a741e983fd0bba 0x122600085270912)))) (q (q (q (w 0xe0424484cf0b95 0x135410e88188913 0x147c186831108a2 0x20ac25184a10a32) (w 0xff42f085dd0a9a 0x1a743c983d303d6 0x197c0ea812d039e 0x1b4c37486f30496)) (q (w 0xc360d980010a4e 0x122624184890df1 0xe043788237061a 0x122428f430d8dfe) (w 0xf4c1fe85dd1056 0xc34109818b0d3a 0xe0437880010a4e 0x87c28e418b8dfe))) (q (q (w 0x15cc4da859b079e 0x1ea427c89cf03fa 0x17742ef854d1056 0xc5c26c822f0bc2) (w 0x47432f867f0d6e 0x1bcc07e812d0256 0xa0424586d30dd2 0x4293852b099e)) (q (w 0x15242f689d6843f 0x1ebc140c21b08a2 0x20ac3d4851d09ea 0x176c2ee85df1116) (w 0x87c34e83d307fa 0x149c36986f3099e 0x122c24180010a56 0x5ec0c586fa843f)))))))) (q (q (q (q (q (q (q (w 0x135c26a89b482f7 0x15e16980568317 0x13d43d7821d0501 0x149c267851d0b32) (w 0x20ac2ed888b0a56 0xa062ef87a90bba 0xf44227848308a9 0x13d43d7851b079e)) (q (w 0x14ac29384cf0a3a 0x177441585db1116 0x1462169c5df0f52 0x429384cf043e) (w 0x11440ff84fa843f 0x1472186c52b0a4e 0x110c26682a18542 0x17842a685050a06))) (q (q (w 0x149c1fe85dd1056 0x87c229444f8002 0x20ac42d844f0dfe 0x429383fd0bba) (w 0x1bfc10f85ca88a7 0x92c24186f9089e 0x6cc22981250cbe 0x177441586fb046e)) (q (w 0x5ec000852707fa 0x34c1d8444f8de2 0x87c4ef86fc88a7 0x147c26685030dfe) (w 0x20ac22782130aea 0x429383fd0bba 0x87e378817b0df6 0x17742a6882b0541)))) (q (q (q (w 0x1e4a150c5270bc2 0xc5c32f81cf03ba 0x5ac26682a107fe 0x216c28285030886) (w 0x1292150c0010a4e 0x1784282854d0886 0x49432f831707fe 0x6cc00085270542)) (q (w 0x26d410d851c8543 0x1294251845109e6 0x17842ee854d1056 0x1a7432f831707fe) (w 0xe3433f812b0266 0xa8437f83830712 0x1ba437982370366 0xa8600085270da6))) (q (q (w 0x113e29389cd0a39 0x10bc22ac1690a09 0xc5c32f812510b6 0x113c322880507fe) (w 0x8d410980010a4e 0x62c28f444f8542 0x5742ee882b0a3a 0x216c18b842f07fe)) (q (w 0x19fc09981230cbe 0x113c37f8389071a 0x87c1508213046a 0x149c36986e90de6) (w 0x1bc40bd86fb0002 0xf1c13186ee82f7 0x5ee37886fb02f6 0xbf20c5c2190a3d))))) (q (q (q (q (w 0x87e47b8273077e 0x9cc1be83630fa1 0x3642a2426391ee 0xf8c12f40d581aa) (w 0x1ed2150c40b07ca 0xf2449543e389d2 0x10be0e381b087cb 0x13d2227c36b11d1)) (q (w 0xb3415d44898f52 0x13ec3df843689bb 0x13fe06985d889e7 0x44a2b9c1b311c9) (w 0x23da2bac0cf07e6 0xbf401e88b90782 0x1f8c3e981f104e2 0x1f34443886a83e3))) (q (q (w 0xddc1c085f90da2 0x1b343e9829905da 0x22fc439825f068e 0x143428484110d9e) (w 0x21aa2cdc6bd0fc6 0x1b440ba81f11296 0xe043cc85f90786 0x1af43f188730a4a)) (q (w 0x141436845b585fe 0x21c44128443088a 0xddc4c4826110d6 0x1b3c241859b0b6a) (w 0xd1c2868509117e 0xc8c194825f0d9a 0x14a429282ff063a 0x1af43f187d310e6)))) (q (q (q (w 0x1f041fc8824863b 0x14a4292840d02ea 0x1b3a191c6d1088a 0x189c24183230a12) (w 0xdec2fc850d117e 0x1f4c40d886b0d86 0x1f8c35e86cd063a 0x86434d43f990e6)) (q (w 0x22e446080e50b37 0x1ae4438848302e6 0x22fc065801b126a 0x14341e185110a12) (w 0x1f4c40d886b0fc6 0x236c44684728b6b 0x21c410c848302e6 0x143428486b9117e))) (q (q (w 0x16e63f185250a22 0x236a2e5c2191045 0x174610c85d9115e 0xf141f085b90d35) (w 0xfe43d388bd0b6a 0x21ac35e87e310e6 0x1f4c18e86cd1036 0xfe618e87d311e2)) (q (w 0xc743e9806d05f1 0x9cc03782f68b6b 0x69444c84728b73 0x17dc2f888271192) (w 0x21c422181730866 0x143449486b9117e 0x14b428483c30a22 0x98440d886b0a52)))))) (q (q (q (q (q (w 0x1f4c17a82f900b2 0xc022f2c8730fc6 0x172c2c984810f92 0x142445f88710bb2) (w 0xc063f185290a1a 0x3cc07286b90d36 0x1cc45e85e50196 0xfe417a82f904c2)) (q (w 0x206c43587e3069e 0x22e2079c31d0fa6 0x1f4c2dc80f30b6a 0x1bc17d40f3863a) (w 0xe4c1bd406f84e6 0x16d612f863707f3 0x21cc17d827104d6 0xd3c45b82ab0d7a))) (q (q (w 0xad418e806f1172 0x16e63f187d301e6 0xd3c2dc82f306fd 0xad418e806f1172) (w 0x16e63e987e301e6 0x142436783f90645 0x21ac45c825f069e 0x984138827304d6)) (q (w 0xaac36186bd10e6 0x120c3e987e3056a 0x22dc45f85b90d9a 0xd3c1bf43f981e6) (w 0x1f8c3e9806f1172 0xc7407982b507f2 0xf0a037c7e30fa6 0xbd417e8799007a)))) (q (q (q (w 0x20ac46d40f3856a 0xc6c20186cd0bba 0x211c46d431d85fe 0x2b41e143f9862e) (w 0x9cc45c87e30b73 0x12ba2fac37f0fa6 0x8641fc86cd039a 0x20c16c85110d72)) (q (w 0xf8417c825f0d36 0x17d41e287fb06d6 0x1f8c43985250702 0x1bc32d86c30d7a) (w 0xdfc139826b117e 0x22f2041c37b0fa6 0xfe403c86cd0bca 0xdec3fd838105f2))) (q (q (w 0x149428886b90432 0x1a6c1e28083117e 0x1f4c1bf826b07c2 0x1b0c35e88730fc6) (w 0x1f8c1dd806f0cb6 0x20ac0ba88ac8bcb 0x100c18e85dd0bf2 0x8641e9837b0702)) (q (w 0x1ae4367869b05fe 0x144428480e7126a 0x149404185e50786 0x1af43f187d310e6) (w 0x16d2041c8bf0d86 0x1f8c3e982ab085a 0x17e4282431d90e6 0x120c41283230886))))) (q (q (q (q (w 0x21c418e86cd062e 0xaac17685090d9e 0xdfc130826b0106 0x1f4c43985290a4a) (w 0x196c36186bd0fc6 0x140a041c8bf00de 0x127a143c505050e 0x111425d831d911e)) (q (w 0x14a429286d102ea 0x16d63cf84348647 0x14a4292849f0c1e 0x134c26888188bcb) (w 0x222c23984bb02e2 0x22e22fac5290bfe 0x22f42fdc07900fe 0x17d430788e5037a))) (q (q (w 0x1f442f28449088e 0x97c15e828706ea 0x1af43e988730a4a 0x10b436286bb0d6a) (w 0x144435c8347069e 0xc5c45f84830646 0x1b34361806f0cb6 0x1f8c1a686cf10e2)) (q (w 0xbd215ec083067e 0xaf4135839b04f2 0x1b3418b84830646 0x1bc32d86c30fa6) (w 0x21c4367833f117e 0x20c3f183bd069a 0x1f9c491843284f3 0x181c30188270be6)))) (q (q (q (w 0x120423942bd8a52 0x22f416e8173057a 0x16445c8079006e 0xbd417c801b04c2) (w 0x9e4317825f0636 0x14441db83bd0d72 0x22fc35e87d310e6 0xd344388347069e)) (q (w 0x12ea00dc7e30106 0x14343f140838c3e 0x1f8c286801a84f3 0xaf62b885b68037) (w 0x186c191c8270345 0x123410145f58a5a 0xaac20885f904be 0x9c435e8873116e))) (q (q (w 0xd343e9801b0d92 0xdf449787e3068e 0x1f4c00d86c904e2 0x185e1a6892e8c07) (w 0x1e6445c834f0785 0x1f8c439837d0032 0x9c417e881b0d7a 0x1b2430181f10fa6)) (q (w 0x22d436641f18036 0x15fc12f860f0fde 0x11040d484430522 0x1ae445f841102e6) (w 0x21cc29685110a1a 0x206c037865b0d7a 0x1f8c361850900b2 0xbf40f88079117a))))))) (q (q (q (w 0x6c36482710c06 0x3cc4c4406f8fa6 0x9c40f8806f068e 0x21cc35e801b0d92) (w 0x1f4a00dc7e30fa6 0x14243f1406f925e 0xc04194813881e7 0x1f4c06580e50d4e)) (q (w 0xfbc3f185110e12 0xbb431b41f18036 0x129c0ca81b085db 0x71c43c43019122) (w 0x24440d846038282 0xbc41808603030a 0xf0c0f888bd0c72 0x133c3e0876305da))) (q (q (w 0xe042fc836b0ece 0x984390887306f6 0x21c412c876504d6 0x21dc037886b01e6) (w 0x1f4c1bf82731172 0x6c1f787e30a22 0x147410c86a683e3 0x6c2176c3c507be)) (q (w 0x12f43b243018952 0x17c444a801b07de 0x3cc43884430866 0x21ac294837f04c2) (w 0xe4c28289cd00de 0xc3f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(9,13097638680886774136866),(11,109412682498185),(13,123155906289694),(15,282282369181081190045405478946),(18,1288079525166702614),(22,127008760471623),(23,118761350357193),(24,16712098008),(26,1089990971155439762),(43,914325292021031050),(45,100949106390483070995275783),(55,1040454673319051359),(65,13245293733458880512082),(84,13614273640482575417424),(85,14228357269),(91,972894629648343176),(92,16242204871),(96,9187568539678512144530),(106,122407096840658888262115334),(107,1121528813870399695),(121,133605696454751),(123,981886983952629915),(124,8412728724089973891266),(141,2332724719933924086383570313297926),(143,616566985978854322080910532802),(144,972894078214807688),(148,14610325769466728251436),(151,12550799533),(158,114363101438023),(159,14905419600110310195234),(177,62481017786297585044886326282075963464),(183,2170465435547780508135207559380998),(186,1116979576859156510),(188,1013427025824710702),(189,1080987067548942382),(190,792729753295634571),(197,14020102016151365050397),(198,34714588992007733638362148760872782241240764186690),(221,13577348635934796931113),(233,856682920336854876226505072655),(248,70730425548183008554598495),(249,15975402818378354040852),(257,74962256293719262833090758),(266,2596448046424512667976128891912272),(271,986402128250650759),(281,2028396958341460053294926044348446),(284,1468229558448218118),(287,194621209362531),(292,62481017786297585044886326282075963469),(293,316946806196395084416431816721),(294,14794739153262386675778),(305,1026934527514230919),(306,8301971695704533745808),(307,1085466478122483758),(308,1630361895557636173),(311,8412670172896100368519),(314,8117553796213210562703),(315,1035941177416278150),(316,129207649943647),(320,58654639770331819623806554943628001309),(321,16711999704),(322,316941969976585272188461465626),(323,75264561576132710451806408),(333,15638257874),(336,68917073725758914401157277),(337,1085496168627699915),(338,12175256455500821782538),(339,12175328513094859710474),(340,1026940026213769419),(345,1058466322915647686),(348,981897982156300426),(349,1053962173263995018),(350,12212194965348715659298),(352,1720409),(354,111230362982076263191945324),(356,38689906309194081014087709),(359,15975159623998677270554),(361,58654639770331819623829072941966417980),(370,13614273640482575450192),(374,7707870313326466778412754141970491),(384,8892380097151891751054),(385,15503917191),(390,113643491664796120766554137),(398,13688060625574446301264),(399,932356186829086879),(400,133606837706953),(401,1950092726733496362),(411,8523332624587437621392),(418,13023977838920633810992),(424,316946806048821131826755403793),(425,1089990970819895442),(430,8634116677870720508108),(462,1026940025743884441),(464,38689611161288901661261853),(466,1121528813870244045),(467,9187505488733100589209),(470,111225898279994342463250511),(474,75264044999737504878420162),(485,16712007905),(496,8412710713539151020189),(497,15237587128865224638526),(498,38689205305894383349112858),(508,316946806159501595169501184017),(519,15503917257),(520,133056612294850),(521,1622163),(522,1094503917638443206),(523,16242229475),(524,16644907207),(526,124804368777350),(533,1950108670591721501),(535,1085463729074946190),(543,134706416484532),(550,20106703344301110340738612848971055138),(551,68917073748282960992862402),(553,104575551798932480008347677),(554,16711876777),(555,15237587132163759521854),(557,1085496168560591049),(559,1058460275534569670),(562,1080992019110232232),(563,1117020816129196200),(564,129204294500415),(566,13651122103080490721383),(580,127244165425923024166387800),(582,132506655146185),(586,131957302050988),(587,1067481769849888940),(588,131957301805228),(602,14057360306864053272668),(603,4243215061047237607486),(620,12987016787982040104977),(622,1053962173599539338),(624,107214464712872),(625,1026940026280878283),(631,1878035133500973082),(632,8892357580805304344770),(633,316949224417000725294166360120),(639,11585037213481465929757),(656,69288362304750345027323214729816006682),(663,1909596618668884030),(670,2028448957264014187361744988487686),(671,134706416525492),(672,14647012050793696149510),(673,1121529363693248692),(674,14942159955973048975366),(675,15089733908562725388294),(676,15089887040847405711394),(677,15385435771892159299610),(678,3481969),(679,1292567181137403918),(680,3547451),(681,12802319643320634392602),(684,3514641),(685,3547409),(687,3514653),(688,3547421),(689,3383583),(691,12987084341976450596893),(693,38689980082641980958654478),(694,1292603469719126078),(695,1121529363693207732),(696,14647165183078376472610),(697,13577600845760602923088),(698,10551947471814895312910),(699,1945625415687847998),(700,125356406612143),(701,35063018219417648874618928),(702,72846525446943617089863874),(703,3383599),(706,3481903),(708,11179303431549678649392),(710,127558852821199),(711,3383611),(712,1950092727538901034),(715,981870486714032187),(716,114852675774871425656905820),(717,711654507125628958),(718,15503917263),(719,711649014735487006),(720,8634058125577939419337),(721,8892357587952331268290),(722,14942313105852063088706),(723,1035908187906162790),(724,1080944184179867760),(725,702641815480746012),(726,15052993570294320398402),(727,316948317648898574874971881534),(729,1116972981198831736),(730,1860051524270219362),(732,990912328639266963),(733,3023183),(734,12765570287405264789533),(735,133055538430163),(736,3514703),(738,16712007797),(739,1666447868523610227),(740,1053922586415644778),(741,267427390867306543559053910042),(742,3383643),(743,106390195001530327535157265),(744,316946806159479059026670755866),(745,2150183031385254387290908018622474),(746,3514715),(748,11585037195888474431514),(753,3023201),(754,34156139369264188121407568),(756,531478088451293246),(759,3023207),(761,3449191),(762,1661880492523642922),(764,1121521666105114818),(765,67707483638682555545411679),(767,3383659),(768,2973999),(769,74962293209726508034547885),(770,3481963),(772,38689611161288901124382749),(773,134706416484541),(774,4353868500592457400351),(778,1008926173768187997),(779,133606166716623),(782,124524082331790107717861432),(783,75264266356160590809120863),(790,13909421545661928276056),(791,132505044336841),(795,614091105900292577526392905928),(796,614091105900292577526392914120),(798,1715941834691952702),(799,86441664446150300890513425),(804,1414180314934632477),(805,38689980096170376120893502),(806,38689980181746465756643390),(807,1891582220159402046),(809,38689980082641980958621710),(834,684627416971264024),(848,16443654356),(910,981864992377716826),(918,1085489020191482032),(968,8264925050529462878257),(969,810743601982406702),(970,1612353544764842051),(971,1612353544764842019),(973,113813011112078),(974,13208413754460270772294),(975,3383655),(976,9150621011627119288416),(977,9150621011629736509529),(978,9150666047626010296409),(980,3449209),(981,3088753),(982,9150593986187708997784),(983,13872496542763753201752),(984,10589007612394208985176),(985,13023824688490857283598),(986,1860057022767808574),(987,95668182302736),(988,136905372664009),(989,1589841045125578814),(990,38689980096170375852458046),(992,36574286196931022469922886),(993,2892091),(994,8855473062466563088465),(995,5829819707767476854814),(996,3481959),(997,1697927436182470718),(998,74962256293719262832951494),(999,932332543839166510),(1000,68916778559838786648817806),(1001,123159128031327),(1002,316948317538186588533857845310),(1003,3547423),(1004,13613976375965979590670),(1005,1927611017178366014),(1006,2482463),(1007,72846267160992591470190726),(1008,86441664500193498298048526),(1009,123159933337695),(1010,91277847263391892245962766),(1012,981898531575742554),(1013,129206845071506),(1016,1711434386102509621),(1017,132506722082992),(1018,1712329),(1019,110514274681000),(1020,72846193301957053192405186),(1022,11179150281119902154766),(1023,1121528814205984944),(1025,14056995498251604688976),(1026,3514721),(1027,15827882929327721644120),(1028,10589007612394208985168),(1029,14020102023299734405180),(1030,2842939),(1031,3416379),(1032,2580767),(1034,1008886590141939808),(1035,871577493332553772490509910046),(1036,2028448957264014187371642338213922),(1037,127007553347786),(1038,67705712620638843091812430),(1039,878304192523108507),(1040,125909115551839),(1042,2596440617272824533274312479211590),(1043,3547439),(1044,1950092726733496334),(1045,3416445),(1046,3514655),(1047,136905506881708),(1048,15827882929327721644112),(1049,8265123210014256840799),(1050,932341891634380959),(1052,1589804756543856654),(1053,14698610835),(1054,842260551895662682),(1055,102816082550923),(1056,195),(1057,113811198828698),(1058,16174776495),(1060,3383631),(1061,12765570287955624935495),(1062,3416411),(1063,127007553347726),(1064,136351321169966),(1065,1121528814004191366),(1066,14497210503),(1067,16644833409),(1068,62871780463815627174445190),(1069,102266259619903),(1070,927837191353917486),(1071,1117012564959494239),(1072,13208413757209720971334),(1073,1117005967889727583),(1075,9799024774),(1076,927821796849270862),(1077,1035951070201561183),(1078,8929278060856559296542),(1079,8634085096041432768608),(1080,73148646171804746002489439),(1081,125909115060319),(1082,8265123215508995563547),(1084,74962293209726508034556072),(1085,16443195538),(1086,8486340030308973068315),(1087,2040037),(1088,132505715417264),(1089,131957301846188),(1090,1080987070167130256),(1091,36574249303445074409619530),(1092,16617155289764583561958767352223170594),(1093,3383667),(1095,3039601),(1096,130307833036972),(1097,123159933730911),(1098,3416435),(1099,3088755),(1101,3121521),(1102,1711502557166010428),(1103,1008919578711679034),(1104,2580783),(1105,837768498549981340),(1106,8892168412026285400220),(1107,132503634780316),(1108,9150422825756194070571),(1112,1711498159119564860),(1113,111225898279992692725637137),(1116,8264852994036614611039),(1117,797233351916126238),(1118,1008901984646586414),(1119,1053965468711075935),(1121,103915594293390),(1122,96218677321870),(1123,13355929156954310008879),(1124,3416427),(1125,8265069166818728394847),(1126,8264857502584647966778),(1127,1540145),(1128,1035951074228093023),(1129,1053965472737607775),(1131,1085491220020134095),(1132,2596443093756738729945536026599453),(1133,14020102018901151023164),(1134,1026944424193155276),(1135,14497210569),(1136,15101190345),(1137,1026944423991804107),(1138,13577380161132121686064),(1139,127007486197902),(1141,1720455),(1142,316948317538182079435732664368),(1143,936862535503962271),(1145,74962293209726508034818248),(1146,1026944424662892738),(1147,14094557319),(1148,9187505493132019597506),(1149,120410684514446),(1150,8412728729038447247554),(1153,34155991790803599562948656),(1154,1085491219147604166),(1155,114852122309487822994112541),(1156,1053965471932301407),(1157,1008919577906372654),(1160,125356205269139),(1161,2842911),(1162,38690090857699611402289208),(1163,38689980096170376120959038),(1170,104575551798932479471247389),(1171,856686849419560108616812060701),(1172,8892384613399460028624),(1173,38689205310399632647012378),(1174,10551960980964509982742),(1175,15503868111),(1177,7674777888649368551568),(1178,114363102093451),(1179,1121529362619465908),(1181,106390195037559124554121241),(1182,126455716888710),(1183,1873567821649920062),(1184,38689980096170375852310557),(1186,38689980082641982905081882),(1187,1418704258614394940),(1188,2596448045819939095722619451408464),(1191,123709823844433),(1194,1085491219147604103),(1195,16174776489),(1196,14094483545),(1197,16712106209),(1198,136904298954960),(1199,123707541798975),(1201,133602341011519),(1202,12802616901239355179088),(1203,136903694917843),(1204,130307229155533),(1205,38689906381259372707315772),(1206,981886983818403978),(1207,38689906381259372707414096),(1209,11584965139944509358111),(1211,1080992019110461640),(1212,9187559539077065408712),(1213,1441853),(1214,1720391),(1216,16711950546),(1217,15790989454375851376702),(1218,8634058125577939419334),(1219,113647623803040771750133848),(1220,127008090243279),(1222,1085496168627699916),(1225,38689611147776452572176413),(1226,1094501717541298383),(1227,104576031423285595509874717),(1229,1661898639029403708),(1232,1950092727538901018),(1234,16309076115),(1235,14056995507048637333584),(1236,15503868039),(1238,38689980181738769040785468),(1240,3121511),(1241,3023195),(1242,2292182186367447838471540521107490),(1247,164715443065075300034506988143020549177378),(1249,106662426960010),(1250,14698610901),(1252,136905372786904),(1262,1801502528748806162),(1266,132506990485680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314592,get4 s1314592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3341e183df0d4d 0x15cc0d846218196 0x172c32188bd0a9a 0x86429284830a36) (w 0x191c10c89a08ae7 0x14941ef82ed0d4e 0x6c1f787e30a5a 0x14a421c42ed899e)) (q (w 0x22f40e681b087bf 0xf7c2fb85510bb2 0x1a9c17f85730ec6 0xf402080e7126a) (w 0x1d9c26782ed0786 0x144438486210c3e 0x22fc43881f1056a 0x984037886b0fc6))) (q (q (w 0x3cc3b287d306fe 0x1f8c286801b07de 0x39c07288b883e3 0xaac13983e10786) (w 0xdfc13581f104be 0x6c1f7872110e6 0x17da0f8c7e30fa6 0x33410c84391342)) (q (w 0x144438481f10d4e 0x984079850d10e2 0x1f8c294852d06fe 0x1bc435801b07de) (w 0x14a43e4843480df 0x7c62c481a681e7 0x1f4c43985fb0fa1 0xd3c00d83ef0e42)))) (q (q (q (w 0x1bc1ba87e3068e 0x23940b985f485db 0x1e4428882ff0e12 0x149415a806d05ea) (w 0xbb445e83750fa6 0x1bc00d83ef117e 0x22e2036c2790fc6 0x1bc1a7806d0032)) (q (w 0x1f4c43987d10fc6 0xd1c00d83ef0e42 0x1b603783750fc6 0xbb63f183bd00dd) (w 0xbb417a862f0ff1 0x21cc1ba806d0ec6 0x6c1f787210fa6 0x1b63f1806f068e))) (q (q (w 0xbb647281730fb1 0x17921efc06d06f9 0xd1c14387a10906 0x1d8c3f1806f069a) (w 0x21c4435801b07de 0x9c44358279117e 0x1f4c17f831b07be 0xd1c12f806d069a)) (q (w 0x1c8443987e300de 0x6a21efc01b07de 0x5cc2398607104e 0x21c428884810e12) (w 0x9e445e82dd117e 0x21ac02c8079006e 0x215440d82f91172 0x21cc296825f07be))))) (q (q (q (q (w 0xd1c1a787210fa6 0xfbc3f1806f069a 0x1f4c46f806d0036 0x237c12f403780da) (w 0x21cc03680370556 0x1bc1a387210fa6 0xedc00d83ef0fc6 0x9da00dc7e300de)) (q (w 0xdec1bf828902ae 0x1ec03a88cb069e 0xde00d80811126 0x462036c2cd0669) (w 0x23ac465406f81d6 0x6c449806f01de 0x46444983c1006e 0xdf2037c01b006e))) (q (q (w 0x9cc47b8279806a 0x233407688150a16 0x1bc01b801b0232 0xb3638485110e12) (w 0x20521efc1cd1109 0x15ce07780eb02aa 0x162601b801b0232 0x137618f84dd05f5)) (q (w 0x9cc2e5c0ad001d 0x1624037872109ba 0x137601b801b0232 0x240c3d0887b0a01) (w 0x17960d9876308ca 0x98413888d1039a 0x1fd418f81b1118a 0x24d4021804105fe)))) (q (q (q (w 0x80403784dd0012 0x6c08c8589059a 0x129c23f44dd806e 0xbfc28385e50172) (w 0x231413888d104c2 0x1043fa831f0362 0x1bc00489350086 0x4642c482cd0402)) (q (w 0xb3626e80370036 0xb3408c87210b95 0xdf2166c0370036 0xc7c154c2fb0552) (w 0xb34253c27311ee 0x1bc01b801b0eba 0xdec1448276806f 0x13761a782cd86fe))) (q (q (w 0x6c07780eb1195 0x210c03745899126 0x90c18f45cb8036 0xefc18f45e58482) (w 0x3ac007827311ee 0x1bc2f285cb01de 0x20425343bf8036 0x10c056871c894f)) (q (w 0x1d3c25380810232 0x1bc01b83eb077e 0x2b408c45cb8036 0x1d3c253871d0beb) (w 0x20401b83eb077e 0xea22fdc01b00de 0x73444284650a02 0x111448146078142)))))) (q (q (q (q (q (w 0xe7c18d87590eaa 0x179443d8607073a 0x9ac3f48261107a 0x9c4462800905fe) (w 0xefc3a784a7063e 0x6c40d9803707d6 0x23bc08c85fb0082 0x6c03780810b96)) (q (w 0x132c1ef8352806f 0x23bc0d880a10012 0x4642fd80410b96 0xdec00d806f0102) (w 0x82201bc3bf006e 0x5cc3b0406f9142 0x23dc1b1837c863f 0xc7c384439d84e6))) (q (q (w 0x11d218fc5110a1a 0x3ac43343bf8c02 0x50c0f443df81de 0xbf4138847582b6) (w 0xf7c41980ed0086 0x129e259801b006e 0x12b424083d30315 0x49433381bd0eaa)) (q (w 0x68c21b81b30886 0x163c2c287c90c76 0x14a429685250b26 0x98401b86ef0036) (w 0x5cc2ec83eb0fd2 0xfac37780cb0ea6 0x10c17e8507006e 0x3b438380e30d4a)))) (q (q (q (w 0x1d5c1f5801b07be 0xf7c41983eb094e 0x86448344a78036 0x14b4106858f0c76) (w 0x38c353874d0196 0x1c2437881730ec6 0xf7c41980ed094e 0x11d22e5c01b006e)) (q (w 0x6c07680370a0e 0x1d84419842d0bf7 0x129c00d83df0b96 0x17ee2fd88328b97) (w 0x13fc1e68219128d 0xdc23a46018a4a 0x2d422684368c0f 0x1a2c3e4855f020a))) (q (q (w 0x165424384850ece 0x18041c983950b26 0x18541bd84ff0432 0x17ec3b086070692) (w 0xbf43ef826106aa 0x239c46885cb126a 0x1bc43a686a70e12 0x129c38f875b0db2)) (q (w 0x20cc071804301da 0xf7c41080cb0a52 0xd56056801b006e 0xe5647285e30805) (w 0xd54420882104c5 0x100e20684ba87bf 0xf7a242c3d30ba1 0x198210fc355043e))))) (q (q (q (q (w 0x266c2504355837a 0x14142818443099a 0x121e43f877a87bf 0x129e33483eb0ccd) (w 0x172e37883eb0ddd 0x1094213858d0ed5 0x172e01b85ca884b 0x87e00d821f0231)) (q (w 0x9c447382a9125d 0xd8c1ba87d08553 0x1d8c1f587548bf7 0x1d941f587568c03) (w 0x187e0e8812e8c0f 0x18863ac83eb0ecd 0xa54312c28b06f9 0x19461e088ea8c4f))) (q (q (w 0x162232ac061034d 0x224c00d81190ca2 0x1554027421f843e 0xfb4353404f8a82) (w 0x6c10c811d0d46 0x164c2c281a88aab 0x1642968589840a 0xdc4858173043e)) (q (w 0x144444f45558aaa 0x24222aac8930aaa 0x155644985550a1a 0xdea2c9c01908e9) (w 0x1fd42d046518752 0x2c449745a184a6 0x1f403b800f0e4b 0x6c10f85551082)))) (q (q (q (w 0x9642b786208e53 0x12c43008499088a 0x10dc20688d308fe 0x77c46885290872) (w 0x78c0c1816502d2 0x181c20b815b0282 0xbcc178826103ce 0xdc39480b106fe)) (q (w 0x210403e8077001e 0x60e10f85550036 0x69c0de84b10c01 0xbc40c185f7104e) (w 0x5a40b280b106fe 0x172c253872902b6 0x1c402c80370a5a 0x155403e8077001e))) (q (q (w 0x1c600d821f1082 0x5140b283e11145 0x56c13581df0282 0x1444497827506fe) (w 0x1f40078071069e 0x45c420855500ee 0x6e01b801b043e 0x228a01bc1b30345)) (q (w 0x6a038c14102ca 0x22042be407d824e 0x87e29484028307 0x412179c4830a35) (w 0x11b2059c0d10166 0x1a432d40d18a52 0x17433243e180c2 0x2201c3e10d7e))))))) (q (q (q (q (q (q (w 0xe6400d449990ba 0x155618584a4894f 0x1a8a2b7c0690ca5 0x15f638286bf019a) (w 0x1c4c36680cd0d5d 0x17de1e983fc8b97 0xeca300c5910aed 0x14b429383c912ca)) (q (w 0x1a0409a87088c0f 0x1ca63bb814c8c43 0x188a3ccc70d0299 0xf44e14623900a) (w 0x1b1c0a647a78362 0x23942dd82e68f7f 0x14b4293830b053e 0x12c416b88908fa3))) (q (q (w 0x18b427c47d3895a 0x18b610d881889f3 0x1f6618483170e8d 0x21e2172c2e50949) (w 0xf923efc1490922 0xe3433c43e58a4e 0xe3434447e38d66 0x23bc16647e78eb2)) (q (w 0x189c23347e982ae 0x1fb609387088c4f 0x8fa3f7c3c30a25 0x9e22f6c5490bda) (w 0x4623fac8eb003a 0x21c08c47f980f6 0x9641a986508ff7 0x26cc1d8465184a6)))) (q (q (q (w 0xf1c1e986a49003 0x208626787489027 0x19d2411c4cf0f0d 0x149c27c4833899e) (w 0xd227cc52d0a56 0x20de1bf837d0a16 0x1864174827d0949 0x2642ab85591092)) (q (w 0xc2c29685270042 0x94c12a83e684fb 0x156640986148aaf 0x105a30ac38d0495) (w 0x25da409c47f0a0e 0x20f62808503052a 0x10fc1b6825512f1 0xb0c4444847907a))) (q (q (w 0x127c0c4815f03da 0x14cc250851b0a32 0xce4129833a8313 0xce612c833483db) (w 0x128219dc30707fd 0x168c22d4855888a 0xb9a127c255049e 0xfc414f89830b82)) (q (w 0x21962d1840a88b7 0x147a435c29f0765 0x167a438c4810426 0x205a439c07903ce) (w 0xbe441782ff0732 0x191440288731186 0xe9c09c481782aa 0xc6c19283290a06))))) (q (q (q (q (w 0x147436684cd095e 0x1afc40b887111b6 0x3f43638299053e 0xeac28983cd0432) (w 0x14b429386bd08d6 0x205e11b820110b6 0x181c28184090d85 0x12bc28e82ff099a)) (q (w 0x120c2e686cd0c76 0x205c4c983b30902 0x34c10c85270a5a 0x143c3654817879a) (w 0xa1a438c483105f 0x143c45148738b46 0x1b1c27e887309be 0x11940b581410d7a))) (q (q (w 0x120c36580fd0522 0x133417f83cd12de 0x21ce36684430a66 0x120c412826106ed) (w 0x1b0428686cb10da 0x13f422182ff10e6 0xc94366853306ce 0x3e426d86cf09d2)) (q (w 0x21ce36486c70d7a 0x21ce43981310d35 0x20e27480830865 0xd4c1be800504ed) (w 0xa441d5898106ce 0x1f52219c87309fa 0x11ca3eac5330906 0xf1c360487382e6)))) (q (q (q (w 0x1b0428686ca90ef 0x1472446c4831113 0x1efa401c3d31006 0x196a449c1cf02d6) (w 0x5a43df48998266 0x2624232489f83f6 0x1192450c25506ce 0x130c1bb898904d6)) (q (w 0xcec35f88a1087e 0x5040cf84af0d9a 0x20141ff82ff113e 0x14d41e9851d0c8a) (w 0x4b400d86c30d36 0x13341098893026e 0x196a44fc4fd03f6 0xc2c450c6c3026e))) (q (q (w 0x13f4261837a9157 0x22b600e837c8987 0x524457c19f10f1 0x22de05881e8916b) (w 0x1192263c1f9098e 0x3a180c2910602 0x25b245cc0eb01de 0x47408b81b10082)) (q (w 0x3dc0848236917b 0xf1c4004109917a 0x1b442828443094a 0x4c4361838d062e) (w 0xe0433d80f70d9a 0x259422940f78196 0x1acc3b383c9062e 0x9da400c52d0a4e)))))) (q (q (q (q (q (w 0xd4c12a888511de 0x10c1bd837d0996 0x55c0aa80ad01f6 0xe0407b811d024e) (w 0x7340d9852d0a4e 0x23c100822f0212 0x22f619f82c081ef 0x140c33b40f781ee)) (q (w 0xb0433484c7071a 0x72c32b865b024e 0x8041c0810901ee 0x131c1bd40f7845e) (w 0xe343ac81098a06 0x1b0434481270e9a 0x8bc100838101ee 0xb060aa886681ef))) (q (q (w 0x1b4245fc0eb01de 0xe3445f88c18212 0x55434248bf8702 0x3ae33d80eb01de) (w 0x3ac45f85730d85 0x98417f882481d7 0x1b2c1bb840b0906 0x14341e083bb10da)) (q (w 0x73436684450a12 0xf40ab86c90362 0xeee09386d10082 0xeec07a80af06f5) (w 0x3ac09381310212 0x149c100838101ee 0x1b32057c22f0a56 0x21b44328083088a)))) (q (q (q (w 0x1b2428683b702ea 0x1af41be826102ae 0xd1c19f86d10d8e 0x20e117834d0d9e) (w 0x3ae1ed82b10785 0xe34361808306f5 0x8bc33d83810da2 0x140c26389808107)) (q (w 0x42404140f58402 0x3a041c2010702 0x1fe41bd8075069e 0x10d207bc8410232) (w 0x2bc07b43bb9362 0x219a041c3810106 0x1fe41bd80750162 0x230c11b40f78232))) (q (q (w 0x3da342c1c50ae7 0xb92057c381015e 0x6cc0e5865b062e 0xb9642282370d9a) (w 0xffc18b889f0cb5 0x227e0cf814c8ff3 0x1fe43668463095e 0x191440283ff05fe)) (q (w 0x84c11a81fb0a3a 0x133436383c705ca 0x140c28286c30886 0xe04361838d0da2) (w 0xba211ac6c10cf6 0x70404889b504f6 0x149c185855512de 0xaf415340918a5a))))) (q (q (q (q (w 0x25bc25284830382 0x120c1ef41c18a4e 0x70413f80950ba6 0x18ec42483810122) (w 0x149c28e86430a9a 0x168c26d84328123 0x7ec115819f095e 0x1b340e6884508b2)) (q (w 0x12c05a835b0122 0x114c1d9804d0092 0x15842e68107020a 0x86428e86470c76) (w 0x14b42938201079a 0x1aec35a86c70d7a 0x8bc34d80d30d8a 0x140c2828443099a))) (q (q (w 0x4c4360867b0702 0x20c11a81370cb6 0x2bc11785270a5a 0x2560a787be8123) (w 0x13402589bf09ed 0x1ea40828107018a 0x202c32386410ac2 0x1b1435d86b502ea)) (q (w 0x12e3688387071e 0x1b3402581e10d9d 0x7ac33d869b108a 0xf3410c852b03ea) (w 0x1a6c06981370cb6 0x8d404886c10262 0x14b41178083015e 0x277422941c18a4e)))) (q (q (q (w 0x15842e6824d0166 0x264c323863b053a 0x141c365848311b6 0x1aec29685270d9e) (w 0x8641e6822f0d8a 0x7f405a81f28167 0x202c0258647016b 0x14ac29380b302ea)) (q (w 0x1b441c3838f01a6 0x12e1178219079a 0x5040cf815710f1 0x1b340e688450456) (w 0x1b1c04881c10096 0x1a6c09b865b0cf6 0x149c29682350262 0x8bc05786c10402))) (q (q (w 0x42437f404b8106 0x19fc09386f1071a 0x8041c0804b10b6 0x20e091804b845a) (w 0x2461c0828d06f9 0x2440a781550045 0x804025885b0266 0xda41bd40838106)) (q (w 0x2461c080c90156 0x67c28e84b5095d 0x84c0fd822b07a6 0x133434d81cd108a) (w 0x133410988028157 0x4ac0418090815f 0xc5c2b3404b8096 0x4cc095865b0d36)))))))) (q (q (q (q (q (q (q (w 0x8a411387be8107 0x75c0e887be8123 0xc9419884028383 0x139428386ce83e7) (w 0x14041b68182846b 0x219a0c1c5050fa6 0x3a608c80ed01d2 0x18a2076c4630fa5)) (q (w 0x13ba126c7af08ae 0x18c2a3427b8432 0x91c20840638b5a 0xee01d8056851b) (w 0x25da02bc429092d 0x14cc472429d884e 0xaf6298880a854f 0x10ba172c53311b5))) (q (q (w 0xfc4493433182fe 0xda61f985bc86b7 0x265a1efc3f50c7d 0xfcc3f0441187e2) (w 0x5ee00d817a8867 0xeb219dc53b0675 0x8ec2e943ad8a76 0x115e29985d08477)) (q (w 0x17ea242c53b0909 0x21fc41e4497848a 0x136e0a087de896b 0x932076c14101d9) (w 0x14c448a424d8a6e 0x159e29188d889df 0x92a210c4211369 0x14d4164424b8a76)))) (q (q (q (w 0x98e00382628b5b 0x11321fcc53b07f1 0x14cc1ca441f883e 0x85629c8214872b) (w 0x20a226c5390c29 0x8b419140838a76 0x224001808a8a77 0x22e11784328113)) (q (w 0x20da1cdc39b11bd 0xfb419d44338a22 0xfb629b85988677 0x159a2ccc1490c05) (w 0x14d430445678432 0x20e09180828b7b 0x44a176c53305d9 0x109c44f45d1905a))) (q (q (w 0x201a2e9c4b1095e 0x149c1d045fb87a6 0x8dc10983a18a5a 0x47402586f10d3a) (w 0x8b409384af0902 0xc24351460385fe 0x8641d046098cb2 0x18fe02586090c2b)) (q (w 0x11ec02281950309 0x11604088ef0362 0x8da0c2c0410231 0x1f7e0a6847b83ea) (w 0x109c0d88169032a 0x18ec3cf8436832b 0x264c28f875f05c2 0x14343a6855902ae))))) (q (q (q (q (w 0x864296852b0a4e 0x110c25784810d4e 0x1d92170c2ff0962 0x14ac21a840d03ce) (w 0x130419f83c28fc3 0x1d9420684710532 0x147c1e285590a12 0x17c446488951056)) (q (w 0x149c0ab875f0fc2 0x1d8435382190a56 0x1ec03a881505c2 0x18fc39e8195022e) (w 0x110c2408603008a 0x49c08e84b1095e 0x11617f8201024a 0x1b020cac04b0c29))) (q (q (w 0x24411b42e18a12 0x80442d814f0be3 0x8bc24081950d36 0x180e02282ff095e) (w 0x219230ac8f90a05 0xace12a82b30aae 0x21423cc4790361 0x106423382950566)) (q (w 0x123c2cf800d0c2a 0x8dc115814303f6 0x1244363815702aa 0x80442d84b1095e) (w 0x14342ab42b3845e 0x119c12a829510ca 0x55c159800b0c2a 0x8dc11581fb0286)))) (q (q (q (w 0x8bc3638491091e 0x80442d84af0962 0x155e12988908567 0x94c4b4839908cd) (w 0x8dc31fc19f1122 0x80442d8157029e 0x1b0c09b81310566 0x12bc258822f0c06)) (q (w 0xb32022c2ff008a 0x1f8643386038162 0x82a401c4810b79 0x1bbc069860708de) (w 0x82e28385090df2 0x6542d684cf0dfa 0x10042f385510426 0x14b402285270096))) (q (q (w 0x8dc237c22d0dfe 0x47434e81270de2 0x14b44014807845a 0x7a4002815a9007) (w 0x82c41bc1f51017 0x201c22c8463032a 0x179c2a88803095a 0x1bc411b82130802)) (q (w 0x14b4293811d0d3a 0x49c022804b0402 0x53c3ef420b845a 0x15cc115814b0ae6) (w 0x10a42564803823a 0x200c11b4807884e 0x1f82105c2010416 0x1d403d808102ae)))))) (q (q (q (q (q (w 0x11bc34e48038416 0x56a237c237045a 0x8ac0a0819f0ffe 0x8dc00c81f508de) (w 0x200c08e81270de2 0x82e105822d0402 0x11be0cf81570b31 0x16660ab814f10f1)) (q (w 0x46c25d48038d8e 0x16c28684310d82 0xc9435f82e705d2 0x110c22584b10fa6) (w 0x212444587a909ea 0x5d428d863b0c82 0x12c29585270d9e 0x84c36886c50d6a))) (q (q (w 0x4dc32d81570d92 0x120429685bd0d86 0x53c2f8869b1006 0x80442d823708de) (w 0x164117820b008a 0xb5c283889080b7 0x10c62ab84668237 0x4dc0ab84b10566)) (q (w 0x120429685bd0d86 0x53c2f8869b1006 0x80442d823708de 0x112e117820b008a) (w 0x224408d805b08f1 0x11bc401844b05ae 0x82c42d822f046e 0x102407a405b8402)))) (q (q (q (w 0x138c23f40f580b6 0x140c21a83a310da 0x1b2420b80af0886 0x27c34d8139095a) (w 0x8a40cf819302ae 0x1b1c29580950ae6 0x1e7c11b820110b6 0x3d436184010bb6)) (q (w 0x149c025822f0416 0x7d402d852d008a 0xacc31f4095846e 0x1a6c0ca86c3026e) (w 0x118c22c84810be2 0x82c11784b1095e 0xc2057c05b046e 0xe7c09c40f58812))) (q (q (w 0x2ac2b98503013e 0x1b0c23180910f7e 0x8dc057809501ea 0x8bc105820110b6) (w 0x2ae02d852d0a4e 0x12b428084811139 0x7d4055411b8a4e 0x10042ee882b0236)) (q (w 0x2bc04a80f50d86 0x82c02d82370426 0x8bc2968527008a 0x149c16440458096) (w 0x205c360405b8a5a 0x1a6c28385090d96 0x216c11b814f0122 0x205204ac22f0402))))) (q (q (q (q (w 0x230c03d80750b5a 0x8ac0f3812702f6 0x8b4100852d01fa 0x84c04a80450096) (w 0x16aa055c1fb099a 0x8ac461807b00ea 0x79c093811d02f6 0x8b410081fb0156)) (q (w 0x12d203dc095008a 0x49c0bd80ab82ae 0x254022822d00f6 0x257c0bd407b846e) (w 0x2be1168201012b 0x211a07ac1fb0a7d 0x2bc055815703f6 0x11403d8237090e))) (q (q (w 0x104433407b89d6 0x210405681550f4e 0x46e02087a6815f 0x7a105c3071155) (w 0x1ea43d782d303de 0x77c0a6401f8bbe 0x14ac29384f283df 0xcfc14c87e88567)) (q (w 0x12c06983e50c0e 0x22e408c42c982aa 0xb4c164875485a7 0x7b63b1815503da) (w 0x61603a81850361 0x2be04080af0231 0x16b2164c52b10c1 0x12c2968219099e)))) (q (q (q (w 0x5540c287e085af 0x7a2057c0af02ae 0x2411b81f50996 0x55c0aa82cd0402) (w 0xf960ba86ce830b 0x5540c286030b3d 0x61611780af02ae 0xbfc32d807305f5)) (q (w 0x201420084d90897 0x13ec159863304c2 0x8bc296852b0a4e 0x112a159c4450096) (w 0xb2420084d904c2 0x18a4319879f100a 0x12c117852d0a4e 0x176c00f85b48593))) (q (q (w 0x6541fe84830916 0x14ac293821907a6 0x656222804b0a5a 0x153409987c70949) (w 0xc340af85e10cf6 0xb241e9819507fa 0x1aec025852d0a4e 0x111411786c50d6a)) (q (w 0x145c00f41958566 0x129424f81bf0906 0x17843cf854d086a 0x13640ff82150bb6) (w 0x4ac32d867b062e 0x149c0ca869b025a 0x1aec025852d0a56 0x111411786c50d6a))))))) (q (q (q (q (q (q (w 0x147c18a89a6803f 0x1b0424183cd0166 0xf9428385090d96 0x1114293817509aa) (w 0x4dc32d81350cf6 0x8dc10981310d36 0x1b240c2801f0d86 0x1b3403d86d102ae)) (q (w 0x2ce11780af008a 0x147428d83cd1119 0x149c3d7862b1056 0xb920cac04b045e) (w 0x2cc0ca42c9879a 0x4c411b869b0426 0x1ec368801f0d86 0x11436681570d92))) (q (q (w 0x7e0c2822f015e 0x142436582c90d81 0x8640ca83e50a0e 0x1b0c41581310d36) (w 0x7c27d82b30c56 0x1b443648445030a 0x149c0ab80af0d9a 0x114025822f0a56)) (q (w 0x804022809500f6 0x8b40bd401f845a 0x1eda022c3f70936 0x49c378407b862e) (w 0x8b4100885b008a 0x256100895e808b 0x1bfc0f082bd0df9 0x13342ee85011056)))) (q (q (q (w 0x8641e985ad07fa 0x110c025852d0a4e 0x1bec0e881d70f26 0x7c04a86f1008a) (w 0x80442d811d0d3a 0x1ec2524045845a 0x216c00f81b30a4e 0x2a4022822d0402)) (q (w 0x14b429386fb00f6 0x8b4100885b0096 0x2543788267008b 0x1ee0f0822d003e) (w 0xdfc37f843d0a01 0xcfc03d86fd05ae 0x149c37780d31256 0x14b42d684cd07a6))) (q (q (w 0x8b434e86f10432 0x1164280407b8096 0x1bf416b86ff0153 0x16b4266807b0a12) (w 0x114025852d0432 0x49c116869d0de2 0x216a022c20110b6 0x1160228201023a)) (q (w 0x10d203dc8f702b5 0x1bbc069892b0972 0x1a7402286f70a56 0x12c1fe85db0f3e) (w 0x1bf437885270a5a 0x103421a40af845a 0x2bc28686f90167 0xb5c37f85010886))))) (q (q (q (q (w 0x176c0f0879f0dfa 0xf4c02d83fd099a 0x14b429585270432 0x1bc402286f70096) (w 0x1e4c08e869d012a 0x80442d81d103ae 0x8b40bd822d003e 0x116100885b024e)) (q (w 0xa1204ac155001d 0x196433380d30792 0x7bc04a811d056a 0x714025852d0a4e) (w 0x19942f2866d0392 0x11400f81cb0cb6 0x19944778299045e 0xc5c18381cb0cb6))) (q (q (w 0xbfc022801f045e 0x6160938668815f 0x1cf42f281ef0129 0x7140e481270eba) (w 0x11400f81850616 0x11400f81cb015e 0x1cf449a8118830b 0x72c09386690616)) (q (w 0x11400f818500ea 0x1cf20c2c0af05fe 0x238a0cac6690616 0x5542cf82f9055e) (w 0x1afc3638911035e 0x1b0c0e5865b0616 0x8bc17f80af030a 0x1402057c045003e)))) (q (q (q (w 0x149c200418583f2 0x1b42116c04b0a5a 0x99e22184450a02 0x129430c88050459) (w 0x55c36481f904ce 0x1efc05781b30a4e 0x7c02281c9038a 0x86415e422d845e)) (q (w 0xa160ab804484cf 0x1b2422283cb0da1 0x8bc11686c3050a 0x7843df42b38886) (w 0x7c02281c9038a 0x1b443d783e5045e 0x129430987a90096 0x7c29381b30566))) (q (q (w 0x1192159c0af045e 0xacc1cc85050c4a 0x1140e4849b085a 0x7c117822d0d86) (w 0x8b40ab86c8845b 0x184a116c22f008a 0x14343ac42b38912 0x149c15984a48593)) (q (w 0x7c0d9804b0a56 0x1dec0a642b3815e 0x254056884285af 0x120c125430d8bca) (w 0x1d4077811887cb 0x16ca225c22d008a 0x1dec0f78095000e 0x15ec26680aa88f3)))))) (q (q (q (q (q (w 0x14342e484830432 0x16ac057849b0366 0x7bc04a8007023a 0x724225847910fe) (w 0x7c02281c5045a 0x21fc0f782c08897 0x1140e481c508f2 0x22143d641ef803e)) (q (w 0x181c14c87e906f6 0x2004359833f01a6 0x2bc24d811d0246 0x1d640e586770006) (w 0x8b409387670896 0x7be00f804503de 0x21fc05581f90299 0x7c0e281c903de))) (q (q (w 0xaca0f7c49b008a 0x13ac3b287a1099e 0x204c28942b383de 0x17842a684a30902) (w 0x3bc02182b30802 0x55c0d581e10232 0x12c100852d0a4e 0x49c057801f0366)) (q (w 0xace116804500ea 0x186440283c707f5 0x111428484a50e9e 0x149c0ab876b03d2) (w 0x6cc02582010a5a 0x1d7400481ef015e 0x7240e282b3029a 0x8b40228127003e)))) (q (q (q (w 0x2540d785f48097 0x7240e2822d09c2 0xb02057c01f008a 0x11402580af03be) (w 0x12ac16d898c8097 0x3be077830c815f 0x19420f7c30d0089 0x78419e81230156)) (q (w 0x24d43cd812703f2 0x3bc0f780090086 0x1dcc04085790396 0x7c022804b039a) (w 0x10e02280810232 0x7c02281af0231 0xa1430185a881df 0x11402581cd0086))) (q (q (w 0x1c04a41ef803e 0x7be02281ef000a 0x49c3b1830903d9 0x10c3a381cb0ce6) (w 0x38c35780750016 0x1140e680ef03de 0x12c45d804b003e 0x7e117801f008a)) (q (w 0x4e2021c3930a05 0x532022c329064a 0x53c42282230442 0x1f7a025c1cd100e) (w 0x38e0a781cd100e 0x1334077c39f0a05 0xffc2ee882b0a3a 0x149c05f862107a6))))) (q (q (q (q (w 0x7b617f801f0a5a 0x214281800910f5 0x7b409c80450812 0x8a42e9869f013e) (w 0x38c0a3857308de 0x73400f88450426 0x38e0aa814f0096 0x8dc28280f50a01)) (q (w 0x53407ac1d708c6 0x187c43f81dd03ca 0xdb4285843e83db 0x704118879283df) (w 0x38c0ee885a845b 0x7440eb822c845f 0x11a2116c22f01c6 0x8c43df428581c6))) (q (q (w 0x38c42d812f0f26 0x1f4a071c22d045e 0x38c0a0822f82d2 0x13e2071c22d050a) (w 0x146a116c38d07a6 0x149c241840d0776 0xc5421042858a56 0x1dec26787768567)) (q (w 0x53219ec14d0583 0x71409743bb83ba 0x11a61b3843e8897 0x11be33a830b0e91) (w 0x1d6223cc4cf0f15 0x1282244c6b3079a 0x103422284bd111e 0x8da245c52b0a4e)))) (q (q (q (w 0xdc414344b98392 0x138622284f68977 0x8ca271c01d05f5 0x127c2518161037a) (w 0x226400f8527062e 0x20ac172821b043a 0x1ad42f085dd0a9a 0x173a0b0c4830d8a)) (q (w 0x20a10dc52d0a4e 0x1ae20b0c1610a5a 0x20ba119c01f0a1e 0x1b0c00f86b902c2) (w 0x38c36641618cf6 0x226c153416182c2 0x19ea27cc2e509e7 0x58434d85178256))) (q (q (w 0x1534153882e82c3 0xc5c1ff85578bc2 0x1adc2968527037a 0x7c35c80e30d9a) (w 0x73c0ea83ba8ae7 0x173e096865a8b6b 0xc5c2ab45738ae6 0x1ae42da865b0436)) (q (w 0x38c36686c7003e 0x1b322abc6c30366 0x7c35c80e310e2 0x14143fc85028ba7) (w 0xe041c688050da2 0x174c28f83a10c8a 0x1b3429685270426 0x584361869b01c6))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c2b98557046e 0xffc2f182a682c3 0x14443604557862e 0x11fc365829f0ae7) (w 0x66c20182e70532 0x51c09788930322 0xb7c00f86b90a5a 0x38c10586cc8323)) (q (w 0x102442c86bf0322 0x92c30786c31092 0x6cc0e784a10cb6 0x5a40ac83bb025e) (w 0x149c36384b5087a 0x1b3400f86b90a5a 0x110c281838101c6 0x24ea0c8c6b70a02))) (q (q (w 0x1412105c52d0a4e 0x15ca147c291051e 0x1b0c0b085d3878e 0x10fa0b0c01f0d72) (w 0xdb42f1c1e503ba 0x7c35c850106db 0x56407184b48bcb 0x1b2a2f8c5e509fa)) (q (w 0x10ec0c884830466 0x13f4429815b0d9a 0x6462f281690be2 0x64427e80e30155) (w 0x8ce22a81918bca 0x211c1b3843d06f1 0x38c3638147087e 0xeec0c885050a06)))) (q (q (q (w 0x8cc00f86b90d8e 0x64600f86b90a16 0xa12119c4830915 0x1ae2142c4cf088a) (w 0x12f21bcc01f041e 0x233c2454455912a 0x1b4428786cb0906 0xde428586cf0322)) (q (w 0x38c366801f0d72 0x20e04186c28917 0x1afa2f2c1bd0cb5 0x128c221830b0b1a) (w 0xfb4321854d0942 0x4dc34d865b079a 0x8dc0d981610262 0x1b3c0c886d10a4e))) (q (q (w 0x142c146848b0d92 0x120c28886c106f2 0x55c365801f0d72 0x1b34287848b0d92) (w 0x5d400f86b901c6 0x1ae40c8850b0d9e 0x10c43e94161803e 0xde60a983ba8323)) (q (w 0x10c6298863d0579 0x1412245c3250961 0x17c623185438a86 0x4fa218c4e50861) (w 0x170417545f589ae 0x1a3c0a646039306 0x18863b7814c8c0f 0x1896000801f0dcd))))) (q (q (q (q (w 0x22c315c0cd0d49 0xefc3f246338226 0x17121dfc01f02e6 0x121c0a645c58886) (w 0x1ab2328c4eb0c7f 0x8141038173019a 0x1a3e3198565101e 0x1bc639e829f0e99)) (q (w 0x1ef2315c0db0c55 0x36c34d45398a72 0xfcc35f479b81a6 0x1f7404547a787e2) (w 0x5323dbc01f034a 0x1743db47bf8eba 0xc8e19185768f6f 0x1eda3e3c05d0115))) (q (q (w 0xca425847b782e6 0xcec03487b28fbb 0x7c299852e8677 0x1f7e00f89448f67) (w 0x8a3f0c23102c1 0x21ca04dc2930136 0xc2c47647e98906 0x154c1d947f98a66)) (q (w 0x200602e81128aa7 0x1f2c27b480381b6 0xf441e785a4902f 0x133c26b85ec905f) (w 0x20f630284728bdb 0x12f2421c3c707fd 0xad417c46238c46 0x4a62b8812890b3)))) (q (q (q (w 0x20f6241883d0f65 0x1eca167c2cf0aed 0xc5c42148718a9a 0x9fc29e48438a66) (w 0xa41b080a50022 0xff41ff851d058e 0x41c08281130222 0x157c41688050c76)) (q (w 0xf4c10385950b1e 0xfbc00f8219019a 0x7d442240118a6a 0xa5c14984b08053) (w 0xf7c489835a814b 0xa4e1e484528223 0x147214bc1d90fb9 0x5cc30042c7878e))) (q (q (w 0x6cc0d34361803e 0x1806307855487df 0x20f23eec1730409 0x7e4423487b881a) (w 0x13b42504885896a 0x223e034808a911b 0x231a448c05d0fc9 0x1bc3f24893853e)) (q (w 0x1ec4401406f82e6 0x1ec629a801f078e 0x13a0c1c1830959 0x2f4165802b031e) (w 0x41c104851f0176 0x15842a8882b125a 0x7c2f385dd0fae 0x1ac2015c0cd0432)))))) (q (q (q (q (q (w 0x1574070404f899e 0x65c3ff40e18a82 0xc1c339418f833e 0x19ba0cbc7d90cca) (w 0xeea165c7430612 0x192a2a0c61f08c6 0xa0410d455d862e 0xdc42f1428187a6)) (q (w 0x1f9629987628fb3 0x10041e383090e75 0xf1c4d647ff87fa 0x2a41b685049133) (w 0x194031436d88b2 0x15d41a18357057e 0x9fc3eb83b10766 0x192c2bb8917109a))) (q (q (w 0x18e06783c9127e 0x18a032c4e50aed 0xf1c333427f89ca 0x1abc06787548687) (w 0x226e3eb857486af 0x1a8a44ec8290aed 0x1ac244fc73b01a6 0x39443448ab87a6)) (q (w 0x22a43c440e581ce 0x22ee27287489153 0x169a45fc5e30a05 0x1d1a462c00b001a) (w 0x1d4a463c7450906 0x5cc4b948cb878e 0x233e0cf84ac919b 0x19c22ebc89b0bad)))) (q (q (q (w 0x226e38886cb1006 0x234635f88030cc9 0x1cec36080690c65 0x138438b48d38e0e) (w 0x15d2270c70f0e26 0x1b321e4c3c91012 0x69c08985e58bca 0x1d62404c8270fae)) (q (w 0x1c5c3c486b309fe 0x236606685d891ab 0x236e38b86b30da2 0x1e12472c57511a5) (w 0xbb2473c71302e6 0x1cf4334819500c2 0x175e2eb841091d3 0x16462f381730b21))) (q (q (w 0x23be0a1814703b5 0x23c638280690d71 0x23e635c82ed0d99 0x1c4a2c4c1730b11) (w 0x6f4332435586aa 0x38c0bd48ff8e8e 0x240e472869e9203 0x33432c49078c66)) (q (w 0x24262e581bd0cc2 0x182447286490d71 0x2014469853507fe 0x16042c3880f105a) (w 0x4435148e58806 0x100c47281a69217 0x1c6439f890a91cb 0x226e44d87528e33))))) (q (q (q (q (w 0x2439c40d10e5 0x223c33d49019202 0x242e34386890d02 0x4e2486c05d1139) (w 0x532487c23703b2 0xe343a549118ee6 0x1f8448349138d0e 0x19844478666920f)) (q (w 0x1c4c4478754922b 0x246e3a7814c9233 0x195a48ec38d0e2d 0x244c1848677071a) (w 0x240a48fc3fd07fe 0x1a02481c6b911e2 0xf4c359491d923a 0x248e1e986a29243))) (q (q (w 0xaa493c3d30d5d 0x1f5c44786a30dae 0x9ec34d46d78bce 0x1e6c1d8823d0dae) (w 0xeac1e3890b1206 0x17342f387d70bba 0xf1c48f490b8bb6 0x24c602284ae9257)) (q (w 0x24e62ee882b058d 0x1c0438b80d50be9 0x44c04580bd0daa 0x1e9206ac423022a) (w 0xff41ff8913060e 0xfe43c445f587ee 0x199a1fcc6770f1a 0x14ea4a1c73b00c2)))) (q (q (q (w 0x1434365853b82e6 0x85c45849458d72 0x13d4221841f0956 0x173e18b85ce883f) (w 0x1f8428484ef0d9d 0x193424e84f49163 0x246a24ec64f0f52 0x228a4a3c229044e)) (q (w 0x6f41f248a3825a 0xf1c1a188cb0eaa 0xdfc00e82cc87cb 0xc5c0de82ec9197) (w 0x75409c494b80ba 0x5040a1822b046e 0x240c01288d283ab 0x42a4a6c5e70fae))) (q (q (w 0x66611482370332 0x73c051819d046d 0x6660cc81388147 0xfdc2ac894d0be9) (w 0x6f448c419d8fc2 0x74c4694919922a 0x176c3eb85cd120e 0x15640ce85f50bce)) (q (w 0x1f9a0cec7e107ee 0x158c2ed84011256 0x4b420181970226 0x74e3f0810b0196) (w 0x24ac1a187e70ffd 0x24ec46a492b923e 0x15942b1880f0bb6 0x23fa46ac3f70ab2))))))) (q (q (q (q (q (q (w 0x100c0cb81a705d2 0x13f4220493b8fc2 0xa6c28044fd86ee 0x8da4a6c4cb098a) (w 0x74a467c1d1119e 0x1b5a029c22900a6 0x241c48188d300ba 0x67446a85f5047a)) (q (w 0x53446780530ab2 0xea412e836f06d6 0xdec433826d087a 0x79c26589a906fe) (w 0x1f841fb894d03c2 0x14e2838509017e 0x14c0cec4cb1195 0x74e0eb80ec80a7))) (q (q (w 0x23fa0eac12d03a9 0x209c3eb81a71232 0x1f84201892b0bce 0x14c0a9819c847b) (w 0x6761f283fc80a7 0x199c33088cd0ce1 0x1f5c2a8811500ba 0x19da08ac19d0bce)) (q (w 0xe343d287891296 0xfdc08a836b923a 0xb442574115817e 0x7641aec35d1036) (w 0x6f41ca43298652 0x1f14273878c86df 0x19da1cac40109b2 0xe343f387a51086)))) (q (q (q (w 0x24ba1f2c0bf07ee 0x132c47b46d78996 0xdf246ac6d702b6 0x68446a49198406) (w 0x13243e6405380a6 0x24bc13884250b42 0x199a264c507085a 0x36c0d28755037a)) (q (w 0x209c2a8820d021e 0x25461f2819c8b43 0x168244dc7e11135 0x139c38b45a182e6) (w 0x1ed444d85a10e1e 0x25442f385db0fae 0x45628487e1022a 0x12d2018c3810061))) (q (q (w 0x168628381d3098a 0x5942d087d30229 0x141c0ea815302d2 0x14c0a080bf07ee) (w 0x89c11b40538a16 0x51c0ed8139022b 0x141412385f88b43 0x35e22c80d7074a)) (q (w 0x91e1e980cd08ad 0x179c48587d711a5 0x15be274856e874b 0x1e02469c4e50e51) (w 0x1e22485c4e509ce 0xfdc1b548db91b6 0x139c33b436b817e 0x1f6c20083950f8a))))) (q (q (q (q (w 0xe562b1882d0bb6 0x21ea4a8c4e90f1d 0xc1c493487b89d2 0xf0a491c9230802) (w 0x139433b49538532 0x11642a1495f8cea 0x232a4b0c1f5106e 0x12a400e89330182)) (q (w 0x61428180a908ea 0x7640a681f903be 0x14344b0823703a2 0x104a060c87f0342) (w 0x104e2a181e9087a 0x259643f88850b42 0x10f41c987eb06fd 0x7e40ef81850a06))) (q (q (w 0x21fc06088850826 0x104e0c285428183 0x25a63a483090ce9 0x10044b484e90595) (w 0x161c2c288050a5e 0xe044998403034e 0x140c0d981d90952 0x7a40fa81f9046e)) (q (w 0x11644298005003a 0xb72165c7e10342 0x7d424a82370142 0x7a44338051028e) (w 0x2c41de83b70bf2 0x144c420837f06fa 0x22144b28159087a 0x21fc06084130596)))) (q (q (q (w 0x1cea028c3f70342 0x2863f0870511a2 0x84c4a380d5058d 0x6cc0dc81b5046e) (w 0x241c0508915034e 0x177441387d71056 0x1f84201892b0bce 0x9c413c40a1817e)) (q (w 0x7a2060c1df125e 0x30628680c10e4a 0x24cc0a5839d09e1 0x14003801d03d2) (w 0x68405080c102b6 0x143405f805300a2 0x2c420c837e8183 0x7d40a681e9119e))) (q (q (w 0x3040ec8237100e 0x30605f805300a2 0x1234007805504bd 0x2ba02ac14b02b2) (w 0x56c31388ad0f5a 0xec1e1834700aa 0x32c1e288410216 0x20b44028113123e)) (q (w 0x243c0d981a70b0e 0x7d40ef81f7046e 0x1f841fb81a1028e 0x53201dc403051a) (w 0x10f41d488cf04ba 0x56c1bf837b091a 0xec0f48005069e 0x1441fb81a10142)))))) (q (q (q (q (q (w 0x14c060828d017e 0x206c254858c8077 0x1560ac8867056a 0x1540ad859304c5) (w 0x52c0fa81df046e 0x56a02ac28d0342 0x7a4002834f125e 0x2860d0851300aa)) (q (w 0x56c1bf843d0959 0x8ac00280b1033e 0x4b411b81f503d2 0x304050803b03b2) (w 0x13c201dc0530342 0x1094499837d06c6 0x2104216892f04e2 0x1de400886b28143))) (q (q (w 0x2be38b87370dca 0x1c5c3ac87b10ced 0x1c4c04587548183 0x10041a1831700ba) (w 0x242c3da410b87fa 0x304085814b8bb6 0xe942fa410b872a 0x1f841fb812d0ab2)) (q (w 0xccc05141b5811e 0xea412e8259029a 0xdfc1bd80170fee 0x7a400480b1011a) (w 0xec0da823c802f 0x23605f805300a2 0xd8c23e87ad1035 0x9c4212837d0406)))) (q (q (q (w 0x10b4286808d125e 0x2fc029805107ee 0x4ec38c408d8076 0x69c0d1806911e2) (w 0x248c1fe40a38fc2 0x6cc0518587100a 0x16840fa8237025a 0x1aca051c3f70342)) (q (w 0x1cdc37289210056 0xd8c3f5413b8e2e 0x1400e88eb06fa 0x2360d0808d02b6) (w 0x7a449d80b112f9 0x21241fb81a10b42 0x10042f385db104e 0xec046836b032e))) (q (q (w 0x1f8405f805300a2 0xe3409680ae836b 0xfdc0ac80170146 0x14c028803b0342) (w 0xf4c0154017817e 0x1ccc38a86e30d62 0x176c09d87b509ca 0x5e00b81b48057)) (q (w 0x28e13884251231 0x234146842d002e 0x2fc02980510076 0xfdc2d0880a802f) (w 0x68401d8053017e 0x1ebc355413b802e 0x239c1e981b5809e 0x242c32783230f52))))) (q (q (q (q (w 0x6cc01580af07fa 0x7d41c08237025a 0x1400e81e906fa 0x4ec04781a102b6) (w 0x14401d808d002e 0x5e02980bf0fc2 0x1e24454887b0f19 0xae38b878f0f06)) (q (w 0x11d201dc42d0145 0x11d2046c59309c6 0x302051c0b1003a 0xbfc28684010296) (w 0x5a42a184b10fa6 0x54c0a081430fc2 0xfdc05f81d500a6 0x21ca060c01703ae))) (q (q (w 0x19cc33a86610906 0x239c0d4413b8ce2 0x232409d805d09b2 0x24fc3e28805104e) (w 0x242c29c87db0aee 0x211c085850d0056 0x2fc3f083f703aa 0x6840a980c1028a)) (q (w 0x30600b80530286 0x54423a80b106f5 0x3041c081530342 0xbaa00bc053002e) (w 0x176c42485cd1096 0xf1c14f806907fa 0x3063c487590e96 0x156411088d3122d)))) (q (q (q (w 0xfdc097812d046e 0x20a2085c1d90a22 0x24ac11b85e70366 0x1f84085820f0806) (w 0x1444060836d0a22 0x5c029850f06da 0xca405040c1817e 0x144406081a10217)) (q (w 0xeea060c0170a1e 0x1d2a0a5c87f0c3e 0x80e3c1878f0ade 0x97400e83a906f9) (w 0x187c1dd815b04ae 0x242c2f4423d8296 0x187c0ee82d71236 0x25443c142638296))) (q (q (w 0x144413142799216 0x5c02987e10182 0xeec2da812e8183 0x10f40f1843284c7) (w 0xfbc11b43238826 0x179c11288270667 0x100c0cb84010272 0x1ef21b5c7e107ee)) (q (w 0x1ddc3b9830709ca 0xdac13184870e82 0x2fc02980170fc2 0xa3401d436b8182) (w 0x14c191836b0a1e 0x22121b5c0c1002e 0xa5449b439590fe 0x7742a1846504aa)))))))) (q (q (q (q (q (q (w 0xcf43d7876a873b 0x77448882d70776 0x19cc41987ae874b 0x98a24ac6770f8a) (w 0x18a41ce83a50292 0xe961ce82790f6a 0x20141d285110339 0x143c1ce82790fb6)) (q (w 0x14c3f080c106d6 0x14442ac40c1802e 0x1e2c272878c833b 0xe9645d874a86d7) (w 0x138e3a184e90e91 0x5142b7c143108d 0x16d61078236828b 0x30600b80c102ca))) (q (q (w 0x1dec2fcc61f06f1 0x30400b836d071a 0xafc019853c8e33 0xdf413082eb05d2) (w 0x1a405d80bd0226 0xe141c089130406 0x1b9439b80bf0716 0xb5a019c38d0ef2)) (q (w 0xbfc25881d103ba 0x1f9c46f860d08ce 0x20b42e080330a22 0x1c640a582790fb6) (w 0x5c02980bf0fc2 0x80e060838d0702 0x1f642f183730331 0x140c1bc82630422)))) (q (q (q (w 0x6661c083f710fe 0xcec1e385110fcd 0x9c1a7886684c7 0xf4c1e380e10fce) (w 0x1f5c2ed81130bea 0x98417485c31092 0x2ec05e837b06fa 0xc0c034830704c6)) (q (w 0x1cdc372878d1226 0x80405f87e10332 0x3041c68381002e 0x3041c0859d0406) (w 0x10342878788804f 0x22541bd833f0982 0x1e8c3c78279127e 0x80c013839d01c3))) (q (q (w 0x14c05f87e107ee 0x3041c68381002e 0x147c2408930804f 0x170431d89210066) (w 0x1ed41098225105a 0x75c13c82370fb6 0x2fc3f0815301ea 0x3041c6801700a6)) (q (w 0x5140704033804e 0xe34013803302a6 0x14c00b80c10702 0x5e05f87e107ee) (w 0xea2013c7b50c39 0xce1bd837f0512 0xd4a029c445004d 0x10e05884c70086))))) (q (q (q (q (w 0x1652060c5e905c1 0x1f7434d80e18bf6 0x70411b82130122 0x141c36587e103c2) (w 0x133449c87fe828b 0x140432d86c10426 0x118c0ea8509046e 0x2fc1fb814503ae)) (q (w 0x104a0ccc0170d72 0x4b434d41c188b2 0xc241e9865b03ab 0x13a4100c7bd122e) (w 0x66436781c10d92 0x66600b86bf0fc2 0x1514033897d05d5 0x37419f823f0bd6))) (q (q (w 0x21ac1d7847701be 0x176c42485cd0bfe 0x1b0443b829f07fa 0x1ad435d842d0a12) (w 0x302033c1730966 0x1b2c03386c909ce 0x1b4435c87e10a0e 0x19e00b86bf0332)) (q (w 0x19c36784e50401 0x1afc3f081990da2 0x7542f24067802e 0x1b3424182a70b7a) (w 0x37622185428183 0x6cc09684a50b42 0x192434d8091046e 0x1b240a9850d0d82)))) (q (q (q (w 0x1b2c28386cf09d2 0x1f841fb81a10182 0x1b3418386b9017e 0x4a048c0170d7e) (w 0x1fc40dd823f036e 0x1b2c24187e9054e 0x1b4427384e5046a 0x17fc2a6882b0122)) (q (w 0x176c2f085dd0aa2 0xc1c20087bd0bce 0x1ad43f080670d9a 0x5c35f86b90d8a) (w 0xe041c688c08027 0x512009c0170026 0x2512033c50703a6 0x15dc11b86c10366))) (q (q (w 0x3d427488370bd2 0x35c36480670d9e 0x1ae436387e10342 0x1a6a033c013002e) (w 0x153427f80c10b9e 0xff42f385e10aa2 0x142436586c110ee 0xd42048c6cd0a0e)) (q (w 0x179432d85a101ba 0x1b3405f83f70342 0x192444440bf802e 0x17742a8882b05ca) (w 0xf4c10c83fd0bce 0x54c05f812d0d36 0x1b3435c87e10122 0x196a048c01700ce)))))) (q (q (q (q (w 0x2fe36685e50496 0xf4c10c859107f9 0x120c05f812d0d36 0x19c36686b90fc2) (w 0x12dc3604067802e 0x1b2c283850d0d9e 0x1f8404886c900ce 0xe040844067802e)) (q (w 0x11743e9406780ce 0x2354048c14103ae 0x30600981a10a0e 0x139429c82ff066d) (w 0x1f840d080c10d9e 0x5c03386d1071a 0x142419440c18026 0x1f2c27a40d78a0e))) (q (q (w 0x35c367817509ca 0x1f8406082970886 0x19c368838d0026 0x5d420f40c1802e) (w 0x142445886cf03fa 0xf441e786290c76 0x245c3da82ff0d82 0x1b2427385390bd2)) (q (w 0x1ad435d87e10182 0x19c368838d0d72 0x85c2f640c1802e 0x1fa40dd82e50a32) (w 0x17742ff854d1056 0x120c1fe85db0bc2 0x35c30b887681af 0x1b1435a85070d96)))) (q (q (q (w 0x35e21686cd0da2 0x108428d8217027d 0xc441e7863b105e 0x245c3da81ff03fa) (w 0x5d427284ef0a72 0xe3436286b50d76 0x6dc09f40df8da2 0x183c0ff8855105e)) (q (w 0x9c26b85150622 0x93429c89170f6a 0x35c36484e7088a 0x1aec3f080df0d9e) (w 0x1b441c686c50d6a 0x12741fd40278d9a 0x9a06bc7db100a 0x1ae400980670182))) (w 0x13802e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(8,30226724455986042302095389),(9,56220880359721633768136729),(11,47757292678161566101921817),(13,1835103),(15,516155),(18,1288079525166702614),(20,16174719151),(21,5030636817228811678226396602105950),(22,127008760471623),(23,118761350357193),(24,16712097881),(25,1117015867118993560),(26,1089990971155439762),(27,1360184398406082602),(29,1117024664487215311),(33,1121529362753675450),(34,8892272009660182266008),(37,16174768303),(39,1089956879851757596),(40,41377130172494065576814611484681945135),(41,2596448046424401983006437336924216),(42,4908939881912880849595217288167471),(43,130307833176236),(45,4280081522647210885149),(49,11693328999160442753600325697767295731568692420637),(50,15938563406965527789630),(54,8265082710607321956496),(55,264937908971150433195214979086),(56,102266662363292),(61,1035943376909090984),(62,1302623),(65,106393736979085250601402398),(68,927837191354318991),(69,1288079525166702606),(70,73148498525821505893679250),(72,132506856513705),(74,106664373141642),(77,941344690694856838),(80,8892371088853058175120),(81,8929260075601551114414),(82,132504641470601),(84,136905574195431),(85,136905574187183),(87,9150422815860589338655),(89,13208400244761168773223),(90,130870684607799991554252825),(91,972894629648343176),(92,16242204871),(95,4868169537454129521661626791878686),(104,13651113095330943262815),(106,3189344154404788856878517406694574000001196046),(107,21270102396309608108101841209585762366),(110,136905439477865),(112,11622025280521943842845),(113,16174530623),(114,8080601732130087682126),(116,102815008669830),(117,8302021236950171861131),(118,1121528814071316649),(119,16712106137),(121,1914087023150121055),(122,136905439977641),(123,118759001153690),(124,8412728724089973891266),(132,16711876794),(133,72846414748459278429175966),(136,2170445636063934506369618433753105),(138,12148146333),(141,7158129430351393734795),(143,616566985978854322080910532802),(144,972894078214807688),(148,2271899778577775211286597128749090),(151,12550799533),(157,7342831512045101908374905134899216),(158,114363101438023),(159,14905419600110310195234),(165,136905372426408),(176,10603716638),(177,62481017786297585044886326282075963464),(183,2170465435547780508135207559380998),(186,1116979576859156510),(188,1013427025824710702),(189,131956429144110),(190,792729753295634571),(193,75264524646614665025421484),(194,16712007861),(196,4237642502641024136902981601790237691821367330),(197,14020102016151365050397),(198,34714588992007733638362148760872782241240764186690),(199,1121528813870096557),(200,614091106010991057464523587752),(202,8265069165717538734161),(203,1080977169931051089),(206,123157852946525),(218,931004058040897553765512183836),(224,136905439977703),(246,16712081595),(247,134704738558132),(248,316946806048744553038219698190),(249,8892344068353730928655),(261,12987052816778924646425),(266,299617157098853710880727302224),(269,12987016787981905682449),(271,111829918476951087208980562),(278,36574286124851435380383769),(279,1085496164869308585),(281,299616552599090953313529094192),(284,1468229558448218118),(285,262473514573395310948597170186),(286,72846267142964446716297368),(291,34156102444226650631823389),(292,62481017786297585044886326282075963469),(293,34156139337734042256015377),(294,36574286196931022201487422),(295,8892384612849704247497),(306,8301971695704533745808),(307,14020070494802264154141),(308,1630361895557636173),(311,8412670172896100368519),(314,8117553796213210562703),(315,1035941177416278150),(316,136355684073591),(317,1878035133433618458),(318,279798327856941718981478326286),(319,11693362450278240549535038001344704704110951391261),(320,20106906193155948122819845280967663633),(321,16711999704),(322,36574249303445074409414716),(323,75264561576132710451806408),(326,16242262243),(327,16711819465),(329,104575662488404121520398365),(333,15638257874),(334,131957033582792),(336,68917073725758914401157277),(337,1085496168627699915),(338,12175256455500821782538),(339,1657386792460615728),(340,127008895525006),(345,2292182181531633852519286414000145),(348,981897982156300426),(349,1053962173263995018),(350,1711434386572542012),(352,136355684065397),(354,111230362982076263191945324),(355,14020102020549747367996),(356,136355213410394),(357,41377130308687115975819869173173698607),(358,126457931743366),(359,316948316837003123958430908442),(361,986394981693505670),(363,1116991675178483832),(370,1711429987989159996),(374,279806790595928940866865324046),(377,14020102020550821240892),(384,70428415436174596618125454),(385,15503917191),(390,113811198828682),(398,13688060625574446301264),(399,1008926719497068587),(400,133606837706953),(401,136905439895739),(404,8892384612849033011345),(408,1085496714558021774),(409,1360190445720035342),(412,8265100726655300206736),(414,9150675030637351862389),(417,981863890114289680),(418,13023977838920633810992),(424,316946806048821131826755403793),(425,1089990970819895442),(426,8855274904080005603375),(427,8855419025868774957083),(429,104576031414278396255133725),(430,72846414748459278496555184),(432,38689980141206370246942767),(436,1558295504352436253),(437,1117025764601946224),(438,136905372786875),(439,279806791223253363306877280273),(444,127008895361196),(458,136905439969510),(461,16711803081),(462,9187568551774012268712),(464,3984933617467858059293),(466,1117025762320244814),(467,9187505488733100589209),(470,13577312603838975057999),(474,75264044999737504878420162),(477,125356876333224),(479,32644945066125572801159182),(484,2596388618048149606725836469411854),(485,16712007905),(495,10551893428619366842385),(496,711647911263723535),(497,15237587128865224638526),(498,7140022271288466143711349229428761),(502,14020070494803673833564),(503,1360184398406082574),(508,5030631863651944897905192742879292),(513,927828394320977935),(519,15503917257),(520,12765628834200219279389),(521,16712089832),(522,1094503917638443206),(523,16242229475),(524,16644907207),(526,124804368777350),(528,279807395206457740615961870370),(530,15369625702),(533,1950108670591721501),(535,1085463729074946190),(536,4464630031478080127036),(537,13289087122),(543,134706416484532),(549,12550791341),(550,299615645646399760565159534609),(551,68917073748282960992862402),(553,104575551798932480008347677),(554,1878065923585106018),(555,34156102421708652494954522),(557,2596448045517486203315688227454990),(559,1058460275534569670),(562,1080992019110232232),(563,1117020816129196200),(564,134706416476340),(566,13651122103080490721383),(567,8929151952371149840465),(570,8929260061855977717894),(572,1090003059340124272),(573,1482928),(578,34156102444226650631807002),(579,1876088),(580,1117012564825276509),(581,1085495068646301872),(582,132506655146185),(586,62478746438708274690195847138108907536),(587,1026940026213752974),(588,927837191353647150),(595,16711884895),(602,136905574187238),(604,12617900201),(605,616568195199875894981376540872),(609,136905641320681),(611,16443400378),(612,9150679567226287898831),(620,12987016787982040104977),(621,9150670557278186635437),(622,1035948324644085894),(624,62478746433753490595119764931848126520),(625,1089997567486255182),(632,8892357580805304344770),(633,1715933587616432176),(636,4169446096401391386672),(638,9187582057624823808198),(639,11585037213481465929757),(651,86871954931736),(656,69288362304750345027323214729816006682),(663,1909596618668884030),(669,1950117466483327023),(671,134706416525492),(672,1121528814004633787),(673,136905439903924),(675,15089733908562725388294),(676,15089887040847405711394),(677,15385435771892159299610),(678,3481969),(679,1292567181137403918),(680,3547451),(681,1906774311216278323433512003518490),(682,111225898279992691517685777),(683,316946806159501596269281148945),(684,123159933321309),(685,3547409),(686,316948317538137043440264265745),(687,3514653),(688,3547421),(689,3383583),(691,35969786294545371128881181),(693,38689980082641980958654478),(694,1292603469719126078),(695,9187568551774012604585),(696,14647165183078376472610),(697,102814941134878),(698,10551947471814895312910),(699,1945625415687847998),(700,125356406612143),(701,35063018219417648874618928),(702,7600896314770914394139),(703,3383599),(706,3481903),(708,3947882487940049657870),(710,127558852821199),(711,3383611),(713,8929260061855977717903),(715,981870486714032187),(716,9150670557827808231599),(717,711654507125628958),(718,15503917263),(719,711649014735487006),(721,8892357587952331268290),(722,14942313105852063088706),(723,1035908187906162790),(724,1080944184179867760),(725,702641815480746012),(726,4280081525947423490077),(727,316948317648898574874971881534),(729,1116972981198831736),(730,1532080),(732,990912328639266963),(733,3023183),(734,3984933620767533785117),(735,133055538430163),(736,3514703),(738,16711065705),(739,1666447868523610227),(740,1053922586415644778),(741,8855274911783164182555),(742,3383643),(744,15827729787694709161998),(745,842259998247198750),(746,3514715),(747,32342123337931203065126926),(748,11585037195888474431514),(754,8855148803289835233310),(756,531478088451293246),(759,3023207),(760,1121529364296925353),(761,3449191),(762,7140022271288023457899419850752092),(763,12987084341976450662429),(764,132506655162555),(768,124524082295753612439453713),(769,2596448045517006533923277111803918),(770,3481963),(771,810742502202212376),(772,7600761199081552486428),(773,134706416484541),(778,9187577552375861838018),(779,133606166716623),(783,16174768301),(784,1053941280395296874),(785,1589835547433394274),(786,102266259095598),(787,136355080093864),(789,981870484633411611),(790,16617053857906804222989026431294783517),(791,132505044336841),(793,708167594684214037983493611534),(795,614091105900292577526392905928),(796,614091105900292577526392914120),(798,1715941834691952702),(799,98967590600824),(804,1414180314934632477),(805,38689980096170376120893502),(806,38689980181746465756643390),(807,1891582220159402046),(808,136901278662824),(809,38689980082641980958621710),(810,11142189238979213516817),(834,11745468558),(839,38884340828268089648054880124486803470),(848,16443654356),(875,16309346511),(888,8265123242997524987979),(910,981864992377716826),(916,1089970077414260850),(918,1085489020191482032),(968,8264925050529462878257),(969,810743601982406702),(970,1612353544764842051),(971,1612353544764842019),(972,837768498281513018),(973,711654509138894875),(974,13208413754460270772294),(975,3383655),(976,9150621011627119288416),(977,9150621011629736509529),(978,9150666047626010296409),(979,113260301639771),(980,3449209),(981,3088753),(983,13872496542763753201752),(984,240188780735828487737130082321),(985,1909591120775200827),(986,1860057022767808574),(987,32342123247851515010080785),(988,136905372664009),(989,1589841045125578814),(990,38689980096170375852458046),(991,1008905284121591904),(992,36574286196931022469922886),(993,2892091),(994,8855473062466563088465),(995,10551947470166701629457),(996,3481959),(998,74962256293719262832951494),(999,932332543839166510),(1000,279806791001833873881163767822),(1001,1085496168627437740),(1002,35667481124734560054673470),(1003,3547423),(1005,1927611017178366014),(1006,11585037197538614534191),(1007,4722897959306748452890),(1008,10603716655),(1009,9150287705671201398812),(1010,131956428775520),(1011,9150566928848098377817),(1013,129206845071506),(1014,102265252479034),(1015,73148646153818941439819930),(1017,132506722082992),(1018,133055537889415),(1020,292188005373780471724066078737),(1021,62266099893248066233385094),(1022,11179150281119902154766),(1024,86441664369580860888006673),(1025,708130115585585138058687406097),(1026,3514721),(1027,16175112368),(1028,8782877617357913236544645125849102),(1029,8929260061856380600488),(1030,2842939),(1031,3416379),(1032,2580767),(1033,1062978720112394410),(1034,1008886590141939808),(1035,316949224417054769039853207608),(1036,2028448957264014187371642338213922),(1037,127007553347786),(1038,67705712620638843091812430),(1039,878304192523108507),(1040,1089984367642452046),(1041,1089999760805240938),(1042,2596440617272824533274312479211590),(1043,3547439),(1044,1950092726733496334),(1045,3416445),(1046,3514655),(1048,15827882929327721644112),(1049,1089950282781990928),(1050,932341891634380959),(1051,8929260063506050695336),(1052,1589804756543856654),(1053,14698610835),(1054,35667481124731261519618090),(1055,102816082550923),(1056,195),(1057,12987016787982040129553),(1058,16174776495),(1059,9187568551774012604596),(1060,3383631),(1062,3416411),(1063,127007553347726),(1064,136351321169966),(1065,1121528814004191366),(1066,111225898316026438285582384),(1067,16644833409),(1068,986402681496125579),(1069,102266259619903),(1070,927837191353917486),(1071,1117012564959494239),(1072,13208413757209720971334),(1073,1117005967889727583),(1074,72846193360509896266252482),(1075,9799024774),(1076,927821796849270862),(1078,8929278060856559296542),(1079,8634085096041432768608),(1080,1661893141269823547),(1082,8265123215508995563547),(1084,74962293209726508034556072),(1086,8486340030308973068315),(1087,2040037),(1088,132505715417264),(1089,131957301846188),(1091,36574249303445074409619530),(1093,3383667),(1094,911162559004915608981729017904),(1095,10551947481162623344671),(1096,747748124781706381278927118353),(1097,109411771653779054783848495),(1098,3416435),(1099,3088755),(1100,316948317648817507882454466620),(1101,5801348568476083368658189708673071),(1102,38689980082641982099677198),(1103,8043708243427744768027),(1104,86867861291024),(1105,837768498549981329),(1106,8892168412026285400220),(1107,132503634780316),(1108,9150639005139001606187),(1109,1089956879381831773),(1110,1769607),(1111,614091105752709596294837280936),(1113,111225898279992692725637137),(1114,74962293182682366792278184),(1115,133055068455092),(1116,986394981693612166),(1118,729171),(1119,136903694909627),(1121,103915594293390),(1122,126456924520550),(1123,1080992567254687822),(1124,3416427),(1125,15436759246),(1126,94904624852841818969464863),(1127,16175136941),(1128,47524079416921671912502485365801050159),(1131,1085491220020134095),(1132,11585037195888474447901),(1133,777501306705948902544131424303),(1134,1026944424193155276),(1136,15101190345),(1137,1026944423991804107),(1138,2431061650217936684718775286972204663517347887),(1140,37222562414916884102043174693639684143),(1141,1720455),(1142,316948317538182079435732664368),(1143,1080963428250927248),(1145,74962293209726508034818248),(1146,1026944424662892738),(1147,14094557319),(1148,39880612792955149529426225557554839566),(1149,120410684514446),(1150,8412728729038447247554),(1151,8855364976073895190575),(1152,1008901984646578222),(1153,47524322924691855586526016936161525807),(1154,1085491219147604166),(1155,47524322924691855586526016935154671630),(1156,4868238866329340970683740094455835),(1158,316948316837003117360555745297),(1159,8892339553209232359576),(1160,1080962878159519856),(1163,38689980096170376120959038),(1166,9150422813660022513722),(1167,7140022261010161706786314215211100),(1168,1116978477548707933),(1170,104575551798932479471247389),(1171,1080949679992873053),(1172,8892384613399460028624),(1173,7140022264638931450027757563289694),(1174,10551960980964509982742),(1175,15503868111),(1176,72846488427326089177825432),(1177,7674777888649368551568),(1178,114363102093451),(1182,126455716888710),(1183,1873567821649920062),(1184,38689980096170375852310557),(1185,8043708236831480209423),(1188,2596448045819939095722619451408464),(1189,279806791223118239372922839057),(1190,16712098023),(1191,123709823844433),(1193,990912328638873675),(1194,1085491219147604103),(1195,16174776489),(1196,14094483545),(1197,16712106209),(1198,136904298954960),(1199,1117025758159495184),(1200,75264561580613768077230248),(1201,133602341011519),(1202,41377130306208515814227055296096960656),(1203,136903694917843),(1205,38689906381259372707315772),(1213,1441853),(1214,1720391),(1216,16711950546),(1217,15790989454375851376702),(1218,8634058125577939419334),(1219,113647623803040771750133848),(1220,127008090243279),(1222,1085496168627699916),(1226,1094501717541298383),(1234,16309076115),(1250,14698610901),(1252,136905372786904),(1266,132506990485680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0436884e50bd1 0xb12013c51106da 0x146417284cd0426 0x17842ee854d1056) (w 0x4b434d83d307fa 0x174c06b40678906 0x19c368817509ca 0x9c3668483017e)) (q (w 0x1b2c28586cf0fc2 0x9e00b80130a1e 0x19e26685d30a31 0x15341d6859d0d7d) (w 0x1b3424180670c86 0x1414281844308b2 0x9c1c0838d0da2 0x5c009850f0d96))) (q (q (w 0x19e2f48572804f 0xe7205fc0f50295 0x1b4428280bf02d2 0x13a40338381071a) (w 0x142c36780270d92 0x4e00b80130fc2 0x91c00bc12d0cf1 0x9e34a894b0cae)) (q (w 0x1f84060c6810d26 0x1984123865881bf 0x17620a2c4830496 0x4ac2e586af01c2) (w 0x1ab2070c7130f0a 0x1b7c3b6812b0022 0x19620ccc7110e56 0x6f44848661090a)))) (q (q (q (w 0x6640958133028a 0x1ec434440e181c2 0x9c0ec85090cae 0x9e2838693046e) (w 0x36c1fe87c30411 0x14243444145878e 0x9c1098145036f 0x1f84340869302e6)) (q (w 0x2392013c5070026 0xfdc28485590dae 0x6cc099812b0fc2 0x1f744814145846e) (w 0x179c3eb85510dae 0xfdc095855907fa 0x5140cc82130fc2 0x9e2848507004e))) (q (q (w 0x17426c81bd1071 0x1dc400886ae828b 0x666389872f0dc2 0x19740ddc0110cb1) (w 0x51433086630cd6 0x516099812b0332 0x54c0e080510fc2 0x10ac33c4051804e)) (q (w 0x195c1fe812d0bce 0x1a0434483c70f62 0x100c48341d38fc2 0x1a7c067870683ab) (w 0x752100c1130c66 0x179c3eb80a18142 0x684095855907fa 0x4c28681d307ee))))) (q (q (q (q (w 0x143400981d30266 0x133c1e380d683a7 0x1a5434b868909ca 0x1f8400981450d32) (w 0x9c286805103a6 0x233c01b87d280a3 0x18a441384f50886 0x133c27287b50aee)) (q (w 0x1a4c0b981c10d32 0xde3f086810d2e 0x1dd438a80110d61 0x35e27287330dc6) (w 0x196435688910d3d 0x15dc48b882707a6 0x5160d980af01ae 0xbfc02789870961))) (q (q (w 0x245c3de862907a6 0x51405780d70f6a 0xdc0e0812b0266 0x14401380130fc2) (w 0x9c07080c0804f 0x9e3f0801300a2 0x129201bc0d7015d 0x170430782e9005a)) (q (w 0xc1c0d385870afe 0xdac01d83a500d2 0x15942a58236805b 0x5cc3db88030366) (w 0x132c1bd405181b6 0x35e01380c18702 0x158c41585db0319 0x3861e388030aca)))) (q (q (q (w 0x195c096827f0fc5 0x133c1c1838901c2 0x1a0434b86990d12 0x1f84346867d0d06) (w 0x20b405040e18936 0x4ac3f081a10fb6 0x38409580370266 0x2724009846b0a1a)) (q (w 0xde06b80270702 0x1f8a050c05d0351 0x28432b812d11b2 0x13942bb88270aa2) (w 0x1a5c34c869302e6 0x272400987e10d02 0xdc06b80270702 0x8c1a3812081c3))) (q (q (w 0x4ac181848d06f6 0xa3428980e10266 0xe0406b8153006e 0x6844b24037804e) (w 0x3860a9812d07ee 0x209c02e81bd034d 0x4b432b418d8aee 0x1a64272818d03a7)) (q (w 0x1f84283869701c2 0x38600980370d2a 0x3840c6c0110cf1 0x1a3433e86830d02) (w 0x7ec11b40e18026 0x2dc0f441d591de 0x103c05887eb0046 0x54c1c0830306f6)))))) (q (q (q (q (q (w 0x24842ae8676816f 0x7dc06442038f1a 0x3820fbc1e90046 0x4cc2838027016e) (w 0x252c32b40b781c2 0x38634086950d26 0xdec13680b103ed 0xe04070830306fa)) (q (w 0x4cc06f40e182a6 0xdc05b80d701c2 0x9e00987e1004e 0x1a24274856d1005) (w 0xde283850d0d2e 0x6f42aa88290c35 0x195c01b8690816f 0xde00987e10d02))) (q (q (w 0x74431f81f901dd 0x141c07a8961046e 0x21fc42340d789d6 0x35c283839481bf) (w 0xde01381a1006e 0x1a0c3408011002d 0x4cc00bc68d0cfa 0x22ca01bc013006e)) (q (w 0x143434440d7888a 0x139c3ed882d0116 0x1a6432b869100ba 0x38600987e10d02) (w 0x28e1be80a306f5 0x156448b80ef8702 0x141c28682790256 0x3843f083f70342)))) (q (q (q (w 0x232a01bc027006e 0x740ad407b80f6 0xd240b3812081c3 0x1a340c6416786f6) (w 0x5a0c6c6830cfa 0xdc09980370026 0x195c02881b6802f 0x5c34986810fc2)) (q (w 0x74a01bc12d0026 0x13a42bb88270142 0x5cc0c680370d2e 0x1f8434086930d22) (w 0xde01380170026 0x19c4339848310a9 0x286095803680a3 0x1c9c3b480110d55))) (q (q (w 0x140a0c6c70f0dba 0x1ee1cf807b098e 0x6de01381a1006e 0x1b6c39180110d51) (w 0x74e0a687990836 0x5240e888af046d 0x2840db81e103a6 0x6ec3304149804e)) (q (w 0x35c3cb87950cd6 0x17cc0a48199088a 0x139c3da864f0c1e 0x6343f081b7015e) (w 0x1c20a4c0270142 0x2840a4818d8286 0x11b20a4c0370266 0x6663c5878508f2))))) (q (q (q (q (w 0xbca0dbc4831045 0x1e043be81bb899e 0xb2c0ed41d38efe 0x51c0fa8501046e) (w 0x6840c6880b03f2 0x76e0508149004e 0x7d411b80ef0289 0x6840ed818d1016)) (q (w 0x52401380170fc2 0x5e01b81330142 0x9e00b80130a2d 0x154c14f86d70d7d) (w 0x1b2c28486c10f36 0x1a6c1e982190a0e 0x141c3658173004e 0xde00b86b90fc2))) (q (q (w 0x1b42050c39f0505 0xf4c10c80a10862 0xdc36780270d36 0x1ae4009867b0fc2) (w 0x59c03d4037802e 0x4c33d81a1073e 0x1b44273836080f7 0x1ae428386cb00f6)) (q (w 0x9c34d82190d92 0x1ee00b80370d72 0x1334281838107f9 0x864218851d0da2) (w 0x18ec013869b07a6 0x1ec36783e30bb6 0x5c35c80370d92 0x6f41a840178fc2)))) (q (q (q (w 0x24b401286a4804f 0x5cc087820c806f 0xc8a01bc633006e 0x1a4a03dc0170a16) (w 0x19e41e9850f05ca 0x8dc31d8213044a 0x1a5427481650f6a 0x142c05f8697073a)) (q (w 0x1f8434c807b0d22 0x17e203dc0170026 0x120c32640ef890e 0x4bc0d9802c821f) (w 0x121c3f08379005b 0x51600b850f051a 0x51409581330405 0x142c3f080ef0142))) (q (q (w 0x5a077c01700f6 0x15bc1ce41458a16 0x52600b887f017e 0x1acc03185110eb1) (w 0x1b943bc82790f1e 0x4ac0a281490e6e 0x3bc03d80170fc2 0x3be272889c80c7)) (q (w 0x195c02e850b0d2e 0x89411b812d0366 0x84c48786948293 0x133c2728431021e) (w 0x19e41e9850b0d2e 0xfdc28786930292 0x4c03180170fc2 0xde430f802c8293))))))) (q (q (q (q (q (q (w 0xa343f084e50eee 0x143c03184eb0a16 0x100c1f7402d802e 0x83c0998271046e) (w 0x245c413838106fa 0x14442ac87e10aee 0x5c0a4812b07ee 0x24f411b402d805a)) (q (w 0xe041be820f003a 0x6842888559122e 0x52409587e107ee 0xb40a28279002e) (w 0x692016c06309d6 0xc5c49340638ffa 0x18a448b87bd092a 0xde20a2c2790f6a))) (q (q (w 0x16ba0a4c61f0d8e 0x21b40ba8067117a 0x52436480bf09d2 0x142c36787e10a1e) (w 0x1b22033c02d002e 0x139427486d10142 0x19c36683170c96 0x1f84095869b07a6)) (q (w 0x4c33d850b0d9e 0x4cc016865b002e 0x4e01680130cf6 0x9740194017823a) (w 0xb60f084cb029a 0xb446784cb0535 0x141c1fb8091129a 0x246030858880cf)))) (q (q (q (w 0x232c1c98841023d 0x131426584af0a06 0x18fc0e88237033e 0x141c0f084eb10fe) (w 0x3ec08c40a180ce 0x56c07dc0030032 0x47e0f388cb069a 0xc8423388cf0059)) (q (w 0xfdc0d080a1023e 0xb60098067023a 0x78401681411149 0x1962016c013023a) (w 0x1844a186610c92 0x2405687fa80cf 0x6cc11b81f503d2 0x209c2a88067034e))) (q (q (w 0x68448f83a50bce 0xfdc2ac801302b2 0x28605887ea80cf 0x9c4497837d06c6) (w 0x247c03387ba823f 0x143408e8559023e 0xfdc009802d0382 0x4a42fe82488293)) (q (w 0x7f410e85190a92 0x16c41587a903fe 0x133c2ee85df045a 0x1c5438b891d0416) (w 0x1a0436a870b0d3e 0x7040a4801f0a56 0x11ac286811d0ab2 0x4c216849b07ee))))) (q (q (q (q (w 0x13944554129805a 0x7d419941499242 0x179c0f48167904e 0x684043891f0012) (w 0xd3c0f4418d80b2 0x1560a9892f00aa 0x5240f481670aed 0x154043818d0012)) (q (w 0x210445c811900b2 0x144c08e81590342 0xb409481c10026 0x26402c811880ab) (w 0x58c01083131172 0x152411b85fd0366 0x84c10e855b0f52 0x179c2ef81ff03fa))) (q (q (w 0x133c105822d00b6 0x1c5438b891d07a6 0x1c2c38186610d3e 0x7c29586810daa) (w 0x144c08e81c100aa 0x4c21681590252 0x3ea010c02d0936 0x229c405815b03be)) (q (w 0x4c0d0850d023a 0x182202ac021005a 0x16e48b87bd07a6 0x234465859311f5) (w 0x77c28084a90a26 0x202c0fa823703f2 0x4c0d0811d114e 0x3ee1e987e2810f)))) (q (q (q (w 0x1ed42ed805b123e 0x192c07d87bc8253 0x9e4094808d05fe 0x133c311820a81f7) (w 0x1c5438b840d07a6 0x1a04388870f0d3e 0x21c13c80fb003e 0x474453880b03be)) (q (w 0x15401680130342 0x120c22640218042 0x12942e285ac805b 0x19c43568219037a) (w 0x1f7202ac7110f0a 0x14ec0d982370426 0xf4c1b740878aa2 0x21c330869f0e26))) (q (q (w 0x153402a8087832e 0x65c20085e70bc2 0x19c418b805481f7 0xc5c35740558f0a) (w 0x13b428e41638cb2 0x1e2401383d30432 0x1c443c286710d5a 0x20ac2f3805b010e)) (q (w 0x16e0cb84010bba 0x16a043c5090991 0x844a680870182 0x155a02dc0170a0e) (w 0x1a7c38981bd07a6 0x59e00f86610e22 0x84283801700b6 0xc601880fa80b7)))))) (q (q (q (q (q (w 0x131c47b807102b5 0x7840108031096a 0x141c02d81a1002e 0x245c27383f88063) (w 0x1f140b183d30432 0x1abc0de853a80e3 0x1df207dc6590d5a 0x8641fc87dd09ce)) (q (w 0x179c2a880fb07a6 0x1c603884010f7a 0x1c4c38b81bd0059 0xb634086610e22) (w 0x1f9c149880d0c91 0x1f8c1bd833f069a 0xc401680710702 0x141c02d80170042))) (q (q (w 0x8400b850702ce 0x104c021829a8063 0x19c09440438062 0x10c00b8031023e) (w 0x23bc23d40438a1a 0x35c32b405b81be 0x1e8c3d2854d071a 0x9e40a2852f0406)) (q (w 0xfdc0d0804300b6 0x10e00b80310042 0x19e2a181d50a01 0x1b5438b891d0501) (w 0x110c033801f0e16 0x86c2f0854d094a 0x1c4c1e98317037a 0x7c330869f0e2a)))) (q (q (q (w 0x9c35740718342 0x1f7402a411f8cb2 0x179c2f085510a9a 0x1561e9821907fa) (w 0x15433080270e25 0xd9c27e4027823e 0x140c0ea843f087a 0x19c22180270702)) (q (w 0x1c4021828d0342 0x9e0188021002e 0x245c3de83d302c5 0xfe40db851e80ab) (w 0x20ac07d82190a3a 0x5241fe85e70bba 0xb6016805506d6 0x9c4289818d05a5))) (q (q (w 0x1f8c1e9884106fa 0x564013802d0702 0x5c03880430026 0x4ea013c0210062) (w 0x1e942a6860501ae 0x514015852f0f46 0x10c013805b04f2 0x84018801700e2)) (q (w 0x4c09283f70342 0x860ac800e802f 0x5a013c4cf0499 0x1a8a00bc0130246) (w 0xae35286ad1126 0x1d62016c0770551 0xc638b86b30c92 0x78c12e83530065))))) (q (q (q (q (w 0xce288861f06f2 0x4c2858123017e 0x26a021c3f7002e 0x7c1034015802a) (w 0x16e00f820880ab 0x1922038c01f0409 0x95c127409b803e 0x35e3b58578817f)) (q (w 0xf8a07dc01f0acd 0x14dc42a411f803e 0x4ee1f588428253 0x1502037c01f00dd) (w 0x201c43c4145884e 0x59e00f82ec8293 0x154a0c6c01f0c65 0x24242f241a5803e))) (q (q (w 0x70609b801a836f 0xb3a0edc5351131 0xfac1e441f7803e 0x81600f85208407) (w 0x23a2103c3f10c05 0x58447c4209803e 0x66627381988417 0x60a106c01f04f5)) (q (w 0x1f844044183900e 0x86e00f868e842f 0x1f72116c535058d 0x7c4664235803e) (w 0x91e29988ec847f 0xce20edc3eb03b5 0x75c0ad424984aa 0x83c08c82370032)))) (q (q (q (w 0x5c021824f8422 0x1dfa021c1a10026 0x12520ccc78d0332 0xba44634257862e) (w 0x128c221844104c2 0x120c338425d894a 0x98e25284a1062e 0xba40ad825d0e8d)) (q (w 0x8dc13081b302ca 0x21242a6820f0866 0x16414685db0bc2 0x640078077032e) (w 0x49408c884103c6 0x65c288892a832f 0x46400c800f00ee 0x78c09181251082))) (q (q (w 0x3c43fa80e880ef 0x143c03b40e9822e 0x10ca03bc1e301d2 0x1dc03380df087a) (w 0x68409281dd03c6 0x142c02180170026 0x22dc4654013802e 0x19e24187608087)) (q (w 0x20ac04b810307d9 0x15ec30d86110ab6 0x6543fc80610946 0x6843c886690e7a) (w 0xaca03bc483099e 0x129426b84d503fe 0x3a627a84fb0942 0x13fc078c5090e99)))))))) (q (q (q (q (q (q (q (w 0x40e00f85770aa2 0x1b020cbc7610e12 0x1434018425d8136 0x1ae427f86c08063) (w 0x1562136c50b0a12 0xf144a7427b8a12 0xa06288866684ff 0x1ba141c21900dd)) (q (w 0x2ca037c05d037a 0x120c094860f0f3e 0xa2604d874c8167 0x10c2149c4f307d9) (w 0x15340944297879a 0x1c1c1e6869e8567 0x1d942ac8430857f 0x1742ba42c58ece))) (q (q (w 0x19d43ab86b1058f 0xb5a165c7e10d9e 0x1ca2167c2230442 0x1d82169c2230442) (w 0x5ac2a142e18a1a 0x20b40c6416b8286 0x120c09442eb8fb6 0xc0e185816685db)) (q (w 0xc1e3b083610e11 0x1bda184c0d308ad 0x437f86f9050a 0x1eba188c6fd0df6) (w 0x1daa189c1290f56 0xb043bb87730466 0xc861dd876f0776 0x1d943b180270ebd)))) (q (q (q (w 0xc8e10c81d2804f 0x99e33c82670d2d 0x1d52199c38f0841 0x88c3c943378a1a) (w 0x522111c6250442 0xe8434f41918322 0x8a19cc01f0e12 0x4b43554023814a)) (q (w 0x2963de89410f8a 0x9fe3ea827f05c9 0x1d8c2f485090ea9 0x296052875e8677) (w 0x20e09a81230105 0xd360c585090911 0x211445388b50321 0x5a40c84351839a))) (q (q (w 0x1e8405943638fa6 0x1d8c3af87670ec2 0x19c21b6c2790eca 0x1b421b7c89d00ba) (w 0xe0e3f08677121a 0x1f84366890d0ce5 0x19bc48686c8870b 0x2cc36543898fc2)) (q (w 0x1114028890d0d9e 0x183c1c183850712 0x49c09b87e10f6a 0x2ce13c801306da) (w 0x1be4119c4cf0465 0x437f86f70dfa 0xdb60d980b30df6 0x49409387910ec5))))) (q (q (q (q (w 0x1d8c0dd87608707 0xbcc33841bb8eca 0x4dc0cc81bd1066 0x18ec05980130376) (w 0x1f8449f88950f6a 0x6f433b438584f2 0xe143b3878d026e 0x2cc11b82130706)) (q (w 0xc42059c36d0026 0x2ce1b680b312f6 0x1d9c26787a1102d 0xc4613c87650ec6) (w 0x26427b80c709e9 0x186c309855b0f52 0x2ca04cc30b0aaa 0x252063c50b0a1e))) (q (q (w 0xdb642081e3107e 0x7240ee83210c7d 0xacc32143218366 0xa9c2f784388567) (w 0xbe417e82ff04c2 0x31c2258320870b 0xb3e0a782ce8643 0x2442190c3210b69)) (q (w 0x6cc06b862105da 0x183c0ee82ed8392 0xbca1d0c44b0f6a 0x53c3108911067a) (w 0xe8411b82130442 0x112c13c87b50c76 0x1dec0e483ba85e7 0xe8416782368743)))) (q (q (q (w 0xc84063844b05e6 0xb3e0e282ec818f 0x31e287850b018d 0x1e644888871059d) (w 0x1c3a167c1c50392 0x1c5438987110466 0x1e8c0524233803e 0x4a41318066814b)) (q (w 0x1ed430780a5088a 0x1c3c19186aa84c7 0x231c17f885885db 0x11140948555094a) (w 0x98c09882ed00a2 0x9e43da863b0c1e 0x5540d7800f0a26 0x6cc0ef81991082))) (q (q (w 0x24fc44a82cf0396 0x8cc0598279018e 0x1722131c0c70366 0x120c46382ff10b2) (w 0x11140948555094a 0x16dc1d582a485e7 0x5dc22485710a26 0x1284238830f02e2)) (q (w 0x7ac41e860f0c0a 0x1ecc24182470ff2 0x19dc206811f003e 0x1e0c38b878905ae) (w 0x1e3c37287790f1a 0x7240e581c504c6 0x31c05982790366 0x1c44142870e82ef)))))) (q (q (q (q (q (w 0x91e00f87150e26 0x7a4058897d086d 0x17cc222826383ea 0x66410982470c9e) (w 0x24fc31d889503a6 0x84c13c82470f6a 0x1124223881883a7 0x13441348171086a)) (q (w 0x146c28f847309a6 0x103431d87c90c0a 0x1e2408f87b30906 0x1de43c687830e2e) (w 0x74c3c786e50e6e 0x31c13c82370426 0x6641798050823f 0x183c31d889505da))) (q (q (w 0x77c09587b5127e 0x6cc13c82cf0466 0x144c0d781550396 0x31c08f80b302ee) (w 0x2bc09a876680a3 0x48c02886d10256 0x146063811f02ee 0x189442d80130fd9)) (q (w 0xe3438440b3803e 0x47e00f86810672 0x5c628f8509057d 0x1c1c15f82991249) (w 0xc2c382850905ea 0x10dc24f826105fe 0x190c2e6879f0a9a 0x58433081710c76)))) (q (q (q (w 0x1a7c08f8127026e 0x84c0a787990452 0x111402882cf046e 0x2cc00f87110906) (w 0x47e02881e1018e 0x19141e983171061 0x1a7c0b886610e12 0x4ac09981350426)) (q (w 0x47c0f082cf046e 0x7c38884830166 0xd5208fc051018e 0x84c1b08171025a) (w 0x120c09481b3046e 0x4dc284889a82e3 0x5c40098761024e 0x18ec30785770fae))) (q (q (w 0xc540e141718f6a 0x15c409f858b0b4a 0x9fc1c0805302be 0xb0c1158559030e) (w 0xb941af84450faa 0x84c28d84d70846 0xc5c1a140538906 0x24c0df80d4827f)) (q (w 0x19a4361874d02ba 0x4c409f87bf0d16 0x4ac114812d023a 0xb9422287d500a6) (w 0x78424182130a36 0x4a40d982370a12 0x33402a40538906 0x3560f082ce8127))))) (q (q (q (q (w 0x1b2a094c38d1281 0x4a43b081270126 0x1d82094c5770aa2 0x1a4c09a80830022) (w 0x1db43da85db0252 0x1d841c684d88023 0x4b409886930ce2 0x84c00886ad0256)) (q (w 0x14c38880d5046e 0x1e543cb81710002 0x176c307863b0be6 0x15dc3da864f0fae) (w 0x1440638445023e 0x40f080d68023 0x7c029c1b30a76 0x1d7c09886aa81af))) (q (q (w 0x14243a883c7079a 0x35c11b821305ca 0x7c2bb87b50c76 0x31c008870f0efa) (w 0x14243a8401180a2 0x1d7a06bc18b079a 0x4c4348866f089a 0x35c355812b025a)) (q (w 0x6cc24184e70e1e 0x47c0298646823f 0x139c3be870f0a56 0x1d7c1e3875080a7) (w 0xb9435581310a12 0x15206bc48301ae 0x47e387812710fa 0x17dc3e281330f45)))) (q (q (q (w 0x1aac08f875f0b7a 0x13643af41298e1e 0x4b409887a30cde 0x154440281290256) (w 0x84c06b86470c8a 0x1df42418053046e 0x31c00884e70e1e 0x139c06a401180a2)) (q (w 0x14ec31240538efe 0x15dc3c281b300a6 0x1dfc2738713003e 0x1d8c060894080a7) (w 0x152060c713003e 0x1abc06081270b96 0x1c4c00f85770aa2 0x4c43d2833a8183))) (q (q (w 0x8dc10980c10256 0x1c4c273801f00a6 0x14406380110efe 0xe3418b86568023) (w 0x29609880a480a7 0x16a060c34d0d65 0x1d643cd81b102da 0x14240e5812500e6)) (q (w 0x1bfc2fa83170cee 0x1e3400b89210b7a 0x35638b86b30432 0x1d9c09380930da1) (w 0x1c5c359821901aa 0x20c057876681ab 0x15443c680d5026a 0x30432288050c8e))))))) (q (q (q (q (q (q (w 0x1c5c3c687890906 0x142440283e48107 0x6cc153824b0c32 0x1e3433b83170906) (w 0x89c0a782d6815f 0x1bfc05782370452 0x4ac3b3807b0d32 0x1ee098812d023a)) (q (w 0x2be02e81270da1 0x443c4807b0105 0x4ea008c0c700a2 0x72c3308317068a) (w 0x1e7c13140518366 0x8dc10982bd0c76 0x1894286870700a2 0x111438a801707a6))) (q (q (w 0x216c1aa890c80a3 0x1ee33086b90c4a 0x20e40981ad05f1 0x1c1404182ad11c5) (w 0x1c34252855505fe 0x7fc19940838366 0xda427087af0682 0x183c30985cd0f52)) (q (w 0x1b5438084810106 0x1c4c3878445099e 0x1462041c50d0e0e 0x1e640f580830566) (w 0x1c4c0d981c50392 0x1eba041c4cf0e1e 0x1ea408284e1018a 0xaf432386410ac2)))) (q (q (q (w 0x33c04182370426 0x1ec2868707057e 0x4dc34086b90cc2 0x1443848135024e) (w 0x133c34f82790022 0x31c38787130e2a 0x20cc0ed866680a3 0x7c0b183170432)) (q (w 0x30614486a68107 0x20c1c6813304cd 0x156406083ff07fa 0x15dc2a880110a1a) (w 0x7c3da863b0bb6 0x8aa041c27900a2 0x98c11b40c18282 0x35604d8666818b))) (q (q (w 0x13da06bc0d30419 0x133c49680e90186 0x35c3ab86c10d12 0x3563d9854d01aa) (w 0x1a6c27b80c30049 0x6d402786790d4a 0x3140d980d4804b 0x1e543cb850d004a)) (q (w 0x1f5c3d987c9088a 0x1ed431485770aa2 0x47a012c01f127e 0x4dc01286ab0432) (w 0x15440418135024e 0x31c13c80110aee 0x19ca012c051003e 0x13e36685cb07be))))) (q (q (q (q (w 0x1abc21883cd066d 0x943c586af0432 0x141c0088051003e 0x4dc02740258022) (w 0xc5c10a404f824e 0x19842678445071a 0x1c5438786810e12 0x181c1c6824c80a3)) (q (w 0x71411b4083867a 0x14c12b40c38452 0x89c11b81b3094a 0x18940a780c30106) (w 0x1ed43148445002e 0x10840c4401784f2 0x7fc0fe838f070e 0x1d6c3458027099e))) (q (q (w 0x1e5c00b83110eca 0x1f24222863b0f2a 0x1ecc05287b50a9a 0x4b40958051003e) (w 0x31c01282790262 0x14342f48754802f 0x4c409587630f4a 0x1c4c00f82790022)) (q (w 0x141c0128017018e 0xc400840178022 0x7c13c85770aa2 0x9600b80c70e2e) (w 0x1d9c33b813b0591 0x176c0128131025a 0x1e3400882790f6a 0x5c0638717003e)))) (q (q (q (w 0x1da008c0110a0e 0x1d743b28021005a 0x4940f187610d4e 0x14ac3f08841024e) (w 0x67408740178026 0x1d843b284cf09ca 0xb2a012c0130a1e 0x1614416852f09ca)) (q (w 0x8dc0d981a70b0e 0x4dc2018511041e 0xec00b8025024e 0x5e008850f051a) (w 0xf541eb821d0c59 0x120c13e82930af6 0x264228830b099e 0x54c11182370366))) (q (q (w 0x19fc35b865f00be 0x4d40938137099e 0x1b4c37486ed0a56 0x5ec34e86fd0de6) (w 0xec00b86f90002 0x5e008850f051a 0xf7c012c51106ad 0x1b3433985770fae)) (q (w 0x1d8c09381370fc2 0xdac3a386fb0026 0x143c146803b002e 0x5e00881570022) (w 0x864272863d0375 0x9e35387650e12 0x15dc10b81b71139 0x8642c440518806)))))) (q (q (q (q (q (w 0x13943c387150d62 0x49c09b840300a2 0x4c146803b004e 0x1c2410c82c4804f) (w 0x10241be40518d4e 0xec23e82f500a7 0x97434d407784e2 0x1ec2bb82eb0aa2)) (q (w 0x147427685548107 0x15a41e6882b0a9a 0x1d5c0de82190aca 0xe9438a86b10596) (w 0x100c04184e512be 0x49c09b80770c4a 0x2cc013850d00a2 0x5c31280130022))) (q (q (w 0x1de0de8302804f 0x9a041c81100a9 0x15aa013c01102ae 0x172c366867300ba) (w 0x4c3b18127026e 0x55c389801f0c4a 0x4400b802706d6 0x1d840168208802f)) (q (w 0x843b1875d0e12 0x210409381250706 0x65c353402183ce 0xdc136869a804f) (w 0x4dc03d85091136 0x15dc3eb8551004e 0x9e31280130a0e 0x1d84066827b08ad)))) (q (q (q (w 0xb635387090d86 0x196c35f830b0415 0x1ee20186cb0bca 0xae35684830055) (w 0xc22049c2190125 0x1b2c34d86c1079a 0x223428c40998d72 0x15942b4882b0a9a)) (q (w 0x1c1c241805d0aea 0x1c441aa8661057e 0x86410d40a58d3e 0x6342b288c90056) (w 0x26405280870806 0x9c01681370a12 0x189400980210166 0x4400b85070a16))) (q (q (w 0x19cc4168800804f 0x1d8c2ec81370b2a 0x1abc3c285cb0d9a 0x8405980270e26) (w 0x141c28586250026 0x440ab8011002e 0x1a6c14b86c0802f 0x1ae434d82190d9e)) (q (w 0x9e01687628043 0x19a427287910ff1 0x1d943b0873d0ec6 0x4740bd87e10026) (w 0xa3401d8131025a 0x5c008850f0a16 0x1edc30b874c8057 0x1d9428387610412))))) (q (q (q (q (w 0x1f843c8805d01de 0x1c2436187630cd2 0x44098812d023a 0xac3128013002e) (w 0xae03d86cc802f 0xb638482090ec1 0x5e00b81570021 0x25c08080ff09f1)) (q (w 0x186c3eb855b07be 0x19dc0de830b054e 0x1acc36887e10806 0x1d2c0988127026e) (w 0x143c14687890076 0xc2043c6ff0f1a 0x44c4548565101e 0x3340de80af00c6))) (q (q (w 0x4dc35986d10cee 0x7c3c68131024e 0x4c3b380870e2e 0x18e00b80110dfe) (w 0xbfc14c881b0e95 0x2bc0b383bf00ee 0x19da03bc483037a 0x1e2438b8077026e)) (q (w 0x1d9c03185070a16 0x1e3400886ff0026 0x460088157002e 0x103422a4017849e) (w 0x1d943b0893f099e 0x2404031c0130ebe 0x9e400b807781c6 0x12f200bc0110a1e)))) (q (q (q (w 0x1b24367817510da 0x9e4287893f112a 0x232a043c01101c6 0x25e49f88950b8e) (w 0x2960eb81690961 0x6cc1dd890d0cd9 0x9e402280a50322 0x187c28780e30002)) (q (w 0x133c04b40b38022 0x2d626b80b4812f 0x2f405a81b902dd 0x1a5c35887870cea) (w 0x6a404b87330eea 0x6cc05382370426 0x100c44e86530226 0x1f6c41681350166))) (q (q (w 0x143c0008577104e 0x21c00880e304f2 0x8f200bc017024e 0x4c4112812b12ae) (w 0x1da00bc011002e 0x9e400b8137024a 0x254a00bc0110a1e 0x16bc23b80cb067e)) (q (w 0x154420681730bb2 0x7c49f88c90aee 0x14421883c505c2 0x1a9c00f84cf0432) (w 0x474384875f0eca 0x18940098279024e 0x38c031862480ef 0x21b4206836e80c7))))))))) (q (q (q (q (q (q (q (q (w 0x24fc44a84cf097a 0x1c5404986ce810f 0x6cc1c480870d62 0x229c40581f5046e) (w 0x38c31285770aa2 0x1e1c46c86ce810f 0x21a053c6b10e2a 0x18e03181370262)) (q (w 0x4b4043c7c70cd1 0x1d3403280510fae 0x2ce38486c30eca 0x202c02281df0119) (w 0x20b416588a7012e 0x18c28686250fb6 0x4dc09a813101c6 0x9e4031850d0166))) (q (q (w 0x4c008807701c6 0x1c5a00bc0170c4a 0x15d406687590a22 0x1f6c057882d0226) (w 0x1acc07186d10cee 0x440988127026e 0x5c37f80130ece 0x48c019401784f2)) (q (w 0x1160718033824e 0x17541ad810b0e79 0x1d342ac86a71306 0x18e36187650ec2) (w 0x1640f9884f0805 0x6cc403837880ef 0x241204bc61f113a 0x2d614c80b384e2)))) (q (q (q (w 0x21341ad83b30e92 0x1d5c2b283cd019e 0x1ac43c386cf0596 0x4dc03b809709ca) (w 0x143c288803300c6 0x4400b80450026 0x9c419282648067 0x16c4182823880c7)) (q (w 0x1bc42a3845b040e 0x44c08580d90e7a 0x194c3eb80bb017a 0x1a2c272806500ba) (w 0x1d943b0874d0cd2 0x4ac361871f0db2 0xcc098812d023a 0x144402280010026))) (q (q (w 0x4400b842d0a1e 0x4c28683068067 0x139410c82c50c4a 0x1c243b286a7003e) (w 0xcc3128013024e 0x14418f81f6808b 0x139410c80cd0e12 0x1c2436187650d4e)) (q (w 0x233a028c6250026 0xcfc115837f087a 0x6cc11b84bf03ea 0x133c49f8895113a) (w 0x29c071813700ee 0x19607185770aa2 0x19428682010041 0x1dc07187db105a))))) (q (q (q (q (w 0x203c0494021826e 0x33408980658aca 0x25e35887150d9e 0x1dc04b84e50041) (w 0x1140718051026e 0xcc3128011002e 0x1d3418f81a88043 0x15dc41688270f8e)) (q (w 0x38c272805d0fb6 0x1c2436187650cd2 0x84098812d023a 0x4401986250026) (w 0xecc05a874a8043 0x15d42b2884d0822 0x1e243ac8489019e 0xce359850f0a22))) (q (q (w 0x1594407803111b5 0xcc38b80cd0226 0x1acc07186d100ee 0x1d9c0988127026e) (w 0x5c01086ff0026 0x2fc12f40178022 0x8628683d907b6 0x1a9c3b084e70205)) (q (w 0x189400987090ebe 0x5cc3cd81f68063 0x1b2c36084e70432 0xce35c86c90d36) (w 0x1c1c34f82c70cc1 0x154444d8037008b 0x4dc3ed8577105a 0xde008812701c6)))) (q (q (q (w 0x1764028c8110f8d 0x1aac43e866f0ea2 0xdc273877d0e1e 0x142409b81270066) (w 0x142c31285070062 0x1f1c0784031802e 0x38c27387db105a 0x1c243af86c30cd2)) (q (w 0xc4098812d023a 0x5c28586250026 0x2bc2e840318022 0x1b4433b80cd0b2a) (w 0x49c09b86b311b6 0x1c5c3b3801f0262 0x189400985070062 0x114a018c0170a16))) (q (q (w 0x1bc42ea892f067e 0x34c27f81a50b2a 0x1d342ac81730432 0x47438486a70ec2) (w 0xce3128013024e 0x1bc44168329010d 0x86427f81a50b2a 0x1d342ac887502e6)) (q (w 0x1c2436186a70ec2 0xde01986250026 0xa6414f80b311a1 0xf342ca81a5105a) (w 0x5cc10c826d0f36 0x1ae434d86cb0d82 0xecc05a8704810f 0x33c2b2884d0822)))))) (q (q (q (q (q (w 0xafc34f8711008a 0x24c35640458e0e 0x17643524097847e 0x203c31580970ea6) (w 0x21c022818d0aca 0x189401b813700ee 0xde283803301c6 0x1f1c2b2880f047d)) (q (w 0x1b0c3b0874d0cd2 0xdc098812d0e12 0x189400985070066 0x5c018850b0a12) (w 0x4402580178022 0xce014814c8063 0x201c453835109b6 0xc40088017039a))) (q (q (w 0x73406183628063 0x124408a814c806f 0x5244038031006e 0x4400b81cd029e) (w 0x13a008c01702ae 0x5e389801f0262 0x204c17c819b1105 0x60415b80790362)) (q (w 0xec41ac823a8063 0xb4447940378766 0x261417a825304b6 0x6c1cc88ac808b) (w 0x1b041fa873a8097 0x120c189404f8f4e 0xaac2c982f680ef 0x10340798630810f)))) (q (q (q (w 0x1dcc16084450f5e 0x1dec3b5876f0eee 0x25e1c0801b11ea 0x1404b8319010d) (w 0x6c284804b000e 0x21e0aa827306fa 0x25e36383f50e81 0xdec1be834704dd)) (q (w 0x1e003801b11ea 0x29e36483f50e85 0x1d1c41088ff00ed 0x4dc01583f50e8a) (w 0x218c051801b0702 0x55442e80a70096 0x342015c509010e 0x1de36786cb02ea))) (q (q (w 0x21e36683f50e8d 0x23aa015c5110055 0x554002859311f6 0x16284802b0a22) (w 0x6c47b83bd12a9 0x15f42ec86a28057 0x1dc1fa87450e0a 0x69c2c0880f112a)) (q (w 0x14b409b81310806 0x189c3f981b30036 0x12c28480a702a2 0xac42e8097000e) (w 0x5540938511000a 0x1628681590036 0x1e3a883f30d91 0xdf447b8019092d))))) (q (q (q (q (w 0xae002804f04e6 0x12e36383f30e9d 0x1603e80050056 0xae2cf83f510d1) (w 0x1de2cf83f30e39 0x28e3aa83f30d99 0x1c1c333862b00dd 0x1be1f987530dde)) (q (w 0x2be37783f30d6d 0xfcc03785970e0d 0x6c09881370132 0x5f40a6406f815e) (w 0x1bc05140998af2 0x3e41a488dc80df 0x1e403740af8632 0x132c46e82af05f2))) (q (q (w 0x142c28381e700ee 0x2104002804b015e 0x6c09385090036 0x1bc26582cc80df) (w 0xcfc4ac406f800a 0x1e7410f84f504c2 0x19043cf888b0f52 0x103429485250c76)) (q (w 0xfcc36540af888a 0x2bc1f640b38ea6 0x1dbc160877b016b 0x1d2205dc7730eee) (w 0xfd43a240bd87ea 0x2f436740bf8d96 0x31619f821e817b 0x1eba063c9c5050d)))) (q (q (q (w 0x218c267821f112e 0x32e00d83810732 0xdda05ac4cf0169 0xfcc36740c5818a) (w 0x2b443340d18eae 0xdd41e180d5807a 0x23d415582f905ea 0x1f0206bc0050036)) (q (w 0xb042068887027a 0xbd206cc7770ede 0x35c074c2410486 0xe0428680d901df) (w 0xb04241894881e3 0x3ce22285250ede 0xbfc079884101f1 0xe441c0850d01e2))) (q (q (w 0x2b42d940f18036 0xbd41ba83c3007a 0x3e447a82ab05f2 0x14078877b0e72) (w 0x1dea01ec01b0722 0xbd4120844f01b2 0x143401e83b9080a 0xf600d83970702)) (q (w 0x2b61ba80d504e9 0x356005800d0b51 0x35422780f901dd 0xe44002803d0ee6) (w 0x35a01ec01b072e 0x113c07c80e90ed6 0xe5c01e876b118a 0x1bc002801b0722))))))) (q (q (q (q (q (q (w 0x3560d88178807b 0x35206bc52512d5 0x6c29281b3037a 0x36601e89c481ab) (w 0x35c10c81310d51 0x1c3416084450906 0x35e00d87730ede 0xbfc06b80d901f1)) (q (w 0x143401e801b0816 0xdda06bc06f0a22 0x97a06cc2450482 0xedc1bb826b0176) (w 0x6c1e283db07b2 0xe1205dc0d90a1a 0xf0c178804101aa 0x103415a834706ee))) (q (q (w 0x1e3c2d9867701f2 0xc9c3bd878d0f12 0x14a405d840b01ae 0x143403780050036) (w 0x2ee01e80d91076 0x10417680d509e5 0xddc1e182f101ce 0xc9c07c866f068e)) (q (w 0x6c292840b05fe 0x1df43b580d90a22 0x35615a877f0a1a 0xf641db802f04bd) (w 0x1dac2d380d507b6 0x20ec06c80bb0f06 0x1bc002801b007a 0x39410c86a2805f)))) (q (q (q (w 0xb8c14c83c30e0a 0x32c3e08887067e 0xf6267840d0702 0x183c130888b0189) (w 0x102c17f849f104a 0x2bc1e2851b007a 0x103426780b50906 0x2fc05e8863088a)) (q (w 0x149401780a7010e 0x1bc002801b0a52 0x37a017c50d0a22 0x3e44ad803d89be) (w 0x2be1db837a814f 0x129c063828f0816 0xbe037801b005e 0x2ee005800d00ed))) (q (q (w 0xdd410f845f0165 0x2182062c04f067e 0x222c062837f04c2 0x133c27a86290f3e) (w 0xe041c888f501f2 0x13c00d85290a4a 0x1405d80d10096 0x87a062c007088a)) (q (w 0x31e2928483063a 0x2cc287803108e9 0xcfc1a58077018e 0x3e417f8007088a) (w 0x13c05180c50816 0x12c00280bb0036 0x1bc01780d1099e 0x1bc05180c506f6))))) (q (q (q (q (w 0x101c00d4031805e 0xdec1b280a080ef 0x2d405980770143 0x28c0688031078a) (w 0x1e037802f000e 0x23844ad803d050d 0x217c1cc806f009e 0x1f4017801b000e)) (q (w 0x18dc21382a2800f 0x26342138638805f 0x9ac47982d90063 0x2b417c403d808a) (w 0xc401783db120a 0xc940028399072e 0xbe28680070036 0x2634317842704bd))) (q (q (w 0x3641ed83d90772 0xc94286802f11ae 0x532017c0070036 0xc628581e1114e) (w 0xc428980a50775 0x23cc24784930262 0x23d41cc8325072e 0x2ec02580070036)) (q (w 0x1852018c005005e 0x118415083e706e2 0x1405d88d71252 0x116025801b064a) (w 0x96428184c50d41 0x12c192803d008a 0x1c01888d7005e 0xc446b80a10036)))) (q (q (q (w 0x6c09380070036 0x109c21484aa805f 0x6ac0d780468063 0xf6158847506c6) (w 0x1c01e83c10599 0xac005809711ea 0x142400d800509ba 0xb6c288802f009e)) (q (w 0x23d4479848f0926 0x1c4ae840b072e 0xac00580970036 0x14017804f09ba) (w 0xf6c47a80ae807b 0x1374015800b007a 0x6c0028097009e 0x14a01ec07d005e))) (q (q (w 0xbc01e832f04ee 0x1e002801b000e 0xbe14689a50839 0x55c1ae809d00c5) (w 0xaac22f802f0f9a 0x16741cc839711ea 0x9c417d8243007e 0x1400d84251036)) (q (w 0x1c12017c007085a 0x15f435188ff0506 0x2fc043807b07ea 0x34015403d8806) (w 0x55c24c40458016 0x4dc288803d807a 0x1c00d852d0262 0x6c093850d005e)))))) (q (q (q (q (q (w 0x12c03e804e8097 0xb6c023404b805e 0x6a40d9816d095e 0x13d431a8827034e) (w 0x3ac1ba84410886 0x218c294852d0a4a 0x23d4158838112ba 0xc400280450816)) (q (w 0x13c02580070036 0x1c12023c02f00fa 0x14e35f86a30126 0x14c1fa859b0d71) (w 0x1604407882b0a36 0x120425881b3034e 0xe41bf82dd087a 0x22420180470782))) (q (q (w 0x1494158815710ba 0xa3405e84cf0a5a 0x23d443181370a1a 0x13c288895d0816) (w 0x14017807d008a 0x6c02580070062 0xd3c15185b88073 0xac1a7837f087a)) (q (w 0x13c28680050072 0x12c003802f00fa 0x13c284801b0262 0x114010802f00fa) (w 0x12c018807d009e 0x1c002801b005e 0xcbc4e2825e8043 0x11419588f5009e)))) (q (q (q (w 0x6c1928097000a 0x14b401e402b8042 0x1434288802b000e 0x6c0e08131009e) (w 0x3641a380f8805f 0xa3401d83991312 0xac010801b0a1a 0xbc003842d084a)) (q (w 0x2ec47a859c8057 0x10b400284250056 0x840178319000e 0x1c30b802b8036) (w 0x23d44ca4031805e 0x109401880bb01f2 0xc64003842d000a 0xac00d8021005e))) (q (q (w 0x12ec281400580fa 0x6e15d82fc800f 0x1b44010c5310021 0x14cc3c6402b800a) (w 0x14008802f8a62 0xe642b80108063 0x14c4008c0050021 0xe600280388077)) (q (w 0x1d2a01ec2d50e59 0x1d8a010c0050042 0x223c361404580ce 0x33c08840478e9a) (w 0x13e29a873c8097 0x44a031c5350fc9 0x141d84067800a 0x1de00283fe80df))))) (q (q (q (q (w 0xba203dc00505cd 0x14327407d800a 0x226002852e810f 0x204bc0050409) (w 0x143124001800a 0x28600287de813b 0x17da009c0050025 0x144a040a3800a)) (q (w 0x160028036814b 0x20da01bc1e10c7d 0x182c28140ad8296 0x2ce1cc8108815f) (w 0x141205ac96706a5 0x2ee0598399028a 0x1ddc2d189671301 0x16fa05ec3990e6a))) (q (q (w 0x257447e837b06ca 0x1ddc1cc87b9017a 0xe642ce40bd8e6a 0x1cd43bb80a6817f) (w 0x1a053c0bf017a 0x29c1cc895d0736 0x2003c0bd017e 0x1bf2053c1bd02ae)) (q (w 0x2fe2958157034e 0x14042bf84430c01 0x23c05381d5017e 0x23e3c5852b0a46) (w 0x1a404781370ce9 0x1d2405e81570dfa 0x7c2047c6cf000e 0x11bc05380dd00d2)))) (q (q (q (w 0x1bf404781370cea 0x1e2c003874902ae 0x1b3c291852b017a 0xa441db895c811f) (w 0x2f405784b908ca 0xd9c05883530a0a 0x19d2053c3990a06 0x1bf40348137016e)) (q (w 0x1414221837b014e 0x2f43c5852b0a46 0xe6400387490d9e 0x148c0088127011e) (w 0xdec0fc8468800f 0x29e0ab8394811f 0x1d9429180130002 0x2be24d852b000e))) (q (q (w 0x2bc05bc5230021 0xe4c2788042815f 0x20ac28e84cd0a06 0xf4c17f80770bba) (w 0x30c0cf86b1095e 0x84c16980290e52 0x2dc07a823702ae 0x4057878b039a)) (q (w 0x148c39a87770026 0x1e00387650a56 0x24ba021c0cd00cd 0x1d42174077869e) (w 0x26004811a815f 0x53203dc5bb00f5 0x204402d40b78662 0x74001801a817b)))))))) (q (q (q (q (q (w 0x14c4368401b90a6 0x1dcc22583ba803b 0x67c02b40bf829e 0x24d4020830080af) (w 0x20418681190102 0x13a400340418286 0x1ee03d84a2800f 0x119412a8295117d)) (q (w 0x3160ee81e50a86 0x1d7a063c5350025 0xd405a40cb90de 0x17c41bc8394806b) (w 0x2d60ee81e5029a 0x33e0bd80e30001 0x1c2433480910ec1 0x7c10886e68123))) (q (q (w 0x4640f187ce81a3 0x1bb4068801f0dce 0x175403740d182c2 0x49c108870880df) (w 0x78c40e40d5803e 0x46409380190e12 0x149c009801f01aa 0x102068c16101a2)) (q (w 0xc3404c818502ae 0x149c0a7801110fe 0x10606881610102 0x344020836d0e09) (w 0x42020c01f02c2 0xeea040c50b014e 0x202053c44b029e 0x149c020810d01c6)))) (q (q (q (w 0x34629380108103 0x24cc1ce843d0a85 0x4dc07c80b50282 0x258c0ee80cf02f2) (w 0x1bb437a86eb01a2 0x43407182310102 0x37a040c5270082 0x55c0fc80b5898a)) (q (w 0x216c067c0110156 0x10408680e30102 0x49c3c840418a4e 0x2cc0084081824a) (w 0x165407d806e81a3 0x864069809b0142 0x141c2ac874d0eca 0x1c2037c6a70a1a))) (q (q (w 0x68c2c0880f0432 0x1a9c037876102e6 0x1e4408e806f8026 0x4c06887630e12) (w 0x18fa038c1250002 0x9a069c165039e 0x164154880b0a0e 0x24c2ca882d00ce)) (q (w 0x1b0c35380cd0002 0x34c11b80c10e12 0x4b4038887f09d6 0x400980d10022) (w 0x8dc0d9806e804f 0x1c24096802703ea 0x9e000801301a2 0x1d7c477807703d1))))) (q (q (q (q (w 0x84c2848007046e 0x14343b085890112 0x161441687c70e9a 0x1e4402e81a70b0e) (w 0x1c436180270cd2 0x4c06887090ec6 0x153c02140278002 0x1a8c35f840300df)) (q (w 0x1cf43828131024e 0x401388ff0026 0x1cf409b8041019e 0x33c0008013004e) (w 0x4dc03140278082 0x4c41154071804e 0x5040a18165046e 0x9a03bc02700c6))) (q (q (w 0x1940334089805e 0x176339800100ba 0x1d542b283cd012d 0x141c28480670f0a) (w 0x12d406f8059099a 0x71411b81571186 0x1b342e5821900ba 0x51c09881270d5e)) (q (w 0x2aa02ec0630e26 0x10f4499409783f2 0x140c28084b5076a 0x1cc443f809703aa) (w 0x18c02e8911024e 0x1c401380410e8e 0x9c299808900ee 0x236c0288758804f)))) (w 0x142429887170cee 0x28c01d0a0e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(2,470970237928200221631537325737655631298570),(3,16241320039),(4,873795096478441611),(8,2031744),(9,8590729263),(10,114910240563337),(11,10552618597779973734479),(13,5050916749138959100948054231335054),(14,136350046101534),(15,516155),(16,16644685902),(17,8892123369431062618246),(18,8855279414280326471707),(19,16107651150),(20,16174719151),(21,16644292638),(22,4746638506658633277096109250314287),(23,16644964481),(24,2031856),(25,1085492866267316392),(26,1121529362753675410),(27,133602206875768),(28,2031840),(29,2031737),(30,132505983885488),(32,639039),(33,10551816865776434126862),(34,1080992568462647392),(35,708169410360627974136431861807),(37,264946977058585755172072562705),(39,123159127793742),(40,614091708591990655004978454575),(41,11585483122078022598734),(42,172627352576026),(43,130307833176253),(45,1414163272302936090),(49,16107962497),(50,157783878262813),(51,1288063580369010702),(54,8265082710607321956496),(55,18740527136026072652685326),(61,316946806196318514975489785870),(62,1504246261309030414),(64,783713753920962609),(65,157783945601050),(67,230906032734270),(69,1288079525166702606),(70,73148498525821505893679250),(71,16443654360),(72,4746638500612454436329295681388591),(73,172627285237789),(74,106664373141642),(76,8412526041763025109131),(77,172629432950813),(78,12483674158),(80,576525627516477466),(81,1585337444088872989),(82,4722897960957894967325),(83,15302353071),(84,136905574195431),(86,75264561580636308266926248),(87,8892118868581959327883),(89,16711950522),(90,1121531013497667764),(91,72846451628415734097707150),(92,16242204871),(93,16712081633),(94,1292566082363932698),(95,131953946124400),(97,11745468573),(98,1121528264047157416),(99,794671),(101,8634112177563386011744),(104,15101018240),(111,1121529364230226100),(112,126457193283752),(118,1121528814071316649),(122,136905439977641),(123,118759001153690),(144,972894078214807688),(151,12550799533),(176,10603716638),(181,136905439453353),(189,131956429144110),(193,9187564043773922377900),(194,16712007861),(199,1121528813870096557),(200,74962293200719305290121384),(202,8265069165717538734161),(234,1103513862249234576),(246,16712081595),(247,134704738558132),(248,316946806048744553038219698190),(257,316941969865850748603931533326),(278,1711431636585504828),(279,1085496164869308585),(282,1414189110893436975),(292,1008923428546789520),(306,8301971695704533745808),(320,102814001610768),(324,11585564204459339767837),(333,15638257874),(334,131957033582792),(339,1657386792460615728),(348,981897982156300426),(358,126457931743366),(363,1116991675178483832),(458,136905439969510),(467,9187505488733100589209),(485,16712007905),(496,711647911263723535),(513,927828394320977935),(521,16712089832),(522,1094503917638443206),(523,16242229475),(524,16644907207),(535,1085463729074946190),(543,134706416484532),(573,1482928),(579,1876088),(580,1117012564825276509),(581,1085495068646301872),(602,136905574187238),(609,136905641320681),(611,16443400378),(625,1089997567486255182),(671,134706416525492),(673,136905439903924),(682,111225898279992691517685777),(687,3514653),(698,10551947471814895312910),(702,7600896314770914394139),(703,3383599),(706,3481903),(708,3947882487940049657870),(710,127558852821199),(711,3383611),(716,9150670557827808231599),(725,702641815480746012),(736,3514703),(746,3514715),(747,32342123337931203065126926),(761,3449191),(783,16174768301),(799,98967590600824),(808,136901278662824),(810,11142189238979213516817),(834,11745468558),(888,8265123242997524987979),(910,981864992377716826),(968,8264925050529462878257),(1000,279806791001833873881163767822),(1001,1085496168627437740),(1008,10603716655),(1015,73148646153818941439819930),(1026,3514721),(1027,16175112368),(1031,3416379),(1033,1062978720112394410),(1034,1008886590141939808),(1039,878304192523108507),(1046,3514655),(1050,932341891634380959),(1058,16174776495),(1064,136351321169966),(1065,1121528814004191366),(1067,16644833409),(1074,72846193360509896266252482),(1087,2040037),(1088,132505715417264),(1103,8043708243427744768027),(1104,86867861291024),(1105,837768498549981329),(1107,132503634780316),(1108,9150639005139001606187),(1116,986394981693612166),(1121,103915594293390),(1127,16175136941),(1133,777501306705948902544131424303),(1150,8412728729038447247554),(1160,1080962878159519856),(1176,72846488427326089177825432),(1177,7674777888649368551568),(1182,126455716888710),(1266,132506990485680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x23202ec53105ad 0x7e40c280a90952 0x1c623d81df03c2 0x141c284831b0035) (w 0x214c05684af0032 0x18fc467818f033e 0x53200dc4eb046e 0x1c443f801b03a2)) (q (w 0x10642c680e08037 0x49c02889330172 0xc9400081d90262 0x14600d801110ae) (w 0x122c20c813704c9 0x4442b832500a2 0x6e01380410036 0xe407a850701d9))) (q (q (w 0x6c45381d70262 0x203c029401b804e 0x1afc20180430aca 0x4dc09881270d46) (w 0x6c38280410002 0x1cf4027801280a3 0x104000801b00a2 0x22c06d80828037)) (q (w 0x1341c5800480a3 0x41c051822d0092 0x157c2ea88050c76 0x227c02a85950b1e) (w 0x47433286870d46 0xf1c39f81250246 0xa405b40058e76 0x1435f805100b2)))) (q (q (q (w 0x201c235850d0e76 0x13c11b82130e7a 0xbfc1014005839a 0x230c35184af00b2) (w 0x7840a680c3033e 0x201c020873b0a26 0x1c1400282370e7a 0x9c00d81cd009e)) (q (w 0x110c06187d28093 0x17cc05084350afa 0x138c3a48087081a 0x10408680490a12) (w 0x55c3a182370426 0x143a281cd009e 0x126013801b0e0a 0x29445c838101ed))) (q (q (w 0x1c6c02084e30a26 0x64c057404d82aa 0x7840f3814d012a 0x1afc08e86a3009a) (w 0x1c6c40380050092 0x55c11b873d0e0a 0x9c027801b039a 0x5042318182800b)) (q (w 0x7340278011000a 0x1638d80270036 0x1600280b30041 0x1c742d585350405) (w 0x1c8440f86bd0786 0xe9c1f48245001a 0x130c289400d8746 0x10fc1b980c88043))))) (q (q (q (q (w 0x3428180210a12 0xbfc18d82ef1026 0x1fc25789310046 0x20d402c807300f2) (w 0x233c0c988c3033e 0xe4014814d0186 0x7340ab8845100e 0x229c019400d829e)) (q (w 0xc9409884af033e 0x201c0028845001a 0x104013801b039a 0x7940b580c4800b) (w 0xd414d400d846e 0x83c00681e30826 0x1401c850b0a22 0x8621e829c8037))) (q (q (w 0xc41cc808f0a05 0x6e002850b0036 0x8e00d81ed0009 0x4430f81dd00b9) (w 0x9c0eb822e804f 0x1430f80230a1e 0x220443240058036 0x2c004401b84be)) (q (w 0x2e00f80428013 0x102011c01f0b11 0xe7c09040278fa2 0xd607a80ac8063) (w 0x204c256843b08fd 0x5fc248842f007e 0x11640c14041838e 0xf8409b86c28087)))) (q (q (q (w 0x33405e404980d2 0x49c00e80490016 0x1c5c454821907ee 0x401d86b30a22) (w 0x441ee8527000a 0x15c422403b8072 0x201c39c88fd13ca 0x44017803b039a)) (q (w 0x143400885310072 0xf0c1a3801a8077 0x644004803f0926 0x6c40ab8599010a) (w 0x1bfc428816d02aa 0x159440788db00b6 0x229c10c800b019a 0x17c28685110e2e))) (q (q (w 0x4dc00e86b30cee 0x1416f81270262 0xe4008802f0076 0x4429887390ef6) (w 0xe4093802a8013 0x122402587888037 0x14c435986770eb2 0xae2988758803b)) (q (w 0x1acc38b80650ae9 0xac293801b0a62 0x4401c81310012 0xac287801c8057) (w 0xe409b8131000a 0x2400885270036 0x7629886768013 0x4400e805f0011)))))) (q (q (q (q (q (w 0x6c0028039026e 0x82008c6510013 0x5a41e5401b8516 0x5c0128066803b) (w 0x1409b867300be 0x244200bc1270d9a 0x4bc11b8221003a 0x2fc00081a70366)) (q (w 0x1c4a00ec5270012 0x203c2c2801d0126 0x17c00b85650ad2 0x49c09b86cd0ce6) (w 0x3f4293800500c6 0x4c4031401d8a66 0x7600e85330d5e 0x175c140402181a2))) (q (q (w 0x100c28780050ce2 0x1964450865f0fc2 0x49c1fb800505be 0x840ab8131026e) (w 0xae2878020804b 0x140428281d503dd 0x5a017c00902ae 0x15fc416860f0aaa)) (q (w 0x4c400e81a70b0e 0x100c0178443004a 0x4dc01081570002 0x600282df024e) (w 0x4bc11b82210021 0x144401386ee802f 0x58437d86f900be 0x5c0d980010fc2)))) (q (q (q (w 0x54c0ab80250056 0x60108127000a 0x4010800d0011 0x9e28580de804b) (w 0x8400080250442 0x1e4432a40018012 0x51c05a40218cd2 0xe52012c009096a)) (q (w 0xae00484eb006e 0x54406f81e71029 0x24012802b0286 0x74000817b0026) (w 0x104c00d837e804b 0x205400480b103ce 0x5ec009802502b2 0x2d200dc001003a))) (q (q (w 0x12d40d7823703f6 0x96004801b02ae 0x53c0f086850021 0x55c1ca80250036) (w 0x12d200dc01b0012 0x1416f82cd098e 0x9600d80030012 0x9425a81d5004d)) (q (w 0x13ac24380a70012 0x32012c009004a 0x262006c009041e 0x121c25a814f03f6) (w 0x8dc00d806b09d6 0x9e01280090396 0x24f40a181411145 0x94006802702b6))))) (q (q (q (q (w 0x14fa001c01b0006 0x141413081d5082a 0x1704221807d0a02 0x84030858703e2) (w 0x1e443348195005a 0x1d8c002800905be 0x5ec0098709003e 0x400e800302ae)) (q (w 0x1b0c034806e801b 0x1c24002801f024a 0x4c006812d0d4e 0x4001815702f6) (w 0x1434144401b803a 0x1a40058565101e 0x1400d80810d86 0x4b435387090ec6))) (q (q (w 0x55c0bd8013001a 0x2e00e80010006 0x6e10c880f0469 0x6a404080690d85) (w 0x5cc00d85810346 0x4b4353800b0ec2 0x14384801f001a 0x55c0bd80130ec6)) (q (w 0x2e000801d0006 0x1a42eb85110e99 0x143c3b080050462 0x740ab817b0026) (w 0x3600580030002 0x654378806100f5 0xb7c09285110cd2 0x1d840228763000a)))) (q (q (q (w 0x55c0bd80130a1e 0x5c0d98001003a 0x6e005800302a6 0x4b43078195054d) (w 0x340d386a70afe 0x6c3f086c300d2 0x143c00b87610366 0x5ec00987630016)) (q (w 0x4001815302ae 0x600282df003a 0xe00081ed0011 0x141c01a818f0085) (w 0x2e00482370002 0x1b0c38480690045 0x140488761024a 0x1c2400f82370426))) (q (q (w 0x2a006c003018e 0x684063800d0e42 0x47404d86a68017 0x14286874d008e) (w 0x10d2006c0030e12 0x110c3af80cb000e 0x7e40c287650152 0x17cc416800d006e)) (q (w 0x16042c18587101e 0x19a400f8061034e 0x1400184eb0e12 0x75c00881d90366) (w 0x24005800103a2 0xcb40364007818e 0x104257847f0572 0x44230849102fe))))))) (q (q (q (w 0x143400282df0a86 0x55c283841701ea 0x1c04e8001039a 0x1fba005c0090006) (w 0x3600780b103ce 0x5412480310271 0x230c0cf84af013e 0x1416f81410186)) (q (w 0x1c04e81cd108a 0x3e00080090006 0x27442280290455 0x3c0008003000e) (w 0x89c0a780108027 0x1c04e88450026 0x3e00780010006 0x13ac24388c30065))) (q (q (w 0x3c08e88a7108a 0x240018007013a 0xf400640138002 0x2794036833504a2) (w 0x44005819f095e 0x6408b80750052 0x49408e88a70026 0x2740e68845001e)) (q (w 0x1416f8003000e 0x2ec00440038002 0x10006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h55 h62 h75 h80 h91 h92 h96 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u81 := (R u83 (R u82 (R u65 Z859 65) 82) 83)
  have u19 := (R u83 Z917 83)
  have u25 := (R u89 Z1235 89)
  have good : Claims4 f s1314592 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1447,(R Z2460 u16 16),Z3803⟩,⟨Z346,(R u34 Z1811 34),Z2753,Z3924⟩,⟨Z680,Z2013,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4051⟩,⟨Z1065,Z2223,Z3538,Z4155⟩⟩,⟨⟨Z159,(R u96 Z1527 96),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨(R u80 Z399 80),Z1867,(R Z2881 u55 55),Z3948⟩,⟨(R u80 Z808 80),Z2043,(R u62 (R Z3202 u61 61) 62),Z4086⟩,⟨Z1129,Z2261,Z3620,Z1129⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨Z574,(R u34 Z1910 34),(R (R Z2938 u25 25) u61 61),Z3971⟩,⟨(R u82 Z906 82),Z2070,Z3321,Z4107⟩,⟨Z1201,(R u125 Z2321 125),Z3686,Z1201⟩⟩,⟨⟨Z310,Z1746,Z2690,Z3902⟩,⟨Z643,Z1959,(R Z3016 u126 126),Z4009⟩,⟨(R u18 Z983 18),(R u34 Z2137 34),Z3458,Z4136⟩,⟨(R u91 (R u89 Z1265 89) 91),Z2364,Z3761,(R u91 (R u89 Z1265 89) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1471 u61 61),(R u80 Z2479 80),Z3813⟩,⟨Z350,(R u98 Z1827 98),(R u62 Z2767 62),Z3930⟩,⟨(R u80 Z700 80),Z2020,(R u127 (R u125 Z3162 125) 127),Z4056⟩,⟨(R u18 Z1087 18),Z2240,Z3543,Z4160⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1540 96),(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R u1 Z424 1),Z1877,Z2904,Z3954⟩,⟨(R u80 Z814 80),Z2047,(R u63 Z3242 63),Z4092⟩,⟨(R (R Z1155 u19 19) u55 55),Z2275,Z3637,(R (R Z1155 u19 19) u55 55)⟩⟩,⟨⟨Z249,(R u34 Z1719 34),Z2654,Z3880⟩,⟨(R (R Z615 u75 75) u92 92),(R u34 Z1922 34),(R u125 Z2955 125),Z3975⟩,⟨(R u82 Z912 82),(R u107 Z2093 107),Z3328,Z4111⟩,⟨(R u96 Z1213 96),Z2333,Z3704,(R u96 Z1213 96)⟩⟩,⟨⟨Z320,(R Z1770 u43 43),Z2699,Z3909⟩,⟨Z656,(R Z1983 u55 55),(R u63 Z3029 63),Z4020⟩,⟨(R u83 (R u82 Z1000 82) 83),(R u98 Z2152 98),Z3464,Z4141⟩,⟨(R u89 (R Z1286 u81 81) 89),(R Z2381 u126 126),Z3765,(R u89 (R Z1286 u81 81) 89)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u125 (R u89 Z1492 89) 125),Z2512,Z3827⟩,⟨Z356,(R u98 Z1837 98),Z2783,Z3934⟩,⟨(R Z747 u16 16),Z2028,(R u127 (R u125 Z3166 125) 127),Z4060⟩,⟨(R u82 Z1103 82),(R u107 Z2250 107),Z3591,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u63 Z1573 63),Z2597,Z3862⟩,⟨(R u89 (R u65 Z452 65) 89),Z1887,(R (R Z2910 u119 119) u128 128),Z3958⟩,⟨(R u96 (R u80 Z819 80) 96),Z2057,(R u63 (R u62 Z3265 62) 63),Z4096⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2299 u61 61),Z3651,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z277,(R u98 Z1731 98),Z2665,Z3884⟩,⟨Z625,(R u98 Z1937 98),(R u62 Z2971 62),Z3979⟩,⟨(R u91 (R u83 Z951 83) 91),(R u107 Z2106 107),Z3339,Z4127⟩,⟨(R u96 Z1223 96),(R u62 Z2343 62),Z3737,(R u96 Z1223 96)⟩⟩,⟨⟨Z335,(R u107 Z1789 107),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨Z660,Z1991,Z3079,Z4025⟩,⟨Z1032,(R u98 Z2160 98),Z3489,Z4145⟩,⟨(R u18 Z1306 18),(R u63 Z2396 63),Z3786,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R u62 Z1510 62),(R Z2539 u81 81),Z3831⟩,⟨(R Z378 u16 16),Z1852,(R Z2805 u126 126),Z3938⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z2039,(R u62 (R Z3198 u61 61) 62),Z4079⟩,⟨(R u82 Z1114 82),(R u107 Z2255 107),Z3601,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u19 19) u55 55),Z3868⟩,⟨(R Z510 u66 66),Z1900,Z2920,Z3965⟩,⟨(R u80 Z825 80),Z2061,(R u63 Z3270 63),Z4100⟩,⟨Z1188,(R u125 Z2310 125),Z3670,Z1188⟩⟩,⟨⟨Z300,(R u98 Z1739 98),Z2678,Z3896⟩,⟨Z633,(R u98 Z1948 98),Z2989,Z3999⟩,⟨(R u91 (R u83 Z963 83) 91),(R u34 Z2125 34),Z3397,Z4131⟩,⟨(R u96 Z1228 96),Z2356,Z3756,(R u96 Z1228 96)⟩⟩,⟨⟨Z342,Z1799,(R u125 Z2735 125),Z3918⟩,⟨Z668,(R (R Z2008 u111 111) u119 119),Z3094,Z4029⟩,⟨Z1044,(R (R u107 (R Z2218 u75 75) 107) u111 111),Z3496,Z4149⟩,⟨(R u89 (R u82 Z1323 82) 89),Z2440,Z3794,(R u89 (R u82 Z1323 82) 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1455,(R Z2461 u16 16),Z3805⟩,⟨Z347,(R u34 Z1813 34),(R u62 Z2755 62),Z3926⟩,⟨Z691,Z2016,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4052⟩,⟨(R Z1070 u81 81),Z2235,Z3539,Z4156⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1528 96),(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨Z402,Z1868,(R Z2883 u55 55),Z3949⟩,⟨(R u96 (R u80 Z809 80) 96),Z2044,(R u63 Z3233 63),Z4088⟩,⟨(R (R Z1151 u19 19) u55 55),Z2265,Z3632,(R (R Z1151 u19 19) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1692 65) 98),Z2647,Z3877⟩,⟨Z575,(R u34 Z1916 34),(R u125 Z2944 125),Z3972⟩,⟨(R u82 Z907 82),Z2083,Z3323,Z4108⟩,⟨(R Z1203 u32 32),(R Z2324 u111 111),Z3688,(R Z1203 u32 32)⟩⟩,⟨⟨Z314,Z1752,Z2691,Z3904⟩,⟨Z646,Z1969,(R Z3017 u126 126),Z4011⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3460,Z4137⟩,⟨(R u91 (R u89 Z1273 89) 91),Z2368,Z3762,(R u91 (R u89 Z1273 89) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1472 u25 25) u61 61),(R (R Z2482 u111 111) u128 128),Z3816⟩,⟨Z351,(R u98 Z1828 98),(R u62 Z2768 62),Z3931⟩,⟨Z722,Z2021,(R u127 (R u125 Z3163 125) 127),Z4057⟩,⟨(R u18 Z1089 18),Z2241,Z3547,Z4162⟩⟩,⟨⟨(R u1 Z200 1),(R Z1551 u126 126),(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨(R u89 (R u65 Z440 65) 89),Z1880,(R (R Z2906 u119 119) u128 128),Z3955⟩,⟨(R u96 (R u80 Z815 80) 96),Z2051,(R u63 Z3243 63),Z4093⟩,⟨(R u83 Z1156 83),Z2276,Z3639,(R u83 Z1156 83)⟩⟩,⟨⟨Z261,(R u34 Z1720 34),Z2655,Z3881⟩,⟨Z618,(R u34 Z1924 34),(R u125 (R u89 Z2957 89) 125),Z3976⟩,⟨(R u82 Z914 82),(R u107 Z2094 107),Z3331,Z4112⟩,⟨(R u96 Z1216 96),(R u62 Z2335 62),Z3706,(R u96 Z1216 96)⟩⟩,⟨⟨Z329,(R u107 Z1777 107),Z2700,Z3910⟩,⟨Z657,(R Z1984 u55 55),Z3071,Z4021⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3465,Z4142⟩,⟨Z1288,(R u63 Z2385 63),Z3773,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1500,Z2513,Z3828⟩,⟨Z363,(R u98 Z1838 98),Z2795,Z3935⟩,⟨(R Z748 u16 16),Z2029,(R (R u125 Z3175 125) u126 126),Z4061⟩,⟨(R u82 Z1107 82),(R u107 Z2252 107),Z3594,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1574 u27 27) u32 32),(R Z2615 u55 55),Z3863⟩,⟨Z460,Z1892,Z2912,Z3959⟩,⟨(R u96 (R u80 Z820 80) 96),Z2058,(R u63 (R u62 Z3266 62) 63),Z4097⟩,⟨Z1182,(R Z2300 u61 61),Z3654,Z1182⟩⟩,⟨⟨Z281,(R u98 Z1735 98),Z2666,Z3885⟩,⟨Z628,(R u98 Z1938 98),(R u62 Z2972 62),Z3981⟩,⟨(R u91 (R u83 Z952 83) 91),Z2115,Z3341,Z4128⟩,⟨Z1224,(R u62 Z2345 62),Z3738,Z1224⟩⟩,⟨⟨Z336,(R u107 Z1790 107),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z663,Z1997,Z3085,Z4026⟩,⟨Z1038,(R u98 Z2163 98),Z3491,Z4146⟩,⟨(R Z1311 u25 25),(R u63 Z2398 63),Z3787,(R Z1311 u25 25)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u62 Z1519 62),Z2541,Z3832⟩,⟨Z386,Z1854,Z2859,Z3940⟩,⟨(R u80 Z805 80),Z2040,(R u62 (R Z3199 u61 61) 62),Z4080⟩,⟨(R u82 Z1115 82),(R u107 Z2257 107),Z3602,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R u1 Z1666 1) 34),(R u83 Z2624 83),Z3873⟩,⟨Z513,Z1903,(R Z2933 u61 61),Z3967⟩,⟨(R u18 (R u1 Z836 1) 18),Z2062,(R u63 Z3272 63),Z4104⟩,⟨Z1189,(R u125 Z2312 125),Z3680,Z1189⟩⟩,⟨⟨Z307,(R u98 Z1740 98),Z2679,Z3897⟩,⟨Z634,(R u98 Z1950 98),Z2994,Z4002⟩,⟨(R u83 (R Z966 u81 81) 83),(R u34 Z2126 34),Z3399,Z4133⟩,⟨Z1231,Z2357,Z3758,Z1231⟩⟩,⟨⟨Z343,(R u34 Z1801 34),Z2736,Z3919⟩,⟨Z669,(R (R Z2009 u111 111) u119 119),Z3096,Z4030⟩,⟨Z1046,(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3517,Z4150⟩,⟨(R u82 Z1332 82),Z2456,Z3799,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1469 u25 25) u61 61),Z2472,Z3806⟩,⟨Z348,Z1824,(R u62 Z2761 62),Z3927⟩,⟨(R Z694 u16 16),Z2018,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4053⟩,⟨(R Z1074 u81 81),Z2236,Z3540,Z4158⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1529 96),(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨(R u1 Z408 1),Z1874,(R Z2884 u55 55),Z3951⟩,⟨(R u96 (R u80 Z811 80) 96),Z2045,(R u63 Z3235 63),Z4090⟩,⟨(R Z1153 u55 55),Z2266,Z3633,(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1694 65) 98),Z2652,Z3878⟩,⟨Z581,(R u34 Z1917 34),(R u125 (R u89 Z2945 89) 125),Z3973⟩,⟨(R u82 Z909 82),(R Z2088 u43 43),Z3325,Z4109⟩,⟨(R u96 Z1210 96),Z2329,Z3697,(R u96 Z1210 96)⟩⟩,⟨⟨Z317,Z1753,Z2696,Z3906⟩,⟨Z651,(R Z1979 u55 55),(R u63 Z3019 63),Z4013⟩,⟨(R u83 (R u82 Z997 82) 83),(R u98 Z2148 98),Z3462,Z4138⟩,⟨(R u91 (R u89 Z1274 89) 91),Z2370,Z3763,(R u91 (R u89 Z1274 89) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1473 u25 25) u61 61),Z2499,Z3823⟩,⟨Z352,(R u98 Z1829 98),Z2776,Z3932⟩,⟨Z724,Z2025,(R u127 (R u125 Z3164 125) 127),Z4058⟩,⟨(R u18 Z1094 18),Z2242,Z3570,Z4163⟩⟩,⟨⟨(R u1 Z205 1),(R u63 Z1568 63),Z2594,Z3860⟩,⟨(R u89 (R u65 Z449 65) 89),Z1881,(R (R Z2907 u119 119) u128 128),Z3956⟩,⟨(R u96 (R u80 Z817 80) 96),Z2053,(R u63 Z3246 63),Z4094⟩,⟨Z1158,Z2294,Z3641,Z1158⟩⟩,⟨⟨Z262,(R u34 (R Z1729 u2 2) 34),Z2656,Z3882⟩,⟨Z621,(R u98 Z1932 98),Z2965,Z3977⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u107 Z2102 107),Z3335,Z4124⟩,⟨(R u96 Z1217 96),(R u62 Z2339 62),Z3733,(R u96 Z1217 96)⟩⟩,⟨⟨Z330,(R u107 Z1780 107),Z2706,Z3911⟩,⟨Z658,Z1985,Z3073,Z4022⟩,⟨Z1023,(R u98 Z2157 98),Z3467,Z4143⟩,⟨(R u18 Z1299 18),(R u63 Z2390 63),Z3774,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u62 Z1507 62),Z2525,Z3829⟩,⟨Z369,(R u98 Z1839 98),(R Z2801 u126 126),Z3936⟩,⟨(R Z749 u16 16),Z2030,(R u62 Z3194 62),Z4062⟩,⟨(R u82 Z1109 82),(R u107 Z2253 107),Z3595,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u80 Z1646 80) 96),(R (R Z2616 u19 19) u55 55),Z3864⟩,⟨Z471,Z1893,Z2914,Z3961⟩,⟨(R u96 (R u80 Z822 80) 96),Z2059,(R u63 (R u62 Z3267 62) 63),Z4098⟩,⟨Z1185,Z2307,Z3661,Z1185⟩⟩,⟨⟨Z282,(R u98 Z1736 98),Z2670,Z3886⟩,⟨Z631,(R u98 Z1942 98),(R u62 Z2977 62),Z3985⟩,⟨(R u91 (R u83 Z960 83) 91),Z2117,Z3375,Z4129⟩,⟨(R u96 Z1225 96),(R u62 Z2348 62),Z3739,(R u96 Z1225 96)⟩⟩,⟨⟨Z340,(R u107 Z1792 107),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨Z665,(R (R Z2005 u111 111) u119 119),Z3092,Z4027⟩,⟨Z1039,(R u107 Z2198 107),Z3493,Z4147⟩,⟨(R u89 (R u82 Z1319 82) 89),(R u63 Z2402 63),Z3789,(R u89 (R u82 Z1319 82) 89)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R u62 Z1520 62),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨(R u80 Z387 80),Z1860,Z2871,Z3943⟩,⟨(R u96 (R u80 Z806 80) 96),Z2041,(R u62 (R Z3200 u61 61) 62),Z4084⟩,⟨(R u82 Z1119 82),(R u107 Z2258 107),Z3608,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1668 1) 34),(R u83 Z2630 83),Z3874⟩,⟨Z517,Z1905,(R (R Z2934 u25 25) u61 61),Z3968⟩,⟨(R u18 (R u1 Z840 1) 18),Z2063,Z3317,Z4105⟩,⟨Z1192,(R u125 Z2319 125),Z3682,Z1192⟩⟩,⟨⟨Z308,(R u98 Z1742 98),Z2680,Z3898⟩,⟨Z637,Z1955,Z2995,Z4005⟩,⟨Z970,(R u34 Z2131 34),Z3445,Z4134⟩,⟨(R u91 (R u89 Z1262 89) 91),Z2359,Z3759,(R u91 (R u89 Z1262 89) 91)⟩⟩,⟨⟨Z344,(R u34 Z1802 34),(R u125 Z2743 125),Z3920⟩,⟨Z671,(R (R Z2010 u111 111) u119 119),Z3111,Z4031⟩,⟨Z1052,(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3521,Z4153⟩,⟨Z1410,(R Z2458 u16 16),Z3800,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1470 u25 25) u61 61),(R u80 Z2474 80),Z3809⟩,⟨Z349,(R u98 Z1826 98),(R u62 Z2762 62),Z3928⟩,⟨(R Z695 u16 16),Z2019,(R u127 (R u125 Z3161 125) 127),Z4055⟩,⟨Z1076,Z2239,Z3542,Z4159⟩⟩,⟨⟨Z194,(R u96 Z1538 96),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R u1 Z417 1),Z1875,Z2901,Z3952⟩,⟨(R u96 (R u80 Z813 80) 96),Z2046,(R u63 Z3236 63),Z4091⟩,⟨(R (R Z1154 u19 19) u55 55),Z2269,Z3635,(R (R Z1154 u19 19) u55 55)⟩⟩,⟨⟨Z244,(R u98 (R u65 Z1695 65) 98),Z2653,Z3879⟩,⟨Z585,(R u34 Z1918 34),(R u89 Z2948 89),Z3974⟩,⟨(R u82 Z910 82),(R u107 Z2091 107),Z3327,Z4110⟩,⟨Z1212,(R u62 Z2332 62),Z3703,Z1212⟩⟩,⟨⟨Z319,Z1765,Z2697,Z3908⟩,⟨Z653,(R Z1982 u55 55),(R u63 Z3023 63),Z4018⟩,⟨(R u83 (R u82 Z999 82) 83),(R u98 Z2151 98),Z3463,Z4139⟩,⟨(R u91 (R u89 Z1277 89) 91),(R Z2380 u126 126),Z3764,(R u91 (R u89 Z1277 89) 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u125 (R u89 Z1480 89) 125),Z2511,Z3826⟩,⟨Z353,(R u98 Z1836 98),Z2782,Z3933⟩,⟨Z735,Z2027,(R u127 (R u125 Z3165 125) 127),Z4059⟩,⟨(R u18 Z1095 18),Z2243,Z3589,Z4165⟩⟩,⟨⟨(R u1 Z207 1),(R u63 Z1569 63),Z2596,Z3861⟩,⟨(R u65 Z450 65),Z1882,(R (R Z2909 u119 119) u128 128),Z3957⟩,⟨(R u80 Z818 80),Z2054,(R u63 (R (R Z3247 u55 55) u61 61) 63),Z4095⟩,⟨(R u83 Z1161 83),(R Z2297 u61 61),Z3644,(R u83 Z1161 83)⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1730 98),Z2664,Z3883⟩,⟨Z622,(R u98 Z1936 98),(R u62 Z2966 62),Z3978⟩,⟨(R u91 (R u83 Z948 83) 91),(R u107 Z2103 107),Z3337,Z4126⟩,⟨(R u96 Z1222 96),(R u62 Z2341 62),Z3735,(R u96 Z1222 96)⟩⟩,⟨⟨Z333,(R u107 Z1781 107),Z2710,Z3912⟩,⟨Z659,Z1988,Z3074,Z4024⟩,⟨Z1027,(R u98 Z2158 98),Z3488,Z4144⟩,⟨(R u18 Z1303 18),(R u63 Z2392 63),Z3784,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u62 Z1509 62),(R Z2538 u81 81),Z3830⟩,⟨(R Z377 u16 16),(R u98 Z1841 98),(R Z2804 u126 126),Z3937⟩,⟨(R u80 Z752 80),Z2031,(R u62 Z3195 62),Z4063⟩,⟨(R u82 Z1113 82),(R u107 Z2254 107),Z3596,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R Z2619 u19 19) u55 55),Z3866⟩,⟨Z501,Z1894,Z2915,Z3963⟩,⟨(R u96 (R u80 Z823 80) 96),Z2060,(R u63 Z3269 63),Z4099⟩,⟨Z1186,(R u125 Z2308 125),Z3665,Z1186⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1737 98),Z2671,Z3895⟩,⟨Z632,(R u98 Z1943 98),(R u62 Z2978 62),Z3993⟩,⟨(R u91 (R u83 Z961 83) 91),(R u34 Z2119 34),Z3392,Z4130⟩,⟨(R u96 Z1226 96),(R u62 Z2349 62),Z3741,(R u96 Z1226 96)⟩⟩,⟨⟨Z341,Z1795,(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨Z667,(R Z2006 u111 111),Z3093,Z4028⟩,⟨Z1043,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3495,Z4148⟩,⟨(R u89 (R u82 Z1322 82) 89),Z2435,Z3792,(R u89 (R u82 Z1322 82) 89)⟩⟩⟩,⟨⟨⟨Z150,(R Z1521 u32 32),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨(R u80 Z388 80),Z1866,(R Z2880 u55 55),Z3945⟩,⟨(R u80 Z807 80),Z2042,(R u62 (R Z3201 u61 61) 62),Z4085⟩,⟨(R u82 Z1120 82),(R u107 Z2259 107),Z3613,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1669 1) 34),(R u83 Z2636 83),Z3875⟩,⟨Z565,(R u34 Z1906 34),(R (R Z2935 u25 25) u61 61),Z3969⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,Z3319,Z4106⟩,⟨Z1198,Z2320,Z3684,Z1198⟩⟩,⟨⟨Z309,(R u98 (R Z1745 u66 66) 98),Z2681,Z3900⟩,⟨Z638,Z1958,Z3007,Z4007⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3456,Z4135⟩,⟨(R u91 (R u89 Z1264 89) 91),Z2362,Z3760,(R u91 (R u89 Z1264 89) 91)⟩⟩,⟨⟨Z345,(R u34 Z1810 34),(R Z2749 u119 119),Z3922⟩,⟨Z679,Z2011,(R (R Z3118 u123 123) u128 128),Z4032⟩,⟨Z1053,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3536,Z4154⟩,⟨Z1414,(R Z2459 u16 16),Z3801,Z1414⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
