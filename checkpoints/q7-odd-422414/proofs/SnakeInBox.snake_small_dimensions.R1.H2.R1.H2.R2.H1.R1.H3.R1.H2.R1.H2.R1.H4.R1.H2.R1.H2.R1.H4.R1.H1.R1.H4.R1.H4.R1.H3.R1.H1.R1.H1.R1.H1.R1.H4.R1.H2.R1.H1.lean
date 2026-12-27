import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577931 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 26941189333009) (lf 14564384919) (lf 3277107)) (node (lf 113811198697607) (lf 8120639543) (lf 1843297) (lf 10469851164)) (node (lf 32437673615371) (lf 70372905418800) (lf 7584211047) (lf 113261912113206)) (node (lf 127005338443943) (lf 1695823) (lf 16712114393) (lf 1876058))) (node (node (lf 10134610055) (lf 1080961229026295952) (lf 123709622509721) (lf 86871082516496)) (node (lf 14161240211) (lf 1531963) (lf 827491) (lf 15369224222)) (node (lf 1302559) (lf 1745097) (lf 132507057856689) (lf 15369453626)) (node (lf 15637881001) (lf 53331750412305) (lf 2072701) (lf 868453))) (node (node (lf 13624270987) (lf 8929061901273753084066) (lf 4501428942933745877066) (lf 138548129792016)) (node (lf 47830836371475) (lf 4094124085) (lf 15503777959) (lf 15033720928)) (node (lf 15100780697) (lf 118211393151111) (lf 2007157) (lf 15435874371)) (node (lf 837764100167843978) (lf 132506252353681) (lf 1056863) (lf 16643981418))) (node (node (lf 25840603750411) (lf 279253966913945622) (lf 123709890863261) (lf 131951596797976)) (node (lf 118208171532423) (lf 139100905906333) (lf 61030211084387) (lf 13087653934)) (node (lf 1482915) (lf 1663051) (lf 2040039) (lf 131955220676686)) (node (lf 4058562945784431853606) (lf 14832836821) (lf 8657969249) (lf 4058562945784431853606)))) (node (node (node (lf 1597575) (lf 3288702993) (lf 48934106603545) (lf 3162439)) (node (lf 1187857) (lf 101717107974297) (lf 576514084926324816) (lf 138548935098396)) (node (lf 87421711769739) (lf 614467) (lf 7449960527) (lf 15369420854)) (node (lf 6715398561535624495238) (lf 4058707078566841466894) (lf 136905641238713) (lf 16241279066))) (node (node (lf 13355901063) (lf 63225610018867) (lf 123709622493337) (lf 102264245534736)) (node (lf 99516339626131) (lf 4501284810151336165402) (lf 1908965) (lf 133051511095326)) (node (lf 3468267126078467915790) (lf 1876181) (lf 132506990739632) (lf 133053390143546)) (node (lf 58827026571307) (lf 62128917192721) (lf 4722929499900524331068) (lf 16241279077))) (node (node (lf 774704907479523466) (lf 12416622771) (lf 1810525) (lf 95667712540696)) (node (lf 87421443301523) (lf 68723570860061) (lf 66527500754985) (lf 15436374118)) (node (lf 123155906789520) (lf 8486466154191170060422) (lf 139104933028083) (lf 16107724912)) (node (lf 11879686315) (lf 50033618231379) (lf 1007679) (lf 138554572243056))) (node (node (lf 96216999387275) (lf 12416639155) (lf 1008927826794610844) (lf 86871887822876)) (node (lf 1253401) (lf 516151) (lf 4501501009324950503466) (lf 123156980039726)) (node (lf 1482925) (lf 113263389532354) (lf 1990871) (lf 14362034262)) (node (lf 97318524510375) (lf 14832803989) (lf 3187075) (lf 97318524510375)))) (node (node (node (lf 1335443) (lf 132503030849709) (lf 48934106505241) (lf 3162467)) (node (lf 1204243) (lf 136901614297241) (lf 15101272273) (lf 102265185058846)) (node (lf 102815008776339) (lf 1663171) (lf 7449731119) (lf 133053121708086)) (node (lf 1384489) (lf 114363102478534) (lf 8389615707) (lf 126458870415456))) (node (node (lf 2885804043) (lf 63225878437907) (lf 136904298930329) (lf 9664413712)) (node (lf 117110136348821) (lf 102816351084699) (lf 61029808365607) (lf 12215148598)) (node (lf 87421510402190) (lf 56630151012359) (lf 1990771) (lf 14362001475)) (node (lf 58827831861259) (lf 132505178595529) (lf 139104127525053) (lf 16913309820))) (node (node (lf 1171471) (lf 12685090997) (lf 53332555816989) (lf 13087473688)) (node (lf 100615985504407) (lf 8389107757) (lf 136905372803273) (lf 16107462768)) (node (lf 417827) (lf 14564270279) (lf 139104933028021) (lf 16913031292)) (node (lf 11879686285) (lf 102158438020455122562727954) (lf 576527829895462974) (lf 11879686285))) (node (node (lf 96217938927759) (lf 12282388647) (lf 6510338127) (lf 102265050841116)) (node (lf 14564139161) (lf 4228341791) (lf 110016824881924623227781164) (lf 11677810734)) (node (lf 1368103) (lf 14832738507) (lf 1761463) (lf 126458199326806)) (node (lf 792729753094504590) (lf 48934106587159) (lf 3350935) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 123709622509781) (lf 3252619)) (node (lf 10403111059) (lf 1116994424628740264) (lf 106993846205060452603936802) (lf 117658348077086)) (node (lf 837756402512576650) (lf 1646787) (lf 62129856716849) (lf 113262180548666)) (node (lf 15637749927) (lf 113813011087502) (lf 8255332411) (lf 136354475212896))) (node (node (lf 11476770955) (lf 133603213615283) (lf 9150562459341049888920) (lf 9664544784)) (node (lf 30238650343447) (lf 103366643761306) (lf 495452590436827174) (lf 14362001443)) (node (lf 10671562897) (lf 113812943986823) (lf 549502383035138098) (lf 15033172035)) (node (lf 96218878664843) (lf 132506252353741) (lf 139104060407996) (lf 136354877866086))) (node (node (lf 43431850270727) (lf 9002857885867424759956) (lf 68725987057693) (lf 123155503644696)) (node (lf 118209782161559) (lf 103916399599773) (lf 9150666052579048063144) (lf 16912769148)) (node (lf 1466531) (lf 15638077641) (lf 9298276040563618513076) (lf 13825253454)) (node (lf 8707709976289488486540) (lf 1089987672217763986) (lf 1056893) (lf 8707709976289488486540))) (node (node (lf 113810124955787) (lf 1515577) (lf 6376087583) (lf 10469720092)) (node (lf 32437673631771) (lf 4094107697) (lf 1135039063399366860) (lf 138550143057966)) (node (lf 56628540203047) (lf 15906513101) (lf 576527280542384184) (lf 136353804124246)) (node (lf 96218677297294) (lf 423386749323493398) (lf 3309861) (lf 96218677297294))))) (node (node (node (node (lf 1138823) (lf 3288719377) (lf 14430036119) (lf 3350935)) (node (lf 113811198828687) (lf 66524279136281) (lf 4722803383716721393744) (lf 131951865233436)) (node (lf 50029859659787) (lf 70372905386032) (lf 7584211023) (lf 117659958689846)) (node (lf 100617059360903) (lf 61028331806795) (lf 16712114361) (lf 15435874394))) (node (node (lf 11208351879) (lf 1080961228892078224) (lf 136903762043081) (lf 10939924496)) (node (lf 14161436819) (lf 33539064487979) (lf 893029) (lf 126454441230366)) (node (lf 423372451913875478) (lf 1876169) (lf 132507057660081) (lf 126456320278586)) (node (lf 15637749897) (lf 62127843434513) (lf 4722929499901061333084) (lf 1876074))) (node (node (lf 11476885643) (lf 8929043885775664726162) (lf 4501428942933745877018) (lf 85772107743256)) (node (lf 30238650327047) (lf 4094124077) (lf 1044962122311188646) (lf 1335397)) (node (lf 15100780689) (lf 127007486173319) (lf 68727597867123) (lf 15436636262)) (node (lf 837765199679471754) (lf 8265082710607389065360) (lf 1056831) (lf 16912449642))) (node (node (lf 43432789794827) (lf 279253966913847318) (lf 139103322218653) (lf 133051108442136)) (node (lf 118209782210711) (lf 851282596235411612) (lf 61030076604459) (lf 113261375242286)) (node (lf 1417385) (lf 58829979623499) (lf 2040023) (lf 133054732320846)) (node (lf 4058562945784431853582) (lf 16443449557) (lf 1056881) (lf 4058562945784431853582)))) (node (node (node (lf 1204363) (lf 3288670225) (lf 53332287348809) (lf 3342667)) (node (lf 11879456911) (lf 136901614297269) (lf 576514084792107088) (lf 10940039198)) (node (lf 102815008792731) (lf 680003) (lf 7449960495) (lf 126456051843126)) (node (lf 8486322024707362447522) (lf 4058707078016750108686) (lf 1121530463204868280) (lf 16643981402))) (node (node (lf 13356032135) (lf 32439284424723) (lf 136903762026649) (lf 13087408144)) (node (lf 117110136283283) (lf 4501284809600976371738) (lf 1941733) (lf 136350046027806)) (node (lf 10671579287) (lf 1026937276964864194) (lf 132506990543024) (lf 136351925076026)) (node (lf 58827831877675) (lf 123709085573325) (lf 139104664527069) (lf 16242221170))) (node (node (lf 918820095555379338) (lf 12685058227) (lf 53332555817045) (lf 100065759117336)) (node (lf 100615582834835) (lf 4094074909) (lf 136905372803303) (lf 868387)) (node (lf 123155772539024) (lf 8486466157489704943750) (lf 139104664576213) (lf 16241942642)) (node (lf 12684992683) (lf 63228026216531) (lf 909407) (lf 136355683172466))) (node (node (lf 87420906365063) (lf 101717107859607) (lf 1135028616360984732) (lf 10940022812)) (node (lf 12416393367) (lf 516143) (lf 4501501008774590709802) (lf 11677769774)) (node (lf 1876141) (lf 112163810721930) (lf 1990839) (lf 123159664394326)) (node (lf 97318524510351) (lf 16443416725) (lf 3285391) (lf 97318524510351)))) (node (node (node (lf 1597587) (lf 97318524493969) (lf 66526426882073) (lf 3342691)) (node (lf 5570224147) (lf 136901614280857) (lf 123709823844560) (lf 10603749406)) (node (lf 102815008776331) (lf 1728707) (lf 1974385) (lf 136351656640566)) (node (lf 3825606697) (lf 936862535504150670) (lf 8389615675) (lf 15033253984))) (node (node (lf 5033287691) (lf 92487031319405306755432466) (lf 136903761928345) (lf 123154966773776)) (node (lf 810733705035423890) (lf 846779546229620890) (lf 495453140528414790) (lf 12483584058)) (node (lf 10671595673) (lf 98531217785703672605851654) (lf 549502933931933778) (lf 14362894422)) (node (lf 90067113590792198824411146) (lf 132506252353743) (lf 139104597410012) (lf 15435907174))) (node (node (lf 17043571204107) (lf 16443187381) (lf 68725718605901) (lf 113259898847256)) (node (lf 118208171548823) (lf 8389107741) (lf 136905372803241) (lf 16241279011)) (node (lf 811043) (lf 15638012103) (lf 136905641074869) (lf 117661569302606)) (node (lf 15906250925) (lf 118211795902611) (lf 8658067577) (lf 15906250925))) (node (node (lf 113810124972175) (lf 12282388631) (lf 6510338079) (lf 13087506460)) (node (lf 7969822186296669536392) (lf 4228309039) (lf 139104396091597) (lf 131953073193006)) (node (lf 30239724216359) (lf 15906480331) (lf 1117025763931635894) (lf 14362165334)) (node (lf 96768768688294) (lf 52232641470535) (lf 3178789) (lf 96768768688294)))) (node (node (node (lf 4764917767) (lf 132503030800529) (lf 136903762043093) (lf 3187075)) (node (lf 12013723795) (lf 1116994424628740248) (lf 1035953273856082082) (lf 10603937822)) (node (lf 1286173) (lf 1679555) (lf 4722875450107926020144) (lf 117660227125306)) (node (lf 12416589993) (lf 1712209) (lf 8255266907) (lf 138553498501216))) (node (node (lf 13624254603) (lf 102816619585683) (lf 9150593986187843141784) (lf 131951059927056)) (node (lf 47830836387863) (lf 846779546229620890) (lf 15638257863) (lf 14362632278)) (node (lf 15100797081) (lf 118210990497927) (lf 16443662515) (lf 15033983072)) (node (lf 102816082649227) (lf 132505178579089) (lf 1139544861982818492) (lf 138553901154406))) (node (node (lf 25840603766799) (lf 1499191) (lf 139103322218709) (lf 15369175064)) (node (lf 100615985488019) (lf 139100906021037) (lf 8855486620552901755048) (lf 100067235512366)) (node (lf 1859747) (lf 15638143177) (lf 9150688575524852891828) (lf 15369617486)) (node (lf 1433647) (lf 14564368595) (lf 8658034801) (lf 1433647))) (node (node (lf 113811198697611) (lf 3825655861) (lf 6376054863) (lf 123155772080156)) (node (lf 50029859676187) (lf 34088887451696) (lf 1080994217999302828) (lf 102266795671606)) (node (lf 56628003266567) (lf 15906611405) (lf 576527280542253112) (lf 138552827412566)) (node (lf 1450033) (lf 423386199232135190) (lf 3326245) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 7583703087) (lf 972895731106496662) (lf 3178821)) (node (lf 6420178585566483398790) (lf 8120639529) (lf 576514084926357592) (lf 133051376877596)) (node (lf 50031738740763) (lf 70372771168304) (lf 7584210991) (lf 12214550582)) (node (lf 127005875364007) (lf 4058707078566841499718) (lf 16712016089) (lf 868442))) (node (node (lf 13355835527) (lf 1466419) (lf 136903762043033) (lf 95667175669776)) (node (lf 7748434236364146507923) (lf 4501284810151336230954) (lf 958565) (lf 10604068894)) (node (lf 423372451913875470) (lf 1745101) (lf 132506789224625) (lf 12483117114)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 4722929499901061333052) (lf 16107044965))) (node (node (lf 13624369291) (lf 8929061901273685835922) (lf 4501428942933745811482) (lf 86871619387416)) (node (lf 47830836371463) (lf 4094124061) (lf 1908841) (lf 1876131)) (node (lf 15100747921) (lf 7896134315035445444742) (lf 66528306159669) (lf 868419)) (node (lf 3288703019) (lf 8855378520966094717072) (lf 1007727) (lf 133057014022256))) (node (node (lf 25840603750407) (lf 279253416822489110) (lf 139103053717661) (lf 136349643374616)) (node (lf 7896026202252887867526) (lf 1135011022027194524) (lf 4501501009324950700106) (lf 117659421818926)) (node (lf 1482921) (lf 58829979639883) (lf 2039991) (lf 136353267253326)) (node (lf 4058562945784431820814) (lf 14564368533) (lf 1056865) (lf 4058562945784431820814)))) (node (node (node (lf 1335435) (lf 7583703057) (lf 66526963769431) (lf 3342675)) (node (lf 14027202705) (lf 101717107875993) (lf 15101305049) (lf 95668115193886)) (node (lf 102814874558611) (lf 811075) (lf 7449927759) (lf 12214681654)) (node (lf 8486285992611741450374) (lf 114912858267791) (lf 8389615731) (lf 16912449626))) (node (node (lf 756688309946753158) (lf 63225878470707) (lf 136904298930377) (lf 113259361976336)) (node (lf 99516339658901) (lf 103916399648939) (lf 2007269) (lf 138549069316126)) (node (lf 10671579279) (lf 1630279) (lf 132506722107568) (lf 138550948364346)) (node (lf 58827831894059) (lf 132505178595533) (lf 139104664527037) (lf 16643981413))) (node (node (lf 918828891648401546) (lf 12148170901) (lf 53332555817037) (lf 102264782405656)) (node (lf 118207768879251) (lf 8389107765) (lf 132506789404873) (lf 1335402)) (node (lf 319523) (lf 1646665) (lf 139104664576181) (lf 16643981379)) (node (lf 15906218155) (lf 50033618214931) (lf 909375) (lf 138554706460786))) (node (node (lf 96216999387271) (lf 12416639143) (lf 6510338139) (lf 95667980976156)) (node (lf 14563877015) (lf 516127) (lf 1941613) (lf 15369355310)) (node (lf 1876149) (lf 1679437) (lf 1892567) (lf 14362124374)) (node (lf 97318524477583) (lf 9003002018649834406036) (lf 3293443) (lf 97318524477583)))) (node (node (node (lf 873787397950750854) (lf 132503030849705) (lf 66526963769417) (lf 3178861)) (node (lf 10403094675) (lf 136901614182553) (lf 1859683) (lf 13087522846)) (node (lf 711654513434574986) (lf 1859779) (lf 62129856946257) (lf 138550679928886)) (node (lf 11879653543) (lf 114363102478478) (lf 8255332459) (lf 131956428636256))) (node (node (lf 2885902347) (lf 102816619602099) (lf 9150593986187843240136) (lf 15369109520)) (node (lf 954862087519273109) (lf 103366643826858) (lf 495453140528414758) (lf 1597603)) (node (lf 10671595665) (lf 118211393167559) (lf 549502933931933746) (lf 737347)) (node (lf 90068884478223274941366282) (lf 123709085573265) (lf 139104597409980) (lf 131956831289446))) (node (node (lf 43431850270731) (lf 12685058197) (lf 68725718605853) (lf 117657945423896)) (node (lf 100615582834823) (lf 103916399665309) (lf 132506789159081) (lf 16241680498)) (node (lf 1368227) (lf 13490512009) (lf 139104664330421) (lf 13825163342)) (node (lf 15906349229) (lf 1089988771796639938) (lf 8658067569) (lf 15906349229))) (node (node (lf 113811198713999) (lf 12282290327) (lf 6376087639) (lf 113260167282716)) (node (lf 1269787) (lf 4228309023) (lf 139104396091565) (lf 133052584837166)) (node (lf 56628003282983) (lf 13758980237) (lf 2039929) (lf 131955757547606)) (node (lf 96768768688270) (lf 423386749323591750) (lf 3227941) (lf 96768768688270)))) (node (node (node (lf 9597689991) (lf 797232803100295312) (lf 123709622509769) (lf 83572547584016)) (node (lf 14161207443) (lf 1116994424628641944) (lf 8929260084949279064226) (lf 123155906297886)) (node (lf 14832607389) (lf 1745091) (lf 4722875450107657584688) (lf 12482986042)) (node (lf 15637815465) (lf 44535523155985) (lf 8255266875) (lf 15435874405))) (node (node (lf 10403045515) (lf 133603213631667) (lf 52232909905995) (lf 133050571571216)) (node (lf 47832447000599) (lf 102816283967642) (lf 15638257831) (lf 737315)) (node (lf 15100797073) (lf 127007083520135) (lf 16309313715) (lf 1597541)) (node (lf 837765199746654370) (lf 132506252353737) (lf 1056891) (lf 16107044970))) (node (node (lf 43432789811215) (lf 31339772698647) (lf 123709890928797) (lf 126454038577176)) (node (lf 118208171532435) (lf 139100906021021) (lf 9150634525732254580904) (lf 102266258800686)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 9298262528114529304756) (lf 126457662455886)) (node (lf 26941189349391) (lf 14832804051) (lf 8658034785) (lf 26941189349391))) (node (node (lf 96217938911367) (lf 3825655849) (lf 6376054815) (lf 15369207836)) (node (lf 50031738724379) (lf 576494841190875184) (lf 1135037413527748780) (lf 12214362166)) (node (lf 100617059377319) (lf 15906480269) (lf 576527279736946744) (lf 15033172058)) (node (lf 3288719405) (lf 14564384967) (lf 3244331) (lf 3288719405))))) (node (node (node (node (lf 1335431) (lf 62125695688721) (lf 1777753) (lf 3293509)) (node (lf 7600842263877932630150) (lf 8120639513) (lf 576514084926357584) (lf 136349911810076)) (node (lf 87421711769747) (lf 581699) (lf 7449960551) (lf 123157516910646)) (node (lf 127005338427527) (lf 4058707078566841499662) (lf 136905641238745) (lf 16107044954))) (node (node (lf 11208417415) (lf 32439284441139) (lf 136904298930389) (lf 100065222246416)) (node (lf 86321931657363) (lf 4501284810151336230938) (lf 1876195) (lf 131951999451166)) (node (lf 423372451913842702) (lf 1876173) (lf 132506990739664) (lf 131953878499386)) (node (lf 1400875) (lf 53331750363153) (lf 4722929499901061201980) (lf 16108003440))) (node (node (lf 13624500363) (lf 7852171315) (lf 4501428942383386017818) (lf 10939990040)) (node (lf 47832447049751) (lf 8389107771) (lf 66528037642343) (lf 15435874339)) (node (lf 86871888822416) (lf 8486430125394151096454) (lf 112434676557187076642734132) (lf 1597546)) (node (lf 7315234859) (lf 1728595) (lf 1007711) (lf 136355548954736))) (node (node (lf 43433863667727) (lf 101717107957927) (lf 139103053652125) (lf 138548666662936)) (node (lf 7896026205551422750854) (lf 516155) (lf 4501501009324950700074) (lf 11677679662)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 1990887) (lf 138552290541646)) (node (lf 4058562945234340462606) (lf 16443482325) (lf 3162371) (lf 4058562945234340462606)))) (node (node (node (lf 1597579) (lf 97318524526737) (lf 53332287348761) (lf 3318163)) (node (lf 7674638247921714299016) (lf 136901614297257) (lf 15101305041) (lf 100066161770526)) (node (lf 102814874558603) (lf 1630403) (lf 7449927727) (lf 131953610063926)) (node (lf 8486322021408760414342) (lf 113813078204559) (lf 8389615723) (lf 15369764960))) (node (node (lf 1138699) (lf 63225610002451) (lf 123709622395033) (lf 117657408552976)) (node (lf 117108525703317) (lf 103916399583387) (lf 1892455) (lf 11678277678)) (node (lf 10671546511) (lf 56630687948871) (lf 1085497268139327664) (lf 13826023502)) (node (lf 58827026554891) (lf 123709085573321) (lf 139104664395965) (lf 16644874360))) (node (node (lf 918828892453707914) (lf 16443154611) (lf 68725987057755) (lf 10201096216)) (node (lf 87421443301511) (lf 4094009373) (lf 132506789404841) (lf 16107044899)) (node (lf 352291) (lf 14027399367) (lf 139104933028053) (lf 16644595832)) (node (lf 12685025453) (lf 63228026183699) (lf 778303) (lf 138555109113976))) (node (node (lf 113809185431687) (lf 100617327796375) (lf 6510338135) (lf 100066027552796)) (node (lf 12416393353) (lf 4228341815) (lf 68727060930667) (lf 126455514972206)) (node (lf 1026919682631073954) (lf 14027432139) (lf 1892535) (lf 15369683030)) (node (lf 96218744414351) (lf 1761367) (lf 3326211) (lf 96218744414351)))) (node (node (node (lf 1105927) (lf 132503030849681) (lf 66526963769369) (lf 3309941)) (node (lf 12013707411) (lf 833265998702641304) (lf 63229100089443) (lf 113260301500446)) (node (lf 837755303000948874) (lf 11953940565911115726914) (lf 62129856913457) (lf 13087752250)) (node (lf 12416524455) (lf 114363102445710) (lf 8255332443) (lf 133055940280416))) (node (node (lf 9597722763) (lf 102816485367955) (lf 9150593986187843240088) (lf 126453501706256)) (node (lf 1237015) (lf 103366643826842) (lf 495453140528185382) (lf 13825761358)) (node (lf 15100797085) (lf 127007486189767) (lf 549502933931802674) (lf 1597530)) (node (lf 102816082665643) (lf 132505178595473) (lf 139104597278908) (lf 133056342933606))) (node (node (lf 17043571204103) (lf 16443220149) (lf 53332555767837) (lf 10201284632)) (node (lf 118207768879239) (lf 139100906021045) (lf 136904835670185) (lf 16644333688)) (node (lf 1400995) (lf 14564335817) (lf 9298276040563618513108) (lf 123159127523406)) (node (lf 15906218125) (lf 963886882651390098) (lf 8658067553) (lf 15906218125))) (node (node (lf 96217938911371) (lf 828762948696850582) (lf 6376087631) (lf 117658213859356)) (node (lf 17044376608787) (lf 4228243487) (lf 139104127393965) (lf 136351119769646)) (node (lf 56628540153895) (lf 14832771277) (lf 576527280542384216) (lf 133055269191766)) (node (lf 96768768655502) (lf 423386749323591702) (lf 3260709) (lf 96768768655502)))) (node (node (node (lf 11208302727) (lf 1080961229026328720) (lf 136904298930391) (lf 85771570872336)) (node (lf 12013756563) (lf 1116994424494424216) (lf 1089996469384528034) (lf 10604027934)) (node (lf 8117414155484147122316) (lf 1679561) (lf 132507057856721) (lf 123157785346106)) (node (lf 12416524425) (lf 62128917192783) (lf 8255135803) (lf 15436914790))) (node (node (lf 11476787339) (lf 133603213598867) (lf 67626072694811) (lf 136349106503696)) (node (lf 30238650327059) (lf 1548349) (lf 128108608413863) (lf 1335386)) (node (lf 10537345169) (lf 127008023109831) (lf 1099011914909499570) (lf 1876163)) (node (lf 783720904639398026) (lf 132505178546321) (lf 1056879) (lf 16241279082))) (node (node (lf 43433863553039) (lf 279253966913945638) (lf 139103322218701) (lf 10201415704)) (node (lf 100615985488007) (lf 139100905971869) (lf 9150666052578913616040) (lf 11677491246)) (node (lf 1417379) (lf 8560262142083443769480) (lf 2040051) (lf 13825294414)) (node (lf 61026184060943) (lf 16443416787) (lf 1056889) (lf 61026184060943))) (node (node (lf 113810124955783) (lf 3825655833) (lf 6375989279) (lf 126454307012636)) (node (lf 32437673615379) (lf 70372905418808) (lf 7584211051) (lf 13087719478)) (node (lf 96218610196615) (lf 8707854109071898132620) (lf 16712114409) (lf 827482)) (node (lf 3288719401) (lf 119311441649815) (lf 3309867) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4610682050c49 0x1f4e28085030eb9 0x1f560a681530969 0xe523ebc3570655) (w 0xd3c1ca47d98736 0x1f4428e47db8732 0x1ed428286ee8fbb 0x140428786f28fbf)) (q (w 0x80c18147df8fbe 0x1f8e20b865c8fc3 0x1e423f2c1050245 0xc0a3f1c7b90fc6) (w 0x131c2bb47e7841a 0xbac17486da8fd3 0x1fb614383028fd7 0x17423f7c2ed024d))) (q (q (w 0xa0412f47f18a02 0x5c425a47f385d2 0x1fde1b787d68feb 0xcb41fa47f9872e) (w 0x1ff61cd84888ff7 0x1a0a3ffc2050605 0x1f92400c78708a2 0x1a0a3f2c46f018e)) (q (w 0xea42444803858a 0x166c2ce871c900b 0xb9c17486fa900f 0x13fc28387b49013) (w 0x11b423787689017 0x1dac23a877c901b 0x492406c80d101f 0x1fe41cc4811820a)))) (q (q (q (w 0x1f7626387dc8ff3 0x204e23684730d35 0x204c3be84790d39 0xbac17386dc9027) (w 0x205e2068488902b 0x2066317833f0c6d 0x206e0ac823f0029 0x137240ec0e30261)) (q (w 0xbf240fc353097e 0x131c2be4821858e 0xcaa412c5d31047 0x209e1a78347075a) (w 0x20a60e581cd0b69 0xc02415c3b30a4d 0xb7415b482d85da 0x1ccc35d8014905f))) (q (q (w 0x1b6c04187009063 0x20d603b80149067 0x20de36d86ff0d62 0x1b643a888350df1) (w 0x20e61738300906b 0x1a6a41dc5e50d39 0xbbc348483d88ea 0x434087801485df)) (q (w 0x1c742c8872c907f 0x210e2f2871e9083 0x1df2422c5d90f35 0x1afc00a48478bca) (w 0x11d43bd48498e6e 0x1d4400a484b8f1a 0x1cec00a484d8db2 0x1acc00a484f8d82))))) (q (q (q (q (w 0xcfc1c847178e2e 0x117c22d832a90a3 0x1b9c041875490a7 0x11dc23d876890ab) (w 0x212403c875490af 0x213c03c875690b3 0x11c423d876a90b7 0x1d5c04186e890bb)) (q (w 0x1d4c04186e490bf 0xcaa430c85f08de 0x11f43a948638756 0x11ec34c48658d2e) (w 0x1c12432c86508fe 0x1e02433c70308ea 0x52434c76f08ea 0x11b43c046c58d8a))) (q (q (w 0x11b43c6486b8f1e 0x12b42d9486d8f36 0x1ac400a486f8956 0xa043bc46b18dfe) (w 0x1c4a439c70310e3 0x21d63838703081a 0x1c1c43bc2810f31 0x21ee04181f490f3)) (q (w 0x180243ec58d0b4d 0x8ce2fb82330bd6 0x17ae3b786bb02dd 0x16d22fbc605062d) (w 0x5ba300c4ab095a 0x7e236cc7b10db2 0x17c42fd487f84ea 0xba434745f182ba)))) (q (q (q (w 0x11f4237869c8bf7 0x1e403b86e29103 0x44c08888489107 0x221e03b8130910b) (w 0xba441948898226 0x44400a488b85d6 0xba4383488d8226 0x22460418130911f)) (q (w 0x1ab435383bd10a5 0x177c35548938d42 0x225e2ef8778912b 0xef4397875b10a5) (w 0x177435548998766 0x177c3cc489b8d3a 0x49c346489d8bca 0x1a3423e86e4913f))) (q (q (w 0xe4402080849143 0xc3c1a448a3872e 0x1c942cf8784914b 0x14043a44807900e) (w 0x20f434c48a78e86 0x11f423c8768907b 0x13fc352483d907a 0x6140fc48a98d4e)) (q (w 0x1a8c28686969157 0x1edc1e58782915b 0x1a5c28486a4915f 0xb1c16286889163) (w 0x22d62c685d09167 0x22de39182c50cfd 0x22e634282c50e51 0x1be245dc1bb03f1)))))) (q (q (q (q (q (w 0x1f0a45ec66d05a6 0x1a3245fc68105a6 0x1e2a460c2ed05d6 0x52461c6ab08f2) (w 0x52357c6af0dc2 0x1a6235bc72f0d6e 0x2206440876b08e6 0x231635484970d49)) (q (w 0x231e33d80fb0ef9 0x1ec464c1bb03e9 0x209e413852c9197 0x13720c6c1550319) (w 0x2336295852906b2 0x233e28385010f79 0x23461ab835b0a59 0x234e3de850b0de5))) (q (q (w 0x234c28284ff0de1 0x1b9420686f691a7 0x235e285879291ab 0x11543be48d98dd2) (w 0xd7a46dc67b0f36 0x15ea46ec3b1099a 0xd0c1cb48df8a86 0x238e16982fe91c3)) (q (w 0x59414d48e58cf6 0x17043f0429b853a 0x104c2bd429d8b9e 0x23a61f7880c91cf) (w 0xa74319813f11c9 0x23963cd85cf0b82 0x19ec0fb8025107d 0xafc16981fb056e)))) (q (q (q (w 0x12e40b882ff0606 0x8b4202871f065a 0x14cc29a83c7044a 0x173c2e585c70b82) (w 0x15c438386c10e76 0x150c2b68791092e 0x1ba43b585690f2e 0xa6c07580f111ca)) (q (w 0x1dac2b8879304f2 0x20fe3cc879b11d2 0x14d2472c22d054d 0x23ae24b88e98b8e) (w 0xe5c1cc836f06d5 0x14a41bc84fc91db 0x23be0b381a10a5a 0xa660b181690531))) (q (q (w 0x872478c005022d 0x65c0c548f38336 0xc3c18984048317 0x21b4471867891eb) (w 0x20342b8829b0266 0x11b413c85cf0b82 0xa74318483f907e 0x11b43aa885500e6)) (q (w 0xb4c43e48f788e2 0x5e43c148f988b2 0x170447c48fb8e0a 0x20fe41f881291f3) (w 0x14d247ec4ef0b45 0x14d247fc5c7045a 0x11b442c4901844a 0x1dd42b487c490b3))))) (q (q (q (q (w 0x241625584fc9207 0x241e2b685690f6d 0x241c3b885670eed 0x92412882b6920f) (w 0x242e0d681e69213 0x6fa486c5cf0b96 0x243e15b82bd0396 0x20fe41f85631019)) (q (w 0x1e403f888d121d 0x244623b877c921f 0x1cec48789138eae 0x186c2f349158d82) (w 0x57400085f3122f 0x6a60d481af1233 0x204a0d7c4c50af1 0x144486871f122a))) (q (q (w 0x18a248ac22503b6 0x246e38c869100e6 0x204c442806b0c61 0x11c4236891b057a) (w 0x5c0d4406b88e6 0x4b40ed8693010a 0x8940a882bd007a 0x11b438e4151834e)) (q (w 0x1a7c48787589237 0x246c0a886c30e7a 0x69c03580890402 0x8bc11481e703ca) (w 0x1442e785cb121a 0x11cc238822503b6 0x1ae48a846d0f12 0x1d7c352890f0e49)))) (q (q (q (w 0x1efc2388473045a 0x1ac3c987470d9a 0x2032035c22503b6 0x1aaa035c06b0ad2) (w 0x1ac12f40898a86 0x244442f406b8b9e 0x11b4238885482a3 0x806409815182a2)) (q (w 0x5e4100406b80d6 0x15b4407406b80d6 0x243a100c06b0f22 0x1ccc3a9871b0106) (w 0x11bc23888810d76 0x11b42b687828d3f 0x1ae0358201101a 0x1ac100c5710e09))) (q (q (w 0x5c448546bb88da 0x14d411282770d3e 0x1dc406d8543092e 0x15bc41887790eee) (w 0x1e403f85650ad6 0x1dec3a988610e06 0x11bc35d88810ee6 0x173c2e585c708e2)) (q (w 0x1aee0358051107e 0xfcc13b81710971 0x171c29a8533044a 0x1fc42780db0b96) (w 0x150c24b875700f2 0x1e4442e88810ed6 0x15bc2b887990f2e 0x1e4c38385650ad6))))))) (q (q (q (q (q (q (w 0x20fc03586bb0f36 0xfce11d890e80d7 0x20342b8856310f1 0xa0403546bb80d6) (w 0x1b0e2b6877880d7 0x158c3b8473d8f72 0x1a7a39ec73d0ac2 0x125c2e388ff1202)) (q (w 0x1aec237806b0e7a 0x1a7c2b1878a8d3f 0x1ae03586bb08da 0x1f0234fc20303c9) (w 0x150c43647598502 0x224356480f8f16 0x5e434f862e8113 0x22043a9886100e6))) (q (q (w 0x203c2ba85630e7a 0x1442e785cb00d6 0x11b4238846f0f0a 0x158c3bb406b8d76) (w 0x15a43bc480f8abe 0x217640787cb107f 0x218640685690f11 0x1ae35d846d00d6)) (q (w 0x2206381856b0eed 0x22042b885690e21 0x806100880c9103 0x1ae35d846d00d6) (w 0x179e2f485e70001 0x9922f4c34f1149 0x8b442e46bb844a 0x240613182650506)))) (q (q (q (w 0xe5a485c4ef0b51 0x9fc131490f8052 0xe642f483949223 0x24560e481c08bd3) (w 0x7da48dc87305fd 0xc0248ec1f9122a 0xafc17f491f83f6 0x248e0fd83029243)) (q (w 0x55c0fc492583ee 0x247648e892782aa 0x24a613f82810cc9 0x1b6a495c49709d5) (w 0x11c43aa492d8502 0xaf2489c91308da 0xe644248225008e 0x100c07080dd11d2))) (q (q (w 0x15a43c4810b0262 0x24bc47f871c925f 0x125c2a188f90cf2 0x1c143c187890f16) (w 0x158c2b8846d0f0a 0x23a247cc5690ada 0x125c2b187990a86 0x1e5c2b687910f26)) (q (w 0x21b448988f90ad2 0x23b2474c06b101a 0x23b644681130682 0x3741cc8047109d) (w 0x4c415e840301c2 0x1c7c474822511da 0x1e5c24b854311fe 0x1e4c38387990f22))))) (q (q (q (q (w 0x244c47c873b0d82 0x158c2b8806b10da 0x1ae40685690ada 0x204a436c17904c5) (w 0xa0c2bd406b80d6 0x23b61d8832a91d3 0x23da0f3c17903cd 0x1e2c06981310502)) (q (w 0x1c7a47bc46d0ac6 0x23e6112822d057a 0x1c1a47fc2d30b4d 0x15a43cb857111f2) (w 0x24be140830291f3 0x24c60b881a703f1 0xbfa499c02b03ed 0x8b412f4935858a))) (q (q (w 0x131c1d4851c926f 0x24ee2e789369273 0x24f610082810f15 0x24fe38385650f31) (w 0x25062b285630e05 0x12724a1c2810e9d 0x1cba24ec56b0ade 0x79a4a2c73b08e2)) (q (w 0x20a20f3c5cf0b96 0x7924a3c1690ab6 0x2e4130494982f2 0x8b4130494b8506) (w 0x24360bc890c929b 0x253e2dc82570b65 0x25460e681d303e9 0x254e0e581cf03e9)))) (q (q (q (w 0x7d24a8c9510b72 0x9c0c74955832a 0x255e0fa81f9032a 0x1afe360846d0d7d) (w 0x5c40bc891d0dcd 0x218438e82011276 0x7e437346c188da 0x10c49d817102f2)) (q (w 0x1e0c49e871d0d82 0x158c236820110c2 0x4c435f888d0ada 0x1b0618788130806) (w 0x218648e804303f1 0x1ba249dc5cb0971 0x24ec0b8817910c2 0x1c1c3c88797092e))) (q (q (w 0x1afc44686c10f26 0x15a42b685710682 0x100c098832d061e 0x156a35fc9131026) (w 0xdcc2dc85b304ae 0x21ac1b5832506e2 0x1142b4856300d6 0x21ae27684e48d83)) (q (w 0x806383846d0401 0x21b4373493b8ae2 0x158c2e78783127a 0x24ec05b846d0ada) (w 0x37400a804712ae 0x204c360813101c2 0x982436c5710ada 0x11c43688f910ee)))))) (q (q (q (q (q (w 0x2dc2b185cf002a 0x204c09880e101ba 0x2402436c6c11276 0xaf435786b302f2) (w 0x56436489270c8e 0x24ec436800d02ae 0x2dc06e80d301c2 0x204c2e786c10262)) (q (w 0x14e2359c56d07de 0xe6448946c1878e 0x2512359c6bf0d66 0x1afc35983110732) (w 0x1afe1d883968d67 0x2172436c52309f5 0x2032480c73d092e 0x133429346b38d66))) (q (q (w 0x122e1d4848a9277 0x1e0a49ec0730295 0x15b44a2c79108da 0x1cc47b814a92b3) (w 0x244c409880d0d66 0x1c7403582b905ba 0x221438e48f788da 0x14409846d11ee)) (q (w 0x23e443b825e91ef 0x5e447b871f111a 0x4400285630b9e 0x20344ac88130026) (w 0x21de40685710402 0xe0403f885910b5 0x216635988131226 0x216242dc2810539)))) (q (q (q (w 0x11b43c2487790ee 0x144486488d8f26 0x2514100888d0d66 0x21dc406856d0ae2) (w 0x21de1f385b88403 0x72c41481cd128e 0x4410081bf02d6 0x15a42b1806b0016)) (q (w 0x54442c81db101a 0x124a035c6b31026 0x20c35741518766 0x7ec0fb420180fe) (w 0x2036262857c8d67 0x204e2e785c10fcd 0x1f4437982030c75 0x22362e0882290b3))) (q (q (w 0x4c247bc5410af1 0x146a47cc07f004e 0xcfc1cc451b89de 0x244e2638578921b) (w 0xe524a2c3e10655 0xcd41c849478106 0x14ac0ce84dc92b3 0x13b4274495b8a4e)) (q (w 0x106420e832a92bb 0x2586216832a92bf 0x168a4b1c163053d 0x58c10f496589da) (w 0x8b429b421f8442 0x259e26284b68443 0xe4a431c3af10c5 0xe624b4c3b500e6))))) (q (q (q (q (w 0xecc1c8496b8106 0x1bfc0bc874292db 0x1440f285710ada 0x25b43a482070732) (w 0x25a4315896b0d5e 0xc3c39b84750e66 0x172c004800f0026 0x11d441841e58b9e)) (q (w 0x191c00a42079092 0xc440f246478ca2 0x1d6c23b878083cb 0x25be2a0857a92d3) (w 0xc5c00089170c09 0x1d9423b878a8c0b 0x212423b86b6922f 0x25ce1de832a92e3))) (q (q (w 0x25d638284770e01 0x25de32984770cad 0x215c3aa84750ea5 0x25ee11e82bc92f3) (w 0x1c724bec3e30b65 0x19da4bfc71b08ea 0x1b9a4c0c76901fa 0x195a4c1c6e508ea)) (q (w 0x19224c2c65508ea 0x16a24c3c6db04fe 0x171c2e084ef08aa 0x1dd423a87868b53) (w 0x126e253849a9313 0x20e24c5c3510689 0x16f417f498d858a 0x8cc0ae498f8b92)))) (q (q (q (w 0x26462cd87868467 0x264e23e80bb0245 0x265617882c7054d 0x167c4cbc3cb0885) (w 0x238e2ec88e29333 0x13f24cdc5df05fd 0x132c29644fd86f6 0x4141788122933b)) (q (w 0x26860828444933f 0xf261e683c90c09 0xf3621784290655 0x25ca302c42712c1) (w 0x3ec22249618772 0x13f24b9c59b06ca 0x13f6296852703a6 0xad24d1c36509d5))) (q (q (w 0x4924d2c24f04ae 0x3e409149a780ba 0x105c2be49a985e2 0x113c22249ab898e) (w 0x25540fc49ad8b22 0x11401e839492ab 0x17bc301860a935f 0x15f21b3c00106ce)) (q (w 0x1f7c2e8460b850e 0x26ce02e81269363 0x12124dac0c707f1 0x31c09149b788a2) (w 0x113c24249b985ea 0x26f61d084889377 0x18924dfc4490909 0xcbc1fc49c18742)))))))) (q (q (q (q (q (q (q (w 0x271622c84849387 0x1bbc4e3c50d0ba1 0x1be416e866c9393 0x17424e5c44f08a2) (w 0xbd436d49cd8b26 0x1fa63f486f2939f 0x4c24e8c4c70965 0xe6c24349d380f2)) (q (w 0x275e2c885d093ab 0x230224ac4950965 0x1fa437749d98276 0x276e19783848fd3) (w 0x17424eec39f0911 0x27862b589df8fd6 0xe424f1c1051329 0x23a24f2c395004a))) (q (q (w 0xecc4f249e78826 0x27ae45e899a93d3 0xd261c889e50691 0xfe24f6c41f0925) (w 0x101c21886490176 0x27c619783f493df 0x27ce1bd83790925 0x17424fac3610881)) (q (w 0x235424249f79182 0x27ee2a485b293f3 0xc5a4fec0b90245 0x113c37343178c0e) (w 0x27fe14382fe8c0f 0x15de26385db0aed 0x12ca4d0c59f1341 0x273c3464a01865e)))) (q (q (q (w 0x280e22d85b2939f 0x132c2934a058a96 0x28262ea85d0940f 0xc0a505c2871335) (w 0xed43ee4a0d84fe 0x56c24d47dd8736 0x6260aa81888937 0xf5a2abc4ad0aad)) (q (w 0x12b42ad43d78626 0x1576256855c8ab7 0xd2a24fc15b093d 0xc3c1a2434b861e) (w 0x90e0ac8242868b 0x6f21ecc31307b1 0x55c0e041bd82ae 0x6fe0ab81be8383))) (q (q (w 0x63a189c31307a9 0x564122418f82aa 0xf56254881e848b 0x15621a3c30f068d) (w 0x5641204559895a 0x70e0ab81c28483 0x13ea1b5c31106d5 0xc441b444fb8956)) (q (w 0x1fde18887f686d3 0x136a26cc4a909b1 0x12a426f44db8952 0x13e625584f889bf) (w 0x80226ec4a909b9 0x5540c5420180f2 0x207e0ab89148317 0x262a0adc15b0939))))) (q (q (q (q (w 0x53c0da449d861e 0x151e2528546836b 0xf42251c4a309e1 0x53c0d943d18616) (w 0xcce18383328367 0x237224cc1530931 0x12ac43644f1866e 0x237623c899e90db)) (q (w 0x201248ac46d1359 0xb9c41048058bc2 0x224e34a88929043 0x1f92493c92712ad) (w 0xc241b347e585ea 0x252e17a894a86cf 0x9820d4c14f0351 0x11bc1fc495785ea))) (q (q (w 0x267e2f284849317 0x12224cac5931329 0x11fc4d349ad88e2 0x283e23689ba934f) (w 0x110a1e4c30b0791 0xc3c4134a1188da 0x284e2ec88b4904f 0x26aa1f9c01107e5)) (q (w 0x11f44f749ab8bba 0x227e450889e93df 0x2245c5e10915 0x17bc00045ed8bda) (w 0x17be2f9815c8003 0x5722f9c5f502b9 0x186c308415d8bf2 0x17e630d86088beb)))) (q (q (q (w 0x17b22f9c6190be5 0x183c18b45ed8c1e 0x63018000862f 0x520aac1550029) (w 0x55c00a416182c2 0x5660ac801482af 0x520afc15f0029 0x1b2400a46038d16)) (q (w 0x183e36a80148c13 0x52308c6d10029 0x1b5c00a46198cd6 0x19ae36680148c37) (w 0x5ba00ac6230029 0x340b74007800e 0x46008816e801b 0x12620b7c6b502dd))) (q (q (w 0x1b1224cc4a1061a 0xc5424d46238e7e 0x127e253849e8d17 0x56a1eac19907a9) (w 0x1cfc0b7415b862a 0x1ad61bc886c82df 0x1822301c6950c05 0x1d2c30746098e86)) (q (w 0x18463a486108c1f 0x186a30cc6730c31 0x1d1c335461b8e9e 0x5631580148cd7) (w 0x26e2315c5d91041 0x11e44d0467388fa 0x1b262eb8a0e8d8b 0xfca366c47d1369)))))) (q (q (q (q (q (w 0x11d44cc43f38106 0x1b5619683908da3 0x1b5e283836513b5 0x1b8a39fc5070ba1) (w 0x20861cd83b30dae 0x74c0b184dd0a59 0x22864ad886d920a 0x2666006800702b1)) (q (w 0x11024d0c59b0ba1 0xdec29549b586ca 0x276e02181be9373 0xaf415b81cb037d) (w 0x285e1638838942b 0x111a50cc105054d 0x141c4f04a1b86ca 0x166c2b489830dde))) (q (q (w 0x1bdc2ef86f10dce 0x3ec33949e18abe 0x287e279895a943b 0x2682510c0c712ad) (w 0x234c2e84a238a12 0x289e28485d0944b 0xe44514c04106d5 0x74c4824a2b872e)) (q (w 0x13ea516c5270a5a 0x1b9a517c5b703aa 0xada518c6e308ee 0xb442f84a338216) (w 0x17c651386f085a3 0xf5a4f0c56713c1 0xfc0df409d813a 0x261e4c38302944f)))) (q (q (q (w 0x28d615c89af1035 0x1aba51bc9230a55 0x28e60068011000e 0x14b251dc0f5088d) (w 0x49a51ec4cb123e 0x16742e84a3f818e 0x133c0e7821c9483 0x13cc293852b0b72)) (q (w 0x29162b086f69487 0x169a523c4970a65 0x11dc4104a49917a 0x2922410c3b30dc6) (w 0x112437c85430b2e 0x278437a86e708ba 0x1b84376832b08b6 0x15944ef4a498dee))) (q (q (w 0x1bd437385970fbe 0x29242b08a4913c2 0x292e2b1898293bf 0x1bc24efca4913be) (w 0x158437786e71042 0x1b8c4fa83489043 0x20843f58a130a1a 0x15942b186e50796)) (q (w 0x165c22d86f90892 0x277c2b086ef0dce 0x292437086ed0656 0x292452589e10dea) (w 0x277e07e84429043 0xe5a524c5071401 0x1040018a4d914a 0xd24528c36b149f))))) (q (q (q (q (w 0x29562cb85d094a7 0x1a3420980bb07ed 0x295e0a081370c92 0xf14281813d13ed) (w 0x278437a85970dc6 0x115447f49f78de6 0x1aba47fc5430b2e 0x16da52cc0df01b6)) (q (w 0x131c3054a5b85ba 0x192437786e50826 0x1fac4ec856f0ae2 0x15bc496830294bb) (w 0xed43e885d10fbe 0x1bcc52e859713ee 0x208424989e10dea 0x150c3f4492d8dee))) (q (q (w 0x2976011815493ef 0xc1252fc28711bd 0x237c37c85b7057e 0x2304143813d0fa2) (w 0x24842db4a618de6 0x23fc37c82871243 0xf2c52b866d14c2 0x10a41f186e50c92)) (q (w 0xcac49684070832 0x1bdc41086e10dda 0x14ca496c9e10dea 0x27c43774a578a82) (w 0x248437c4a618ade 0x1b6c2b786ee94c7 0x19242098a6094cb 0x54437187eb13b2)))) (q (q (q (w 0x3ec0924a618796 0x1894346866d00ba 0x299e0a2813b0282 0x2992534c4130c92) (w 0xfdc1fa80bd065e 0x29845348a670c92 0x29860a886e30796 0x298a532c5710fd5)) (q (w 0x15b43774a6394be 0x1b9453289c714cf 0x20840a886e314c2 0x271e4f086f50b2e) (w 0x29324f8c3cb13e1 0xd241b5800300f2 0x15bc37789f10dc6 0x278437a87eb1182))) (q (q (w 0x10643728491080e 0x1b84376832b138e 0x29841438a6294c3 0x101c21483e30c92) (w 0x1bb4195892d138e 0x1bd437b88210dc2 0x150c2bb492d93c2 0x271e24b84e48aef)) (q (w 0xe62530c5950ba1 0x16642e84a6380a2 0x24b649686e694cb 0x1bcc2e587dd0925) (w 0x299c23b86e302a2 0x204a3eec6e71306 0x10644c14a67850e 0x1bb4195892d0fba))))))) (q (q (q (q (q (q (w 0x1f7637b88210dc2 0x24b63ee85650fd5 0x2722534c0bb024d 0x24b43ee86e30ac2) (w 0x278437a86e70b2e 0x28be51785b29393 0x15844d84a6b8a9e 0x1b9c2cb89c902a2)) (q (w 0x109c41089e10dea 0x1b84376832b0fba 0x3d43394821925a 0x16a616985a8925b) (w 0x1f763ee8a4b1041 0x208607d84550885 0x11024d8c2570ab5 0x26c42dc49c98b2e))) (q (q (w 0x4dc46049b18b66 0x28e63768a389497 0x1bc4536c365138d 0x119c1954a6f89da) (w 0x165c537446788ca 0x25f61f0897c94df 0x15b44ad4a719362 0x29d624c853494e7)) (q (w 0x29de1a9834f0a4d 0x29e629583590a51 0xe1401980190001 0x24c1e8860d0712) (w 0x1222000c3f507f2 0x150c47e401991aa 0x24e127855a8067 0x1bc21e8c9c11359)))) (q (q (q (w 0x17c62f886e70b36 0xae4306c24b0485 0x43c15c48fd857a 0x29ee27989b09383) (w 0xc0a53ec2db1471 0x275451e4a7f90b2 0x17cc2fe81b493ab 0x17ce27985b2836b)) (q (w 0x108e211841b0655 0x10ae219842b0655 0x17f61f083770fad 0x1f5e2a882d70b6d) (w 0xad415c809f0485 0x95e12b855c947b 0x157619083250fb9 0x16da4eac2c713a9))) (q (q (w 0x103c2444a8183aa 0x2a1616e84689507 0x29f2543c4f50b69 0xd8436a4a7d84a2) (w 0x1bba36ac3f50882 0x1bc428388d30996 0x2a2e1e583f49513 0x2a361c883510691)) (q (w 0x12ca547c5fd0b65 0x214419686ef092e 0x91c2a34a918722 0xcaa123c5330a72) (w 0xea4243454794d6 0x2a4e2ca873e94d7 0x1f7c45a4a958de2 0x2a5e39f86f0916b))))) (q (q (q (q (w 0x1b9c2b086ef0b2e 0x6c1994a998dea 0x1b5200dc3f707ea 0x150c43e43338796) (w 0x21f639f86ee8dab 0x11a254dc5970dcd 0x5dc25a4a9d8642 0x2a5437744b58992)) (q (w 0x168a264c6f50ada 0x14562a184830a2a 0x120c1cd83330dcd 0x1b9437a85f10dc6) (w 0x1ba454c84c911aa 0x2512241c6f51536 0xd4c1c844c986e2 0x25161b985268b47))) (q (q (w 0x2562476c3ad11d9 0x25f419549598762 0x21445148396952b 0xc9421a4a29867e) (w 0x31c46e4a99863e 0x2a7e19a8a2a9537 0x28b2436c37310d9 0x21b44ad4aa1928a)) (q (w 0x2a8e11f82bc90db 0x120c2b4855f13f1 0x2a242e844838dd2 0x2a9e1a18398954b) (w 0x120c37486070df1 0x2aa62b686e48c0f 0x165c5548a970ddd 0x29ea54bc6e70dea)))) (q (q (q (w 0x1fec5154a7b864a 0x28942b0844914f6 0x1b9c1e584830b2e 0x1b8c3038a970dea) (w 0x21f437487fd0be2 0x1b9c37a85970de2 0x1bc424b8246944b 0xc5c30b85610dde)) (q (w 0x289420688d50816 0x165c54b83ef0796 0x1bac373844d0896 0x168424186e90dbe) (w 0x622123c6f50c0e 0x159c43e4189832a 0x1b9c12386f10b36 0xc5e19284fa848f))) (q (q (w 0xfda205c8050c49 0x50c12344838796 0x185e40d82b68c0f 0x150c19f8a370fd1) (w 0x101c37b8439050e 0xdcc4f086f50c92 0xe541cb83510fba 0x1bb4123855d10c6)) (q (w 0x1b7e2f886e30dc2 0x1b7c20f89ef0dc9 0x15744318397065a 0x1bb42f886e3048e) (w 0x2ec24146df8dc2 0x27be53486e48dd7 0x227a512c9e10de9 0x1a3420f86e50176)))))) (q (q (q (q (q (w 0x227c52f86f6913f 0x192409b8493080e 0x1bb42ae88630282 0x1b7c0288a250dc2) (w 0x124c09b81410d1a 0x1b8c123855d10c6 0x1be437086ed0be2 0x28b442c89868dbf)) (q (w 0x11041e586f50ad6 0xd8419a83530dca 0x15744318395072e 0x1b8437685f10dc6) (w 0x1be42c882470fba 0x841ec8404913f 0x27bc19a88a3000a 0x91c2ae88630a62))) (q (q (w 0x1b8437685f10dc6 0x27ba451c0510d1a 0x14445186f50ad2 0x5043468649113e) (w 0x1f74373848d026e 0x91c36f844908c2 0x256c4fb46078c0e 0x218c20f833f0dee)) (q (w 0x17c437182470aba 0x1b7e20386e10dda 0x1fa2199c3330dc9 0x29ca3f4c6f70ada) (w 0x1b7a44fc39106e6 0x150c3f4889f12ca 0x107c20e895f0dee 0x1b8c123855d10c6)))) (q (q (q (w 0x163437086ed0be2 0x19b437c86e708aa 0x101c19984070c0e 0x1b8c123855d10c6) (w 0x163437086ed0be2 0x19b437c86e708aa 0x22d437c43338c0e 0x181c235837110a2)) (q (w 0x157443183330926 0x1b8c12386e10dda 0x2a2454846df8be2 0x149c4ad84c50de2) (w 0x27cc18f88510dbe 0x124c303846b06e2 0x1bb42ae88630666 0x91c2f886e30dc2))) (q (q (w 0xd2447f8a448dbf 0x124c2358371063e 0x1bb42ae88630666 0x1b9c2f886e30dc2) (w 0x91c36f866d0df2 0x2952199ca250c0e 0x181e37a86e711a6 0x18142798aa50a4d)) (q (w 0x1b84376855d10c6 0x17c437182470666 0x1f744298a7a8dbf 0x91c19986e10dda) (w 0x1b7e37a85970dbe 0x1fa618f83511455 0x157443186070dbe 0x1bb42f886e3048e))))) (q (q (q (q (w 0x21f2303c6e70dc2 0x117c3788a2b066e 0x165c303849310a6 0x1b8c2ae88630dea) (w 0xccc37086ed0be2 0x91e4f086e7048e 0x1ba2199c9f10ddd 0x114422245f18bca)) (q (w 0x1be42ec82468c0f 0x1b4607e86d08dbf 0x21f637985e3048d 0x1bd429384cb0665) (w 0x107c4f084f30dca 0x1bb437084070c0a 0x1b941e584408667 0xd942af85630dea))) (q (q (w 0xccc24984490de2 0x17c437186e70b7a 0x227e2ef86f68667 0x227a451c54d0b69) (w 0x21f436f82470666 0x22d628f85b28667 0x15843778a6f0b65 0x1b8c12385bf0a9e)) (q (w 0x1bb4370896108b6 0xccc44f89e10dea 0x17c437386df10fa 0xf2c4e44333848e) (w 0xcac1bd85268be3 0x25962f2824690fb 0x13cc29385870b65 0xeac2f186f3130f)))) (q (q (q (w 0x1b84216860510a6 0x1ba419982470dda 0x91c44f86df12ca 0xf2c4fa839493c3) (w 0x157c47986f50116 0x16ac19a858b0dca 0x149c2968a2b09ea 0x16f42f186f309a2)) (q (w 0x214c22483330dce 0x124c22f86e10dda 0x1ba436f824713c2 0x1b7e123889f12ca) (w 0x1b7c1d985e30de5 0x25943748333048e 0xcce0d384e6848f 0x1b921bac3750099))) (q (q (w 0xb7433746df881e 0x227e22784510e2a 0x1c024b2c59b0e19 0x267a4f0c70d0a12) (w 0x6ec15c49ef88a2 0x27de22c899e93eb 0x121a512c2870e25 0x69c0fa4a4588a2)) (q (w 0x29be20b880494bf 0x122228dc4ff0a35 0xc12539c40f08de 0x19ba544c287041a) (w 0x2a463138451026a 0x7d2485c58f1215 0x11741954a97923e 0x2a96249845d88c2))))))))) (q (q (q (q (q (q (q (q (w 0x5760fe81ff02b9 0xaf20fec5e50911 0x2aae15c8aa98496 0x1c24008800d0d61) (w 0x2abe1d08626955b 0x622558c5090e19 0x14b40c4c02303da 0x127c27f84c30e1e)) (q (w 0x1c02559c6ff0e1a 0xd441ab8ab11456 0x159c5594ab1863e 0xe5c38685070e16) (w 0x2ace38685090e02 0x132c2b68a991455 0x1c3c283870b1566 0x1c34284870109fe))) (q (q (w 0x1c1447f866e9533 0x10e453d81410e2a 0x16fc38486ff0656 0x1c4c27f870f1562) (w 0x28aa558c48d0e22 0x1c042b68ab1064a 0x1c3c55984cb0a12 0x1c34283870b09fe)) (q (w 0x141c38585671532 0x11445084a998e1a 0x2ace0038aac9563 0x1c0255ac5850a4d) (w 0x12f40f94ab78a1a 0x2aee10b81f49573 0xe6c2e585bf0911 0x2af61d98707080e)))) (q (q (q (w 0x7d255fc52503ed 0x2af43874ac18422 0x14243808a9909fe 0x12f455f4a998e1a) (w 0x2afe1ed83d6957b 0x7e2561ca8b0e21 0x16da562c955031e 0x13040fc4ac78496)) (q (w 0x101c2b38ac29593 0x1c52565c32d0b96 0x2b2c3814acd8b72 0x1c34283870b067e) (w 0x7da54cc7051532 0x2a644f04acb842e 0x2b3e04183969533 0x2ab204ec3db0139))) (q (q (w 0x130c38a818105ae 0x159c388849f11be 0x270c3854aad8dfe 0x2b3c3808aad15a3) (w 0xa1c248835b06a2 0x101c38984370872 0x1a3c40485cf0b86 0x192c05b870305da)) (q (w 0x10de3f5895301da 0x157c569c4830e21 0x1c142e78407086e 0x1c0221bc0b70e06) (w 0x125c4b58ad59346 0x1584388870b114a 0x2b5e1908a990abe 0x2b6624d853f0ae5))))) (q (q (q (q (w 0x127456c880d1559 0x10ec1438491072a 0xf8c1b58ad70e26 0x1c3421b8321064a) (w 0xadc15e8953034e 0x1bfc002800b0136 0x20242e485c3080e 0x192c04e87050fd6)) (q (w 0x276176868f01da 0xdaa21bc56715a5 0x2b3c1cc843b86de 0x1c444f8870a95a7) (w 0x2b5e203855f0ac2 0x2b4c380843715a1 0x39400184378052 0x173c20380ed013a))) (q (q (w 0x1c14176868f0fd6 0x1ac204ec0b70e06 0x2740898099086e 0x1fac40485cf080e) (w 0x1c0c38282ed0d1e 0xbb4347812f016e 0x2a64028838a813b 0x3b638283650b9e)) (q (w 0xac455f896f15b1 0xa1c07681310222 0x170c20386ff0c96 0x202404e82ed0d1e) (w 0x1c143868ad70e26 0x1c0c385832f0b9e 0x10de1d089ac81db 0x4e409d86270e0e)))) (q (q (q (w 0x1a3c2e180ed080e 0x26dc33740ed85da 0x26b609d81330e0e 0x1c142e785c91475) (w 0x237c2db87149477 0xf8c1ed80a5055a 0xd6c21c83e107ca 0x20dc0f7849d0986)) (q (w 0xa1c51d813100fa 0x127c1e589ad0c96 0x1c4c07685670e22 0x170c20386ff15ae) (w 0x1fac17588090b9e 0x27438182ed0d1e 0x1c34382870106ca 0x2ab40ce8ab881db))) (q (q (w 0x237c38a82db0022 0x1c243898573050e 0x27c438585610e22 0x1c4411b89ad0c96) (w 0x44455182bd0572 0x101c03e8837093a 0xbac40485cf0b86 0x1c0c176868f0fd6)) (q (w 0xf6e07687050e02 0x1c16b82390569 0x112422a871512a2 0x27c438884450e12) (w 0x19bc35881870e16 0x44c0858111032a 0x4c40fa81f901ea 0x1c041b280ed07b6)))))) (q (q (q (q (q (w 0x20242e785c9080e 0x1c14176868f0fd6 0x3b6386809d0e06 0xf8c21c813b0869) (w 0xac4561855f0a7e 0xd0c015849b03f2 0x2afc358832d06a2 0x4c4089811115a6)) (q (w 0x101c37f80ed0106 0x1a3c3f588090b9e 0x274381870505da 0x44c08886b0813b) (w 0x4f453d822281db 0x1c54383895112be 0x1114224845508a2 0x2b4c337870106ca))) (q (q (w 0x3d4089810b032a 0x1bfc09881f503f2 0x1c341fe85630e0a 0xf6e2b487090802) (w 0x14b43258a890e1d 0x158c38984910842 0xae415f80710c4e 0x63c0cc818901da)) (q (w 0x173c40483db00fa 0x1a3c3f585c30b92 0x62604e856d05da 0xf96203889f0909) (w 0xa1c200c1fb0609 0x10840c4864b03e6 0xae415f83e50e0e 0x170c1ed807d01da)))) (q (q (q (w 0x1c4c38285cf0b92 0x1fac176868f0ac6 0x20ca0c4c09d1012 0x2b521edca991346) (w 0x69c0dd83db15a6 0x1c2c38684970312 0xfbc2b683fd1102 0x1fac3478705013a)) (q (w 0x1724176880905d6 0x1c24559409d9532 0xf6e11f82b68313 0x141c38784f10e15) (w 0x15b443a43e589fe 0x17942e844358ac2 0x1c4a41bc2ed093b 0x227e20b840f1282))) (q (q (w 0x13724d6c07503ed 0x12ec1a983490ac6 0x2a26260818e9477 0x2ab6014840301c9) (w 0x7ca559c199031d 0x27c15a4ac38302 0x73c2954ad18572 0x20cc0388aae95ab)) (q (w 0xd9422248338db6 0x3ec23c8124955f 0x2b6e0d684e695af 0x12256ec2d30cd1) (w 0xec41c8404983a2 0x2b7e27684e683a3 0x2332570c1a709d5 0x16ca571c1630422))))) (q (q (q (q (w 0x9fc14e4a5794ae 0x2b8657082bc95cb 0x1704573c27f05fd 0x92c1724ae98b9e) (w 0xb145744aeb839e 0x2bb604d815895d3 0x2b140c781630381 0x2bbe5628043123a)) (q (w 0x23f221dc43b072d 0x5c41324af18376 0x55c0aa81f895e7 0xc3c188896a95eb) (w 0xcfc0238ac495ef 0x283257cc397072a 0x18ca57dc5cf0b82 0x8141018795076e))) (q (q (w 0x2bf61b084ea840b 0x89411682bd0e31 0x2c06494829c95ff 0x2c0e32a80dd0c8d) (w 0x2462582c8730605 0x24620bac17b02ea 0x12da0bdc30d0942 0x149c3d3430d82f2)) (q (w 0x95a250c4a90956 0x6b415242578b5e 0x37c06d8830896f 0xc00580e49233) (w 0x2c1e169899a81cb 0xe5a35fc3390d7d 0x2c261d88a2d06a6 0x2612585c3b11149)))) (q (q (q (w 0x4f409d863115ca 0x2b9623a883d00d6 0x16e2586c07f11c1 0x1fb43c544f789ee) (w 0x1fb62e785c10aca 0x18c4101813b130a 0x11d4035883d027a 0x2c3c5728866961f)) (q (w 0x37c06d820695cb 0xcdc4294207907a 0x2c462e38a46961f 0x1ac1d984d11499) (w 0x2c4e1a988a4949b 0x238a58ac3511149 0x219c13f8b178b9e 0x19e409d8985040e))) (q (q (w 0x11d4035883d026e 0x22942b089b0840f 0xc7c192845f06e6 0x81c425839506d6) (w 0x215c42a83970052 0x2b9423a806b107a 0xc7c1b5420792f2 0xa41038567114a)) (q (w 0x21544bc8397072a 0x215c23a883d15ca 0x22140158924840f 0x170413f8ae912fe) (w 0x261409b86790b9e 0x25e41cb806b0276 0x11d442a82070262 0x20f4572898310ae))))))) (q (q (q (q (q (q (w 0x88c2dc886c924b 0x66c2b2837106e6 0xabc0db827706d6 0xac0fc81f70562) (w 0xe544428b0d0672 0x14b258cc131072e 0x26243c584c1149a 0x7ec106828703ee)) (q (w 0x173c2e0898d05fe 0xe5c09d89850c62 0x1433c897f058a 0x24943828b19022e) (w 0x4dc4348979027a 0x2154103813100d6 0x2b944c1885708ea 0x9d40724207907a))) (q (q (w 0x114023813103f2 0x215c42a8395040e 0x11d44bc8ae51306 0x81e41e806b0276) (w 0x261457d87ed0e09 0xecc4c4820d0276 0x4f43188979040e 0x81e41e806b08ea)) (q (w 0x149a3f6c4970a69 0x19c310485589a2 0x16c316485780be 0x219242bc8570d2e) (w 0x1472432c06b083e 0xbcc347451d8746 0x17844ee42f785ee 0x1a9c07c86828bc3)))) (q (q (q (w 0x19cc35349258e4e 0x27762f187c892ff 0x181e2e785c90c0d 0x1bd2526c5650e55) (w 0x2bee36d8ae58ad6 0x6ce0d985ed0bfd 0x1eac00680070c1d 0x1c0ab81f28bff)) (q (w 0x1c0aa816f001a 0x1c38b4b19801a 0x212258dc721001a 0x1a3a58ec00d000e) (w 0x5bc58c42ef85de 0x173c2e184869633 0x2c862288704963f 0x7d40f9803d14b9))) (q (q (w 0x2c8e1e58a1094bb 0x273a303c3650c0d 0x115456642f785ee 0x2b4452e49cf8892) (w 0x2c660088b18959b 0x6dc566cacd0571 0x17ee17685fa964b 0x180a29bc3cb0a6d)) (q (w 0x2c9e3508007001a 0x2c9a28dc3a30a35 0x242a593c6a10022 0x156a594c2d308aa) (w 0x2cae2dc85b507ce 0x73c596c2690569 0x2cbe59386910392 0x6dc597826d03e5))))) (q (q (q (q (w 0x23041738691164e 0x9b62fd828d0512 0x146a597c21114b9 0xbb4136451b8b86) (w 0x14b41bc890484db 0x1f44a94b318a52 0x32408881309667 0x2cde11d82b6966b)) (q (w 0x2ce62e6832f0971 0xad259dc3a1090d 0x65c0f94b3d84a2 0xd941c54b3f8336) (w 0x205a5a0c5cf0b9a 0x172459148178742 0x2d061978b409687 0xf5a5a2c2db1479))) (q (q (w 0x21dc2ad4b4787ba 0xcbc1d0838890ef 0x1c8c314871f0e32 0x2d262e785cd0e36) (w 0x14a4224848b0f4d 0x18d43c7840d10de 0xb9425484ab0f5e 0x6dc0f580110bd6)) (q (w 0x20c5a48b37057a 0x4c4028856f0ae2 0x2cdc0e582bc9693 0x4ec5a488151472) (w 0x9b413481330272 0xa4414482eb05ce 0x13d45714b49851a 0x2d3603e81309697)))) (q (q (q (w 0x2d3e0db89530571 0x4ec4188817109d 0x1adc30d80150ae2 0x1f403b80710402) (w 0x9b42e785c30262 0x205e5a4829105d6 0x15c42e785c30031 0x1b8c09d86e90742)) (q (w 0xa4409c86250402 0x205c1758b4904da 0x291200cc26d0262 0x9b441985cf0b86) (w 0x19bc38282e905d6 0x6413681310266 0x4ec383481785d2 0xba41368019102e))) (q (q (w 0x92459e401981d6 0x2b641e38a10902f 0x66c0c482530526 0xac1a1834103ee) (w 0x1c34303870115a6 0x3d42e482b1036e 0x114403e81130dfe 0x3b43f5813b111e)) (q (w 0x1bec382810b0cde 0xba400c826d05ce 0xb9c40b86fa8c0f 0x7c2508c60705d2) (w 0x1c3a522c19b032e 0x29140c48b2f14d6 0x223c22886071422 0x19bc09c813b0c4e)))))) (q (q (q (q (q (w 0x444085807d0e0a 0x1fac37d86ff01da 0xb9c13685cf0b86 0x1562303c01905d2) (w 0xea43b0455990ee 0x114434448778742 0x60c0fc4a11889e 0x213a535c607148b)) (q (w 0x2cbe38f81130222 0x1c9c39189390c51 0xb9c2e685c30e56 0x4ec59782b51273) (w 0x8441078267030a 0x7d40fc895303f6 0xa4400c82e714d6 0x64096826d0c0e))) (q (q (w 0x15c44fc4a6b84da 0x114414885cf0b86 0x181c09d86e90dce 0x9b440a810b0cda) (w 0x29ac59ec2eb0032 0x444390801094d7 0x2d0e2288b428e43 0x19f43c787810f56)) (q (w 0x2d26003856b0276 0xad458c82bf0801 0x17ac5a4862302b2 0x2c6c089810b0ae2) (w 0x29ac0b78a390e42 0xbac17382790b86 0xa34144801901ea 0x2d22311c26d0c0e)))) (q (q (q (w 0x17ac0ab8b1b0216 0x3d4173816f0e42 0x6dc59e47218086 0xa2414686230e42) (w 0x28e613680190c0e 0x20540c1807d03ed 0xa3439081c91472 0x9b400c86070512)) (q (w 0x10344db4a398c46 0x173c2e1813b165e 0x181c148871b0e56 0x1c5c38e81070ce2) (w 0x9b431180431472 0x1aba148c2e70032 0x28e41488111036e 0xa24175826d0e42))) (q (q (w 0x188c0218607051a 0x6630385710032 0x26f2136c9610a59 0x1bca148c5cf0b86) (w 0x192437786e91356 0x26ac39346078dee 0x1c7c22886708c47 0x642b1829a8e43)) (q (w 0x173c2e189b68537 0x15c417480ec937b 0xa6e2b8829a9473 0x29ae07080250261) (w 0x284433c84590f19 0x19042a1863c9423 0x2cf62e1857a9637 0x2d2638182f30dc9))))) (q (q (q (q (w 0x90a5a8c5490b69 0xdec27d4b538abe 0x2d5e16b82b496ab 0x1c2a5acc19703ed) (w 0xba40c44b5b85d2 0x2b662b38ad896bb 0x1c525afc2e90e09 0xba43134b6185d2)) (q (w 0xc7c190846a96c7 0x236e50888da88d7 0x28429f85670935 0x16da24dc01307b6) (w 0x94c508c5b516aa 0x14fc2b48b4696ab 0x2d9e0c381f696cb 0x84c0bf806d03e1))) (q (q (w 0x8401381f696d3 0x8541088b2696d7 0xddc429846896db 0xf0a5b7c3e708ce) (w 0x66c2944b71864a 0x7dc01f81c096e7 0x65c0b18b3f16eb 0x2dbc2dc4b778336)) (q (w 0x132c2944b6f8b6a 0x2dee2f2848696f3 0x277a5bec47714a9 0xb5c2da49df8b3e) (w 0x17ec24e4b7f8aa2 0x141c5c1c5651703 0x1a942cd85610d46 0x24225c2c48100d6)))) (q (q (q (w 0x1a725c3c81713b6 0x134434d8b8510a6 0x1f5c35086950a5a 0x19142f28a82970b) (w 0x1a742b182930d32 0x17f4449858b00d6 0x1a8434a839b0a3e 0x1ac5c04a838a26)) (q (w 0x1ac4cf4b818902 0x141c5c0499f8902 0x158435486a30b2a 0x6fa5c0c5650abe) (w 0x205c0a38043042e 0x118c2c582931212 0x2e0434e8853085a 0x1a945418b850a42))) (q (q (w 0x1a542a887d716fe 0x162a541c5a10d42 0x149c29685ab0336 0x224c2168b8589a6) (w 0x1684350869510a6 0x101c4cf4b898a26 0x2e2e5c4869d0892 0x2e2c5c2839b16f5)) (q (w 0x11245c4806b0d3a 0x1aa42ca8b8296f7 0x1a8c35285070abe 0x158c34c846f0ac2) (w 0xa5416e81469707 0xf042a7858b0b6e 0x2e0c34e8961170b 0x134c35086950a5a)))))))) (q (q (q (q (q (q (q (w 0x2e2e4b084929707 0x17943548a610d49 0x153c5c5806b0d3a 0x1a3417b858b0a1e) (w 0x1a545c18b6d0336 0x157c5bd84d30d42 0xbde2b086a30aca 0x1a7413f85e505fd)) (q (w 0x10ac30285fb0c8a 0x16cc2db84f3057e 0x159434782f70b02 0xbde5bd86a10d2a) (w 0x2c9a5c1c8c50a69 0x1a9217bca8305ee 0x1aa42cc85e50e7e 0x1a442b0855f0d46))) (q (q (w 0x1ac17b856505de 0x5e434f4a838902 0xf04346862110ae 0x14b435188ad16ee) (w 0xbbc347819b0ac2 0x2e240a884d30aca 0x162c2a78b8a8d1b 0x2a0c34e8b890d1a)) (q (w 0xbdc350869509a6 0x191405e894c8d1b 0x1a3c17786990d52 0x158c2af82790526) (w 0x1544348858b0aca 0x1b0636083ec8d3f 0x1a6c33483cb13bd 0x1a8434a844908ce)))) (q (q (q (w 0x1b0419548578d52 0x16cc462825509e6 0x1a5423788570b6e 0x1b0635485990d42) (w 0x1a7442988b50925 0x1a64354822d0d82 0x15942b1855f0d1e 0x1584351869f09a2)) (q (w 0x1a543468b270aa2 0x1a3617b86910d42 0x1a5430288530be5 0x1ac24e469f8d42) (w 0x1674268869f0d3a 0x1a8c2c386a50a0e 0xbdc34882e70996 0x16c4293449d8d1a))) (q (q (w 0x2e04302869c8d3f 0x154435285b509e6 0x1a5435085fd0d3e 0x1a7c5bd8b268d3f) (w 0x283234fc49d0d1a 0x1a3c17781fb0bca 0x191434e85650a5a 0x16cc279842b0c0a)) (q (w 0xbbe2c086a10d2a 0x21940fec1fd0d39 0x1a544be88ed12c2 0x148c1cd84070d42) (w 0x1ac0fe46c185de 0x1b0429484f30c0a 0xe6c20386a10d2a 0x127434682f705de))))) (q (q (q (q (w 0x15442d941fd8d3e 0xbde2cd869a85df 0x118c1368217028d 0x16dc350869508b6) (w 0xad415b8043037e 0x1a364df85b6893b 0x1a7420b889b05ae 0x1a7e0fe86ab0c8a)) (q (w 0x1a7a360c3bf0655 0x211224ec2d7093a 0xb842dd469f8bca 0x2354374484588ce) (w 0x1cac209864c90af 0x1bdc20986e490cb 0x1b6c32485650ae2 0x192c2b886549137))) (q (q (w 0x1c4c209864a91ab 0x20c03883c4937f 0x2a0e1ac84de878b 0x2dde32384130c35) (w 0x2dee20684130cb1 0x2dec332840f0f31 0x1dac20b865496f7 0x277a5bdcb7b0ef2)) (q (w 0x15c44184b8188a2 0x198c20787969713 0x2e3e01f81f2971b 0x1fd25c8c17d164d) (w 0x1ec57c47f58b9a 0x2e3e5c781f695f3 0x7da5c9c37d0099 0x2c225cac19d0332)))) (q (q (q (w 0xdac3ed4b09863e 0x134c5984b97863e 0x2e6e0f782bc9733 0x2e7606d823b0262) (w 0x286a5cfc0771191 0x1d1c50dc5cf0b92 0x3b42b5874b0796 0x20c41748af70e5e)) (q (w 0x22140888a3902aa 0x28e609880f50226 0x2e860aa8af70d6d 0xadc15c81bb15d9) (w 0x2e9617487029747 0x17425d3c0f9054d 0x15541954ba98a16 0x32406786b09757))) (q (q (w 0x127e18a849e975b 0x81a0adc4a702b5 0x74c35a420787de 0x95e1f38256894f) (w 0x17ea1bac03b06e9 0x79403546b59116 0x276174809c83cb 0x2a22445c0e31231)) (q (w 0x15bc21a49198056 0x132618884c8886b 0x285a544c0d11759 0x444cc4a178bb2) (w 0x2eb61d888549333 0x242a36ac5d30da9 0x11d4241490b8baa 0x2d2e0b58b4a975f)))))) (q (q (q (q (q (w 0x1b5a4b9c47712e5 0x11e441046d788ee 0x204623c88109043 0x1fa24f8c47713e1) (w 0x11f451f47e986ae 0x11ce2398836947f 0x5ea1f2ca9907c9 0xc3c51d415382a6)) (q (w 0x1476281851c82f7 0xfca41bc59d15b5 0x174c46f43f38026 0xce2ca803291bf) (w 0x6ca51dc00315f1 0x5ac42241b3829e 0x2b6e0b18b98908b 0x23fa57cc5d30ba1))) (q (q (w 0x17642d348ff8ba6 0x27fe2ee89fe9733 0x11025d8c475088d 0x11e43754bb388ea) (w 0x78e17581e28dd7 0x2732506c2e91419 0x5340ba49cd85ce 0x5d623e8a68829b)) (q (w 0x2df223ec5e31651 0x17742444a698a12 0x14562e585149653 0x28da5bec47f0ba1) (w 0xb9c4ea4bb58bbe 0x2ede236848493ab 0x20824ccc16f1331 0xbc440848218b22)))) (q (q (q (w 0x204623a8a8a85e3 0x126a51fc2f5147d 0x142c41b423f847e 0xce2ed80328937) (w 0x178241bc46d13dd 0x5ac571447188e2 0x27be0058af08bc3 0x288a545c5091345)) (q (w 0x20c5694a2388ee 0x27362ec89cc95a7 0x14522f8c4750be1 0x17944ea45158b7e) (w 0x2b8e0e684fa93ab 0xdaa049c53b0125 0xbb42e84af1808a 0x2eee10b826c9773))) (q (q (w 0x27425dec2d31731 0x3f459149d18a02 0xc4784bbf88a2 0xac25f8ab291e3) (w 0x2f0e1b084e49783 0x7cc5c781cd0381 0x2f1e18f8904978b 0x2c2e4a38b0b12d5)) (q (w 0x2f2625484ab0a51 0x2f2e3b3832f0f75 0x6360b2856f0319 0x2f360c2817d1199) (w 0x22925e3cbc709b9 0x2f465698bcf972e 0x2ec25e9c0470bd1 0x2f5e1ca8bd586c2))))) (q (q (q (q (w 0x18fa5ecc04314b9 0x173c4e14bdb8522 0x2f764f8877c9387 0x2f7e06d80df15e9) (w 0x2f8631983a30ead 0x17245f1c3cb1761 0x20403d860297cb 0x2fa65d7869a97cf)) (q (w 0x2bd25f5c081121d 0x37c13b4bed8022 0x4430d4bef8306 0x2fc63d78007001a) (w 0x1daa5f9c0db0261 0x2fd63cb877d175e 0x1dea5fbc32d1315 0x4c25fcc7770a86))) (q (q (w 0x11c43f4bfb816e 0xd1a5fecbdf10ff 0xdf40274bff8642 0x30060be8276809f) (w 0x1b52601c099056d 0x13d42dc4c0588aa 0x226c4ec8856980f 0x13d42ac8a8693b3)) (q (w 0x30262b886e48ab3 0x1bda4e1c4131385 0x12c0ec4c0b8aca 0x303600281148097) (w 0x552607c2351331 0xe8c3b141558022 0x125c29c4c118c7a 0x1f242a187c49827)))) (q (q (q (w 0x1fb62e487ec982b 0xe6258fc3a9163d 0x452499c0811266 0xadc12c81bb012a) (w 0x11408a4c17856a 0x1c0a60ccad10572 0x231450049bf937e 0x28062e686990d46)) (q (w 0x2d4e15a8ad116a5 0x136e26d83590b45 0x168e546830f0721 0x2045534a8d8922) (w 0x242e169890a954f 0x306e16a82350565 0x9dc0fb8213181d 0x1b606a818300da))) (q (q (w 0x121260ec23d0569 0x60c3014c1f96f6 0x308e5b688c09843 0x180a28ec51d0c41) (w 0x8404c8c25807a 0x172446284e6984f 0x1ab435284ef0b9a 0x2fa62098be889df)) (q (w 0x224263849d0d4d 0x173c2e1857b0afa 0x6413c82e70d22 0x1aa413482530d56) (w 0x104c2b5856f0d46 0x6432285650d56 0x170c40685710d32 0x1594355841304f2))))))) (q (q (q (q (q (q (w 0x15c434c80190c8a 0xb9c34881b7164e 0x1a9a24ec5fb1182 0x139c27685291046) (w 0x1a942e685c90b86 0x6840cd86a3118a 0x104c2b5856f04f2 0x6432285710d32)) (q (w 0x12760d3849d0d56 0x2302406c16916a9 0x127440b829f167e 0xb9c34885fb0aca) (w 0x104c5d7449d8032 0x2d5616d8b269047 0x284459583170ab5 0x240078602862f))) (q (q (w 0x30ae5b681f29853 0x1a9260dc10f1835 0x15942fd451b8a36 0x1ab416b8b54985b) (w 0x15ac0be86a9180a 0x43413b86690d36 0x2b4415e82bf0132 0x8ec61686ab093a)) (q (w 0x230417386910bf6 0x43c61088c096ab 0x30862fd82e70d22 0x1aac3568c050d35) (w 0x15ac35482bf185a 0xaf461086690bf6 0x30865aa82e70d22 0x230416b82db1721)))) (q (q (q (w 0x17ec17386911842 0x30860108c249723 0x9dc61081f91181 0x2d542fd849d1722) (w 0x2e461738691057a 0x8340f880690c41 0x147434b4c2183f6 0x2f9c0fd8213098e)) (q (w 0x15bc0fc81f30d46 0x303c0be8c2b0d4e 0x1aac2e186a105b6 0x17ec11a8b55185a) (w 0x147617386911722 0x3084034851b0c41 0x30865aa8be70d2e 0x2da4310820d0a35))) (q (q (w 0x14743568c210c06 0x2e4411a8c2b0d4e 0x1a5c17386910bf6 0x7ca28dcb5517ce) (w 0x1a8428d8c0f039e 0xb9c34885fb1722 0x1a8c3f686a48a37 0x224112851b1156)) (q (w 0x2e4411e86a90a3a 0x30b417386910bf6 0x6145c186a28a37 0x172428e80890a36) (w 0x8f43548225185a 0xb9c34885fb1722 0x1a4415a851b9182 0x74c595451d85ce))))) (q (q (q (q (w 0x8945c14621862e 0x307435485c90a3a 0xb9c34885fb0a36 0x1fb62b786a28a3b) (w 0x297228ec5fb0a3a 0x30a428988c10c42 0xad411a82b916aa 0x3074354851d0112)) (q (w 0x1a442fd851b185a 0x2974460451d85ce 0x8d428e86a71846 0x30a428d82b50572) (w 0x17ec173869116aa 0x1a9c18b84ee8a37 0xb9c34881b7034e 0x15bc35185650a36))) (q (q (w 0x740d2451d8bf6 0x180c28e8c2303ee 0x8d411d8c0f04e2 0x6dc2fd849d0d42) (w 0xb9c348851b0376 0x6966138276803b 0x2c9c611817d03ee 0x146c0db85fb093a)) (q (w 0x692310c2e70d22 0x146c2fd849d03de 0xd841cc8696834b 0x17241fc84eb065e) (w 0x146c0d385cf0b9a 0x3543228b558826 0x60c13b80b70052 0x230435285fb093a)))) (q (q (q (w 0x1554476869696d3 0x7a4598852d1672 0x43413b8c1702e2 0x2da430180130132) (w 0x17ec24e86a10c42 0x69428d81bb036e 0x23041738691056e 0x191414388e68c43)) (q (w 0x264111860300da 0x15043fa827703ee 0x13bc26381651422 0x69431086a70a3a) (w 0x170c350801d056e 0x6ec0db81a7093a 0x15c434c85650d56 0x17ec2b786a3118a))) (q (q (w 0x146c17386911182 0x2643fa8276803b 0xadc0d28b690c06 0x23040dd85fb093a) (w 0x1a8c17386910a36 0x1a5a036c4c50d56 0x180c5ca80811402 0x1314036823b181e)) (q (w 0x1a8c34c88c5003a 0x1a842b785650ae2 0x23040dd81b70bf6 0x7628d82e70d22) (w 0x1aac32288c516a9 0x8401480d50d46 0x1a642b78565016e 0x12740c1857104ee)))))) (q (q (q (q (q (w 0xab446086a50bf6 0xb9c348851b003a 0x3565e38b3080db 0xb5c27786a7179a) (w 0x1a840be81e9164e 0xb9c34881b7034e 0x17ec2b284af0a36 0x32c5f48644834b)) (q (w 0x1aac0d28277016e 0x1aa42fd849d0aca 0x1b4301801d055a 0xb9c34888c10376) (w 0x104c46f401d8a36 0x1a6400e87ec80db 0x17ec2b585fb0ae2 0xfc0238394803b))) (q (q (w 0x6962bb86a6807f 0x162a000c32f0001 0xada12bc257091a 0x158c4c2449d85ae) (w 0x150c5de864289df 0x171c2b48663026e 0x1914277866500d6 0x11244c2865708f2)) (q (w 0x23542b18b0089df 0x4f430e8acf0c92 0x13bc3338853066a 0x81c4c284790c8a) (w 0x1ac328865b0cae 0x2ef2277c06b091e 0x13bc4bb451b8a86 0xfbc0708b0289df)))) (q (q (q (w 0x34003866a8a3b 0x2b42310c7a30022 0x1c0ab47ed836e 0x1c35b47f58022) (w 0x23163ad8011001a 0x1eca500c2e70551 0x91a580c50f0a16 0x3e433c4b03902a)) (q (w 0x292624b8a4881f3 0x1c8a24dc4970935 0x16644724b3993e2 0x3e608280f891cb) (w 0x1c7438d89f10e31 0x1b125aac7290e46 0x5e449b4b6986ca 0x70c0254b8385e6))) (q (q (w 0x16642ca87248097 0x31c05c86548387 0x2f1e2ee85d09723 0x186442784511091) (w 0x44003884e979b 0xb9c49b4be9801a 0x8c0e081f4926f 0x4143344c178006)) (q (w 0x11e434b4c1d81fa 0x3ec3384c2188ee 0x62c60b818e9847 0x2ec381418b832e) (w 0x2fa2612cb910c96 0x1c3044be98f1e 0x309e3cf800d0022 0x1ee22ffc0110bfd))))) (q (q (q (q (w 0x1742614c71302f2 0xedc2964c2b80d6 0x174c2eb893e985b 0x30c617382a6985f) (w 0x35e06680d702ad 0x30ce34f85511139 0x1fba2abc3e30aad 0xf2c1104c3580b6)) (q (w 0x30de176801c8443 0xe1c19783650f65 0x142c3af4c398712 0x177c3e34c3b8a22) (w 0xa544624c3d8bc6 0x1c455d4c3f8526 0xcbc28683889577 0x258e0b489629883))) (q (q (w 0x310e3b984ff0ee9 0x5fc0fb4c4589ea 0x31260fd8a16988f 0xb42625c05105e1) (w 0x165c3b442cd859a 0x31360ea8acc85a3 0xada627c44f0ed1 0x4344184c51846e)) (q (w 0x3156082876898a7 0x7d2464c0691191 0x4042f34c5780f6 0x246e173891a98b3) (w 0x176462dc2e705fd 0x7345984c5d858e 0x8442f54b7996f2 0xb9c2e84c5f842a)))) (q (q (q (w 0x318e41e89cc98c3 0x1da2632c2e71855 0x21ca633c2e71432 0x141c3b88c5d0ac2) (w 0x176417f4c6398c6 0x31ae1b284e498d3 0x318e38d8c630ee5 0x21ca633cc670d31)) (q (w 0x4cc4c04c6d8abe 0xa9e2c982e7054e 0x31be6368c5d0e35 0x1ddc11682c7054d) (w 0x1c6c62e827f0caa 0xa0462e42a78e06 0x318c63782a698e3 0x318e46e8768854f))) (q (q (w 0x14452f4c6f984a 0xaa617381250552 0x280252fc5670ee1 0x2dec2bd4c73834e) (w 0x26064c08c3098eb 0x195263bc0c30bcd 0x14243b94c7995ce 0x1dd4280890698f7)) (w 0x31fe298821518fb 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1271292217673407947080801596536380030198497314),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,12416393279),(13,807167736690852362737047683144),(14,10603716638),(25,4612231017211802509404),(31,114363102224523),(36,797222905616375946),(37,39216363952735839507381492535377657994),(39,1067447680156934282),(53,1835103),(54,4612231017210057261081),(68,9298275992726473170974),(73,136355885252787),(78,14564114495),(106,623996742093045888653330841768),(107,7932973744041330139274),(114,963870386017198219),(118,6899902026121131114550),(124,85765866643483),(166,2089335797133173826439968242941962),(168,1085491220020134095),(169,29922832695026112912244742),(170,564559297457987292910505246854),(171,873792345753075846),(172,873796743799586950),(173,1859767),(174,14905419600110645796898),(175,873793445264703622),(176,873797843311214726),(183,107214464712872),(186,391847254522273806),(189,8597119600884155211944),(196,819754099772031030),(197,69520097649902595933044903),(198,824258249289425030),(199,1035927981128999046),(210,594258976039088327015111786526),(212,2170465435547780508135207559380998),(215,1049409090042626104),(217,163425616307353245215308726278),(218,2150183021712667094620374800023562),(222,102266259734699),(223,95669055742090),(224,102266125508746),(225,12483256435),(232,1085481323207401670),(241,495422350444281870),(242,113812541005919),(243,3800457151388492054542),(254,9335174030106943537182),(256,932332543839166510),(258,8265082711149895884847),(259,778327),(271,131953275027600),(272,36876517660835281210138679),(281,2312442300355490579888528234397714),(287,1099011912359174291),(288,1089973376620331187),(289,1089971177462849682),(290,1089973376620322962),(291,95663820357678),(299,75264561540101164989128888),(310,72846340947976033335263408),(328,436897547668676625),(332,136351858475181),(333,14429921343),(334,52230560800785),(339,963872587053506646),(340,435807788834490922130297053210),(358,15089999657227509891106),(360,117655999504470),(375,1139547610761887925),(376,50031738740750),(379,86869673861150),(390,4058752127206894788655),(393,133055269994707),(395,76473708765688919074701484),(409,6309335972843594014818),(418,963883583378350214),(419,1035941177416278150),(420,69521130771167260737863874),(421,1035945575865442438),(435,262466865186225991416331452422),(436,13826097355),(437,13691871370),(442,111611974123661),(482,72543260834744847966658703),(484,2028466291749516060052333485178886),(486,8412728726838417309849),(488,52593586392043681974181934),(490,136355079839911),(491,117661972979858),(492,133055135768722),(493,1094478076094660755),(498,62569327575904597452873782),(505,7637794320262058107023),(512,97315369484344),(517,52593586324489687966351406),(529,9187505488733838868674),(533,9187505488733100589209),(538,127008626122806),(539,576514084523597841),(541,932356736584630410),(558,8412728729037172129949),(563,9335079443521531822237),(565,138553297805468),(568,62128917250127),(569,67077592064031),(574,563012083009675293),(577,4243174525351855054870),(581,508960090381549585),(586,1022377595532795974),(588,194620672491619),(589,4243237584543737667631),(590,1139513522210095258),(591,1982691),(592,15369633904),(593,13429788193594314162220),(595,15906513073),(602,4464607518428148195369),(603,36876185380734129878220847),(612,1026942225639629000),(620,1117024664621465768),(621,8855486620551492485288),(622,1117020816129196200),(623,1117024664621220008),(631,121506236194840),(632,8892371093803075444872),(635,1139531665762648237),(636,138554573168844),(637,131957301805228),(638,9298244508218461757648),(650,2535603294400293739227754827317336),(653,4612235524110098858013),(654,7932816107608877383704),(667,4501528034769931788338),(675,626472924366137526820678467778),(683,1135043461982863577),(684,76473708765689468830515373),(685,1117027414004367540),(686,1013427025824710702),(699,4612231017211802476632),(721,8486479672687237652682),(724,4612194984015528943645),(752,9150670557827942441133),(755,14351864145614343323654),(756,8486466158039661658246),(757,963869287847886934),(758,14942159955973048975366),(759,14315123789751604543522),(760,517964540790104138),(761,1139544862318362829),(762,3187043),(763,14315123807345938333762),(764,3187015),(765,12215107647),(766,1026942225639678146),(767,8929251051358054056050),(768,16980418748),(769,711649014735487006),(770,9187505493132019597506),(771,614090803521236669991085342766),(772,1035908187906162790),(773,576527279736946713),(774,1089975025887764626),(775,1089951383434608754),(776,1080944184179867760),(779,73449401725068866288173190),(780,702641815480746012),(781,1116972981198831736),(784,98967590600810),(785,594267438372170602137740836889),(789,68723436617776),(803,684627416971264024),(821,80273610948714),(825,47832447049754),(837,1884387),(838,76473560948480370761515096),(847,16913268865),(855,783706608773414958),(856,819735405792378934),(857,96218408665137),(858,100065155334207),(859,927821796849270862),(861,806178421851078678),(863,1085481323139809415),(864,72846193301957052991029393),(865,136354944974934),(866,414381198463688735),(868,68725987041368),(870,396364600662482975),(872,4243165518152532975645),(874,563016481593065532),(875,3948067152569081397327),(876,1135006073687965820),(879,7895990143215137570841),(885,4243161012903637934105),(907,837749804301860922),(912,8264979100320718872634),(926,8053899350),(927,4722915980854969483326),(940,136346555850807),(1000,95667176218673),(1001,126457662546031),(1002,60480119693347),(1003,1139547609687875765),(1004,113813010628689),(1005,113813011112078),(1006,8301953677456122576942),(1007,131956831797359),(1008,576494840922365969),(1009,9150621011629736509529),(1010,3579078225698459410463),(1011,576522878871601169),(1012,14564319433),(1013,12215238719),(1014,846779546028318867),(1015,51679127060494),(1016,4722915984153504366654),(1017,66524144877606),(1018,68915929865476964667949194),(1019,1026940026280878283),(1020,68916778559838786648817806),(1021,896268008799526994),(1022,941322697374941272),(1023,576522878871601199),(1024,1080949679992873053),(1025,1080949679992578107),(1026,508960090515767313),(1027,1523835),(1028,12483739711),(1029,131956831281259),(1030,1139542659738050741),(1031,16711041110),(1032,517963990832963654),(1033,62128782770193),(1034,12483674175),(1035,102816753819818),(1036,7637848342013284106256),(1037,8965991420966902775942),(1038,968374535870169230),(1039,102266461053066),(1040,562999986703556637),(1041,4464630029828476837910),(1042,4612231016111619637304),(1043,596757225119620152176533700742),(1044,139104596893867),(1045,1085497268139466959),(1046,70372771102751),(1047,1139513522008596634),(1048,963850593868234838),(1049,55011991501149145550733358),(1050,76168193357941247314985006),(1051,53332421574685),(1052,70372771192880),(1053,123155906568222),(1054,14362591327),(1055,136355750281302),(1056,138550948356154),(1057,123157785616442),(1058,76473561164692741804105885),(1059,15033442394),(1060,80273610948698),(1061,138552827412575),(1062,1134987379708313724),(1063,1008886590141939808),(1064,1040449725382910154),(1065,9335079445721964413122),(1066,1121528814205796553),(1067,9150593984535890436142),(1068,131953073455153),(1069,544987785405521937),(1070,8053997654),(1071,8264857495984155508782),(1072,837765749099683982),(1073,8412728724089973891266),(1074,9150422813659485626426),(1075,117659958763574),(1076,15369683039),(1077,8744306190573187645514),(1078,623996742093014362358575358152),(1079,16980418780),(1080,1117010361103884343),(1081,1117010367546572857),(1082,9150593984536427307062),(1083,1080977166776803345),(1084,1117015865104793657),(1085,932341891634380959),(1086,596757225045801650684908077250),(1087,7490202348875288789131),(1088,7651115062),(1089,716150965162065966),(1090,842260551895662682),(1091,788217356300238987),(1092,842269348257251467),(1093,824246153117778006),(1094,4464621029226829250616),(1095,123157516910655),(1096,932341340804694166),(1097,68010231755542662560481310),(1098,136350046101534),(1099,136353804197974),(1100,9335137992517120303182),(1101,783709904019308590),(1102,16644833409),(1103,819708464468508697),(1104,623996742093014362358575366344),(1105,1139544312226742453),(1106,1035945575462789254),(1107,131956831969391),(1108,131951999442974),(1109,1040432130981970062),(1110,1035941174596984862),(1111,1089997560506671187),(1112,113260301770782),(1113,138548934582331),(1114,9335151512112900833489),(1115,1035930179346415677),(1116,1089973374874959933),(1117,842269348726947979),(1118,1135002774078464046),(1119,138548934950973),(1120,11678236735),(1121,136350046027871),(1122,927840490828922958),(1123,1008892084880662555),(1124,842269899086766219),(1125,932347939015483531),(1126,74962293209726508034556072),(1127,16107036775),(1128,132505715417264),(1129,16107552879),(1130,83568655515672),(1131,123152752181295),(1132,123156980162656),(1133,138553498763357),(1134,50031738740758),(1135,563016481593032760),(1136,1040445877024571527),(1137,68723637944349),(1138,4243030393119402549274),(1139,4722911482202070384665),(1140,4722911482202137485337),(1141,4280162597888548659250),(1142,8892357580805304344770),(1143,9298244482376448442537),(1144,102265051635847),(1145,833263249520951440),(1146,118761685803158),(1147,1103452285570973752),(1148,932336942758183047),(1149,1035927975893524519),(1150,8929066404872709161106),(1151,563016481593057309),(1152,65977879126102),(1153,131949046661206),(1154,138554371571884),(1155,7651246166),(1156,102816753819802),(1157,563012083009683485),(1158,1040449725315760270),(1159,936862532081139847),(1160,279253416017076246),(1161,4722911482203815600184),(1162,563003285842771994),(1163,136353267253343),(1164,109413622153383),(1165,74961296842296063217336379),(1166,837765749099577482),(1167,97315369500732),(1168,9335151500560981016632),(1169,97315369500728),(1170,8855274911783164182555),(1171,8486322025257252348046),(1172,136349642858551),(1173,36876480744837932821069866),(1174,85217990074399),(1175,576527276918104112),(1176,96216797241383),(1177,932356185352691847),(1178,576494841123766301),(1179,517946396499173414),(1180,614090803521065516708879917104),(1181,1085497268072218825),(1182,8265073677566389452943),(1183,123153356161078),(1184,16710811702),(1185,136352528539703),(1186,1085495067505434827),(1187,936862535503962271),(1188,33249260347934903160397838),(1189,544965794837291033),(1190,4243030392569445408790),(1191,139104060407989),(1192,1139531663749259406),(1193,103915594293390),(1194,96218677321870),(1195,252231819058208790),(1196,1085485721589465289),(1197,74962293209726508034818248),(1198,8744306190573187448874),(1199,8412728726839155589314),(1200,8892357587952331268290),(1201,136351858401432),(1202,100063813263414),(1203,1049399193229639718),(1204,15369617503),(1205,932356186829086879),(1206,1085491219147604166),(1207,1103452285570842680),(1208,927821796849270879),(1209,3948017612972643049501),(1210,113261912252470),(1211,113259898986520),(1212,14362984543),(1213,1094477526070542490),(1214,139104060383445),(1215,8855148785700199391258),(1216,64683287283020095793094706),(1217,117659421892654),(1218,117657945497624),(1219,76473745654662473696542925),(1220,131955757547615),(1221,436897548205604886),(1222,70372703993885),(1223,8254881848),(1224,131949650641003),(1225,391847254522282009),(1226,562982392370028570),(1227,36876480672772091640733722),(1228,1026919683100868776),(1229,66524614721592),(1230,1121528813870252208),(1231,6510313560),(1232,4722861937658837033022),(1233,36876296263881448235851818),(1234,134702725243050),(1235,355818457503318033),(1236,423370802646458390),(1237,4464621029226963206169),(1238,932341891634348177),(1239,114363102093451),(1240,9335169527061367455956),(1241,3468343704314898989073),(1242,36876185524866912287866959),(1243,4722803383716654284829),(1244,1085489020191482032),(1245,4722929486155689451608),(1246,436899197540098077),(1247,9150548930945954291766),(1248,846779545692643467),(1249,36573806464478319221088278),(1250,4722929486155689426973),(1251,36876480744838482845556810),(1252,4243174525901812154442),(1253,57128644842754463595454510),(1254,68726859481147),(1255,71333560152741101678542877),(1256,544997684231815238),(1257,932332544376094859),(1258,616566985867709923647397003323),(1259,4722929493302515032126),(1260,74961296806245824178077742),(1261,95669055742107),(1262,138554572284028),(1263,3468402267056396263453),(1264,113261912383542),(1265,4612235507613666000927),(1266,114363102478471),(1267,4722911482202070376473),(1268,1085491219147604103),(1269,76168746805287355414937646),(1270,1121520017039089872),(1271,8929066404873044705419),(1272,4243215057748501389391),(1273,130307229155533),(1274,846779546028163211),(1275,563003286044213277),(1276,614082943436941450746662715438),(1277,1139547611231781084),(1278,3468267139272943026201),(1279,544988885387018265),(1280,549472143847800858),(1281,1139544861982859477),(1282,1139544312227045589),(1283,1121528814205984976),(1284,4612235519711716819006),(1285,66524614721561),(1286,70372435558425),(1287,576529478290464856),(1288,1139544862250991788),(1289,563013182722654270),(1290,842270998531358858),(1291,8389091376),(1292,36875595084923771172569119),(1293,3948013104425213616154),(1294,409875398537764893),(1295,626472622171585122908373622984),(1296,391843957598208031),(1297,576519582283063358),(1298,1116992766971658265),(1299,95669055742095),(1300,1040449725382910156),(1301,114363102494918),(1302,1135039612819472588),(1303,1139544862251253964),(1304,113261375381550),(1305,846779546229530781),(1306,4929140579312767979750745491980422),(1307,8892393607397863047224),(1308,463042471359269038271310643263),(1309,7933036814229268979851),(1310,8929070911221921120426),(1311,47832447049742),(1312,4722861937658836795451),(1313,626470506182420868841535291536),(1314,824254950485901447),(1315,4501528034771005661266),(1316,4243233079294843084879),(1317,123706736353343),(1318,102266863288378),(1319,69521130771167260804972683),(1320,69521130771167260872106184),(1321,69521130771167260872081602),(1322,4722884457306241327166),(1323,76473265944687082157654098),(1324,6752292044734167334958),(1325,1139544860908806301),(1326,7158129430352400441490),(1327,133605024907350),(1328,4722884457307113766974),(1329,113813011087375),(1330,4722884457306241089595),(1331,544997683694346257),(1332,4722884455656772460606),(1333,968383331963191431),(1334,302092130261716851470801526863),(1335,4464621025928226742289),(1336,9335169527061367455961),(1337,576514084456497177),(1338,106994436563929452900040754),(1339,132506990485703),(1340,132506990485680),(1341,9335169527061703000269),(1342,76471531802160004332847150),(1343,8855220860889174884408),(1344,1139544862049927341),(1345,1117024664621293736),(1346,76472823227382396752470203),(1347,1139544862318100653),(1348,716156463526002742),(1349,4501487493027436552234),(1350,8486515703133926711498),(1351,76473561164708136510693570),(1352,55011991293981364339523600),(1353,4722884455657577889854),(1354,76473265980768111952462018),(1355,6457126115808912064572),(1356,119309226336310),(1357,409875398806396959),(1358,1008927826257715356),(1359,968388282987151561),(1360,1135039612819472587),(1361,1094477525197996179),(1362,68917073725758914401157277),(1363,1040445326933483655),(1364,851283146058317978),(1365,102816485294234),(1366,896316391606640786),(1367,36876185524866912287842330),(1368,4501442453182267760666),(1369,1049465169229701254),(1370,1121528814205870288),(1371,927841586246377526),(1372,1049465718582927530),(1373,1085463728873529489),(1374,8892380109248801398926),(1375,119311374639250),(1376,1085463729074946190),(1377,1040428282691272873),(1378,8486322025257252274310),(1379,1139544860908757171),(1380,1040440927074992270),(1381,1085463728604979342),(1382,7158183480145401471146),(1383,936862535235526815),(1384,103366643761299),(1385,932353986262196362),(1386,1085497266528559277),(1387,409861653031788558),(1388,614092012926626614334463590578),(1389,1135044011469701289),(1390,711654511420612638),(1391,8744306190573187645482),(1392,463043377573851748147948961866),(1393,131957301805227),(1394,100616991817774),(1395,576494841190866969),(1396,427874403884441625),(1397,1135011021960126620),(1398,873796744135131270),(1399,69520097636387947350704262),(1400,13691871387),(1401,752135226322731030),(1402,7158124910807975280774),(1403,113812541137055),(1404,4612235524109763330110),(1405,95665162469422),(1406,7489927593560938135594),(1407,62265952296756033513513011),(1408,15435948079),(1409,102266259095598),(1410,74961296842296063217352752),(1411,563016478036000797),(1412,1135039611141693582),(1413,596756620066319953411897024646),(1414,1040445877024710791),(1415,626467483757213892971438072002),(1416,4280162597888548659282),(1417,1049465171377447046),(1418,1035947225669755014),(1419,68725852536861),(1420,8412526042313250930856),(1421,9298248963432396005392),(1422,8412526040113757700186),(1423,508960090381344785),(1424,819708464736944157),(1425,36876480686282890522845210),(1426,7158183480145401471149),(1427,810742502202261534),(1428,544988887534731344),(1429,9335169527061367193780),(1430,846779546699489450),(1431,8264857502583775559738),(1432,1135039612819210412),(1433,851276548451590279),(1434,842260551761551502),(1435,846779546565034131),(1436,569508637365048019613859307578),(1437,4722803383716721319953),(1438,544999332492337208),(1439,101716571013289),(1440,32342566113845914739662862),(1441,34760196392146287500435482),(1442,76473487157030168680571050),(1443,121510397894802),(1444,963870387493060671),(1445,9335169526511208620205),(1446,788217356300238983),(1447,842269349196808334),(1448,1139547611231781052),(1449,9187325328253854843050),(1450,73148498552842553901383738),(1451,1139513522210095274),(1452,833262699832221838),(1453,126456051843135),(1454,819754099772031039),(1455,12214550591),(1456,138550679928895),(1457,100065222320144),(1458,9003105606939358675090),(1459,1040428282691043463),(1460,3948017612972643278879),(1461,96768768532615),(1462,8892141388779454971934),(1463,76473265980763713637466300),(1464,8265100726655300206736),(1465,1085497268139139241),(1466,6862981525173181964454),(1467,74959009283906837427200087),(1468,76171514199765414411894955),(1469,1117015867252736089),(1470,4722915982502626050079),(1471,1139547610761617589),(1472,3579091738697908314141),(1473,4243215040154167599151),(1474,2821383228899276531302032309817313008775667870),(1475,842274847291981996),(1476,824239005419749462),(1477,72846193360509896266252482),(1478,8929233021562488823895),(1479,96768768655499),(1480,963853886832238615),(1481,1067447679351627914),(1482,128104850071694),(1483,113812943519882),(1484,563017031415988284),(1485,6899884020519520125071),(1486,56524034363536646295732371),(1487,842269899086880907),(1488,52896666536813259746492494),(1489,58639839069350577686372486),(1490,117659958689855),(1491,36874525164759746403885085),(1492,4722915980854365241391),(1493,76473598022154291630325941),(1494,1121528814205788361),(1495,517963990832963606),(1496,4501415429385480650778),(1497,4501419935184466886730),(1498,8892393607397393285176),(1499,576514084792131672),(1500,576527829895462943),(1501,596757225045819665082477830289),(1502,563017031415988253),(1503,36876480686282340498366493),(1504,128106460790951),(1505,7489927593561005318242),(1506,1067455378080784550),(1507,4501550550019692281918),(1508,16175112368),(1509,9298194954321929101383),(1510,8264843986837359870045),(1511,69521130766659259036942470),(1512,569517103240364572985693126790),(1513,69521130766643865874161798),(1514,7489927583114235363354),(1515,515045623493308057539496787994),(1516,7158129430351393734795),(1517,74958714018885524687282239),(1518,67704089113479731064004687),(1519,58639654547857848767987850),(1520,8265069165717538734161),(1521,4501523517975896342554),(1522,4243161012353009967130),(1523,7637740263321761865758),(1524,1008905284121591904),(1525,936862533691826311),(1526,4624869764775942602002249773301894),(1527,6789226075725204021383),(1528,1116991675178483832),(1529,824246153319178382),(1530,8929233055646141317142),(1531,896269658066968598),(1532,9298249001915302977622),(1533,87421510336535),(1534,61360143506397979670143118),(1535,1035945026109628550),(1536,6789226075725204103318),(1537,846779546229465235),(1538,4612231017210325729309),(1539,1139543211641372845),(1540,100616991588398),(1541,100616991866926),(1542,711654513434509447),(1543,8412557571359201657000),(1544,8929151952371149840465),(1545,4501523526773063172146),(1546,9298249016208954138736),(1547,6862981525173181931655),(1548,7490224873471770607772),(1549,6899906541816393212043),(1550,711654509138894875),(1551,614085967227338116650052075612),(1552,113260301639771),(1553,6862891406993494630427),(1554,963870386016215063),(1555,1035926881885814886),(1556,9150620988537844391975),(1557,1008876693463351358),(1558,1085495067438088337),(1559,123153960378422),(1560,549472143847866394),(1561,134705208270977),(1562,423364205576634385),(1563,1294399),(1564,569485666999712090013513146382),(1565,13825335343),(1566,16644964481),(1567,9187406391946964574286),(1568,3800452665383265624078),(1569,131955757539414),(1570,9335119972068074840150),(1571,792729753027199111),(1572,11879292987),(1573,78621188775967),(1574,71636012991137276994363562),(1575,963839046244343894),(1576,846779546430816403),(1577,64684431138816591129526358),(1578,963817603216957467),(1579,932341891634380939),(1580,963137300016918435382201303046),(1581,70372771192888),(1582,8389091384),(1583,8892294512816187367510),(1584,576527829895462971),(1585,963817603216957462),(1586,1008876693463351355),(1587,64683361069996390631301170),(1588,68723637977144),(1589,36876296268389996135407695),(1590,1094492369409720377),(1591,7896026202248525078559),(1592,68727597391927),(1593,770182610516664346),(1594,614085967227338116651662868536),(1595,963137299869344482792256454666),(1596,64683139736089104015130679),(1597,117655193960527),(1598,1080981565964410966),(1599,73450139545285622705807446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577931,get4 s2577931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa154c5c50551 0x320e1738c8198da 0x32160a0876b0bca 0x141c3a984f10ee1) (w 0x3c407787730a12 0x88c2db825908ce 0x1dbc0b4854d015a 0x2c12643c13f0e66)) (q (w 0x321c2f581d316a2 0x1dac2f281fb18fe 0x13c43a94c7f8282 0x1dcc5e2818b0a12) (w 0x13c43f3877489e3 0x119c13c80f101de 0x2b42db85b504b2 0x1ccc3b781690a9a))) (q (q (w 0xa9c3bd871b05ce 0x1dac2f2813f0c5e 0x29e423340ad8282 0x13c627a80ef8b72) (w 0x310e399876f1886 0x2f1428381810ee1 0x1dbc0778c878ee6 0x310c2f58c7d0e66)) (q (w 0x321415f8c7f015a 0x1dec298871b05ce 0x29043b940ad854e 0x2b42f2871b05ce) (w 0x2b60a0806b0ed6 0x1da2077c5b114f1 0x17941804a418b3e 0x2aca621c2e70ed6)))) (q (q (q (w 0xb146414ab38046 0x167c6304c7d8cee 0x316c2ef885c98ff 0xb14298871b18da) (w 0x2b638d80ad0cee 0x1c6a636c2bf05f5 0x2f12631cc2518c6 0x13c413685eb0332)) (q (w 0x118c2dc87330ede 0x2b463186988333 0x13c62f18302815b 0x310e0a081fb1885) (w 0x12c62ba84b10e79 0x40415580310249 0x99405f80c302a6 0x166417385350962))) (q (q (w 0x16dc2a08777045a 0xb9c181887304fa 0xafc0fd877b0e06 0x179403582c10586) (w 0x16643b584730ed6 0x166463041018eee 0x402258c77702a7 0x1aa080c6990282)) (q (w 0x4046214c638282 0x1c6c62a82a88203 0x13341d8852c8553 0x141c19587530ee2) (w 0x17ac3b985550a12 0x1ccc3b78c8709e6 0xc0c28b85789887 0x15842df877910e6))))) (q (q (q (q (w 0x310c3ba85010ee2 0xa9c3bd82e7188a 0x6ba28bc5410e36 0x145c2dc41af90e6) (w 0xafc153877b0b6e 0x166463342a98552 0x1c6c3818777045a 0x15442a781988a2f)) (q (w 0x178c3b587790eea 0x16dc25885e50bbe 0xafc38d82a70ef6 0x318c08082a90a2e) (w 0x2b434c82a70e36 0x19dc1628ba68203 0x166434c82e70202 0x1c0c0568777045a))) (q (q (w 0x246c38d41018e36 0x145a0ccc5170abe 0x6642ef87790abe 0x16ec09f8b928333) (w 0x25c0b4824f023e 0x914120800b013e 0x90429d85b68483 0x66415f82c50cee)) (q (w 0xa9c3bd871b0202 0x8b405687768203 0x2b6381871b044a 0x309413f82e704c1) (w 0x40432a87030d32 0x2862080c71b015a 0x1a6417387690b3e 0x906268826c8333)))) (q (q (q (w 0x30c2f380310555 0xb9c0918125017e 0x17bc122c1050b3e 0x1ae43b6873104fa) (w 0x4fc31742a98e06 0x1cc412285ef0416 0xaa418186b90eda 0x118c3b4876b0bca)) (q (w 0xb0c16282c10cee 0x1a6438182e70332 0x2b40808c6f107a 0x1a64153877b0e36) (w 0x31e4080c133015b 0x666381871b05ce 0x9162f281370ed5 0x248a0ccc0ad0332))) (q (q (w 0x9fc12282a985ce 0x4dc63a44b18caa 0x16dc2a085490ef2 0x24da28bc2a70ef6) (w 0x20c0fb853b82e2 0x195413f8c7b0ea6 0x195413f85170eee 0x4040cc82bf0962)) (q (w 0x1c6c38180ad048a 0xb9c09b8c2a8963 0x166463245498b32 0x1ddc25885489433) (w 0x40432a827f0a2e 0xafc05682450e06 0x2632080c71b0332 0x1dac0ccc5e503f6)))))) (q (q (q (q (q (w 0x19dc38d80ad0276 0xb9c47242458202 0x195413f82fa8963 0xb9c0fd82450a2f) (w 0x40433b82c50e06 0x83441c42458e36 0xb8c0b2818e8a93 0x20e60ea8bc5182e)) (q (w 0x239638d810118f9 0x1ddc2cc822d1301 0x19dc162870311ca 0x14a2472c71b0202) (w 0x16ca4c0c5ad0afe 0x20e62b089811072 0x16dc2a785811715 0x1dac3bc87751072))) (q (q (w 0x1dbc2f285df0bc6 0x404153877b0e66 0x2b2080c8e5048a 0x141c5324245827a) (w 0x15840c5858a9073 0x2f142428b7b09a2 0x234453c85ab09ea 0x1dbc39984670892)) (q (w 0xaa4231876b00d6 0x1c0c099865504fe 0xa9c3bd80ad0202 0x1ac60f418b8e36) (w 0x140450c42a98ed6 0xaa42ba880f0e7a 0x118c099818b0eea 0x2b4153877b0e36)))) (q (q (q (w 0x19da0c5c1010892 0x7ec38d818b131a 0x23961628c5a8553 0x21cc38d818b0cee) (w 0x166439f87729303 0x1c6c173880f0e7a 0x203e03589810aea 0x1dbc12085490ee9)) (q (w 0x18bc33b82c50e66 0x203c429845b048a 0x1dbc0c582a91302 0xa9c3bd871b0e66) (w 0x7ec28b418b8202 0x19dc120813b058a 0x1dd4231885308b6 0x177c2f1876b0ef2))) (q (q (w 0x1ccc3b7818b0bca 0x1dec381871b05ce 0x2b608080ad054e 0x1dd43b88c4f13a9) (w 0x246a080c5050a1e 0x1cf20c5c2c70bb2 0x27342ba86e50a1e 0x2b438d877b0316)) (q (w 0xb1c634418b907a 0x1c6c173877b048b 0x40437242a790e6 0x1ac3b582a7139a) (w 0x4063bd80ad0e36 0xa9e101813d0c5d 0xaa613f813b0ca9 0x1c0c153877b0c56))))) (q (q (q (q (w 0x2b4372818b0202 0xb9c12f41018e36 0x97e2878a5e8317 0x3162152c2e70549) (w 0x2fc63b40ff81fe 0x145e1738ba8817f 0x1dca2a4c54f11d9 0xb9c2e8862b8a16)) (q (w 0x179403580ad0dca 0x1c6c520871b0ed6 0x19403085ec901f 0x1962a585b680c3) (w 0x17b628785df18c1 0x1cc4030813d0d31 0x57431781e70d72 0x1dcc0d682fd0406))) (q (q (w 0x1ae43b682270456 0x62c2f685df05ce 0x50c317406182f2 0xb9c15181e10406) (w 0xb1433b81790a1e 0x1860bc87f300c2 0x21cc030822d120d 0x2b4372880f0ef2)) (q (w 0x1dca0aec71b0e06 0x1b94173815d096e 0x1dda0c5c71b015a 0x17d424c85670a6a) (w 0x1db43f981730bde 0x16dc2a087710d72 0x20f2030c46300c2 0x118c2dc4173826e)))) (q (q (q (w 0x79e612869883c3 0x184285817318c1 0xb14160867702ba 0x177c0c582bf0586) (w 0x1b94381871b10e6 0x1de44078101015a 0x406203849280c3 0x57629f80a116c9)) (q (w 0xb9c15581ad0ee5 0x62e1d9852c82e7 0x8b434c8c5502e5 0x1c6c2af87770e06) (w 0x18603080ad0dca 0x5ce16281370ced 0x1b9415382e705f5 0x1c6c03082a902e6))) (q (q (w 0x290440780ad0e06 0xeec36040618e36 0x1dc42838772815b 0x8ae030856f044f) (w 0xa8e12982510b69 0xb9c1158a651101 0x1794035825b0e36 0x2dba115c0610ed6)) (q (w 0x20c2153c52b14f2 0xefc29640cb8196 0xb9c3f842a9899a 0xeee09d883c85fb) (w 0x20e21dfc56500c1 0x1cfc3b8449985ce 0x18438d82e70ade 0x16643bc85df0ee6))))))) (q (q (q (q (q (q (w 0x1842b5871b0eee 0x14d626a832a896f 0xbfa1dfc3bf096d 0xeec32a828702e6) (w 0x8ac38d82e7107a 0x5ce1df87790b82 0x5ca115cbc30b45 0x1a220b9c0610aca)) (q (w 0x1eca1ddc6850a86 0xbfa1dfc80b119e 0x14243b144b78502 0x16443c245ed8f7e) (w 0x16343c445f58b1e 0x1b0611287f28d73 0x1db616a82d90311 0x24ba405c1b71661))) (q (q (w 0x6ec4e0480f8406 0x246e05b8bae9073 0x30b24c0c8db0909 0x72c17249c1899e) (w 0x1e2a4e6c2b7057a 0x142c53049d5943a 0x290604081f69433 0xfea52fc5430a6d)) (q (w 0x2d9a532c3070616 0x82c1814a798102 0x2d9661b85d08417 0x169a5b3c07b12a9) (w 0x1ae25c9c44f0b22 0xb4c33a46b98b22 0x2ea63398714974f 0x2f0e3e685970f19)))) (q (q (q (w 0x1e1a5e2c08103f1 0x13fc3b04c1789fe 0xefc2e84c1f8a12 0x18b41cf863a9857) (w 0x1ae45e1487790ee 0x1444287875c8d73 0xea420687c69787 0x2c7a616c487090a)) (q (w 0x10343c54b1f88b2 0x134c10d852c9887 0x83c0fa4c45876e 0x28943254c4f836e) (w 0x2f43224a259252 0x197a62ac3ef184a 0x192262cc6530a12 0x5f40fb4c5b85d6))) (q (q (w 0x343fa4c638426 0x3408a47f582de 0x166c3df4c658022 0x19cc3834c678b2e) (w 0x31be58085d098d3 0x119c19584f30b71 0x2526287894898eb 0x1a1a63bc2811441)) (q (w 0x11445db49d593aa 0xa043ff4c798d02 0x31ee2cd87928fff 0x1d7a2ffc7ab0bfd) (w 0x301a63ec7550b36 0xa043134c8385b6 0xbfc1018c858c7e 0x19cc3874c878602))))) (q (q (q (q (w 0x322e17586e89913 0x1e1a646c2eb0d5d 0x18c2647c7c9089e 0x1f22648c641089e) (w 0x1e1a649c68305a6 0x185264ac68301f6 0x1fd415e46158bce 0x16343bb4c979332)) (q (w 0xb2e16582fe9933 0x326e34784b70d55 0x14da64ec5e50ed5 0xb8460345378b8a) (w 0xb1407e8c30980f 0x32862c9878c993f 0x328e3b480c70e09 0xc0a0f1c1a703c5))) (q (q (w 0x1e22652c5e505da 0x329e63387850b2a 0x3032629c10f18a5 0x103463c4c0d8006) (w 0x1272654c7c10f0a 0x1a12655c00d181e 0x1ae42e84cad88b2 0x32862cf8ca0995f)) (q (w 0xada3ffc5df0ffd 0x86c4e0492d925a 0x1e342cd87c28437 0x10342be45f58bea) (w 0x1ef24e0c5e50502 0x259438249919322 0x3c009860892cb 0x32ce16a85ea9963)))) (q (q (q (w 0x32d638082810ec9 0x3400380110c31 0x32e61758300996f 0x3400380110c21) (w 0x14a40ea8b309977 0x1f0c2278784997b 0x330640a85d0997f 0x1efa661c4f3140d)) (q (w 0x33160e187290b3a 0x1b32663c2d10eed 0x1f02366c40d065e 0x1a42664c72b0b3a) (w 0x1e2a665c6a50b3a 0x1e0a666c7c10b36 0x1c32667c7b30b36 0x2102668c6fb0b3a))) (q (q (w 0x164c3e648419942 0x163439445938b32 0x14aa2c9c5930e5a 0x16443c04ca1875a) (w 0x3356339869c99a7 0x2c72654cca90ee5 0x1e9c65d4b1d8022 0x2abe2cd8aae9977)) (q (w 0x1caa58ec7811639 0x323a66bc64d082e 0x32a2647cc91100a 0x103c32e4ca98a16) (w 0x336e2b787de99b3 0x283e3c18a0f0f75 0x552656ccad0f99 0x556006816f000e)))))) (q (q (q (q (q (w 0x188e39586230e45 0xcfc48683110ff1 0x1c86390871c867f 0x1b62486c4cf1661) (w 0x19f465b4cdd8b1a 0x337e3ef8cae996f 0x1dd2670c5651655 0x1c6a671c661081e)) (q (w 0x1b52672c64d081e 0x186430d8ce788b2 0x1932674c60f109a 0xfb419546238c46) (w 0x222c241884899d7 0x33b606d80b70c1e 0x13a578c37115e1 0x20c5f3404f83ae))) (q (q (w 0x1476069851c83af 0xaaa5f3c25b18a9 0x11ec62042ab85ce 0x2036128880c9883) (w 0x2e0262ac13b00d5 0x166c5454b8188da 0x300e04d8c029517 0x2b9a4fec2f513f9)) (q (w 0xbac3f04cef85d2 0x23365e488cc8fc3 0x2e722acc1690ab1 0x165c1104b9d8222) (w 0x145e2ce85168443 0x203a120c3210481 0xbcc4a4459d85d6 0xbce17987fe901f)))) (q (q (q (w 0x15ea3ffcbc9104d 0x11d461c48278bba 0x2526174892e88eb 0x120a237c46f1859) (w 0x1654609446d88da 0x30b600e8c9a8907 0x2504c58d1411 0xb9c4a6400188f6)) (q (w 0x175e2eb8b9288f7 0x9024a6c477155d 0x177c2ce42418632 0x14562e285148633) (w 0x2dc22cec5df1291 0x36c0ab49498642 0x114430f4aaf81be 0x2c8c3074b718c62))) (q (q (w 0x12044428bcd1062 0x2ac25c9c11301ea 0x2f743ab4c3981fa 0x14be262852e97bb) (w 0x3012432c8650e35 0x115433842c98592 0x63413b4c9b8e3a 0xcbc3c1418d8496)) (q (w 0x33ce1fc8baf19e3 0x1cc267accc50ba1 0x104c32f4a6594ca 0x3f43c14cf78ee6) (w 0x122c60a4cf98cfe 0x122e6478b3d1636 0x1c9c31488050e3d 0x14045074b3d85ce))))) (q (q (q (q (w 0x1c6c206871e991f 0x1ed428687608e37 0xbf43dc47d38fa6 0x33ee39587c705fb) (w 0x197267ec40d175d 0xad267fc7710826 0x31843954d018666 0x1efc28387b69a07)) (q (w 0x1f0c28387ba9a0b 0x35606a88cc9a0f 0x1dea019c4490065 0x1c8a684c79b081a) (w 0x1a02685c7250a0e 0x1e12686c67f0a0e 0x18e2687c7830a0e 0x16343e4405b80b6))) (q (q (w 0x7ac1ca4d118f8a 0x1c7c53786289a27 0x113c28a4a6f8c9a 0x31bc1234d158f06) (w 0x3466284875c9a2f 0x346e3b089f10f0d 0x2fa25bacb7503e5 0x34762f58bf1081a)) (q (w 0x347e38f85990f2d 0x1e52690c5990e4d 0x348e3e38775081a 0x1e2a38dc71b0e55) (w 0x3e434d4d2588a2 0x6dc3fa4c1d983a 0x1cac53787269a4f 0x1c8c2bb872894df)))) (q (q (q (w 0x191a694c72d0e4e 0xa1c3034d2b850e 0x337c62d848105d6 0x9bc16c82b28c0f) (w 0x2e7c4aa81f90446 0x52c08980770376 0x34ac03b81130262 0x181c2408b7b0916)) (q (w 0x337e40280148917 0x12045bd81351301 0x2e4e0858b929303 0x122e61b89810915) (w 0x8ec06d8b9d04ed 0x2c6c4028c149303 0x9e40988071104e 0x122c4c080db0222))) (q (q (w 0x12045bd82ed003a 0xefc657448b8c0e 0x4d4338448b8916 0x1cb4537801d138a) (w 0x12045bd82e705da 0xb1c2eb46078916 0x175e3e48c150f0e 0x181c69485d1191e)) (q (w 0x122c2c9848116f6 0x1bca245c5710ad6 0x189433686f9163e 0x230409c813305d6) (w 0x18242bb884c8c0f 0x3444c088890c1e 0x18963038c370032 0x20164c088890c21)))))))) (q (q (q (q (q (q (q (w 0x64176801d01a2 0x122c3038625138b 0x15c417588568c0f 0xbac37946258902) (w 0x26044448b8894df 0x1894176801d01a2 0x122c00c8607081a 0x323c35c85d10c0f)) (q (w 0x1ae46888c2a8d73 0x163468446b98c0e 0x30ac12d85711102 0x120430386b9081a) (w 0x83449c46078ad6 0x7435cc1390c52 0x24e6173872705da 0x14043dd8d150f6d))) (q (q (w 0x181c49c85930ba2 0x181c69485d70916 0x10342b881728917 0x15ac303848b0baf) (w 0x131c3058c5a8917 0x2302303c2eb0dde 0xbac303840b0272 0xb6c655440b8c4a)) (q (w 0x9bc0fc46078572 0x22240898077057a 0x2bdc57a460b8376 0x34ac4d586089273) (w 0x1c40a546478c8e 0xadc09882dd163f 0x8ec06d8b9d8222 0x182e240860b0c8e)))) (q (q (q (w 0x2604444813919bd 0x74305801901a2 0x2224418460b85da 0x2dec00c80d11302) (w 0x191e2b88481081a 0x102c176801d0c16 0xa1c311440b8916 0x2cf2305c2e70c9a)) (q (w 0x74240860b0272 0x335a305c40b05da 0xbb400e82e70d72 0x7c2205c40b0c16) (w 0xb74137814b0426 0x1dc5d182bd0c0e 0x184400781bb0226 0x2e72109c7a701b6))) (q (q (w 0x84c44486110476 0xbb4379801d138a 0xb9c205872705d6 0x4c2109c48b0902) (w 0x78c15e440b80e6 0xadc11d815683c7 0x165c3aa448b8572 0x36406546078ec6)) (q (w 0x44408586188197 0x182e390848481b3 0x329a109c2130ba1 0xefc10986238ad6) (w 0x4413c8c008427 0x127415f82db05fe 0x1dbc11d848b0196 0x32e41887330caa))))) (q (q (q (q (w 0xc0a32acbd50bd1 0x14662e884890a32 0x195235cc2dd0915 0xbac3f849c59896) (w 0x84c3dc87c70dee 0x2cf62b587ca8fe3 0x2dc0688b7b08da 0x15c44448b9d8ef2)) (q (w 0x174424082ed0d56 0x84c3e387b90a02 0x3006109878b0fe2 0x2dec3b2807117b5) (w 0x36c00c88910262 0xbb435585711302 0x186c5edc5d10902 0x1f1c3dc85011802))) (q (q (w 0x84c67d87f10426 0x30ae03b881c8fe3 0x2cf2647c0db1121 0x84c59ec78b0b2e) (w 0xbf439547f18fe2 0xbf610987c71802 0x14040888bb90d55 0xbf430d87c70f72)) (q (w 0x84c67d87f10426 0x444089861a85fb 0x84c59e82fc8fe3 0xbac6548bc68427) (w 0x3440a542fd93f2 0x27e60dd88891576 0x1a1468682eb14a9 0x286259ec4510cda)))) (q (q (q (w 0x1b9c3c2878905d6 0x27e42b582fd167a 0x11b437242fd8902 0xbac63749f98dea) (w 0x4cc05b8b7b13f2 0x27e624080790262 0xbac42b83d10dc5 0x11b42ff43d18902)) (q (w 0x84405b8c1b0bd6 0x2e7c098804716ce 0x2dec03c85e913f2 0x84c2b582fd0266) (w 0xf4468b48578902 0x12ac1e1852687a3 0x3419183270952 0x2e7c60d89550422))) (q (q (w 0x215c1e881bb00ee 0x120410982fd026a 0x306c1088b1c87a3 0x6ec03b8b9f12aa) (w 0x215c3f086e690af 0xf4432b8631050e 0x84c17e81350266 0x1a8c28386a485fb)) (q (w 0xbf400e85d107a3 0x2c8c11342fd8ae2 0x343422880fb10af 0x15ac17685d11a0a) (w 0x28660d38ade93f3 0x230609088c11a2d 0x113c68382dd1071 0x2ee4113840d090a)))))) (q (q (q (q (q (w 0x230617e89f91182 0x29824fccd0f0ba1 0x1e2417687851a1e 0x15c417e856b1182) (w 0x636484818c85fb 0x122c17589cb0909 0x189664680130c4a 0x1742460c40d0eed)) (q (w 0x19fa4e5c2fd0c4a 0x283c5db86b908a2 0x18243b88013081a 0x91c2b889cb0a1e) (w 0x33a2312c2fd0c4a 0x2604426861905a6 0x4c4038814b0032 0x1204176801d19da))) (q (q (w 0x324414887669397 0x113c4268135191e 0xbb400e89cb090a 0x272e176801d0c8e) (w 0x26040988019163d 0x12042428bcd01b6 0x1cbc4f88608941f 0x4c3998af70e96)) (q (w 0xbb400e8a0f0d72 0x272e31282fd1396 0x18944e58647186d 0x26ec68349cb8ae2) (w 0x89c2e849bb8ba2 0x26ee4dd840d141f 0x298630485070cd5 0x11443428d0d14a9)))) (q (q (q (w 0x1a32591c9cb090a 0xb7418e82b70126 0x272c4dd8b230d72 0x105c065409385fa) (w 0x272c4dd8093081a 0x1ffa049c2fd0c4a 0x24a065c30303f6 0x18c2049c56b0ae2)) (q (w 0x1d5409880710522 0x1b9c3238c8f01b6 0x27e417682eb003a 0x24e04982fd1092) (w 0x4c41e580b707ed 0x30ac03b81730e36 0x205439482ed003a 0x31bc148c48105ce))) (q (q (w 0x2ec217ec0931606 0x314060810506ce 0x141c28686cb0d4a 0x1ec32a40c1805e) (w 0x1a8c28481050eba 0x2dc44380c10f66 0x12141e5844d19fa 0x10342e88d0b1a0a)) (q (w 0xa1410540c182e6 0xa442b880c0818b 0x3302060c2fd0126 0xcaa105cb031602) (w 0x24c1054285943e 0x3062b580c08417 0xbb400e8c8f16a9 0x256a148c2e70e2e))))) (q (q (q (q (w 0xc7c19382fd86e6 0x17421b3ca2b0722 0x82c0b9840d0522 0x2712148c0930182) (w 0x323c3528625820a 0x82c283850d0ebe 0xf2c0608a611a16 0x1a8a323c09302e6)) (q (w 0x14243ae8c8f0c4a 0x29841e586470f66 0x3041488d0b1a0a 0x30604981730416) (w 0x82e19283ad0509 0x3062b585710181 0xa466878c610e39 0x189610a817d03e5))) (q (q (w 0x188c04980c10521 0x3064fa848a8127 0x1eca127c24f158d 0x32643bd42919a32) (w 0x195647f8d0c8c8f 0x174468789b71a19 0x1a36089810f186e 0x15c45308b9316c9)) (q (w 0x1a3665380930d1a 0x3434228857110ad 0x329c5b28d0f1a0a 0x3d43468111021a) (w 0x15c4507468d8126 0x2e240898815986e 0x215e346840d0126 0x24c42b81111029)))) (q (q (q (w 0x1a36653868d081a 0x174424082e70c15 0x3432305c68d198a 0x182e3058d0f106e) (w 0x42438b8a6118c1 0x1a3466280930c16 0x205661b8cf48c17 0x1d7a42bc68d0c16)) (q (w 0xa4614885070a1a 0x215c14887fd135d 0x1a34049860b0232 0x19c208cc68d0bae) (w 0xb9c394871d1686 0x182e66281730ba2 0x34146858bbf1a19 0x15c40b9860b1a1e))) (q (q (w 0x46466280f5020e 0x1a3440a868d0126 0x1ff43fd83668127 0x343c68282910796) (w 0x1a342eb81730126 0x17a2049c5710426 0x24a08cc045007a 0x33342e840938ad6)) (q (w 0x1bdc28782eb0c17 0x221a346c0930f72 0x186c3468c2b173a 0x1fee049878b0902) (w 0x165c681850d17b5 0x24c3dc850d0f96 0x1a3464787650ad6 0x1a36049878b0ff6))))))) (q (q (q (q (q (q (w 0x1ee4666873f0f81 0x1a36049868d186e 0x1aa39fc5070f81 0x11fc3aa47fb827a) (w 0x247223fcc210d36 0x349a3fec1830102 0x20560fb81f90336 0x27a41d982fd06d5)) (q (w 0x1ac5cb8a671312 0x81c3bc88690006 0x15bc41e897900fe 0x1fec317813b130a) (w 0x81c2b2806b107a 0x1e0c23c86a285fb 0x1e3423c86ac8ff7 0x1a8423c878090af))) (q (q (w 0x1e0c23b875c936f 0x1e1c23b87609377 0x272e23b8630938b 0x24e217ec57105f9) (w 0x6ec15e49398106 0x180c23c884893eb 0x1e1c23c86a68c07 0x106020839693f3)) (q (w 0x283e32b84790c89 0x1ac50fc8530925 0x1a8c0d286a8958f 0x69423c8788834b) (w 0x6964fc87fb0aee 0x15de3c284790d49 0x1aa2016c02d06bd 0x20f2591c78908f2)))) (q (q (q (w 0xc441c84b3d8ae2 0x125c4e84b55861e 0x3c009860293a3 0x9cc15e81728c07) (w 0x4642f48131008e 0x2cf403c820705fa 0x5cc11d81e296cb 0x14403989830fa2)) (q (w 0x81c2e58131191e 0x78c088817283c7 0x222c17e88311312 0x15c459e8b65040e) (w 0x78c2b8897883c7 0x106420e828483c7 0x21b42548aa08fa3 0x28b425488a090db))) (q (q (w 0xecc20f87d096cb 0x256c1bd8b649713 0xd9a5b2c367066a 0x248c1364b15962a) (w 0x173c2e083671626 0x2c54143815108b6 0x1ac1d988690e66 0x81c3bc8c55130a)) (q (w 0x2cf40f182fd0aca 0x229418f8a2c850f 0xbf42b283671626 0xa1c0f1806b0766) (w 0x12a4255852683c7 0xa1c5c48ac6850f 0x78a17ec06b0766 0x9cc15e41e38ae2))))) (q (q (q (q (w 0x78e0f189789247 0x1c6458ac4770e39 0x1e3423b8766967b 0x78e2b881e29727) (w 0x19e24e5c9cb0c59 0x238c5cec67508ee 0x2efe1018cb89773 0x107c4af837914e1)) (q (w 0x78e2b781e2978f 0x1c125e6c2af0b71 0x11e60f1868f08f2 0x101c21088e9141d) (w 0x20f403585c102a2 0x230c2a1847908fe 0x4040d248e99646 0x20f403588e90ada))) (q (q (w 0x20f2080c8571186 0xa0423c41a58ada 0x131c2e0857908f3 0x215c2a181a50ff6) (w 0xecc4fc88c31646 0x158c23f806b0202 0xc3c1b34101907a 0x27e20d2c06b1712)) (q (w 0x15b43fd81a5111a 0x20f4249840708f2 0x1ac080847f136e 0x2430141a59186) (w 0x1ac4f681a48c07 0x23dc51741a5907a 0x4041d584790b82 0x20f42b687fb098e)))) (q (q (q (w 0x6941d989f91186 0x20f42b1847f00d6 0x6965f381e68203 0x40608085691079) (w 0x2d9442883711451 0x40403583b303cf 0x11e64db847f107a 0x1fee1b3833510a5)) (q (w 0x40403583b308f2 0x15b430189b708fe 0xcc0804479907a 0x214c22f8a9e8067) (w 0x404035803310ae 0x180c4db847f107a 0x11e44fc848f0aee 0x2c8c461810100d6))) (q (q (w 0x131c2e085788067 0x20f42b480328203 0x1eea019c83d0ac6 0x187a23cc67f160e) (w 0x173c14e8641160e 0x1ac019813d026e 0x11fc14e863e88ff 0x11fe0358033027a)) (q (w 0x4dc2e78c931335 0x15de446806b0066 0x180e2e78b071725 0x24007801312e1) (w 0x173c2798bb4907b 0x215e40989c490a3 0x2e7448b860310a2 0x24a409e89cb026e)))))) (q (q (q (q (q (w 0xcc21081e312ea 0x1ac4b4883d12be 0x1d7c23b87848c07 0x1ac09d8a2490a3) (w 0x2ee2446c03303c6 0xa0403585cf154a 0x2e4c48b81e312ea 0x25a4301883d158e)) (q (w 0x794019460392f2 0x4ec51288e283cb 0xcc0f1806b0b9e 0x23a640987c89187) (w 0x1ec433e847d0941 0x1a1a33ec7810f46 0x11f43c448f79186 0xeec2a18c150f7e))) (q (q (w 0x324c080867e8777 0x171c1dd8b9905a6 0x40447486408203 0x4dc22481e70ada) (w 0xcc09d8a25027a 0x27aa0f3c1e300d6 0x173c436894708fe 0x4ec51281370c06)) (q (w 0x15dc0f1806b0066 0x124c203856d08f2 0x4dc09d8a2503ce 0xcc0f1806b0b9e) (w 0x23da0f3c5690c06 0x1f3c019806b026e 0x4dc33e41e783ce 0x79e0f3803300d6)))) (q (q (q (w 0x2bd4448811115dd 0x2b3c51d834107fe 0x79401981e30106 0x15b417e8a2514fe) (w 0x17045638421027a 0xcc0f1806b0b9e 0xeee0f3860303ca 0x4f432d8a670c69)) (q (w 0x1e9c019806b0276 0xc9c3d78a2905fa 0x180c0f281e70776 0x1e1c22a810083cf) (w 0x187a080c6830f92 0x171c58d8641177a 0xeee070840485fb 0x1dea1ffc0330682))) (q (q (w 0x19dc3998ac71186 0x4dc0f3820710d2 0x19da210c06b0066 0xcc03581371186) (w 0x4c223cc1e7040e 0xe3c4d7847f81ca 0xcc0f18a2b06d6 0x10e41f189208aef)) (q (w 0x214c43885cf18aa 0x1ccc43484791096 0xcc0f1886700d6 0x10840f382070b82) (w 0x108614e8a3083cf 0xf644b8833b0775 0x25e420e83210066 0x11dc3c4433b80d6))))) (q (q (q (q (w 0xd4c06543bb8ec6 0x32e19085cf0b82 0x8b458a4477800a 0x14e40f1897515fe) (w 0x3ba23cc5c70382 0x11e415e82b703d6 0x28c09880871696 0x11dc20283c70142)) (q (w 0xcc19d800501ba 0x11ac0358979083a 0x21444dd83bb092e 0x32e00180ca810f) (w 0x2cf44f7885b1461 0x32c202812b15d2 0xc84043800b07b2 0x272c5ce81e312ea))) (q (q (w 0x4f409b856d0ad2 0xcc09d89770926 0x79c20e8917111a 0x272c42b897900d6) (w 0x1ac4468033027a 0x21c18f8a9e810f 0xa744c140cb83ce 0x81c09e862f128e)) (q (w 0x15dc077c06b0066 0x26141418087063e 0x78c43381e70276 0xcc10380cb0ef2) (w 0x2ba4393408780d6 0x4ae17e863e8197 0x2b9a0f3ca250605 0x158c4bc42fd857e)))) (q (q (q (w 0xdc42bb433b810e 0xcec03580330276 0xcea1ecc0870ac6 0x250413f83d901de) (w 0x13bc04382070ac6 0x3be03580330276 0x24740e081631231 0x4dc58b867687b3)) (q (w 0x78c433827f040e 0x3bc4f6813b130a 0x11ae0358033010e 0x15842d983731519) (w 0x1814235877b0b02 0xcec10388690e66 0x21c077849313da 0x15841a4408780d6))) (q (q (w 0x21c247806a81df 0x2e744618b928677 0x11ae0358033026e 0x4f44e589291025) (w 0x25d4019806b0276 0x3154019447783c6 0x374070897088f3 0x1012277c9790066)) (q (w 0x25e41a3897107a6 0x129c5e643d389de 0xa7451881f703f2 0xcc53580250056) (w 0x272c19d8979010e 0x6a452e8a30853b 0x13940d38309057a 0x8bc276852309ce))))))))) (q (q (q (q (q (q (q (q (w 0x16cc2528545044a 0xf1c1ef85330a72 0x172c25a829d080a 0x25845748b3d0b8e) (w 0x4f44e58a67138a 0x2f1c0198137173a 0x1ac0438969107a 0xcec23c89770506)) (q (w 0xeec428849712f2 0x5c00281e312ea 0x27144b084ef07a6 0xcc09e89cb14ce) (w 0x25a441e846b178e 0x25dc48b806b010e 0x15b44dd833b08f2 0x108200bc9790ad2))) (q (q (w 0x2cf400b811313de 0x4f45ce89cb15d2 0x11e44bb8283026e 0xcc03589170ad2) (w 0x158c0f1897512f2 0x11dc4e2401792f2 0x5c0358087077a 0x1f1a00bc9790ac6)) (q (w 0x1ac00b83b30202 0x1f9c0954101810e 0x173c2e08a250202 0x1ac00b83b503c6) (w 0x204a095c0e9010e 0x6a60f180e9144a 0x18c432084550c3d 0x4dc080812b0352)))) (q (q (q (w 0x1ac00b83b50066 0x78c0748a25010e 0x197c23e86608203 0x4ec32186670cae) (w 0x5c1d98033026e 0x1a0a095c08700d6 0xecc0f1870f0196 0xcc09b8087002e)) (q (w 0x2ba431440cb80d6 0x1704181820d0c3e 0x21c00b83b50b9e 0x32c0358033026e) (w 0x1c4c53386268353 0xed40f180cb0352 0x32e043806b002e 0x15b42b481010255))) (q (q (w 0x44408986108203 0x10f41128ae08257 0x171c2e58b1111d6 0x32c1ff812b092e) (w 0x2894248886307be 0x28bc2a0886f03c6 0x1f141d5848f0202 0x1ed43c387bd0ad2)) (q (w 0xcc09d86610ada 0x21c03580170766 0x204c48986368197 0x15042b683b50b82) (w 0x5c1d583b3145e 0x18fa0d4c06b010e 0x28941da81a91026 0x32c0f180330276))))) (q (q (q (q (w 0x21c247810103ca 0x204a065c01700d6 0x219c4c4862f10e2 0xecc10381e30196) (w 0x21c0358017076a 0x4060dd8ac48197 0xca0d4c5630195 0x1da2019c06b026e)) (q (w 0xecc4c487730b52 0xcc33b808700d6 0xce0d48207002e 0xcc3bd88530a8d) (w 0x32c0d488690e66 0x5c1d583b3075e 0x5e043806b040e 0xcaa019c60d0579))) (q (q (w 0x4c2035c7a70e92 0x32e070808780fe 0x1f220d4c0170ba1 0xda20f1c5db0ba6) (w 0x140c3de41e586e2 0x17543e34207983e 0x5c4da422f8ba6 0xc2600b8484853b)) (q (w 0x2cea19dc0b911b9 0x31242954369802e 0x1e1428487548777 0xf7e00b8c6087a7) (w 0x1d7a1ffc3771371 0x1f3a103cc1f040e 0x5c22141e383c6 0x10f62ef87648843)))) (q (q (q (w 0x1e4a221c5df0f15 0x48a235c7570a12 0x5c63f4123802e 0x11e618f8a9c88ef) (w 0x2ed220ec41d10a5 0x177c3e7447d8502 0x2b7435644858bb2 0x12d65d38766894b)) (q (w 0x27f20f1c22f03c5 0x1a1c355871301f6 0x1e32117c0170cca 0x6dc4cc44ef8bb2) (w 0x58c48645458472 0x16a641c86168aef 0x151615c8545056d 0x43c086815714b9))) (q (q (w 0x49600b81248b83 0xad2220c0170881 0x16a440d810d02ae 0x5c24345a99072) (w 0x172e2ec89dc8b8f 0x2b322e7c1bb02ad 0x174617f81fb057e 0x182a301c3190c61)) (q (w 0x5c4d0460b802e 0x17462e883028c2f 0x187e32f859b0cad 0x26d231acb1f0261) (w 0x1f02320c0170b36 0x1f9e3b2867d8a12 0x204e3b385090f85 0x111400b8383090d)))))) (q (q (q (q (q (w 0x5c0934383802e 0xfd600b83f4824f 0x4a2243c0170911 0x5c2224129802e) (w 0xfe600b83f8888b 0xfda1fdc01707f5 0x5c22343f7802e 0xe1e00b8386888f)) (q (w 0xe121c4c0170711 0x5c1c54385802e 0x122600b87ee8717 0x26a23f7c0171425) (w 0x5c57c483d802e 0x214600b89c89097 0x54a42bc01714a9 0x5c1234153802e))) (q (q (w 0x6e00b801a848f 0x277a42dc01713ed 0x5c5494867802e 0x21c600b8b2890d3) (w 0x275a446c0171605 0x5c28b48c3802e 0x126600b84988a2f 0x30d2474c0171411)) (q (w 0x5c4d948eb802e 0x243600b899691ef 0x2992489c01719e5 0x5c0494917802e) (w 0x84e00b82128127 0x1a3228cc0170a31 0x840fc4017802e 0x1a3611d826f02b2)))) (q (q (q (w 0x6a2490c0211489 0x1641e449698a0e 0x1b5c1c5839d00aa 0xd945d9832f06ca) (w 0x16fc2de86d30f52 0x26bc493813080ab 0x1d8c0418b97007e 0xa4c3db814700aa)) (q (w 0x158431e856510ba 0x8543df85ff0b16 0x90427a85ab1776 0x10b41de885509a2) (w 0x116c2318789069a 0x15d43a587ab10a6 0xd241b98a5080ab 0x181202cc3b30a56))) (q (q (w 0x3ec091434d930e 0x51409e86a9034a 0x1e24342858b11e6 0x170c23180550b56) (w 0x10b42b287110ac6 0x15622481d309a2 0x1541cec5d90f99 0x10b4120885502a2)) (q (w 0x25121e4c3b30f56 0x1b4e1d986050b0a 0x1b4c0a888530739 0x158c2b083c90692) (w 0xf261d9874b0f56 0x124a3d4ca070691 0x10b4120885500aa 0x1d2c50f40558f56))))) (q (q (q (q (w 0x170c4c949458f56 0x214c1a6894492e3 0xe743a587ab00aa 0x1edc620885c80ab) (w 0x4dc354805d0ac2 0xe6c1e487630aea 0x91a1a6c3c10c7a 0x3104028805f102a)) (q (w 0x9442ff82e3032e 0x16dc28f84f50b16 0x15d42e1885d0b66 0x1edc1cd87630f56) (w 0x7d4123485d8ac2 0x21724a2c05100be 0xef41e488530a9e 0x258421383c10c7a))) (q (q (w 0x1541a6874b0f56 0xd941c54055873a 0xe7619785bf069b 0xf2661281a50d1d) (w 0xfda42ec5d90ef5 0x176438a4975817a 0x25e62ec866692ef 0x1ec24c1c5d90f75)) (q (w 0x17643a847b18bb2 0x261605e83f88ea3 0x49a4c4c32d07f1 0x17643b349978792) (w 0x26a62ec86ac9343 0xfea4d9c55f00a9 0xd2c01649b5865e 0x7d4011818e805b)))) (q (q (q (w 0x26de19789848047 0x26e60f98ab303e9 0x11d61b284750ee5 0x26ee09188dd1845) (w 0x325a320c4550c81 0xd945d949c598ca 0x11242e349c98796 0x20b6106882c9397)) (q (w 0x330a1b4c44f06d1 0xd941c349d78772 0x277e028812693bb 0x171a4f5c8dd0f11) (w 0xe6c24349ed8736 0x27e627a8ad493ef 0x27f650381d31339 0x282606780c90c1d))) (q (q (w 0x1e22507c4ff0351 0x31c0944a13820a 0x287e0058bd88253 0x6a2514c6c90f11) (w 0x4d43424a31994e 0x29562b087ca9477 0x15b43bb4a65881a 0x24f649e813094cf)) (q (w 0x37c5ef8bd303f1 0xe2a535c56f04ea 0x103c184438b80a2 0x29fe04c82bc881f) (w 0xf2c1fd4a938476 0x10ee21d8398953b 0x2bf2552c3a30711 0x9a415e4ab3892e))))))) (q (q (q (q (q (q (w 0x7c657581f084d3 0x268a563c3cb0881 0x2d3c0064ad5834e 0x273256ec1bb12aa) (w 0x2b8611d848b031a 0x292574c02b0875 0x28e2052c313016a 0xe6c43840b58306)) (q (w 0xd0409683968627 0x2bbe224844095d7 0x243257cc2510b6d 0xd945f14afd88aa) (w 0x2c0e2de853295ff 0x17aa583c1fd0d55 0x1d1a588c1730fae 0xd942234b159492))) (q (q (w 0x1ec43a886d2962f 0x3bc34f84850b96 0x18141dc842d083e 0x1a7c3d884850ea2) (w 0x2044277442d8b96 0x107c42e84071366 0x2f2c34f85cb090a 0x1214216841f10ba)) (q (w 0x10b624285610d3e 0x10b2251c6150945 0x13f40a8442d8bb2 0x172c21683b30f62) (w 0xd8456345d98d3e 0x1764268834909de 0xecc0a884490ac2 0x172c4d987510b7a)))) (q (q (q (w 0x2174216869f090a 0x25e409d89a8885b 0xfec34f80bd018e 0x260c197856512ee) (w 0xf2c21689a10ac2 0x172c4d9885d09de 0xd7a216c69f090a 0x13be0c7801f1232)) (q (w 0x172e006800717d9 0x23da0a6c14d0365 0x20c0a341b38b86 0x22c0b4829311e6) (w 0x4ec10880848bb3 0x22c2ec82970022 0x12142b1842c810b 0x12162f28be8885b))) (q (q (w 0x178c3ca4615839e 0x2e0c383469f8bca 0x1d462f287910f2e 0x5b40b3816b0909) (w 0x21762f2873a8f63 0x2dfc2da82db0909 0xcd41b34977885a 0x2e243fd815092f3)) (q (w 0x30f41d9828716aa 0x10b42b68563113a 0x24ec53b83668ff7 0xa1c5aa815110a6) (w 0x10b461e889d0766 0x26862ef872a9307 0x14fc4d4c5df0f95 0x1a1a563c3c70796))))) (q (q (q (q (w 0x118c22485df10ce 0x227421681510886 0x327c3434867987a 0x219c56382250bbe) (w 0x118c2de82a102e6 0x28ac19b868b0886 0x10b40a8885308be 0x22741d9828716aa)) (q (w 0x26bc08a4867987a 0xecc15c8ad10fe2 0x26842ef8c3d113a 0x16ac23187fb10ce) (w 0x260c51583390b62 0x10b40a8885308be 0x22741d9828716aa 0x7ac5cb4b1b987a))) (q (q (w 0x62c58d803f037e 0x260c27a8a2b06a6 0xa1c5aa845f10a6 0x227461e83b302a2) (w 0x344c0df4983885a 0x2c6e0e4803f06d6 0xebc58fc5e300d5 0x116c22f8b1b0766)) (q (w 0xa8c3fa4b23885a 0x23b42a7858b0336 0x2ca60e485250a46 0xc7c27983710f51) (w 0x1ec442e8b291636 0x1ea62168b230d3e 0x13cc293857f0be5 0x10b42498b1b0d3e)))) (q (q (q (w 0x1ec442e8b289677 0x2c7a59ec42d0766 0x2e540cd858b0a9e 0x88c1d783ab03d6) (w 0x2cec59e869f043e 0x1fec21681c90f52 0x116c2a34b3b9306 0xeac58f8329063a)) (q (w 0x151e216869f075e 0x17943cb86d10cf5 0x25dc5a88843167b 0x153c0b184f50396) (w 0x2f4a5b2c449085a 0x6f40e0800300f6 0x25de2698976837b 0x265c5834b938a52))) (q (q (w 0x170c0fb80510106 0x2f4a5ccc7fb085a 0x289e0df8a270006 0x2e6414982950909) (w 0xdac49985e903de 0x15942c58a271196 0x2d940de8b930a3e 0xeb41d8857508ce)) (q (w 0x153c42387fb193a 0xecc42e88ed0ac2 0x151c2168b3b1792 0x17943c84b659306) (w 0x13d40e585ba9733 0x2c1c1e489de973b 0x24cc58582950bd2 0x147c2b2836b0b16)))))) (q (q (q (q (q (w 0x1f5c5c988cb1632 0x2d945ce81bd144e 0x2174476854f0ac2 0x151c1d983ad1792) (w 0x15d43fd842d0b86 0xd222a3cb3b1306 0xfc27984d106d6 0x2674295852d16aa)) (q (w 0x277e2f187c49267 0x444a38295028d 0x162c4068829144e 0x1a7c24984631306) (w 0xfc4f28157085a 0x2d543fd83490646 0x2494094870e9053 0x1e1a094c5c30d4e))) (q (q (w 0x24962f187750796 0x16f43de8a470f69 0x20a42a089250bc6 0x2794589855f13be) (w 0x117c01f8a2b06d6 0x151c499869f0926 0x10b43fd89831676 0x2d545878a2a8a8f)) (q (w 0x260c2b085469053 0x24ce54d87268a8f 0x291e14383b30f61 0x66c151861516dd) (w 0x10b425385250b16 0x17943c9461590ba 0x211c2af8b3c961f 0x291c21684670892)))) (q (q (q (w 0x17946344b3b90ba 0x327459d85b2967b 0x153c5c988430ff6 0xcac2a78615085a) (w 0xec4216885d075a 0x2cee1d98983148e 0x91c2f2820505f5 0x9e41288485167e)) (q (w 0x2cec27a851f0b16 0x153c2a385c3057e 0x291c1d883ad0656 0xecc216898310ba) (w 0x210c40b8a3c840b 0x9e42b2855f0ea2 0x162c28f8b6e8ea3 0x8e01181f29677))) (q (q (w 0x15943a88247167e 0x18541028b3b0b86 0xcac2b0854f0a8e 0x217452383b1075a) (w 0x81621689830766 0x1856269819b0a59 0x14b427984d114a5 0x294e5aa852b133a)) (q (w 0x10b44fc82510909 0x14842c485b496cb 0x41459e458994a6 0x7e442180831076) (w 0x15941248919056a 0x13cc10e84851456 0x2d942c4852709ea 0x294c2a38c9d108e))))) (q (q (q (q (w 0x81430a842d0ff6 0x8b451045899306 0x2db462f81890e2e 0x20c2ec8085138a) (w 0xce42b28ac500f6 0x13d410e8a2b0ac2 0x118c22f8853175a 0x18542c481511366)) (q (w 0x2d54523854704f2 0x1fec4c1820514a6 0x17943cb4085885a 0x16f427384970b13) (w 0x2c3c0d68b990b7e 0x179438341ad9086 0x8540d6824689cf 0x16b451e8493090a))) (q (q (w 0x15942b085510b56 0x13b427a85210b16 0x6b6216855f0b86 0x16e44a789f90909) (w 0xdc424985d9885a 0xd242698a4f06d6 0x6b45d68a070a4e 0x8145aa8a53010a)) (q (w 0x151c4c187fb085a 0xdc01d8394810b 0x95c2d581d90096 0x28ac42983530b16) (w 0x124c231845f16aa 0x2d1201bc16b0abe 0x151c10f80370aca 0x260c2af80850d3e)))) (q (q (q (w 0x178c0944037885a 0x2b140b980510106 0xce42b08565168a 0xdc5aa8a2b10a6) (w 0x124c231845f0a8e 0x5ac3fd80850d3e 0xde21689830abe 0x1c9a025c5e31975)) (q (w 0x150451e870f0442 0x135c2c5856504ae 0x178c3ba878700d6 0x116c2a380370096) (w 0x260c2af89df08be 0x21434f8493085a 0x11043c340378ff6 0x158426d83610bc6))) (q (q (w 0xdc0b285510b16 0x16f42af89df124a 0x124c22489830ff6 0xde042869f085a) (w 0xad44ef86d10e4d 0x260c12482510abe 0x1dd401b84490a8e 0x178c34187870ff6)) (q (w 0x10b434f849308c6 0x24941fd404b810a 0x157c05e832d13be 0x684387866106be) (w 0x32ec1478295033e 0x178c3ba806b0096 0x117c22d89830ff6 0x10b4042869f0926)))))))) (q (q (q (q (q (q (q (w 0x15944c1404b806e 0x6b650e86a68253 0x1c9c09d80fd12fd 0x157c5a2870f052e) (w 0x5a434f842d0aca 0x1dd43c3868302c6 0x118c01b804b0bc6 0x260c3fd842d0926)) (q (w 0xde042869f0a8e 0x31b40fd887b10b1 0x153c2a385c30b6e 0x198413f845b1306) (w 0xeac58f842d0276 0x1c3c34f8037075e 0x1c3c0d680850bc6 0x1fec3ba86830252))) (q (q (w 0x12e04285e30f0e 0x16dc38782dd1265 0x1a9c2f1842d0aca 0x1dd43c3804b026e) (w 0x260c2a787fb0bc6 0xeac58f842d08b6 0x21434f8037075e 0x12e2ef87c0806f)) (q (w 0x2d92042c5df17e1 0xda094c89d0c2a 0x177c30d41ad8fd2 0x8162ef866483b3) (w 0x16dc16e817302ea 0xcac1e683e3028e 0x1ec03c8a43112a 0x14401b87fb0b86)))) (q (q (q (w 0x6b42168b5510a6 0x5d644e83b3148e 0x1f2c38983cb12e9 0x10a433285670ade) (w 0x14aa10fc5df080e 0x13cc1bf81410092 0x126429832b0872 0x1242ef821f0ef1)) (q (w 0xd24221803702ea 0x10b45aa83950ff6 0x22741d98a47035a 0xd244eb832a8093) (w 0x5d61d9842716aa 0x1240ba885d01dd 0x1fec01b81ad148e 0x25d432c40ef885a))) (q (q (w 0xdc20385e5127e 0x1fec64e85890796 0xeb42158575108e 0x1240ba80ef10ba) (w 0x1fec01b81ad148e 0x126024855f085a 0x1a7c077c3ab163d 0x1fec0d684270b46)) (q (w 0x12461e80370d3e 0x1260248c3d0ac2 0x295a0bac4971605 0x87e4ef83cb092e) (w 0x886527898706d5 0x1ebc1d9820b14a1 0x1fec216889d187a 0x177c0248311035a))))) (q (q (q (q (w 0x95c369803684af 0x1ef21bfc0490622 0x1dd43c387b5043e 0x18141b989fb06fe) (w 0x1fec21685bd0992 0x178c0248311035a 0x178c2508257006e 0x87c1d980ee843f)) (q (w 0x95c0d68037084e 0x1394276897c81df 0x1fdc2af8589092e 0xd8421685bf0b7a) (w 0xdc0248b9904ae 0x3bc2f287b10f26 0x1a7c3d884c90442 0x1fec216825701de))) (q (q (w 0x3be02481ad006e 0x3bc10fc5611139 0x95e2ef86868443 0x3f40828895026e) (w 0x16dc2b7803286ff 0xdfc5d84033885a 0xcc0b989a10796 0x26a2019c5bd0a62)) (q (w 0x11401983ab8ace 0xdac221800b008e 0xc941f183e1084e 0x1241b080370ff6) (w 0x10b2019c22101de 0x212250cc3d1486 0x133c2508211129e 0x13241b9852b0a4e)))) (q (q (q (w 0x10e452383b3079a 0xdc3fd842d187a 0x3bc0248311035a 0x1a0a019c0330442) (w 0x178c3c340378bc6 0x6b62f186a68093 0xce07785610065 0x122077c5e30cc1)) (q (w 0x178c3ba422181f6 0x884264c9710943 0x275c01b81ad01de 0x124c216841f0c0a) (w 0xcc0a28143027a 0x22c19f44d796aa 0xc94279852b0872 0x24ec54a433f863e))) (q (q (w 0x151e04587f889b7 0xaa619582a906a2 0x268407c89710409 0xf8c2db82d702e6) (w 0x136c27a80850552 0x225410d833f12be 0x21bc5aa84d7187a 0x50c09e8493085a)) (q (w 0x294207cc033028a 0x2e245468321064a 0x30f4216886f16aa 0x234210dc0f90926) (w 0x86c21c83510a8e 0x21bc61e8b551712 0xcc0a28493085a 0x2d5430240f981f2)))))) (q (q (q (q (q (w 0x8844c9421b930e 0xdc0d680ef0942 0x51407c841f0436 0x170c249813d0286) (w 0x3e6216886f0066 0x16fc2de84230455 0x13cc276885d10de 0x2c3c2af8589092e)) (q (w 0x10b42ec85611732 0x2274019869f188a 0x158c529421b81f2 0x4a410d858b0a42) (w 0x13d42428c330b6e 0x227434f8c450bb2 0x3e6216803301f2 0xcc1db83b50d3d))) (q (q (w 0x1ea43a8858a8253 0x85c12385b10a42 0x121461985610b86 0x10b40948a530432) (w 0x227434f8033188a 0x293c1b8836a8437 0x2eb4115c3490443 0x4a407c85610436)) (q (w 0x158c44e869f10ba 0x1fa4195421b913a 0xf843d8842d09e6 0x4a407c885d0436) (w 0x1a7c10d8ab50d3e 0xe5a10dc129113a 0xaa62958a770116 0xcd42d588671341)))) (q (q (q (w 0x1fa4154845f1456 0xcc5aa8a4710a6 0x10b409480f90436 0x1c7413f8b82867f) (w 0x17c432b87830e0a 0x5cc19f89b30aca 0xcdc19a81450892 0x170c22d8bbb048e)) (q (w 0x62c045839506c2 0x214c22f8a2b06a6 0x3e45aa821b148e 0x306421680330252) (w 0x62c591808b072a 0xaa42d88a2b06a6 0x291c5aa8853027a 0x86c231845f0066))) (q (q (w 0x22e216812901f2 0x3ec3fd84c901dd 0x1240a2813d035a 0x86c231808b006e) (w 0x4a4019842d01f2 0xde1a98a2a8067 0x22e01985e50ead 0x3be24b85bf0965)) (q (w 0x16f41e782310a71 0x6c40d584a281f3 0x16fc2de80f91346 0xc1c19887d50b42) (w 0x144c21685bf01de 0x139424b808b0d3e 0xdb42798527098a 0x125c4f88c9d0846))))) (q (q (q (q (w 0x101c21685bf0b7a 0x227442e87b10d3e 0x1622077c08b06ca 0x211c07780f98abe) (w 0x3be5cc8b0f113a 0x2274293858712ed 0x27c407c41298d3e 0x22c44e8407108e)) (q (w 0x4a42798423193a 0x10b45cc80ef1086 0x21743d8869f113a 0x31aa077c89d0ac2) (w 0x4a624b85bf0b7a 0x17c0d5c5e50c65 0x15845cc41b18116 0x16fc4ee88468437))) (q (q (w 0x3bc587839b0116 0x101c4f8821a8463 0x211c20d8c9d0116 0x2174056855f0b12) (w 0x22743d8869f01de 0x6c611881b10437 0x84410a82ef0909 0x8c634f889d085a)) (q (w 0x16fc0fa8051070d 0x125c423836515aa 0x87c5cc8231161e 0xf0c2af83790b12) (w 0xd5c0d882470436 0x22c077839b0bfa 0x16f444e87b110ba 0x3be01985c30b7e)))) (q (q (q (w 0xcc39786050879 0x1544d441b181de 0x1ee43a1860480ab 0x3ba10dc0ef0bbe) (w 0x4c0ec42318922 0x2b620ecc009001e 0x1c4a0adc53f02b6 0xaa62ef8665017a)) (q (w 0x1c4c177ca2504c1 0xaa41fc433f8b86 0x15ac10d832f06a3 0x6c421484070ace) (w 0x106444b8329064a 0xaa21abc0ef084e 0x10a4154cbaf0ade 0x225c0d889f10436))) (q (q (w 0xd5c02a84070832 0xca407784270886 0x167431f4357864a 0xb14258436d8c4e) (w 0x225c4f8844286f3 0x3bc203895f0436 0xf0e0ec8033087a 0x5b40b3816b0109)) (q (w 0x106e22f8a7a87c7 0x110a211c5df0e25 0x257c1e688970552 0x7641f1841b0786) (w 0x3bc02a8407085a 0x1cdc4f88cb08553 0x181400487330ac2 0x107c02a84070362))))))) (q (q (q (w 0x27220d8c0ef0552 0x1dbc3d187810892 0x16f40d8875b10de 0x107c02a8033085a) (w 0x261a02ac0ef0552 0x8c4216805508be 0xa1202ac0ef0552 0x7641ab842d095e)) (q (w 0x15429889b307c6 0x6c61ad80ef0462 0x212142c5df0f71 0x6c414284cf13f2) (w 0x3bc29889b30462 0x10b402a85b9129e 0x86a0d8c2310a4e 0x10f420389b70ace))) (q (w 0x257c44b84230066 0x14c44d981d907c6 0xf3433280ef00aa 0x14c44d981d907c6) (w 0x13cc2b580ef00aa 0x177c02a842d0362 0x363 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,155187038290201026915322813789035655872546),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,74961887142624318423302241),(12,12416393279),(13,98531217830747915955060808),(14,10603716638),(17,8486322025807343861928),(22,315820256189040086022676158314906763001990),(25,1695873),(27,1049453076279820489),(31,114363102224523),(32,936862535571259531),(36,16107184218),(37,16644055146),(39,130302598029450),(42,133057081974913),(44,596756620472179850981355831472),(45,648576623611994127),(48,117660227911766),(50,1139544311153205436),(53,1080980472493310064),(54,4612231017210057261081),(66,1116991675178483841),(67,932332544376094855),(68,9298275992726473170974),(69,15033442382),(73,74961887142613322904313953),(78,14564114495),(82,40213487833089871499438319610413367443),(86,8892357580805304238225),(90,463044889506092206454371106879),(95,117570471175457090184601610),(96,58639839069354977142194310),(98,576527276917989393),(101,968387730009702535),(106,76171477306276163790143656),(107,7932973744041330139274),(108,6899798441129537486876),(114,963870386017198219),(118,6899902026121131114550),(119,15034163329),(124,136904231100530),(127,117570471193471488694116358),(128,69520134529876093897367686),(140,8486466158036507517062),(145,34086941048854),(146,34086941048846),(147,34086941016078),(148,38992100920156334622203983),(149,8855279415932480438384),(166,140212951860156608998548150087440264151046),(168,1085491220020134095),(169,70376462598203),(170,1026919682631073959),(171,873792345753075846),(172,873796743799586950),(173,74962403921707350382624946),(174,9003105606939358675099),(175,873793445264703622),(176,873797843311214726),(183,107214464712872),(185,14362820694),(186,4759782451802939383890),(189,8597119600884155211944),(196,819754099772031030),(197,1085495068646301872),(198,467997858884264306003884032134),(199,1035927981128999046),(204,97313289101341),(210,7896026205551489114135),(212,70376932360254),(213,123154967044112),(214,131951999590430),(215,614088687310567357556127072342),(216,132505916874881),(217,581007784720646161),(218,2150183021712667094620374800023562),(222,8486466158038588162219),(223,95669055742090),(224,102266125508746),(225,12483256435),(232,1085481323207401670),(235,932341339932188702),(236,16644595841),(240,1139540463197847709),(241,138555110064257),(242,14832746699),(243,9150404799263593185328),(248,623978908149531051570102501518),(254,9335174030106943537182),(256,932332543839166510),(258,136349643448344),(259,16107815023),(261,5132063720829625326864846963671234),(265,74962256289190918019350625),(271,15503982721),(272,69521389052606440527192264),(275,126458199400534),(277,69521389052606440527167682),(279,74960116142604352341606491),(281,2312442300355490579888528234397714),(287,1099011912359174291),(288,9187564041576979701936),(289,1089971177462849682),(290,68723637968952),(291,11677450286),(295,139102986346675),(299,136349911883804),(303,1094492364644991023),(308,842274847426166938),(310,72846340947976033335263408),(322,136354877939814),(323,16175112400),(328,15436726383),(332,136351858475181),(333,14429921343),(334,4501487489728901693519),(337,139104060121269),(338,549472143847866410),(339,76473450484243692709707952),(341,549471593488007194),(356,4612231017210325721117),(357,576494840922415133),(358,15089999657227509891106),(360,117655999504470),(375,74960116115531071020744726),(376,50031738740750),(377,66528037232687),(379,86869673861150),(382,851250702478401561),(388,70375254491224),(390,4058752127206894788655),(393,114907086069848),(395,76473708765688919074701484),(396,66524144853009),(409,6309335972843594014818),(413,409860005374976025),(415,74960116115567909022351382),(418,963883583378350214),(419,1035941177416278150),(420,69521130771167260737863874),(421,1035945575865442438),(422,4058765631409311236110),(424,74960116115567906875170886),(435,9150670554527931424966),(436,4722929486155488026641),(437,13691871370),(438,1116992772810080272),(442,111611974123661),(444,517946396431851546),(447,9150598441400703344667),(449,316949526390169680675022168090),(450,495439944778072134),(451,495439944778072078),(452,495439944778039310),(453,644075225155715142),(462,38991805749724359965663246),(469,136354945048690),(477,1085497266528034875),(479,16108011631),(482,72543260834744847966658703),(484,963870386419859479),(486,8412728726838417309849),(488,126454441304094),(489,13825335386),(490,136355079839911),(491,117661972979858),(492,60150922534374572320473226),(493,1094478076094660755),(495,70376932360251),(497,16644874369),(498,62569327575904597452873782),(505,7637794320262058107023),(506,48384350765126),(507,48384350765078),(508,48384350666774),(509,47834259308566),(511,132505983885488),(512,97315369484344),(517,932332544376094865),(519,576514084792098841),(525,9335169527061703041229),(526,76472970819354333613318338),(528,549489738181656602),(529,136351656714294),(533,9187505488733100589209),(534,2064513),(538,127008626122806),(539,576514084523597841),(541,113812742193290),(542,136353267327054),(544,549489738181656650),(545,16644055130),(546,549489738181591066),(547,549489187821797402),(558,8412728729037172129949),(563,9335079443521531822237),(565,123159127646304),(566,4243188036150737166358),(567,74962255829776474208657425),(568,62128917250127),(569,67077592064031),(570,569517099661317876882403319822),(571,70376126898235),(572,123160135016604),(573,517946396499173398),(574,8892393607397393285175),(575,64684246680382504472526987),(577,517972787932577842),(578,1008905284121591937),(579,70375254458448),(580,2080555022),(581,58639839069354975732777094),(586,1022377595532795974),(588,576523981403512891),(589,4243237584543737667631),(590,1139513522210095258),(591,1982691),(592,131955757686870),(594,1134993977985441822),(595,15906513073),(600,517946946456313882),(602,1135020366264647741),(603,576527276918145079),(620,1117024664621465768),(622,1117020816129196200),(623,1117024664621220008),(627,123157517180982),(631,574473699432974587808892387495),(632,62126568177712),(635,1139531665762648237),(636,138554573168844),(637,131957301805228),(638,9298244508218461757648),(650,309521584070648515997811310680),(651,70375925309487),(652,38690127742182208834093112),(653,4612235524110098858013),(654,968361341193633816),(663,1085497266528452713),(666,72846377841457033391915177),(667,4280162600086766542898),(669,752164363649351735),(674,73450656103665879947215002),(676,626472924550663518751311913154),(683,1135043461982863577),(684,9335169527061702738093),(685,1117027414004367540),(686,1013427025824710702),(699,1135039612752101545),(708,133055940403314),(713,138554706968699),(718,8120623152),(724,73449401725068867697614982),(736,58639802126322834567553158),(739,70375254491216),(741,68915929865478614002499726),(743,7158178969948368552070),(744,58639802121816484214194232),(747,837770144125821017),(752,9150670557827942441133),(755,14351864145614343323654),(756,8486466158039661658246),(757,963869287847886934),(758,133054732320879),(759,14315123789751604543522),(760,517964540790104138),(761,1139544862318362829),(762,2064507),(763,14315123807345938333762),(764,3187015),(765,12215107647),(766,1026942225639678146),(767,1089970077414260850),(768,16980418748),(769,648584872835080239),(770,9187505493132019597506),(771,133054732394574),(772,1035908187906162790),(773,1116963084386025534),(774,1089975025887764626),(775,1089951383434608754),(776,1080944184179867760),(779,576521232624345150),(780,702641815480746012),(781,1116972981198831736),(783,10201554968),(784,98967590600810),(785,1499259),(786,1085468127255675049),(789,117655193960495),(794,67706302975003145121497238),(800,4612167953620799184925),(803,1135040161366630486),(810,69518990575008656518930523),(821,80273610948714),(825,47832447049754),(830,136347495817295),(837,1884387),(838,480377259277109102104450097290),(847,16107962497),(855,783706608773414958),(856,819735405792378934),(857,96218408665137),(858,100065155334207),(859,927821796849270862),(860,626456299680560257235109888134),(861,806178421851078678),(863,1085481323139809415),(864,98414411309094),(865,136354944974934),(866,414381198463688735),(868,68725987041368),(870,36573806509518714615291935),(874,563016481593065532),(875,3948067152569081397327),(876,1135006073687965820),(879,7895990143215137570841),(885,4243161012903637934105),(909,9150593984536695742522),(912,1008908581582118970),(926,8053899350),(927,136347495817319),(940,136346555850807),(950,6973711533059362496566),(1000,42041866001036290677757897717763932354),(1001,131956832059503),(1003,1139547609687875765),(1004,113813010628689),(1005,113813011112078),(1006,8301953677456122576942),(1007,131956831797359),(1008,70372502659089),(1009,9150621011629736509529),(1010,3579078225698459410463),(1011,136353267253359),(1012,14564319433),(1013,12215238719),(1014,846779546028318867),(1015,68727195156542),(1016,9150427321111833264248),(1017,66524144877606),(1018,1026919682631098536),(1022,7637789816663504404615),(1023,72846340956976084891861126),(1024,1080949679992873053),(1025,1080949679992578107),(1026,4868241350068433632791428345151600),(1027,1523835),(1028,12483739711),(1029,76171219011303095710113963),(1030,139104328556725),(1031,463901001410535438),(1032,517963990832963654),(1033,138552290541679),(1034,68915671633582329186009230),(1035,102816753819818),(1036,7637848342013284106256),(1037,8965991420966902775942),(1038,968374535870169230),(1039,102266461053066),(1040,562999986703556637),(1041,4464630029828476837910),(1042,4612231016111619637304),(1043,544999333096521784),(1044,626467483757213892971505246412),(1045,1085497268139466959),(1046,576522878737178641),(1047,1139513522008596634),(1048,963850593868234838),(1049,55011991501149145550733358),(1050,76168193357941247314985006),(1051,53332421574685),(1052,846779546028187787),(1053,123155906568222),(1054,32437673631766),(1055,136355750281302),(1056,16912957563),(1058,76473561164692741804105885),(1059,15033442394),(1060,80273610948698),(1061,563017031751680062),(1062,1134987379708313724),(1063,1008886590141939808),(1064,517964540790063178),(1065,9335079445721964413122),(1066,1121528814205796553),(1067,576523981604741182),(1068,131953073455153),(1069,68725987016733),(1071,8264857495984155508782),(1072,837765749099683982),(1073,8412728724089973891266),(1074,9150548933144977547322),(1076,576523981403512894),(1077,8744306190573187645514),(1078,76171477306276165937881288),(1079,16980418780),(1080,66526963761232),(1081,1117010367546572857),(1082,9150593984536427307062),(1083,1080977169931051089),(1084,1117015865104793657),(1085,932341891634380959),(1086,596757225045801650684908077250),(1087,7490202348875288789131),(1088,7651115062),(1089,716150965162065966),(1090,842260551895662682),(1091,788217356300238987),(1092,842269348257251467),(1093,824246153117778006),(1094,12483674158),(1095,123157516910655),(1096,932341340804694166),(1097,68010231755542662560481310),(1098,136350046101534),(1099,136353804197974),(1100,9335137992517120303182),(1101,783709904019308590),(1102,16644833409),(1103,819708464468508697),(1104,623996742093014362358575366344),(1105,1139544312226742453),(1106,1035945575462789254),(1107,131956831969391),(1108,131951999442974),(1109,1040432130981970062),(1110,1035941174596984862),(1111,1089997560506671187),(1112,113260301770782),(1113,138548934582331),(1114,9335151512112900833489),(1115,1035930179346415677),(1116,1089973374874959933),(1117,842269348726947979),(1118,1135002774078464046),(1119,138548934950973),(1120,8929187968523784953945),(1121,576529479162880062),(1122,927840490828922958),(1123,1008892084880662555),(1124,842269899086766219),(1125,932347939015483531),(1126,9150670557827942449320),(1127,16107036775),(1129,16107552879),(1130,83568655515672),(1131,123152752181295),(1132,123156980162656),(1133,138553498763357),(1134,50031738740758),(1135,563016481593032760),(1136,1040445877024571527),(1137,68723637944349),(1138,70372704059421),(1139,4722911482202070384665),(1140,563013182924111934),(1141,25840603807761),(1142,8892357580805304344770),(1143,9298244482376448442537),(1144,102265051635847),(1145,833263249520951440),(1146,118761685803158),(1147,355818457503285265),(1148,932336942758183047),(1149,1035927975893524519),(1150,8929066404872709161106),(1151,563016481593057309),(1152,65977879126102),(1153,131949046661206),(1154,138554371571884),(1155,7651246166),(1156,102816753819802),(1157,563012083009683485),(1158,4501523518525920698394),(1159,936862532081139847),(1160,279253416017076246),(1161,8486020236247892090902),(1162,563003285842771994),(1163,14361845782),(1164,109413622153383),(1165,680106771759169623),(1166,837765749099577482),(1167,97315369500732),(1168,824254950485975175),(1169,842273747041992855),(1171,8486322025257252348046),(1172,136349642858551),(1173,36876480744837932821069866),(1174,6936818042707483484191),(1175,576527276918104112),(1176,96216797241383),(1178,576494841123766301),(1179,517946396499173414),(1180,7637740263871517638790),(1181,1085497268072218825),(1182,67707483566623862532800662),(1184,16710811702),(1185,136352528539703),(1186,6494019569317285339151),(1187,936862535503962271),(1188,1008923428546789520),(1189,544965794837291033),(1190,481935743771074586),(1191,139104060407989),(1192,1139531663749259406),(1193,103915594293390),(1194,96218677321870),(1195,252231819058208790),(1196,1085485721589465289),(1197,74962293209726508034818248),(1198,8744306190573187448874),(1199,8412728726839155589314),(1200,8892357587952331268290),(1201,136351858401432),(1202,12214820918),(1203,1049399193229639718),(1204,576527829694210110),(1205,932356186829086879),(1206,1085491219147604166),(1207,1103452285570842680),(1209,3948017612972643049501),(1212,74962293182696662591201481),(1213,1094477526070542490),(1216,6899911046515867771027),(1218,396364600662482969),(1220,109407313256470),(1221,436897548205604886),(1222,70372703993885),(1223,8254881848),(1224,16107135088),(1225,391847254522282009),(1226,562982392370028570),(1227,64684246675877799292821518),(1228,1026919683100868776),(1229,66524614721592),(1230,1121528813870252208),(1231,6510313560),(1232,136351925149754),(1233,36876296263881448235851818),(1234,134702725243050),(1235,355818457503318033),(1236,136355683246194),(1237,4464621029226963206169),(1238,932341891634348177),(1239,114363102093451),(1240,9335169527061367455956),(1241,1121528813466951794),(1242,463918595878543382),(1244,8597218666330316988586),(1245,6862891406993763065878),(1246,436899197540098077),(1247,9150548930945954291766),(1248,544992736026746935),(1249,36573806464478319221088278),(1250,68915671611059932532818076),(1251,36876480744838482845556810),(1252,36876480731318886796550223),(1253,121504625598544),(1254,9298001285247925452954),(1255,71333560152741101678542877),(1256,4464630041924447559750),(1257,932332544376094859),(1258,9150287688078343987231),(1260,74961296806245824178077742),(1261,95669055742107),(1263,133057014145138),(1264,113261912383542),(1265,4612235507613666000927),(1266,114363102478471),(1267,4722911482202070376473),(1268,1085491219147604103),(1269,1089933785946120214),(1270,114907555831900),(1271,8929066404873044705419),(1272,4243215057748501389391),(1273,130307229155533),(1274,842270998598467723),(1275,114907555831896),(1276,1139543210836074669),(1278,1121528813870252205),(1279,544988885387018265),(1280,549472143847800858),(1281,1139544861982859477),(1282,1139544312227045589),(1284,8928940288138948984946),(1285,66524614721561),(1286,70372435558425),(1287,576527830096896062),(1288,1139544862250991788),(1289,1089933785946120219),(1290,842270998531358858),(1291,8389091376),(1292,8744526873552199966818),(1293,3948013104425213616154),(1294,409875398537764893),(1295,873795096478441611),(1296,391843957598208031),(1297,576519582283063358),(1298,136351656902713),(1299,8486466158037782855851),(1300,1089939836951601240),(1301,114363102494918),(1302,1135039612819472588),(1303,1139544862251253964),(1304,133049497796670),(1305,846779546229530781),(1306,4929140579312767979750745491980422),(1307,8892393607397863047224),(1308,463042471359269038271310643263),(1309,1089958530729787420),(1311,47832447049742),(1312,932341891634348167),(1314,824254950485901447),(1316,4243233079294843084879),(1317,123706736353343),(1318,102266863288378),(1321,76473745654659174557671600),(1322,133056410091634),(1324,6752292044734167334958),(1325,1139544860908806301),(1326,7158129430352400441490),(1327,37783433413509929778208818),(1328,1035908187906162799),(1329,113813011087375),(1330,8929264525868018638935),(1331,133056410042454),(1332,4722884455656772460606),(1333,529900905883468770265670017166),(1334,302092130261716851470801526863),(1335,131953073193023),(1336,9335169527061367455961),(1337,576514084456497177),(1338,106994436563929452900040754),(1339,132506990485703),(1340,1040445325188653191),(1342,76471531802160004332847150),(1343,842270998262898835),(1344,1139544862049927341),(1345,1117024664621293736),(1346,76472823227382396752470203),(1347,1139544862318100653),(1348,716156463526002742),(1349,481939042305957930),(1350,8486515703133926711498),(1351,76473561164708136510693570),(1352,55011991293981364339523600),(1353,842273747041968275),(1355,6457126115808912064572),(1356,119309226336310),(1357,409875398806396959),(1358,517963990765715478),(1359,968388282987151561),(1360,1135039612819472587),(1361,1094477525197996179),(1362,4169459600052776476686),(1363,1040445326933483655),(1364,851283146058317978),(1365,102816485294234),(1366,896316391606640786),(1367,7158160953350030549130),(1368,4501442453182267760666),(1369,61357486868970853215559722),(1370,1121528814205870288),(1371,927841586246377526),(1372,1049465718582927530),(1373,1085463728873529489),(1374,8892380109248801398926),(1375,119311374639250),(1376,1085463729074946190),(1377,1040428282691272873),(1378,8486322025257252274310),(1379,614092012299275141704619581523),(1380,1040440927074992270),(1381,1085463728604979342),(1382,7158183480145401471146),(1383,936862535235526815),(1384,103366643761299),(1385,932353986262196362),(1387,409861653031788558),(1389,1135044011469701289),(1390,68915671611061580860604555),(1391,8744306190573187645482),(1392,343036863428467489912269571095365558550662),(1393,131957301805227),(1394,100616991817774),(1395,576494841190866969),(1396,932336941617201287),(1397,7933036814227725312135),(1398,873796744135131270),(1399,995362593965752394),(1400,14832722075),(1401,752135226322731030),(1402,7158124910807975280774),(1403,113812541137055),(1404,1139544860908789941),(1405,95665162469422),(1406,37783433386475137605541914),(1407,36876480731318336772235290),(1408,15435948079),(1410,74961296842296063217352752),(1411,9335137963375833579550),(1412,1135039611141693582),(1413,596756620066319953411897024646),(1414,1040445877024710791),(1415,15033442410),(1416,76473745560083579966652502),(1417,1049465171377447046),(1418,7194748159885390307407),(1419,4501487489178541875226),(1420,8412526042313250930856),(1421,936862535638196395),(1422,98967590600794),(1424,819708464736944157),(1426,7158183480145401471149),(1427,810742502202261534),(1428,42041886283445289423724593488393019563),(1429,9335169527061367193780),(1430,846779546699489450),(1431,8264857502583775559738),(1432,1135039612819210412),(1433,851276548451590279),(1434,842260551761551502),(1435,846779546565034131),(1436,569508637365048019613859307578),(1437,344407132494863229838164023287323135803576),(1439,101716571013289),(1440,32342566113845914739662862),(1441,34760196392146287500435482),(1442,76473487157030168680571050),(1443,121510397894802),(1444,963870387493060671),(1445,9335169526511208620205),(1446,788217356300238983),(1447,842269349196808334),(1448,1139547611231781052),(1449,9187325328253854843050),(1450,13960339651),(1451,1139513522210095274),(1452,833262699832221838),(1453,126456051843135),(1454,819754099772031039),(1455,12214550591),(1456,138550679928895),(1457,100065222320144),(1459,932341341543014539),(1460,3948017612972643278879),(1461,96768768532615),(1462,8892141388779454971934),(1463,76473265980763713637466300),(1464,702640713217318928),(1465,1085497268139139241),(1466,837766299459616934),(1467,74959009283906837427200087),(1468,76171514199765414411894955),(1469,1117015867252736089),(1470,4722915982502626050079),(1471,1139547610761617589),(1472,436899197137412125),(1474,2821383228899276531302032309817313008775667870),(1475,842274847291981996),(1476,5132046386344455527119172654457026),(1477,72846193360509896266252482),(1478,8929233021562488823895),(1479,96768768655499),(1480,963853886832238615),(1482,128104850071694),(1483,113812943519882),(1484,126458870636646),(1485,6899884020519520125071),(1487,842269899086880907),(1488,52896666536813259746492494),(1489,58639839069350577686372486),(1490,117659958689855),(1492,9297978736457355091994),(1493,76473598022154291630325941),(1494,1121528814205788361),(1495,517963990832963606),(1497,4501419935184466886730),(1498,8892393607397393285176),(1499,576514084792131672),(1501,596757225045819665082477830289),(1503,70372771094545),(1504,128106460790951),(1505,126457662529583),(1506,932341341542989959),(1508,16175112368),(1511,69521130766659259036942470),(1512,569517103240364572985693126790),(1514,7489927583114235363354),(1515,515045623493308057539496787994),(1518,67707446474948190558421079),(1519,58639654547857848767987850),(1520,8265069165717538734161),(1521,4501523517975896342554),(1522,4243161012353009967130),(1525,936862533691826311),(1527,6789226075725204021383),(1528,1116991675178483832),(1529,824246153319178382),(1530,8929233055646141317142),(1531,896269658066968598),(1532,9298249001915302977622),(1533,87421510336535),(1534,61360143506397979670143118),(1535,1035945026109628550),(1537,103366643605651),(1538,4612231017210325729309),(1539,1139543211641249949),(1540,100616991588398),(1541,100616991866926),(1542,86871888846983),(1543,8412557571359201657000),(1544,8929151952371149840465),(1545,4501523526773063172146),(1547,131948845293658),(1548,7490224873471770607772),(1550,86871888060443),(1555,1035926881885814886),(1556,9150620988537844391975),(1557,7932924206644854997131),(1558,9150404802562128052254),(1559,123153960378422),(1560,549472143847866394),(1563,1294399),(1564,4501442453182268006429),(1565,13825335343),(1566,16644964481),(1567,9187406391946964574286),(1568,463918595744325646),(1569,1116946039942357079),(1571,792729753027199111),(1573,78621188775967),(1574,71636012991137276994363562),(1575,842269349196734606),(1576,846779546430816403),(1577,7896048723000072126550),(1579,932341891634380939),(1580,113259899117592),(1581,95667712679960),(1582,8389091384),(1583,8892294512816187367510),(1585,824254950418817166),(1587,16241352795),(1592,68727597391927),(1593,770182610516664346),(1594,626470506071704371203474423965),(1595,544983387359035423),(1596,5755960670030310105176),(1597,123153557487707),(1598,13825433678),(1600,73450139567777776748970044),(1601,1139543211641364653),(1602,1116992772810154000),(1603,74960116079538558355341359),(1604,8855256872091256086554),(1605,123156980039743),(1610,1080949679992332315),(1613,837755300987248698),(1614,123159664664662),(1616,1085497266461581488),(1617,963870381855465495),(1618,53330072436767),(1619,1982587),(1622,9298248970028995846237),(1625,64684505060910222651138134),(1626,1117005969499996217),(1627,810742502202245148),(1629,1080962878159519856),(1630,1135039612819316912),(1631,138545579434077),(1634,16241868923),(1635,133055269265494),(1636,136351925100664),(1637,102265185591326),(1638,16644006008),(1639,15436046438),(1640,102266796204086),(1641,15368953979),(1642,8264852966545400717338),(1644,8486186877131357364311),(1645,131953677680751),(1646,9297969755651815989363),(1648,9335142502161846821044),(1649,8855401009271242760281),(1650,7896044216647773003834),(1651,4612231017210728382493),(1653,4949472510447811734961015806771348),(1655,70372771160089),(1656,1035877398157582407),(1659,963853891262038105),(1660,1035913683047768091),(1662,4464630033127280664598),(1663,8486466127797655748697),(1664,465521978620960357151515959394),(1666,133056342933615),(1667,138553901154415),(1669,126456320352314),(1670,126454307086364),(1671,15435948122),(1672,1135040163111460976),(1677,72543149753411655529332823),(1678,74961665921321318558793817),(1679,1089994267609227360),(1680,1080966173405634672),(1681,9150666047630171045977),(1682,1116958684795871261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4210dc56700a9 0x149a118c8970ad6 0xcbc11842a98b56 0x10bc44b821b050a) (w 0xf8c0d88853083a 0x14c44d9843d03b2 0x101c019842d00aa 0x178c3da405581de)) (q (w 0x1542b08c3c8363 0x27c42af89de8437 0x1284203821b0362 0x3bc02a8c3d083e) (w 0x1d82077c0550092 0x3bc10dc0330bc6 0xcbc1c2405580aa 0x2f41fd40ef8b7e))) (q (q (w 0xcbc2f185650e1e 0x12841e585610362 0x30f42af89df0ac6 0x18ec64a89a68363) (w 0x4ec0a28141035a 0x178c2e181b10cc2 0xe1a024c0490d3e 0x21420d6c24700be)) (q (w 0xd942f841b186ca 0xd5e13f847a86a3 0x8a4017814d04c5 0xcfc30d8a25045a) (w 0x2dc06e80e101a6 0x170c1968331080a 0x108c18583c700aa 0x214c4a7402f8f5a)))) (q (q (q (w 0x2d2c10a83bd010a 0x131412385290a4e 0xbc25c84b31852 0x13ac27284ed038e) (w 0x12c2ef83651202 0x22740ec83e3050a 0x16f42b185710ada 0x12421685c30b7e)) (q (w 0x162a017c3cf0796 0x149c0cd89610a9e 0x2d142f584d30a52 0x13940d384ed16fe) (w 0x1dcc1b2890109d6 0x1dbc39985650aea 0xbc64e889702e6 0x15421685bf0b7a))) (q (q (w 0xbe1e585310092 0x15fc4b082a91715 0x9243fa414d8a9e 0xae415b858b0336) (w 0x214c2d884d10482 0x123c42a41c789ea 0x26cc07c422990a6 0x92c24a8ac681f3)) (q (w 0x2d2c042854d0b6a 0x131426a830d048e 0xcbc2b585270846 0x15a449d8897050a) (w 0x28144b08b8b10a6 0x7644d485c30b7e 0x2274216805507c6 0x92e024802f01f2))))) (q (q (q (q (w 0x56c04b824f0165 0xaa622d854b07da 0x15ac4df83f105dd 0x56c11285c30462) (w 0x8c61e381d907de 0x8c2177c5670509 0xfbc1548b8b0b56 0x22744d481370276)) (q (w 0xf8c216824b00aa 0xf1c01780f903b2 0xcbc17742318092 0xbc07c89a90462) (w 0x15a444b42318092 0xbc07c89a90462 0xccc15e402f8092 0x1e0c0888097092e))) (q (q (w 0x95417180b30f0a 0x16cc2db84ed09ea 0x16f44b0848f07da 0x15844d981370b7e) (w 0xf1c0178443029a 0x10b402a80490276 0x1f4680891c8167 0xb427782490006)) (q (w 0x125c479819b163a 0x162c27684f50b62 0x215412087850f06 0x2cc249885309a2) (w 0x16f409e814d0276 0x10b402a80330b7e 0x158c2b085651366 0x1e04024802f0886)))) (q (q (q (w 0x211c0178737005e 0x73c294402f805e 0x73c29784b28167 0x253c64e8485065e) (w 0x10b42df85630b72 0x87c5cc8b0f092e 0x8c6024889d01f2 0x9262b186d71939)) (q (w 0x2e6442382310736 0x8c644e821f161e 0x2c3c5cc8249108d 0x149a124c89d043e) (w 0x8c426982490736 0xd945778049113a 0x211c01785bd161e 0x13b45368b0e8463))) (q (q (w 0x3e410f8b990462 0x16fc2de889d108e 0xa7439b40f98092 0x124c22488530e8e) (w 0x87e25584d10a3e 0x4c051809719d5 0xae42b2860d0b5a 0x3d467c8723057a)) (q (w 0x124c1de84470956 0x25e2b084f3026e 0xbec14b8817116d 0x9b409d81fb0336) (w 0x162c2b282790e86 0x69c04b845b0b56 0x170c1b2812909d2 0x87c27684ab026e)))))) (q (q (q (q (q (w 0x3e44d985310ac2 0x10b402a8049005e 0x26d204bc5bd0b7e 0x1c143b4821f817a) (w 0x1e0c01785650ac6 0x3e409d86570ac2 0x87c3b94097812e 0x197c2b285630e1a)) (q (w 0x158404b87b30276 0x280a04bc02f01f2 0x1b5c3a3421f8a9e 0x1d0c2b187330e6e) (w 0xe6c2d984ad1716 0x1d1a118c21f0926 0x12b40a687370362 0x8c422489b3005e))) (q (q (w 0x3e402a8049012e 0x1b5c31041b1885a 0x66c2f58b1d184e 0x149c29480b30736) (w 0x162c2b182a30b6a 0x12402a842d0362 0x1cca059c561012e 0x16cc4298743162a)) (q (w 0x134425484c50ac6 0x25c059857f0996 0x10b402480f91366 0x112414e804a812f) (w 0x25c221802f0b7a 0xdb40ee82468167 0x69c028894503ea 0x16f42b784e9070e)))) (q (q (q (w 0x25c09e85c30b7e 0x7761b281b181f2 0xd940ee89c70509 0xe6c291804b09da) (w 0x16f405984930b66 0x15402480f90b7e 0x2ce04b8443085a 0x25c01781750095)) (q (w 0xdb20bac0b30a82 0x14a40fd8215035a 0x15bc16d8085099e 0x170c2df837f1342) (w 0x3e42168049027a 0x111c04b804b06ca 0xa1401785bd16de 0x110c025836502ea))) (q (q (w 0x25842aa83bd0736 0x25c1f181d90092 0x21621680b301f2 0x21427685230361) (w 0x12c1b28175050a 0x1241cd80970886 0x16ac49d8852810b 0x5d414280850926)) (q (w 0x25c02a83e303b2 0x2cc216804901f2 0x2ce04b83ab010b 0x15a422186d7112d) (w 0x3e402a84930736 0x12c14280851352 0x225a059c0b3012e 0x110c2b483651766))))) (q (q (q (q (w 0x16f402580b30892 0x25c04289a9005e 0xf040d9863e805f 0x15401788950926) (w 0x110a042c049113a 0x10b40428463045e 0x108c10280b9113a 0x2162ef802f112a)) (q (w 0x1742e18ad70885 0x504343802f112a 0x22740a285df0c7e 0x25c2b88084812f) (w 0x25e2ef863e810b 0x2ec102814104ad 0x22742e1812715ae 0x225c01788950886))) (q (q (w 0xe45664085810a 0x2da404789a1009e 0xd742d8804b0886 0x14b4295844910a6) (w 0xf040a182170926 0x19c02e8247012e 0xf8c44a808500a2 0x10b42e1889d03b2)) (q (w 0xe6017804900aa 0xe44d985bd1391 0x2eea025c4490092 0x1cdc318885309a2) (w 0x17412382870096 0xe402485c300ce 0x12e247842d08b6 0x2c1c42984f510a9)))) (q (q (q (w 0x123c02586950d42 0x15d40178049085a 0x13d410f404b8072 0x1a543508b070656) (w 0x13e1de83b90aea 0x18c436b85610c6d 0xe6c1e0804f00ba 0x154216804b0926)) (q (w 0x12e0248039005e 0xf04027805d0c71 0x1d1c42940858926 0xa1c31c82170482) (w 0x123c033805d048e 0x170c02580850d4a 0xe40178055085a 0x4c00a404b8092))) (q (q (w 0xd940774085801e 0xe6c2b08b99161e 0x1622047c8470072 0x1314587855f1492) (w 0x23c4ce852d1732 0x6ac02482170072 0x20ec033805d048e 0x12e01785c30096)) (q (w 0x12c01c85631939 0x1742b1862e811f 0x16841e08893012f 0x25c0fe40b38a26) (w 0x1cca077c85509ea 0x2eec12340f98ac6 0x214c03384d101de 0x116c2b182870d32))))))) (q (q (q (q (q (q (w 0x19e07c85c30166 0x124c1e08097009d 0x10b4025808f00ce 0xe4017804900aa) (w 0x13e5ac8b188097 0x139c07d81410cdd 0x28fc0928ca30792 0x159402585c3024e)) (q (w 0x10b4017816303fa 0x124a033c0390092 0x32740b98b8b170a 0xbc02a842d01f2) (w 0xe402484d302ce 0x19e01c856300ce 0x12c2e18295132d 0xbc0b181fd0aca))) (q (q (w 0x10b402480390ac6 0x149c1cd86d6811f 0x211c64e8b99161e 0x23c2c5814d0b56) (w 0x158c269856102ce 0x154024803900ce 0xd443a3408f885a 0x23c3a587330e6e)) (q (w 0x157c03384490ac6 0x28fc64e40678072 0x12c2b2856309ce 0x23e01c802f1076) (w 0x23c26883bd0a4d 0x12421684f50072 0x1a5456b8618812f 0x214c004800f0026)))) (q (q (q (w 0xe6c1c340b388c6 0x1542df80ef8926 0x2cc1b2808f0096 0xbc21685c3012e) (w 0x25e0b5808f0096 0x1a94059cad70d01 0xbc2e1846301f3 0x10b404780970096)) (q (w 0x153c42280f882eb 0x1d1c0ba8b8b0642 0x170c0b584f5012e 0x12c0178055085a) (w 0x25e0248039011e 0x3e65c5854f0b65 0x2be42c541758e8e 0x6ae28f86210aa2))) (q (q (w 0x124c0d5886f02e9 0x5d423180b282eb 0x4140e386708167 0x16ac09280f501f6) (w 0x5d62558b8b08c6 0xd942df845b01dd 0x25c01781fd0166 0xe40258067011e)) (q (w 0x170c21680550092 0x1584094874281df 0x2cc27680ef02ea 0x26cc04b802f03fa) (w 0xe40258067011e 0x170c21680550092 0x309c5bf872281df 0xbc0fe856105e2))))) (q (q (q (q (w 0x3bc0258067012e 0x4a621680490072 0x25c01782f103f9 0x10b401c804b0092) (w 0xe742b18b1082eb 0xbc0fe80b30252 0x23c2e18067012e 0x15401c804b0092)) (q (w 0x2dfc33840b3885a 0x118c0594129996e 0x5d409280fb0252 0x170c04b81fd01de) (w 0x19c025802f085a 0x25e0248039011e 0x944059c8b50b15 0x3be2a884930b6e))) (q (q (w 0x158c14981a5024d 0x13442b2858b0e0a 0x170c2a880ef10a6 0xbc34d80390096) (w 0x23c04b87370f02 0xbe21680550092 0x2c7427a87810451 0x23c39b8067005e)) (q (w 0x25c21680490072 0xbc58e84f501f2 0x23c04b87370f02 0x10b4024803900ce) (w 0x1cbc07c402f80aa 0x22c02a842d0eb6 0xbc10d8033087a 0x12610182fa8073)))) (q (q (q (w 0x1241238333167d 0x147c462858b04f2 0x125c01c84ed09ea 0x16dc3ae875f057e) (w 0xf042a785610c5a 0x16f42498b8b01de 0x10f44d985c30b7e 0x22c019872f0eb6)) (q (w 0x10b402a802f0436 0x1f419981f88073 0x13bc61f802d028e 0x13b42d5858b0ac6) (w 0x85c10a821110aa 0x14b423185bf0b7a 0x125c42984d1091e 0x1cbc01c875f0eba))) (q (q (w 0x26cc216875b00aa 0x86c019843d0116 0x2e1c38c402d805e 0x13d40cd849b118a) (w 0x53442a858b09da 0x1d7c268875b0e5e 0x14b42e1802d048e 0xe442984d1091e)) (q (w 0x22c397843d1366 0x10b410d875b00aa 0x1594019802f0eba 0x15840178033087a) (w 0xb6019802f087a 0x2c040d4402f9462 0x6a201cc88d0067 0x8842d94049805a)))))) (q (q (q (q (q (w 0x13442bf85210692 0xe2025c56314a6 0xe54016838f03f2 0x7f41e4812700a2) (w 0x246427a855f194e 0x20241498a2b02ca 0x13cc58d88170aca 0x162c2b18a530a4e)) (q (w 0xdaa01cc5510096 0x1561ca8af108fe 0x15404180730439 0x94414985b70072) (w 0x15940b285510b16 0x13cc27a856314a6 0x91a01cc04b0a4e 0x1ad404180558066))) (q (q (w 0x445304067805a 0x2c04123821500f6 0x329c14380250352 0x158c52984f50abe) (w 0x152039c4f31456 0xe541b58003158a 0x159401685fb00e6 0x13cc58d855f194e)) (q (w 0x152039c56314a6 0xdac0018ac50fd6 0xe40398067072a 0x149c65384f31636) (w 0x157c0168a530096 0xe62b085630aca 0x1ac400a8203101d 0x29840d440158c12)))) (q (q (q (w 0xe65aa80388097 0x1d1c28386170e6d 0x19e0168743186e 0x19ea039c02d13d9) (w 0x22e016871f126a 0x152047c02d05fd 0x25e29281bd1372 0x6a4077c5070f25)) (q (w 0x1e443cb877d0b2e 0xecc016855f13da 0x3e601c8561186e 0x23a094c4ad0a91) (w 0x2cc61b8279057e 0x112403381290b6e 0x19e01c856101f2 0xb443789cb0f1d))) (q (q (w 0x134c5b9858a81f3 0x157c633804a829b 0x1c00680111092 0x25a025c02d16ba) (w 0x20242b180731a3e 0x94416b855f0b16 0x159407c802d0096 0x16bc0a6839b0766)) (q (w 0x21ec02a404b8b62 0x73c404855f198a 0xb402582db0396 0x298c00a404b8aca) (w 0xc3c00780130622 0x3ac07240158012 0x156001811913a6 0x157c2b287eb005d))))) (q (q (q (q (w 0x21ec2918b6e812f 0x25a075c3b115ee 0x25e3f582471602 0xecc2b280f901d6) (w 0x10ea075c04b0736 0x7dc02a81971232 0x158c0948b291676 0xec42b2808315ee)) (q (w 0x2a1c2b18a2680ab 0x1fac12380150252 0x3e402580eb00aa 0xe6c1db83b30aca) (w 0x2bdc00a86e08097 0xedc2b285b70252 0x1563f58246802b 0x16cc27a8523009d))) (q (q (w 0x4a405982510b06 0x25c027caf70106 0x159407c804b002a 0x28c2025c39b0766) (w 0x1fac02a8b010abe 0x12c2248015009e 0xe6c016856501f2 0x158401c80670766)) (q (w 0xe61088b24802b 0x159438082e90351 0x54148802d002a 0x157c303404b8ac2) (w 0x136200ac04b002a 0x17540d4404b833a 0x19e16d84f6809f 0x25e0168c370351)))) (q (q (q (w 0x2df2059c475070d 0xedc29540eb8b22 0x20c46298c5081f3 0x53646187688253) (w 0x32ca0bac0510249 0x133c29641a585b2 0x9601283448357 0x6a20d6c1b70ba1)) (q (w 0x163c02741b18b1e 0x6ce2a08826809f 0x263a0e3c6170ed1 0x2841eb41d9857e) (w 0x80e5d281a883bb 0x1222102c4510b8d 0x2d240d4421b8792 0x87e0c38bc4843b))) (q (q (w 0x13a110c4ff038d 0x49434c404f89fe 0x2e9401682208453 0x3d408882288443) (w 0x88611087728453 0x7dc296838d0985 0x317c2678181045f 0x148c58d42318bd6)) (q (w 0x26942da424183ee 0x1674381424985ae 0x25ac26082408497 0xe62120c4f30106) (w 0x52212ac1ef0982 0x2a9c0948255135a 0x90403082d71196 0x242412985b715e2)))))))) (q (q (q (q (q (q (q (w 0x8c416b82a3102e 0x18411087750532 0x155405582588293 0x13d411882d7046e) (w 0x20c4296852911da 0x1dbc3998187097a 0x8a415b42419196 0x8c441882d7046e)) (q (w 0x7dc0db80510102 0x2e940a4824103e6 0x8843ba85751196 0x12ec515414980c2) (w 0x52420d83b30316 0x7ec2ba82210eea 0x133413641498496 0x92114c85308b6))) (q (q (w 0x6ac0fb84c3069e 0x6a2012c4cf0302 0x1dcc0a487530a12 0x5265d2802d198e) (w 0x5240d5c2270351 0x526663802d174a 0x6aa118c42b0b15 0x15840d5cba5005a)) (q (w 0x52666381490ef2 0x2cc2120c4af0e79 0x4a2125c529189a 0x1672094c1a51072) (w 0x95638181a583f6 0x1ccc12a81af0495 0x15d4110877500c2 0x238a0d7c77b0ba6)))) (q (q (q (w 0x95e2fd857510e6 0x95a142c77b0106 0xa140fb83d515a6 0x15d43bd81290cee) (w 0x8843ba8a790aee 0x17ac59881bb00c2 0x6dc11087750aee 0x1424101412980c2)) (q (w 0x6bc12a81290ea6 0x9042e98bf90ee6 0x4a60a486470ef6 0x1dec2e982270405) (w 0x52432381aa835f 0x266a094c49f0252 0xc6431741498502 0x18ac094821c8357))) (q (q (w 0x1ddc16881290dca 0xdec29082308253 0x80e3eb855116fe 0x4a210ec50b0351) (w 0x2d1c0ad4129805a 0x1da2118c23f0472 0x204120c7531446 0x2b340dd8831188e)) (q (w 0x1dcc11885eb18be 0xb439985b7047e 0x14b447682408463 0x1dbc279832b09aa) (w 0x317c3b9854b005a 0x317c15387330a9a 0x1ccc118854d0bd6 0x2e9403081290ede))))) (q (q (q (q (w 0x4a42af82210eea 0xb464081288463 0x8c4120c2bf174a 0x28dc05681aa8463) (w 0x71a056c76f0e66 0x2e9437287730a16 0xad20d5c231005a 0x2b20e3c2b713b6)) (q (w 0x152c372877910e6 0x13d4543803916a2 0x1c0c39981ab05b6 0x18409482210eea) (w 0x772056cba5005a 0x159c06a41ab87ba 0x4a412f814c83bb 0x2e94056877b005a))) (q (q (w 0x91c01c81dc829b 0x2b40948733029a 0x90403082210eea 0x2b40d741dd974a) (w 0x8843ba84cf0ef2 0x163c3b941af83ba 0x6be056877b035e 0x6bc0eec55f0251)) (q (w 0x7ec0ee8b04835f 0x6be0168ba5035e 0x1c0c2af859d0ef1 0x92a094c1fb0252) (w 0x1ccc05681af1016 0x1b9409482210eea 0x2c62030c061029a 0x1c32056c2d905aa)))) (q (q (q (w 0x1c44382870115fe 0x1a9457f86a88253 0x6a20a6c6970d36 0x5440d7ca99013a) (w 0x1c34382859b005a 0x2d5451a82b483bb 0x8841ef86fa8443 0xf942b987ff1636)) (q (w 0xcdc19c83530b62 0x28ac53b8355066a 0x77422d845f10a6 0xecc5aa802d0e12) (w 0x77638687050b36 0x228201bc31f006d 0x88601b8a2b0976 0xdc40ce817b12d9))) (q (q (w 0xecc27e822107fe 0x4ec2fd81a88463 0x1c142cd802d0872 0x8c40a88a990e1a) (w 0xc9418f870903ba 0x15b41fe83668483 0x9041108a2c8497 0x77411881510496)) (q (w 0xe420eec7090766 0x257c0a8422186e2 0x3744f786b08463 0x249a120c56901c2) (w 0x9560dd89ef0ace 0x95e041856717a1 0x1c2c2f485071565 0x1c442ca82bd034e)))))) (q (q (q (q (q (w 0x1c341208aed04ae 0x3b4448808304aa 0x2ebc382425f8dfe 0x1c4412f8561137e) (w 0x9540308a8904ae 0x3b444880b70482 0x2e5411142578106 0x127c261425f8a4a)) (q (w 0x165449542858ace 0xa5638585070e22 0x8540a5876d0a89 0x7762af870903ba) (w 0x1c1c38a8a0510c5 0x77438789ab104a 0x157c38989bf144a 0x97c142870b052a))) (q (q (w 0x1bfc384870d094e 0x2341cc83610c96 0xb40f341dd8106 0x69c0ee891c83cf) (w 0x2dac5f58bc50392 0x23e407080cf0052 0x72600180831122 0x20c0018ae91239)) (q (w 0xecc485870e83bb 0x1c1c61785c684bf 0x2dbc4e7871504be 0x1bfc384839b094e) (w 0x1c14085866f172e 0xabc386808303ee 0xc569802b178a 0x111212fc1c903ba)))) (q (q (q (w 0xe541b98361139e 0x7dc157825f1636 0x19bc2cd802b178a 0x774085870515a6) (w 0xc0e480f50e1a 0x2b2456241c98106 0x11c1ec41dd8106 0x20c1cb839503ba)) (q (w 0x1c1c21a898a84bf 0x2ab40de80610276 0x274c0dc80b70806 0x7741ec800b0086) (w 0x72412b8083065a 0xdbc023836a8373 0x97c04181b90732 0x1c1a0eec1c904ae))) (q (q (w 0x4ec1e5866f1872 0x274c07287050266 0x1c44030836b008a 0x77456285670ada) (w 0x97c0dc839906de 0x95c37d808319a2 0xb424341b98392 0x15b409480608393)) (q (w 0x7e44aa818f0ace 0x289449a41298372 0x4a20eec02d0276 0x334416280fd18e6) (w 0x1c4a094c7050df6 0x159c2b087111046 0x95e38280610c96 0x97e03089bf07f1))))) (q (q (q (q (w 0x97c2af8a9d0e21 0x95c385832f04bf 0x4c405b80dd00c2 0x1c1409480ed0276) (w 0xf7a094c1b90e02 0x1c04385850d19a2 0xa5637d802d0372 0x142438288570e21)) (q (w 0xb414a85670e1a 0x1bec17381b90e02 0x3b412a8888852b 0x4a609486b1052a) (w 0x1c2c197825f0e09 0x18405b870104ae 0x6e4098813b01c2 0x23c409442578252))) (q (q (w 0x253212fc66f04ae 0x1c3414ac71508aa 0x13a427689ce852f 0xa662cd8365129a) (w 0x125c27688a30e21 0x62414b84eb09d2 0x6dc15783650b36 0x3d40fa870d034e)) (q (w 0x13ba14bc70b0a1a 0x129c2908853091a 0x269416b82490b6e 0x1bfc38481890446) (w 0x214c246835e8313 0x2d4c025829d891e 0x5a4108895312a2 0x7a437f87090312)))) (q (q (q (w 0xac14b870d052a 0x1c040c3817f003e 0xa6200fc70501ea 0x69c157870d0a12) (w 0x97c382801f03f2 0x4a412b80f5027a 0x7e33781b90e02 0x1c2c025c50d0351)) (q (w 0x626096801e8253 0x95e385850d02a5 0x95c388855f03b9 0x77212bc2e7005a) (w 0xb9c38082570ac2 0x1c042b6812883bb 0xc843ff41298372 0x8341a383530e1e))) (q (q (w 0x28c182840503f6 0x15b415c82bd057e 0x1c0428689a284af 0x15b4385870d092e) (w 0x69c38283ef1102 0x4a404e82570372 0x4bc03e80770d62 0x6240ee86fb005a)) (q (w 0x19bc00f80710c4e 0x6e409d8563144a 0x2742cb8704813b 0xe1a04ec3ef1102) (w 0x124a094c3650a12 0xd94094839b15de 0x1c0438687050796 0x259404e806100a2))))))) (q (q (q (q (q (q (w 0x1c12094c1b9003e 0x1434197870d069a 0x14438085670e16 0x6bc094418980c2) (w 0x2744b281890e22 0x4dc0dc801f005a 0xc241d08a90803f 0x1c3204ec02d090e)) (q (w 0x4e431383a10dae 0x10d444f870b0c96 0x1c1c0dc8701013a 0x54a04ec705003e) (w 0x1c32094c50d005a 0x1c1c3828451129a 0x3d40dc8701003e 0x27403080e10262))) (q (q (w 0xe84438415380fa 0x4d43258627113e 0x1c1c0a9866f0266 0x2744a08713003e) (w 0x10da0a9c1b90e02 0x4d43258627113e 0x7c383802d0266 0x171a0c4c1b90e02)) (q (w 0x90409888331642 0x19bc09486fb01da 0x15b438581530312 0x1c040ed809d00c2) (w 0x7c383802d0372 0x14b40b88966813b 0x189c387821703ee 0xe6c41983a1073e)))) (q (q (q (w 0x143400f870703b6 0x1c442b3870b065e 0x27444081b90e02 0x21d40e487068253) (w 0x27438885690abe 0x17da00fc129003e 0x25a04ec3a5074e 0x4ac0c283bf0c46)) (q (w 0x60c3a480c1012f 0x30dc4c881a88253 0x32ea0a9c3bf005a 0x5f409482d705b6) (w 0x6261df81a88253 0x15ac6888805186e 0x5f465d8251005a 0x6be0c281290306))) (q (q (w 0x1f143c383bf10ad 0x7760c180968373 0x1e1a120cd110311 0x1dd402887611682) (w 0x30dc2b881311122 0x7744bd87bd0482 0x1ed40d781cb005a 0x302094c129030a)) (q (w 0x25c09481830e92 0x22240a940978306 0x73c65d41298ade 0x25c12881f3167e) (w 0x9442b2829e82a7 0xabc4488d1a835f 0x15bc20987b502a6 0x1dd40d7828f0f8e))))) (q (q (q (q (w 0x643308c370ae2 0x30da0a9c56b0f8a 0xab430881f900fa 0x25c0a982770476) (w 0x304c3de41538252 0x184403e88ab0f6a 0x172409482250476 0x15c43ba87870796)) (q (w 0x9da0d7c56b0f8a 0x54c04b81af165a 0xac45a68610835f 0x1f22094c1290476) (w 0x1f440a88df101a 0xadc3e3812b0826 0x9e400c85650cc2 0x1dd40d7812904ee))) (q (q (w 0x1f143d38c370ae2 0x25e0a980970ad6 0x25c2b5856f0371 0x4ac4fa4097805a) (w 0x25c06d80df0c22 0x248401e86108253 0xc020a9c09703f2 0xb5c0f181af986e)) (q (w 0x254c52e85cb03f6 0xf415f87a70e92 0x54c0be81830c22 0x25c5498129057a) (w 0x1dc01681ae8253 0x7e40f9868d03f6 0x1d2415f812904de 0x9cc15a4129812e)))) (q (q (q (w 0x622094c0970252 0x30dc01681538ade 0x1d2409481bb155e 0x15ac3e28595012e) (w 0x110204bc5650f7a 0x11543404129878e 0xa0439541b98f86 0xb445481a883bb)) (q (w 0x28fc35441e3986e 0x41439342418e22 0x13d446642578f0e 0xcf4261425f82c6) (w 0xa5610a8ac284e7 0xc2214bc4131309 0xa9e3bb8299881a 0x299a154c28114a9))) (q (q (w 0xaa418142d1818e 0xbbe06383fa85b3 0x7217dc5ed0351 0xa0454442f585ea) (w 0xc660418240861b 0x4c2198c2dd1465 0x178c41643339806 0xcfe1088998867b)) (q (w 0x2a721a2c7df0351 0x117c0334347865e 0xd3646d830880cf 0x1bd43728baf0dcd) (w 0xd5617581a8869f 0x316c64582eb0dbd 0xd76016835486b7 0x1e521afc0791175)))))) (q (q (q (q (q (w 0xd6c236436d99c6 0xdbe37282470dd2 0xdee43b8be10f29 0xc221bfcb430cd9) (w 0x11b43c3435b86b6 0xe1e1e58482870b 0x1b7407a810b06fd 0x1b9c2b886e505ce)) (q (w 0x11c3ec8a7286ff 0x34452c86e50c92 0x8ec1008131103a 0x170c1bf82b9056e) (w 0x1b8c37a82e70dba 0xdbc05b893c871b 0xe3e2b2801686df 0x344098807f0ade))) (q (q (w 0x15c41b7439d8b86 0xb7424086f5073a 0xdfc37382e70dba 0xdbe37a86e3071a) (w 0x3d41ca836117c9 0x8043578aeb0dca 0x1bd408981110dce 0x1b842e1855d10c6)) (q (w 0xdfe17386dd0dda 0x1b9437b8413069d 0x4c440e80b70aca 0xadc1a7c23b0402) (w 0xb9c36e813b0c92 0xd3c36e438d86fe 0xcb454e434f85ce 0x296402383930dce)))) (q (q (q (w 0x1b9437a8131016e 0x80452c80a48727 0x15c415e83931106 0xe3416b82dd069e) (w 0x1574324886306fe 0x170c1b786e90276 0x1b7437086ed0dc6 0x1b921a7c56b05ce)) (q (w 0x11542e48571121a 0x19b42b586f50df2 0x1b6c07a86e70216 0xdbe00e82e70dba) (w 0x1b94373889b1235 0x1b6c57286db01c6 0x1bdc2b7809286ff 0x27345258c8b0aca))) (q (q (w 0x804245823b031a 0xdfc4e9813100fe 0x1b8417386dd0b86 0x2b84100418d8db6) (w 0x3444e9813100fe 0xd3c1b7818d0266 0x1b7436d86e30dc2 0xbac174801d05ce)) (q (w 0xba400f801c831b 0x15c45e84201831a 0x66c5f7434f8106 0x24740db82b10446) (w 0x22440c18bc503ee 0x66e0418af717be 0x66e0cd856f069d 0x10e21a7c9530565))))) (q (q (q (q (w 0x2bc419281510aca 0x2e5c57a89e906d6 0x2bdc2b881110336 0x66e041813b1122) (w 0xdbe09b88f11121 0x5cc2f483cb17a9 0x15bc1b7871d0ae2 0xb9c0cd856b0e52)) (q (w 0x224407a80830b92 0x22ac2b888a48337 0x114021896b0fb6 0x20c448819b0006) (w 0xdbe43f85e88337 0x38c0418af714d5 0x6ec491419b8336 0x66c100437f8226))) (q (q (w 0xaf20cdc18d003a 0x44c0dd835f04de 0x20c57b820117be 0x2ff21afc18d003a) (w 0x25aa1c6c08315ee 0x5cc672838d17ee 0x38c068835f0e3e 0x7410082e7016e)) (q (w 0x4621afc19b031a 0x23c4049438d8006 0x4cc2b785650e56 0xe4e44885c305ce) (w 0x41c57a81831239 0x2bdc1c9814b0212 0xb9c38f80831122 0x641588bee8727)))) (q (q (q (w 0x2bd40a58183178a 0xe4c44481110216 0x2bdc100835f1122 0x66c0c6801d0106) (w 0x10c45581188337 0xfc04681f68087 0x2f7c1b788ab030a 0x20c57b80df01c6)) (q (w 0x287c04689ae81c7 0x26f42b88ce48233 0x28e459786710e3a 0x84a1afc2e70306) (w 0x170c1738b2f0aca 0x944508834c86df 0x15945bd829f04a6 0x1e5a129c5c317de))) (q (q (w 0x94c3b5877d17ca 0x3d408b856b0562 0xd7c1b7800503f2 0xd04041889106c2) (w 0x2b3c2b7889106de 0x83c0468217128e 0x4d409c813d18c6 0x38c44880830232)) (q (w 0xd7c0fb408d95ee 0x4f409c8135011a 0x20c0cd80e31122 0x236100818d003a) (w 0x237c3b38adf0545 0x194c24b87650826 0x6440a875d0aca 0x1d8c5f7856f04f2))))))))) (q (q (q (q (q (q (q (q (w 0x7e42b581a70562 0x17240888af50306 0x1d4c3ad872f0b9a 0xb9c38c875f0ae2) (w 0x23400e818d0402 0x124a071c01d0262 0xc845388529078a 0x29456f8117864a)) (q (w 0x1d8c24b85cd0b92 0x7ac0d3875f0ad6 0x4dc4e6829d0032 0x15943b2809310be) (w 0x15c41a581db0b86 0x6840cf872f00fa 0x2cdc0e589090fea 0x15bc3ae875b04d2))) (q (q (w 0x44411d818d1302 0x804173808d0e32 0x38c03e86b7003a 0x22240c6801d011a) (w 0x23438c818d003a 0xdfc35b40e385ce 0x1c6407180df01b6 0x740c68201011a)) (q (w 0x48461b408d85ce 0x38e0d4808d811a 0x46618783110731 0x6363b188570ea9) (w 0x1620cdc3b3050d 0x1034243405989aa 0x83e1cd8c408403 0x9b2129c1691689)))) (q (q (q (w 0x16f4497426d8a6a 0x94c27d43258b92 0xb6c2ff434d95c6 0xdbe2de8bbe86bf) (w 0xdfe2e485bd096d 0xfda1c9c4d30a59 0x209a1cec77319ee 0x31ec3be439f881a)) (q (w 0x36608980d8874b 0x264a1d5ca7d1119 0xd6401b42ed85da 0xef60048a60806f) (w 0x24a1e0c5031549 0x177c06240938bba 0xf0e2b28b52818b 0x256a1e2c28709f9))) (q (q (w 0x2d541a443cf850e 0xf5e3008b6e8693 0x2321ecc9d9048d 0x5bc2e543dd9386) (w 0x53e0a781b482df 0x10a0dac5630495 0xd3427c4043807a 0xd3650d808c8497)) (q (w 0x2b721f1c08317a1 0xbac64343e58226 0x9610a802487db 0xe0a1f8c5e50a31) (w 0x142407543838b7e 0x6286800081d7 0x26c21fec5df0351 0xb41804117822e))))) (q (q (q (q (w 0xef600783bc87ff 0x10a049c5750125 0xc6c10540438006 0xc6e03b83e48417) (w 0x56a101c2930405 0x197c1e388e70a82 0xfbc65385bd073a 0x75448242938f82)) (q (w 0xe760408c4683ab 0x329a1f2c0cf1699 0x163c3e744038abe 0x2b9c30f441d8f82) (w 0x16f415b82bf12ca 0x1eca211c6230b92 0x1e0a213cca70ace 0xcbc213859b0ace))) (q (q (w 0xfe41968ad318fa 0x44c2af8ccd0826 0x188c4b280bd194e 0x10a62cd866a884f) (w 0x187a216c2fd0569 0x10b2211c423084e 0x188c4b285c90b7a 0xa0c14944278c3e)) (q (w 0x6fc0e68b51199a 0x166c3a38427055e 0x2f421185f5194e 0x44c30f862312ca) (w 0xf1c4b7815a8527 0x3334209828307ee 0xabc0df81cd16a2 0x108c1f78ca70b7a)))) (q (q (q (w 0x187c3118965017a 0xa4c39b85f50226 0x25942e485bd085a 0xada141c61f0c46) (w 0x187c4b2828305fa 0xa0e31185c90b7a 0x16f415b82bf096d 0x333431189650b92)) (q (w 0x2212149cca70abe 0x31e217ec1110852 0x16da1e3c5bd0b36 0x17d4653815b0356) (w 0xe9420682810366 0xabc17e80090276 0x259414183ef0526 0x6ec2af8ccd0c46))) (q (q (w 0x166c58e41ab994e 0xb5c03e89550c42 0xad408982fd05b6 0x6ae0d585f5057a) (w 0x180a0d9c55f07d9 0x17d4198840d078e 0x1724123862312ca 0x333414181ab0272)) (q (w 0xa4c09d83a48527 0x17d46538b510506 0x71e0d581c7039a 0x33340e382bf06fd) (w 0x188c4b28ca70abe 0xa4e2cd87b2838f 0x188c65385bd0365 0xad415f85c9048e)))))) (q (q (q (q (q (w 0xa0c0d581c70272 0x56c18a853e8357 0x6ae0d5880682b7 0x6ce39b859b0e8d) (w 0x33320e3c6730e25 0xa0434742838806 0xf1e10684f0862b 0x24b217bc2f70d49)) (q (w 0x2874340842385ba 0x188c4b288070bea 0x109e2cd81ab05ee 0x1dfc35e82cb0465) (w 0x329c29882a10502 0xa044ab85bd0b92 0x12744e24233818e 0x6440ff8247035a))) (q (q (w 0x201c2fa85c90b7a 0x25940d582830502 0x109c39b87810c46 0x16f416782fe835b) (w 0x6b411941ff8b92 0x3d407b81ff064a 0xa04403811b0ce6 0xbdc141862312ca)) (q (w 0x19e207bc4270356 0x201c2fa80f70846 0x188c4b281ab05ee 0x166c33c40f7884e) (w 0x15a4030411b8d02 0x3de653862301ee 0x1da20d5c0fd0cf5 0x2ce059838919e2)))) (q (q (q (w 0x16a20d6c24f1331 0x3d458b41ff85ba 0x1d5408287188467 0x2a042d9424f8d2e) (w 0xb2e18a86aa8507 0x1cb20eec1dd0df5 0xb3e459867105a6 0xcfa17fc1871239)) (q (w 0x14343dc4315842a 0x15a465343258eca 0x1e042cd87a2867f 0x5e414988fa8713) (w 0x329c07b823d12ca 0xecc01f4179900e 0x1c2c06386a2807f 0x1bec2cc8710847b))) (q (q (w 0xf842fe887c8527 0xe4e10a839287c3 0x53a211c4031991 0x30c41528035038a) (w 0x23b40208958806b 0x69c5454041866a 0xa960c381f8838b 0xd7200ec01d0095)) (q (w 0x15b4030404b8a1e 0x1ac280879e884f 0x229c22f845b10a6 0x1974283865e8853) (w 0x22445d18d0a885b 0x2eec222814701fa 0x343c6868af1048e 0xd4c53b85b11602))))) (q (q (q (q (w 0xecc14388530672 0x116c231844903ca 0xd8418785c50b9a 0x1112074c3bf01d2) (w 0x343c68681e581f6 0x3a4216813b07a2 0xd842e284630892 0x7960f286a281d3)) (q (w 0x1a0c3c38ad70d4d 0x1442e684630673 0x1f7c07487db0106 0x1c2a217c4290fa6) (w 0x1084457856b0ce6 0x19fc3b886a301f6 0x20c21785010f06 0x1f7c21487db066a))) (q (q (w 0x171423184490fa6 0x2b5c1e8442181d2 0x343c6868247128e 0xecc1ca80511602) (w 0x108407485cd08c6 0x79433f40e98522 0x28aa0f2c5c50f06 0x3a422f82910766)) (q (w 0x79428083388843 0x2b3c2e684630892 0x1441c883610fbe 0x3a421483af072e) (w 0x10ea074c4210fa6 0x13fc39241e58006 0x3f422243398e4e 0x10a619789d08843)))) (q (q (q (w 0x59c0b582870445 0xa1e16286748447 0x28ba217c5090c41 0x10d618f83210ab6) (w 0xb459283550fb9 0x10d40e98067194e 0xc7416d85b909ea 0x5a414185650ab6)) (q (w 0xc762b783be80cf 0xb6c2dc84f500ce 0xe04046802e80cf 0x19e033856f01d2) (w 0xd5616d816919c1 0x1bda0c6c08d0319 0x1bbc37886e50852 0x96c01782eb15f6))) (q (q (w 0xbac42b44298ae2 0x10a43e287870de6 0x159413881f3031a 0x73415a8207005a) (w 0xb6c033835503a6 0x15942ac40678ade 0x19e2b582db00ce 0x636653823901ed)) (q (w 0x1c1a032c46500c9 0xac0f241cd99aa 0x74e04181f9158a 0x45a0f2c9af13a5) (w 0x7ac0d0845b12ba 0xaf414f80a5034e 0x33fc46f87bb093a 0x15c42e685c90aea))))))) (q (q (q (q (q (q (w 0x9e411d81370276 0x15ac3db81311302 0x4443d9808d06ca 0x2d6c17586ef186e) (w 0x1eea052c2e70e46 0xa2c61380670c82 0xf2c05287b9051e 0x19fc2b88771011a)) (q (w 0x15ac3db8981026e 0xbac3778c370f66 0x1e0c173872316b6 0xbac37788890c12) (w 0x29661b82e70e46 0x1e0c45782330f65 0x29403e856b0262 0x15c43b8808d0b92))) (q (q (w 0x2d6c61b82eb0dde 0x8ce2068312814b 0x6b2138c40d10e1 0x2340c441ad90de) (w 0xe042b58ca7005a 0xdac1cc41898ade 0x1ee410087908517 0x23401942018ee2)) (q (w 0xe042b58ca7005a 0xe0404682470ade 0xa3e43689e48067 0x1f043c98cbf0531) (w 0x12401682010a0e 0x1afc147839b0766 0xcc0c480810ade 0xe04046856b194e)))) (q (q (q (w 0x329c0468049044e 0x8062b783810ad6 0xb5c61385070c41 0x234253804907ae) (w 0x2c6a147c0090702 0x80414782230416 0x1afc2b7856b194e 0x7dc10a8bc5036e)) (q (w 0x62401980810306 0x188c0a941898aca 0x23401981831596 0x624037802d0702) (w 0x86010890e8067 0x1ff2037c8ed06cd 0x1ec08041538006 0x14441ae41018006))) (q (q (w 0x80628486748313 0x1862111c4c71381 0x1a02147c0db01be 0xc4e474829f89fe) (w 0x2e8c18d81bb1551 0x10a666c879086ab 0x1faa21ac2eb15c9 0x30dc2b78439803e)) (q (w 0xda45b1443d85d2 0x110e09b8135111e 0x170c09b835b1915 0x4dc374435b8266) (w 0xda438f446585d6 0x170c09a8629026e 0xda661b82e7011a 0x2fd223ac0df0261))))) (q (q (q (q (w 0x2dc2b28b7b002e 0x4dc4bd8133110e 0x42c2e180030376 0xd1c307447f8ae2) (w 0x1f42e1838e868f 0x10f41b4810b0262 0x15945bd438f986e 0xe3c3b5879717ba)) (q (w 0x2341c0856b026e 0xe3e61b81330ae2 0x37c445856b068d 0x2341c780b701b6) (w 0x30dc21e836908fe 0xda6227840e868f 0x30dc04685c30885 0x170c1b48790871f))) (q (q (w 0x197409b843d0ee2 0xe3c2b883470266 0x4c21a3c43d186e 0x2321b4c5cd0716) (w 0xcbc1b4438b8c82 0xda661b808d06ca 0x19ac30783cb0715 0x37c06d888b0ad6)) (q (w 0x9bc0f8438b986e 0x6ec08980c1057a 0x30dc06f800f00ee 0x7c41c5828e83e3) (w 0x7c61a385a1186e 0x20c430783870cd5 0x9be112823b0c12 0x242413b81ef0261)))) (q (q (q (w 0x15ac13782bd139a 0x186a137cc370ae2 0x15ac3078c050aca 0xd1c21e826f0222) (w 0xb4c0f885a1186e 0x9e420081f684df 0x1f40c185c304ee 0xac40fc428f986e)) (q (w 0x1f40c182d3051e 0x4c461b81f104de 0x7c461b826f00fa 0x19dc1b4868084df) (w 0x1a02147c67f0ae2 0x3d42b5868515fe 0x22241378677051e 0x2342c8857103e2))) (q (q (w 0x7c1a3843d186e 0x29320f8c2e9186e 0x20242b587290a86 0x2192137c2e703e2) (w 0x9bc2d3428f8276 0xb9c64d85c30b22 0xd1c2d081f1059e 0x19b46028c0a83e3)) (q (w 0x16842b586f5117a 0x9be0f882eb00aa 0xd1e175843500a9 0xda61758c0900a9) (w 0x7c461b844f08c9 0xda41f7835b04de 0x7c661b81f104de 0x3fa137c0c7084d)))))) (q (q (q (q (q (w 0xb9c093812300ae 0xda603d861a86b7 0x6a2109c2130f31 0x444307438783e2) (w 0x1efc27f802e8717 0x1edc6208776871f 0xba4388856f0ae2 0x1c43b18c11071e)) (q (w 0x1f321c7c0510106 0x302200c78903e2 0xba438884750e96 0x9dc1c788148183) (w 0x1c440dd817d155e 0x30dc17582e90dea 0x72c200849d0fea 0x1d2c3d582b7057a))) (q (q (w 0x183a1c7c2e70e52 0x198a207c07d00ee 0x2dc06887cb07ba 0x1edc20781310aca) (w 0x15c411d87770ade 0xbac17486f50e22 0xe3c1738729186e 0x183c2078a44871f)) (q (w 0xba408986f50e22 0x27c1588c3705d6 0xe3c04fc2e70e52 0x1f34406881487bb) (w 0x103c0f8818317de 0x1bd438887890c1e 0xbac17481130222 0xb9c39487ab186e)))) (q (q (q (w 0xe3e1ee838f0a26 0x9dc0d0820f0a59 0x4c410a817d00a2 0xc6c16d8aaf0bfe) (w 0x100424e82b7057a 0x1d2c3d5856f0f6e 0x1c442b88777011a 0xe3c3e28c3705d2)) (q (w 0xbac37a82e70e52 0xa8c1b2895c82fb 0x7e440a87bf034e 0x7c40c18bef0f9a) (w 0x4443c4840f0c1e 0x1bd4388817d0226 0x17243d582eb05d2 0xb9c394808d0b9a))) (q (q (w 0x27e04f817d986e 0xc5406082ad03e9 0x1eac11d8235081e 0x5f461b82e70e52) (w 0x27e1c787c5013e 0x27e04f82e90e21 0x27e04f82eb0de9 0x27c0d440c18092)) (q (w 0x83e04f802e82fb 0x1efa1c7c3430c1d 0x1bd404f8ca7043a 0x15bc388421d805a) (w 0x1ca2200c0c707bb 0x1494142442793d6 0x1f345768330886b 0x34145698a290686))))) (q (q (q (q (w 0xcc610e874b0bda 0x10dc3e28acb0c79 0xb410e876308e2 0x10f44fb8020887b) (w 0x3840138777171a 0xb4240821d00fa 0x2b2c0a540e19412 0x1f3424e85fe887b)) (q (w 0x6040a5885b189e 0x13fc34287c5087a 0x2bb43df83311a0a 0x3743bb8b8d0e96) (w 0x87404184811412 0x6a4070860f0222 0x52e653802d013e 0x1e2431e84511475))) (q (q (w 0x52c3b18309086e 0x183c06e8777171a 0xb42408a0901c2 0x1d2c3d5835481c3) (w 0x38410e81130006 0x22ac2b680e681c3 0x6a4073c21d1a0a 0xc016809f00f6)) (q (w 0x329c10e81bb0016 0xb404f82fb01c2 0x2bb453f40e1994e 0x17b4682821f0c1e) (w 0xb410e874b02fa 0x334460414b994e 0x1f2c4ff866310b6 0xb542b087cd0d0a)))) (q (q (q (w 0x1d2c576809f093a 0xafc070860f0132 0x60410a822e819b 0x3342ff417d899e) (w 0x5f45d1821d036e 0x17b468284ff0f8a 0x8740a587bf093e 0x38430780990e96)) (q (w 0x329c016809f0352 0x130c29287c4819b 0x17b468284ff0042 0x9c01487bf093e) (w 0x6a4013c21d16d6 0x329c016809f019a 0x15b409d80e4819b 0x341403d80e71156))) (q (q (w 0x2c06687970bda 0x329c060821d0376 0x1c4425b87ca8183 0x83c682856f0ac2) (w 0x2645d182bf005a 0x27c3a580c10c1e 0x329c0248027043a 0x5f43e24099813e)) (q (w 0x1efc2f685ff09fe 0x30610e81b7093e 0x1f140be82110bfd 0x127c3df85ed09fe) (w 0x3f43c440cd843a 0x39e09286a881c3 0x39a0a5c2d706bd 0x87404f80510106)))))))) (q (q (q (q (q (w 0x27c168812281cf 0x198c05e8776845f 0x1aa413181330ada 0x614388822f0552) (w 0x341407381f702e2 0x22e410e809f0bda 0x15bc16c871081cf 0x280407381fb1a0a)) (q (w 0x16ea073c2a1013e 0x39c1ef42a988ce 0x341216ccca7005a 0x11c21d40c18182) (w 0x14412042fb8732 0x90610e81f510f6 0xe5a184c4cb16f1 0xc62198c1f71782))) (q (q (w 0x1c4218cc21d00a2 0x341404188ab141a 0x83c016821d0bda 0x4cc1aac66303f6) (w 0xb640d381990d0a 0x4441c7843a8333 0x17b468280831122 0x83c10e80991112)) (q (w 0x4cc2b780e486bf 0x22442b680fd0d0a 0xd7c394819901ea 0x83c68285ed043a) (w 0x2244013860f0f12 0x1ca40cc80f50bda 0x9e107821d06be 0x2c064881f06a9)))) (q (q (q (w 0x8742f68891004e 0x1ca40cc80f5041e 0xb4506402786be 0x22421aac1fb0333) (w 0x87404c8b9f0716 0xe3e198852c86bf 0xb6407a8bfb1221 0x614388835f0e52)) (q (w 0x7dc0b88d0514f2 0x27c43d8083034e 0x198c013820f043a 0x17b21afc20f0bda) (w 0x87410780991122 0xac21d85ec87bf 0x444207860f03ee 0x83c10e8b9f07be))) (q (q (w 0x69c07343df804e 0xb410e85ed10f6 0x1ca4013820f0b8a 0xf7c39480e107be) (w 0x9e1af81330d0a 0x69c3948a1305b1 0x1f2c22782a681c3 0x1f3418487890ada)) (q (w 0x3840608237093a 0x1f1401386a9005a 0x29e430787bf09fe 0x87410785ed1a0a) (w 0xb44532898a8183 0xe643888777065a 0x1ec02381850ada 0x1aa410e80c1171e))))) (q (q (q (q (w 0x83c68285ed004e 0x61412089068183 0x341428380c103e6 0x83c10e87bf0bda) (w 0x386682820e8183 0x1aa42b7822f0e21 0x38406080f5004e 0x39e19b81d08183)) (q (w 0x52c16a8cad133d 0x83c68280cd02ca 0x10d4470414b8182 0xadc11b860f0686) (w 0x2aac0f581e90296 0x15b44f7877714ca 0x3342f6821d0ade 0x13fc3e280c11a0a))) (q (q (w 0x48c07a820f0f7e 0x27c2b687770802 0x83c68280270d52 0x9c3548401084e) (w 0x3414533820f1a0a 0x12bc4834027841e 0x52e0168cee8183 0x1e5c41e81410d09)) (q (w 0xcc20e8c663004e 0x62c1d9856f0632 0x9c3cb821d0182 0x8bc2f6820e845f) (w 0x8bc50787c4845f 0xb43df8ca7013e 0x22241c58130845f 0x1ca204cc21d0132)))) (q (q (q (w 0xecc5868099131a 0x13fc2f687c50106 0x8bc0fd87bf043a 0x1e5c09b8685005a) (w 0x329c04f81a9004e 0x2c6c60c4099805a 0x106c2448051072a 0xafc16987cd0406)) (q (w 0x1f141d9874b0f56 0x9c3cb87bf09fe 0x8bc06684010bda 0x1a1404c86a90182) (w 0x7ec04f81470602 0x1f1410b8099005a 0x8743df820f09fe 0x2834331409f845e))) (q (w 0x9c3cb809f0282 0x9e117802d03f6 0x9c3948a0d03a1 0x8bc200802d03f6) (w 0xf7404c86a90182 0x2781c2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943588250980033960444703679491620898),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1139547611097399374),(11,74961887142624318423302241),(12,12416393279),(13,98531217830747915955060808),(14,5829747655121643888670),(15,100067303481398),(16,114363102060679),(17,8486322025807343861928),(18,72846304045474638944657577),(19,1982578),(22,129),(23,16241246270),(25,963884132261617799),(26,20272877118744098060168285864786772008),(27,15638061257),(28,8892204445222357557421),(31,1085491219147350155),(32,596756015640326154993389813899),(33,7896138809287613046923),(36,8188182590),(37,8188125231),(39,68727060914238),(42,12215238702),(44,4888637664059896185937870126973097),(45,648576623611994127),(48,14362787926),(50,1139544310683238557),(51,1139534413333717165),(53,1080980472493310064),(54,4612231017210057261081),(55,614091105752709608941301579970),(57,14026547292),(66,107212048482320),(67,932332544376094855),(68,9298275992726473170974),(69,8264979100320919961656),(70,639039),(71,4161241144),(73,1035928528602734689),(75,1080966727188471920),(78,117269494288329120636485649),(82,1035951619420504127),(86,68915745429563624255717533),(89,8486466104705159913486),(90,463044889506092206454371106879),(95,117570471175457090184601610),(98,66524614565905),(101,968387730009702535),(106,76171477306276163790143656),(107,7932973744041330139274),(108,842260551895662620),(113,70376932360270),(114,963870386017198219),(115,1085494517682487497),(116,1139537164663234671),(117,38690238395621754188316703),(118,6899902026121131114550),(119,123152752238688),(123,1458299),(124,1085497266461343889),(127,117570471193471488694116358),(128,8486434621845811880075),(139,344406966300786559325241626195153539817615),(140,13893132430),(141,10469990428),(145,34086941048854),(146,34086941048846),(147,34086941016078),(148,950326597759230026),(149,8855279415932480438384),(164,66524614721591),(165,4026982425),(166,73147612856879250577539098),(167,262473513392659557448776220682),(168,1085491220020134095),(169,932347389729431687),(170,1026919682631073959),(171,873792345753075846),(172,873796743799586950),(173,9150684072474041794738),(174,9003105606939358675099),(175,873793445264703622),(176,873797843311214726),(183,8412526041763293757582),(185,14362820694),(186,78619242389530),(188,126452091969575),(189,8597119600884155211944),(190,8892371099300633370793),(196,8187928623),(197,1085495068646301872),(198,12550840443),(199,1035927981128999046),(204,3691380761),(205,132506520920271),(210,11879260215),(212,70376932360254),(213,8264843959346414444571),(214,1139531664017686696),(215,86870009020464),(216,576529479163011134),(217,1597563),(218,1085486821638013135),(220,1134992875118633051),(222,8486466158038588162219),(223,95669055742090),(224,102266125508746),(225,12483256435),(226,770174366729855055),(227,9150404781668655423514),(228,6510280784),(230,8264961087021922312218),(233,8486434619096563007647),(234,138554371571901),(235,932341339932188702),(236,12684582968),(238,1116994974383554617),(240,1139540463197847709),(241,131951999533086),(242,936862532618076299),(243,1116992773347065904),(248,8389353535),(254,9335174030106943537182),(255,76473524082046261934661766),(256,927827292595249180),(258,576514084724932637),(259,16107815023),(261,626472622171585122908306514120),(265,614090803521236674937680298104),(269,7896026205551488917518),(271,1040445325121503367),(272,995409880751382726),(273,4464621029226963460151),(275,126458199400534),(276,626470506182456906985476997296),(277,69521389052606440527167682),(280,596756016009297069663049056450),(281,114907086069847),(286,8486322015906839584791),(287,1099011912359174291),(289,1089971177462849682),(290,68723637968952),(291,11677450286),(292,1139540460647653546),(293,8929305125891811532982),(295,927843788423544859),(297,9335142475223409205418),(298,56523997470041351514079371),(299,1080966172666748955),(303,9335169526511208628397),(308,842274847426166938),(310,596756016009261034817843495081),(311,1040431573171953687),(312,66526963753040),(313,8560329705973458714759),(321,139104597278893),(322,127558852591782),(323,927827290380279867),(325,932357286340444298),(327,74961702814812763639717946),(328,15436726383),(329,1089973376619864118),(330,1085494515534741673),(331,544983388365709337),(332,576527279267217495),(333,14429921343),(334,626467785988668796628127727752),(335,85769491177500),(337,139104060121269),(338,1040427732599685255),(340,626471413061289044948746207389),(341,549471593488007194),(356,4612231017210325721117),(357,1116992773749678110),(358,15089999657227509891106),(359,138550948626493),(374,47830836396057),(375,391858252256043039),(376,50031738740750),(377,66528037232687),(378,10603716663),(379,10604208158),(381,113812742430862),(382,6899798441129537486971),(383,8523233527801301778567),(390,5866753749205015011385),(393,5755947164180303822876),(394,8892357563211104788655),(395,76473708765688919074701484),(397,8412557569709665673355),(398,16107626607),(402,1117019165250486383),(409,6936818032266620067982),(412,131953878491194),(413,409860005374976025),(414,62126433755153),(415,1761403),(418,8855473078960982540350),(419,11677876287),(420,8486466158589753508040),(421,1035945575865442438),(422,481935193411149850),(423,56523849896099208473297038),(424,4243233072696968011855),(426,11878719513),(427,517946396431818774),(429,117570471193471488694075409),(430,8188182575),(435,9150670554527931424966),(436,74961038556363733322481784),(437,13691871370),(438,8855446079355061403737),(439,67623992025105),(442,111611974123661),(444,517946396431851546),(445,1080987069696835665),(447,67628085772343),(449,36876333112330300846366746),(450,72539792432471194164977686),(451,576529479968342107),(452,1876091),(454,1035945575932190859),(455,72845455409661261185933454),(457,1121528812326477993),(462,932341891634372743),(463,544999333096513592),(466,15033393248),(469,9334903783343110029358),(477,1085497266528034875),(478,126456924618863),(479,16108011631),(480,508950193299922958),(481,1121499673859096746),(482,1135039612819579088),(483,62126568177681),(484,963870386419859479),(486,8412728726838417309849),(487,9150670557827942711496),(488,126454441304094),(489,13825335386),(490,136355079839911),(491,9335115465721481019580),(492,9150548926543679635502),(493,1094478076094660755),(496,72846340947973834647601346),(497,69521130766646066038259846),(498,788217356300263559),(502,9150404794865546657839),(504,4501514514075243495480),(505,7637794320262058107023),(506,48384350765126),(507,48384350765078),(508,48384350666774),(509,47834259308566),(510,67078330368062),(511,4161241136),(513,2039931),(517,932332544376094865),(525,9335169527061703041229),(526,138555109105784),(528,4501419935183594283037),(529,12483256440),(532,8486511163792654278743),(533,9187505488733100589209),(534,126454038650904),(535,810742502201876559),(540,100066228953142),(541,113812742193290),(544,549489738181656650),(546,549489738181591066),(547,549489187821797402),(558,8412728729037172129949),(563,9335079443521531822237),(565,123159127646304),(566,4243188036150737166358),(567,74962255829776474208657425),(569,67077592064031),(570,824246153319137415),(571,70376126898235),(572,123160135016604),(573,517946396499173398),(574,8892393607397393285175),(580,2080555022),(588,576523981403512891),(590,1139513522210095258),(591,1982691),(594,1134993977985441822),(595,15906513073),(600,517946946456313882),(602,1135020366264647741),(622,1117020816129196200),(623,1117024664621220008),(650,309521584070648515997811310680),(651,70375925309487),(653,4612235524110098858013),(654,968361341193633816),(667,4280162600086766542898),(669,752164363649351735),(683,1135043461982863577),(684,9335169527061702738093),(699,1135039612752101545),(713,138554706968699),(718,8120623152),(724,73449401725068867697614982),(736,58639802126322834567553158),(739,70375254491216),(743,7158178969948368552070),(744,58639802121816484214194232),(747,837770144125821017),(752,9150670557827942441133),(755,14351864145614343323654),(756,8486466158039661658246),(757,963869287847886934),(759,14315123789751604543522),(760,517964540790104138),(761,1139544862318362829),(762,2064507),(763,14315123807345938333762),(764,3187015),(765,12215107647),(766,1026942225639678146),(770,9187505493132019597506),(772,1035908187906162790),(773,1116963084386025534),(774,1089975025887764626),(776,1080944184179867760),(779,576521232624345150),(781,1116972981198831736),(783,10201554968),(784,98967590600810),(785,1499259),(786,1085468127255675049),(794,67706302975003145121497238),(810,69518990575008656518930523),(821,80273610948714),(825,47832447049754),(830,136347495817295),(837,1884387),(856,819735405792378934),(857,96218408665137),(859,927821796849270862),(860,626456299680560257235109888134),(861,806178421851078678),(863,1085481323139809415),(864,98414411309094),(865,136354944974934),(866,414381198463688735),(868,68725987041368),(870,36573806509518714615291935),(874,563016481593065532),(876,1135006073687965820),(885,4243161012903637934105),(909,9150593984536695742522),(912,1008908581582118970),(927,136347495817319),(940,136346555850807),(1000,42041866001036290677757897717763932354),(1001,131956832059503),(1007,131956831797359),(1008,70372502659089),(1009,9150621011629736509529),(1010,3579078225698459410463),(1011,136353267253359),(1012,14564319433),(1014,846779546028318867),(1015,68727195156542),(1016,9150427321111833264248),(1017,66524144877606),(1018,1026919682631098536),(1024,1080949679992873053),(1025,1080949679992578107),(1027,1523835),(1032,517963990832963654),(1033,138552290541679),(1034,68915671633582329186009230),(1036,7637848342013284106256),(1037,8965991420966902775942),(1040,562999986703556637),(1041,4464630029828476837910),(1043,544999333096521784),(1044,626467483757213892971505246412),(1045,1085497268139466959),(1047,1139513522008596634),(1048,963850593868234838),(1050,76168193357941247314985006),(1051,53332421574685),(1052,846779546028187787),(1055,136355750281302),(1056,16912957563),(1060,80273610948698),(1061,563017031751680062),(1062,1134987379708313724),(1063,1008886590141939808),(1065,9335079445721964413122),(1067,576523981604741182),(1068,131953073455153),(1069,68725987016733),(1072,837765749099683982),(1076,576523981403512894),(1077,8744306190573187645514),(1078,76171477306276165937881288),(1079,16980418780),(1080,66526963761232),(1082,9150593984536427307062),(1084,1117015865104793657),(1085,932341891634380959),(1090,842260551895662682),(1091,788217356300238987),(1092,842269348257251467),(1093,824246153117778006),(1096,932341340804694166),(1100,9335137992517120303182),(1106,1035945575462789254),(1108,131951999442974),(1109,1040432130981970062),(1110,1035941174596984862),(1112,113260301770782),(1119,138548934950973),(1121,576529479162880062),(1122,927840490828922958),(1123,1008892084880662555),(1124,842269899086766219),(1127,16107036775),(1129,16107552879),(1130,83568655515672),(1131,123152752181295),(1132,123156980162656),(1133,138553498763357),(1134,50031738740758),(1136,1040445877024571527),(1138,70372704059421),(1141,25840603807761),(1142,8892357580805304344770),(1143,9298244482376448442537),(1144,102265051635847),(1146,118761685803158),(1147,355818457503285265),(1150,8929066404872709161106),(1151,563016481593057309),(1153,131949046661206),(1154,138554371571884),(1156,102816753819802),(1158,4501523518525920698394),(1161,8486020236247892090902),(1162,563003285842771994),(1163,14361845782),(1165,680106771759169623),(1166,837765749099577482),(1167,97315369500732),(1169,842273747041992855),(1172,136349642858551),(1176,96216797241383),(1179,517946396499173414),(1180,7637740263871517638790),(1181,1085497268072218825),(1185,136352528539703),(1187,936862535503962271),(1188,1008923428546789520),(1189,544965794837291033),(1193,103915594293390),(1194,96218677321870),(1196,1085485721589465289),(1199,8412728726839155589314),(1200,8892357587952331268290),(1201,136351858401432),(1202,12214820918),(1204,576527829694210110),(1206,1085491219147604166),(1209,3948017612972643049501),(1212,74962293182696662591201481),(1213,1094477526070542490),(1216,6899911046515867771027),(1218,396364600662482969),(1220,109407313256470),(1222,70372703993885),(1224,16107135088),(1225,391847254522282009),(1226,562982392370028570),(1228,1026919683100868776),(1231,6510313560),(1234,134702725243050),(1239,114363102093451),(1240,9335169527061367455956),(1244,8597218666330316988586),(1245,6862891406993763065878),(1246,436899197540098077),(1247,9150548930945954291766),(1250,68915671611059932532818076),(1254,9298001285247925452954),(1258,9150287688078343987231),(1264,113261912383542),(1265,4612235507613666000927),(1266,114363102478471),(1267,4722911482202070376473),(1271,8929066404873044705419),(1272,4243215057748501389391),(1273,130307229155533),(1276,1139543210836074669),(1278,1121528813870252205),(1282,1139544312227045589),(1285,66524614721561),(1290,842270998531358858),(1291,8389091376),(1292,8744526873552199966818),(1294,409875398537764893),(1296,391843957598208031),(1297,576519582283063358),(1298,136351656902713),(1301,114363102494918),(1304,133049497796670),(1308,463042471359269038271310643263),(1311,47832447049742),(1312,932341891634348167),(1325,1139544860908806301),(1326,7158129430352400441490),(1327,37783433413509929778208818),(1328,1035908187906162799),(1332,4722884455656772460606),(1335,131953073193023),(1337,576514084456497177),(1338,106994436563929452900040754),(1339,132506990485703),(1340,1040445325188653191),(1345,1117024664621293736),(1346,76472823227382396752470203),(1347,1139544862318100653),(1349,481939042305957930),(1350,8486515703133926711498),(1351,76473561164708136510693570),(1355,6457126115808912064572),(1356,119309226336310),(1357,409875398806396959),(1359,968388282987151561),(1360,1135039612819472587),(1361,1094477525197996179),(1365,102816485294234),(1368,4501442453182267760666),(1370,1121528814205870288),(1371,927841586246377526),(1372,1049465718582927530),(1373,1085463728873529489),(1374,8892380109248801398926),(1375,119311374639250),(1376,1085463729074946190),(1378,8486322025257252274310),(1381,1085463728604979342),(1382,7158183480145401471146),(1383,936862535235526815),(1384,103366643761299),(1385,932353986262196362),(1387,409861653031788558),(1389,1135044011469701289),(1391,8744306190573187645482),(1396,932336941617201287),(1398,873796744135131270),(1401,752135226322731030),(1403,113812541137055),(1406,37783433386475137605541914),(1408,15435948079),(1412,1135039611141693582),(1413,596756620066319953411897024646),(1414,1040445877024710791),(1417,1049465171377447046),(1420,8412526042313250930856),(1422,98967590600794),(1427,810742502202261534),(1429,9335169527061367193780),(1431,8264857502583775559738),(1432,1135039612819210412),(1433,851276548451590279),(1434,842260551761551502),(1435,846779546565034131),(1436,569508637365048019613859307578),(1445,9335169526511208620205),(1447,842269349196808334),(1448,1139547611231781052),(1451,1139513522210095274),(1454,819754099772031039),(1455,12214550591),(1456,138550679928895),(1459,932341341543014539),(1462,8892141388779454971934),(1464,702640713217318928),(1466,837766299459616934),(1467,74959009283906837427200087),(1469,1117015867252736089),(1472,436899197137412125),(1476,5132046386344455527119172654457026),(1477,72846193360509896266252482),(1480,963853886832238615),(1482,128104850071694),(1483,113812943519882),(1485,6899884020519520125071),(1488,52896666536813259746492494),(1492,9297978736457355091994),(1493,76473598022154291630325941),(1494,1121528814205788361),(1495,517963990832963606),(1498,8892393607397393285176),(1499,576514084792131672),(1505,126457662529583),(1506,932341341542989959),(1508,16175112368),(1511,69521130766659259036942470),(1515,515045623493308057539496787994),(1521,4501523517975896342554),(1528,1116991675178483832),(1529,824246153319178382),(1535,1035945026109628550),(1537,103366643605651),(1539,1139543211641249949),(1541,100616991866926),(1542,86871888846983),(1543,8412557571359201657000),(1547,131948845293658),(1550,86871888060443),(1555,1035926881885814886),(1557,7932924206644854997131),(1558,9150404802562128052254),(1563,1294399),(1565,13825335343),(1568,463918595744325646),(1569,1116946039942357079),(1573,78621188775967),(1576,846779546430816403),(1579,932341891634380939),(1580,113259899117592),(1581,95667712679960),(1582,8389091384),(1592,68727597391927),(1594,626470506071704371203474423965),(1595,544983387359035423),(1598,13825433678),(1601,1139543211641364653),(1602,1116992772810154000),(1604,8855256872091256086554),(1610,1080949679992332315),(1616,1085497266461581488),(1617,963870381855465495),(1618,53330072436767),(1619,1982587),(1626,1117005969499996217),(1629,1080962878159519856),(1630,1135039612819316912),(1637,102265185591326),(1638,16644006008),(1639,15436046438),(1640,102266796204086),(1641,15368953979),(1645,131953677680751),(1646,9297969755651815989363),(1649,8855401009271242760281),(1651,4612231017210728382493),(1659,963853891262038105),(1660,1035913683047768091),(1662,4464630033127280664598),(1667,138553901154415),(1669,126456320352314),(1670,126454307086364),(1671,15435948122),(1678,74961665921321318558793817),(1680,1080966173405634672),(1681,9150666047630171045977),(1682,1116958684795871261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26618f84f3079d 0x38a04fc50b06b9 0x19842ed865f0a0e 0x194432d86531712) (w 0xcfc32e841f0cca 0x199c2c7884a8183 0x197c283808d0182 0x15b420f86650cba)) (q (w 0x3362b480268183 0x2352070c4550841 0x80e1f781d185d2 0x876284820f8352) (w 0x199433085db0182 0x197c2b48ca7083e 0x107c2b687d0845f 0x194420c822f12c2))) (q (q (w 0x163c10e422f8cb6 0x199433385d30cbe 0x30620f822f0182 0x197432f85070361) (w 0x74433386650ba6 0xc8402041b187de 0x15b42b181b08083 0x3a44358a768363)) (q (w 0x9c32e8497194e 0x15a4429865f06ca 0x3045c586570ca6 0x7460d886510cb6) (w 0x4a61b28ca70251 0x289412a87e10c91 0x4bc326861d005a 0x3d407e813d0a3a)))) (q (q (q (w 0x10144b984450c8a 0x197c1b281d10252 0x329c32b84490ca6 0x2e2c23186430ad2) (w 0x6c4328865b0182 0x158c4bc85630ae2 0x6c44b08b8b10a6 0x4a606086510cb6)) (q (w 0x544329850d041d 0x6c4016865d08b6 0x4a42b48ca70182 0x15a401740c18ada) (w 0x19842b6865d0a02 0x9a017c2030182 0x11342fb40c18ace 0x157c01341298896))) (q (q (w 0x6c62588026825f 0x746313805d0e01 0x17631f805d0ec9 0x80e33080bd0e1d) (w 0xf2c32b84130f15 0xcb4107c3f907f6 0x1e541018384843b 0xbe05c802e8407)) (q (w 0xc7c27983d70a55 0x9063398060845f 0x1cba153c3b30729 0xb46187831112da) (w 0x1374190835300dd 0x6c62b481b080df 0x25b2017c02f1721 0x329c4b442d986e6))))) (q (q (q (q (w 0x15a41c0808d0f82 0x122180c7b9005a 0x2340ba43098a0e 0x23454b86ab0702) (w 0x2b4415f802d0702 0x1de20bac11101ea 0x15b43558043038e 0x3d410f87f10c36)) (q (w 0x186c01981c68087 0x10c07a83ef071a 0xc6643487c0838f 0x10c18081c70ef1) (w 0x20c09386aa8087 0x71e1c0808d00a2 0xafc1c0808d152d 0x1ee2190c1c7005a))) (q (q (w 0x6a445583318e7e 0xb43118381011a 0x5d411d82b2866f 0xcdc03d80810c36) (w 0x2bcc0fc43378642 0x1c4c1c0808d038e 0xc841598225066e 0x23435d82b48567)) (q (w 0xcdc38983210702 0xda40fc432182e2 0xacc0ba8321178a 0x71e0e389548567) (w 0x2343dc85011461 0x8543e38aa30702 0x20430d817503e6 0xc86016895516ce)))) (q (q (q (w 0x15bc38980c70d85 0x20c35581c70642 0x23418c41c792aa 0x1ee4013802d0702) (w 0x186c0ba8aa30302 0x71c5b389550102 0xacc0638778838f 0x73c35580230ada)) (q (w 0x2bb45f887131122 0x2b4415e8aab0476 0x1d3c002800b02ea 0x2040af4175838e) (w 0x2fc40e7895318ae 0x71c3a78aab0572 0x5d402141c782ea 0x8143cc4043838e))) (q (q (w 0xacc05e86650276 0x1e2c3bc87130736 0xac0c18687072e 0x42c0fc821f0602) (w 0x10c35581d70fe2 0xae0168175038e 0xc5431f833d0f8d 0xaf40fc81f300d2)) (q (w 0xc6c35582b9057e 0x20fa021c7af1556 0x1aac3b288f7018e 0x1ebc555831b05ea) (w 0x654464863f0e26 0x10c4bd8003031e 0x7ec0f940438056 0x2fc416d841c80d3)))))) (q (q (q (q (q (w 0xae455581f302fe 0xbd415f8049123e 0xb44bd82b90e26 0x2ccc4aa8bf082eb) (w 0x10c40d817500fa 0x1d3c15e8aab0572 0x11d2021c02b064a 0x1a40d7817580fa)) (q (w 0x10c15f860d0306 0x1a615c802d000a 0xb401583250351 0x1c4c1748043194e) (w 0x1a6034861b0476 0x2dc068832f041d 0x30dc61588890ef2 0x1ee4015876513de))) (q (q (w 0x28c40218069004e 0xb4021802b064a 0x1a601683868087 0x1fc2021c0430579) (w 0x4dc109417f80fa 0x65601689cd1662 0x18d414e8adf022d 0x6840cf81950d72)) (q (w 0x7ac59b82510fea 0x10c1a58497034e 0x15bc4b180270f72 0x260406d80190ad6) (w 0xba4389823b0ae2 0x1f403b817f0c36 0x17340468381186e 0x1f043a787af0b92)))) (q (q (q (w 0x1f04511878a822f 0x20c0bfc765022e 0x206c6534195805a 0x67e005800501ee) (w 0x9a0d4c02d0c15 0xb40bf41af9546 0xa3414487f482ff 0x1c4c332823b04ee)) (q (w 0x2dc3d780c70176 0x15b44b487b8838f 0x45c3e081c70ef2 0x7bc0db81950d56) (w 0x20430d819f0056 0xb43a7817f00f6 0x45c0ca86ab024e 0x117c414407b80a2))) (q (q (w 0x65601688c2824f 0x12c20cfc02d0c2d 0x15ac03041c7858e 0x8b413d803483af) (w 0xb407140358326 0x64e2b5802681c7 0x9a102c239004d 0x14c424f420f9036)) (q (w 0x8e629e80268427 0xc12128c02d0605 0x14c41214289805a 0xa36016857a8487) (w 0x15e214ec02d0af9 0xb42d242b3805a 0xc0601685c685eb 0x9a181c5310ae5))))) (q (q (q (q (w 0x14c44d84305940a 0xc6e0168a228633 0x215a190c02d13cd 0xb45db4325805a) (w 0xcf629889ee866f 0x9a1a5c02d1319 0xb4534415d82ba 0xd7e1ed802686a7)) (q (w 0x156211fc23f004d 0x2d4401343698a62 0xe1e2988b2a870b 0x145a18bc531062d) (w 0xb424c438b805a 0xf76016847687b7 0x1f821efc02d1859 0xb423743f9805a))) (q (q (w 0x1006298859287f7 0x9a00bc02d002d 0xb42e8440f8b52 0x106e298841a8833) (w 0x23920adc15b004d 0xb41f6441d805a 0x107e0168a7287db 0x532075c02d01d5)) (q (w 0xb414c414d8a62 0x92e298824a8533 0x155a210c531194d 0x14c447e44278a62) (w 0xb42988a30886b 0x94e2988252886f 0xa4a0ffc1ff004d 0xb400e42938a62)))) (q (q (q (w 0x1960328026803b 0x9a016c02d0689 0xa04211402783ae 0x200c39341d799a2) (w 0x2d7c0f88b60868b 0x110e6928798887b 0x1116001834115a5 0x1114226c2910091)) (q (w 0x15c400f82e90ada 0x122222c0cd0842 0x58c477445b85d2 0xd7c2e782b888bf) (w 0x1a6284806886bf 0x142417e845b01d9 0x44449c866b0d6e 0x3b62b88113088a))) (q (q (w 0xba417ec5090091 0x19ac22289390d6e 0x15b41484445888a 0x12406e80ed1122) (w 0x7a222c44505d2 0x111619f84450ae2 0x30ac444807704a9 0x221a076c0ed088a)) (q (w 0x142439241098212 0x1c02222c71904ab 0x13cc5d544658636 0x11be0b685b90b6e) (w 0x47a238cc430ef9 0x2c408f40a98152 0x173428582468163 0x91c0f886e688eb))))))) (q (q (q (q (q (q (w 0x119438644778df2 0x11fe228829888cb 0x1c3a241cc170f09 0x232242c70d09fe) (w 0xc92243c2e71672 0x17ea245c7051532 0x13b417a448d8872 0x122e246848a891f)) (q (w 0x124176843f07ed 0xe04046868f0792 0x10fe4df80610c96 0x38a122ca250489) (w 0x4dc21f40e38702 0x122c066443f8e0a 0x5441e3870e891b 0xe040468627091a))) (q (q (w 0x11841d78a9e878f 0x10fc51283c708ba 0xf1e0a186ff0e12 0x20e4207836b13c9) (w 0xf2441188eb048e 0x192c37f8a9f00c2 0x1a3c3828381011a 0x103c12286fa881f)) (q (w 0x1c541d78137023a 0x1c24231845d08c2 0x1c4c0a186270dfe 0x79a122c381011a) (w 0x189c0a8870f041a 0x2a641c0808d0286 0x1a3a0f3c3c7048a 0x1c32122c6db003e)))) (q (q (q (w 0x30dc02483af8a0e 0xf1e210870b026e 0x103e0a0856103cd 0x23da21fc56d078d) (w 0x30dc0a0843f0792 0x1a3c38081430c4e 0x103c1e343c9826e 0x5040f343c78792)) (q (w 0xf1c066821a83cf 0x50c0f381d10282 0xf1c09781370d1e 0x86e23e8ccc83cf) (w 0x30412f43c98092 0xe042c3801484bf 0x12c2207c2910a52 0xb841b4443f81ea))) (q (q (w 0x5a416d838688c3 0x11f60e7825e870f 0x122246c42108b5 0xef60098561077a) (w 0x78617084f503c1 0x13d41c284210899 0x158400a838105c2 0xef42fe449185d2)) (q (w 0x12564cf873a877b 0x12542338bad0899 0x124420383bd13fa 0x10840f08c070892) (w 0x13d40b5838505d2 0x1f9c02441e185c2 0x11360f08460877b 0xe940308281073d))))) (q (q (q (q (w 0x118c024825b067e 0xb842da85410b72 0x15458082e909ea 0x6a412d81e11696) (w 0x96c5a580551602 0x113406082e903c2 0x1a0420e87248353 0xa76262829c83c3)) (q (w 0x8e0b181b70045 0xb6c580803900a9 0x342a01cc7230e86 0x143c02a82110046) (w 0xe612d848d0072 0x103c2958a8f0029 0x1d1c02a82110bc2 0x5ac283850d0a1e))) (q (q (w 0xde433f42e189ea 0x6a412d82e119f2 0x23a01cc48d0072 0x6ac3be42e183ba) (w 0xba4180808a8357 0x3f607e878a8117 0x96c045830110f1 0x226428487468117)) (q (w 0x1234224808b0452 0xda40e789f90736 0xe40d48561070e 0x1d92045c16b09ea) (w 0x12c2114ccb50566 0x2ae402a440f983a 0x72c1d982290a22 0x27e42468529098a)))) (q (q (q (w 0xe42b08369039e 0xa0c2a0825b09ea 0x2aec207444d8116 0xe04288894900aa) (w 0x27e4170848d0396 0xba41c38369057e 0xe42b084f50632 0x1134045825b0352)) (q (w 0x21ec1f680548633 0x8a407c84b1183a 0x22c14185410632 0x72c29484c505c2) (w 0xda41c382bf039e 0x13d412d80390ac2 0xaca01cc2e90352 0x3f4343408b8502))) (q (q (w 0x1a1c221830081f3 0x13140d4808b0736 0x3f627a852b0a52 0x131407e808b0f31) (w 0xe409784f50a52 0xddc06083ce8117 0x11a401c8479070a 0x73c2dc85b507ce)) (q (w 0x22e0d484f50116 0x22c2a0847d150d 0x22e01c812f0072 0x3f601c812f04bd) (w 0x72e17480e90091 0x75c5da41cf8116 0x96c06081cf0846 0x13d4150803905d2)))))) (q (q (q (q (q (w 0x30402f80b2839f 0x30ec0668009010a 0xe6c1d989611132 0x8641088055039e) (w 0xc140b5825b01fa 0x17e01c808b09ea 0x13d402f847d0b71 0xb8202fc039025e)) (q (w 0x522042c12f1906 0xdbc02440b385d2 0x96c4948145190a 0x3a402a808f05d2) (w 0x214c4b0893b1696 0x4bc27a830502d6 0xe4045805f010a 0x67a02fc25b05d2))) (q (q (w 0x1cdc3a380c114c2 0x17c004800f0026 0xb4202fc03905d2 0xba439b87470636) (w 0x214c49d81ca810b 0x16d41f3808512c2 0x17c15f816b0b72 0x1b0407b408b89ea)) (q (w 0x1540458179199a 0x2584429893b1696 0x16e42da83e7010a 0x17c15f838502d6) (w 0x21612d803909ea 0xba43ac84750791 0x11a41bb852b0422 0x16e404285b507ce)))) (q (q (q (w 0x17c15f83850352 0x1f02045c03909ea 0x116c46c8475073e 0x96c066821b00c2) (w 0x14ac108808b05d2 0xf9c042846906ee 0x16e42da83850a82 0x6a401c805f057e)) (q (w 0x13cc650403989ea 0xe6c2c2852c80bf 0x17c30287910392 0x101c14887430f3e) (w 0x17e3d98509002a 0x94413f85650e15 0xefc02f81fb0b9a 0x19fc16f82a8810b))) (q (q (w 0x1e442798783106e 0x197421884330856 0x8446138551010a 0x54203805f042a) (w 0x14241df87430f3e 0x1c1202fc7b308ea 0x10da042c6fb07ba 0x2dec5d7408b840e)) (q (w 0x67e089833c81fb 0x6a60b089430d61 0x1a0a0e5c2fd0cd5 0x1f9a0e7c7271702) (w 0xa920ebc46b081a 0x9fc1fc421980fa 0x1562b780548437 0x108417481cb1741))))) (q (q (q (q (w 0x2b440f783328397 0x13fc02442298222 0x7a45e4806b04bf 0x1ae19483270646) (w 0x188403586c10579 0x8a416b815517e2 0x67c21081cb0222 0x6040c3817105d2)) (q (w 0x1ae2b7801f0ac2 0x8540aac42f1189 0xd9435b41cb840e 0x4444428be30cd6) (w 0x21220f4c42101ea 0x8dc33586b70636 0x22a141c2d7056e 0x84c58e808b804a))) (q (q (w 0x22c31042a58106 0x2312154c0830426 0xa94154831b0116 0x20c0f482130506) (w 0x1840cf82e900fa 0x72c02442838ade 0xa0c0d281f68397 0xef42b7806b003e)) (q (w 0x158400f842105d2 0x67454141a58ade 0x2c341a184c30a4a 0x2dc10e8ad2833b) (w 0x87659a81110262 0x69408c819d0b9e 0x84c14181f903ee 0x67c2b0801f00d6)))) (q (q (q (w 0x15602a856f00c2 0x1ae0cf80830439 0x24e453c81870339 0x67c2b0821300d6) (w 0x1ae2b780610ade 0x22a08cc1e90261 0x1e02045c21305d2 0x1fd4462862106a6)) (q (w 0x20d452f8848833b 0x22c0ce419f8842 0xadc112819f046e 0x7c0bf82e903d2) (w 0x7cc2b780610ac2 0x1dc03e805500d6 0x36447f88348117 0xae4568817f110a))) (q (q (w 0x22c0f5807d0ac2 0x5fa045c05500d6 0x15bc2b0801f0166 0x22e035808b057e) (w 0x32ec310804f0db1 0xba40f48b311556 0x1dc03e801f097a 0x7b40f781850302)) (q (w 0x1de0a48714809f 0x204c0dc84550401 0xafc40983d30daa 0x13c03040d98092) (w 0x154035808b030a 0x289459a81a8809f 0x10f421080d88117 0xb54210843d077a)))))))) (q (q (q (q (q (q (q (w 0x282c32d40d980d6 0x7da0a4cbf102de 0x5240c084210396 0xafc06c82e50266) (w 0x12206cc43d00d6 0xf4a0a4c421087a 0x138421085330796 0xbd43f388130a86)) (q (w 0x1f9c40985430842 0x197c09d81d682ff 0x1f9c2a1806d051a 0x204c0bf870d0eb2) (w 0x1b6030806b0292 0x8a40b882630d61 0x18408c808b016e 0x11b2045c187087a))) (q (q (w 0x1241e9846b03ae 0x222407280b70276 0x108421e80610116 0x4661868a248117) (w 0x5fe45f85090969 0x42c098811904a1 0x7ec0a487e702fe 0x22c0fc81f70376)) (q (w 0x940aa408b887a 0x22c21b8119840e 0x1ac06c821300da 0x1ae02a843d009e) (w 0x15423b856f0ac2 0xefc415875a80ab 0x309c25584a90a1a 0x1b60b6816702d6)))) (q (q (q (w 0x1e8a045c2e90e11 0x334c02440d989fe 0x5b40b581670db2 0x334c36c40d981b2) (w 0x5260b6816b02ce 0x1d6c02485090f45 0x52406c87a70336 0x3640f8878081b3)) (q (w 0x5ac0b3816d0db2 0x17ac1a887a281b3 0x23404581930ae2 0x11240b5816702da) (w 0x22e06c878110de 0x1e8c045831b0f01 0x66c12f87a681b3 0x22c3d180d90eb6))) (q (q (w 0xe2402440d98842 0x364060806d0293 0x474171406d8116 0x12b42da816b02da) (w 0x16d4542886f0956 0x21bc03684ab095a 0x1e8a045c3270652 0x59c0b58c270a0e)) (q (w 0x337402480d982da 0x5ac2b0808b025e 0x1e0208ec16d02ce 0x15b468e8515089e) (w 0x1e3c3d383bf0182 0x5ac0b386d900da 0x21c20aac7af02da 0x59c0b5816d1a3a))))) (q (q (q (q (w 0x12a40aa85270736 0x1b43c787af0956 0x36606c814882ab 0x52406c856d02a9) (w 0x27c2045c08b023a 0x309c2f587811a3a 0x64c2b785650ae2 0x1b4045808d16ba)) (q (w 0x1b60b5816702da 0xfc2045c1530125 0x38a06cc281081a 0x3bc3c840e38c46) (w 0x91c23a805a81df 0x47642c83fe80b7 0x1220a4c71b07ed 0x1b4195415594c2))) (q (q (w 0x5ae036885282cf 0x25820b6c06d12bd 0x1b4302417f80da 0x61603683cc8303) (w 0x32008c06d0021 0x1b4003400d80da 0x66e036842a800f 0x26620cec06d08cd)) (q (w 0x1b4476419f80da 0x6a60368b18834b 0x1fd20dcc06d181d 0x1b45c441cb80da) (w 0x7be036820a83db 0x11720f9c06d1029 0x1b40b7420180da 0x82e03689c482df)))) (q (q (q (w 0x9b2056c06d0159 0x1b463a421d80da 0x97e03683e08453 0x1ba131c06d0629) (w 0x1b4093406f80da 0x1060368040824f 0x352036c06d0461 0x166c39a423188be)) (q (w 0x1cc4063891684db 0x4ec39c42838ada 0xfd4209840d0c9e 0x15843a6830b060e) (w 0xa0c349856d0e62 0xba413683088507 0x9b63a282830e82 0xa0e185830707e9))) (q (q (w 0x1bf2152c1270925 0x1d32154c26d0326 0x1bf4141840d0aca 0x15c4398428384da) (w 0x1ce413686fd0506 0x1d0428387448507 0xa0c09d8c3685c3 0x193c20983f48507)) (q (w 0x1242b887310506 0x1bf4185830705c2 0x1bf42b7874d04da 0x9b437e856504da) (w 0x124a136c2a90842 0xb5462842838b56 0xb8604b87268553 0x2eba171c6c90e0d)))))) (q (q (q (q (q (w 0xb8453742f5818e 0xf2c1a642e185ce 0xb9c243871c85fb 0xb9c2b886fa860b) (w 0xa3c38d430785d2 0xc142b28c3705ce 0xba437d830702e6 0xb9c37d819305ce)) (q (w 0xb9c37d856f05d2 0xf644f8428f85d2 0x2341a385650dce 0x1bbc2b886e505d2) (w 0x2122173c56f05d6 0x23409d8b7713e2 0x18242b888310326 0x159408b8093109e))) (q (q (w 0xa3c4c088890ade 0xc161738c3700fa 0xa3c0fc82b104ed 0x30dc182813105ce) (w 0xa3c61b8305016a 0x2ddc48940b585ce 0x23449181bb1116 0xa3c17389810ade)) (q (w 0x30dc06880df016e 0x9de05a85650326 0x222c3048b7713e1 0x159413b8113110a) (w 0x2d406f80d10326 0x2342b782e71302 0x7a205ac28f186e 0x30dc14781130702)))) (q (q (q (w 0x15943e041e9811a 0x2d400c829b19ee 0xcbc07a82fd1022 0x1f43594277811a) (w 0xa8a173c183186e 0x1e340f981f91432 0x1724173828905a6 0x1f405a82790b9a)) (q (w 0x125c61b828f0306 0x7a413b86790f0a 0x64c61b828f0216 0xbac2098c0a83d3) (w 0x27c405a801918b6 0x2340f486e70326 0x26f43c841e985d6 0x15bc3c1867f014a))) (q (q (w 0x30dc147810b01be 0x44c2b7860884ef 0xa2661b828f0222 0x9dc2b780a50851) (w 0x6461b828901be 0x7e200cc1e9016a 0x1dc424b808d038a 0x60c2b781930ee6)) (q (w 0x1b94418876900fa 0xbac08981110032 0x2d461b829b051e 0x640ba8c368033) (w 0x234545876880fb 0xa6c13481a70ee6 0x125c05a8019051e 0x64c05a829b0ee6))))) (q (q (q (q (w 0x2d414d856f0ee2 0x125c545884882eb 0x69c046866b0c12 0x716545808c8307) (w 0xe6c1d1852d05c1 0x5d404686391882 0x7a424b81c483d3 0x9de1e0808c83d3)) (q (w 0x9dc1708adf0a51 0x17243c28631092e 0x2340ba832f0b9a 0x684038805103d2) (w 0xa3c61b89090022 0x1e42038c0b50032 0x45c0498071014a 0x13c0c180db0aca))) (q (q (w 0x2d414d82eb03d6 0x6dc03e81a7186e 0x13e0c9828f0376 0x36c42681f11091) (w 0x30dc11a8131093a 0x13c0f98019051e 0x2d4147807d0376 0x125c0e286e6809f)) (q (w 0xbac0c981a70de2 0x13c17586ef009e 0x2d414782690ade 0x2e6c51c404f8032) (w 0x9ac1338c3700fa 0x6414780b5009e 0xbac1d582b680e3 0x99c0cb8019051e)))) (q (q (q (w 0x11dc03880b5009e 0xba421c82eb00e2 0x13e0248019986e 0x640ca40718522) (w 0x23600c843680fb 0x2d5a052c01904c1 0x2b5a003c0070372 0x348402440b58032)) (q (w 0x348c4cf41178032 0x5d61df804e8263 0xfea0c1c56f0fa5 0x1e5431d8801025e) (w 0x65609d81390266 0x1e5208ec8910239 0x158469141978276 0x4cc3ca8801066e))) (q (q (w 0x1243ef87870276 0x1dd20d3c0190842 0xc020cac1a7032a 0x4ec3ca837b1002) (w 0x69e44881390266 0x69a0cac0c9032a 0x108401641a78192 0x69c00c80cd0ada)) (q (w 0xf2c0e74195832a 0x20042eb899e834f 0x41c2b281970f8e 0x71600281950256) (w 0x6540838801032d 0x3d41a281b0832f 0x41c002812b0e4e 0x7143878775032a))))))) (q (q (q (q (q (q (w 0x1e5409781308363 0x1e1c0d883ef034e 0x65408380050256 0x4c609d8795032e) (w 0xefa0cac56d0fa5 0xdec20f41978182 0x1dd42408661026a 0x1e1c48d8890834f)) (q (w 0x17e400d41b1820e 0x107c13683a7013a 0x91c28783370896 0x19843d2863b0362) (w 0xe043ba8ce30796 0x1e1c0988197034e 0x1e5200dc1350032 0x60a00dc01b026e))) (q (q (w 0x80c05b81110816 0x1e541b6846d039e 0x1dd41e58131027a 0x27600d8787032e) (w 0x4720d3c09719b5 0x69c1a281830032 0x36e00d809d01b6 0x1c3c08ec27f0839)) (q (w 0x6410d8246834f 0x1540db834e8363 0x2244041809b07c6 0x1c9c0d881db040e) (w 0x1406d870f034e 0x1a0c09886610016 0x65c00d809d0c76 0x15bc04185e8813b)))) (q (q (q (w 0x60c223836119b6 0x4ac393811d0e1e 0x6c341809d01ea 0x1e1c00287750796) (w 0x65c2e281310cc2 0x6a04ec5710037 0x224442c40db832a 0x9443418107026a)) (q (w 0x36c00d80dd083a 0x198404e870f04fe 0x1f7a04ec0190262 0x6e00d80ed0ada) (w 0x6e00d809d0e4d 0x643c3859f0092 0x4bc50587c6813b 0xadc15f81310cc2))) (q (q (w 0x6404e87270222 0x36e00c801b086e 0x1406d8437041d 0x1c9c00d800b0026) (w 0x52a005c019013a 0x14086835f057e 0x198447582470026 0x1c3c01781430c76)) (q (w 0x2c35381410326 0xcec393401b8032 0x19840c9870f0036 0x2c35387870282) (w 0x264c0a086608037 0x1a9c12b85710eea 0x23204ec0190016 0x6c04e809719b6))))) (q (q (q (q (w 0xb600c802c813b 0x15b43da88cf0091 0x92a024c0190842 0x118c16e85b913e6) (w 0x37623d872681b7 0x17c2083c0490035 0x179c2fb845306c6 0x28fc08187bd00ae)) (q (w 0x1e9436780911326 0x9b400586a70f0e 0x2ebc20884090032 0x1c3c01781430c76) (w 0x2c353801b013a 0x1dd40a086610f0e 0x36c3e44057820e 0x1dd45d78057080e))) (q (q (w 0xbc13f80dd020e 0x27438781410cc2 0x2c35387870036 0x6c64a81228037) (w 0xbe00c800b0d4e 0xbc06380490ee9 0x45a017c00b0d4e 0x126017870f063a)) (q (w 0x12404b856f0059 0xb6017870f0842 0x325448181931911 0xb400586a70036) (w 0xb600c81228037 0xffa024c01904a1 0x6409240578032 0x23e00c808e8123)))) (q (q (q (w 0x1fba04bc01904c9 0x645da409d8032 0x37600c832481b7 0x2081c019048d) (w 0x9b405f400184da 0x3fe13680fe817f 0xff2083c01907e1 0x6420c41178032)) (q (w 0x49600c89ba8247 0x3aa062c0190189 0x6418940eb8032 0x4c6136835a8257) (w 0x362094c26d0251 0x640aa40d98032 0x52e00c8464826b 0x1da02dc01900b5))) (q (q (w 0x81c02740198032 0x556150817280ef 0xa420c1c507009d 0x3b403541198232) (w 0x656284804e80d7 0x13a0cbc503009d 0x58c0c741a79602 0x13c339848482c7)) (q (w 0x22a406384848363 0x7a663887c0838b 0x7c63e1870d0e4a 0x13a0f9cb010119) (w 0x100c02742038386 0x92e14e852c848f 0x13a128c0fb0059 0x14404842619a0e)))))) (q (q (q (q (q (w 0x99e0fd804884cb 0x13a134c8ad009d 0x2f0c046426b9876 0x9de2b6817284db) (w 0x95e12b82898ce6 0x19d2018c031029d 0x53e23a850910f6 0x13fc28482d10e91)) (q (w 0xa6e0638cfc851f 0x247214ec50f0119 0x1e1a0b1c1c102c6 0xaaa151c7550a06) (w 0x252a170c7f31262 0x67423742e7845a 0x3dc02742df85be 0x1a24095868285d3))) (q (q (w 0xbae48e81028257 0x13a17ec42100ed 0x140c06e4305900e 0x85e10b8102860f) (w 0xa5a184c543104d 0x7ec125430b865a 0x1ef40e4839b0092 0x40a125c421020e)) (q (w 0x6dc081430d8422 0xc4e5a78102836f 0x40a18ac3a5009d 0x333402741238246) (w 0x1f3c07587648633 0xc6e3c587c10d56 0x1c7218ec8b1009d 0x2374687432388da)))) (q (q (q (w 0xc8e191871e864b 0x1bac38283570e39 0x2b0408140bb8176 0xca61c98102864f) (w 0xc8a01ac2f90069 0x2a6c23842f98e36 0x1e1a0aac15510ea 0x2ebc241432381b2)) (q (w 0xaa608682a88657 0x1c2a199c4e30555 0x3bc0274337956e 0x8f406383ae8677) (w 0x844011423d87a2 0x1c3407587048047 0x12c40f3866e8423 0xc920f3c2c70592))) (q (q (w 0xa7c341423d847a 0x1f2427f87c2853f 0xc9616283de8593 0xf7a19ec5f5009d) (w 0x40a1a2c6ad058e 0x2b2c02e41f583ea 0x71c3e7405d80a2 0x18c17841c78e26)) (q (w 0x92c20a8129017e 0xe0c1168281014a 0x11ac36587a113c2 0x41428485c50702) (w 0xc142b782550cfa 0x95612a830480c7 0x7841a3c1410cbd 0x1f9c4f0875905ce))))) (q (q (q (q (w 0x78618285090702 0x9520e3c105038d 0x304031856f03c2 0x18e1c0830507a6) (w 0x48412782890e01 0x50409241e180c6 0x5cc0638148824b 0x2ec092864c8293)) (q (w 0x5241d982a5080e 0x15b40b983cb018e 0x2ee2b781e10df6 0x4963cc87e50e25) (w 0x2f5a0a4c40d0399 0x1c1c17880510466 0x414090814905ea 0x49609281cd8796))) (q (q (w 0xa9420382f51531 0x15b40b981250766 0x10842b781e10176 0x12c438040bb811a) (w 0x93c3b382c70ade 0xbe2092c1210e32 0x208432686710282 0x5cc1e58321018e)) (q (w 0x1bec39685430ada 0x7862b780bb0e56 0x4140e681e71751 0x7840e3856d02e6) (w 0x108405d81250ade 0x884515406380c6 0x18e03180c08177 0xb8a092c2970c99)))) (q (q (q (w 0x123c1dd41c790ea 0x5ca0e6c543058e 0x1e2c140856d1442 0x1c742b78705045a) (w 0x1c9a031c0c100c6 0x1c9a0f0c719060e 0x1c3a0f3c719032e 0x18c110c1050512)) (q (w 0x36413b4233860e 0x1d843b28701049f 0x10842b781e70466 0x65c3ca41e780c6) (w 0x108403181e70eae 0x79e151804e832f 0x65e2108063032e 0x18c2b7822103c1))) (q (q (w 0x5043294221860e 0x1c0425882e7050e 0x78408282210eca 0x79c0cb80630ade) (w 0x1c6a0cbc42100c6 0x103413b41e18ada 0x18c12b870e83cf 0x41c38f42218ade)) (q (w 0xa22119c1e103ba 0x55417a4255820a 0x8cc2b6871302e6 0x556210856f0442) (w 0xea42b6827102e5 0x18ca12bc879190a 0x122138c627049e 0x95c1388277841a))))))))) (q (q (q (q (q (q (q (q (w 0x2e0409f866e84af 0x21e42b681730796 0x1c1a09fc281144a 0x5cc0a482f5020e) (w 0x55412b813f0ada 0x4841108233020a 0x1c12083c56f0842 0x1e2c3c3877d049e)) (q (w 0x15bc2108063020e 0x1c4c12a872a80c7 0x5cc1e582ee820f 0x1d41cb856d065a) (w 0x40c13b8629076a 0x41c37d81dd05e6 0x65c2b780630442 0x8341a5866e820f))) (q (q (w 0x5cc33983c70c4e 0x2f5a09fc1050ada 0x1d42b681730796 0xed402785050206) (w 0x8840838105027e 0x18c2b781970842 0x15b4651847a80c7 0x1c743c587050502)) (q (w 0x18e060856f00c6 0xbfa083c6d50031 0x13fc3e3413f8102 0x108403841498f82) (w 0x2320cbc06302ab 0x886031820d9a16 0x18c3c5833107b9 0x54c0d381028467)))) (q (q (q (w 0x65c03182330126 0x372127c2210842 0x1c3206ec77d01de 0x93c0c1c70b0306) (w 0x376210806301ba 0x4a405f80530121 0x1b1431c824b082a 0x2946258395076e)) (q (w 0x1b2c3d0822d0502 0x5dc0184129820a 0x47a018c7f30556 0x59c01d8045015e) (w 0xee0f7819d06d6 0xee01d8041172d 0x1d1c32f81291896 0x41425882bf05ce))) (q (q (w 0x2fc06285ee8083 0xe641db881900a6 0x14401d8051072a 0x1e74363874305e2) (w 0xa6c02085070cba 0x8b414080a505ce 0x343416182c1057e 0x343c08284b1058a)) (q (w 0x1ecc01882f08077 0xb0411684210f42 0xccc08284b10586 0x41414d81730076) (w 0x8cc0468d0f1602 0x8b4210819700c6 0xf72018c22101ba 0x18c018877d01de))))) (q (q (q (q (w 0xcc402740318442 0x1061d7870a8077 0xc4022c3bf0119 0x341c046403180c6) (w 0x232029c0630062 0x2be03180a58662 0xa44580808b0205 0x31c4020408b809e)) (q (w 0x14c057808b009e 0x18c018820d0802 0x1c7c1ed87908063 0xc603180310f26) (w 0x10b417681051a1d 0x2640f6818502e6 0xe041d9815105a2 0x13c1488d0b01d2))) (q (q (w 0x18c130803100c6 0x14e210806302ea 0x16340e6408b813a 0x1634685804e813b) (w 0xa441d9809c817f 0x18c05780bf0116 0x22a018c0530062 0xc60318031077e)) (q (w 0x54c0814053819a 0x2c2443682a68117 0x18c685409d8766 0x8f40b940af860a) (w 0x2bc0c9812100a6 0xc60318031060a 0x15840184053848e 0x2fe6918bae815f)))) (q (q (q (w 0x1d61db8075071d 0x1caa025c04b0e15 0x13a062c173024a 0x7c08140dd9996) (w 0x1f8a074c511003f 0x251c08141058ada 0x49609f86108243 0x13a094c32f052d)) (q (w 0x4145bd413f87a2 0x2060408102820b 0x40a0a9c1870205 0x854081417383ee) (w 0x61e0ed81be82ef 0x40a0cbc1f90205 0x20c081419d8376 0x6ee0f581028107))) (q (q (w 0x40a0dfc1db11a5 0x255408141cd92a6 0x7b655c810283d7 0x40a0f7cabd0205) (w 0x2b4c08141f7958a 0x83657b810283f3 0x40a10acacd0205 0x2974081422196da)) (q (w 0x6a60d481028467 0x40a11ec8910205 0x2c2c081424f959e 0x95e5ca810284ab) (w 0x40a130c7ed0205 0x170408142718c4a 0xa1e0ed8a1484ef 0x40a144c9b90205)))))) (q (q (q (q (q (w 0x2b4081416f82de 0x960128102815b 0x40a14ac2950205 0xf94081421f843e) (w 0xa8e1ce81028537 0x40a131c2630205 0x74c081417d82fa 0x406080810283a7)) (q (w 0x40a155ca410205 0x1ec08140438086 0xae015810280f7 0x40a0ffc1ff0205) (w 0x46408142c18b9e 0x8e01181028233 0x40a161c35f0205 0x76c02d42198432))) (q (q (w 0x3b6076810280b7 0x40a035c06b0205 0x218408141098212 0xb165ba810283b7) (w 0x40a0b1c1630205 0x174081407580ea 0x496092810280bb 0x1c12081c2e10205)) (q (w 0x22b406e414b8296 0x2dc07a823c81bb 0x1d2081c47b0206 0x23c40434075842e) (w 0xd450b40218042 0xb46191878a806b 0x1df2084c0e50211 0x36434342d185a2)))) (q (q (q (w 0xb441e581cf1702 0x73e12d80610b32 0x73c33d81ab06f1 0x1e2c07c890c8357) (w 0x197c08e868081f3 0xb460e18174839f 0x36627f80d90f25 0x6ac170c1330211)) (q (w 0x70c06c800b024a 0x18c45481490672 0xb44103856d00c2 0x2f4195400b84b6) (w 0x96c030865f19ee 0x474084829e817b 0x13fc0178661024a 0x22a4005813b017a))) (q (q (w 0x96c03181490ada 0x80c19c820705a2 0x13a005c2d10ac2 0x70c005802f837e) (w 0x18e40381748017 0x2e031800b0181 0x8f205ec28f0e8d 0x182084c08303b6)) (q (w 0x11fc38e411d8616 0x4cc2b6867100c2 0x7d2092c71f04b6 0x1c820d5c1c106aa) (w 0x15b40d5899f05c2 0x78404181250c9a 0x1c7c1018d0b088a 0x1cac005803904b6))))) (q (q (q (q (w 0x1932092c0310d22 0x4ec2b6824f023a 0x80c68584450766 0x96c3958691024a) (w 0xb7a08ec00b0062 0x12f4593852d0762 0x2c01c82c502fa 0xf4401882130d2a)) (q (w 0x19a413380311162 0x96c1658203064a 0x40a092c11d0062 0x40e0418281045a) (w 0x7060e183310522 0x76e1018125023a 0x2c01c853b0589 0xa041338281023a))) (q (q (w 0x1a1c22180f8851f 0x1a1a07cc1c30266 0x199420e81ab05c2 0x15b403080f9144a) (w 0x76c14787e70106 0x474005803904b6 0x26120d5c203024a 0x1994030832d080e)) (q (w 0x4ec2b6824f054a 0x70414787e70766 0x474005825b0406 0x1aaa08ec1250356) (w 0x3041e84125822e 0x4740188ccb024a 0x96c0de81d2824b 0x2c06680c10072)))) (q (q (q (w 0x6ac14883048357 0x47608e81250182 0xc43528ccb013d 0xd7408e4125823a) (w 0x92c06041ab900e 0x1f040f387c10eb2 0x6ac580850b11ae 0x4dc0e741ab823a)) (q (w 0xc1428587250276 0x4760d58125023a 0x109432f4125848e 0x11ec51080b900c2) (w 0x54685822d04b6 0x17c283812f0a1a 0x42205cc00b023a 0x24dc23d8171016e))) (q (q (w 0x2c0401c80b903fa 0x47409782911a16 0xeb455a40398016 0x9fc32f819b09e6) (w 0x141c00a87470072 0x2c02f82910a1a 0x4742b08125023a 0xc7c12f85f28073)) (q (w 0xe462e8d0680bf 0x1e8401a40b99a16 0x4c42f740359602 0x4961048a16823b) (w 0x265208ec25d0239 0x47404b80c301fe 0x1e7431b81250bde 0x8b401a85070d8e))))))) (q (q (q (q (q (q (w 0x343a01ac27d04f6 0xe6c090836101c2 0x4cc68684590602 0xd41e8827f0cbe) (w 0x2c12d80750172 0xe44208d071a16 0x8f204bc2911602 0x11c30440c3887e)) (q (w 0x33c064825503ee 0x141c32e80c301a6 0xd41e88083012e 0xb1c03a80b904fe) (w 0x3bc5808d0b0522 0x2c12d83051a0e 0x58a01ac0391082 0x4840e98021008e))) (q (q (w 0x278c1e881370106 0x341c420825b1a1e 0x342c1168b010072 0xd418282910766) (w 0x31c419840218016 0xc1468580391a0e 0xc22010c021025e 0x1cac0ee871f03c2)) (q (w 0x8401c825b0e5a 0x1f3c08186ac806b 0x15b401040479026 0xa0407c8928812f) (w 0x25c0308c5d0596 0xe4420825b008e 0x11e01a8031060a 0x11c28581e90f85)))) (q (q (q (w 0xd61828039006a 0x11e08480e505d5 0xd601a80c10041 0x7c204bcc710fcd) (w 0x4ec06240b98a16 0xecc1cb856d065a 0x8422286910106 0x2c01a8031060a)) (q (w 0xe412d83448187 0x62062c0c30062 0x96c3e78137059e 0x11a00cc0350072) (w 0xe5c09d8aa107aa 0x20c1d9856d054e 0xd4010803904b6 0x31400c80970016))) (q (q (w 0x96c05c83050186 0x842b08039060a 0x2c2b7868e8017 0x2c00f40198062) (w 0x2f3c21d40218ade 0x18c057868e806b 0x15bc005801f0016 0xc4122403980c6)) (q (w 0x1c341ed86fa808f 0xc4097800b0e16 0x11a031c00b048a 0x11e031800b0ac2) (w 0xc40238623027d 0xcea031c0470aca 0x188c01a838d002e 0x20c045c5710116))))) (q (q (q (q (w 0x79413a8196812f 0xa9c04c836b007e 0x11c01c80970766 0x22a01fc0630106) (w 0x11c01c803f013a 0x11c2b280630106 0x12a01cc0470ade 0x334201fc0390016)) (q (w 0xe201fc03f0016 0xfe01f8623034e 0x212023c09f0d49 0x2dc4c4404b8016) (w 0x18e03c81e5072e 0x2c37d838b0e19 0xe601f856f0072 0x9a201fcaa10729))) (q (q (w 0xc466580390062 0xe406e40198032 0xe400583368063 0xc400c80530aca) (w 0xc42b080188063 0xe414882028033 0xc401080188063 0x1c0414981888043)) (q (w 0x15bc01080390016 0x62010c1930062 0x2c01c870101d2 0xa84005c0210096) (w 0x8611a800a8033 0x2a018c2370015 0xb5c0054039840a 0x14e16a800a8097)))) (q (q (q (w 0x2a03cc20f0015 0xac400540858226 0x25e087800a8117 0x2a04fc10b0015) (w 0x43400540af8222 0x30e15a800a8173 0x2a062c2b90015 0xadc00540c98576)) (q (w 0x34e16e800a819f 0x2a06ec2bd0015 0x67400540e1836e 0x3a611d800a81cb) (w 0x2a07cc2ad0015 0xabc00540ff85b6 0x4261f9800a8207 0x2a085c9a50015))) (q (q (w 0x2b44005410d835e 0x6600c8b2e821f 0x2a088c2150015 0xc4c0054113847e) (w 0x4960dc800a823b 0x2a098cc030015 0x9840054137893a 0x58e13b800a827f)) (q (w 0x2a091c1230015 0x82c0054171850e 0x66e124800a8313 0x2a056c0ad0015) (w 0x10d4005419d8786 0x6ae129800a834f 0x2a033c0670015 0x296c005418d831a)))))) (q (q (q (q (q (w 0x406080800a835f 0x2a019c0330015 0x2aac00540438086 0x1ee03d800a836f) (w 0x2a015c02b0015 0xb0400541b983fe 0x8e011800a837b 0x2a0e0c2c30015)) (q (w 0x1ac00540ed81da 0x15602a800a80d7 0x2a0e1c2a90015 0x20bc0054007800e) (w 0x5be0f5816e8017 0x15c4019411d823a 0x76e0bb82a2839f 0x5be0b782650441))) (q (q (w 0x3be198809301dd 0xaaa0eec623009d 0x9a0f0c08115d2 0x259419f8ccf0446) (w 0xefc18c81751322 0x9e02283bf062a 0x796027837f12c9 0x3740ac80810239)) (q (w 0xba2086c10d036e 0x1a3a08ec08b077e 0xcfc12041e78b3a 0x7a6027896505ee) (w 0x9e0138045025d 0x4120f5cd0f0119 0x3cc082c65f0a0e 0xacc2a085b707d2)))) (q (q (q (w 0x131403781a10346 0xe6c20384170a5a 0x47a0d0c301133e 0x16dc68683eb02c6) (w 0x59c0d0844908a2 0x1340de89590262 0x7ec11781e106d6 0xa040598049057e)) (q (w 0x8c03a8101009e 0xee01d81eb0606 0xec01582810245 0x45a01dc0270306) (w 0x8a2024c78b1a1e 0x6e403280810d7e 0x2874686406581a6 0x194024804f01a7))) (q (q (w 0x1c1443a88368093 0xf4408b41238cde 0x19409180490d56 0x9c01d80cd00c2) (w 0x1e40ed81888077 0x108407b818d00ca 0x2340698d0e8093 0x161412f8061035e)) (q (w 0x158c24587e90b02 0xe040fe8015025e 0x1e401d833a80f3 0x9c01181010092) (w 0x68c05380f28077 0x2cc406a8231037a 0xd04530404983c2 0x72c21d81c300f3))))) (q (q (q (q (w 0x35c02481770376 0x8c1448b308093 0x4140248267014f 0x34341138407082e) (w 0xa0428d839f104e 0x343c6838543089e 0x17d408080230662 0xec2fa8027009e)) (q (w 0x1c54020807c8093 0x12601d80490e0a 0x89a03ec03b0679 0x34e198840d019a) (w 0x341c06986c91a1d 0x126024803b00fa 0x24141b9817b0721 0xca40118b310a56))) (q (q (w 0x341c227807301af 0x2a403c40739a1e 0xf2c686822700a6 0x11041b880f501f6) (w 0xd841b58375122a 0x72c0dd843b072a 0x1ca029cd0f089e 0x2b4686407384ce)) (q (w 0x2ac0288259016a 0xc40d281730aa6 0x6a406b8a61031e 0x4040118adb03c2) (w 0x42c0ce40799a1e 0x40402940a98b16 0x47c126826280a7 0xb41b880f50192)))) (q (q (q (w 0xd24063836b06ea 0x3434268856300c2 0x15c15f82d30152 0x5dc180839b00a6) (w 0x1cc13c807903f6 0x17d403a8101080e 0x113c0118041025e 0x341c3648d0f1a0e)) (q (w 0x12403e83d11a1e 0x17d419d803b004e 0xb60aa80278076 0x31f466786cd1999) (w 0x334030807112ca 0x1aac17b81168077 0x9c148802d0076 0xb41d2833a805b))) (q (q (w 0x9e0138291048e 0xb60e780930149 0x188c0e780ef009d 0x2e40b0403b804e) (w 0xec0384041812e 0x4fa01dc0270c46 0xea024c01101fe 0x1e62013c0270aca)) (q (w 0x3b4181403b8b3a 0xdcc2dc4053804e 0x3b4090822b06d6 0xf5a02bc083172e) (w 0x7845cb8057094e 0x15e0768083006a 0x3434069885b1a0d 0x15c07b809f009e)))))))) (q (q (q (q (q (q (q (w 0xa411e81030116 0x7e40768083006a 0x9c029810103a6 0x7840fd801f0076) (w 0x3b40418101006a 0xee038801f804e 0x1ce14d81d90381 0x115c1d086bd0001)) (q (w 0x4e414c8b7108a2 0x187c039809f0236 0xa04197840d052e 0x259463e8ccf199a) (w 0x14c07680610076 0xa4418a8027003e 0xb40c94001803e 0x2dc06880fc803f))) (q (q (w 0x1df43b58019047a 0x3b40e78193003e 0x640aa81928033 0xd2000c001004e) (w 0x40411e81f90052 0x91a00cc0ed0106 0x400c801f8522 0x21402b4029804e)) (q (w 0x2bf4686402d804e 0x1840278d0f1a0e 0x40c016812f01da 0x27c07a800103a6) (w 0x420180270052 0x1594000840300e2 0xa240c540018002 0xa607c8316804f)))) (q (q (q (w 0x1b4515833502d5 0x114016c3b30836 0x87201dc0010606 0x1c2029c40517fe) (w 0x27ca01dc4210076 0x14ac5898905036a 0xd9c04081bb1662 0x402283b3013a)) (q (w 0x1084038803b01c2 0x98c01680528077 0x14051809b0092 0x6dc06e830302da) (w 0x126000841b034e 0xf140a8859d0915 0x554029c3b300de 0x12405381fb02ee))) (q (q (w 0x401d8043008a 0x1b601c81368093 0x184039c22518ed 0xbdc66680f712ca) (w 0x1aaa03cc175067e 0x1640c5407d83ce 0x3dc039896480b3 0x334030804f199a)) (q (w 0x1a5c17b801c80e7 0x16414880730d46 0x38403681cb02ee 0x1240008079019a) (w 0x35402c8070803b 0x1c202cc5f50002 0x17d402c81bb013a 0x38403c80cd003a))))) (q (q (q (q (w 0x43200ec0490002 0xafc0f2406d8202 0x7402183bf018a 0x8e408c81e480e7) (w 0x1b40398023019a 0x6dc06e80c5057e 0x76024801d0086 0xb6000802d0605)) (q (w 0x29c0fd817700a5 0x40158045005a 0xb621080710076 0x29da01dc11d0039) (w 0x61445281130506 0x2640a38c0d022a 0x406683b300ca 0x2740dd80588087))) (q (q (w 0xecc06683670086 0x384081803b00ea 0x404016801d0002 0x3d41df81e88077) (w 0x2afc0a84043803a 0x42c0ad815d0142 0x9c066816f0072 0x1a2c01d80430046)) (q (w 0xb400e80f50002 0x24433981d08047 0x8c14881e8804f 0x17a00ec01d01ea) (w 0x8e0c085850b02 0x8c00a838100e1 0x1142108001003a 0x8e2b1801c802b)))) (q (q (q (w 0xb611580370789 0x54454685851541 0x54016c3b3005a 0x8c0228001003a) (w 0x5600e812f02aa 0x3dc02b809d02e9 0x640e9808b0206 0x5400080830202)) (q (w 0x187a011c071003b 0x31f44b281290276 0x40118ccd199e 0x5400e80ed00c2) (w 0x7c00c8014803b 0xb40224019803a 0x74c097810300ae 0x54042800101da))) (q (q (w 0x100c0388019003a 0x1a438a4015803a 0x66382870d0e02 0xefc00ec1dd0029) (w 0x8e2b88014803f 0xd458981bb0a59 0x540e780e50046 0x8e00083b306ce)) (q (w 0x14b4186812501b9 0x54011827100de 0x52016c0010766 0xb600f802d0aca) (w 0xb601682910039 0x188c00f802300e1 0x3409a4023802a 0x1c061804b0022)))))) (q (q (q (q (q (w 0x343a003c62300ce 0xf453080b90caa 0xa4468381cf013a 0xb4003801d0662) (w 0x7c0c9802304e2 0x8ca000c0150002 0x401080e904c6 0xb400a8023003e)) (q (w 0x2fa000c0150aca 0x5240e2848301b2 0x18407b82e9090a 0xa7a003c0010ada) (w 0x4aa005c00b04a2 0xb244108823068e 0x120c27f83cb0016 0xba40a488a9038a))) (q (q (w 0x6c000856d00c2 0x95c26f4007800e 0x2041cb84c306b2 0x1c0de81530686) (w 0x406080010426 0x1c10382e8800f 0x2a0c142400781ba 0xd0c04088e102ca)) (q (w 0x40de824302a6 0x2c01880288017 0xa32006c0e1000e 0x36414085431a46) (w 0x23424281490592 0x462b680610842 0x23c166861314e9 0xa042a186cb0f42)))) (q (q (q (w 0x12140a482c909fe 0x34008801b011a 0x2c01881cb0322 0x3841128001095e) (w 0x108403b8421000e 0x1212003c0010182 0xafc005c04f0166 0x1084003802b018a)) (q (w 0x6ac0db819e800f 0x10840038076801b 0xe5a003c0010182 0xd0c04084c303de) (w 0x339c383401182a6 0x5638987150cde 0x275400dc8db020d 0x72c0e1801507be))) (q (q (w 0x18415f80e102fa 0x75200ac2130ada 0x62c29584bb05b2 0x12ec01f401d8766) (w 0xecc00e81bb05f6 0x440de80cf002a 0x40be81cb026e 0xc407080070426)) (q (w 0x5f40e58011037a 0x84c07080070002 0x7e0bb8576802b 0x4dc2b680250395) (w 0x844380402181c2 0x3ac3c540238e2a 0x2cc3e787c10eca 0x33c15f83df0046))))) (q (q (q (q (w 0x1c10980150042 0x1a43c540218002 0x8e3e787c10eca 0x1ab440984730f35) (w 0x13405840298842 0x50c06d83b902fe 0xb60a08201144a 0xd645f81950969)) (q (w 0x231a01bc4cd04e5 0x1a7201cc6730532 0x28fa01cc0390532 0x52c01c86ab00ba) (w 0x54c01b816b05be 0x6b40188449037a 0x15b403080250396 0x84c07080070002))) (q (q (w 0xf4a012c021002a 0x150c210804f0a6e 0xdf448240298052 0xa4100802d023e) (w 0x93407c822501ca 0x18418d8153006e 0x72c01881bd0ada 0x40038213003e)) (q (w 0x54012802101c2 0x6401a80b2803f 0x54012831b003e 0x3406e40158842) (w 0x7e00a80dc801b 0x6dc13181ed1979 0x3614a800d018a 0x32010c56d0001)))) (q (q (q (w 0x1c00f8001002a 0x1c540e38704800f 0x400380c0801b 0x15b40d88060800f) (w 0x3dc07a81e3002b 0x7e00080070116 0x2ac2012c4a507bd 0x19bc38380298796)) (q (w 0xb603086730e0a 0xdac09380e708dd 0x1a72018c41b0766 0xb434d86690052) (w 0x40c07280f50062 0x5f40e5808b01ee 0x2e42b6806101c2 0x7c1098011037a))) (q (q (w 0x32014c0070002 0xf12006c0610ce6 0x962016c0bb0976 0x544213814701e2) (w 0x92016c3b3005a 0x254014802d001a 0x15b40e581bd0172 0x403a817d0022)) (q (w 0x22c08180e101ea 0x4600f8213000e 0x3dc027867313c1 0x15b407a808b00c2) (w 0x53400380010022 0x3d4000856d00c2 0x44003808b01ee 0x11ac0eb885a8023))))))) (q (q (q (q (w 0x44060401f9026 0x108400540118002 0x79a005c2bf0056 0x1084088801503f6) (w 0x3d4008800b0056 0x108403b8001000e 0x44402581a88017 0x148c4d78158802b)) (q (w 0x12c0cd80c3021e 0x3d40d5801502de 0x96000821f052a 0x44415f801d0035) (w 0x58c005802b004a 0x1c0008011043e 0x224165839e8037 0x36030800d0d3a))) (q (q (w 0x65c1cb84bf007d 0x1ab447f8668803b 0x7402880910d36 0x15b4020800d0766) (w 0x9400d830d02de 0x1c07a821f0056 0x3600080110016 0x85c030802700f9)) (q (w 0x6ac00a856d03f6 0x2c14a800701ea 0x1e00680010022 0x840308a3f0639) (w 0x440fa80510032 0x2e003800d0842 0x108400c859d0045 0x34003800b03f6)))) (w 0x42b780010182 0x2e2b08000800f 0x1e0008561000d 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15436628014),(3,13020413998),(5,16711696430),(11,9150620989089882620001),(15,76171477229701771622539293),(23,16107126831),(25,117661637206151),(35,86869606260766),(39,999534),(42,8523359626942741372974),(45,648579372391063567),(48,14362787926),(49,7674777867206542426199),(53,74961924031618763497300014),(61,136349039394862),(65,113810124955694),(66,10671579275),(67,932332544376094855),(70,942190),(79,10671595675),(87,10671579283),(94,15101091951),(96,1892466),(97,12617924778),(98,12617859226),(101,968387730009702535),(112,11611234350),(113,13893034094),(118,14429708334),(123,1458299),(132,932345738851147919),(151,2039922),(167,53199008672186855043457052),(171,873792345753075846),(172,873796743799586950),(175,873793445264703622),(176,873797843311214726),(184,97866870767663),(188,126452091969575),(195,94569476735023),(201,1499250),(204,3691380761),(211,819748601005752435),(213,1139510772894089331),(217,1597563),(223,16107036719),(228,6510280784),(230,103915459821614),(249,15435980847),(262,113812541005870),(268,1040424983082360878),(269,30239724085265),(289,819754100241612915),(293,4464630038075485651000),(309,13825425455),(310,126457662562351),(311,1040431573171953687),(325,932357286340444298),(334,7718363183),(339,1085491219147604110),(382,16107815027),(385,1117019165787865203),(390,132503030833198),(400,544999332425162777),(403,1085462629361762350),(430,8188182575),(437,13691871370),(525,9335169526510873321587),(528,1007731),(580,2080555022),(821,80273610948714),(864,98414411309094),(940,136346555850807),(1033,138552290541679),(1131,123152752181295),(1136,1040445877024571527),(1146,118761685803158),(1202,12214820918),(1264,113261912383542),(1311,47832447049742),(1328,1035908187906162799),(1408,15435948079),(1414,1040445877024710791),(1529,824246153319178382),(1580,113259899117592),(1618,53330072436767),(1638,16644006008),(1659,963853891262038105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x384006c06b0181 0x312008c0070002 0xbf400ac083039a 0x1c00880ed00aa) (w 0x4600080c10002 0x4070821902bd 0x6600380af010a 0x1c0008011001a)) (q (w 0x1a02006c0010ac2 0x4ec00f8133029e 0x204c2a1832118b2 0x6ac030808d13c2) (w 0xc34193807b002a 0x2c076805501c2 0x3b400080550032 0x4060800d000e))) (q (q (w 0x7cc000c0010ade 0x5146528792800f 0x6642b0865f0eb2 0x23428581df00b6) (w 0x2005c0070002 0x1222006c421005e 0x11c003800b04de 0xd72005c4210002)) (q (w 0x2c386850b0842 0x1584003400b8002 0x1e2b680068023 0x56210826b0001) (w 0x200cc56f0015 0x2c071801904da 0x642b78b008033 0x61a005c00b0002)))) (q (q (q (w 0x5c40d3824302d2 0xd0c1d6828a8033 0x1034125401b91c2 0x1c342b087590f82) (w 0x1c0308b0111ae 0x1e000808d0a16 0x15942b780170f21 0x1c000808d0a1e)) (q (w 0x32c0198018800f 0x2c0038003000a 0x19aa003c0150002 0x5e00580af010a) (w 0x5c03f801b1601 0x142c00a8007010a 0x340058001011a 0x18dc10d865c800f))) (q (q (w 0x5e00085610e16 0x197c31c821b0e19 0x4f4000808d0a16 0x2fca00dc00b000e) (w 0x33dc031401d8212 0x1dcc3e0866b0766 0x74046850b037e 0x5400d85710022)) (q (w 0x6e003800b0002 0x1400180190001 0x15bc13640038036 0x6c00180df010e) (w 0x2c09d80010016 0xb940614003800e 0x5640af815702c2 0xc057809f010a))))) (q (q (q (q (w 0xdac15340058016 0x214003841b025a 0x3400a800b0006 0xa7400b40038022) (w 0x1c09e80010aca 0xcc18140118016 0x1fc58683970682 0x44001800b000a)) (q (w 0x54003800d0766 0xe00580070276 0x1b044b240058182 0x13c07b8ccd02f2) (w 0xc000812f1602 0x60018193000a 0xc3c00040038012 0x1e0078000800b))) (q (q (w 0x2004c0130001 0x6cc000400b8622 0x1424007c04f001b 0x46000872f0e8e) (w 0x13c000850b0e8d 0x834008400d801a 0x42006c00d0002 0x4e00580050732)) (q (w 0x2c00880050721 0x3434a8000800b 0x3602880128017 0x23d2002c39b0009) (w 0x7242448407016e 0x3400580010e76 0x28fc37f4005800a 0x1ccc0078a610ade)))) (q (w 0x4006800b000a 0xe0048003000e 0x3c00180bd0001 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h32 h80 h95 h96 h109 h117 h123 h128 h136
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1188,(R u123 Z2206 123),Z3559⟩,⟨Z345,(R u32 Z1401 32),Z2435,(R Z3956 u117 117)⟩,⟨Z632,(R (R u32 (R Z1630 u16 16) 32) u160 160),(R u63 Z2811 63),Z4038⟩,⟨Z950,Z1958,(R u123 Z3100 123),(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1233 u96 96),Z2256,Z3897⟩,⟨(R u65 Z450 65),Z1447,(R u34 (R u18 Z2551 18) 34),Z3974⟩,⟨Z724,(R u98 Z1736 98),Z2898,Z4058⟩,⟨(R u82 Z1011 82),Z2020,Z3177,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1283,(R Z2297 u173 173),Z3917⟩,⟨Z525,(R u32 Z1501 32),(R u123 Z2640 123),Z4000⟩,⟨(R u80 Z816 80),Z1790,Z2965,Z4091⟩,⟨(R Z1074 u117 117),Z2057,(R u63 Z3235 63),(R Z4160 u117 117)⟩⟩,⟨⟨Z314,(R (R Z1364 u59 59) u155 155),Z2370,Z3936⟩,⟨Z556,Z1546,Z2701,Z4021⟩,⟨(R u82 Z903 82),Z1852,(R u127 (R u123 Z3049 123) 127),Z4110⟩,⟨(R Z1151 u151 151),(R u98 Z2154 98),(R u63 Z3272 63),(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1196 32),Z2227,Z3642⟩,⟨Z353,Z1423,(R (R Z2460 u16 16) u176 176),Z3960⟩,⟨Z646,(R u34 (R u1 Z1666 1) 34),(R u63 Z2820 63),Z4043⟩,⟨Z964,(R Z1983 u167 167),Z3112,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1239,Z2262,Z3902⟩,⟨Z491,(R Z1471 u157 157),(R u98 (R u82 Z2583 82) 98),Z3978⟩,⟨(R Z750 u143 143),(R u98 Z1742 98),(R (R Z2907 u119 119) u128 128),Z4062⟩,⟨Z1027,Z2031,(R Z3201 u190 190),Z4147⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1316 82),Z2329,Z3922⟩,⟨Z539,Z1510,Z2656,Z4006⟩,⟨(R (R u80 Z827 80) u96 96),Z1796,Z2992,Z4096⟩,⟨(R u82 Z1103 82),Z2065,(R u63 Z3240 63),Z4164⟩⟩,⟨⟨Z329,(R u123 Z1371 123),(R Z2377 u109 109),Z3940⟩,⟨Z565,(R u63 (R u32 Z1560 32) 63),(R Z2724 u181 181),Z4025⟩,⟨(R u82 Z910 82),(R (R Z1899 u109 109) u117 117),(R u127 (R u123 Z3056 123) 127),(R Z4114 u109 109)⟩,⟨Z1156,(R u98 Z2161 98),Z3318,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1212,Z2232,Z3765⟩,⟨Z406,Z1430,(R u80 Z2479 80),Z3965⟩,⟨Z656,(R u98 (R u65 Z1692 65) 98),(R u63 Z2826 63),Z4047⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),(R u63 Z3127 63),Z4135⟩⟩,⟨⟨(R u1 Z206 1),Z1254,Z2268,(R Z3908 u109 109)⟩,⟨Z504,Z1490,Z2607,Z3984⟩,⟨(R (R Z776 u95 95) u111 111),Z1765,Z2912,Z4081⟩,⟨Z1043,Z2043,Z3223,Z4152⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2333,Z3927⟩,⟨Z544,(R u32 Z1515 32),Z2690,Z4010⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3004,Z4102⟩,⟨(R u82 Z1114 82),Z2089,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u82 Z1114 82)⟩⟩,⟨⟨Z334,(R u123 Z1382 123),(R u63 Z2390 63),Z3945⟩,⟨(R u80 Z610 80),(R u63 Z1569 63),Z2779,(R Z4029 u117 117)⟩,⟨Z917,(R u98 Z1936 98),(R u127 (R u123 Z3063 123) 127),Z4118⟩,⟨(R Z1176 u95 95),Z2174,Z3328,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,Z2250,Z3854⟩,⟨(R u65 Z443 65),(R Z1442 u96 96),Z2511,Z3970⟩,⟨(R Z670 u109 109),(R u98 Z1730 98),Z2869,Z4053⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3137 63),Z4139⟩⟩,⟨⟨(R u65 Z226 65),Z1268,Z2273,(R Z3913 u117 117)⟩,⟨Z518,(R (R Z1497 u95 95) u125 125),(R (R Z2620 u59 59) u179 179),Z3995⟩,⟨(R u80 Z808 80),Z1779,(R (R Z2938 u59 59) u185 185),Z4085⟩,⟨Z1052,Z2051,(R (R Z3227 u125 125) u128 128),Z4156⟩⟩,⟨⟨Z307,Z1337,Z2345,Z3931⟩,⟨Z548,Z1534,Z2695,Z4016⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z3013,Z4106⟩,⟨Z1126,(R Z2115 u109 109),(R u63 (R u32 Z3268 32) 63),Z1126⟩⟩,⟨⟨Z341,Z1394,(R u63 Z2398 63),(R Z3951 u109 109)⟩,⟨Z621,(R u32 Z1617 32),(R Z2800 u117 117),Z4033⟩,⟨Z935,(R u98 Z1943 98),(R (R Z3093 u59 59) u188 188),Z4122⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2195 u59 59) u171 171),Z3495,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1190 32),(R u123 Z2216 123),Z3613⟩,⟨Z346,Z1404,(R Z2456 u176 176),Z3957⟩,⟨Z633,(R (R u32 (R Z1631 u16 16) 32) u160 160),(R u63 Z2814 63),Z4039⟩,⟨Z960,Z1961,(R u123 Z3101 123),(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1234 u96 96),Z2257,Z3899⟩,⟨(R u65 Z452 65),Z1452,(R u34 (R u18 Z2560 18) 34),Z3975⟩,⟨(R (R Z747 u16 16) u143 143),(R u98 Z1737 98),Z2901,Z4059⟩,⟨(R u82 Z1012 82),Z2021,(R Z3198 u190 190),(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1285,(R Z2299 u173 173),Z3918⟩,⟨Z529,(R u32 Z1502 32),(R Z2643 u119 119),Z4003⟩,⟨(R u80 Z818 80),Z1791,Z2966,Z4092⟩,⟨(R Z1075 u117 117),Z2059,(R u63 Z3236 63),(R Z4161 u117 117)⟩⟩,⟨⟨Z315,(R (R Z1366 u59 59) u155 155),Z2371,Z3937⟩,⟨Z557,(R Z1547 u96 96),Z2716,Z4022⟩,⟨(R u82 Z906 82),Z1860,(R u127 (R u123 Z3050 123) 127),Z4111⟩,⟨(R Z1153 u151 151),(R u98 Z2157 98),(R u63 (R u32 Z3273 32) 63),(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1199 32),Z2228,Z3670⟩,⟨(R u80 Z387 80),Z1424,(R (R Z2461 u16 16) u176 176),Z3962⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),(R u63 Z2821 63),Z4044⟩,⟨Z965,(R Z1984 u167 167),(R Z3123 u128 128),(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1247,Z2265,Z3905⟩,⟨Z495,(R Z1473 u157 157),(R u98 (R u82 Z2586 82) 98),Z3979⟩,⟨(R u80 Z751 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2909 u119 119) u128 128),Z4063⟩,⟨Z1032,Z2039,Z3220,Z4148⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1319 82),Z2330,Z3923⟩,⟨Z541,(R u32 Z1512 32),Z2678,(R Z4007 u117 117)⟩,⟨(R (R u80 Z829 80) u96 96),Z1798,Z2997,Z4098⟩,⟨(R u82 Z1107 82),Z2076,(R u63 Z3244 63),Z4165⟩⟩,⟨⟨Z331,Z1375,(R Z2380 u109 109),Z3942⟩,⟨(R u80 Z597 80),(R u63 (R u32 Z1562 32) 63),(R Z2726 u181 181),Z4026⟩,⟨(R u82 Z912 82),(R (R Z1903 u109 109) u117 117),(R u127 (R u123 Z3057 123) 127),Z4115⟩,⟨Z1158,(R u98 Z2163 98),Z3324,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1214,Z2233,Z3774⟩,⟨(R u1 Z421 1),Z1436,(R (R Z2482 u111 111) u128 128),Z3967⟩,⟨Z658,(R u98 (R u65 Z1694 65) 98),Z2859,Z4048⟩,⟨(R u18 Z981 18),(R Z2006 u111 111),(R u63 Z3128 63),(R Z4136 u117 117)⟩⟩,⟨⟨(R u1 Z207 1),Z1260,Z2269,Z3909⟩,⟨(R Z506 u66 66),(R Z1494 u95 95),(R (R Z2615 u59 59) u179 179),Z3986⟩,⟨(R u80 Z804 80),Z1769,(R (R Z2933 u59 59) u185 185),Z4082⟩,⟨Z1044,Z2045,(R (R Z3224 u125 125) u128 128),(R Z4153 u117 117)⟩⟩,⟨⟨Z302,(R u82 Z1329 82),Z2337,Z3928⟩,⟨Z545,(R u32 Z1516 32),Z2691,Z4011⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z3007,Z4103⟩,⟨(R u82 Z1115 82),Z2094,(R u63 Z3265 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z335,(R u123 Z1383 123),(R u63 Z2392 63),Z3948⟩,⟨Z615,(R u63 Z1571 63),Z2793,Z4030⟩,⟨Z922,(R u98 Z1937 98),(R u123 Z3068 123),(R Z4119 u117 117)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2181,Z3488,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1227,Z2252,Z3866⟩,⟨(R u65 Z446 65),(R Z1443 u96 96),(R Z2537 u117 117),(R Z3971 u109 109)⟩,⟨Z671,(R u98 Z1731 98),(R Z2883 u184 184),Z4054⟩,⟨(R u82 Z1007 82),Z2011,(R u63 Z3138 63),Z4140⟩⟩,⟨⟨(R u65 Z227 65),Z1273,Z2274,Z3914⟩,⟨Z519,(R Z1498 u125 125),(R u123 Z2628 123),Z3996⟩,⟨(R u80 Z810 80),Z1781,(R u123 Z2942 123),Z4086⟩,⟨Z1063,Z2053,(R Z3229 u128 128),Z4157⟩⟩,⟨⟨Z308,Z1341,Z2367,Z3933⟩,⟨Z550,Z1535,Z2696,Z4017⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z3015,Z4107⟩,⟨Z1129,(R u98 Z2145 98),(R u63 Z3269 63),Z1129⟩⟩,⟨⟨Z342,(R u32 Z1395 32),(R u63 Z2399 63),Z3952⟩,⟨Z622,(R (R u32 (R Z1627 u16 16) 32) u160 160),(R Z2802 u117 117),Z4034⟩,⟨Z936,(R u98 Z1948 98),(R (R Z3094 u59 59) u188 188),Z4123⟩,⟨Z1182,(R (R Z2196 u59 59) u171 171),Z3496,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1191 32),(R Z2218 u111 111),Z3632⟩,⟨Z347,(R u32 Z1412 32),(R (R Z2458 u16 16) u176 176),Z3958⟩,⟨Z634,(R (R u32 (R Z1632 u16 16) 32) u160 160),(R u63 Z2815 63),(R Z4040 u109 109)⟩,⟨Z961,(R Z1979 u167 167),(R u123 Z3105 123),(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2259,Z3900⟩,⟨Z455,(R Z1469 u157 157),(R u34 (R u18 Z2561 18) 34),(R Z3976 u117 117)⟩,⟨(R (R Z748 u16 16) u143 143),(R u98 Z1739 98),Z2904,(R Z4060 u117 117)⟩,⟨Z1021,Z2026,(R Z3199 u190 190),Z4145⟩⟩,⟨⟨(R u65 Z238 65),Z1287,(R Z2300 u173 173),Z3919⟩,⟨Z530,(R u32 Z1503 32),Z2647,Z4004⟩,⟨(R u80 Z821 80),Z1794,Z2969,(R Z4093 u117 117)⟩,⟨(R u18 Z1077 18),Z2060,(R u63 Z3238 63),Z4162⟩⟩,⟨⟨Z317,(R (R Z1367 u59 59) u155 155),Z2374,Z3938⟩,⟨Z562,(R Z1552 u96 96),(R Z2721 u181 181),Z4023⟩,⟨(R u82 Z907 82),Z1866,(R u127 (R u123 Z3051 123) 127),Z4112⟩,⟨(R Z1154 u151 151),(R u98 Z2158 98),(R u63 (R u32 Z3274 32) 63),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1202 32),Z2229,Z3706⟩,⟨(R u80 Z399 80),Z1428,(R u80 Z2474 80),Z3963⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),(R u63 Z2823 63),(R Z4045 u117 117)⟩,⟨Z966,Z1991,(R u63 Z3125 63),(R Z4132 u109 109)⟩⟩,⟨⟨(R Z188 u66 66),Z1248,Z2266,Z3906⟩,⟨Z497,Z1478,(R u98 (R u82 Z2587 82) 98),Z3980⟩,⟨(R u80 Z752 80),Z1746,(R (R Z2910 u119 119) u128 128),Z4064⟩,⟨Z1038,Z2040,Z3221,Z4149⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1322 82),Z2331,Z3924⟩,⟨Z542,(R u32 Z1513 32),Z2679,(R Z4008 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2998,Z4099⟩,⟨(R u82 Z1109 82),Z2077,(R u63 Z3245 63),Z4166⟩⟩,⟨⟨Z332,(R u123 Z1376 123),(R u63 Z2385 63),Z3943⟩,⟨(R u80 Z598 80),(R u63 (R u32 Z1563 32) 63),Z2753,Z4027⟩,⟨(R u82 Z914 82),Z1905,(R u127 (R u123 Z3061 123) 127),Z4116⟩,⟨Z1161,Z2166,Z3325,Z1161⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1215,Z2240,Z3810⟩,⟨(R u65 Z437 65),Z1440,Z2488,Z3968⟩,⟨(R Z666 u109 109),(R u98 (R u65 Z1695 65) 98),Z2862,Z4049⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3135 63),Z4137⟩⟩,⟨⟨(R u1 Z211 1),Z1262,Z2270,Z3911⟩,⟨(R Z511 u66 66),(R (R Z1495 u95 95) u125 125),(R (R Z2616 u59 59) u179 179),Z3992⟩,⟨(R u80 Z805 80),Z1777,(R (R Z2934 u59 59) u185 185),(R Z4083 u109 109)⟩,⟨Z1046,Z2046,(R (R Z3225 u125 125) u128 128),Z4154⟩⟩,⟨⟨Z304,(R u82 Z1331 82),Z2339,Z3929⟩,⟨Z546,Z1532,Z2692,Z4012⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),Z3010,(R Z4104 u109 109)⟩,⟨(R u82 Z1120 82),(R Z2111 u109 109),(R u63 Z3266 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z336,(R u123 Z1387 123),(R u63 Z2394 63),Z3949⟩,⟨Z618,(R u63 Z1572 63),Z2794,Z4031⟩,⟨Z924,(R u98 Z1938 98),Z3071,Z4120⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2191 u59 59) u171 171),Z3491,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1229 u96 96),Z2254,Z3895⟩,⟨(R u65 Z447 65),(R Z1445 u96 96),Z2538,Z3972⟩,⟨(R u80 Z713 80),(R u98 Z1732 98),(R Z2884 u184 184),(R Z4055 u109 109)⟩,⟨(R u82 Z1009 82),Z2015,(R u63 Z3139 63),Z4141⟩⟩,⟨⟨(R u65 Z231 65),Z1274,Z2287,Z3915⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),(R u123 Z2629 123),(R Z3997 u109 109)⟩,⟨(R u80 Z812 80),Z1782,(R u123 Z2953 123),Z4089⟩,⟨(R Z1071 u117 117),Z2054,(R u63 Z3232 63),(R Z4158 u117 117)⟩⟩,⟨⟨Z309,Z1349,Z2368,Z3934⟩,⟨Z551,Z1536,Z2697,Z4018⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z3016,Z4108⟩,⟨Z1132,(R u98 Z2148 98),(R u63 Z3270 63),Z1132⟩⟩,⟨⟨Z343,(R u32 Z1399 32),(R u63 Z2401 63),Z3954⟩,⟨Z628,(R (R u32 Z1628 32) u160 160),(R Z2804 u117 117),Z4036⟩,⟨Z948,(R u98 Z1950 98),(R (R Z3096 u59 59) u188 188),(R Z4124 u109 109)⟩,⟨(R u32 Z1184 32),(R u123 Z2204 123),Z3521,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1192,Z2223,Z3639⟩,⟨Z349,(R u32 Z1413 32),(R (R Z2459 u16 16) u176 176),Z3959⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),(R u63 Z2817 63),Z4041⟩,⟨Z962,(R Z1982 u167 167),Z3111,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1236,Z2261,Z3901⟩,⟨Z486,(R Z1470 u157 157),(R u98 (R u82 Z2577 82) 98),Z3977⟩,⟨(R (R Z749 u16 16) u143 143),(R u98 Z1740 98),(R (R Z2906 u119 119) u128 128),Z4061⟩,⟨Z1023,Z2029,(R Z3200 u190 190),Z4146⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1297 18),(R Z2302 u173 173),Z3921⟩,⟨Z531,(R u32 Z1504 32),Z2652,Z4005⟩,⟨(R (R u80 Z824 80) u96 96),Z1795,Z2991,(R Z4094 u117 117)⟩,⟨(R u18 Z1083 18),Z2064,(R u63 Z3239 63),Z4163⟩⟩,⟨⟨Z320,Z1369,Z2375,Z3939⟩,⟨Z564,(R u63 (R u32 Z1557 32) 63),(R Z2722 u181 181),(R Z4024 u109 109)⟩,⟨(R u82 Z909 82),Z1875,(R u127 (R u123 Z3055 123) 127),Z4113⟩,⟨(R Z1155 u151 151),(R u98 Z2160 98),Z3317,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1211,Z2230,Z3756⟩,⟨Z402,Z1429,(R u80 Z2476 80),Z3964⟩,⟨Z652,(R u98 (R u65 Z1689 65) 98),(R u63 Z2824 63),Z4046⟩,⟨Z967,Z1997,(R u63 Z3126 63),Z4134⟩⟩,⟨⟨Z194,Z1251,Z2267,Z3907⟩,⟨Z498,Z1481,Z2594,Z3982⟩,⟨(R u80 Z755 80),Z1763,(R Z2911 u128 128),Z4080⟩,⟨Z1039,Z2042,Z3222,Z4150⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1323 82),Z2332,Z3926⟩,⟨Z543,(R u32 Z1514 32),Z2680,Z4009⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z3003,Z4100⟩,⟨(R u82 Z1113 82),Z2083,(R u63 Z3246 63),Z4167⟩⟩,⟨⟨Z333,Z1381,(R u63 Z2388 63),Z3944⟩,⟨(R u80 Z608 80),(R u63 Z1566 63),Z2755,Z4028⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R u127 (R u123 Z3062 123) 127),Z4117⟩,⟨Z1167,Z2170,Z3327,Z1167⟩⟩⟩,⟨⟨⟨Z88,Z1218,Z2242,Z3848⟩,⟨(R u65 Z440 65),(R Z1441 u96 96),Z2499,Z3969⟩,⟨(R Z669 u109 109),(R u34 (R Z1729 u2 2) 34),Z2866,Z4052⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3136 63),Z4138⟩⟩,⟨⟨(R u65 Z221 65),Z1267,Z2272,Z3912⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),(R (R Z2619 u59 59) u179 179),Z3994⟩,⟨(R u80 Z807 80),Z1778,(R (R Z2935 u59 59) u185 185),(R Z4084 u109 109)⟩,⟨Z1051,Z2047,(R (R Z3226 u125 125) u128 128),Z4155⟩⟩,⟨⟨Z305,(R u82 Z1332 82),Z2342,(R Z3930 u109 109)⟩,⟨Z547,Z1533,Z2693,Z4014⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),Z3012,Z4105⟩,⟨(R u82 Z1121 82),(R Z2112 u109 109),(R u63 Z3267 63),(R u82 Z1121 82)⟩⟩,⟨⟨Z340,(R Z1388 u95 95),(R u63 Z2396 63),Z3950⟩,⟨Z619,(R u63 Z1573 63),Z2799,Z4032⟩,⟨Z926,(R u98 Z1942 98),(R (R Z3092 u59 59) u188 188),Z4121⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2193 u59 59) u171 171),Z3493,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1232 u96 96),Z2255,Z3896⟩,⟨(R u65 Z449 65),(R Z1446 u96 96),(R Z2539 u117 117),Z3973⟩,⟨Z722,(R u98 Z1735 98),Z2897,Z4056⟩,⟨(R u82 Z1010 82),Z2019,(R u63 Z3140 63),Z4142⟩⟩,⟨⟨(R u65 Z232 65),Z1280,Z2295,Z3916⟩,⟨Z524,Z1500,Z2630,(R Z3998 u109 109)⟩,⟨(R u80 Z814 80),Z1789,(R Z2963 u125 125),Z4090⟩,⟨(R Z1072 u117 117),Z2056,(R u63 Z3234 63),(R Z4159 u117 117)⟩⟩,⟨⟨Z310,(R (R Z1363 u59 59) u155 155),Z2369,(R Z3935 u117 117)⟩,⟨Z555,Z1545,Z2699,Z4020⟩,⟨(R u82 Z902 82),Z1850,(R u127 (R u123 Z3045 123) 127),(R Z4109 u117 117)⟩,⟨Z1139,(R u98 Z2151 98),(R u63 (R u32 Z3271 32) 63),Z1139⟩⟩,⟨⟨Z344,(R u32 Z1400 32),(R u63 Z2402 63),Z3955⟩,⟨Z630,(R (R u32 (R Z1629 u16 16) 32) u160 160),(R u63 Z2808 63),Z4037⟩,⟨Z949,Z1955,(R u123 Z3099 123),(R Z4125 u109 109)⟩,⟨(R u32 Z1187 32),Z2205,Z3524,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
