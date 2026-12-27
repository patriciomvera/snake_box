import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8120639513) (lf 1135043461982863572) (lf 141838208024582)) (node (lf 14161240211) (lf 869298094524989600) (lf 117657408552976) (lf 14161240211)) (node (lf 423355959239426062) (lf 16443449557) (lf 423355959239426062) (lf 423355959239426062)) (node (lf 15906349229) (lf 136904835915945) (lf 15906349229) (lf 15906349229))) (node (node (lf 110512261243017) (lf 12685107379) (lf 136905641238745) (lf 110512261243017)) (node (lf 118208171548823) (lf 13490512009) (lf 136349911810076) (lf 118208171548823)) (node (lf 35736342732817) (lf 1777753) (lf 35736342732817) (lf 35736342732817)) (node (lf 62126769446929) (lf 1941613) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 112710479126669) (lf 106115557187741) (lf 139104664395965) (lf 112710479126669)) (node (lf 7969714099905612644488) (lf 14832771277) (lf 131953878499386) (lf 7969714099905612644488)) (node (lf 6912598055) (lf 14765605018) (lf 6912598055) (lf 6912598055)) (node (lf 8855301943827497320616) (lf 7449927727) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 783713206245908614) (lf 9298010295745849426076) (lf 8658067577) (lf 783713206245908614)) (node (lf 12550627475) (lf 1728595) (lf 2031736) (lf 12550627475)) (node (lf 1400875) (lf 1892455) (lf 1400875) (lf 1400875)) (node (lf 12416622741) (lf 4501537041969656250418) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 9799024774) (lf 106115288604825) (lf 1135043461982617780) (lf 9799024774)) (node (lf 117108257235091) (lf 14228750536) (lf 102264782405656) (lf 117108257235091)) (node (lf 10671579287) (lf 9003002018649834406036) (lf 10671579287) (lf 10671579287)) (node (lf 495422350444281894) (lf 136904835670185) (lf 495422350444281894) (lf 495422350444281894))) (node (node (lf 11476770955) (lf 12550824107) (lf 136905574121656) (lf 11476770955)) (node (lf 711652314142883974) (lf 15638143177) (lf 117658348077086) (lf 711652314142883974)) (node (lf 106113677910169) (lf 119311441666201) (lf 106113677910169) (lf 106113677910169)) (node (lf 97318524493969) (lf 16980484301) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 1171471) (lf 103916399599773) (lf 139104597278908) (lf 1171471)) (node (lf 1269787) (lf 14832738445) (lf 117660629778496) (lf 1269787)) (node (lf 126455515512999) (lf 14832803997) (lf 126455515512999) (lf 126455515512999)) (node (lf 7718002739) (lf 4722875450107657584688) (lf 7718002739) (lf 7718002739))) (node (node (lf 7674566190327676371080) (lf 1532079) (lf 8658034753) (lf 7674566190327676371080)) (node (lf 103914386186389) (lf 16309199059) (lf 136354877866086) (lf 103914386186389)) (node (lf 12550774955) (lf 4353927053985891008550) (lf 12550774955) (lf 12550774955)) (node (lf 9002857885867424759956) (lf 133605831098546) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 13355835527) (lf 864792845361676440) (lf 991351) (lf 13355835527)) (node (lf 954862087519248530) (lf 118210990497927) (lf 126454038577176) (lf 954862087519248530)) (node (lf 1318945) (lf 4353854988144777674774) (lf 1318945) (lf 1318945)) (node (lf 11879702695) (lf 1117024664621220008) (lf 11879702695) (lf 11879702695))) (node (node (lf 13624369291) (lf 1548349) (lf 8389615731) (lf 13624369291)) (node (lf 101715094462613) (lf 1663051) (lf 136350046027806) (lf 101715094462613)) (node (lf 106113677861009) (lf 1117012018962530504) (lf 106113677861009) (lf 106113677861009)) (node (lf 106114751766673) (lf 139104396091565) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 3154239499) (lf 139101174472885) (lf 1056879) (lf 3154239499)) (node (lf 102814874558611) (lf 1712209) (lf 136352327729216) (lf 102814874558611)) (node (lf 12416524455) (lf 139103053717661) (lf 12416524455) (lf 12416524455)) (node (lf 102266662445202) (lf 132506990739664) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 7674638256168252833928) (lf 1581121) (lf 3178789) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 133605092909203) (lf 136355683172466) (lf 6936696433977169445004)) (node (lf 4094009387) (lf 127558852591782) (lf 4094009387) (lf 4094009387)) (node (lf 64874944544790) (lf 136905641320661) (lf 64874944544790) (lf 64874944544790)))) (node (node (node (lf 7305658333200028598407) (lf 67624059232307) (lf 7986798679) (lf 7305658333200028598407)) (node (lf 5838659603) (lf 126457260597382) (lf 102265050841116) (lf 5838659603)) (node (lf 18144022437905) (lf 118761685926086) (lf 18144022437905) (lf 18144022437905)) (node (lf 35737416622097) (lf 15839543466) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 95117487743115) (lf 68723839311925) (lf 4722929499901061201980) (lf 95117487743115)) (node (lf 119307280490633) (lf 14027432139) (lf 131953073193006) (lf 119307280490633)) (node (lf 1482921) (lf 14832722075) (lf 1482921) (lf 1482921)) (node (lf 132504104607913) (lf 7584211047) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 87420906365063) (lf 139100905971869) (lf 1007711) (lf 87420906365063)) (node (lf 12550643867) (lf 131955422757064) (lf 136353804124246) (lf 12550643867)) (node (lf 15637815465) (lf 778271) (lf 15637815465) (lf 15637815465)) (node (lf 12685058227) (lf 1085497268139327664) (lf 12685058227) (lf 12685058227))) (node (node (lf 10403111059) (lf 576496490189815840) (lf 3187075) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 14832804051) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 136905372803303) (lf 12685025453) (lf 12685025453)) (node (lf 4362543157) (lf 134706483601589) (lf 4362543157) (lf 4362543157))))) (node (node (node (node (lf 1138823) (lf 106115288703129) (lf 1135043461982863540) (lf 1138823)) (node (lf 14161436819) (lf 1679561) (lf 1179664) (lf 14161436819)) (node (lf 423355409148067854) (lf 16443482325) (lf 423355409148067854) (lf 423355409148067854)) (node (lf 15906218125) (lf 136905372803273) (lf 15906218125) (lf 15906218125))) (node (node (lf 900812294115631238) (lf 12685107371) (lf 136905641238713) (lf 900812294115631238)) (node (lf 118207768879239) (lf 14564335817) (lf 138548935098396) (lf 118207768879239)) (node (lf 35736342700049) (lf 136903762043093) (lf 35736342700049) (lf 35736342700049)) (node (lf 91882494582086001678942224) (lf 16980517101) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 112711552868493) (lf 139101174472891) (lf 139104127525053) (lf 112711552868493)) (node (lf 7969822186296669536392) (lf 15906513101) (lf 133053390143546) (lf 7969822186296669536392)) (node (lf 127004935774343) (lf 14094516378) (lf 127004935774343) (lf 127004935774343)) (node (lf 8855234388183685070992) (lf 909359) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 783713206178758790) (lf 1581243) (lf 8658067569) (lf 783713206178758790)) (node (lf 12550627467) (lf 14430150867) (lf 2064508) (lf 12550627467)) (node (lf 32438747504683) (lf 4353927054535982596166) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443187381) (lf 134156727894226) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 13355786375) (lf 136902151184553) (lf 8121147507) (lf 13355786375)) (node (lf 99516339658901) (lf 1630279) (lf 105563317338136) (lf 99516339658901)) (node (lf 10671579279) (lf 1761367) (lf 10671579279) (lf 10671579279)) (node (lf 495422350444281870) (lf 1117024664621465800) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 11476787339) (lf 12550824091) (lf 136905573990584) (lf 11476787339)) (node (lf 963853893275631750) (lf 14564270217) (lf 1294366) (lf 963853893275631750)) (node (lf 88521223381137) (lf 136903762043033) (lf 88521223381137) (lf 88521223381137)) (node (lf 132503030849705) (lf 16980484269) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 25840603766799) (lf 139100906021037) (lf 139104060407996) (lf 25840603766799)) (node (lf 32437673631771) (lf 15906480269) (lf 1572928) (lf 32437673631771)) (node (lf 126455515504774) (lf 16980353229) (lf 126455515504774) (lf 126455515504774)) (node (lf 102816485367955) (lf 132507057856721) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 7674638247921714299016) (lf 1532063) (lf 8657969217) (lf 7674638247921714299016)) (node (lf 103914386137229) (lf 14295916691) (lf 138553901154406) (lf 103914386137229)) (node (lf 11745452171) (lf 128108608643271) (lf 11745452171) (lf 11745452171)) (node (lf 3825524759) (lf 2007157) (lf 3825524759) (lf 3825524759)))) (node (node (node (lf 11208417415) (lf 1116998273120764072) (lf 7986896999) (lf 11208417415)) (node (lf 1237015) (lf 127007083520135) (lf 131951596797976) (lf 1237015)) (node (lf 18144022470681) (lf 4353854987594686316566) (lf 18144022470681) (lf 18144022470681)) (node (lf 1450033) (lf 15906660555) (lf 1450033) (lf 1450033))) (node (node (lf 13624500363) (lf 35738222026781) (lf 8389615675) (lf 13624500363)) (node (lf 119307280507029) (lf 1679563) (lf 138549069316126) (lf 119307280507029)) (node (lf 864779649745649808) (lf 977398781112287384) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 132504104607917) (lf 132507057627309) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 3154239495) (lf 106115557073053) (lf 1056863) (lf 3154239495)) (node (lf 10537361555) (lf 7583965201) (lf 138551351017536) (lf 10537361555)) (node (lf 11342766217) (lf 139103053652125) (lf 11342766217) (lf 11342766217)) (node (lf 133052988022930) (lf 132506990739632) (lf 133052988022930) (lf 133052988022930))) (node (node (lf 10134659219) (lf 576496490458316848) (lf 3195173) (lf 10134659219)) (node (lf 8117288054694580748428) (lf 16309182611) (lf 138554706460786) (lf 8117288054694580748428)) (node (lf 11879686315) (lf 127008761233574) (lf 11879686315) (lf 11879686315)) (node (lf 64874944446486) (lf 136905641320629) (lf 64874944446486) (lf 64874944446486)))) (node (node (node (lf 84122371432583) (lf 67624059232283) (lf 974951) (lf 84122371432583)) (node (lf 5838725143) (lf 14027399367) (lf 105563585773596) (lf 5838725143)) (node (lf 35736342749209) (lf 118761685926038) (lf 35736342749209) (lf 35736342749209)) (node (lf 62126769446959) (lf 15839346858) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 95118293049483) (lf 68723839311917) (lf 4722929499900524331068) (lf 95118293049483)) (node (lf 119309428007061) (lf 14832738507) (lf 105565599039546) (lf 119309428007061)) (node (lf 1482925) (lf 14765670602) (lf 1482925) (lf 1482925)) (node (lf 132503030800529) (lf 925807) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 96216999387271) (lf 139100905906333) (lf 974943) (lf 96216999387271)) (node (lf 10671579283) (lf 114912656949392) (lf 1884262) (lf 10671579283)) (node (lf 15637881001) (lf 1859683) (lf 15637881001) (lf 15637881001)) (node (lf 12148170901) (lf 1990771) (lf 12148170901) (lf 12148170901))) (node (node (lf 12013723795) (lf 12953559225) (lf 3219847) (lf 12013723795)) (node (lf 1302559) (lf 16443416787) (lf 1302559) (lf 1302559)) (node (lf 11879686285) (lf 132506789404873) (lf 11879686285) (lf 11879686285)) (node (lf 4362543145) (lf 139104933028053) (lf 4362543145) (lf 4362543145))))) (node (node (node (node (lf 1204359) (lf 136902151184565) (lf 1117027414004367540) (lf 1204359)) (node (lf 7748434236364146507923) (lf 1745097) (lf 136349106503696) (lf 7748434236364146507923)) (node (lf 10805829787) (lf 14832803989) (lf 10805829787) (lf 10805829787)) (node (lf 8707709976289488486540) (lf 136905372803241) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 2885804043) (lf 12685107355) (lf 136905641107641) (lf 2885804043)) (node (lf 118208171532435) (lf 15638077641) (lf 102265185058846) (lf 118208171532435)) (node (lf 88521357631633) (lf 119311441764505) (lf 88521357631633) (lf 88521357631633)) (node (lf 106114751783085) (lf 16175177933) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 918828891648401546) (lf 103916399665309) (lf 139104597410012) (lf 918828891648401546)) (node (lf 7969822190145161576584) (lf 14027432077) (lf 136351925076026) (lf 7969822190145161576584)) (node (lf 127005338427527) (lf 1810525) (lf 127005338427527) (lf 127005338427527)) (node (lf 1466419) (lf 1974385) (lf 1466419) (lf 1466419))) (node (node (lf 1187857) (lf 1581231) (lf 8658067521) (lf 1187857)) (node (lf 6862900449933387776138) (lf 133605092925651) (lf 131956831289446) (lf 6862900449933387776138)) (node (lf 1342104577746755594) (lf 4353927054535982596134) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 12685058197) (lf 134156727894194) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 10134610055) (lf 136902151184537) (lf 8121147495) (lf 10134610055)) (node (lf 117108525703317) (lf 6912925767) (lf 117657945423896) (lf 117108525703317)) (node (lf 10671546511) (lf 4353854988144777773126) (lf 10671546511) (lf 10671546511)) (node (lf 495422350444249102) (lf 1080992019110232232) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 13624270987) (lf 12550758555) (lf 136904768684216) (lf 13624270987)) (node (lf 963857191810515078) (lf 15638012041) (lf 126454441230366) (lf 963857191810515078)) (node (lf 106113677893785) (lf 136903762026649) (lf 106113677893785) (lf 106113677893785)) (node (lf 106114751783057) (lf 15906480301) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 2080514063) (lf 139100906021021) (lf 1056891) (lf 2080514063)) (node (lf 87421711769739) (lf 495447641426575430) (lf 126456722931776) (lf 87421711769739)) (node (lf 7046832169) (lf 14832738461) (lf 7046832169) (lf 7046832169)) (node (lf 133603213615283) (lf 132507057856689) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 7674638256168252850316) (lf 1433759) (lf 3162371) (lf 7674638256168252850316)) (node (lf 121506572181645) (lf 16309215443) (lf 136355548954736) (lf 121506572181645)) (node (lf 12550758539) (lf 127558852821190) (lf 12550758539) (lf 12550758539)) (node (lf 7986421799) (lf 68727597867123) (lf 7986421799) (lf 7986421799)))) (node (node (node (lf 13355901063) (lf 1116994424494424216) (lf 7986896983) (lf 13355901063)) (node (lf 2080579607) (lf 127008023044231) (lf 136349643374616) (lf 2080579607)) (node (lf 18144022470673) (lf 119311441748167) (lf 18144022470673) (lf 18144022470673)) (node (lf 35737416622125) (lf 15906463915) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 7453250302387237781643) (lf 68723839311931) (lf 8255332411) (lf 7453250302387237781643)) (node (lf 101715094462601) (lf 13758980235) (lf 1425454) (lf 101715094462601)) (node (lf 160532187676712) (lf 14832787659) (lf 160532187676712) (lf 160532187676712)) (node (lf 132503030833297) (lf 139104127393965) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 3154370575) (lf 139101174472877) (lf 1007735) (lf 3154370575)) (node (lf 102814874558603) (lf 132505178579089) (lf 1753174) (lf 102814874558603)) (node (lf 15637749927) (lf 778327) (lf 15637749927) (lf 15637749927)) (node (lf 133053390676114) (lf 132506990543024) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 10403094675) (lf 576496490458316832) (lf 3162411) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 1089988771796639890) (lf 138555109113976) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 1908841) (lf 12684992683) (lf 12684992683)) (node (lf 64874541793302) (lf 139104664576213) (lf 64874541793302) (lf 64874541793302)))) (node (node (node (lf 92919001391241) (lf 67623924949019) (lf 974935) (lf 92919001391241)) (node (lf 87421443301523) (lf 14564270279) (lf 1277980) (lf 87421443301523)) (node (lf 35736342749201) (lf 118761685827734) (lf 35736342749201) (lf 35736342749201)) (node (lf 62125695688721) (lf 129757540335786) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 112710479093899) (lf 68723839311901) (lf 139104664527069) (lf 112710479093899)) (node (lf 119309428007049) (lf 15906480331) (lf 1523770) (lf 119309428007049)) (node (lf 12081004712) (lf 120960373571738) (lf 12081004712) (lf 12081004712)) (node (lf 132504104607889) (lf 7584210991) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 783705509597364358) (lf 7084401006900703232156) (lf 909407) (lf 783705509597364358)) (node (lf 10671579275) (lf 131955422757008) (lf 1966192) (lf 10671579275)) (node (lf 15637749897) (lf 16309346531) (lf 15637749897) (lf 15637749897)) (node (lf 16443154611) (lf 4501537042520553046066) (lf 16443154611) (lf 16443154611))) (node (node (lf 14161207443) (lf 12953559217) (lf 86871082516496) (lf 14161207443)) (node (lf 423355959239458838) (lf 14295916693) (lf 423355959239458838) (lf 423355959239458838)) (node (lf 15906250925) (lf 132506789404841) (lf 15906250925) (lf 15906250925)) (node (lf 4362543129) (lf 139104933028021) (lf 4362543129) (lf 4362543129))))) (node (node (node (node (lf 1204363) (lf 136901614280857) (lf 1135041812513849524) (lf 1204363)) (node (lf 86321931657363) (lf 1745101) (lf 86871619387416) (lf 86321931657363)) (node (lf 10805829783) (lf 16443416725) (lf 10805829783) (lf 10805829783)) (node (lf 1433647) (lf 132506789159081) (lf 1433647) (lf 1433647))) (node (node (lf 10403029131) (lf 103916399648939) (lf 136905574121688) (lf 10403029131)) (node (lf 118208171532423) (lf 14027399305) (lf 105563719991326) (lf 118208171532423)) (node (lf 88521357598865) (lf 136903762043081) (lf 88521357598865) (lf 88521357598865)) (node (lf 132503030849709) (lf 16175177901) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 918828892453707914) (lf 139100906021045) (lf 139104597409980) (lf 918828892453707914)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 138550948364346) (lf 7969822190145161560200)) (node (lf 95668787273862) (lf 16980353237) (lf 95668787273862) (lf 95668787273862)) (node (lf 3959840787) (lf 4722875450107926216752) (lf 3959840787) (lf 3959840787))) (node (node (lf 6493974569610265067656) (lf 1581215) (lf 8658034801) (lf 6493974569610265067656)) (node (lf 86322065875085) (lf 118211795902611) (lf 133056342933606) (lf 86322065875085)) (node (lf 102815948431499) (lf 4353927054535982366758) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443220149) (lf 134156727763122) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 11208351879) (lf 136901614182553) (lf 8121147479) (lf 11208351879)) (node (lf 954862087250813074) (lf 127008023060679) (lf 1245208) (lf 954862087250813074)) (node (lf 720663361889681550) (lf 4353854988144777773078) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11879702699) (lf 1117020816129196200) (lf 11879702699) (lf 11879702699))) (node (node (lf 11476885643) (lf 846779546229620890) (lf 1121530463204868280) (lf 11476885643)) (node (lf 84122774184073) (lf 8560262142083443769480) (lf 131951999451166) (lf 84122774184073)) (node (lf 106113677893777) (lf 136903761928345) (lf 106113677893777) (lf 106113677893777)) (node (lf 132503030849681) (lf 139104396091597) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 3154255887) (lf 106115557138589) (lf 1056887) (lf 3154255887)) (node (lf 10671595675) (lf 495447641426542606) (lf 131954281152576) (lf 10671595675)) (node (lf 11879653543) (lf 16980353181) (lf 11879653543) (lf 11879653543)) (node (lf 133603213598867) (lf 132507057660081) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 7674638256168252850312) (lf 105565599940766) (lf 3187075) (lf 7674638256168252850312)) (node (lf 121508719730837) (lf 14430134419) (lf 138554572243056) (lf 121508719730837)) (node (lf 837765199746654346) (lf 127558852821158) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 64874944544806) (lf 139104933028083) (lf 64874944544806) (lf 64874944544806)))) (node (node (node (lf 13356032135) (lf 1531963) (lf 974963) (lf 13356032135)) (node (lf 5838675991) (lf 117661167575174) (lf 138548666662936) (lf 5838675991)) (node (lf 35736342749213) (lf 118211661586583) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737416622121) (lf 15839543498) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 86321394720907) (lf 68723570860061) (lf 2072701) (lf 86321394720907)) (node (lf 101715094446217) (lf 1663115) (lf 126455514972206) (lf 101715094446217)) (node (lf 1417385) (lf 14832787611) (lf 1417385) (lf 1417385)) (node (lf 106114751733905) (lf 1135039063399170220) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 87420906365067) (lf 139101174472861) (lf 1007727) (lf 87420906365067)) (node (lf 10537361547) (lf 132505178546321) (lf 126458199326806) (lf 10537361547)) (node (lf 12416589993) (lf 6376054815) (lf 12416589993) (lf 12416589993)) (node (lf 12416622771) (lf 132506722107568) (lf 12416622771) (lf 12416622771))) (node (node (lf 14161191059) (lf 576496490458251296) (lf 3211569) (lf 14161191059)) (node (lf 8117414157133615939724) (lf 14564368595) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906218155) (lf 66528037642343) (lf 15906218155) (lf 15906218155)) (node (lf 1515577) (lf 139104664576181) (lf 1515577) (lf 1515577)))) (node (node (node (lf 110511187435657) (lf 549472143847866394) (lf 4722911483303528562744) (lf 110511187435657)) (node (lf 118207768879251) (lf 15638012103) (lf 126454307012636) (lf 118207768879251)) (node (lf 35736342732825) (lf 118211594469526) (lf 35736342732825) (lf 35736342732825)) (node (lf 62126769446953) (lf 15168258218) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 95118293082253) (lf 106115557187757) (lf 139104664527037) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 13758980237) (lf 126456320278586) (lf 6789122479188201341064)) (node (lf 1368103) (lf 14765670554) (lf 1368103) (lf 1368103)) (node (lf 7084346957107568115856) (lf 909415) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 783713206245908618) (lf 9298023808194401697964) (lf 576527830432464990) (lf 783713206245908618)) (node (lf 12550660251) (lf 131955422724240) (lf 1982578) (lf 12550660251)) (node (lf 8560118009301034123400) (lf 16242229475) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12685090997) (lf 4501537042520552914994) (lf 12685090997) (lf 12685090997))) (node (node (lf 12013756563) (lf 12953526449) (lf 102264245534736) (lf 12013756563)) (node (lf 423355959239458830) (lf 14832836821) (lf 423355959239458830) (lf 423355959239458830)) (node (lf 12684992653) (lf 136904835915977) (lf 12684992653) (lf 12684992653)) (node (lf 8120705081) (lf 136905641074869) (lf 8120705081) (lf 8120705081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2227bc2ed0631 0xef425b44f98546 0xf0425c44b789ca 0xda225bc4b70772) (w 0xddc27044b98282 0xd741b644fb89b6 0x13fe194828889fb 0x117a0d0c1a10791)) (q (w 0x7fc0f743b98772 0x140615c84f883df 0x9e2281c1410311 0x28c18e45058336) (w 0x103420784d68a0f 0x13a420c84d8881f 0x104426c44d7881e 0x106c27444d9883a))) (q (q (w 0x47424145098822 0x73e0e78008823b 0x1022139c23504e5 0x66c0c4450b83c6) (w 0xa6c151831c8a1b 0x144604a81008a1f 0xf42289c1d703a1 0xcac21645158746)) (q (w 0x14661f783e68a2f 0x2228dc3a3072d 0x138a28ec0d301ae 0xc9427f451f88ca) (w 0x14861aa84d489ff 0x148e1ac83550951 0xa22264c41d0991 0xcac21545258696)))) (q (q (q (w 0x132c0ff84e08a4f 0x10e621884388a53 0xcfa295c3bb099d 0xfbc215452d80fa) (w 0x14c620884e08a5f 0xe62299c07f0011 0xfbc213453586ba 0x14e623084e08a6f)) (q (w 0xf5229dc46709c1 0x11a4270453d875e 0x3bc048453f8996 0x128a182c1e5060a) (w 0x3ca2a0c2350466 0xb9c18d4543869a 0x5541eb4545864a 0xa941c74547829e))) (q (q (w 0x127a2a4c3d507a6 0x127e25f84ad0196 0xf5a29dc53b09b9 0xaba2a5c2a30552) (w 0x6041cd454d86f6 0x4ec10a454f82ea 0x72410f4215826e 0xa401580668aa3)) (q (w 0x4dc09d82128053 0x154e0ab81be8057 0xf720a4c1510291 0x56c15745558392) (w 0x15660e481f48aaf 0x6237846d0001 0x7ca236c0db0011 0x7fc24a446f827e))))) (q (q (q (q (w 0x37c19f449583fa 0xbc018839e81bf 0x804094848e8ab7 0xb6a094c4e10a52) (w 0x15761e983d5054a 0xe622afc1ff04f1 0xfac1ee45618746 0x15961ac84aa8ac7)) (q (w 0x11122b3c23304e9 0x7fc25345698746 0x14961a385248ad7 0xbbc1a1456d8676) (w 0x5040c640e181c2 0x15c60e481f08adf 0x11222b9c09303e5 0x79c222457587d6))) (q (q (w 0x11741b445778896 0x15e61bd83d086d3 0x13422bdc3030895 0xbb41a1457d8402) (w 0x126e11b849a8aff 0xc6a2c0c2ff0511 0x161614c8583853a 0xf441ea8159071d)) (q (w 0x162618082888b0f 0x162e14482ff067d 0xcfa2c6c29d0511 0x78c203458f8576) (w 0xe322c8c427085a 0x164e213842b02b6 0x165601d825301e1 0x7d22cbc3010889)))) (q (q (q (w 0x114c13c45998282 0x1676176831a8b37 0x167e1a582b30681 0xf8a283c4ff0a0d) (w 0x1686174833f0606 0x9d22d1c23304ed 0x56c21545a5889a 0x160c18f45a7884e)) (q (w 0x163e2c783428b07 0xdc22d4c235043d 0xf8a2d5c2a50536 0x60422245ad86ba) (w 0x16c623482748b5f 0xf5a2d9c1b907a5 0x13407f45b586f2 0x16e61e1845e8b6f))) (q (q (w 0xc422ddc3a9072d 0x26c07e45bd8136 0x1706219845e8b7f 0x109a2e1c01b017d) (w 0xa6418c43cb8796 0xc6400a831a8533 0x10b214cc2990b8b 0x171e1c0836f02a2)) (q (w 0xdb41b78017052d 0x172e1bc84268b93 0x11122e6c2e90511 0xacc19d45cf87de) (w 0xfa40ee84088ba3 0x26c0f845d387c6 0x38e07183428bab 0x11121b1c28d06c5)))))) (q (q (q (q (q (w 0xacc14445d7868e 0x176e1bc83d08bb3 0x15922a2c09f0a89 0x10cc2d441298252) (w 0x16de1ac85b68b53 0x117a2dec41d0b79 0x11c409a45dd883a 0x4d6239813488e3)) (q (w 0x4d2239c47908e9 0x1194139413588f6 0x7be20881ee84e7 0x143223ac3570b7d) (w 0xd5c2de4479877a 0x143616383d488f7 0xfa22dec23504ed 0x172a2dfc3e505f6))) (q (q (w 0x104422f45df87e2 0x178e049810e8bc3 0x11222f2c09b0201 0x5dc1db45e785f6) (w 0x17ae04981008bd3 0x11122f6c1df0279 0xb8418d45ef87f6 0x17ce0f3844a8be3)) (q (w 0x23a2fac1e70809 0x1d607c80f700ea 0x112a047c011063d 0xc6a2fac4450bea) (w 0xd4c14445f78142 0xbfc2cb435186a2 0x17e61bd836c8b2f 0xd6c1ee45fb851e)))) (q (q (q (w 0x17fe147836c8bfb 0x17ea300c28f0639 0xa6c1e845fb86ba 0xa941e94603853e) (w 0x28418e460587aa 0x174e1ae85d28c0f 0xf92304c35d072d 0xacc1cb460b87ee)) (q (w 0x4f2307c3a50c1b 0x28c18f4611849e 0xafe15f80688c27 0x5ba30ac1bd0501) (w 0x35c2bf461782ea 0x186e0ee81d08c33 0x18761b9829f06dd 0xc72112c2250895))) (q (q (w 0x180c18c461f852a 0xa8c15485148c43 0x18861d186210c47 0x18961fb81cd07c9) (w 0x189e1a0808105e9 0x17d22f8c0930be1 0x1cc04845f5875e 0xa22314c0c5018e)) (q (w 0x17a2315c34d0692 0x17a61cb839f058e 0x51a30fc0a70c3d 0xebc222462d802e) (w 0xdbc316836c8c5f 0x172c17d85908c5b 0x171c316463186f2 0xe9416a83d08c67))))) (q (q (q (q (w 0x18de1c182888c6b 0x18e619383230511 0xe7c1d6802f02dd 0xdfc2ff43ad872e) (w 0xdb414e85c88bff 0xcbc19682888c77 0x172c18185908c7b 0xb0427c463f86f2)) (q (w 0xe0c2c844f985fe 0x189c19d4641850a 0x190e106842c8c4f 0x112a322c0d3067d) (w 0xacc2dd464784ae 0x167c1d482248b77 0xa1415285908c93 0x19361bc85908c97))) (q (q (w 0xeac327c25b0895 0x194e0ab842c8ca3 0x19561d1838507a6 0x18ca32bc173037d) (w 0x6d41ec463386ba 0xa2232dc3b30cb3 0xfc033465d8582 0x19861d884468cbf)) (q (w 0x198e14483af0b9d 0x17fa332c2e90a4a 0xe9414445ff86ba 0x19a60bb816e8ccf) (w 0x11da1ffc3ff0855 0x164a09ac1a3026a 0xa220d1c28507f6 0xeac223447787f6)))) (q (q (q (w 0x14942f782888b27 0x19ae31583408bdf 0x10e2336c0890109 0xaec2c0443987da) (w 0x19c61f883e28cdf 0xa22319c3790c65 0x165e1d186230b2e 0xcc2339c15707ad)) (q (w 0x742198c283050e 0xdf42d9467583b2 0x19e61d186048cef 0x191233dc2eb067d) (w 0x53c1b8464585e6 0x19fe1f583de8cfb 0x181a2fac2870be9 0xf6c320460789fe))) (q (q (w 0x1a0e1fe842a8d03 0x109a342c3fd088d 0x1112343c44509f2 0x10f421346898842) (w 0x1a361c183d10d17 0x111a347c3f70891 0xb1c1e8469187ee 0x1a241e846938512)) (q (w 0x82c21643d1875e 0x101e18084068d13 0x1f400446958852 0x66c13b46978026) (w 0x6540cb84708d33 0x65e16a853c832b 0xf8a29ec19106e1 0xd7434dc30105ee))))))) (q (q (q (q (q (q (w 0x1a7e0ec84488d3b 0x1a861a080810675 0xa2212cc2590891 0x1a7431d86a38552) (w 0xfcc1f246a586ba 0x5e41ea41cd839a 0x14a4195848e8d4f 0x149419f46a983fa)) (q (w 0x11be23783728d57 0x138a356c2b905b5 0x18ac292849d046e 0x1ac60fe82748d5f) (w 0x1972359c07b0011 0x19761a1834105f2 0x1ad61f4861b07c5 0xc7a358c2330d61))) (q (q (w 0xbb41f445858b0a 0x7140e486b789be 0xf8c0ee83e88d73 0x7441f446bb85da) (w 0x11b235dc2ed0d76 0x1af62b2846d81ba 0x15922c5c58f0b15 0x5540a346bf84da)) (q (w 0x168a0aac36d06e6 0x48c2cd45a38242 0x178a2cdc1fd0332 0x1260c681f30092) (w 0x162e18d85830b15 0x15c00485e385de 0x1594086852100b2 0x1b042cd84828d83)))) (q (q (q (w 0x136a2cdc6bf096a 0xf840a0835b06e6 0x116422d845d0092 0x72435f84b50aca) (w 0xb8417686a909be 0x3c008831f063a 0x9ac25e852104e2 0x120c0cc8565021a)) (q (w 0x12635f84b50d82 0x9cc14f85910a51 0xd3419484e30c0e 0x168c24e862b069e) (w 0x12f4290827108a6 0x12d40cc856504d6 0xd041a182f90d7e 0x12402e802d0afe))) (q (q (w 0x1b04241859b091e 0x137a024c5210d7e 0x12f422d82ed0ae2 0x123c0fe809304d6) (w 0x1762b285210142 0x174086c2b70685 0x43c05380a50012 0x1262b285210092)) (q (w 0x1760a0845b06d1 0x1741ad86b9043d 0xc7c145829509b6 0x148435f84b508b2) (w 0xbb42a884de80bb 0x42424e823300ba 0x12406480cf0d7a 0x159422c826b097a))))) (q (q (q (q (w 0x19a41cb40498a42 0x99c265405d873e 0xa22024c5650092 0x11cc2384233851e) (w 0x41e083804884e7 0x19721b4c14106cd 0xa7c18e43e18a1e 0x64c2de44598552)) (q (w 0xa2427182c707aa 0x12408884530a4a 0x9ac25e82670996 0x1aa4216445b8aca) (w 0x132c02481f70252 0x4a613c856504ce 0x116c22c83d70326 0xd0c17183e109ba))) (q (q (w 0x41408884530682 0x159413384cb0092 0x444229812887c3 0x159413384cb0092) (w 0x4a422c85d88253 0x124082858b05c6 0x1ac424e445b8aca 0x120c0938125091e)) (q (w 0x114c25e845b0332 0x9ac35f84b50222 0x159402482670996 0x9da1f0c3e10333) (w 0x4a41a084590d5e 0xf840cd84bd0332 0x99c13581050996 0x124088856508a6)))) (q (q (q (w 0x178a024c6bf096a 0x41c024410581b6 0x441b940498aca 0x66c0c54107801e) (w 0x33c1a783408253 0xc00380aa8333 0x12602485208157 0x136a17cc2f905e9)) (q (w 0x179c35543e18282 0xdba229c285068e 0x152c333445986f2 0xe641d5813c88b7) (w 0x169c28981d70452 0xcd4224445d8856 0xf941148221073e 0x10a2110c3ef07c6))) (q (q (w 0x884239c5130d46 0xf941f1808308ba 0x89c0e8422187de 0x111c15d81d9073a) (w 0x111a113c3a9088a 0x75c09e83ab0496 0xe7621585a70a26 0x89c1ce869b0441)) (q (w 0xfbc1f283e30106 0x55c1eb83b68443 0xaa42148211026e 0xe7c31e82890a02) (w 0x8a40e682630732 0xf8c041822108e6 0xe7a0e6c69b07ca 0x13ba113c399057a)))))) (q (q (q (q (q (w 0xe7626084cf0b52 0xeec23582d30341 0x11fc2db84a48343 0x117623185c0876f) (w 0x11ce26984c90776 0x5141b982950665 0x74409d800902de 0xa5a23fc0830452)) (q (w 0xc0b58155062a 0x11f423d8480899f 0xe741db84730342 0x71423f80bf0222) (w 0xa2c0ed85130642 0x1ac14a8523002a 0x324083818f0016 0x240a283730682))) (q (q (w 0x74409d816f04da 0x5bc13280830452 0xb2c1d2838d099e 0xa0c16382c3057a) (w 0x8a40e8813b0272 0x18341ba8083044e 0x89c11485130852 0xf8c0418221039a)) (q (w 0x11f2005c69b07ca 0x40200ac04f00aa 0x8f434c406b80aa 0x138c24e84cb08c6) (w 0x66c0c641a189ba 0x26c20e830e839b 0xa2e1d383988453 0x144c0b482270b99)))) (q (q (q (w 0x169c21581d7027a 0xf941f180830016 0x1c408e84ca857b 0x17ac00c42cb8222) (w 0x66291801500be 0x64038812b0341 0x12ac1658149096a 0x9a413180090422)) (q (w 0x20c28982b704d6 0xbb41f281d707c6 0xdfc14f82ad054a 0xe640c1817d057a) (w 0x5a41458221073e 0x10ac0eb813d0a26 0x20c00584270b4e 0xd02005c3e507c6))) (q (q (w 0x15425340198bd2 0x60e30e82968293 0xdba0d0c35d06e5 0x15ec202429786ba) (w 0xb2e1d58398857b 0x1c215ec2bd0805 0xe8c1e940438086 0xede1788584873b)) (q (w 0x11a201c3ef088d 0x11ce033806f058a 0xd020bbc1770279 0x11f615b847b81ae) (w 0xb7616e828305bd 0x151a16fc28705b5 0xe1c1b7836d0536 0x6d40dd813c88ff))))) (q (q (q (q (w 0x133e00f80c08903 0x17cc2b445218262 0x149422545238746 0x15c61bc83d28acb) (w 0x3922bdc3b10d4d 0x91c22340318062 0xe8c223459b87fa 0x16de1fe84448b53)) (q (w 0x13f22e0c2d70511 0xc322e6c2a9053a 0xadc004430d8092 0x179e1ae82208bc7) (w 0x17ae1d2837b0511 0xa222ecc37f0bb1 0x14e427145f386fe 0x147e28f84ca8a73))) (q (q (w 0x181e18c829f0531 0x18360dc81b30279 0xc6c1f1807b0c35 0x186e2df869b05ca) (w 0x10b4214830108b5 0x47608e84aa88b7 0x112a333c3f704b1 0xb0c1cd46698752)) (q (w 0x22c06346a38572 0x112416185888d4f 0x162615184f90aca 0xe3c15482ad018d) (w 0x47608e84ca871f 0x16f22ebc3f50bad 0xb5432d45bd88ca 0x10e623084388cb7)))) (q (q (q (w 0x1792114c3570451 0x1044237435786ae 0x17c001806088c3 0x1861de812880bf) (w 0x1412094c34b0c91 0x10241f2446f88d6 0x3404745e58b7e 0xc00280e4811f)) (q (w 0xd961ba836481cb 0xe42324c28d0619 0x5ba354c36f0c3a 0x1abe1cc83970066) (w 0x1824019817302dd 0x79c21446b18a6a 0xb4e16984828d73 0x19820c1c18306e5))) (q (q (w 0xc6235ec3b1057a 0xbb41f146bf866a 0x1b0617685c487c7 0x38a361c0d90681) (w 0xaf422340e3856e 0xc7c14e8580857b 0xbfc21546c58636 0xa8c21646c787f6)) (q (w 0x101c21646c9854a 0x101e10583810852 0xce01780330afd 0xf4a2d7c5af0891) (w 0xf5a365c429087e 0xe14366c42d0b12 0xebc2b246cf8372 0xa22368c3fb0512)))))))) (q (q (q (q (q (q (q (w 0x111c22483af0d8e 0x1b1e36683830da2 0x1b1c22383cd0851 0x1b361bc862c879b) (w 0x1b3c1e683fd0279 0x4f21e6c6c70366 0xf34363c25104aa 0x1b461f784288d9f)) (q (w 0x1b2a2a8c4350aa1 0xf3436781b9070a 0x1b2e2118446879b 0x4f213fc27f07a5) (w 0xf3410586cf840a 0xf4c21186608da7 0x1b4c12a81b3079a 0x25424643cd8746))) (q (q (w 0x9c02244238136 0x120a013c0f901ea 0x50427440458232 0x117e024845e8233) (w 0x13da246c2ed0b15 0x13da14fc29f0552 0x7ca2c5c29b0546 0x5a416546618136)) (q (w 0x71e0e381f48597 0x14fa369c3810d11 0x63236ac51f07fa 0x1b661e186d780aa) (w 0xb3a0e0c1570381 0x592167c28d077e 0x960c4818d004a 0xa220b1c1630311)))) (q (q (q (w 0x41c0c141658c3a 0x6260a7862c820f 0x9d236dc3790851 0x117a36ec23508ca) (w 0xacc1cd46df8866 0x7fc36e46e1874a 0x87e219821e8dbb 0x1b8e1f982050855)) (q (w 0x2b21cec37d0739 0x11a42af46e5810e 0x1b9e30285248abf 0x15a2374c46b04f1) (w 0xfbc22446eb87d6 0x16f60cd85bc8ddb 0xf542a582c70511 0x1bc606585508ddf))) (q (q (w 0x14922d5c5ab0af1 0xe8c1ea46f38552 0xd741fa81648deb 0x12a621184a882cb) (w 0x158a377c2ff0ddd 0x5f41cd456386b6 0xecc31b46f782e6 0x17021d9c3d507ae)) (q (w 0xece1d985c185aa 0x18de0f181df088d 0x15e237cc60f0bdd 0xea40b246fb85ae) (w 0xdec16b83d682cb 0x1bfe14e83708dfb 0x9d222dc45b07a5 0xa3425c470183fe))))) (q (q (q (q (w 0x175620e85d48973 0x1c0e14483890859 0x1c160c081790ae1 0x129c25a81490201) (w 0x1c2615680228e0f 0xcca231c46309b9 0x10ac21482ff0552 0x12542be848a8e17)) (q (w 0x108c04b84868afb 0x5a4145430b8616 0x15be1e0856e8847 0xd5a282c1ff0a09) (w 0xe6a386c4a70292 0xa341b4470f856e 0x1c4630286ac86d3 0x10b2389c4110941))) (q (q (w 0x8c40c2471586f2 0xd2404680f28e2f 0x7b60f686d88e33 0x100a38dc1410db1) (w 0x141238ec3ab04b6 0xdc034446988d2 0x1a6623586988a0b 0xfc0b483a70309)) (q (w 0x81c1f9842a8e3f 0x12e620e84b88e43 0x3ca391c1ff0941 0x312392c25f02fe) (w 0x68c38142138426 0x1c0e1f984288347 0x12ea2aac35b0aa9 0x5cc09e4727886a)))) (q (q (q (w 0x1cae12a86bc8e53 0x80c396c2090279 0x10d421984f28e5f 0x131c21884c289e7) (w 0x104426244c389e6 0x45608a849c89e7 0x19da398c35f0c1d 0x6c409e46778746)) (q (w 0x4bc0d882808e67 0x1a6c1c483328e6b 0x1caa34dc6d10a5e 0xe8c357472b8276) (w 0x1ce6193838c8e6f 0x131239ac2530e69 0x139a39dc4bf081a 0x1842273c40b081a))) (q (q (w 0x104c278473d84a6 0xa02209c4e709d2 0xe7a097c241025e 0x9542c9424182da) (w 0x4b439e828089cf 0x18e031806c8b27 0xa1c15985e90c4d 0x1cfe06e848c80db)) (q (w 0xb3a399c1b70e65 0xf3439542cf86aa 0x198620e866086ab 0x1c7a203c139080d) (w 0xefc25c471f836a 0x1af609d86bc8973 0x62a1b4c3bf06d1 0xd64035418b8786)))))) (q (q (q (q (q (w 0xd66124871e80d7 0xda2325c2a30c95 0x6d41d943698832 0x1b6307806c8767) (w 0x12b216fc28505bd 0x13c1674419851a 0xeec1df84e4809f 0x1c7e1df84da859f)) (q (w 0x45624181150955 0xcea089c1130939 0xefc275472b85da 0x12f421a84de8e83) (w 0x21c09580be8e87 0x1d1e17283e68e8b 0x13d23a4c34f067d 0xd3c25045bd8b7a))) (q (q (w 0x15840ba86bc8e97 0x5d439b474d8e6e 0x110c373474f8ac2 0x12fe1df84be8dcf) (w 0x142a0eec1dd0d3d 0x2041f4450b8606 0x1bdc0b7408180fe 0xfd43a3416f8736)) (q (w 0x1a7e18b834287eb 0x19ea3a3c2fd0181 0xadc19d467b81b6 0x89611283408ea3) (w 0x17a2185c30b0951 0x8cc27b44a98576 0x1d561bc863a8ea7 0x30406281e10121)))) (q (q (q (w 0x122408f84988eaf 0x178602485e08913 0xc722afc55f0989 0x12aa3acc011001a) (w 0x11723adc48f008a 0x804230445d8092 0x1d761f985ca88c3 0x48e24781230905)) (q (w 0x14323afc41b09b5 0xefc266450d8582 0xaec37b850c8ec3 0x6760ce856e8ec7) (w 0x141a2b7c07b0a25 0x45c25545078522 0x3f23b2c4cb093a 0x6bc37e40fd8092))) (q (q (w 0x21c04f80c08dfb 0x48e09184ca8ecf 0x1a9a3b4c53108bd 0xee23b5c1d10a26) (w 0x12407f43b98092 0x1db60b0818a81ff 0x51614a814506e5 0x16e21b9c0c901fd)) (q (w 0x118c27145b98092 0x1446024851088c7 0x13c23b7c3a30ac9 0x402278c411082e) (w 0x12408141018092 0xc4602483108207 0xc3a189c0490625 0x124166430f8092))))) (q (q (q (q (w 0x177602485dc859b 0x1a22024c0490e0d 0x8141ff4689870a 0x1c1e06580fe87ff) (w 0xe1410586950d11 0xc3a34ac3cd0272 0xb84189477185c2 0x1dd614683128ee7)) (q (w 0xc423bbc0930201 0x12d23bcc44f051a 0x7b4237477b84ca 0x9b425a41ed8336) (w 0x1dfe01b80f28efb 0x8423c0c2690969 0xacc31c421183c6 0x1e1615c82d88f07))) (q (q (w 0x5f62ed817d0b69 0x1c23c3c3bd08bd 0x1c23c4c0c109f2 0x17ba05cc0f30172) (w 0x1c23c5c2d705aa 0x132a3c6c17902fe 0x4f2235c4dd08d6 0x19ca3c7c20f040e)) (q (w 0x7242ea4673870a 0x10ac2d785ec8bab 0x10b22d7c4490b4e 0xe8c28f45ed8ce6) (w 0x14941e8467388d6 0x14fc28f86230b2e 0xf3c11243d188d6 0x1ab4235851f09f2)))) (q (q (q (w 0x1cda112c3d10546 0x11140bc83eb0bfa 0x89425e81c90aca 0x61c151844f089a) (w 0x11ac1e785cf09be 0xf4427c851f0a7e 0x147c1e785b70902 0xf4427c846b0a7e)) (q (w 0x147c16a8596844b 0xb6a16ac3d108d6 0xd7c2b2c46b0c1e 0xb6c33182c30ae2) (w 0x147c11282d505be 0xa8c27c846b0a7e 0x16dc09e422587a2 0x14fc28f81a70356))) (q (q (w 0x108431742df88d6 0xb6c16182df07a6 0xa8c11284b505aa 0x14fc23583d109f2) (w 0x24406042258a3e 0x172c30384268123 0x5e41d9871085ab 0x112c1fd825d0af6)) (q (w 0xe8c28f84450aee 0xcec19f80df019e 0x18dc21740df8a3e 0xb7e112851f0daa) (w 0x11ac1c182250ca5 0xfac2fe856087a3 0x4f40bc8173088e 0x12f430281c907a2))))))) (q (q (q (q (q (q (w 0x14dc26f844f089a 0x14941c182df044a 0xb8429f851f01be 0xe0c345826b08d6) (w 0xb8429f80df0a4a 0x15ee23582250a3e 0x12f42b083eb0aa9 0x5e41358173088e)) (q (w 0x19e416f83d1027a 0x137c227844d0746 0x37c29283830a6e 0x147c29f822508d6) (w 0x17bc332873081bf 0x147c29f838306f2 0xd7c2b283d887a3 0x196c225870502f2))) (q (q (w 0x89429b82830696 0xf4a1ecc51f0a7e 0x159628f844b02f2 0x159419a86f70c09) (w 0x147c29f83d90bde 0x1494329860487b3 0xb7c11283d9027a 0x11121ecc53f0a3e)) (q (w 0x12f40e483d90cfe 0x14dc26f844f089a 0x15ec06f867307a2 0x147c29f822508d6) (w 0xde42e440df84d6 0xf2e1fd83ca87a3 0x13424181af0de9 0x37c2558055096a)))) (q (q (q (w 0x17021ecc51f08d6 0x120c1ec878b0796 0x37c29f84ab009a 0x13628f822508d6) (w 0xd2c1a3868d0511 0x147c29f822508d6 0x69c16f813c8797 0x14fc23583cf0356)) (q (w 0x26c28784d485bf 0x37c255806b0126 0x11ac1c183d2879f 0xf3c25a43d98a7e) (w 0x109c21e83d905be 0x1d9414483830796 0x8941a5834f068e 0x147c29f80df08d6))) (q (q (w 0x12ac026835685bf 0xe8c37c404d81be 0x8942d7851e8797 0x92c32a813c879f) (w 0x14fc23582250a3e 0x7c42f883de87b3 0x7241ec84bc83e3 0x113c22681f703e2)) (q (w 0x137c1fe83eb044a 0x13426a83cf07de 0x13629f851f05be 0x1c541c1835f0795) (w 0xfbc112846b085a 0x14fc28f82df079e 0x1341d1844a83e3 0x147c16f846b03e2))))) (q (q (q (q (w 0x7c61d8864e809b 0x12ac247811b0995 0x31400986e48797 0x7428b815f018e) (w 0x6ee1c281bb041e 0x6ec09e86d504b1 0x4743b281f10796 0x11ac112804d0222)) (q (w 0xb7c28f853f01be 0x19ea06fc45f009b 0xc220f8c2890a4a 0x8960f2800905d6) (w 0x132c25e85670939 0x10d422f4259809a 0x39c00680c085bf 0x3600d807100de))) (q (q (w 0x24614282a30121 0x109a175c1df0d71 0x81438143cf86d6 0x109c108842c87b3) (w 0x3e007814a8423 0x10ba041c08303a5 0x13e432a442f8c7a 0x4e41d1844b057a)) (q (w 0x11ae1af837d0a2a 0x24228fc1ff0b61 0x140a048c2a70266 0xa9e0b081338782) (w 0x10ea281c27101bd 0xcfa11ac2350866 0x12ea018c33b0062 0x152221dc4c503fe)))) (q (q (q (w 0x117a29fc1370762 0x12c0ce4549882e 0x112c33c85248097 0x158439b874f02e6) (w 0xae415f419d8746 0x14b603c852c857f 0x1452267c12b099d 0x30a2b2c6f502b2)) (q (w 0x145c17a807d00ee 0xa0c010863d041e 0x141a03bc389050a 0x1ac25a407d8506) (w 0x83e33c876e8187 0x10b21c4c0d101e1 0x141e21483fb0b1a 0x166c1fe83a9085d))) (q (q (w 0x4c40384207840e 0x159e27c86ee885f 0x134a2bdc15d0c51 0x1372277c4ef0336) (w 0xa943c242d385a6 0xee620683b88b1b 0x1c54180854b0665 0xb8c35543338db6)) (q (w 0x1134380454b850a 0x16de17483e68b5f 0xa022e4c7490ec9 0x172e09881b70412) (w 0x14422f8c34b0be9 0x16ec036411b8236 0x36095800c80db 0x6ea20dc41b0b31)))))) (q (q (q (q (q (w 0x79c11241bb8256 0x9c40268276844b 0x9de23383b884e3 0x2b211ac4650469) (w 0x9a4061407380e6 0x36c14a80088187 0xbb439f848d063e 0xee6128868e81b7)) (q (w 0x119627184330979 0x123a233c56f07cd 0x1c9407a41138226 0x15ae2b584b08a23) (w 0x106a2fac46f09b9 0x6042e74607812a 0x27c3a246238dda 0x193e27f87668c5f))) (q (q (w 0x15ae253856b0dd1 0x15aa329c0550955 0x27c042456b8336 0x126411e84c6810b) (w 0xefc274423d8a82 0xd0417c83428a83 0xe5c0bb839e85f3 0xe7e04d84ac82ef)) (q (w 0x189c1cd83a90c71 0xcec1a082f7005e 0x185c1cd402f856e 0xbc15983a90896) (w 0x19bc37b402f8696 0xbfc27c86928697 0xbac2f3838c85ff 0x115c1b146178272)))) (q (q (q (w 0x8841ad84db08aa 0xdd414f837f09aa 0x124214fc7430a6e 0xb84324830f012e) (w 0xd0c03f8512861f 0x8841c9830f0a32 0xcbc19384d50e16 0x115414f83210b9a)) (q (w 0x100c292874307de 0xd3c12e407f8e86 0x110c31b813d0416 0x9660fb8258853f) (w 0x964088878d0245 0xaac14f825b04aa 0x1fc292832f0546 0x113413a84ca84b3))) (q (q (w 0x132c0908482853f 0x4443c68121893a 0xa940fb8231053e 0x95412d8537055a) (w 0xfbc12c85a7027a 0x1d0c29284430c6e 0xaa4297407f80fe 0x149403f86d104b3)) (q (w 0x115c1b3407f8e86 0xadc30c429f88aa 0x1fe03f84648547 0x22152c3f30015) (w 0xadc18d833f00f2 0x1e639582ed0b8a 0x302155c3f10511 0x5da093c01b024e))))) (q (q (q (q (w 0xc2c3b84177854a 0xe4c22a81990676 0x188c105825d0442 0x18f419081390dda) (w 0xea42d3863909aa 0x1fc3a183ef0b9e 0xbdc19d419988ca 0xe4c36882a90512)) (q (w 0x18f431c81990d36 0xfbc2e783a90b4e 0x666232807f0e86 0x77c17582590c2d) (w 0x1bb41d18199027a 0x1fc23286230b9e 0x8a420c407f8e86 0x21c1c44199861a))) (q (q (w 0xde417f863e83bf 0x3140f080c08443 0x8a61d8857883c3 0x4f412cc3ef0b4d) (w 0xc360d5839c8617 0xb52187c005076d 0x11c216ac58f0c72 0x7e40fd819502c6)) (q (w 0x26604c81c682c7 0x6562b882c30b69 0x12720e3c35d0101 0x17c42cb411f823e) (w 0x23e176808e8687 0x11642b8814f0d99 0xd8e0ae8708829f 0xd9e34e85cd0511)))) (q (q (q (w 0xb6c35682c10675 0x302160c58b05da 0x64c38b438985ee 0xe2213ac27904ea) (w 0x56c354438985fa 0x5741c843b786de 0x29400442ad855a 0x3740864419814e)) (q (w 0x135417680db0832 0x142420b84df083a 0x33402b810e81bb 0x55418b86b4819b) (w 0x104406e84b0821b 0x18e41f8875282ab 0x36c084858f05aa 0x137c20e84d505da))) (q (q (w 0xa2206dc0dd082e 0x65431c85df0bfe 0x69c0d9826e85ab 0x1c543ae8157027a) (w 0x10661ae84de8823 0x6241b74471882e 0xb541bc84710313 0x107426a841709be)) (q (w 0xf9c18a853c88e3 0x4f41f986db03ae 0x104423881ab034e 0x107426a837905aa) (w 0x36c10b841709be 0x10aa06dc75f0a62 0xb941f8831b08ce 0xfce1c285ec85ab))))))))) (q (q (q (q (q (q (q (q (w 0xc62066c1250199 0x94c09e4125879e 0x92c1d8844a84a7 0x2e609580b8879f) (w 0x19f2208c6e70ad1 0x183c352446782b2 0x68426f447186ba 0x2ae05580cc8343)) (q (w 0x120a066c36700f1 0xb4c25a84db009e 0xb4e13384aa809f 0x137a099c1930265) (w 0x1b1c02643e987d2 0x14de13184bc8963 0x14f6026805505a5 0x15a624e80150e0d))) (q (q (w 0x1aba2bcc44f0b31 0x1db41cc45cd84c6 0xaec2f9835e8bbf 0x564394839b0732) (w 0x14bc21e84410502 0xc0c026846307fa 0x1b8c1af44418856 0xaec3b18397027a)) (q (w 0x1c541c18289074a 0x13418184410d12 0xd7c2e642bb8856 0xd7a220c13b0dc6) (w 0x153c14582b90556 0x6cc1ea828102ea 0x61c2158441027a 0xa2e38a804d0d12)))) (q (q (q (w 0xe9409e83ff0511 0x1a241c1828b074e 0x564140428b809a 0x1341d5843f027a) (w 0x15ec09e42ab88c6 0xaac225825504ae 0xa2c23183fd07f6 0x834321842b0576)) (q (w 0x10bc027428b809a 0x57422284f90592 0x135421081590702 0x13431e83a90656) (w 0xba027c463030e 0x83409e804f0da2 0x61c02682630c7a 0xd2c140402f88c6))) (q (q (w 0x1a12027c2550896 0xea4027802f04a2 0x13410684630c7a 0x189a017c28b065e) (w 0x98c0c382810d62 0xde417583a5009a 0xbfc28085710c1a 0x1de426d83790bb6)) (q (w 0x12ac31e809b074a 0xcac19684d5005e 0x99c1458321065e 0x12aa017c04d041a) (w 0x98c13384bd0ad2 0xbc09681310222 0x1904144402f809a 0x13e1e686e307fe))))) (q (q (q (q (w 0x72426f83f10b6d 0xa2426d8579038a 0x6cc1d386050ae2 0x12f4344804f027a) (w 0x99c255809504c6 0x13e017848f009a 0xecc02a80450201 0x61c1b08441027a)) (q (w 0x99c25580950d12 0xa1c017848f009a 0x1932022c04f074a 0xa1c02284db0c66) (w 0x61c02683cd009e 0x109c2b1862c808b 0x134369844f089a 0x13413d86ca809f))) (q (q (w 0x95429286688263 0xea40988683027a 0x72402786d30506 0x179c26f8263097a) (w 0x61c026804508c6 0xffc273813c8263 0x4c41bf828907f6 0x1b4c26f81c9009e)) (q (w 0x12f423181870bce 0x13e026804504c6 0x139c21585a70d9d 0x137a098c463009a) (w 0x50409883ef0ab2 0x12ac04a804f09b6 0x113c0228463097a 0x123c026826704c6)))) (q (q (q (w 0x181c2554045805e 0x17f4316404f891e 0x137c0e4804f09b6 0x139c1f5842107de) (w 0x61c227844d027a 0x98c25e8463008a 0x13e017804d04ce 0x112415483a90b01)) (q (w 0x9441fe8429088e 0x10a2098c04d040a 0x15542e6428b8de6 0xfac1f7843d09be) (w 0x12f4227844d0516 0x4c4027820b026e 0x61c131804508c6 0x17f42e6428b809a))) (q (q (w 0x7240c3844f089a 0xaae0268263097a 0x136a15dc3930c4d 0xaec1b682eb8b32) (w 0xaac1d486390a0e 0x10841f784df0392 0x12f422783eb0602 0x123c13384ab012a)) (q (w 0x13c1058137005e 0x98c02284630262 0x137a155c28b009a 0x7d40e281c90a32) (w 0x136c144814105ee 0x111415483810752 0x82c14582ab0852 0x12ac04a8131009e)))))) (q (q (q (q (q (w 0x99c2278463097a 0xbc247804d04c6 0x1b6c175404f808a 0x1a540e4813d040a) (w 0x25425e844f09be 0xbc24782670956 0x134131804f074e 0xd9c3bc84da8263)) (q (w 0xe9431c84d50262 0x12ac04a80450642 0x123c026804f04ce 0x18543ad4131805e) (w 0x113c1b2428b8222 0x136c0a0835b08a2 0x10a2154c00b06ba 0x15e213fc04d04fe))) (q (q (w 0xaa426d84df0392 0x12f4098827f06f2 0x99c255809504c6 0xbc247804d009e) (w 0x15414581008263 0x12ac04a83d304fa 0x9fe247804d04ce 0x4fc0a0837109b5)) (q (w 0x6f414e8015031a 0xe9422d82890326 0x1094180842104fe 0xbc022804f0262) (w 0x56026845104ce 0x1bfa017c6390345 0x72429b404586fe 0xfac227844d07ba)))) (q (q (q (w 0x4f434884df0b52 0x19dc258820f0366 0x14ec29c83a3009a 0xd6c2ef404f802a) (w 0x83c0c9853d009e 0xe8c02686770962 0x13e00a853b0a72 0x13c26d8133041d)) (q (w 0x14e429d856102c2 0x90c3a74131802a 0x14ec0c3804d0262 0x16ca098c0150a72) (w 0x114422786c706ca 0x50429d85390746 0xd6c026801509b6 0x1832099c04f0262))) (q (q (w 0xd7c099820f0d22 0x14e41d1804f0262 0x1dec02680150a76 0x13622f8015809a) (w 0xc3c26f404f8a12 0x4ce00a86de8263 0x68e0be875d0279 0xab41c8815b018d)) (q (w 0x9fe00a85b88487 0x177204bc097091d 0xeec1e4428b802a 0xfe42d6429d802a) (w 0x542a442a98ba6 0xaee29a84de8557 0xa9216fc01505bd 0x542f042a586ba))))) (q (q (q (q (w 0xbb617684de85d7 0x137a180c3f709bd 0xf9c26f430f87ca 0xcbe1ed8400865b) (w 0x137a1a5c3db0809 0x5413c41cf839e 0x74e1ed81d284f3 0x137a1aec015083d)) (q (w 0xba426f42e585ca 0xbd61ed82f485d3 0x137a179c2f309bd 0x541e342f185e2) (w 0x7561ed81d486c3 0x137a1b2c3f109bd 0xf6c1af43718afe 0xe461ed859086bf))) (q (q (w 0x137a1d3c5a109bd 0x174c26f43ab8b9e 0xf1e2fd84de8767 0x137a1e4c4fd09bd) (w 0x175c26f43cd8b7e 0xf961ed863e87bb 0x137a1f3c60909bd 0xf6c31343eb89ee)) (q (w 0xfc61ed864a87df 0x137a1fbc64509bd 0x2c26f43f98d76 0xffe00a85a28017) (w 0x137a200c5e509bd 0xf8c26f44058d82 0x107e1ed86bc87c7 0x137a201c40309bd)))) (q (q (q (w 0x182c26f44218c36 0xaf61ed82bc884b 0x137a203c3db080d 0xcc26f44278d6a) (w 0x10a62c584de8067 0x137a21fc48d09bd 0x179c26f44418c4a 0x5960b284de888b)) (q (w 0x137a209c3db0825 0xf6c26144478b5a 0xd561ed8354889b 0x1d0a036c3db00d9) (w 0xfd426f444f87b6 0x11461ed874c87eb 0x137a22dc3db0be1 0xf6c27840818102))) (q (q (w 0x118e39584de88bf 0x137a246c71d09bd 0xf6c31844b18ea6 0x139e37184de8987) (w 0x137a14bc29709bd 0xf6c23543d987b2 0x1de1ed807688d7 0xbe2278c67109bd)) (q (w 0x188c26f42f987b6 0xc2e18584de89ef 0x137a03cc07909bd 0x199c26f43b98772) (w 0x141e00a876889fb 0x137a12cc25909bd 0x5dc26f42a38546 0x8861ed822082ef))))))) (q (q (q (q (q (q (w 0x137a0e3c1c709bd 0x543c3436786ce 0x43608684de8a33 0x137a16ac2d509bd) (w 0xb0426f452f8b3a 0x5600a82748583 0xd0a041c3db0105 0x23c26f427587b6)) (q (w 0xd0e23884de811f 0x137a066c0cd09bd 0x68c26f43db8d22 0x11c639084de8347) (w 0x137a154c2a909bd 0x117c02642a5854a 0xcec17b83ee89bf 0x1e42cb82d885ef))) (q (q (w 0xb6623184290572 0x19c03485c10381 0x97e0bc825e8383 0x83a1dfc3bf0099) (w 0xacc36145358462 0x13ce06d84f28a73 0x13dc20181790dcd 0x8a227bc3b10807)) (q (w 0x13cc1e785250852 0x107426a84f70a12 0x14a400a4229882e 0x1ca40bd81210996) (w 0x4ec30281b50366 0x14941a783b1026e 0x112c0bc853e82f7 0x1320dac3b102f6)))) (q (q (q (w 0xaec0da43cf8452 0xec40bd844b02ea 0x19620bdc3b10806 0x108c03f41b585ae) (w 0xb5e0bd835f079e 0x244135807f0099 0x8440a380050026 0x15c42d584f9034e)) (q (w 0x4dc09d82d70bb6 0x8a42928383036a 0x5ec1aa834f0762 0x6d61e184b48123) (w 0x14940488605034e 0x3242a840918762 0x5d41af85608423 0xec4048844b0e0a))) (q (q (w 0x844355409182f6 0x8a61ab84d48423 0x5fc1aa80150995 0x24420f83b102ea) (w 0x84421d401582f6 0x49c24484ba82ff 0x2406481090aa2 0x4843b281f10d56)) (q (w 0xc1c17d817f002a 0x9d415b84110512 0x5e40ba86050736 0x107c118824b04b6) (w 0x5ec1aa809108b6 0xf0402640158762 0x42630185f88123 0x10ba0bcc1ff06b9))))) (q (q (q (q (w 0x6f42e08289003e 0x11e0038047068e 0x44a0bdc1bd032d 0x5408a817b008e) (w 0x11e255834f0eca 0xf4c09e815d018d 0x110c18282510ace 0x12ac089872f0502)) (q (w 0x1d9408a81bd002a 0x22023c0470222 0xd3c023417b8146 0x5fe1de82aa808f) (w 0x47e247811f0995 0x113c13285190969 0x7c6131841709ba 0x1d920bfc43502fd))) (q (q (w 0x10fa108c04703e2 0xfe435b808100f6 0xf74084828880f7 0x20620c860f0746) (w 0x4261e887550d01 0x96e11e849b09a5 0x173216bc40b0099 0x66c1b0430784ca)) (q (w 0x4ae095877e868f 0x8f612d823d0975 0x150a12dc28b09a9 0x13fc145c03d025a) (w 0x2a405680b301ae 0x18ac3a840b38006 0xa2c010828905c6 0xa2e00180a9015a)))) (q (q (q (w 0x7541a7832f03d1 0x9940e141d587d6 0x1cf4078803b006e 0x4b405a828b0b26) (w 0x1cba0f4c0030152 0x4b40f480c70b2a 0x7a605980030152 0x1cd402f82b70069)) (q (w 0xa040d2803b02e6 0xc2f14035825a 0x3b6076834080bf 0x18ac16e869f055d) (w 0x2bc02f80ed01ee 0x22c09e81590b96 0xd409680b10502 0x7a405880b3015a))) (q (q (w 0x13201ac0030152 0x3bc23e405f8ebe 0xd601a81e9015f 0xd2059c3c30ef5) (w 0xe1428b403581ae 0x8400e82da81db 0x8405780c68043 0x16cc1eb83a509fe)) (q (w 0x4b410481b90502 0xa6417e80c68043 0x11f2057c4ff0512 0xe1c0ae80af0a1a) (w 0x8240dc802106fa 0x35c0784021825a 0x1a9c27f803d015f 0x3be045800306c6)))))) (q (q (q (q (q (w 0x13fc17f803d01f1 0x22c00180230d4e 0x31c15081d48047 0xa0c1428329004e) (w 0x22c07785170046 0x98c0de81b3027a 0x8e39e812d0b26 0x2c4397803b015d)) (q (w 0xd4010873d0046 0xc05680a9025a 0x8e227804c8043 0x12f2013c02102f5) (w 0x34c07a40358de2 0x106403d403b8c56 0x64c29a403d84d2 0x2a60ff82790a3e))) (q (q (w 0xdd41a886eb02f1 0x2b61d183d30cf2 0xf8c14483030199 0x2c620c83c70c1e) (w 0x8d2066c60f0511 0x138a077c3e70742 0x9ac227412d8862 0x9a432984b482bb)) (q (w 0x19b20aec44f02ba 0x1064200417385ce 0xa241b3860082f3 0xa54176831e834b) (w 0x694172831a8367 0x14cc35b41a586ce 0x6941138033087e 0x2019c4190366)))) (q (q (q (w 0x111a000c05300a2 0xfa2028c2a90602 0xcc20c83c9062e 0x4c14a81a080a7) (w 0xb3c02640138366 0x6ce1e18780834b 0xca0dcc09f0d89 0x27c18d41d5814a)) (q (w 0x86003802083d3 0x262089c1130955 0x10740cc4099883a 0x89e209804c8333) (w 0xcfa11ac34f0229 0x6c15f426985da 0xa2e26b804c850b 0x1c3a150c419084d))) (q (q (w 0x27c0bd416b82d6 0x28c00d81e082f7 0xb7604682888553 0x8a16ac32305a9) (w 0xc8e10b82e7882e 0x10a4151840500c5 0x1d41a6862b0c72 0x85439a406385aa)) (q (w 0x78c0eb832c80eb 0x78e0aa804c83af 0x13210ac3770539 0xbb40eb429d88ca) (w 0x93c14081b50646 0x98c25e8075027a 0x4f401f806280eb 0x12f4102827b0646))))) (q (q (q (q (w 0x18e0da807504c6 0x18c14087350c21 0x18e13382650222 0x1aca029c38100a5) (w 0x4c01980530042 0x99c283805f080e 0x6d4088828104ae 0x4bc140825708ca)) (q (w 0x14e03182650222 0xa5c03ac3e103e5 0x14c429b83c30646 0x7dc0ad81510416) (w 0x12ac04a806300a6 0x99425a8267091e 0x14c403a84b480a7 0x12f4191801300c7))) (q (q (w 0x4be25a84dd077a 0xf6419380130719 0xc8c097815b89ce 0x12d40de84dd077a) (w 0x12f40d881b7027a 0x13840bf815a825f 0x25426e812f0402 0x98c25e813d0956)) (q (w 0x14c0de81b70362 0x123c1338265096a 0xf641528738825f 0x13840bf815b89ce) (w 0x12d426e848f0402 0x6820ebc4bd04ca 0x18c0288033062e 0x51c0eb832302b6)))) (q (q (q (w 0xef413184bd025e 0x12ac26e813d012a 0x14c0de81b70362 0x99425a8267091e) (w 0x14e20c862c80a3 0x1d6c13380510225 0x84004405184ce 0x13fc15c865c80c7)) (q (w 0xc1407580b90652 0x9c05f80e9018a 0x172c00e82090c5e 0x9e0888051036e) (w 0x2407c80bb0eb1 0x9c39e40b9807e 0x9c3978280804f 0x2e205dc0510222))) (q (q (w 0x6c03e865f0c56 0x143c03840b98012 0x3dc078862b016e 0xfc05c802101ae) (w 0x9c14080510176 0xca429040218222 0x8404f80870076 0x860888051004e)) (q (w 0xea013c0a30b85 0xee045862f003e 0xec0048037015d 0x1ccc101808b004e) (w 0x9e010811100a2 0x84013824f0e65 0x1d5c3a3831a8043 0xee096804c804f)))))))) (q (q (q (q (q (q (q (w 0x7140e482f10659 0x10dc11b8409043e 0x162402140af8196 0xc6c021c4ff017a) (w 0x138c00a81f105e2 0x8342a2809f015e 0x14408881b10502 0xa22057c263097a)) (q (w 0x1c40c2829b076a 0x2405a80390052 0xa62e2831b0632 0x7c41fa804305da) (w 0x98c2898051002a 0xe608881b10502 0xbb4018850b0659 0x138c11b821f0392))) (q (q (w 0x32c05785130072 0xa041068263097a 0x842e5813d0362 0x4ca018c0510222) (w 0x6c4140820d0e26 0x4f408882630932 0xc401080510b96 0x15bc1fa80288073)) (q (w 0x7c4176831b013e 0xe425180150086 0x44413181b10502 0x8402885cb027a) (w 0x99425a83c30062 0xcac12c40298956 0xfd404486748063 0xd7a01cc629018e)))) (q (q (q (w 0x98c13087370cee 0x8409e81f104ca 0xd424e40438052 0x8411f84ab0462) (w 0x11ca01ac0290086 0x57c007814b0006 0x1064183400f8716 0xca427f800f0752)) (q (w 0x98400e80390062 0x8401a8265027a 0x9f413d811100a2 0x1d7c22e400f8052) (w 0x5d40c084e30576 0x12d41de800f04aa 0xa426e84bd04ca 0xa62007c263006a))) (q (q (w 0xb94210831906d6 0x18141ea85c1064a 0xd4014818107a6 0x1440078263037a) (w 0x65c27f80388063 0x4f4130801d0412 0x3c0de82630062 0x1440888029006a)) (q (w 0xbb4196400f8042 0xf5c2f5838e8053 0x79429385c107aa 0x6f4140813903ce) (w 0x3c08880510406 0xd1417183088063 0xd421c84e0806b 0x149c0148031064a))))) (q (q (q (q (w 0x79c0f281d909c6 0x6f4140823104a2 0x14400782030222 0x32c2a880288063) (w 0x8c40f1849d097a 0x7641328527036a 0x84088828103ce 0xa6028800f0406)) (q (w 0x7c418085270a0d 0x12d41de80510406 0x15440ad8506806b 0x32c01a84e3046e) (w 0x3c09c849d097a 0x8401884dd077a 0x8601481ad096a 0x11c201ac3bd03c5))) (q (q (w 0x14401a832b0646 0x12d401084a5077a 0x13740078029035a 0x76c06340218062) (w 0x1494176801f065a 0xf6c16384ff0602 0x94401881f10772 0x1194028800f0406)) (q (w 0x3e13181110042 0x113c23282350771 0x12d425e80db04fe 0x4ec09c81c304c6) (w 0x444101824f0502 0x994028800f022a 0x14404f80628043 0xbaa014c00f022a)))) (q (q (q (w 0x119413284b50786 0xa02018c263086e 0x44412b80150e5a 0xa0201ac60d022a) (w 0x138410680ed04a6 0x183401a84e30062 0x45402880210222 0x28c0144021801e)) (q (w 0x5fc25e402980a2 0x1374014803304c6 0xa613284b50042 0xa426d804b0905) (w 0x8426e800f0956 0x1d62007c2670ef6 0x1cec02640218656 0x10fc22780de8053))) (q (q (w 0x42c13581550786 0x29c07d800f0042 0x482010c26d096a 0x84087800f019e) (w 0x1bda018c111014e 0xa240e08067057e 0x314013838901ce 0x1400785f7024e)) (q (w 0xc400d807d021e 0x444053802104da 0x12d41e1805e800b 0x1bc1628066804f) (w 0xc161816e806b 0x1a416484628007 0xd4013844f0006 0x9b400284ff057e)))))) (q (q (q (q (q (w 0x84018801b04d6 0x113c01940038222 0x29c0198002800b 0x8c42ba823c8063) (w 0x12f40e4855107be 0x140188337019e 0xcac18f80dd05c2 0x324001861f052a)) (q (w 0x444010810f04d6 0x47a001c0a7001e 0x3c088810f019e 0x8402c81228043) (w 0xe0538003001e 0xf2c08e828509fd 0xc007811108c6 0xf2a010c08f080a))) (q (q (w 0x1014010862b0652 0x86001800f0eca 0xf2c3b2807d0c55 0x1d92018c003001e) (w 0x8c00780030a72 0x1a402d84b50786 0x13fc27080410816 0xc401081110656)) (q (w 0xf2c08e801b0eca 0x155a010c00f0006 0xfc144813d0522 0x1d6403440318082) (w 0x304062808d0062 0x28c00d80210552 0x4441e58765023a 0x472010c003001e)))) (q (q (q (w 0xf2a018c003001e 0xc00780310036 0xb0c15f839a8063 0xaa406281570e52) (w 0x1d6403e8289006a 0xc405180c1011a 0x47401087650796 0xe60018111001e)) (q (w 0xd426d81930429 0xb440888011052a 0x13fc19584e10062 0xe419285c109ba) (w 0xc010811d0796 0x184c1e54011801e 0xbb2018c00f0006 0xcac2708277089e))) (q (q (w 0xe419285c109ba 0xc010811d0796 0xb5c2314043801e 0xc402184db000a) (w 0x138427c80a30022 0x13741dd85010656 0xf2c01c83250b82 0xc0078021023a)) (q (w 0x140427c87650d86 0x841e58039064a 0xcf2001c00f0006 0x22002c2ef01a6) (w 0x1d94001800508f6 0x17041574005801e 0x1c7c26e837b051e 0x7c25e82df0776))))) (q (q (q (q (w 0xd24007811d0796 0xf2c315834d09fe 0x2406b800506e2 0x105c00787650006) (w 0xc00480d706e2 0x133a008c00f0eca 0x27c043862b09fe 0xf2c002834d0022)) (q (w 0x16007811d0eca 0xbbc06985c909c5 0xc2f1800f0eca 0x22c12f4011800a) (w 0x1afc01b812b01ee 0x7c03480670536 0xad438c84ff0512 0xf2c0888037005a))) (q (q (w 0x10dc007811d0eca 0x18ac00f864e8043 0x7642884031869a 0xbbc042803101ea) (w 0x4440108009010e 0x4743b283cb0006 0x4428e8437001e 0xc0078765000a)) (q (w 0x460528104800b 0x1400880030011 0xc620b827e8043 0x9b425a83c30645) (w 0x1401084bd0546 0x43c02b80088043 0x8408f81210142 0x4440088003001e)))) (q (q (q (w 0xc002846d000a 0x462c18288800b 0x4c2010c3bf09b5 0x6bc25a4039813e) (w 0x10a401685048087 0x6e43158009003e 0xbb413483710b1e 0xf2c001811101b2)) (q (w 0x14007811d0eca 0x22c12280f0803f 0x12e0e9822e805b 0x77c00480d502ce) (w 0x44409d803f0492 0x1d941e580050006 0xfe00f800f023a 0x444002802d0095))) (q (q (w 0x105c0d9804c80a3 0x7c028824d025a 0xf2c3b280d5000e 0x140b68005001e) (w 0x18bc0ab8788800f 0xb4079813d003a 0x24068809f010e 0x140018111000e)) (q (w 0x3c08e87650796 0x72c0b94007807e 0x133c00e8289027a 0x193c068809f010e) (w 0xdc020800909fe 0x1d9408e803f000e 0xc00781110796 0xe002826b000a))))))) (q (q (q (q (q (q (w 0xeaa002c1590069 0xd3c24e40078752 0x7623784ec801f 0x135200fc2e909e1) (w 0xb6049809b0066 0x140a01ac0a90989 0x14a42ea40378776 0xfe00184d5097a)) (q (w 0xa5c30e82dd0485 0x1aaa020c3670832 0x19e4144841105f6 0x148a028c45b041e) (w 0x121409e83ff0e96 0xc340d380578152 0xe8c2ae8193097a 0xf0c06f405988b6))) (q (q (w 0x10d422f8059096a 0x1b742714059897a 0x164031c4e100b7 0xe7409e4059897a) (w 0x1bec29285230902 0x137a033c3a3002a 0x5341ae4069889a 0x8e403283c5026a)) (q (w 0x16c41e184c70476 0x131c1f6855f00d2 0x117c262843b00ce 0xc3409e406580b2) (w 0x148c13f8015096a 0x117c1d186fb0a4a 0x1640328063086a 0x18e2de84ec80b3)))) (q (q (q (w 0x13841dd840b05bd 0x16602c84bd09ba 0x19628f821b08e9 0x12f402c808100b5) (w 0x19426a405b89c2 0x1374298807b006e 0x106425e84e100b6 0xa8202cc4cb00b2)) (q (w 0x10641d382e9038e 0xfe01f805880b7 0xecc271833501dd 0x1d941a28349069e) (w 0x1704149854c80cb 0xd0c307805b0512 0x84a033c01b0832 0x1dac34b8143084a))) (q (q (w 0x10642dd83670082 0x13741dd829d0542 0xfdc004801b00ce 0xf2c088806508fa) (w 0x3ec08e8765097a 0xfc02c800309b2 0x10fc26a403f8996 0x394112825c80b3)) (q (w 0x83c2ae85c10672 0x9d41d186f500a2 0x6ac0d7805680a3 0x16ec07d80510326) (w 0xe5c228816b002a 0xd401f835f0746 0x6ac056854080a3 0xd3c291813d0556))))) (q (q (q (q (w 0x114401a843500a2 0x5401f841306be 0x14601f8226806b 0xb3c01f84130045) (w 0x14201ac035007e 0x1502028c035089a 0x12fc3a080578dba 0xd601a803f00a2)) (q (w 0xd401f8727044d 0xd601f80350ec2 0xa2a014c03f0051 0x13d4250834f04d2) (w 0x127a028c0cb0192 0x103417684eb0e92 0x14402680c9081e 0xd401f80fb0052))) (q (q (w 0x24c04d80588053 0x16639185a480a3 0x1dd2032c5af09e9 0x16bc22a84e90136) (w 0x1d2413482e109aa 0x86c02c8065069e 0x32401484bd0196 0x1352014c035007e)) (q (w 0xfc027405988ea 0xe8c3108586809f 0xb62033c2c100cb 0xbb42c180650a4a) (w 0x1c604d84d480d3 0xa22034c09300d2 0x15b4159839307ba 0x1ec07e80930b06)))) (q (q (q (w 0xd4014805905da 0x4cc25e402989c6 0xa601f80290a12 0xd6014803f097d) (w 0x150202cc2ed00cd 0xb3c01f80290152 0xfc3a0803f0052 0xa401a80570052)) (q (w 0x1702014c4cb007e 0xd61d1856507ba 0x6a425a83e1053d 0xc8417085c9001a) (w 0x4741e583110626 0x135407d84db051a 0xc038400d8006 0xac43b9833a80af))) (q (q (w 0x15c00682d1059a 0xc26b84d5051a 0xfdc23e800909b6 0x4f401a84dd09f6) (w 0x45c00784fd0ca2 0x113c232811d0eca 0xfc01480fb009e 0x36265803f0e3e)) (q (w 0x145434383fb0b81 0x6440df400f8746 0xa60be85b50a8e 0x9e201ac3f30345) (w 0xf92027c1fb033e 0x130a02bc221064e 0x15c19f83410f06 0x3e1bc800e80cf)))))) (q (q (q (q (q (w 0xc0c29687510011 0xb8c092831b0b8a 0x1c42f9839080e3 0x206035877a80e3) (w 0xc6c18e82e30465 0xca044c4ff010b 0x24c04d84d505ce 0xeec26e40818102)) (q (w 0xdec23f80528117 0x2060598080811b 0x96a047c33106cd 0x107416f409f8006) (w 0x286040800309aa 0x1ba052c34f0421 0x19ac00d81590b1a 0x60c083836f0d52))) (q (q (w 0xf0c050401b8c3a 0x138a037c77b097a 0x8740fa40a18866 0xc26a809b083a) (w 0x29c02a8102814f 0x16ec144861d027e 0x26c02d809f0142 0x12d4040800309aa)) (q (w 0x2cc132806f0832 0x20620c808c80df 0x23620c805b0199 0x191a037c06f0979) (w 0x12dc02f409f869e 0x14202fc06f04ca 0x28621a806b0192 0xe4c27f809f092d)))) (q (q (q (w 0xbb431584630ba2 0x29c0728584814f 0x1ec176852f0b06 0x25403780fb00a2) (w 0x10d404d84d50126 0x28407e805f0866 0x14602f8265096a 0x136c132841b0969)) (q (w 0x135404d806f043a 0x17e02f80510006 0x99425a86530205 0xc26a809b00be) (w 0x9a028c0fb00a2 0xaaa013c06f04ca 0x1a4081405f8782 0x32c13284b50ca6))) (q (q (w 0x11941d1809f093a 0x1fc21a806f01f6 0x9e25e8051004e 0x7a2028c08b0099) (w 0x14b418d406985de 0x9c169406f85de 0x1ee0e8830e804f 0x9ba04fc187037d)) (q (w 0x61c25b40a1830e 0x2b60c784b4814f 0x18b2057c1870aa5 0x61c1d640b3830e) (w 0x1760c3805c816b 0x1aba05bc1870d99 0x61c02440b9830e 0x2ee0c384508093))))) (q (q (q (q (w 0x12d205ec1870339 0x1bf425a40bf828a 0x32e0c386568183 0x432066c187029d) (w 0x61c0c440cf830e 0xf601e84b481a3 0x12d2029c18700a5 0x61c04040d3861a)) (q (w 0x35600184d48103 0x35e1bf84770855 0x36013800d0955 0x8e167875f0045) (w 0x8c1af80bb0ef9 0x1df40064023801a 0x36e01384ca8177 0x2ec06d81ff0be9))) (q (q (w 0x137427d836881bb 0x2ec06e80d509b6 0x170403240df89c2 0xe8c1ee805905da) (w 0x16425c84d480b3 0x8c01384cd00b3 0x37c05d80bd06b6 0x39625c84da80cb)) (q (w 0x19603280a901bd 0x8c032805909d1 0x37c05d80bd06b6 0x2f41ad80e48047) (w 0x8c06a80df0176 0x1194048877c8047 0x8c006875f09b6 0x1234238830a801b)))) (q (q (w 0x18f41a980068047 0x1d7c01040078046 0x1302006c00d00fe 0x8626284bb08d2) (w 0x2ec1e1815505bd 0x34013803f097a 0x2f401380208047 0x3401184190176)) (q (w 0xcc0ea80ce8043 0x16c2019c4190026 0x4fc02681ef0432 0x16c2dd82890c3a) (w 0x9c01f841902aa 0x7fc010800d0046 0x2181b6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,213858165866511),(1,1761313),(2,70427492918818678030581896),(3,1139547605459738738),(5,136905574072434),(6,1884346),(7,1139547611097522321),(8,968390482211733654),(9,127008022519922),(10,16980517037),(12,1135039062660956314),(13,337599989511240735256803973677586723315857),(14,74962255793730082587402272),(15,136904366006386),(16,9335169496267323457568),(17,16644522099),(18,90069032106221259437998118),(19,1581242),(20,75264524642100070147481744),(21,136352328261805),(22,127001243672599),(23,626472924366146531271154008233),(24,8188223535),(25,8523364138238950129711),(26,9187564043225643221106),(27,67078129066049),(28,1035946122064060530),(29,138546384887918),(30,127008022347822),(31,1117019714067316767),(32,5030631862747464349683287845970034),(33,132503030603822),(34,1121523315372531878),(35,1139543211708235809),(36,7084261328233118826518),(37,56826413414912540334506099),(39,62126769381408),(40,16107126902),(41,1044962118418186287),(43,76171514199764863985311859),(45,127007888719986),(46,1017924578943516719),(47,67077927657519),(48,508942495175229454),(49,623996742055625388631947337760),(51,76171514199764863582158963),(52,118761685459091),(53,25840670990358),(54,124259176915059),(55,120960776331411),(56,623997043955520867146195894387),(57,963857191810539654),(58,1035892789239734294),(59,9187428918740993122419),(60,120960776331378),(61,9003029023752709095538),(62,118210990121095),(63,16711630971),(64,1085494517279113263),(65,116010557792371),(66,1040450275608461462),(68,1040449725114032278),(69,1966191),(70,1085494517212594290),(71,1117019715745267826),(75,10201260055),(76,47832715542547),(79,7084346956007787855919),(80,105565599809583),(82,1139532212363747361),(83,131956831281199),(85,7895922622210304516235),(86,11879669806),(87,7084382987553854324783),(88,132506655055986),(89,1044962122310942767),(90,8338851670303486205999),(91,9187564043226313981999),(92,1062973769357033519),(93,16644522030),(94,1139543212044009519),(95,1040455773166034990),(96,1085494517279367214),(97,102806484934678),(101,7084346955458032042031),(102,9187564045975429070895),(104,1044962122311016495),(105,1139543212379414574),(106,704545),(107,76473745618639723924390072),(109,1523776),(110,1117024661466456096),(112,118211057508499),(113,14094393483),(127,17594266632206),(128,17594266599438),(131,1040455773099180175),(132,76171514199764864320847987),(140,1117019159478525991),(141,35736208482318),(142,105563720646689),(143,105563586494497),(145,105563317993505),(148,16980222139),(150,16912441459),(153,68727396483131),(164,864777994169081871),(170,16643973150),(174,8255332367),(177,117269863079081661245546534),(178,9335156013513370288242),(187,1121520565586559090),(188,9298276032862875959410),(189,118207768879242),(197,26391433527310),(202,1121528813870227632),(204,1035914781620101202),(210,131956831371382),(221,616566985314505793359047762065),(230,4169459592354651750414),(231,842271545871089778),(238,139102986346675),(240,7969808679346279465096),(246,4390834032038048432159),(259,9335174025160148033689),(263,139104395690160),(272,76171514199764863985188979),(276,117649891909646),(288,124258371461259),(301,14362296430),(312,35738154827808),(313,164380478373928),(314,1139547061341593715),(319,8188248111),(331,127558852329586),(334,138550948315246),(339,94015156781103),(341,8188223598),(342,136355549880457),(350,9335169523759611019379),(357,139103389049005),(374,14430134386),(377,14161174642),(378,963886882650996851),(379,990911229396074611),(380,963881381267652723),(383,1085495068377948360),(409,75264524642103368145567896),(419,4169459615997977174063),(421,1117027411990839411),(428,1085470326144606353),(431,15436898419),(434,136905641074802),(435,127008157302898),(441,85214298890254),(463,1035914782559625239),(467,124259109388402),(473,9298276032865023705202),(475,9150666051479267647654),(484,127558852591730),(485,105563720712225),(486,124259109585010),(496,15435423783),(498,76171514199764863985320051),(503,990909579994415219),(504,1135044009322422387),(507,120956816351346),(514,118761685311602),(524,15504007282),(543,118207835979890),(544,1139534963089514610),(546,139104932913266),(553,139102516641946),(556,1121528813870399654),(557,1139547061341495411),(560,8523413684429370105878),(563,127006882013353),(564,544997681681260576),(565,9335137993614417010803),(567,508942495779250208),(568,1121515066619011186),(572,508942495175229478),(586,136349642924089),(596,1135039062661112013),(600,8523368657785053610098),(609,76171514199764863649734771),(612,117660630048832),(631,9298239982621621100591),(636,14832836817),(641,67078129041473),(650,139104396050640),(653,139104396001482),(657,139104395952309),(658,16980353224),(660,16644571193),(661,131954281144384),(663,118761685434482),(677,139102651064474),(685,15167873163),(688,139104396001450),(693,614076293754570188337744969758),(696,1121528814205984944),(697,83021047201830),(699,139104060407989),(702,136352327991353),(711,14094540954),(715,139104395927756),(717,1139547610761617589),(719,16980222106),(733,16980394189),(739,1121523315976634537),(740,9334998362782501650465),(744,14765670605),(748,1121524415823773899),(749,1121528814205984976),(756,1135039062661112010),(759,1139547610761756872),(762,1080899648455303200),(769,132506990485703),(775,16175087821),(782,127008761258150),(794,132506722082961),(796,136903762043084),(797,1044962122311344342),(798,136903761952921),(809,10603585551),(810,1139547611097399465),(816,47832514215967),(828,139104395796656),(835,9335174031760506552529),(843,116009685147786),(844,508942496047685664),(848,14765605011),(849,14027432106),(852,9150666051479267508390),(859,124259243802738),(868,136903225057464),(875,495422350444249119),(876,26391433494559),(880,16174915754),(902,7084261340878643519520),(909,56628070440991),(932,139102315061402),(946,105563720744993),(955,83015275634702),(958,1302574),(960,1531950),(967,136901614207129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x8c20c80bd0039 0x9c26880bb001a 0x264000818c803b 0xa2430e813f02c6) (w 0x66c00e805b0b76 0x8426284d109da 0xfc255803309aa 0x106405e83c3004e)) (q (w 0x600680230176 0x374262806309a1 0xfc25580010efa 0x5e200ec027001a) (w 0xbcc059813903a2 0x16c04683b306f6 0xfc255877d0832 0x8c000801d004e))) (q (q (w 0x54c0594001801a 0x7620c82ad052e 0x78401581510279 0x4fc2b98021818a) (w 0x444013803f02aa 0x106405e801d0002 0xae00680230176 0x2e404e816500f5)) (q (w 0xedc09c8137018a 0xfc255802b0d52 0x740008111004e 0x8c05d8419017a) (w 0xa4c004402b801a 0x16c1a7828907ee 0x2ac230805d0566 0x123c04b8123023e)))) (q (q (q (w 0xfc25581ff0056 0x2ec20c80d5004e 0x340008003011e 0x627080db0046) (w 0x1df41e181550539 0x9c01f84ab0002 0x35c2164001801a 0x1fc01b40238c7a)) (q (w 0x9c2658001082e 0xff4343402b89ba 0xe8c0698515027a 0x2840158379002a) (w 0xde0068001004e 0xfe1c0863b0b8d 0x13620b807f04fd 0xde00080370efa))) (q (q (w 0x19c037855b0011 0x42400b80570c72 0xac1bc845906da 0x5e00680370002) (w 0x156c05a80bf0011 0x1b400c85e90d42 0x3400b860f0566 0x18e40384017806e)) (q (w 0xfc402182da8033 0xcea021c5db0ae2 0x11202bc4c307ca 0xbfc27c80c10052) (w 0x10c1c9805705ee 0xac026801906f2 0x340008037002e 0xc542334017804e))))) (q (q (q (q (w 0x2b406585d107de 0x65431a822100ae 0xacc01583790dc2 0x9c00b8283050e) (w 0x5e01b800d0002 0x14ac01e84c90265 0x1fc281401989a6 0x107404580298002)) (q (w 0x12f400c803d09aa 0x3400b8001088a 0x9c0244019804e 0xa40f684dc804f) (w 0xb400c83c3004e 0x6600680170956 0xf0c12d40278efa 0x1fc00c80270066))) (q (q (w 0x660068001002e 0x35420e807f00a1 0xd200cc0190002 0xd941b382890536) (w 0xde400583c90c1e 0x400b84190032 0xcac0344001801a 0xbf404382f48017)) (q (w 0x361a7874901ea 0x54401186390665 0x2dc06883af0caa 0x5e1bc836f019a) (w 0x200cc2170001 0x57407f402384c6 0xa61238000804f 0x2015c1690001)))) (q (q (q (w 0x73c000402d82da 0xd606c80008067 0x201bc22f0001 0x1e04000403d849a) (w 0x11613580008087 0x2024c22b0001 0x88c000404d845a 0x15e125800080a3)) (q (w 0x202cc1290001 0x38c000405b8b36 0x6600c802480bb 0x2012c4410001) (w 0x904000406386b2 0x19e165800080cb 0x2034c2070001 0x30c000406d81c2))) (q (q (w 0x6025800080df 0x12e17c807d0011 0x12c2be85f50995 0xb6016804300da) (w 0x182025c70d09a9 0x294016804b0ca6 0xd2c14483950892 0x5840218453057a)) (q (w 0x137401180510b3e 0x12e20b81a4805b 0x10c05384170075 0x29c155402d805a) (w 0x1b601184ca80c3 0x1b62038c4690085 0x10c0cd80710232 0x8c036856b00da)))))) (q (q (q (q (q (w 0x1d92038c4dd0086 0x17240418037007a 0xec016802300e2 0xb602180a7082e) (w 0x660b882730031 0x122c26a878f005d 0x52408080950136 0x167c016802b027a)) (q (w 0xae0218023094e 0xa2402b80770279 0x2c2a5831b0002 0x26c24584d50c7a) (w 0x1ac2cf8093012a 0x8c02184a70056 0x66c36b4001805a 0x7ac080400b8086))) (q (q (w 0x29c005805508de 0xa9a005c0430002 0x2c25680010336 0x10f4215402b8086) (w 0x20c31e8399067e 0x7dc0fe8037090e 0x167c138846f0462 0x2c01580430336)) (q (w 0x1374016835f0002 0x12cc38d84ea8003 0x4030843109de 0x32000c0230086) (w 0x4443b283cb007a 0x10c4271800b8006 0x601180010096 0xaf2006c0310085)))) (q (q (q (w 0xae2b083a300a2 0xb626d805f0085 0xae096835f0055 0x58433c81930315) (w 0x10c2b083a30bde 0xac02a860f025a 0x34255835f0086 0xdd403440018002)) (q (w 0x1352015c3470922 0x15418c8101073e 0x146c29283350c06 0x10c1d185230b2e) (w 0xaa017c59f095a 0x16c26683a10236 0xae27280430046 0x13a401184690999))) (q (q (w 0xae27280430056 0xaa018c0550085 0x13ac2568031005e 0x12ac38d80428057) (w 0x3422b84310056 0x83a015c35f0002 0x1372017c12d0052 0xbc021806d0336)) (q (w 0xac0c98001001a 0xb6096802c8057 0x7742bb8395006d 0xb405283410052) (w 0x32000c02b0002 0x1342b04029825a 0x3406480268057 0x6434c400d8002))))) (q (q (q (q (w 0x7e40cd804f08f2 0x129c01584af08de 0x12b41e081410046 0x41af8043001a) (w 0x9d404240018052 0x4114877708b6 0x12ac02180550956 0xa2402886a2801b)) (q (w 0x2bc1fd846b0d92 0xde40078687013e 0x3400b85710bb6 0x8c02180150746) (w 0xdcc2cf400d8002 0x11bc249800f8112 0x4040218093012a 0x1643bb8088802b))) (q (q (w 0x12ac0068015092a 0x3625582290002 0x24c04a800f0915 0x3425581010046) (w 0x15425582290002 0x212006c0430956 0x12ac02c86390eee 0x12ac114800d0002)) (q (w 0xa4255804300aa 0x2c01a87648003 0x10c1e1803b0002 0x8c00080d5082a) (w 0x1bc2554001808a 0x14c2ec81768017 0x254247400d807e 0x3e255804300d6)))) (q (q (q (w 0x10fc008804d0dc1 0xf2c007401185da 0x12c2007c023008a 0xcac03c80b10952) (w 0x420c801f001e 0x10c222801f001a 0xca006c0010832 0xbb435b801300ba)) (q (w 0xf32009c0010832 0x2a00ac3a70092 0x4c26a84ab0136 0x183c04082888017) (w 0x420c80150086 0x14bc02e817a8027 0x4007832b05da 0x194c0e684dc802f))) (q (q (w 0x10c05384cb07c2 0x26c03740198016 0xb840cc401f89aa 0x18f4370804d0b1e) (w 0x5c26a800f0642 0x28c1928010802f 0xe402e8009080a 0x7c007800105da)) (q (w 0x26255800b0032 0x1a005c2b700c9 0x112a003c00f0002 0x102008c3a3008e) (w 0x3c14b8107000a 0x31a002c0010832 0x50c0a8802100e6 0x19c012813d000a))))))) (q (q (q (w 0x10c20c808f003a 0x4740018111001e 0x1d9401e8011000e 0x7fc03a80010012) (w 0x35420e809b0996 0x243b2800709c2 0x82002c4ab0086 0x5400d83b30d2e)) (q (w 0x106400780350016 0x4021801d011e 0x4743b280030222 0x4c004800d000a) (w 0xf04329818c8007 0x132c1f0819b0086 0x16021800309b6 0x40dd84710279))) (q (w 0x13740318017001e 0xc08e8765000a 0x14a433040018012 0x10c00183e10002) (w 0x114255800901aa 0x46 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h91 h95 h97 h103 h109 h112 h114 h117 h136
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u27 Z1404 27),(R Z3012 u114 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z450 65),(R Z1658 u128 128),Z3907,(R u65 Z450 65)⟩,⟨(R (R Z749 u31 31) u143 143),(R u98 Z2157 98),(R (R Z749 u31 31) u143 143),(R (R Z749 u31 31) u143 143)⟩,⟨(R u82 Z1120 82),Z2682,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z187,(R u95 Z1474 95),Z3111,Z187⟩,⟨Z545,(R u98 Z1829 98),Z3959,Z545⟩,⟨Z791,Z2223,Z791,Z791⟩,⟨Z1202,Z2753,Z1202,Z1202⟩⟩,⟨⟨Z288,Z1529,Z3222,Z288⟩,⟨Z613,(R u98 Z1942 98),Z4061,Z613⟩,⟨(R u27 Z935 27),(R (R (R u109 Z2326 109) u111 111) u125 125),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1230,(R u63 Z2824 63),Z1230,Z1230⟩⟩,⟨⟨(R Z351 u103 103),Z1551,(R u63 Z3265 63),(R Z351 u103 103)⟩,⟨(R u109 Z663 109),Z2064,(R (R Z4139 u48 48) u112 112),(R u109 Z663 109)⟩,⟨Z1023,Z2594,Z1023,Z1023⟩,⟨(R u82 Z1328 82),(R Z2938 u185 185),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1437,(R Z3017 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z489,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3924,Z489⟩,⟨(R u95 Z762 95),Z2166,(R u95 Z762 95),(R u95 Z762 95)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2693,(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),(R u95 Z1484 95),(R (R Z3119 u123 123) u128 128),(R u65 Z226 65)⟩,⟨(R Z559 u91 91),(R u98 Z1839 98),Z3970,(R Z559 u91 91)⟩,⟨Z809,Z2258,Z809,Z809⟩,⟨Z1214,(R u117 Z2787 117),Z1214,Z1214⟩⟩,⟨⟨Z300,Z1534,(R (R Z3226 u125 125) u128 128),Z300⟩,⟨Z618,(R u98 Z1949 98),Z4068,Z618⟩,⟨(R (R Z965 u81 81) u91 91),(R u109 Z2362 109),(R (R Z965 u81 81) u91 91),(R (R Z965 u81 81) u91 91)⟩,⟨(R u27 Z1248 27),(R Z2884 u184 184),(R u27 Z1248 27),(R u27 Z1248 27)⟩⟩,⟨⟨Z401,(R u127 (R u95 Z1594 95) 127),(R u63 Z3271 63),Z401⟩,⟨Z703,(R u109 Z2096 109),Z4156,Z703⟩,⟨(R u117 Z1058 117),(R Z2620 u179 179),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1337,(R (R Z2964 u123 123) u125 125),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1441 u91 91),(R u63 (R u27 Z3025 27) 63),(R u65 Z127 65)⟩,⟨(R Z510 u66 66),Z1781,Z3934,(R Z510 u66 66)⟩,⟨Z777,(R Z2195 u171 171),Z777,Z777⟩,⟨(R u95 Z1160 95),(R Z2699 u114 114),(R u95 Z1160 95),(R u95 Z1160 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1500,(R u63 Z3125 63),(R u65 Z238 65)⟩,⟨Z594,Z1852,Z3979,Z594⟩,⟨Z820,(R Z2270 u112 112),Z820,Z820⟩,⟨Z1222,Z2794,Z1222,Z1222⟩⟩,⟨⟨(R u39 Z316 39),Z1539,(R u63 Z3234 63),(R u39 Z316 39)⟩,⟨Z650,Z2011,Z4077,Z650⟩,⟨(R u82 Z998 82),Z2374,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R Z2906 u119 119) u128 128),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z405,Z1606,Z3488,Z405⟩,⟨Z718,Z2106,Z4165,Z718⟩,⟨(R u18 Z1081 18),(R (R Z2645 u119 119) u123 123),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u155 155),Z2994,(R (R (R u27 Z1364 27) u31 31) u155 155),(R (R (R u27 Z1364 27) u31 31) u155 155)⟩⟩⟩,⟨⟨⟨Z139,Z1454,(R u63 Z3035 63),Z139⟩,⟨(R u27 Z528 27),(R (R Z1795 u97 97) u103 103),Z3945,(R u27 Z528 27)⟩,⟨Z782,(R (R Z2217 u111 111) u123 123),Z782,Z782⟩,⟨Z1190,(R (R (R u117 Z2748 117) u119 119) u125 125),Z1190,Z1190⟩⟩,⟨⟨Z276,Z1513,(R Z3200 u190 190),Z276⟩,⟨Z606,(R u98 Z1932 98),Z4030,Z606⟩,⟨(R u82 Z907 82),(R u109 Z2311 109),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1226,(R u63 Z2811 63),Z1226,Z1226⟩⟩,⟨⟨Z331,Z1545,(R u63 Z3239 63),Z331⟩,⟨(R u109 Z654 109),(R (R Z2058 u103 103) u112 112),Z4122,(R u109 Z654 109)⟩,⟨(R u82 Z1009 82),(R u63 (R u39 Z2402 39) 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R Z2911 u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1631 u31 31) u160 160),Z3866,(R u65 Z443 65)⟩,⟨Z723,(R u98 Z2148 98),Z723,Z723⟩,⟨(R u82 Z1113 82),Z2678,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u27 Z1395 27),Z3001,(R u27 Z1395 27),(R u27 Z1395 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1432,(R Z3013 u114 114),(R u65 Z24 65)⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R (R Z3909 u48 48) u112 112),(R u65 Z452 65)⟩,⟨(R (R Z750 u31 31) u143 143),(R u98 Z2160 98),(R (R Z750 u31 31) u143 143),(R (R Z750 u31 31) u143 143)⟩,⟨(R u82 Z1121 82),Z2690,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u95 Z1475 95),Z3112,(R Z190 u66 66)⟩,⟨Z547,(R u98 Z1836 98),Z3960,Z547⟩,⟨Z794,Z2252,Z794,Z794⟩,⟨Z1205,(R u117 Z2781 117),Z1205,Z1205⟩⟩,⟨⟨Z289,Z1530,Z3223,Z289⟩,⟨Z615,(R u98 Z1943 98),Z4062,Z615⟩,⟨Z953,(R (R (R u109 Z2328 109) u111 111) u125 125),Z953,Z953⟩,⟨Z1231,(R u63 (R u39 Z2826 39) 63),Z1231,Z1231⟩⟩,⟨⟨(R Z352 u103 103),(R u127 (R u95 Z1583 95) 127),(R u63 Z3266 63),(R Z352 u103 103)⟩,⟨(R u109 Z664 109),(R u109 Z2091 109),(R (R Z4140 u48 48) u112 112),(R u109 Z664 109)⟩,⟨Z1025,(R Z2615 u179 179),Z1025,Z1025⟩,⟨(R u82 Z1329 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1438,(R u63 Z3019 63),(R u65 Z118 65)⟩,⟨Z497,Z1746,Z3925,Z497⟩,⟨(R u95 Z764 95),Z2170,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R (R Z1153 u31 31) u151 151),(R Z2694 u114 114),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1485 95),(R (R Z3120 u123 123) u128 128),(R u65 Z232 65)⟩,⟨(R Z562 u91 91),(R u98 Z1840 98),(R (R Z3972 u48 48) u112 112),(R Z562 u91 91)⟩,⟨Z814,Z2259,Z814,Z814⟩,⟨Z1215,(R u117 Z2788 117),Z1215,Z1215⟩⟩,⟨⟨Z308,Z1535,(R (R Z3227 u125 125) u128 128),Z308⟩,⟨Z621,(R u98 Z1950 98),(R (R Z4070 u48 48) u112 112),Z621⟩,⟨(R (R Z969 u81 81) u91 91),(R u109 Z2363 109),(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨Z1267,Z2897,Z1267,Z1267⟩⟩,⟨⟨Z402,(R u127 (R u95 Z1595 95) 127),(R u63 Z3273 63),Z402⟩,⟨Z714,(R u109 Z2097 109),Z4157,Z714⟩,⟨(R u117 Z1065 117),Z2623,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u27 Z1349 27),Z2965,(R u27 Z1349 27),(R u27 Z1349 27)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1442 u91 91),(R u63 Z3029 63),(R u65 Z128 65)⟩,⟨Z512,Z1782,Z3936,Z512⟩,⟨Z778,(R Z2196 u171 171),Z778,Z778⟩,⟨Z1182,(R u117 Z2732 117),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1503,(R u63 Z3128 63),(R u65 Z239 65)⟩,⟨Z595,(R u117 (R u109 Z1886 109) 117),Z3980,Z595⟩,⟨(R Z827 u112 112),(R Z2271 u112 112),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1223,Z2795,Z1223,Z1223⟩⟩,⟨⟨(R u39 Z319 39),Z1540,(R u63 Z3235 63),(R u39 Z319 39)⟩,⟨(R u109 Z651 109),(R u39 Z2021 39),Z4078,(R u109 Z651 109)⟩,⟨(R u82 Z999 82),Z2375,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1285 u81 81) u91 91),(R (R Z2907 u119 119) u128 128),(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1628 u31 31) u160 160),Z3489,(R u65 Z434 65)⟩,⟨Z719,(R u109 Z2109 109),Z4166,Z719⟩,⟨(R u82 Z1103 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u155 155),Z2995,(R (R (R u27 Z1366 27) u31 31) u155 155),(R (R (R u27 Z1366 27) u31 31) u155 155)⟩⟩⟩,⟨⟨⟨Z172,Z1457,(R u63 (R u27 Z3036 27) 63),Z172⟩,⟨(R u27 Z531 27),(R u98 Z1826 98),Z3946,(R u27 Z531 27)⟩,⟨Z783,(R (R Z2219 u111 111) u123 123),Z783,Z783⟩,⟨Z1191,(R (R (R u117 Z2750 117) u119 119) u125 125),Z1191,Z1191⟩⟩,⟨⟨Z281,Z1515,(R Z3201 u190 190),Z281⟩,⟨Z607,(R u98 Z1936 98),Z4050,Z607⟩,⟨(R u82 Z910 82),(R (R (R u109 Z2323 109) u111 111) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1227,(R u63 (R u39 Z2814 39) 63),Z1227,Z1227⟩⟩,⟨⟨Z332,Z1546,(R u63 Z3242 63),Z332⟩,⟨(R u109 Z657 109),(R (R Z2059 u103 103) u112 112),(R (R Z4135 u48 48) u112 112),(R u109 Z657 109)⟩,⟨(R u82 Z1011 82),Z2488,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),Z2912,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u95 Z1633 95),Z3868,(R u65 Z446 65)⟩,⟨Z724,(R u98 Z2151 98),Z724,Z724⟩,⟨(R u82 Z1114 82),Z2679,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u27 Z1399 27),Z3003,(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1433,(R Z3015 u114 114),(R u65 Z25 65)⟩,⟨Z455,(R u98 Z1736 98),Z3916,Z455⟩,⟨(R u95 Z753 95),(R u98 Z2161 98),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨Z1126,Z2691,Z1126,Z1126⟩⟩,⟨⟨(R u1 Z206 1),(R u95 Z1476 95),Z3113,(R u1 Z206 1)⟩,⟨Z551,(R u98 Z1837 98),Z3965,Z551⟩,⟨Z805,Z2253,Z805,Z805⟩,⟨Z1210,(R u117 Z2782 117),Z1210,Z1210⟩⟩,⟨⟨(R Z296 u66 66),Z1532,(R (R Z3224 u125 125) u128 128),(R Z296 u66 66)⟩,⟨Z616,(R u98 Z1944 98),Z4063,Z616⟩,⟨Z962,Z2329,Z962,Z962⟩,⟨Z1235,Z2859,Z1235,Z1235⟩⟩,⟨⟨Z353,(R u127 (R u95 Z1588 95) 127),(R u63 Z3268 63),Z353⟩,⟨Z665,Z2093,Z4154,Z665⟩,⟨(R (R Z1048 u17 17) u53 53),(R Z2616 u179 179),(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨(R u82 Z1331 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1439,(R u63 Z3023 63),(R u65 Z125 65)⟩,⟨Z498,(R u39 Z1763 39),Z3929,Z498⟩,⟨(R u95 Z767 95),(R Z2191 u171 171),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z2696 u114 114),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1487 95),(R (R Z3122 u123 123) u128 128),(R u65 Z233 65)⟩,⟨(R Z564 u91 91),(R u98 Z1841 98),Z3975,(R Z564 u91 91)⟩,⟨Z815,Z2265,Z815,Z815⟩,⟨Z1216,(R u117 Z2789 117),Z1216,Z1216⟩⟩,⟨⟨(R u39 Z309 39),Z1536,(R u63 Z3232 63),(R u39 Z309 39)⟩,⟨Z646,(R (R u39 Z1979 39) u167 167),Z4073,Z646⟩,⟨(R u18 Z983 18),(R u109 Z2364 109),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1268,Z2898,Z1268,Z1268⟩⟩,⟨⟨Z403,(R u127 (R u95 Z1599 95) 127),Z3317,Z403⟩,⟨Z715,(R u109 Z2102 109),Z4163,Z715⟩,⟨(R u117 Z1069 117),(R (R Z2641 u119 119) u123 123),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u27 Z1350 27),Z2966,(R u27 Z1350 27),(R u27 Z1350 27)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1444 u91 91),(R u63 Z3030 63),(R u65 Z129 65)⟩,⟨(R u27 Z518 27),Z1792,Z3938,(R u27 Z518 27)⟩,⟨Z779,Z2198,Z779,Z779⟩,⟨Z1184,(R u117 Z2736 117),Z1184,Z1184⟩⟩,⟨⟨Z244,Z1504,(R u63 Z3137 63),Z244⟩,⟨Z599,(R u109 Z1887 109),(R (R Z4025 u48 48) u112 112),Z599⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u109 Z2307 109),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1224,Z2799,Z1224,Z1224⟩⟩,⟨⟨(R u39 Z320 39),Z1541,(R u63 Z3237 63),(R u39 Z320 39)⟩,⟨Z652,Z2053,(R (R Z4115 u48 48) u112 112),Z652⟩,⟨(R u82 Z1000 82),(R u63 (R u39 Z2399 39) 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1287 u81 81) u91 91),(R (R Z2909 u119 119) u128 128),(R (R Z1287 u81 81) u91 91),(R (R Z1287 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1629 u31 31) u160 160),Z3517,(R u65 Z437 65)⟩,⟨Z720,(R Z2114 u97 97),Z4167,Z720⟩,⟨(R u82 Z1107 82),Z2647,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u155 155),Z2997,(R (R (R u27 Z1367 27) u31 31) u155 155),(R (R (R u27 Z1367 27) u31 31) u155 155)⟩⟩⟩,⟨⟨⟨Z184,Z1466,(R u63 (R u27 Z3037 27) 63),Z184⟩,⟨Z539,(R u98 Z1827 98),(R (R Z3952 u48 48) u112 112),Z539⟩,⟨Z785,(R (R Z2221 u111 111) u123 123),Z785,Z785⟩,⟨Z1192,(R (R u117 Z2751 117) u125 125),Z1192,Z1192⟩⟩,⟨⟨Z282,Z1516,Z3220,Z282⟩,⟨Z611,(R u98 Z1937 98),(R (R Z4056 u48 48) u112 112),Z611⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u109 Z2324 109) u111 111),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1228,(R u63 Z2815 63),Z1228,Z1228⟩⟩,⟨⟨(R Z349 u103 103),Z1547,(R u63 Z3244 63),(R Z349 u103 103)⟩,⟨(R u109 Z659 109),(R (R Z2061 u103 103) u112 112),(R (R Z4137 u48 48) u112 112),(R u109 Z659 109)⟩,⟨(R u82 Z1012 82),(R u117 Z2525 117),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),(R Z2934 u185 185),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u95 Z1634 95),Z3897,(R u65 Z447 65)⟩,⟨(R (R Z747 u31 31) u143 143),(R u98 Z2152 98),(R (R Z747 u31 31) u143 143),(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z1115 82),Z2680,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u27 Z1400 27),Z3004,(R u27 Z1400 27),(R u27 Z1400 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1436,(R Z3016 u114 114),(R u65 Z28 65)⟩,⟨Z486,(R u98 Z1739 98),Z3919,Z486⟩,⟨(R u95 Z756 95),(R u98 Z2163 98),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨Z1129,Z2692,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z225 65),Z1478,(R (R Z3118 u123 123) u128 128),(R u65 Z225 65)⟩,⟨Z556,(R u98 Z1838 98),Z3966,Z556⟩,⟨Z808,Z2257,Z808,Z808⟩,⟨Z1212,(R u117 Z2783 117),Z1212,Z1212⟩⟩,⟨⟨(R Z298 u66 66),Z1533,(R (R Z3225 u125 125) u128 128),(R Z298 u66 66)⟩,⟨Z617,(R u98 Z1948 98),Z4064,Z617⟩,⟨(R (R Z964 u81 81) u91 91),(R u109 Z2361 109),(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨(R u27 Z1247 27),(R Z2881 u184 184),(R u27 Z1247 27),(R u27 Z1247 27)⟩⟩,⟨⟨Z400,(R u127 (R u95 Z1589 95) 127),(R u63 Z3269 63),Z400⟩,⟨Z702,Z2094,Z4155,Z702⟩,⟨Z1057,(R Z2619 u179 179),Z1057,Z1057⟩,⟨(R u82 Z1332 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1440,(R u63 Z3024 63),(R u65 Z126 65)⟩,⟨(R Z509 u66 66),Z1780,(R (R Z3931 u48 48) u112 112),(R Z509 u66 66)⟩,⟨(R Z772 u111 111),(R Z2193 u171 171),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u95 Z1157 95),(R Z2697 u114 114),(R u95 Z1157 95),(R u95 Z1157 95)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1498 u125 125),(R Z3123 u128 128),(R u65 Z237 65)⟩,⟨Z593,Z1850,Z3977,Z593⟩,⟨Z817,Z2269,Z817,Z817⟩,⟨Z1218,Z2793,Z1218,Z1218⟩⟩,⟨⟨(R u39 Z310 39),Z1538,(R u63 Z3233 63),(R u39 Z310 39)⟩,⟨(R u109 Z648 109),(R (R u39 Z1983 39) u167 167),Z4075,(R u109 Z648 109)⟩,⟨(R u82 Z997 82),(R u109 Z2365 109),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1280,Z2901,Z1280,Z1280⟩⟩,⟨⟨Z404,(R u95 (R Z1600 u91 91) 95),Z3318,Z404⟩,⟨Z716,(R u109 Z2103 109),Z4164,Z716⟩,⟨(R Z1070 u81 81),(R (R Z2642 u119 119) u123 123),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u155 155),Z2992,(R (R (R u27 Z1363 27) u31 31) u155 155),(R (R (R u27 Z1363 27) u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1447,(R u63 (R u27 Z3031 27) 63),(R u65 Z130 65)⟩,⟨(R u27 Z522 27),(R (R Z1794 u97 97) u103 103),Z3939,(R u27 Z522 27)⟩,⟨Z780,Z2211,Z780,Z780⟩,⟨Z1187,(R (R (R u117 Z2747 117) u119 119) u125 125),Z1187,Z1187⟩⟩,⟨⟨Z275,Z1510,Z3177,Z275⟩,⟨Z605,(R u117 (R u109 Z1898 109) 117),Z4028,Z605⟩,⟨(R u82 Z906 82),(R u109 Z2309 109),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1225,(R Z2805 u114 114),Z1225,Z1225⟩⟩,⟨⟨Z328,Z1542,(R u63 Z3238 63),Z328⟩,⟨(R u109 Z653 109),Z2056,Z4118,(R u109 Z653 109)⟩,⟨(R u82 Z1007 82),(R u63 Z2401 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1630 u31 31) u160 160),Z3546,(R u65 Z441 65)⟩,⟨Z721,(R u98 Z2145 98),Z721,Z721⟩,⟨(R u82 Z1109 82),Z2652,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1394,Z2998,Z1394,Z1394⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1470 u31 31) u157 157),(R Z3093 u188 188),Z185⟩,⟨Z542,(R u98 Z1828 98),Z3955,Z542⟩,⟨Z789,(R (R Z2222 u111 111) u123 123),Z789,Z789⟩,⟨Z1200,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1200,Z1200⟩⟩,⟨⟨Z287,Z1528,Z3221,Z287⟩,⟨Z612,(R u98 Z1938 98),Z4059,Z612⟩,⟨Z917,(R (R (R u109 Z2325 109) u111 111) u125 125),Z917,Z917⟩,⟨Z1229,(R u63 (R u39 Z2823 39) 63),Z1229,Z1229⟩⟩,⟨⟨(R Z350 u103 103),Z1548,(R (R u63 (R Z3247 u31 31) 63) u191 191),(R Z350 u103 103)⟩,⟨(R u109 Z660 109),(R (R Z2062 u103 103) u112 112),(R (R Z4138 u48 48) u112 112),(R u109 Z660 109)⟩,⟨Z1021,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1021,Z1021⟩,⟨(R u82 Z1325 82),(R Z2935 u185 185),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u95 Z1637 95),Z3902,(R u65 Z449 65)⟩,⟨(R (R Z748 u31 31) u143 143),(R u98 Z2154 98),(R (R Z748 u31 31) u143 143),(R (R Z748 u31 31) u143 143)⟩,⟨(R u82 Z1119 82),Z2681,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u27 Z1401 27),Z3007,(R u27 Z1401 27),(R u27 Z1401 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
