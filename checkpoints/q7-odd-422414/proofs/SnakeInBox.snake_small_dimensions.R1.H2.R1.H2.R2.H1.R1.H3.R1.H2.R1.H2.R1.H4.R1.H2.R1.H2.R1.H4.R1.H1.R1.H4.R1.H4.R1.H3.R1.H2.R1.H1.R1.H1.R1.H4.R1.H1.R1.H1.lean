import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96768768688294) (lf 549489737577611290) (lf 133052584837166)) (node (lf 113811198697607) (lf 833265998702641304) (lf 132506789404841) (lf 113811198697607)) (node (lf 7969822190145161576584) (lf 15638077641) (lf 1099011914909499570) (lf 7969822190145161576584)) (node (lf 1417385) (lf 8265082710607389065360) (lf 8658034785) (lf 1417385))) (node (node (lf 110511187370119) (lf 1080961229026328720) (lf 6510338135) (lf 131953878499386)) (node (lf 10134659219) (lf 103366643761306) (lf 129758144512170) (lf 10134659219)) (node (lf 837756402512576650) (lf 128656552321162) (lf 1990839) (lf 837756402512576650)) (node (lf 11879653543) (lf 14295916693) (lf 3318163) (lf 11879653543))) (node (node (lf 13624500363) (lf 4094107701) (lf 123709890961569) (lf 136353267253326)) (node (lf 954862087519248530) (lf 4228309023) (lf 7584210991) (lf 954862087519248530)) (node (lf 88521357582479) (lf 4058707078566841466894) (lf 16712016089) (lf 88521357582479)) (node (lf 129204361732267) (lf 14564384919) (lf 100065759117336) (lf 129204361732267))) (node (node (lf 43433863553039) (lf 12416639143) (lf 61029942616135) (lf 133056611369066)) (node (lf 118207768879239) (lf 127007083520135) (lf 132506789224625) (lf 118207768879239)) (node (lf 53328528777233) (lf 62128917192721) (lf 16376365244) (lf 53328528777233)) (node (lf 11611234445) (lf 119311441666201) (lf 131951865233436) (lf 11611234445)))) (node (node (node (lf 9799024774) (lf 96218677297294) (lf 6510321741) (lf 117659958689846)) (node (lf 7600842271574514024582) (lf 1531963) (lf 136904835670185) (lf 7600842271574514024582)) (node (lf 3959660571) (lf 15638012041) (lf 16443662549) (lf 3959660571)) (node (lf 1368103) (lf 5839167571) (lf 3326211) (lf 1368103))) (node (node (lf 900812294652502150) (lf 63225878470707) (lf 778319) (lf 1835104)) (node (lf 12013723795) (lf 103916399665309) (lf 1639371844329504812) (lf 12013723795)) (node (lf 121508719763613) (lf 15906480331) (lf 1117025763931635894) (lf 121508719763613)) (node (lf 12416589993) (lf 16443482325) (lf 3252619) (lf 12416589993))) (node (node (lf 112709673787531) (lf 12685090997) (lf 123709823844512) (lf 133055269191766)) (node (lf 47830836387863) (lf 1745097) (lf 7449927759) (lf 47830836387863)) (node (lf 87971601793166) (lf 114912858267791) (lf 8255332459) (lf 87971601793166)) (node (lf 129205167055019) (lf 1777753) (lf 123155503644696) (lf 129205167055019))) (node (node (lf 113809185431691) (lf 828762948696850582) (lf 495452590436827174) (lf 136355683172466)) (node (lf 100615985488007) (lf 1035945575865450695) (lf 132506722107568) (lf 100615985488007)) (node (lf 123705863954589) (lf 132505178595529) (lf 1056891) (lf 123705863954589)) (node (lf 15906250925) (lf 136903762026649) (lf 113260301500446) (lf 15906250925)))) (node (node (node (lf 10134610055) (lf 97318524526737) (lf 123709890928797) (lf 131953610063926)) (node (lf 114910844559501) (lf 4501284809600976371738) (lf 1925227) (lf 114910844559501)) (node (lf 87421711769739) (lf 7181295691) (lf 16443416757) (lf 87421711769739)) (node (lf 96218610196615) (lf 7718199315) (lf 3326245) (lf 96218610196615))) (node (node (lf 10403029131) (lf 133603213615283) (lf 6375989279) (lf 1982578)) (node (lf 14161436819) (lf 12685107357) (lf 15906726093) (lf 14161436819)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 70926621024345) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 1761367) (lf 86871082516496) (lf 15637881001))) (node (node (lf 918820095555379338) (lf 16443220149) (lf 1859683) (lf 131956428636256)) (node (lf 47832447049751) (lf 56630151028807) (lf 62129856913489) (lf 47832447049751)) (node (lf 18144022470681) (lf 114363102478478) (lf 8255266875) (lf 18144022470681)) (node (lf 1053944579064430763) (lf 66526963769369) (lf 136349643374616) (lf 1053944579064430763))) (node (node (lf 96217938927759) (lf 66524279136281) (lf 15504007335) (lf 96217938927759)) (node (lf 7896026202252887867526) (lf 1646665) (lf 549502933931933778) (lf 7896026202252887867526)) (node (lf 88521223381137) (lf 132506252353741) (lf 1007727) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 136903761928345) (lf 128653464518686) (lf 8707709976289488486540)))) (node (node (node (lf 13355901063) (lf 132503030849681) (lf 14832803997) (lf 113262180548666)) (node (lf 7674638247921714299016) (lf 102816351084699) (lf 4501501008774590709802) (lf 7674638247921714299016)) (node (lf 102815008776339) (lf 113813212455051) (lf 2040023) (lf 102815008776339)) (node (lf 127005338427527) (lf 133055135768722) (lf 3178821) (lf 127005338427527))) (node (node (lf 11476787339) (lf 837769598330101906) (lf 4722803383716721393696) (lf 126457662455886)) (node (lf 99516339658901) (lf 4228341815) (lf 1080994218401956012) (lf 99516339658901)) (node (lf 1302559) (lf 61028331806795) (lf 576527279736946744) (lf 1302559)) (node (lf 58827831894059) (lf 423386749323493398) (lf 126453501706256) (lf 58827831894059))) (node (node (lf 43431850270731) (lf 279253966913847318) (lf 15705358563) (lf 131956831289446)) (node (lf 118207768879251) (lf 118211393167559) (lf 4722875450107657584688) (lf 118207768879251)) (node (lf 53328528793625) (lf 44535523155985) (lf 16443482301) (lf 53328528793625)) (node (lf 1417261) (lf 123709622509769) (lf 117658213859356) (lf 1417261))) (node (node (lf 113810124955787) (lf 136901614297257) (lf 1908841) (lf 113810124955787)) (node (lf 6789122479188201341064) (lf 14564270279) (lf 16443662563) (lf 6789122479188201341064)) (node (lf 725166411895472272) (lf 123709085524113) (lf 909375) (lf 725166411895472272)) (node (lf 4058562945784431820814) (lf 5570650139) (lf 1425454) (lf 4058562945784431820814))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 549490837089239066) (lf 102266795671606)) (node (lf 113811198828687) (lf 1116994424628740264) (lf 136905372803273) (lf 113811198828687)) (node (lf 7969822190145161560200) (lf 14027399305) (lf 2007157) (lf 7969822190145161560200)) (node (lf 1482921) (lf 8855378520966094717072) (lf 8657969249) (lf 1482921))) (node (node (lf 92919001391241) (lf 1080961229026295952) (lf 6510338127) (lf 133053390143546)) (node (lf 10403094675) (lf 102816283967642) (lf 129758144315562) (lf 10403094675)) (node (lf 3394471143134332141580) (lf 1679437) (lf 1892567) (lf 3394471143134332141580)) (node (lf 12416524455) (lf 14832836821) (lf 3342691) (lf 12416524455))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 123709890896033) (lf 123159664394326)) (node (lf 954862087519273109) (lf 4228243487) (lf 7449960551) (lf 954862087519273109)) (node (lf 720663361889681550) (lf 4058707078016750108686) (lf 136905641238745) (lf 720663361889681550)) (node (lf 102815948431499) (lf 14430134471) (lf 1245208) (lf 102815948431499))) (node (node (lf 43433863667727) (lf 12282388647) (lf 495453140528414790) (lf 136355146301546)) (node (lf 118209782161559) (lf 127008023109831) (lf 132506990739664) (lf 118209782161559)) (node (lf 53328528744465) (lf 123709085573325) (lf 15839494332) (lf 53328528744465)) (node (lf 15906218155) (lf 136903762043033) (lf 100066161770526) (lf 15906218155)))) (node (node (node (lf 9597689991) (lf 1450033) (lf 6510321693) (lf 123157516910646)) (node (lf 1187857) (lf 4501284810151336230954) (lf 1080992019110232232) (lf 1187857)) (node (lf 2080595979) (lf 8560262142083443769480) (lf 16443662517) (lf 2080595979)) (node (lf 56628540203047) (lf 7718215763) (lf 3350935) (lf 56628540203047))) (node (node (lf 900812294652559497) (lf 63225878437907) (lf 778271) (lf 1884262)) (node (lf 14161207443) (lf 12685107381) (lf 16175177963) (lf 14161207443)) (node (lf 121506572181645) (lf 14832771277) (lf 2039929) (lf 121506572181645)) (node (lf 11879653513) (lf 14832803989) (lf 3187075) (lf 11879653513))) (node (node (lf 95118293082253) (lf 12416622741) (lf 123709823778976) (lf 136353804124246)) (node (lf 47832447000599) (lf 1745101) (lf 7449927727) (lf 47832447000599)) (node (lf 87971601760398) (lf 113813078204559) (lf 1007731) (lf 87971601760398)) (node (lf 129204361715851) (lf 66526963769431) (lf 126454038577176) (lf 129204361715851))) (node (node (lf 87420906365063) (lf 1515577) (lf 128108608643239) (lf 87420906365063)) (node (lf 118208171532423) (lf 963883583378350214) (lf 1085497268139327664) (lf 118208171532423)) (node (lf 88521357598865) (lf 132506252353743) (lf 1056879) (lf 88521357598865)) (node (lf 12684992653) (lf 136904298930377) (lf 117658348077086) (lf 12684992653)))) (node (node (node (lf 11208351879) (lf 132503030849709) (lf 15101305037) (lf 133053121708086)) (node (lf 114910844690577) (lf 103916399648939) (lf 61030076604459) (lf 114910844690577)) (node (lf 102815008792731) (lf 7181262859) (lf 1117027414004367540) (lf 102815008792731)) (node (lf 127005338443943) (lf 118211795902611) (lf 3162411) (lf 127005338443943))) (node (node (lf 11476770955) (lf 102816619585683) (lf 1843297) (lf 2031736)) (node (lf 7748434236364146507923) (lf 12685058205) (lf 15906726061) (lf 7748434236364146507923)) (node (lf 8117414157133615939724) (lf 8707854109071898132620) (lf 576527280542384216) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 48934106587159) (lf 102264245534736) (lf 8560118009301034123400))) (node (node (lf 918828891648401546) (lf 1499191) (lf 63229100089443) (lf 133055940280416)) (node (lf 47832446984199) (lf 56630687899719) (lf 4722875450107926216752) (lf 47832446984199)) (node (lf 18144022470673) (lf 114363102445710) (lf 1007675) (lf 18144022470673)) (node (lf 1053937981860438154) (lf 123709622509781) (lf 86871887822876) (lf 1053937981860438154))) (node (node (lf 113810124972175) (lf 101717107974297) (lf 127008828350631) (lf 113810124972175)) (node (lf 7896026205551422750854) (lf 5436416071) (lf 549502933931933746) (lf 7896026205551422750854)) (node (lf 123705863938201) (lf 123709085556881) (lf 1007711) (lf 123705863938201)) (node (lf 1433647) (lf 9150593986187843240136) (lf 131951999451166) (lf 1433647)))) (node (node (node (lf 13356032135) (lf 132503030833297) (lf 14832738461) (lf 123157785346106)) (node (lf 7674638256168252850316) (lf 846779546229620890) (lf 130307900137643) (lf 7674638256168252850316)) (node (lf 102815008776331) (lf 129206509461643) (lf 2039991) (lf 102815008776331)) (node (lf 1035923583082487942) (lf 14564368595) (lf 3293509) (lf 1035923583082487942))) (node (node (lf 13624270987) (lf 1089971177462849682) (lf 4722803383716721328160) (lf 128656685744206)) (node (lf 117108525703317) (lf 4228341807) (lf 7584211051) (lf 117108525703317)) (node (lf 34636696870935) (lf 61028197556295) (lf 16712114409) (lf 34636696870935)) (node (lf 58827831861259) (lf 423386199232135190) (lf 133050571571216) (lf 58827831861259))) (node (node (lf 43431850270727) (lf 279253416822489110) (lf 16242229475) (lf 133056342933606)) (node (lf 87421443301511) (lf 127007486189767) (lf 132507057856721) (lf 87421443301511)) (node (lf 53328528793617) (lf 62128917192783) (lf 15906611389) (lf 53328528793617)) (node (lf 7315234859) (lf 136904298930391) (lf 123155772080156) (lf 7315234859))) (node (node (lf 113811198697611) (lf 136901614297241) (lf 66528037642343) (lf 113811198697611)) (node (lf 7969714099905612644488) (lf 15638012103) (lf 16443662515) (lf 7969714099905612644488)) (node (lf 1008894837821505680) (lf 132505178546321) (lf 778303) (lf 1008894837821505680)) (node (lf 4058562945234340462606) (lf 549490837760393290) (lf 123156980039726) (lf 4058562945234340462606))))) (node (node (node (node (lf 1204359) (lf 96768768688270) (lf 1810525) (lf 1490998)) (node (lf 7600770206283894702214) (lf 1116994424628740248) (lf 136905372803241) (lf 7600770206283894702214)) (node (lf 1269787) (lf 15638143177) (lf 1675403390463148084) (lf 1269787)) (node (lf 1482925) (lf 8855446076609772716176) (lf 3162371) (lf 1482925))) (node (node (lf 110511187435657) (lf 1080961228892078224) (lf 6510338079) (lf 1687630)) (node (lf 12013707411) (lf 1548349) (lf 129207784521898) (lf 12013707411)) (node (lf 103914654638235) (lf 14027432139) (lf 1892535) (lf 103914654638235)) (node (lf 11342766217) (lf 16443449557) (lf 3178861) (lf 11342766217))) (node (node (lf 15944059559947) (lf 12685058227) (lf 123709622460577) (lf 126458199326806)) (node (lf 1237015) (lf 178126521466952) (lf 7449960527) (lf 1237015)) (node (lf 720663361889681550) (lf 114912858300615) (lf 136905641238713) (lf 720663361889681550)) (node (lf 129205167038635) (lf 14430036119) (lf 113259898847256) (lf 129205167038635))) (node (node (lf 87420906365067) (lf 12282388631) (lf 495453140528414758) (lf 133057014022256)) (node (lf 100615985488019) (lf 118211393151111) (lf 132506990739632) (lf 100615985488019)) (node (lf 88521357631641) (lf 132505178595533) (lf 134156258083004) (lf 88521357631641)) (node (lf 12685025453) (lf 136904298930389) (lf 102265185058846) (lf 12685025453)))) (node (node (node (lf 10134560903) (lf 62125695688749) (lf 6241755165) (lf 126456051843126)) (node (lf 97316511015053) (lf 4501284810151336230938) (lf 1117020816129196200) (lf 97316511015053)) (node (lf 3959676955) (lf 1663051) (lf 16712114389) (lf 3959676955)) (node (lf 56628540137479) (lf 7718232147) (lf 3178789) (lf 56628540137479))) (node (node (lf 1138699) (lf 102816619602099) (lf 6376054863) (lf 1917034)) (node (lf 12013756563) (lf 103916399599773) (lf 132507057873101) (lf 12013756563)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 66528306077785) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 16443416725) (lf 83572547584016) (lf 15637815465))) (node (node (lf 112710479126669) (lf 16443187381) (lf 123709555343520) (lf 126458870415456)) (node (lf 47830836371475) (lf 14228750536) (lf 7449731119) (lf 47830836371475)) (node (lf 87421510402190) (lf 114363102478534) (lf 8255332411) (lf 87421510402190)) (node (lf 129205167022219) (lf 53332287348761) (lf 128653061865496) (lf 129205167022219))) (node (node (lf 96216999387271) (lf 66524279136309) (lf 15638257831) (lf 96216999387271)) (node (lf 118209782210711) (lf 1035941177416278150) (lf 1990771) (lf 118209782210711)) (node (lf 123705863954585) (lf 123709085573265) (lf 1056863) (lf 123705863954585)) (node (lf 15906349229) (lf 123709622395033) (lf 123155906297886) (lf 15906349229)))) (node (node (node (lf 13355835527) (lf 97318524493969) (lf 123709890863261) (lf 136351656640566)) (node (lf 6493974569610265067656) (lf 103916399648923) (lf 4501501009324950700106) (lf 6493974569610265067656)) (node (lf 102814874558611) (lf 12175328513094859710474) (lf 2040051) (lf 102814874558611)) (node (lf 100617059360903) (lf 133055269994707) (lf 3244349) (lf 100617059360903))) (node (node (lf 13624254603) (lf 133603213631667) (lf 53332555800657) (lf 117661569302606)) (node (lf 86321931657363) (lf 12684992669) (lf 16175177933) (lf 86321931657363)) (node (lf 8117414155484147122316) (lf 1695823) (lf 576527280542384184) (lf 8117414155484147122316)) (node (lf 1400875) (lf 423386749323591750) (lf 1179664) (lf 1400875))) (node (node (lf 918828892453707914) (lf 279253966913945638) (lf 194621209395299) (lf 136354475212896)) (node (lf 87421443301523) (lf 56630687948871) (lf 4169459615997977296944) (lf 87421443301523)) (node (lf 53328528793629) (lf 113813011087502) (lf 16443613405) (lf 53328528793629)) (node (lf 1053944578930204810) (lf 136903762043093) (lf 100066027552796) (lf 1053944578930204810))) (node (node (lf 113811198713999) (lf 136901614297269) (lf 15503777959) (lf 113811198713999)) (node (lf 1253401) (lf 7047094345) (lf 549502933931802674) (lf 1253401)) (node (lf 123705863938193) (lf 132505178579089) (lf 1007679) (lf 123705863938193)) (node (lf 4058562945784431853606) (lf 9150562459341049888920) (lf 133051511095326) (lf 4058562945784431853606)))) (node (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 1008927826794610844) (lf 126456320278586)) (node (lf 7674638256168252850312) (lf 103366643826858) (lf 129207851638955) (lf 7674638256168252850312)) (node (lf 711654513434574986) (lf 128656686547147) (lf 1990887) (lf 711654513434574986)) (node (lf 1035927981128999046) (lf 14832804051) (lf 3342661) (lf 1035927981128999046))) (node (node (lf 11476885643) (lf 1089973376486105234) (lf 4722803383716452892704) (lf 131955220676686)) (node (lf 810733705035423890) (lf 4228341791) (lf 7584211047) (lf 810733705035423890)) (node (lf 88521357615255) (lf 4058707078566841499718) (lf 16712114393) (lf 88521357615255)) (node (lf 10994736881380184383498) (lf 14564384979) (lf 85772107743256) (lf 10994736881380184383498))) (node (node (lf 25840603766799) (lf 101717107957927) (lf 16242262243) (lf 136354877866086)) (node (lf 100615985504407) (lf 113812943986823) (lf 132507057856689) (lf 100615985504407)) (node (lf 18143888220177) (lf 53331750412305) (lf 16376496348) (lf 18143888220177)) (node (lf 11879686315) (lf 123709622509721) (lf 126454307012636) (lf 11879686315))) (node (node (lf 96217938911367) (lf 136901614280857) (lf 136905372803303) (lf 96217938911367)) (node (lf 7969822190145161576596) (lf 13490512009) (lf 134706483716275) (lf 7969822190145161576596)) (node (lf 1008894837687255184) (lf 132506252353681) (lf 576527829895462974) (lf 1008894837687255184)) (node (lf 97318524510351) (lf 549490837760393242) (lf 126455514972206) (lf 97318524510351))))) (node (node (node (node (lf 1204363) (lf 96768768655502) (lf 6510321749) (lf 113261912113206)) (node (lf 7600842263877932630150) (lf 1116994424628641944) (lf 132506789159081) (lf 7600842263877932630150)) (node (lf 2080612379) (lf 14564270217) (lf 16712114419) (lf 2080612379)) (node (lf 12081004712) (lf 1728595) (lf 3187075) (lf 12081004712))) (node (node (lf 900812294115631238) (lf 1466419) (lf 778327) (lf 1753174)) (node (lf 10403111059) (lf 1423171021246464044) (lf 1941613) (lf 10403111059)) (node (lf 121506840682651) (lf 14832738507) (lf 1761463) (lf 121506840682651)) (node (lf 15637749927) (lf 14564368533) (lf 3309941) (lf 15637749927))) (node (node (lf 86321394720907) (lf 16443154611) (lf 123709823844560) (lf 128657222615126)) (node (lf 30238650343447) (lf 1679561) (lf 7449960495) (lf 30238650343447)) (node (lf 87971601793174) (lf 114912858300559) (lf 1121530463204868280) (lf 87971601793174)) (node (lf 102816082649227) (lf 972895731106496662) (lf 117657945423896) (lf 102816082649227))) (node (node (lf 96216999387275) (lf 12282290327) (lf 495453140528185382) (lf 136355548954736)) (node (lf 118208171532435) (lf 127007486173319) (lf 132506990543024) (lf 118208171532435)) (node (lf 88521357631633) (lf 123709085573321) (lf 134156258083004) (lf 88521357631633)) (node (lf 11879686285) (lf 123709622493337) (lf 1294366) (lf 11879686285)))) (node (node (node (lf 11208302727) (lf 62125695688721) (lf 15101305045) (lf 128655075131446)) (node (lf 97317584773263) (lf 4501284810151336165402) (lf 1117024664621220008) (lf 97317584773263)) (node (lf 87421711769747) (lf 7181279307) (lf 16712114357) (lf 87421711769747)) (node (lf 100617059377319) (lf 5839151123) (lf 3227941) (lf 100617059377319))) (node (node (lf 9597722763) (lf 102816485367955) (lf 6376054815) (lf 1966192)) (node (lf 14161240211) (lf 12685107373) (lf 132507057873069) (lf 14161240211)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 66528305946681) (lf 8117288054694580748428)) (node (lf 12416524425) (lf 9003002018649834406036) (lf 85771570872336) (lf 12416524425))) (node (node (lf 774704907479523466) (lf 12685058197) (lf 1013430876934635680) (lf 128657893703776)) (node (lf 47830836371463) (lf 1630279) (lf 1974385) (lf 47830836371463)) (node (lf 1318945) (lf 936862535504150670) (lf 1007723) (lf 1318945)) (node (lf 837765199746654346) (lf 66526426882073) (lf 131951596797976) (lf 837765199746654346))) (node (node (lf 113809185431687) (lf 66524279136297) (lf 128108608413863) (lf 113809185431687)) (node (lf 118209782145159) (lf 1035945575462789254) (lf 67627817787443) (lf 118209782145159)) (node (lf 123705863954577) (lf 132505178595473) (lf 1056831) (lf 123705863954577)) (node (lf 15906218125) (lf 136904298930329) (lf 126454441230366) (lf 15906218125)))) (node (node (node (lf 11208417415) (lf 132503030849705) (lf 15101304989) (lf 1523770)) (node (lf 7674566190327676371080) (lf 103916399583387) (lf 4501501009324950700074) (lf 7674566190327676371080)) (node (lf 102814874558603) (lf 129206509478091) (lf 2040039) (lf 102814874558603)) (node (lf 127005875364007) (lf 117661972979858) (lf 3350935) (lf 127005875364007))) (node (node (lf 10403045515) (lf 133603213598867) (lf 3579091739248066953248) (lf 123159127523406)) (node (lf 117108257235091) (lf 851282596235411612) (lf 16175177901) (lf 117108257235091)) (node (lf 8117414157133615890572) (lf 44535523139655) (lf 576527280542253112) (lf 8117414157133615890572)) (node (lf 58827831877675) (lf 423386749323591702) (lf 113259361976336) (lf 58827831877675))) (node (node (lf 1171471) (lf 279253966913945622) (lf 133606435250403) (lf 128658296356966)) (node (lf 100615582834835) (lf 56630151012359) (lf 4722875450107926020144) (lf 100615582834835)) (node (lf 18144022437905) (lf 1712209) (lf 16443613373) (lf 18144022437905)) (node (lf 1053944579064422538) (lf 119311441764505) (lf 1277980) (lf 1053944579064422538))) (node (node (lf 96217938911371) (lf 101717107875993) (lf 1044962122311188646) (lf 96217938911371)) (node (lf 101715631349911) (lf 14027399367) (lf 549502383035138098) (lf 101715631349911)) (node (lf 123705863905425) (lf 132506252353737) (lf 909407) (lf 123705863905425)) (node (lf 4058562945784431853582) (lf 8255152211) (lf 136350046027806) (lf 4058562945784431853582)))) (node (node (node (lf 84122371432583) (lf 797232803100295312) (lf 794719) (lf 128655343566906)) (node (lf 7674638256168252833928) (lf 103366643826842) (lf 129758144512202) (lf 7674638256168252833928)) (node (lf 837755303000948874) (lf 113263389532298) (lf 1990871) (lf 837755303000948874)) (node (lf 1035927981531652230) (lf 16443416787) (lf 3342667) (lf 1035927981531652230))) (node (node (lf 13624369291) (lf 7852171315) (lf 123709890961617) (lf 133054732320846)) (node (lf 954862087250813074) (lf 4228309039) (lf 7584211023) (lf 954862087250813074)) (node (lf 88521357615247) (lf 4058707078566841499662) (lf 16712114361) (lf 88521357615247)) (node (lf 102816082665643) (lf 14564384967) (lf 86871619387416) (lf 102816082665643))) (node (node (lf 43432789811215) (lf 12416639155) (lf 1892455) (lf 131957099724906)) (node (lf 118208171548823) (lf 118210990497927) (lf 132507057660081) (lf 118208171548823)) (node (lf 53328528777241) (lf 62127843434513) (lf 16376496316) (lf 53328528777241)) (node (lf 12684992683) (lf 136903762043081) (lf 128653330300956) (lf 12684992683))) (node (node (lf 113810124955783) (lf 136901614182553) (lf 132506789404873) (lf 113810124955783)) (node (lf 7969822186296669536392) (lf 14564335817) (lf 16309313715) (lf 7969822186296669536392)) (node (lf 160532187676712) (lf 8855446076609906966728) (lf 8658034801) (lf 160532187676712)) (node (lf 96218744414351) (lf 549490837760327706) (lf 131953073193006) (lf 96218744414351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e2da820f0bf1 0x19ae25e84bf0c71 0xd42336c2ff0599 0x1362337c35505ee) (w 0x13042fe4671841e 0x132c2ff45fd8cb2 0x19522fec5fd097a 0x172a2ffc64d08f6)) (q (w 0xf442e7467387a2 0x193233ac6670ca2 0xb32339c65d0ce6 0x109421e467787c2) (w 0x19e62a9857c884b 0x16e632c83610b71 0x19b233dc4bd0af9 0xed233ec353064a))) (q (q (w 0x724104467f859e 0x7d60c581f48d03 0x522341c3570879 0x36c0a54685821e) (w 0x1a2615d85f88d0f 0x1a2e30282c10bcd 0x1a3625d84c30cb1 0x19c233ec67d06a9)) (q (w 0x6e40fb467188f6 0x102c0b285d88d1f 0x10ec1e583d10b8e 0x222ecc14f087a) (w 0x5bc0a54691846e 0x1a56076814c8d27 0x14e234bc47b08cd 0x78c2af469988f6)))) (q (q (q (w 0x12ac271469b83be 0x1a7e255849e8d3b 0x185a350c3ed0899 0x37c0a546a38562) (w 0x1a9e04181488d4b 0x1aa61ee80df01f5 0x22355c3770899 0xb32356c10f0222)) (q (w 0x1134209840f06ce 0xb8c1a646af8892 0x104c1b1844a8d63 0x1abc1f683e7059a) (w 0x104c20782cc8d67 0x19de1eb86768d6b 0x1aa235bc1970401 0xf141aa46a982da))) (q (q (w 0x1aee1b182cc8d73 0xaf42f346bd8c4a 0x1afe05380f2857b 0x522360c0830299) (w 0x1b1608d86c380f2 0x822363c0830409 0x162c2c846c984ce 0x3540a3458b82fe)) (q (w 0x24365c1190b23 0x1e400446cd8c2e 0x1b460e482008d9f 0x46c369c0770299) (w 0x1b3e36786248dab 0x20c36bc2bf0bf1 0x2236cc6250c0a 0x1b7608d86db8232))))) (q (q (q (q (w 0x128236fc1c90945 0xddc35a46e188ae 0x1ad416c83528dc7 0x1b9e1c683fc8dcb) (w 0x112a374c57f0c65 0x18bc16686b506e2 0x18a42c086328dd7 0xd3419382cc8ddb)) (q (w 0x154c30f46ef8896 0xd8c37746f18a9e 0x1bce0cb82088ddf 0x18c237ac38d0cb5) (w 0x133431246f7871a 0xb0c2fc46f98bf2 0x132432246fb8bce 0x114c32746358c6a))) (q (q (w 0x1ec0e382048dfb 0x1394180848c8dff 0x12f432f470189ce 0xc1427447038986) (w 0x131c327470585fe 0x11fc18545fb8bf6 0x7b4251470786d2 0x32c12c470983be)) (q (w 0x1c3617383528e17 0xa1614381830509 0xd4a143c2290519 0x5940a3470f85ca) (w 0xf0c1aa471181be 0x1c560d4821e8e27 0x14da38bc2e50039 0x6c4185471987a2)))) (q (q (q (w 0x3ac07380088e37 0x90c124829e8e3b 0x15dc0dc81fa8e3f 0x77c0e947218af6) (w 0x1b74391c29f0546 0x1612392c07900fe 0x8cc39247278b56 0x1ca618380268e4b)) (q (w 0x192628a85190c91 0x1924334851f0c95 0x161c2c280008c93 0x161e17b82ee8b0b) (w 0xd4a334c2710e31 0x9c412c47198032 0x161c1a8472b8af6 0x7740ea458786aa))) (q (q (w 0x1262396c209040e 0x62c12c472f88a6 0x1cce1b482cc8e63 0x15ec2b982290521) (w 0x1cde0c581fa8e6b 0x129239cc07f0295 0xe0239dc03d007e 0x1cf627284e70602)) (q (w 0x1cfe01c803b0949 0x18a23a0c4ab0941 0x6c1034743883e 0x1d1e0e482048e8b) (w 0x1d260d081ab0e2d 0xaa3a5c22904a9 0xefc00e83070356 0x1d36255855c803b)))))) (q (q (q (q (q (w 0x1d3e28b851508b5 0x1d46290852508b5 0x1cda296c52d09e1 0x144a39bc57b0aee) (w 0x62c0fc4753874a 0x1d5e06382568eab 0x1d6633b80d9078d 0x15723adc22904ad)) (q (w 0x8123aec56304a2 0x8123afc1e303d2 0x8123b0c1df03ca 0x1d960ce87638342) (w 0x8240d080170339 0xf41044767840a 0x94428947698e5a 0x12523b5c5630aba))) (q (q (w 0xda41a9476d894e 0x1dc626f84b88edf 0x138a0d9c3070365 0x62423b477388fe) (w 0x1dde1d485628eeb 0x111a3bcc5030a6d 0x1fc343477b86d6 0x158428185348d0f)) (q (w 0x110c372477d8ada 0x18cc315847b0efa 0xa3428c8523054a 0x109c08486250c4e) (w 0x1d0c2bd85730852 0x1df628c86268dcb 0x96c13880cb0c66 0x189a12ac57b04aa)))) (q (q (q (w 0x83c26b477f884e 0x1e0e13886328f03 0x1e1601f80af0011 0x1af631283670d79) (w 0x1ae23c3c5270efd 0x1ae619a80e70d9e 0xb3c31586970c65 0x15dc1e384750a32)) (q (w 0x18bc35c877f0312 0x179c3bf83d306d6 0x1a5e19a86bd0856 0x1a5c00b801b078d) (w 0xcd43bf86bd07a6 0x1ae61d182cc8d2f 0xd4234bc6970e85 0x10ac2f347898106))) (q (q (w 0x1e360cf87890f17 0x1dfc34b86b10f0e 0x4c00d834e8f1f 0x1a5e34b878f069f) (w 0x1a5c3c7c4290c49 0x189403f86ce8d2f 0x18942f387130d9f 0x1dfc1c984290856)) (q (w 0xd3c3c646978d2e 0x1dfc31286bd0d62 0x1d0c21486970f0e 0x147c39a8630869f) (w 0x53408286dd0c2e 0x8140da80410e3a 0xd3c3c386050efe 0x67c0ce81a10f16))))) (q (q (q (q (w 0x6c3c3877f05c6 0x1c4e3b2819e8d2f 0x1e3a34bc6970f1d 0x1a5e1a786970696) (w 0x1e3a39ac5230efd 0x67c21585e70106 0xf1a0cfc7870e6a 0xd4c35e839307a6)) (q (w 0x10a420f86250c52 0x67c34b877f0e3a 0x1c4a39ac78b0012 0xd3c39a80410a46) (w 0x67e3bf8787033e 0x19c426c820b0e8d 0x179c0a68169023e 0x18ac190847b0856))) (q (q (w 0x148c1ce84490c66 0xf4c31783c70a32 0x15b435e836b06da 0xc34b877f0aee) (w 0x67c00b8013000a 0xd3c1928357066a 0x4c34b83530e86 0xd4a0cfc78f033e)) (q (w 0x111a1a7c3c7088a 0xd1416c86978d6a 0x179c0a5834f077e 0x1d0c214842b0c4a) (w 0x1d241038670869f 0x5b43c287170056 0x112421585e7029a 0xdac1b6839d0c5e)))) (q (q (q (w 0xd4c1ab83670d7a 0x67c2bb856d0c4a 0x18ac28c86330e86 0xd3c1de83c30a46) (w 0x6b4246402b8852 0x1dfa0cfc4e309ce 0xf64166402b8056 0x5a4225434f87a6)) (q (w 0xf0e1f582cc877b 0x9522bbc2f90599 0x1c8430b8723044e 0x148c302862b0316) (w 0x170c31685f90a4e 0xc5c377813f02da 0xec02b82c70596 0x20c21386270696))) (q (q (w 0x956015842b0bce 0x18ac15181b50e6d 0x189c29386050a46 0x42420046ef884e) (w 0x5a42eb86ef0c2e 0x10141c387850162 0xd3c22383c7089a 0x1fc36785f904aa)) (q (w 0x10ac31385e70106 0x15c1868573084e 0xac1a3834b066a 0x9561a783c68057) (w 0x1d0a200c72f0c55 0xd32015c78f0056 0xd5436783930d7a 0x109c313841f0c52))))))) (q (q (q (q (q (q (w 0x179c21486250056 0xd8c1a645738856 0x189c314857304aa 0x10a4213841f0c4a) (w 0xb6435a402b8056 0x15ce14f861684ab 0x10a431282550efd 0xefc3bf46ef8056)) (q (w 0xefe01586ef088e 0x170c11482710dc9 0x5a40b686170bae 0x181431886330dba) (w 0x14640a6814b0c5e 0xdac17285270a3e 0x189431385e70692 0xac21484270856))) (q (q (w 0x604110402b877e 0xac3a142218446 0x88e0c584648057 0x134a1dfc22909e9) (w 0x62c39546e588f6 0x1c4e0e582088ddf 0x179c06f86ef0b85 0x181401580c50856)) (q (w 0x18ac28c86330a4e 0xd543c746ef8a46 0x1c7403b87670082 0x148c293802b078a) (w 0x1dfc3c586ef0bf2 0xf161b386ba8057 0xd3235dc08306a9 0x1c9c2cc46ef86d6)))) (q (q (q (w 0xb322ccc2c50002 0x1940a4471786ee 0x136623d84d88e43 0x1572393c2350545) (w 0x141c2ae472b874a 0x1cd61b0843c8e5f 0xcfa39bc0790295 0x5b4365474386ae)) (q (w 0x1d9620284388e93 0x116a239c47308b5 0x1b9a3bfc51f0a46 0x5d41c147858aa6) (w 0xb2c16484470892 0x11e428185328f0f 0x1e3623e84e88f17 0x16623c7c10d07fd))) (q (q (w 0xb321c4c38f0712 0xf0a1c7c3ed07ce 0xdc438b43c387ca 0xc4408383fe8e2f) (w 0xc4424c47918a9e 0x91c128829c8933 0x11ec1e885388f27 0x1d8e3b182088f2b)) (q (w 0x1e5e01f803706a1 0x167a3ccc4cd0af9 0x418a85890b2e 0xc5c258849e862b) (w 0x1e6e03983528b3f 0xee23cec16b0295 0x3441dc479f818a 0x1e8e20584388f43))))) (q (q (q (q (w 0xb123d2c2d50771 0x11ec231459d8b3a 0x1d5e16087568f4f 0x118a3d4c0790299) (w 0xb5419e47ab88a2 0xd4400a834c8f5b 0xbba3d8c36b0f5f 0x111a3d9c34d0f5e)) (q (w 0x3241dc47b587b6 0x1ee608683fc8f6f 0x111a3ddc2d50769 0x134a3dec32f065a) (w 0x16842d344d3841e 0xb1616285050b36 0xff2282c6fb0af9 0xc5c3d9459b820a))) (q (q (w 0x169e02f83408b43 0x118a3c7c5530f1d 0x10418f47bf85aa 0x15723e0c4a1093e) (w 0x11323e1c509081e 0x51a3e2c44b0746 0x1ad42ae47c78152 0x1f2e23e84e28f93)) (q (w 0x19a2383c2db0e0d 0x1dc38946698b02 0x1cd62c187348e27 0x17623c3c4110f0d) (w 0x12f433845d9883e 0x1f3615c825a8ce3 0x95a00ec3c10039 0x10841dc43c18582)))) (q (q (q (w 0x1f4620f83fc8f9f 0x1e522d3c4310b4d 0x162400047958b02 0x16262c6817e8003) (w 0x164a0bfc58f02fd 0x16a40bf458d8b56 0x62cb800082ff 0x1e3a2c7c32d0ee1)) (q (w 0x16042ec45938856 0x16a62bf86708b2f 0x1c922d5c42f0f41 0x109c3c245d98106) (w 0x130c18887ac8ce3 0x1dc62a7857c8e4b 0x100a3c2c31107f5 0x5b41fa478f8622))) (q (q (w 0x1eb625a819e8f43 0x1dc21e0c0d10781 0xec1904771898a 0x12e23e9c353069a) (w 0x52a3eac56103da 0x93c05f47d78032 0x51c09781330142 0xdcc0ba844a8143)) (q (w 0xe40e940bf882a 0x1f6e002811e8fb3 0x87a3eec35f067d 0x139c2b1848103ca) (w 0x13c23efc4b509c6 0x114427847e188a6 0x1f9608483fc8fc7 0xec00182ef06a5)))))) (q (q (q (q (q (w 0x1ecc3f4c3210fcf 0x3a407280088fd7 0x1fbe1cf85608fdb 0x223f8c2b10ac1) (w 0x152c2be47f38026 0x1fde28184f08feb 0x52a3ddc38d0f75 0x114c24a406b80d6)) (q (w 0x1a960b686a48ff3 0x14343eac7d50ab9 0x1ff612885628ff7 0x127a3ffc54b07f5) (w 0x7940c34801864e 0x201618887f89007 0x201e20c841b0599 0x7942b148098ac6))) (q (q (w 0x1cae1d1872a9017 0xbdc271480d8ed6 0xc04272480f85f6 0x115c24f481189ce) (w 0x2056255880e9027 0x157a40bc35b0879 0xc9c3e0481989f2 0x8ea409c4571026)) (q (w 0x2076150881b848a 0xc1434e481f8546 0x45c150482185fe 0x209638b844a9047) (w 0x209e41283d30891 0x1daa414c8210d55 0x11fc22d482b896a 0x20b6255869d0f82)))) (q (q (q (w 0x61a417c26b0a71 0xc4419f4831855e 0x20d61ad843a9067 0x127a41bc4b50ab9) (w 0xf541664839895a 0xfa416643df87be 0xcac33643e987e2 0x12b427143f18746)) (q (w 0x12cc15785628cdb 0x143c15585609077 0xa84056823a907b 0xad42b1483f853a) (w 0x8c08048418966 0x21160ee821e9087 0x19b2423c7170d39 0x86c275466d8e2e))) (q (q (w 0x212e0f685609093 0x157a426c32b0599 0x59c0a4484f896e 0xe341da485180e6) (w 0xd3417c87b290a7 0x215e1f8855c90ab 0x216603780690011 0x61a3fdc7fb0599)) (q (w 0x1cac1f9485b8556 0x20e242ec4ab1042 0x2dc0594839862e 0x217e164841c816f) (w 0xd3235cc3270d71 0xc6c1a8486185f6 0x219619484e290c7 0x1682399c3650e65))))) (q (q (q (q (w 0x1cac16645a1858e 0xfca433c4ab1042 0x5221f9c2c70596 0xa8a434c355007e) (w 0x89c27b486b846e 0x20ae165882a90db 0xeda437c2cb0971 0x1a4414f4871871a)) (q (w 0x21d6064887090e7 0x1f4a43bc0e5028d 0x21e616382f91042 0x19c243dc40b07fd) (w 0xfac35a46718212 0x157243ec44d0896 0x142c2af487f8a7a 0x220e26d855c9103))) (q (q (w 0x138a3ffc38d0ffd 0x10da442c2cd065e 0x8a43e644378816 0x221e1b183c28f9b) (w 0x12d42ae854309c5 0x222e0f4855e9113 0x10e2446c45108c9 0x72c251488f8ade)) (q (w 0x224e08780089123 0x2244ac1c90545 0x115c2524897807a 0xf34210843c88af) (w 0x22660e682a28843 0x226e20a84110599 0x227615082450545 0x138a44fc40b0fa1)))) (q (q (q (w 0x132430348a18a82 0x228e03682068c0f 0xa82452c2190409 0x138410348a78392) (w 0xe6c1cb446d88da 0x1d8c0ce82089153 0x22b612285609157 0x11ca457c4750411)) (q (w 0x86410348b189da 0x22d604183529167 0x22de22c85010a51 0xd5445cc3250641) (w 0xca418f48bb916a 0x112a45ec4a50942 0x8dc14f48bf86da 0xd4c19385769183))) (q (q (w 0x11d40ce457786a2 0x4cc051813688eb 0x230e0d3819c826f 0xa72462c1930401) (w 0x139a463c2a1015a 0x7ac02948c983ca 0xffa029c12f0262 0x1db440641eb8622)) (q (w 0x6e60dc84969197 0xd32027c1e7009d 0x91c11d48cd86d2 0x23460088008919f) (w 0x84c38048d38152 0x1fdc2ae48d58302 0x235e05480088fef 0x207a45cc8b906a5)))))))) (q (q (q (q (q (q (q (w 0x10445548d9838e 0x236e1a9835105c6 0x51a434c07910d1 0xbf407d48dd81ce) (w 0x23860c5846691bf 0x7e2471c45308c9 0x150c2ae48e580c2 0xc00380f091cf)) (q (w 0x1dbe16e876e81e3 0xf12474c36905dd 0xf16224844d0822 0x125a208c07f0e19) (w 0xb6c35a449788a6 0x23b617d82ee91d7 0x522477c2f905dd 0x114c27948f18222))) (q (q (w 0x23ce24184e289e7 0x23d625083290949 0x16c22d3c35f0b4d 0x16da2d8c06100c6) (w 0x16c62d885e900ba 0x18122dbc2d50681 0x160c40b46d78dae 0x23e606883b691ef)) (q (w 0x18a42f3815b0b69 0x23ee25784a082b7 0x23f60a7809f02b5 0x21ee2bd857510f5) (w 0x23fe06d807d0295 0x24062bd857507fd 0x4c01b88c70011 0x240e15082050402)))) (q (q (q (w 0x81410080370fe5 0x24161c687d08fe7 0xe62483c31110f5 0xea42894909873a) (w 0x24362b1890b8abe 0x80212fc25f0539 0x6fc0c3490f84c2 0x9cc13b825f1223)) (q (w 0x1a2c15e86170df6 0x244c0f2890e9227 0x9dc30b8911030e 0xaf437d868b04e6) (w 0x1dc03e8008921f 0x245622984989227 0x53248bc38d09e1 0xd7421d49199226))) (q (q (w 0x247648386289237 0x18a445d89070c49 0x5940b681050bae 0xc24888ff029a) (w 0x66a48fc0db00fa 0x24860a587390106 0x15ca491c3cb0c4d 0xa0c15c82430492)) (q (w 0x97414145738c0a 0x20ca12ec1a30486 0x15ec2bc892586ba 0x24a63448616924f) (w 0x24ae31582d50c4d 0x7043b082a10c2d 0x9fc30281870572 0x1812496c27b04fa))))) (q (q (q (q (w 0x185c0c382b904e6 0x7240e081a9125f 0x2232498c209040e 0x7a431784a108f6) (w 0x704497488d8426 0x24b42b9492f8392 0x8ea496c9310346 0x7a414e855f0a0e)) (q (w 0x24ce13e8187055e 0xa0c49ac2490539 0x24b408c893304ba 0x243c30282b90c2e) (w 0x24c40d1892f040a 0x18cc446862a84bb 0x9cc13d8197030e 0x68c497820504ba))) (q (q (w 0x9762bc89310312 0x18942bd85790fb9 0x1adc46a47dd861a 0x128c3ee862f0426) (w 0x9dc0c3892f0966 0x20c02b827304f6 0x243c12e80710b6a 0x6a40d182008d6f)) (q (w 0x92415781870fbb 0xae430b81c9118e 0x97448986b70c0a 0x242c41d425d921e) (w 0x8d435bc2af0966 0x61c0e282af053a 0x9cc13d82770c2e 0x9742fc86d70576)))) (q (q (q (w 0x22360b5806a84bb 0x157c1d485210a25 0x61c157827b0ac6 0x97a13dc27304ee) (w 0x61c157827b03c6 0x246212fc27304ee 0xd0a13dc9130ed2 0xb542bd85790622)) (q (w 0x149c29286270c56 0x1cb402b80830c4a 0x974316827b000e 0xaec2fc890f01ba) (w 0xd0a12fc25f0c2e 0x97a13dc57b0af2 0x15d4482425f84c2 0x15c49386d884c3))) (q (q (w 0x189417286268577 0x1b744838261123e 0x90c124829f020a 0x185c36b825d0c5a) (w 0x102c12f86050572 0x5942eb816d0c52 0x6a4488490b921e 0x20fa48cc209040e)) (q (w 0x61c488892d855e 0x242c497c9190346 0x5b42da86290576 0x974316890f02d6) (w 0x181415c86170dae 0x16d215dc63104be 0x15c03886d9124a 0x242e36b857b0af2)))))) (q (q (q (q (q (w 0x9f42b988ff0db9 0x185c36b890f0306 0xaec12f86050572 0x1d2448586288577) (w 0xaec49787499226 0x1b5c12e862d121e 0x97c30282b90c2e 0x185c3a486d68577)) (q (w 0x8123a4c6050572 0x244415785071116 0x24640d181870506 0x242e00d891e9117) (w 0x1e221cec39d072d 0x1894197858f0642 0x18a448385610abe 0x242c103814b02da))) (q (q (w 0x1b7408980db0bae 0xa742b981c7020a 0x90c126827d0492 0x1d244458183030a) (w 0x974316890f0576 0x181415c86170dae 0x1ddc289425d84be 0x8601080fa84bf)) (q (w 0x1cb215dc84b0ab9 0x23522b9c2090382 0x12cc2504749896e 0x1d8415047778382) (w 0x90c49a4761837e 0x222e0ca82089097 0x52a483c6dd0c35 0x102c130490b82da)))) (q (q (q (w 0x243e2ba889e84c3 0x181248fc71709d1 0x24be30b89258572 0x672498c4ab09c9) (w 0x814100807d0346 0x1da63b481489267 0x237249ac10f11b9 0x15bc3d148dd8232)) (q (w 0x1e8c2eb49378af6 0x24ee0e182a09273 0x46c0a480390541 0x524469829e927b) (w 0x141e283855e91a7 0x234a447c57b111d 0xcbc25c48d3927a 0x1b5c47f85c28973))) (q (q (w 0x1b740a4493d8d16 0x2408d8148927f 0x46406a81429283 0x244c36b41439282) (w 0x170c0a186cb1283 0x81a0a1c93d0d16 0x4640a4493d8346 0x1b5c48981489287)) (q (w 0x22f24a3c113128b 0x41448048bd8392 0x163c22549018622 0x101420586290ac6) (w 0x18940df82971202 0x5c45d82070412 0x124408d814b0032 0x5c0a549018dae))))) (q (q (q (q (w 0x24480862d0d02 0x251c36b89130bae 0x22da480c9450236 0x250c48048b78a3a) (w 0x15ec2bc87429287 0xc140d947438622 0x112c22682850d6a 0x249c314874310fa)) (q (w 0x7f40ff81870c5a 0xa8c15782ab0392 0x4640a180f5053e 0x16d436c80571202) (w 0x1f1c36b894300e2 0x11620a1c9010232 0x231c28081c90a3a 0x15820d9c8c1015e))) (q (q (w 0x934142c55f0972 0x140428f839c8973 0x1f1e0cc82068e87 0x22460c1911145) (w 0x1a2a480c06d00ce 0xde416641438286 0x84c0c3437386e6 0xea44264943842e)) (q (w 0x25160e088fa909b 0x61a4a3c1a909c9 0x3ea4a4c21b043a 0x1ff43a6494b804a) (w 0x21342b147fd8956 0x11f4272484d8abe 0x1f962a987e488fb 0x253628782ab0abd)))) (q (q (q (w 0x157a4a7c717088d 0xe3427b49518956 0x2556287855c92a7 0x10da4abc37b0599) (w 0x159a21bc3cd0ada 0x3f22b6c807056a 0x149c313495984ba 0x17024aec60512b7)) (q (w 0x18ca4afc615079e 0x170c15c895d079e 0x257428d860492bb 0x1c41c142b98572) (w 0xc04247495d8106 0xf2c1e785c8891f 0x17441e6865492c3 0xf442e345d192c2))) (q (q (w 0x16dc31249638c86 0x259e35d862492cb 0x17462e889630c95 0x1732325c40b0fc9) (w 0x8024b1c64f079a 0xd5c22349698072 0x149c491863292d7 0x24bc314896d8a36)) (q (w 0xc0c013496f8512 0x51c051891292e3 0x24bc06e890b12b2 0xf244b7892902da) (w 0xae615e82b90512 0x81a46dc07b11b5 0xe3c355495992d2 0x69c1034969858e))))))) (q (q (q (q (q (q (w 0xc8433741a7835a 0x8bc14f496f858e 0x1f3e16a87ce92e7 0x5324bac11b0299) (w 0x11a24bbc9750db6 0x71c46b44698af2 0x11324bcc29f0542 0x2e4081497b869e)) (q (w 0x25fe28882cc92fb 0x25f2347c4c70d1d 0x40a4c0c3e904fa 0x260e24683050612) (w 0x24222c7c1e90b1d 0x1b643454909815e 0x11d600d84748db3 0x23e24c2c36911e5))) (q (q (w 0x109c43848f9885e 0x223606d888c930f 0x1c923c8c4290f21 0x10a43dd47258852) (w 0x21e617f88788f77 0x1ada41ac5831069 0x15440dc46b7830a 0x236e00188da8373)) (q (w 0x15da47ec13911f9 0x54421b45778746 0x26262138402886f 0x21d24c5c42707f5) (w 0x10bc3db48758856 0xed621683b4885f 0x10e23dbc5810879 0x2504345498d883e)))) (q (q (q (w 0x214e21388529283 0x6ca41ac4231069 0x131c0dc41b3846e 0x108e21188f68373) (w 0x1dc246cc00711b1 0xb1c41647718852 0x22ee04188ba905b 0x116a213c4270ffd)) (q (w 0xc823ffc47109fe 0x86448f48f7807e 0x1e9e25e87a6931f 0x26462ba81091209) (w 0x230a4c9c0030fb5 0x1252237c01b08de 0x78c0ea4995861a 0x81424d8041132f))) (q (q (w 0x265a4ccc0830f12 0x189a4acc20112b2 0x266e31889978f76 0x249415c85210a4e) (w 0xaf44cc8625133b 0x139c4ac81970c56 0xa24494892506ae 0x266625584e692b3)) (q (w 0x1c024acc95906ae 0x24a4292818f0956 0x267e492851b0512 0x81c02b808312c9) (w 0x25642bd8579133e 0x18ac1448929057a 0x249429386270a4a 0x25963dd862492b3))))) (q (q (q (q (w 0x78c380499f8106 0x81c102818f03aa 0x18ac3188627133e 0x1494290851b0a4e) (w 0x1c14489290572 0x25664ac8925057a 0xb543cf814d0579 0x65c31582b90af6)) (q (w 0x2401e86950c4e 0x24941028207032a 0xa2449489591226 0x23a435d479f857a) (w 0x1e7c31248e98f12 0xf4020869511d2 0x8140cb81950012 0x24a44ac8913040e))) (q (q (w 0x1e7e4928289057a 0x66a4acc57b0771 0x189a0cdc1830a4a 0x43c43b45b78b6e) (w 0x26864b782ee933f 0x61c0e089a39176 0x269e0208586934b 0x26424d4c51b1249)) (q (w 0x65444b49918816 0x2b44898207040a 0x110c28883ae9357 0x26224d6c6bd088a) (w 0x26b41a889af861a 0x243c31485750c4a 0x24942908631071a 0x7fc0a589a5135b)))) (q (q (q (w 0x63c2928627057a 0xa244948925032a 0x43c05785d70c4a 0x81401e80090146) (w 0x6543dd86250106 0x149c31381050572 0x18c415e82891252 0x2494292862b0a42)) (q (w 0x26944178268934b 0x15bc292862b08f6 0x18bc4d586330572 0xa2449489a90f3e) (w 0x175a417c925057a 0xf43f949a582be 0x20bc07480e50012 0xa2449482bd124a))) (q (q (w 0xb3c16a8966905f 0x65c020862b12b2 0x244c0048207040a 0x3a407680e50c4e) (w 0xaf449282b9018a 0x5344b3c2891252 0x24924d4c2bd105e 0x149c2db49ab8a4a)) (q (w 0x24942bd85790c56 0x24a4360862506be 0x16d44d582bd0512 0x259c4d4805700e2) (w 0xaf43178929105e 0x1e922dbc79f0512 0x1dc478479f8af6 0x20be06e81468f4b)))))) (q (q (q (q (q (w 0x128424f8041039d 0x259e03f876e9253 0x52c0b389910bad 0x18c415e868900e2) (w 0x249429386270a42 0x264615e89250fda 0x1e5c02086c90d81 0x189403887891322)) (q (w 0x1a2449282bd0b6a 0x26461ab836106b6 0x25c01483070899 0x18941af85b5042a) (w 0xfc01880dd0f12 0xc1ab81490296 0x146c319403180ee 0x3144ac8626860f))) (q (q (w 0x1e5c16786c10d2a 0x16d41af8625116a 0xae4314803102de 0x26441ab85b7124a) (w 0x2622018c68900ee 0x26c62ba89a9871a 0x60c0d4823d04d1 0x15cc0a5816f044a)) (q (w 0x244c004819501d2 0x1a4e03886929367 0x1b0418681051361 0x16d41af86250f12) (w 0x189c4d980e50d26 0x149c01886290c62 0x16dc49282890a42 0x26441ab84cf0d12)))) (q (q (q (w 0x1ec0044031857a 0x52c13387689323 0x26c639d80088ed3 0x5243b480e501d2) (w 0x18ca3b4c7510296 0x26ce31584d989b2 0x16dc10585790ade 0x249428d85250062)) (q (w 0x65407482688063 0x26de18d8586936b 0x261c32149b98006 0xae44ac49bb8ca6) (w 0x249434a862705aa 0x5324acc9ab0c56 0x23a43128959018a 0x26ac018862f0d12))) (q (q (w 0x1b224acc9250d2a 0x25640a687ed0082 0x175a4acc689124a 0x24314810f10f6) (w 0x22d4186803f06d6 0xc431786890d76 0x23a24dec959020a 0x26ac49283450a4e)) (q (w 0x26f434480310c5e 0x149c4d68626937b 0x28c087814b0bae 0x1e5c00487ed015e) (w 0x61c4928625137a 0xc431782170426 0x256408285b70d12 0xae615c885292b3))))) (q (q (q (q (w 0xae44d6c5210c61 0x18aa15cc62705aa 0x25664ac89ab133a 0x20c29382b90c49) (w 0x26ac315892512b2 0xa243ed42b98d12 0x1a2403e8003029a 0x1f6e49282b901d2)) (q (w 0x5343ed81270ff9 0x654074872d0ed2 0x61c15c800300fa 0xa243178213042e) (w 0xc434485b7124a 0x29c08e4031857a 0x15619880548573 0xaf62738347093d))) (q (q (w 0x223a198c0a7053d 0x12dc2b145b78796 0x12dc12f884e8d13 0x105620a834e8ed3) (w 0x7c23cfc3cf0f3d 0x11ec471405180a2 0x223e11681868fb7 0x1d16040874506a9)) (q (w 0x231c150803f0239 0x24964af860891c7 0x21822bdc57b0775 0x2152430c48b0602) (w 0x7244814959888a 0xaa4116829a92bf 0x12e60c284b8933b 0x144a4d5c3cf130d)))) (q (q (q (w 0x21be142890d10de 0xa8a4cec1171339 0xaac41849bd814e 0x270639f8680937f) (w 0x270e43781e91219 0x271601c804106a1 0x271e2ac84410a8d 0xa7a138c2710e15)) (q (w 0x6fc463470b8556 0xa3e018828e9393 0x272e26584c70cad 0xa1a0dcc4530371) (w 0x15142af42878a9a 0x273618885928a8b 0x1d2e15f818b0e95 0x273e06583cd130d))) (q (q (w 0x182c2e083cd10e9 0x75c02849d18782 0x15342a4861e80a3 0x34406385c683af) (w 0x274e2c0857c8b8f 0x16b60b0815f0b59 0x171c2e080c90c11 0x171e1b784e88b83)) (q (w 0x9c2146c0310519 0x38400442718316 0x275628786ec8c13 0x18ba1dfc38d077d) (w 0x62c32b49d7841e 0x1a3e0fc868f0c1e 0x276626684c70c75 0x276e13e827f030d))))))))) (q (q (q (q (q (q (q (q (w 0xd024eec0711149 0x1a824efc2d50992 0x154c1ff46a182da 0x44c469814693c3) (w 0x9bc136858a91a7 0x214608988508b17 0x16424f1c115053d 0x1c40a44591821e)) (q (w 0x279e0e5820493cb 0x1c824f4c0810e59 0xc42be49eb8222 0x27be18b84a293db) (w 0xe3a4f8c3110929 0x120449849f386c6 0x27de2a889ec93eb 0x27b2461c0131185))) (q (q (w 0x130c32249f98aa6 0x247e241891e93f7 0x20944fec3e50891 0xa1e018828693ff) (w 0x112422583e706e5 0x1c1419782cc9403 0xc41454a0389ce 0x1154232428b8452)) (q (w 0x1196286873288ab 0x11562c585a308a9 0x112a2c5c5090ac1 0x158a2d1c16f06fa) (w 0x17042f54a05882e 0x280e1d18a028bd7 0x1d0e28080af0e85 0x1122503c36b09d1)))) (q (q (q (w 0x7a42514a098d6a 0xdd44ab4a0b83ba 0x934124855e92af 0x283e1bd8772941b) (w 0x284623f837b09d1 0xb32404ca0f1011 0x265442a4a13890e 0x28561a38446932b)) (q (w 0x25f2500c1771401 0x1c0c32b4a1784e6 0x71c411468d8d1a 0x208e06289868e07) (w 0x1f1a50cc081040d 0x1ec3b147c78102 0x287604082089437 0x287e26284bb0c79))) (q (q (w 0x288626684cb0c71 0xdbc242821d09d1 0x1e0e3c185c29447 0xec42e080cb0b7d) (w 0x27be25889ee8b7f 0x28962a5854f0cc1 0x15f2513c0d1130d 0x12d42b14a299396)) (q (w 0x1d52515c807059a 0x12ac31647558996 0x28b626084c70c5e 0x131c2f984ab0be1) (w 0x102c4c64a2f8982 0x28ce16788529463 0x1a2251ac54f0c9d 0x130431e4a37855e))))) (q (q (q (q (w 0x121c2744a39899a 0x189403085b49477 0x28fe01b811c947b 0x1692520c1070bc1) (w 0x15244e945858b0a 0x169615a86888a93 0x239a146c1090519 0x12c0994689896a)) (q (w 0xc002811c91cf 0x61c447870a9487 0x239e15a88e6948b 0x210a523c0270205) (w 0x8cc4f1484384ee 0x87424385c693c7 0x292608a80088b8f 0x11c04b4a4b822e))) (q (q (w 0x71425781f0949b 0xacc0c341c58096 0x29461148952949f 0x175a529c4ab0be5) (w 0x5542eb4a558d46 0x29662b484f694af 0x175a4a9c45312a5 0x12d43e54a5b8816)) (q (w 0x42c189840294bb 0x153430b410b8a9e 0x29860ee818694bf 0x15443304a63835a) (w 0x195a2a8c1d70c46 0x17d2532c63b0f76 0x154c3114a678a9a 0x5642e14a698a96)))) (q (q (q (w 0x29ae2a9860282b3 0x17162e283d10c81 0x16ba0f5c54f03d5 0x16b62d685bd02c6) (w 0x10ec2e2835b0ce9 0xa822dec4330872 0x14942fe45c58226 0x24a625589288ceb)) (q (w 0x272a536c73f1371 0x154c30c4a6f8a4a 0x29ce171867c94e3 0x243253ac2470479) (w 0x4443614a778a36 0x29e6074806a8d87 0x25404d83030051 0x25619388f68053))) (q (q (w 0x275a02ac1ef00a9 0x94c2df41ef83e6 0xa4601882908b7f 0x12e2216c42d13bd) (w 0x107c32544b98492 0x42e215810a8c97 0xcc2215c16713d5 0x15fc37243318152)) (q (w 0x71610d81c491ef 0xefa3b4c1850ed1 0xb2448f43bf8a96 0x1d5615f8754923f) (w 0x1a3a4ebc54b14a1 0x10c43cc468f8062 0x1e6620f88708863 0x1d6a20fc41f0fe9)))))) (q (q (q (q (q (w 0x12f447b475b8062 0x71615681c490e3 0x1a3a0f5c42903d5 0xb0c21844299396) (w 0x10c620585ae8587 0x1074163832b033d 0x16be2b1855f0752 0x16ca347c47909d5)) (q (w 0x10ac00445b38aa6 0x23de07487388857 0x66e122819b04d1 0x11244efc3e71049) (w 0x2946534857c93d7 0x2253dc18f0da1 0x132431e4a7d8466 0x261a31ec66b0cb2))) (q (q (w 0x130c32d46598796 0x27ec323466b8cc2 0x1934264863693f7 0x2a0603d89b894ff) (w 0x2a0e30f84c30c39 0x177e2ee84c30bbd 0x17e2542c1fd06a1 0x131431c4a879452)) (q (w 0x194425e864c9513 0x179653385e49517 0x194e30d854d0ca5 0x7aa3cac26b0f29) (w 0x19c4f34a678212 0xa60f0802893cf 0x16d20f0c1590bcd 0x2a3e3178a8d8e6a)))) (q (q (q (w 0x21da548c1630b69 0x244c49f4a938232 0x78454981e1029e 0x26841a9493f829e) (w 0x244c0a54a9380ea 0x1b2a54ac14f01ba 0x1b2c54a4a9782d6 0x1c43ce46cb829e)) (q (w 0x2a561e5895a8f3b 0x189a54cc0691371 0x2a6e06280ed0f32 0x1962da80650011) (w 0x1cc2eb840b0b79 0x2a6c0a3814d02ce 0x1922dec6fb151e 0x53c0b1814910ee))) (q (q (w 0x1b7431885c30b7a 0x5ac54740658df6 0x1b74032882f029e 0x196290896d0df6) (w 0x16f615082af1489 0x149c31380c50f31 0x161c01f85bc8f33 0x2a3e312807b1436)) (q (w 0x1b542f380c90f9e 0x2a6e313862b038e 0x1e560c7879504d1 0x2446151870b1221) (w 0x45454ec2610bad 0x1e5454fc911020a 0x1e6454d80090466 0x18ac2e185270c4e))))) (q (q (q (q (w 0x1f3c0e38a8e8f2b 0x38c06b86270012 0x24e23ccc62b018a 0x71c0c785bd022e) (w 0x8240338a8c8f9f 0x2a7a3e7c1c70f9e 0x149c1348627031e 0x1e643e780090466)) (q (w 0x278c004479984ba 0x1e523e7c2b10e06 0x5542f347998f32 0x25b43ca87990d96) (w 0x148431887cf0bae 0x18bc018861700ca 0x148420f863080cb 0x16f40e18a44883f))) (q (q (w 0x55452585d68387 0x107a0aac6dd0bce 0x234a20fc5fd00ca 0x29f414f45bd8562) (w 0x1e6603488628f2b 0x1bc41ab83610b66 0x16ce40388e686c3 0x1c84431ca910b85)) (q (w 0x4c2417c14f105e 0x9440388e7149e 0x5c407c41318046 0x148453448d3816a) (w 0x3740af85c291cf 0x53c088814b0bae 0x295c2f349e3806e 0x1a344db863c948b)))) (q (q (q (w 0x27042a4862c936f 0x61c31884bd031e 0xa8c11a845b0c56 0xa8415582af038e) (w 0x2441c24549838e 0xd4433780430962 0xc6c251807b040a 0x246346863d0396)) (q (w 0x10f41ad836114e1 0x1524048857d152a 0x24620f80650866 0xd8630b864b0bad) (w 0x26da258c0650af9 0x12922a4c0370a4e 0xfc2908a2508b6 0x2442a484b1007a))) (q (q (w 0x72411982a28123 0x19be29086f48a93 0x18aa37ac9af0b0d 0x12c625889af897a) (w 0x15244dbc5211449 0x295e2a986169383 0x12c400489c111cd 0x1bd24e0c091083e)) (q (w 0x16e431c80750cde 0x2a5408287b7102e 0x107c33d86451382 0x9a2032c52700ca) (w 0xabc0c3818f0fba 0x28940e488c70556 0x239c05380ad0a42 0x2444e080650012))))))) (q (q (q (q (q (q (w 0x1f3c5224065883e 0xeda048c93f0d96 0x61a2dcc3cb0dee 0xac43ca45b38b66) (w 0x18b43c786248cdf 0x3f439480f88cf7 0x12c404888e68d97 0x25a032c41f00ca)) (q (w 0x1943174091804a 0x107e03b869480cb 0x1b02258c2f705d9 0x194319469581ca) (w 0x1e4411814c80cb 0x189449583b48e53 0xf2c313838d0e52 0x1d02394c6310c4e))) (q (q (w 0x1484394478f839a 0x982394c5270bce 0x18c431385d7020e 0x1f3e48289fa84c3) (w 0x19ac2ef840b020e 0x116c3c782610afa 0xb4c2cc48178a42 0x261c42980cf019a)) (q (w 0x4e437d8a8685a7 0x166415887028b33 0x288409c85048b33 0x85c10245058bf2) (w 0x23ec4ce81870a0a 0x16640e6873f14da 0x116c3948065102e 0x130c31645058a42)))) (q (q (q (w 0x19c45245998c56 0x141629385048e53 0x24e20cdc71f0335 0x1416282896d0cde) (w 0x15f22a4c5490011 0xc430b466f93f6 0x1eec16985e88e3f 0x17e438f8a2885a7)) (q (w 0x29b431c48178a0a 0x116c2be84cb099a 0x1c7c40b85270bf2 0xc544c448a58a0a) (w 0x17c406780cd021a 0x33601684c30992 0x43431c807b0de9 0x33432b85ef098a))) (q (q (w 0x102432c80c50da6 0x2a0c3358439071a 0x149c31383cb0afa 0x33645285050e3e) (w 0x229406681cb0e81 0xb32066c06508b6 0x148406640cf8f5a 0x1d343c5869c819b)) (q (w 0x10e43db840506ae 0xb4c08585e8862b 0x42e1c687bb14ca 0x24a43a081df0ed1) (w 0x205c282845b05a7 0x189221cc52100ca 0xca40cf45e98d2a 0x1f4c1a682c70da7))))) (q (q (q (q (w 0x1eec2f4810a8deb 0x214c16786f50c56 0x1c7c2be410b86ae 0x42c21e45e98a0a) (w 0x4343e884070812 0x18ec34a85f10217 0x19421c84c30992 0x3340048a830796)) (q (w 0x1e2e2828627071a 0x18e434a810b0bdd 0xe343c58657098a 0x17a4541866b0012) (w 0xf2c0328439019a 0x81a066c5050c4e 0xc7c10b818f057a 0x127c3fe882b030e))) (q (q (w 0xc54066410b8956 0x33603286270796 0xaf61658365019d 0x33629085270199) (w 0xc5610b818f0401 0x18c221cc4af11a9 0x141629084af8a96 0x77c49440cd819a)) (q (w 0x1f84316454b8e82 0x91c45645e98c56 0x1e2e49586248d2b 0x179a3dbca890cad) (w 0x177a130c52704c2 0x45c130857d0f46 0x289406680090236 0x1e8e22d80cd1362)))) (q (q (q (w 0x1f3a3f0c2610af9 0x19ac2ef840b0a4e 0xa5c2d747cf8fc2 0x16be22d84ab0e82) (w 0x4542d78a250f9d 0x19421987a30232 0x19ba3d1c0cd020a 0x45c130c2610a4e)) (q (w 0xf2c06680090236 0x454130466f8f46 0xf2c066866f0232 0x4542d742618f46) (w 0x9822d7c45b1362 0x19421985af144a 0x1c7c5284261819a 0x132431d45af84c2))) (q (q (w 0x159a337c7b70986 0x2594318471f8566 0x1bd23dbc62b0f47 0x130c2f8467f8cfe) (w 0x1a0c33f47cf8bde 0x16bc335866f071a 0x149c0328a950c4e 0x42c1e587648b5f)) (q (w 0x1cec46a85270c4e 0x3342d784ab05a6 0x336130806508b6 0x42e01f80370b0d) (w 0x18ac30b81b90c61 0x148406641b98c5a 0x9861a3831e819b 0x16be06285b90c4d)))))) (q (q (q (q (q (w 0x1bd404b82fd05dd 0x11c3db836f00d2 0x53c219815b148a 0x53c03285af028e) (w 0x2431383cb019a 0xbbc17c88de8b5f 0xf2c3db836f0dea 0x291431380d7016a)) (q (w 0x16bc43b81e102b6 0x3340a780650866 0x21dc41780088b5f 0x210c0c3466b829e) (w 0x2cc15483950736 0x35c0e282330f2a 0x2a6400482d3016a 0x16bc31383cb0f6e))) (q (q (w 0x78422d814f00ca 0x19ac522843302b6 0xf842d941c5819a 0x234c07d827304ee) (w 0x38e05a80e30262 0x220e2c5270389 0xe341b0427393c6 0x554139810f0c62)) (q (w 0x9ce0e2895b019a 0xbe417e80a301f5 0x42c37a800905de 0x1edc062836f05a6) (w 0x53c31385b90796 0x10cc0ad81e108b6 0x714139852702aa 0x1e620e2c0cd00ca)))) (q (q (q (w 0x14840e2427386de 0x18b448a8624838b 0x19bc29082778c62 0x71c04d86f106de) (w 0x11c03389e7036a 0x18ac522814f0e52 0x19e219815b0432 0x1edc42e836f1525)) (q (w 0x4c4313892301f6 0x10cc0ad814f01c6 0x78400480b501ae 0x19ac033866b148a) (w 0x148403280cd038a 0x175c0b085b480cf 0x43c0a5807101c7 0x53c4f18009014e))) (q (q (w 0x27401282ee8263 0x1edc03a836f06a6 0x8640f0814f0c4e 0x149c290843302b6) (w 0x3340338131152a 0x261a033c065038a 0x33606280dd0ba2 0x27a2098c0670c65)) (q (w 0x1b4c19041c5832a 0xa8a1b0c7b106d6 0xf6406745af838e 0x16ce1b583db07a6) (w 0xd3a2dcc317069d 0x16e4358819f095a 0x17aa335c77b07b2 0x17ae12c85bf8b7e))))) (q (q (q (q (w 0x1aa33fc8e30949 0xb7c1e3406b81d6 0x1ac628b87b28d07 0xa8a369c1c71155) (w 0x1fc0a647299036 0x1f023ccc0eb0ecb 0xac2be47b78956 0x1f863c186048afb)) (q (w 0x197a18ec3270639 0x187232fca1f097e 0x1ee230ec6030eaa 0xac3c247b98056) (w 0x205e015843a8f0b 0x179a417c2190b69 0x5462eb85c302a2 0x246a421c0eb11ad))) (q (q (w 0x1314316485d8056 0xac4f648778c4a 0x1894264862a914b 0x287c32f863a915b) (w 0x197e03087548c77 0x11321fec02b07f9 0x18ba46fc37902ee 0x299c2ed46e98dd2)) (q (w 0x2416522862891f7 0x245605a80d901f5 0x204248dc02b13f1 0xb1c42f49398956) (w 0x154e2a987b890bf 0x23ee32788fb0c6d 0x18a22c1c5830c5d 0xf6435a486390c6)))) (q (q (q (w 0x16c40f781f687b3 0x21ce38188728b63 0x16d2451c1991145 0xac1fd485d90ba) (w 0x24fe1ee844c87f7 0x166e015859b053d 0x1c0e3818a4910e5 0x1b7a439c1c70011)) (q (w 0x18b2197c32f064e 0x11323c8c5d70f22 0x274a1bcc37902de 0x7bc47249658056) (w 0x121427148e58b6a 0x1904262866292db 0xac19c843a933b 0x10f219cc02b07fe))) (q (q (w 0xac1ff443b8056 0xee601583b887ff 0xeda1ddc02b0775 0xac20143b78056) (w 0xcfe015833e8807 0xcf21a0c02b0681 0xac1a1433d8056 0x10f601587348687)) (q (w 0x1f9239ac02b0fe9 0xac4fb47e58056 0x26c601589e08feb 0x1b9a33cc02b0cf1) (w 0xac41946e78056 0x19e01580669067 0x19233dc02b0cf5 0xac09840658056)))))))) (q (q (q (q (q (q (q (w 0x4c6008888a8057 0xe22445c1050805 0xd0c1ac805900b6 0x262c16a83110e4a) (w 0x1662b585690622 0x27143cb87670299 0x16431f808312de 0x9f432d86ab02f2)) (q (w 0x145c2dd851b0c92 0x85c33081870a8e 0x1a7425b8555131e 0xddc4798483123e) (w 0x103c20b82f107d6 0x1fa202cc52b0d6a 0xdac27387b30652 0xd6644483c280b7))) (q (q (w 0x1c5446f83790bd5 0x18042a3818b04d6 0x14642b780590aaa 0x145c32d851b0c26) (w 0x10140f4848307d6 0x247c479877b00b3 0xffa0f4c36b07d6 0x150443245eb820e)) (q (w 0x1dea300c36b0786 0x1ecc30086138d6a 0xdac28c851703d2 0x18063e587b283d3) (w 0x247c4798059088d 0xd6434b405987d6 0x1c5a02cc0590d6a 0xd661bb889b13fa)))) (q (q (q (w 0x145c32d842d0c91 0xd640b485f500be 0xd5c0f4863f0a56 0x17e21acc37d0b76) (w 0x10b402b80611232 0x9240c382b70346 0x158426d84b70a8e 0x18fc29586490aba)) (q (w 0x143428b865b06ae 0x16ec1bb81e90d6a 0xd6438b83e506fa 0x16fc2f1405980b2) (w 0x32c1db40618b82 0xd6606583b883d3 0x1622ddc2cf0771 0xb541dd40598a2a))) (q (q (w 0x814009819c8b7f 0x170616a83588027 0x812147c10d051d 0xeea2fac2011186) (w 0x192616a863f871a 0x297232dc1c90cfd 0xcb42b1466186e2 0x1a5e501844c8cff)) (q (w 0x2322432c357102d 0x224c0a348c3896e 0x201c4ab80909127 0x35400440918832) (w 0x3ec1f8809e91e7 0x247e266857c9233 0x128a44cc11b1131 0x1a452644a3865a))))) (q (q (q (q (w 0x274e46785609383 0x27861e3852305d9 0x2a72130c32504c1 0x1b044f1c1050226) (w 0x189c2b7806701d2 0x149401886170a4e 0x8924f3c51b0c66 0x26240d4830d0f62)) (q (w 0x81c0df8299136a 0x41436e8195143a 0x189c2ba86930d82 0x20c01886170a4e) (w 0x1fb44d3820893d3 0x20c292826701d2 0xe344f3862913d2 0x1b324f3c5270c4e))) (q (q (w 0x5b406e88ff0daa 0x2262366c0310c2e 0x1d4445e86d504ca 0x18a436685c284cb) (w 0x279c3d183cb079e 0x149431886330c56 0x149c31385210a36 0x4ec33d46cd8bf2)) (q (w 0x4ee1dd83350aea 0x19ea3d1c2d50af5 0x27a62ba814d020a 0xd0a4f6c5e7018a) (w 0x15e44f689f780ae 0x1244188813b066a 0xcf23d1c7a305aa 0x654340496b92d6)))) (q (q (q (w 0x18a41e6893693db 0x1a2a4fcc14f02de 0x27e64fc89fd8a42 0x27e42e1816b13f9) (w 0x249e49385b493f3 0x26f24c8ca1d1321 0x149449549bd8466 0x280e0ab85c293fb)) (q (w 0x854317835f0b69 0x18b40e48a7b062a 0x15e41a183410622 0x1a2c37d80310c2e) (w 0x15c340813a8683 0xe342f389fd0682 0x63c29086310c4e 0xc430b868b0df6))) (q (q (w 0xd0645c83548277 0x15ee2bd88b9859e 0x18cc4fec9ab0b85 0x8cc134851b01ae) (w 0x71c1a080810012 0x189c318813b0c4a 0x1a2c37d818f0a42 0x9a206bc0310c2e)) (q (w 0x286c0048233137a 0x1a2c37d818f143a 0x35a50fc0310c2e 0x241198269018a) (w 0x1a2c0c783410102 0x4ec3128a1f038e 0xb3c37d80310c2e 0x9a406283ba81af)))))) (q (q (q (q (q (w 0xe3404080090466 0x71c34585210c62 0x28a601886170df6 0x64229886d04d1) (w 0xd0429282ef0c56 0x18b406b8a2912de 0x189450f81c70392 0x18c42ba838d0276)) (q (w 0x1a2c37d818f0a42 0x35e31380310c2e 0x35a09dc3cf060d 0xa7206bc68b0a4e) (w 0xc1e0188617137e 0x114c27b838d12b5 0x15d401f84a50c5a 0x89c292845b0c56))) (q (q (w 0x185c0e38631060e 0x1a2c06b86fb0062 0x185c06b868b0386 0x70e34585210062) (w 0x18b4436c38d0f45 0x116c29388bd0c4e 0x185c0cb862b143f 0xcd434586fb0062)) (q (w 0x18aa514c6310386 0x1a04316886d0a4a 0x1bec01886170022 0x18b2522c6310d16) (w 0x1494315886d0a92 0x189c5228009014e 0x14843188a290a4e 0x1a2c37d80310c2e)))) (q (q (q (w 0x14845144a458386 0x28a6522868b04d2 0x28a411a8a1f0c61 0xc430b85250c56) (w 0x70c19a868b0df6 0x14941868400846b 0x20400c81b506aa 0x15e42ba8195143a)) (q (w 0x18b431882350c4a 0x100637d868b0a42 0x35c01889110c2d 0x2446b80a70df6) (w 0x4c400444018802 0x185c20081c9137a 0x4c634586fb0062 0x4c40e3807b0d91))) (q (q (w 0x1a2c37d80310c2e 0x2872098c2350c4a 0xc1c119800904c6 0x70c11a862501ae) (w 0x1a2c01886170df6 0x7fc45c846884c7 0x223c22982690312 0x98c0e481bf0c5a)) (q (w 0x18ac0e185210c62 0x8d431281310a4a 0x1bec018861701ae 0x21d42f340d78d16) (w 0x146c31983cf0263 0x149c313825d0b86 0x1a2c290863101ae 0x1e8c45e862c81af))))) (q (q (q (q (w 0x18940188617071a 0x8d64d586308387 0x268c12ec1c91155 0xc430b862b0386) (w 0x145c36b83b101ae 0x1c002863108ba 0x35c08c88950a2a 0x98e01886170dae)) (q (w 0xec42b78779116d 0xf3c11a84018c66 0x170c13186330fc2 0x35c08c86d7112a) (w 0x50c0a080310c2e 0x39405480ab01aa 0x31406b80310c2e 0x5061c683fa8157))) (q (q (w 0x31428a879f0c65 0x22ec31280db0b86 0x35c05580090032 0x8d628e862b0dae) (w 0x15d411a81410c61 0x6445d86250622 0x1b5c06b80ab0012 0xaac4e942638c5a)) (q (w 0x11dc0d381871222 0x1174436862b0ec2 0x18b44a086d70c62 0x101411a80310c2e) (w 0x1b5c45d862504c6 0x4f400480170032 0x35c01886170286 0x1d840c342358156)))) (q (q (q (w 0x71c15182310ec6 0x8d446c80310c2e 0x4f405589410dae 0x35c01886170286) (w 0x206c1188186846b 0x229c44a87610ec6 0x250409e82350392 0xc430b86d70286)) (q (w 0x1484055c0ab01ae 0x37409d85c2846b 0x3144c380d70156 0xcfa055c2350c62) (w 0x1e844a740dd8af2 0xd7c1ae862f0c52 0xc7c16382cb01ba 0x35c0a681470076))) (q (q (w 0xcd429580ab0762 0xe342ba888b061a 0x32c4d5413b861a 0x149411ac5c30c0a) (w 0x5b41e487bb0c56 0xd74314844b088e 0x37606b80dd06ae 0x1b7c24f87510dad)) (q (w 0x111c1e4885284c7 0xd5c19b835d0c52 0x185c2558262866f 0x4fc34042638062) (w 0x89c36b8471112a 0x114422d84f70a4a 0x1e02234c4ed0aea 0x129424f81c9094e))))))) (q (q (q (q (q (q (w 0xc430b85790ade 0x35c018861708d2 0x98e131862f071a 0x50c292842d0c55) (w 0x22c018861704c6 0x37419b83110c5a 0x29e436e408b8276 0x35c0188617028e)) (q (w 0x28c42eb40dd8156 0x5ac0b3862912c2 0x35c2b7814f02de 0x4ec06e81428277) (w 0x70a06ec0310c2e 0x185c315845b12ea 0x13b405580d70062 0x6644bb413b866a))) (q (q (w 0x2ac4f480d682cf 0x4ec0b38681071a 0x22c02b8a3d0bf2 0x185c19a80dd0b6a) (w 0x22e05580d70062 0x59c17386811175 0x14a20b3c6d50106 0x59c27683b113ce)) (q (w 0x35c05586c10dba 0x98e29580310c2e 0xcde24f880d1429 0x12ac31781ef10e1) (w 0x16a4317442d894e 0x256422384ab06ae 0x176415183370936 0x5340b786cf0466)))) (q (q (q (w 0xec40188617028e 0x35c312852b0156 0x1b5c292862b0ea2 0x18bc0f786e4866f) (w 0x15e42b784a70956 0x1d7414b890c88d3 0xc430b84690942 0x15d43fb44698a56)) (q (w 0x134e23d84d288e3 0x129c26983610c5d 0x18b44b7845308e2 0xe342bc856f08d2) (w 0x18ac3a885f90a56 0x1b3c08d86d70a4a 0x2ac39c816f0232 0x13b413183370dba))) (q (q (w 0x22c31280310c2e 0x243c2eb433781ae 0x1fc0a681050226 0x35c05580310c2e) (w 0xd84292802a86c3 0x98c36b83370c52 0x15bc295808b0c4a 0x146c36b408b871a)) (q (w 0xc44f1861684c7 0x70a19bc62901ae 0x18ac22d813b00ee 0x4ee31284ed01ae) (w 0x98c19b86c10a2e 0x22c31980ab01ae 0x1b541c6857a8387 0x20c01886170156))))) (q (q (q (q (w 0x1dec112433781ae 0x1d1c3b1875f0786 0xcdc0e484a111ea 0x170c28d86050196) (w 0x116c09d80831216 0xc430b86930a2e 0x70c06b84ed0156 0x2ca09dc08b0c66)) (q (w 0x98a059c3950186 0x22e04586330276 0x175c20589f910b9 0xc430b856f0226) (w 0x50c0a6814f01ae 0x185c06b80ab0a42 0x145431840c38062 0x18aa0e1c08b0277))) (q (q (w 0x32c3cf82638a3a 0x35c0b685c30c0a 0x50a19bc5210c66 0xd8601886170a42) (w 0x4fc4354337866e 0x1b5c0e480c31282 0x30e06b80310c2e 0xc430b85210286)) (q (w 0x249a1cac3370c52 0x35c234c05700e2 0x2ac06b814d0dae 0xe5431683370c52) (w 0xe5604586310386 0x185c08989370bad 0xe540a780d70062 0x18a41e585210286)))) (q (q (q (w 0x185c0e18633066e 0x70e04586310062 0xe5a1cac3cb126d 0x1f841e784010fde) (w 0xe54314816d0b86 0xa5c14c85150c66 0xec41a0801b143a 0x4fc08d8119029e)) (q (w 0x175c045863106c2 0x70c31286d70226 0xc430b80d70dba 0x145426c862e872b) (w 0xd5c43d862906d6 0x1aec45a820b061a 0x1a040e4801b040a 0x1b5c0b3862b072a))) (q (q (w 0x1b7408285790ade 0x70c3128361027e 0x175c055808b0c62 0x35c01886170226) (w 0x59e04586310a42 0x1b041b0c5210dad 0x18c40e1862502ce 0x22e05580d70116)) (q (w 0x18a40b6840f0165 0xac11981290336 0x1e403f86cf0f2a 0xc430b856f066a) (w 0x146c290808b0762 0x2ac0a681470a4a 0x2ce06b86cd03e6 0x18b4186842d093d)))))) (q (q (q (q (q (w 0x1e2c43680dd04f6 0x18ac02b80b30c4a 0x1494366814d0c66 0x1484318851b0ea2) (w 0x2ce05583b101ae 0x229c18f855b0dbd 0x185c045832f11b2 0x2ac06b86c10062)) (q (w 0x18b206ec0b30dae 0xe3406e81298f0a 0x22c20285750c62 0x2cc36b86c10c4a) (w 0x18a206ec0ab01ae 0x101431983370b6e 0x18940a1814f0116 0x35c05986d70d82))) (q (q (w 0xc430b80dd0156 0x1892055c0dd0a2a 0x110c45a8515066e 0x185c29081430116) (w 0xe12059c0d70062 0x22d40c3884f0126 0x14243128231052a 0x217c20e80c3060e)) (q (w 0x50c00d80b30c52 0x14843408763040a 0x22c48981c9065e 0x2ac08986dd0232) (w 0xd84018861701ae 0x22ec0f586248167 0x41404584050036 0x35c05586dd0236)))) (q (q (q (w 0x148436b80b30c5a 0x7aa061c0310c2e 0x41404580dd880a 0x59e059862d0156) (w 0x81c2c782971099 0x18944b78351143a 0x2cc04a86dd0236 0x4644a086d70116)) (q (w 0x35c01886170a42 0x2ce0b380c30156 0x41405986e70c61 0x15d404584050156) (w 0x2ae22183528117 0x2ce172813f06a5 0x1d1c3b1883b0449 0xd5436b83210392))) (q (q (w 0x2cc1b1836b0a4e 0x46c31282e50156 0x189c01886170dba 0x35c0b7813f0116) (w 0x1b5c45e867a8167 0xf1c293877f070e 0x46c0828575088a 0xc430b86dd01d6)) (q (w 0xcd406b808b0c4e 0x1db43b540c38166 0xf4c316831108a6 0x111c45e86310c56) (w 0x15d43bf851f0a46 0x2cc19a811b0af2 0x1ed436b80310c2e 0x35c04586270186))))) (q (q (q (q (w 0x110448483c68187 0x149c07580c30a3e 0x35c04586270dba 0x25aa061c0310c2e) (w 0x5b42bc8207003a 0x18b418882cf02de 0x4fc061801b0d02 0x189c36e85270dae)) (q (w 0xc430b80d70116 0x1a0431680dd0166 0x149c36b80c30036 0x22c313813f0166) (w 0x185c06b86dd020a 0x149c0a1401d8062 0x30e045895a8167 0x1e9c317855b101d))) (q (q (w 0x11041e382cf05da 0x2c403e85190c66 0x18b4229814d1282 0x236442186c1117a) (w 0x1b5c06b80b3003a 0xc430b877f0186 0x148c315851f0c62 0x111a0a1c08b0c4e)) (q (w 0x59e29183c70962 0x114c2bc85751195 0x50c0b3862b0c62 0x2c403e85190a46) (w 0x22f431683111282 0x53436c877f0d82 0x1b5c28f88d91086 0x22c31380b3003a)))) (q (q (w 0x30c06b80310c2e 0x231c0da82768287 0x1b044a088bd0286 0x15e42ba8843029a) (w 0x7428f88d90efe 0xc430b80d70166 0x148c31580c30dae 0x35a0a1c08b0c4e)) (q (w 0x59e04586270e3a 0x6d40b386c104ed 0x18ac0a182a3112a 0x15d428f852311b2) (w 0x189c059801d0af2 0xc430b80d70116 0xec0c30dae 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(9,69519950035413760916914343),(14,1843263),(16,65289410570967669760229511),(20,3570132469184064351383507946291334),(21,9150620989088540393569),(24,516155),(39,797222905616375946),(40,321265438430319699119964784956359499186314),(41,544755278406032920444406988938),(42,130302598029450),(44,1121528813466951794),(45,596757829582516449792287637680),(48,963870386419859479),(50,74962256289190918019350625),(51,74961887142613322904313953),(53,968361891486376071),(69,712767),(72,596753897990752253614205550732),(74,128657693171867),(80,544757696257681158551681302668),(85,8302030242499689455758),(89,118210050654271),(91,64383048328715367900954771),(95,123708816728209),(97,1499199),(102,614085967227477745284554842199),(103,9150670554528199868616),(107,1294399),(110,121503216164890),(113,85771571437601),(120,963870386017198219),(133,8486466158036507517062),(148,1053909389188677711),(152,711631968949428249),(155,8117414157133615882380),(157,2039922),(160,549502382632525898),(168,86871888822305),(170,842258351462817825),(172,83569393541151),(173,123155906691105),(179,10134569023),(191,218256548134952),(207,9150670557827942711496),(211,128104850071694),(217,9003105586046356021395),(220,8929278100444548005935),(226,70729798237272470224715911),(235,128655343706227),(240,86871619936289),(244,396364601467789337),(245,58830046748698),(247,131951059410991),(250,33249260347934903160397866),(263,95667176218673),(272,131953275027600),(273,4058752127208773836847),(282,819738703186255959),(298,1013431426623332551),(302,71032878246906568029356166),(303,9150688575525389566132),(304,114912589373578),(305,1990758),(306,8670897558983347134623),(312,36573806464468972835561497),(313,1085496716705276043),(322,1099010266178748588),(323,517946946456313882),(325,4501523500931586908202),(326,549472143847866397),(327,549472143847800863),(328,549471593488007194),(348,711654513434615946),(349,16376365229),(350,9150670554527864299720),(353,576527827814703135),(354,4317051569790144544820),(361,74962330125735402235445422),(394,1085468127255675049),(398,128657693196491),(407,1058467422225785007),(408,103366643605651),(412,316949526390169680674216476698),(414,495439944778072134),(415,495439944778072078),(416,1053956125546889354),(417,495439394686681102),(423,123709622509772),(428,396364600662482969),(441,123709286916241),(444,1013428676904345745),(452,3210107309380807507974),(455,123709622419609),(462,121510397894802),(474,396364601467985990),(475,48384350765078),(476,48384350666774),(477,47834259308566),(478,1013430876397363357),(479,522480784532529207),(480,391843957598208031),(481,136904298930380),(482,1013428677307007133),(492,123709890961623),(495,136903762043084),(500,136903761952921),(504,14832836817),(505,1117015867454570701),(509,67076383981642),(510,67076383981594),(511,67076383916058),(513,67075712827418),(520,1040445877024710791),(522,1013431426757615773),(527,7932924206644854997131),(528,4722803379867624931353),(529,508960090113040416),(530,4722803380417380745247),(531,63228093325386),(532,70730646769417284110114830),(533,716158662213771398),(535,396364600662286361),(536,702640713217318928),(539,38991436742779240664244249),(540,9150670557278186627245),(541,576514084523606048),(542,508960090112655377),(554,20106885903320517882488529357302497318),(555,1094503917571096746),(562,1121531013564604623),(564,52896371316829043127083071),(566,8892380109248801398926),(567,128106460790951),(569,133056142303399),(570,109413622153383),(574,1121528814205984944),(583,1117024664621293736),(587,36876480744838482845556778),(588,4501501008774590750762),(593,1058460825156141226),(599,1982587),(604,131957100322997),(633,4501528034771005661234),(642,1499259),(643,136905507045564),(662,36876702128283715625492562),(674,1121526065225236665),(676,71031291808897980798419078),(677,8892389113697934983342),(680,133056611958907),(681,50583038287903),(694,1099008064873668765),(697,6862977020473640075402),(699,995414828620832910),(702,70376932360254),(705,16107184225),(706,200662080110598),(707,8486466158039661658246),(708,213308745809960),(709,133605428469948),(710,3186987),(711,130307833077937),(712,720663362091032723),(713,50582501416991),(715,7895931630506990116944),(716,15705358447),(717,6936818042709832597586),(718,224306009833544),(719,129207784562893),(720,8671005660219488985293),(721,1085491220019667089),(722,132505916514461),(723,4169459600052776591377),(725,396364600662482975),(726,702645114417979425),(727,842270998598467723),(728,594273484366512391469937319978),(729,8892366595151921602767),(732,8670983143871089336523),(733,109407313256470),(734,102815075917981),(735,463918595878543382),(736,3800425643785434095641),(738,846779545692659869),(739,1085481323140030609),(744,1117015867252736089),(751,1053968767111782428),(754,1089973375009251358),(756,8634112121488360235090),(757,549489737040388125),(762,8597218666330316988586),(765,1053965469784858720),(766,131956831797359),(767,9150621011627119288416),(768,616566986052578245781808038088),(771,927841586246377526),(772,968358042658816138),(777,1085491219751624904),(782,69520097636323618739052558),(794,1035945575864721494),(797,131957100494959),(798,131956832059503),(799,63227757641750),(804,517970587835555862),(805,53331817357341),(809,1089994267609227360),(812,544998783340699670),(813,71032730677460326759514268),(815,3800385093794521276433),(816,1121528813870391501),(820,544999333096251417),(821,614091105937163543278098448591),(822,8892389116998885998797),(823,128658297176175),(824,517964540521439261),(825,9150621011629736509529),(826,131953677680751),(827,119311441690777),(828,70376126660667),(829,1053955570690310170),(830,977397681265098894),(831,120960306487484),(832,1058448728514674830),(833,7969961829224621981831),(834,720663362090983566),(835,932333094467477639),(836,9187564044325423358157),(837,12215107647),(838,131957100691567),(839,1085497266528452713),(840,1094477525801844870),(842,14765433011),(843,8892344074954157195424),(844,4722911480553876947000),(845,16375980203),(846,132506923630800),(847,132506923581642),(848,1013424278857834649),(849,12684861498),(850,1013428124329910414),(851,932341340871843994),(852,8302003194510626160776),(853,1085491219751575712),(854,87421711769734),(855,123709555335328),(856,9187442433390716469448),(857,123708950970521),(858,15101305032),(859,1117025764266959021),(860,121510599155912),(861,932356186829086879),(862,123709286916174),(863,7896026205551691227270),(864,932341340804694166),(865,932333094467510411),(866,932347937941610635),(867,932341891634380959),(869,455612715245090992391564951686),(871,87420973473870),(872,1058448728581857446),(873,69520134529876093897367686),(874,842269348257251467),(875,12215238719),(876,100065155334207),(877,842260551895695494),(878,102815008776326),(879,1062978718233223343),(880,1094504467595583658),(881,132506252452049),(883,549502382632525850),(884,16644964481),(885,1013426477813989488),(886,16644833409),(887,1085491219147604166),(888,15704998011),(889,1040432130981970062),(890,74962293200719307437891782),(891,16241057875),(892,13825851503),(894,8634085096041432768608),(895,932347939015483531),(896,9150670557827942449320),(897,8965964399368870273158),(898,132505715417264),(899,8892371093803075444872),(900,129206173802669),(901,102816485359770),(902,1040445877024571527),(903,968388282986643591),(904,968361341596418201),(905,1058442130840871051),(906,833263249520951440),(907,132506252378321),(908,936862532081139847),(909,65289669010057027776749704),(910,118208171532426),(911,1099008066215911581),(912,720663361889640587),(913,8633918497494601515146),(914,481941790816600143),(915,1094477526070542490),(916,73146985798218124566413458),(917,15839469781),(918,8633913992245169733770),(919,136905507045596),(920,3800308533151081553942),(921,132505379938511),(922,70376462598206),(923,932333094467453067),(924,932333094467453063),(925,129207784136843),(926,72846488503903778604712080),(927,129207784038539),(928,132506923581610),(929,9003105606939358675099),(930,932356185352691847),(931,1058448728581857422),(932,1117025214175502509),(933,4243215040154167599151),(934,134156593750236),(935,2040035),(936,1859767),(937,1117027414004408500),(938,463901001410535438),(939,252231819058208793),(940,7933045819780329840787),(941,517946396499173398),(942,15839494325),(943,130303873360014),(944,842269349196808334),(945,96218677321870),(946,932332544376094855),(947,8486322025257252348046),(948,1117025764669620397),(949,1117025764334338260),(951,1085481323139809415),(952,70375925473342),(953,1085497268072218825),(954,1044962122311188519),(955,129207784300717),(957,1085491220020134095),(958,2039894),(959,1859799),(961,136349642858551),(963,8855450584058294812829),(964,936862535503962271),(965,126458200178759),(966,1121528813870252208),(967,1085496717980688523),(968,1053928080886325279),(969,134702725243050),(971,114363102093451),(972,968387730009702535),(973,936862535235395729),(974,788217356233130129),(978,788217906391654539),(980,932332544376094859),(981,1022377595532795974),(982,9150670554527931408584),(983,114363102478471),(984,1085491219147604103),(985,8486466158589753508040),(987,1085496717980844236),(988,549489737577488415),(989,517970587902730319),(990,130307229155533),(991,4058752127208774099023),(992,1062978719843991756),(993,133606502310101),(994,123709354016928),(995,1040445325188653191),(996,134156258123976),(997,1121528814205984976),(998,517946396431925270),(999,1053968767246000158),(1000,549492487027834906),(1001,1053956675907190982),(1002,1099010266179010764),(1003,896304297448423559),(1004,1053937981860438159),(1005,36574249303446723945619494),(1006,101716571013289),(1007,72846304018449742578434192),(1008,136351656902713),(1009,1022384193407967314),(1010,50583038287901),(1011,69521130771167260804972683),(1012,579425459516329135913662243016),(1013,70730646913614396473835720),(1014,100615985488010),(1016,134155184070813),(1017,792729753094414482),(1018,70376127029307),(1019,8707854061786857488466),(1020,36876480744838482845556810),(1021,9187559541275551695048),(1022,132506923532469),(1023,15235178663),(1024,1062978719844114637),(1025,103915929870504),(1026,36876480744838482845556815),(1027,14832697501),(1028,8892393620046274076817),(1029,129757137477805),(1031,132506990485703),(1032,132506990485680),(1033,8966180598543021744334),(1034,132506923376839),(1035,576514084792041504),(1036,133606502326460),(1037,1089975025887764626),(1038,73146911988722182323912850),(1039,8929066404872709161106),(1040,132506923507913),(1041,83020846137431),(1042,1085491220020101280),(1043,1085491220020125856),(1044,1085496717913694368),(1045,1117025764669882573),(1046,8929309628392195866825),(1047,132503030849552),(1048,103916399657128),(1049,495454788252196878),(1050,508960090381475872),(1051,134156593627341),(1052,1085496717980852429),(1053,129207381745837),(1054,136903963140277),(1055,8929070911221921120426),(1056,129207381631133),(1057,968372336846889098),(1058,797232803033186448),(1059,1085496718383653076),(1060,8892393620597372199057),(1061,102816753819818),(1062,129756399468732),(1063,134156593365165),(1064,932347937874485393),(1065,63227824889926),(1066,8486479672687237652682),(1067,134156258058449),(1068,113809252556943),(1069,103916399591592),(1071,123160135016604),(1072,8855486620551492485288),(1073,123155504037921),(1074,941322697374924832),(1075,132506923507916),(1076,932353985255563403),(1077,1094477525197996179),(1079,74962330121231250302075052),(1080,544997684567400496),(1081,842269349062525062),(1082,517962341497954329),(1083,15705161839),(1084,132505715466441),(1085,436889850013261850),(1086,136904298856608),(1087,136905037152473),(1088,133606502006965),(1089,1099010815867715793),(1090,8892375600151817486536),(1091,1121520016837714127),(1092,9187564037178396377293),(1094,87421443252359),(1095,842273747646120104),(1096,1062978718233125003),(1097,5903674262249538666630),(1098,1058448728716075162),(1099,94018647244934),(1100,1058448728715944075),(1101,123709890822301),(1102,102816485294234),(1103,549492486356312090),(1104,1121528814205870288),(1105,1040428282691068039),(1106,70376932360251),(1107,1058449279075868826),(1108,119311374639250),(1109,8486322025257252274310),(1110,15436726383),(1111,1040440927074992270),(1112,124807925784691),(1113,1085463728604979342),(1114,936862535235526815),(1115,614092012926716688527107997874),(1117,8634008580482332352650),(1118,8670987641421523443850),(1119,1013430876330262673),(1120,792729753027223687),(1121,132505111339181),(1122,1040428282691272873),(1123,103366643761299),(1124,1085497266528559277),(1126,1085481323207401670),(1127,1103514961828012178),(1128,83022926962826),(1129,55616380669045303061651592),(1130,9150670557827942441133),(1132,8929066404873044705419),(1133,7933036814229268979851),(1134,968376734960574611),(1135,1013428676904296593),(1136,4058752127206894788655),(1137,7490224873471770607772),(1138,72540862334610372714422310),(1139,12483747963),(1140,596756620066319953411897024646),(1141,1040455223813464263),(1142,1049465171377447046),(1143,1035947225669755014),(1144,720663362090942603),(1145,716156463526002822),(1146,129207784546474),(1147,932345738918355079),(1148,396364601467789343),(1149,70730425516628120187928635),(1150,67707520536664406315245599),(1151,788217906391621767),(1152,96217066512527),(1153,846779546095444138),(1154,123155906789409),(1155,8264857502583775559738),(1156,133055739748507),(1158,1117025764334076084),(1161,96217938935951),(1162,65289927079803932852248712),(1163,549502933931933783),(1164,4482848325663525781442146834940040),(1165,8590835771),(1166,8264623273616945160218),(1167,576527827814826031),(1168,69520872336584250657857686),(1169,117655865139289),(1170,9150548930945954291766),(1172,8892389113697733558444),(1173,126458199138375),(1174,8929066404873380405418),(1175,12483739711),(1176,132506923630768),(1177,69520060742900351029821599),(1178,968361891486474387),(1180,132506923376816),(1181,846779545893945483),(1182,833262699832221838),(1183,1013428127618302105),(1184,100065357193279),(1185,132503232192687),(1186,1085496717980590253),(1187,1085497268139139241),(1188,132503232192657),(1189,65289410570967669760229521),(1190,136905036882101),(1191,1085491220020134100),(1192,134156593750204),(1193,4501523526773063213106),(1194,136905037152437),(1195,132505379938449),(1196,69521536640073127620591777),(1198,72543260834744847966658703),(1199,1058449279075877039),(1201,8634085116382599127127),(1202,549505682375450686),(1203,1085481323139948679),(1204,1085491218744606873),(1205,68010194893553321233694790),(1206,1121528814205796521),(1207,1053956125748215946),(1208,941344690761965702),(1209,846779546430816403),(1212,6936818041062713122950),(1213,1013428127618662560),(1214,65288783476248604570755208),(1215,134703866249397),(1216,75263159357832243644145800),(1217,614088687900872197106937569428),(1218,1121528814205788361),(1219,63227824889878),(1220,549486988798541850),(1221,549489737913221194),(1222,576514084792107040),(1223,8892375602350840471697),(1224,7637740269920173834383),(1225,102265051635847),(1226,38219706691601532352730714061180592226),(1227,963833549088817231),(1228,132506923434160),(1229,1089988764480766031),(1230,1117021364273741935),(1231,824246703410618515),(1232,579425459516324627911827079302),(1233,4746653364357731243776642494054534),(1234,85768416796697),(1235,69521130766643865874161798),(1236,549502382296875034),(1238,1499250),(1239,15435964527),(1240,50582501416986),(1241,74961886894903797318549552),(1242,6789226075725204021383),(1243,15704973435),(1244,8671005660219421343883),(1245,8929233055646141317142),(1247,12685107368),(1248,62871780292669494613074056),(1249,74962330121231250302075057),(1250,114363102224523),(1251,75264192573692292235722913),(1252,846779546028318867),(1253,128658296397871),(1254,481935742965604383),(1255,517967289300475929),(1256,554652149332970988979622395935),(1258,134705208270977),(1259,517967839056322615),(1260,128656685785135),(1261,136901614207129),(1262,1085463728873529489),(1263,8892344074405005230233),(1264,65289927305010855409795206),(1266,788217906391629969),(1269,1085491220019675289),(1270,8670811988390866698375),(1271,129206509478058),(1272,4501501009324950700111),(1273,1013429227197423769),(1274,1085496718316142761),(1275,644075225155715142),(1277,1053968771004096598),(1278,684613671532027926),(1279,1121528813467697312),(1280,123709823328401),(1281,83565098557457),(1282,129757473112221),(1283,1085495068646301872),(1284,123709555277984),(1285,129206173704365),(1286,15839207605),(1287,1085497268072161425),(1288,1085494517279621265),(1289,1085495617529675945),(1291,65288746582760457151651976),(1292,932341891634348167),(1293,932341341543014539),(1294,932341341542989959),(1296,126457662529583),(1297,1121528812259319953),(1298,16242262139),(1299,517962341498150943),(1301,1085484071852146845),(1302,15905710127),(1303,1067439980554870814),(1305,109409125204055),(1306,128657893843040),(1307,132505916629165),(1308,131955220668463),(1309,1085481872895901865),(1310,113259361722383),(1311,711654513434574991),(1312,1080949679992332315),(1313,86871888846983),(1315,4381495706021261492624337325392006),(1317,102814874558598),(1319,103915392925853),(1321,1067482314907189278),(1322,12684050460),(1323,1523835),(1324,581027580426731570),(1325,10469777501),(1327,12483256435),(1328,98967926169768),(1329,128105185681579),(1332,16241868923),(1333,102266796204086),(1335,128655142281263),(1337,8523373161384681005198),(1338,1103514962096447634),(1339,1090000864813703348),(1342,842273747645841542),(1343,1035951073422860384),(1344,8671005660219421614219),(1345,1053968769125048378),(1346,7674777890848593273003),(1349,1080990369439408224),(1352,79171347030041),(1355,842260551761551505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23620a1c5af02cd 0x210c059813d0a3e 0x3b436b80310c2e 0x4f6045862701ae) (w 0x1b5445e83110c59 0x1b64291845b0d82 0x5344a082370dae 0x35c09e808b0c4e)) (q (w 0xcfc01886170186 0x1b6403885b506ba 0x18a42bc814d00ae 0x4f406186d7003a) (w 0x7448e419b81ae 0x66c08985d7020a 0x70e018861701ae 0x18b445e87ff0d01))) (q (q (w 0x1b5c36a83350386 0x66c09f813d0186 0x185c04586270166 0x21ea09ec0d70062) (w 0xb9409fc6bb061a 0x44c2eb813d0c4a 0x1b5c0cd81050dba 0x35c04586270186)) (q (w 0x7431480310c2e 0xb9409f85d68187 0x185c08286dd0226 0x1b5c00e86290062) (w 0x35c04586270a4e 0x61c154817c827b 0x236c14d81e50126 0x59c0e38a1b0dfe)))) (q (q (q (w 0x1b6409e814d01be 0xc430b80b30c4a 0x30c29386d7003a 0x2ce06b808b0c4e) (w 0x2cc00e84690c51 0x149c36b88950c5a 0x35c04586270186 0x53209ec0310c2e)) (q (w 0xc430b813d0286 0x189c06185270dae 0x2ca061c0d70116 0x175c205810503d6) (w 0x185c06b80c30226 0x7600e86290062 0x74316877f1179 0x2cc19a80c30236))) (q (q (w 0x22c31385270dae 0x76018861701ae 0xf02018c40507f5 0xe34325408b8452) (w 0x18c41e688528167 0x19b424080ce8187 0x35e16382cb06e2 0x295209eca13108d)) (q (w 0x17e209fc10d020e 0x9242b04143905e 0x66e2b585a682cf 0x12a20e1c56909e1) (w 0x7f442242778b0a 0x506186814084f7 0x175a14ac327063d 0x414148429b8fca))))) (q (q (q (q (w 0xc1e2c1862885db 0x18ac318874b0c09 0xd86461821e866f 0xe164a688310abd) (w 0x4f449c827b0941 0xb641a986f50956 0x1dec20784130d6a 0x1bb4374836b0b66)) (q (w 0x9ee3bf85230a32 0x1d04461881908b5 0x185a1cac845043e 0x157c15583978b26) (w 0x1d0422d818709f2 0x1d2445a81fd0bce 0x121c4088405072a 0x1bbc1a9830d09c6))) (q (q (w 0x1ad43b9880f0dea 0x1ba4376836b0ef6 0xe342808630872b 0x101414d4401870e) (w 0x1ba4376877b082e 0xee429884668537 0xc3c1c480d3031a 0x148430283ff0626)) (q (w 0x18ac2eb86310212 0x15ac2b4862d0c66 0xa6c313838d05e2 0xb6c1678417080a) (w 0x1dec35a84130fa6 0x34e37486ed06d6 0x231c36e87970239 0x1ba4376836b0542)))) (q (q (q (w 0x105c13d80d30c2e 0x12ac3e982dd0ab6 0x1dec35a8413072a 0x63637486ed06d6) (w 0x27140e981fd12dd 0x1f4c17d8a07031a 0x1ad41ca84b70956 0x1ba41b5877b0826)) (q (w 0x2a140e9418d8dda 0xa6e0ee89c50642 0xcd420784130d7a 0xc3e506818685e3) (w 0x1ccc28685470352 0xc4e0ee84e109be 0xb1c25a83270c01 0xbc418383130536))) (q (q (w 0x138c29d88368713 0x111c14d8307096a 0x151c28686bc872b 0x8940fe81a70352) (w 0xe5418983070442 0x9ec19a81dd0712 0x1af41834395831a 0x10b420787fa885b)) (q (w 0xcd4183836706c6 0x175c33886308883 0x77c1c285070c2e 0x10142868181096e) (w 0xc03d89a688cf 0xe120e8c1d103aa 0xe1627281d5890a 0x179c4e882270b35)))))) (q (q (q (q (q (w 0xe342b482070106 0x269a234c27b0c4e 0x11c60e987d90006 0x161c0ff89db08d1) (w 0x11c437f83210e8a 0x1454318854704d6 0xe142ad84db0a36 0x1014403846703a2)) (q (w 0x9ec313836506d2 0xdac39985170a1a 0x119e0c68441072a 0x11a625b81df0acd) (w 0x15a44c3849712c5 0x9fc030813b0ad6 0xc842a3874511d2 0x61c25384db0a36))) (q (q (w 0x11c441e83850dfe 0x119c315846903a2 0x189c399850d0a2e 0x9ec220836b06ca) (w 0x11061ca81b5031a 0x12d424183210f65 0x1e3427384e9138a 0x1e2413f817888cf)) (q (w 0x12e434d8471030e 0x105c226818d0a8e 0x125e13d8307088e 0x17a4254c38d0c4d) (w 0x145431884970a06 0x1f4c19087af11da 0x111c2098569138a 0xe542208467060e)))) (q (q (q (w 0x1f4a1cac27b031a 0x145c1ca444191d6 0x15a44c54395831a 0x119e3c4830d080a) (w 0x15a42f387b90c2d 0x189c2338497880a 0x7d430244678392 0x7bc2b7856b0c56)) (q (w 0x18c425484670bf2 0x111c28b851b0a2a 0xe540da818d04f6 0xa2c3514467860e) (w 0x83a145c2a50ad2 0x60c26a82b70392 0x276c2a384790916 0x18bc28b856b02f2))) (q (q (w 0x18c428d86050516 0x122e0da869b0a2a 0x15ac2fc820f03e9 0x8943a2420f8ade) (w 0x257415b85870306 0xa2c245820f0392 0x18c4317862b0c0a 0x126c28d85170a2a)) (q (w 0x1a6c2b0855d094e 0x10b4286840f0d5e 0x119c1ab836706c6 0x63413d8335060e) (w 0x18c2107c395036a 0x1d3c28a849f0282 0x12ac2b4874d080a 0xb343e585a08283))))) (q (q (q (q (w 0x504286828b8e66 0x50625589850c4e 0x632145c9850515 0xe54107827b0282) (w 0x2834401884c8283 0x163c27085470352 0x18141148a58841f 0x1454318838d08a6)) (q (w 0xe56316862b0a36 0x22e318808b0c09 0x185c13d83950c4d 0x83c28b850d070a) (w 0xda41b282cd0a1a 0x273c2e14385831a 0x9fc1cac6290c0a 0x146c3188249030e))) (q (q (w 0x12dc26d85150a8e 0x143413d8627070a 0x6341b48365059a 0x212c41f438586d6) (w 0x146c28a83370c2e 0x136c426433784d6 0x4c10044678a8e 0xcdc2fc87dd0027)) (q (w 0x83c1c284670a36 0xb3428b850d0282 0x83e0c6836906ca 0x634107874f0e81) (w 0x6a4274420f8282 0x120c3f54385890a 0x139c3c684e9096a 0x9240c3448b9332)))) (q (q (q (w 0x13742a2449b9186 0x22c2f344b18916 0xa7410486170106 0x1f4c28d824308ea) (w 0x12dc25a821f030e 0x12c434e84e30a2a 0x122c0a086270936 0x83c1c2826b04f6)) (q (w 0x6e42fc408b831a 0x155c41f8187042e 0x151c28d85170a1e 0x129c25b84ab09ba) (w 0x230c0c342438a2a 0x134e2b1875d0963 0x1f9c3a08321064e 0x138c3d9845b090a))) (q (q (w 0x145412189850f96 0x9ec107848b0116 0xd42045c141031a 0x7c4028802f006a) (w 0xbec2a389c70aaa 0x104c22687d30d6a 0x24b2028c447082e 0x50411080510a36)) (q (w 0x63428a808b060e 0x22ac041849680a3 0xb7428b851b125a 0x50402887d30d6a) (w 0x111c31884a90826 0x145413d808b060e 0x1d3c2504051831a 0x6340a080510966))))))) (q (q (q (q (q (q (w 0x18141df861680a3 0x146c4e38503107e 0x189c35a84890a8e 0x11340a08051030e) (w 0x111c0c685150c62 0x14613d808b060e 0x2184186856907f5 0x60c28785470a2e)) (q (w 0x145431884a900a2 0x111c202818d04f6 0x17e2028c08b060e 0x12a41dd41f18e62) (w 0x145406582cf0c62 0x6bc0d885c30616 0x189c028818d04fe 0xc1c22386b504f6))) (q (q (w 0x24cc0f841b18116 0x9ac0a0856f0c56 0x32c28b860500a2 0x89413e81790b86) (w 0x63430281b1030e 0x189c0288417089a 0x22c183844704f6 0x9d413c81868363)) (q (w 0x6c6028818d0362 0x4ea107c51b0319 0x41c110c3fd0952 0x83c140816d0bce) (w 0x63413d85690bae 0x11342238417080a 0x614028808b060e 0x26a2028c1b10302)))) (q (q (q (w 0xa1c35141b1861a 0x181431882a5027e 0x179c28d85150ac2 0x103c0c6850d02d2) (w 0xcd4028842d0d5e 0x100a09fc08b060e 0x2a440d420f820e 0x4240a686170546)) (q (w 0x83c2f38403020a 0x18c41868347071a 0x14543ea8561094a 0x5042b4851b0e9e) (w 0x10b4207818d0a1a 0xc1c19a805106c6 0x175c045827b0c4e 0xe142a34051827e))) (q (q (w 0xfac183408b890a 0xe1424d413f8dd2 0x21e409f41418dda 0x10bc2e1418d80a2) (w 0x179c1c78627041f 0x9ec03d80790fbe 0x63435a80510792 0x7a2121c6ed06d6)) (q (w 0x13c27341e9871a 0xfd425a833302e6 0x1812027c6b5059a 0x1474292863103d2) (w 0x13c1f386270b86 0x1ecc02883c90486 0xd4437782cf04f6 0xdac0c686b50896))))) (q (q (q (q (w 0x1984166404f8dda 0x7a61b583e50f66 0x9ec0c686b1009d 0x189c1ca86308487) (w 0xd941f4851b04f6 0x63402781e90486 0x13c28a827b00a2 0x215419a842c809f)) (q (w 0x144183827b07ca 0x1ba428b804f0dd2 0x114c0e1404f809e 0xe3422987f68387) (w 0xf0c194872f0c62 0x9ec3138569060e 0x634028804f0d72 0x12141b0856683d3))) (q (q (w 0x12d424584e30a86 0x90e028827b06ca 0xc843f384df0ab9 0x90c16683a504f6) (w 0x144027818d0d72 0x129c28a81b884d7 0x61c242826b09ca 0x4d415882b3056a)) (q (w 0xc13d810b006a 0x90c16683a70642 0x13c0c686b903e6 0x5242f3403580a2) (w 0xd40be85d7086e 0x42c3f3862906ae 0xf0c2e180030076 0x7a412183e90642)))) (q (q (q (w 0x1ae4315827b0c4e 0x7cc0c68051009e 0xdac3f440358922 0x4d637686e9057a) (w 0x63413d8491006a 0xf941834035809e 0xc5c43382cd0dd2 0x7a6027818d00a2)) (q (w 0x262400c81050d81 0x90e2b488b511de 0x1cbc318838d0262 0x221c1e185c30652) (w 0xc341e4830707de 0x13c35c827b0c4e 0xd42fc818d00a2 0x1c7a098c1e90c5a))) (q (q (w 0x138c0c381790a86 0x12d410982170486 0xf0c225805b071a 0xc341b5805907de) (w 0x13c35c827b0c4e 0xd42fc818d00a2 0x9ae09881e90c5a 0x90c20587b90bcd)) (q (w 0x18c4159838d0bae 0x20f428a85670c2e 0xc840c384b513aa 0x122c3f38213042e) (w 0x9ec313830d0ad2 0x634028804f0d72 0x7a431680350bf2 0x90e13586290262)))))) (q (q (q (q (q (w 0xc020851b1155 0x90c1b283470642 0xd42fc804f0262 0x7a409a81e90c5a) (w 0xd6027818d04f6 0xd4098c5170dd9 0x179c0b485d6826b 0x1ca2121c109021a)) (q (w 0x2622135c5610a4a 0x189c30b838d0486 0x9ae2b484ed04d6 0x9ac13ac51d0c61) (w 0x10401f836b0f8a 0x7a419086e9000e 0xb2c1d283a307ca 0x13c186805104f6))) (q (q (w 0x1ba20f4c135006a 0x1d740c3426b8fbe 0x138c240826b0426 0xe3c35c832909ce) (w 0x9ec37483f506d6 0xd4027818d00a2 0xd428b81e9026a 0x1cbc43a8630806b)) (q (w 0x10bc167834d0652 0xf0c2f385c30c4e 0x5bc22383c907b6 0x13e01a844b02ee) (w 0x139c1fa808f14e5 0x14616382cb096a 0x83a09ac08f0cf9 0x219c31387d3059e)))) (q (q (q (w 0x1ba42f38051069e 0x5bc22383c9009e 0x13e01a844b02ee 0xb2c3f388670641) (w 0x1ba42d989590592 0x146027844b088e 0xfd417c81350e09 0x111c37485b300a2)) (q (w 0x13c01a844b02ee 0xca439786f680a3 0xf9416683b712b2 0x5dc2e180c907d6) (w 0x189c01a816f0bce 0x13c02883c907b6 0x2652027c4470896 0x129c2b5856907be))) (q (q (w 0x14543188453096a 0x145c31584ab0c5a 0xd41838a2309a6 0x122a028c04f0dda) (w 0x1442a384dd0a32 0x61c4ea85610282 0xc1c51184d3096e 0x13e01a804f0dda)) (q (w 0xd41b7836d060d 0xe2419b854680a3 0x17e4255855b09ba 0x61c4ea85170432) (w 0x288c028848b0436 0x4d63768307006a 0x116c19081cf0e81 0x1ecc28a87e7064e))))) (q (q (q (q (w 0x145c09a8985129a 0x122c10d8219030e 0xc1c5118051009e 0x1bb428c86ed006a) (w 0x12d443c82cc826b 0x14402781350746 0xc1c09a88a1060e 0xd4a09ac0510dda)) (q (w 0x506273880f011e 0x1f4c16c80d30c2d 0x1aac0a084ab0826 0x4d401a86b510f2) (w 0x162069c051009e 0x101431380d3084e 0x23c1a8830d05b2 0x12ac3e982fb140e))) (q (q (w 0x21e435581410826 0x14402781350d6a 0x23c1a888e3006a 0x1f4c17d8a0705e2) (w 0xde40a084ab0ab6 0xd435a88790d56 0x13c09a84170826 0x15a4110408f80a2)) (q (w 0x1ba2069c6e9080a 0x34c047818d8a32 0x4fc1bc85e7020e 0x105c04782cd0bae) (w 0x13c09a840f0826 0x189401ac051006a 0x114c2b58462809f 0xe4411584f680a3)))) (q (q (q (w 0x6dc13b408f8ad2 0x15a404784990376 0x133c02882d70ad6 0x1254229804f060e) (w 0xc8c25a84e308f2 0x114c3dd862707be 0xc1c1e4856b0ad2 0x4ec02783110dda)) (q (w 0x146315862d0dda 0x1bb402885410d39 0x150c0ea4051860e 0x23e18386ed09c6) (w 0xf2409ac7bb0275 0xf7c313804f0dda 0x14430b808f096a 0x145c18386ed0c56))) (q (q (w 0x15a44f840518dda 0x28f2047c4530ad6 0x20cc316413f806a 0xfc426f887e836f) (w 0x6ee02886ed060e 0x20ca0e7c5170c55 0x18b41ab804f0ad6 0x144183837510ce)) (q (w 0x150c49881b683ab 0x7541c0832d0aba 0x1bb401a856b0376 0xfc41ab804f060e) (w 0x73a0ddc05105fe 0x189c02783c90f76 0x255c28a863107aa 0x756376830700a2)))))))) (q (q (q (q (q (q (q (w 0x61a09fc1bb027e 0x1bb4109821712aa 0x15c19f41bb860e 0x1a2427241e9840a) (w 0x7541c0832d0376 0xfc417f813f0bf2 0xd4376830700a2 0x10fc395882480a3)) (q (w 0xa3209fc051088a 0x185c30285d70452 0x64c0c382ab0566 0xe341da82cf08ee) (w 0x189c15285250ad2 0xf24276845d0ac2 0x14a0ddc051087e 0x8e405682b7000e))) (q (q (w 0x12dc0dd827480a7 0x20941d2834f09b6 0x12ac027843f088a 0x6ee0288371027e) (w 0x1484029829303d1 0x15ac28085610d2a 0x137c25b837d06ae 0xe6c18883a7074a)) (q (w 0x13c21f8445104a 0x116402883710c5a 0x266c09f84ab0376 0x13c1a781bb0c56) (w 0x14e02883710792 0x18b41888a3d067d 0xd42b5804f10ce 0x17e41be837106ae)))) (q (q (q (w 0x22da029c05100a6 0x181209fc5010ea2 0xee40ddc5c30196 0x148431582d503ab) (w 0x13c1f383c90a3a 0x7a602883d30c4e 0x83e4c385250375 0x13c3dd862b07ce)) (q (w 0x18c41e483d30c4e 0x18aa0f4c05103d2 0x1441e4834f132e 0x20aa110c0350c4a) (w 0x83c313422b8826 0x8ac110834f071e 0x83e02886310792 0x2222110c0510786))) (q (q (w 0x83c02982210826 0x117c067420f80a2 0x83c276805903d2 0x7a6182805100a6) (w 0x7a431584810961 0x138c2b1875d00a6 0x1704131405380a6 0x181401a86250792)) (q (w 0x144107834f0c4e 0x1441c785c30a42 0x14e1078053096a 0x7520f4c51d041d) (w 0x138a0eac6270a42 0xb540ea42218aaa 0xfb431381e90c56 0x189402986b507b2))))) (q (q (q (q (w 0x1441e48035041e 0x7a628b86e880a7 0x4d4315420f80a6 0xf6c31383c9041e) (w 0x13c02880530dd2 0x14e0dd898680a3 0x4d620b81750891 0x175c08383b101a5)) (q (w 0x34e0288307026a 0x1e2c28a86f70775 0x28042e180c903d2 0xc1c374803501a6) (w 0x145c3c540c98762 0x18bc37480350336 0x1df406485b50762 0x1c9431640c98dd2))) (q (q (w 0x5bc1bc8a0881a7 0x1ef424f80d28337 0xd435a84470706 0x189c31785b506be) (w 0x145c315874f031a 0xc1c06485e70336 0xeea069c6e900a2 0x146c224816d0376)) (q (w 0xe3401a85170f16 0x3242f385150c62 0x189c3748051060e 0xc042a341e9831a) (w 0xeec0dd86a113b6 0x18b424f84b30aaa 0xe3406981e90e4a 0x1454315878b0c62)))) (q (q (q (w 0x189c28d85170e9e 0xd7c3748035031a 0x3242f3819b0b6a 0x34e3178051060e) (w 0x1df42b582d50679 0x66c2da835f0dd2 0x18bc02880c90bce 0x73c0698307061a)) (q (w 0x5a422440c98dd2 0x15ac4b540d3882e 0x374316831100a2 0x10340f540dd8c5a) (w 0x2401680010b3a 0xb441e380e701d6 0xe2c1c382cf05ae 0x1bb406985d70722))) (q (q (w 0x18ac06e862d00a2 0x1bb411587b70a46 0x3243bf84ed0a32 0x61c68627006a) (w 0x7c2016c6ab1411 0x39c075800911b2 0x376302856f018a 0xf1c0a682cf13ed)) (q (w 0x148c3f0862b01ba 0x90c30b816d0a4e 0x15ac3768627005a 0x41427680c900a2) (w 0x1c5c110894e81bb 0x3720c6c50d0a76 0xe3400083f90efa 0x1eac2004001870e)))))) (q (q (q (q (q (w 0x61c285855f048a 0x121c47085f90e92 0x1484271860508f2 0x1dcc313862b05aa) (w 0x1c5c4a786b50a3e 0x144318856b0f86 0x324000813b0dda 0x29434a80bc839f)) (q (w 0x103c28483af027e 0xecc3f08256817b 0x15bc0ea8521124a 0xe1c1d8813f044e) (w 0xec405e894f0aaa 0x34c016816d0956 0x73c02886ed0c62 0x3241c380010276))) (q (q (w 0x2f416a8262817b 0x189a05ec0010c62 0x431880bd0a3e 0x2f610b81868003) (w 0x134a0e7c1e509c9 0x1edc192832712da 0x7563768035093e 0xb540f2868f08c5)) (q (w 0x158c3ae8627030e 0x18b4229856b0a32 0x18ac276845b03aa 0x324376813b0262) (w 0x7ae392862683d3 0x7a41ab81f18a32 0x116c0ea862d0c56 0x1bb409d84ed0262)))) (q (q (q (w 0x7c431541e98192 0x4c422d81d50c5a 0x324376813b09da 0x7c41ab84e283e3) (w 0x32437681e9090a 0x75431683110062 0x4c422d80010ad2 0x324376813b09da)) (q (w 0x12ac402862c8063 0x4c43158031094e 0x15ac2b486ed0276 0x23c31540318192) (w 0xc402c8517094e 0x32c2df40598192 0x146c28c860f0c8e 0x195c016816d0b9a))) (q (q (w 0xc428b84ab00b2 0x16602880c90002 0xc4028818d0191 0x4c60d48186811f) (w 0x28342af84e5039e 0x324028808f0a8e 0x120c3e4408f80b2 0xc402c808f0a76)) (q (w 0xb3c3ba40598192 0x1f840dd83bb04b2 0x4a2047c56f0c0a 0x101435a8443105a) (w 0xb400080350ad2 0x13b401880510192 0x4292808e8253 0x32402c802d02da))))) (q (q (q (q (w 0x189a0c6c03100a2 0x7560c681cf8a46 0xc440ea87f90c55 0x136c316845d094e) (w 0x4a4223874d0aba 0x324018856b0ad2 0x18b2094c4ed00a2 0x117c22d87b70386)) (q (w 0x13b41158001006a 0x140c02c80c90062 0x120404741c38252 0x185c29282af030e) (w 0x5b400080dd0486 0xc402880c9005a 0x18b418884ed08ba 0x15a4426840300b2))) (q (q (w 0xc440e1862b0002 0x14441cf83770c5a 0x4a401880c90e2e 0x23c26d818c811f) (w 0x13b422e81c30c56 0x70c31581cf0192 0x15543b986b4811f 0x1f8c3db40dd888e)) (q (w 0x70c31580dd011e 0x14400080350ad2 0xc402c84ed0456 0x16609485030192) (w 0x147c0f5408f84ea 0xc4028844706ae 0x18b431580590c62 0x262c31340dd811e)))) (q (q (q (w 0x374202851f0622 0x18c400085690c5a 0x1efc313400180b2 0x11e43db851f08a2) (w 0x1f0c4a788470826 0x23c31580010956 0xd42b580590c62 0x601880510192)) (q (w 0xc635a84431059 0xd420284170f22 0x1bb401680010bce 0x6da02cc0510192) (w 0xac402f85630956 0xd5c1be81790b6a 0x1d6c30b8059088e 0xb42b5851f0c62))) (q (q (w 0x1f8402880c90dda 0x179c30285c3018e 0x20b43c840598002 0x101435a84430a3e) (w 0xb400085e7006a 0x23e02880c90dda 0xc44316877f0f6d 0x17c01a856b067e)) (q (w 0xdc41ab80010bce 0x1bb40648051088e 0x5dc0b985b5011e 0x1bb402880c9005a) (w 0x23c2938058811f 0x114448b863080b3 0x1d343db87c30a06 0xcfc188862d0956))))))) (q (q (q (q (q (q (w 0xd5c1b884430e2e 0xb401a856b0ad2 0x189c02880c90dda 0x1efc315408f80b2) (w 0x1edc409847908a2 0x15ac2558031108e 0x111c209840f006a 0xb402c8627011e)) (q (w 0x1e4402880c90dda 0x23c2238405082e 0x14437680010bce 0x1540198902806b) (w 0x18b44e680990c2e 0x101435a83090ab6 0x111c27484e71332 0x16d41be81350432))) (q (q (w 0x15c031805f0bf2 0x14437685e7006a 0x61a019c0010192 0x3443244035927a) (w 0x146c28c86050c4e 0x42f385150c62 0x601985170c56 0x151a019c10d0805)) (q (w 0x402740519106 0x13e214861c8003 0x188a02ac9cb0af9 0x1b042f3828f084e) (w 0xd4c47680191326 0x189c534854b03fa 0x1d040da8187129a 0x201c15288c30642)))) (q (q (q (w 0xc343f38327080a 0x13743d9855d0abe 0x145424184850a76 0x16628c848b0e9e) (w 0x402fc5990af9 0x146c4978515144a 0x138c25a829b1096 0x151c28c848b0d3a)) (q (w 0x13a031c50f00b2 0x151c0048557118e 0x1fc03985f90e2a 0x82c02b808300f2) (w 0x15602a85f8811f 0xd4419080031156 0x26628a8a250a36 0x155c2fc883f009d))) (q (q (w 0x15c0c3808b042e 0x12dc28a820b0a36 0x12d428c848b0536 0x146c000868b0132) (w 0x146424584b50536 0x22ac36b8054809f 0x23c1a883210006 0x12d414d8063009e)) (q (w 0x1a742718a25096e 0x1454000848b00b2 0x13e28b85190a36 0x289402cc0010af9) (w 0x7442fa805480c7 0x2194314408b89c2 0xdbc1b5815b0002 0x9fc2e1408f809e))))) (q (q (q (q (w 0x10ec0c38627079a 0xaec28c86290002 0xdbc1b5815b06ae 0x11942b080510492) (w 0x23e027808f080a 0x26624289470a8d 0xd5c063c001102d 0x16b43438a468193)) (q (w 0xda41b780c9029e 0x42418689b08193 0x186c329808b093e 0x116c28c80c90bb6) (w 0xaac28a8547125e 0x61c12482b3049e 0x2641b5851b0002 0x193a045c55b0ab2))) (q (q (w 0x1b1c02a40998986 0x145422d87410aa2 0xabc0ef81e5125e 0x15628d80010116) (w 0x1ea40a480f701e1 0x18a045c0030216 0x116c3a0851b0dae 0x137c42640c98a2a)) (q (w 0x32206ec3690d8e 0x1d0406e85f91396 0x32602a851508b6 0xd0206ec4ab1099) (w 0x81c04581a308ea 0x1464232831308ce 0xda406e851b0106 0x213c28c84708117)))) (q (q (q (w 0x32406e808b08ca 0x158202ac36900aa 0x272c031408b88ca 0x146c28a81f30dae) (w 0x12dc26f80348193 0x144124853f0aba 0x1d3201ac08308ca 0xd42fc80c908ca)) (q (w 0x6e2028c0550116 0x14543148a5b0562 0x11943a6855d094e 0x101404580350bf2) (w 0x13c047836b00a2 0xc943e040358a2e 0xd4312404f893e 0x400e857c806b))) (q (q (w 0x1561b784e680a3 0x22e4b4889b13d5 0x13a2047c01101f5 0x6418540c98902) (w 0x3de000898c81e3 0xbaa060c3ab0181 0x5b43594015802a 0x2c6058823a8217)) (q (w 0x1ad4094c3ed11bd 0x12f42be41359402 0x6360cc8a1c82ef 0x81c274834908ed) (w 0xaac3c9855e8347 0x6e60e48740836f 0x81c23b82f70029 0x5624081930192)))))) (q (q (q (q (q (w 0x15f2045c1730115 0x132c0fa40c98996 0x289437b867a8387 0x75640786b483a3) (w 0x7a63d983270fd1 0x1d9a0f5c34f0ef5 0x7c60e388d90a3a 0x7d628e845d08ed)) (q (w 0x11dc27081a7091d 0x4452420f8a2e 0x8e600d83408443 0x22aa121c58f1099) (w 0x10ea122c083115e 0x13242be42498002 0x1ab40a3424f8002 0x9ae25586de84c7))) (q (q (w 0x9de2028a4107fd 0x14213cc4b910dd 0x564314427b8d1a 0x22640e6881c82b3) (w 0x60425b870084fb 0xa06170847684ff 0xd62146c2171189 0x219c01a428f879e)) (q (w 0xa2e256828a8537 0x129215bc3cb1319 0x108a15ec31b0396 0x5c44a542d18796) (w 0xb863c3837e85af 0xbae4cc81ad0d39 0xbc620b81730895 0x72410281a10d01)))) (q (q (q (w 0x81615885c48343 0xbde4cc893901b9 0x98217cc0ad147d 0x454096403b8076) (w 0xbfe0a7814a84c3 0x15f2180c3310299 0x5642f643078bfa 0x1bf432641e183c2)) (q (w 0xc2e257857c8613 0x128a189c9870c4d 0x28e42d84317864a 0x1282191c01d0bf2) (w 0x23ec30d43258392 0x1a9c053814a8667 0xb3c31f43378106 0x2a040e586f2867b))) (q (q (w 0xcfe04180ed0fda 0x189c0d8c1b10b0d 0x137c11243598a4e 0x112c43c86b486bf) (w 0x1ce21b0c36b0d5e 0x53c001815b0fda 0xda61e5843a86c7 0x18ac31389530c61)) (q (w 0x13ca1b8c4af0c5a 0x18b43158631144a 0xde60c2892c86ef 0x175c2f381530b69) (w 0xdfe2a7862c82a7 0x5621c0c2cb0cd9 0x105c1de415981ea 0xe160b285908707))))) (q (q (q (q (w 0x19a0e1c2bf0385 0xdac33540678b02 0x9661608258857f 0x268a015c0010055) (w 0xdbc0a042c18106 0xe1e06f89e08283 0xb8200ac2170029 0x1c13e42e18592)) (q (w 0xce62b5833884fb 0x2421c4c01d11c9 0x14ac033409182e2 0x5c62bf869880cf) (w 0xe22170c2cb05c1 0xca41904389899a 0xe2e2a785f08653 0x61a1c8c73f0341))) (q (q (w 0xe4445e43958d2a 0x139c53184e28723 0x13e47a84ad009e 0x4a1cdc2b10e05) (w 0xdc090439f8382 0xe9e41a8624874b 0xebe00280070109 0x1eda1d9ca570af9)) (q (w 0x364469404f809e 0xee633b8914876b 0x1cb21d9c0010765 0x147c25743cd8332) (w 0xf6e4c8820887ab 0x267c36788f10011 0xdac4e243e5866a 0x18a40b1843a87d7)))) (q (q (q (w 0x18bc1b7836b0b6a 0x18cc3f083cf02e2 0x18c428e862b0a2a 0x1a043138a571352) (w 0x36c00b80eb0b86 0x21a418683570012 0xcdc00086bb06a6 0x52c19f8149020a)) (q (w 0x1f3431841638106 0x185c45584570312 0x1b7401f803d0e26 0x18140b180190012) (w 0x3140a48337067e 0x229201ec0830296 0xd8c1f24163898e 0x5842eb815b029e))) (q (q (w 0xd4a0b0c6290b6a 0x26bc31741719466 0x46400d800886c7 0x147c1cc43e58d02) (w 0xe8c1f888848733 0x38e071862887df 0x53c06d800b0295 0xfd628a84ae8017)) (q (w 0xd6c31c88710c81 0xd6e2b8856909ae 0xfe61088215030d 0x9821fdc1990411) (w 0xdf41704261816a 0x25ec1a7836d06e6 0x132c02840bf817e 0x1f3c25e8a5285c3))))))))) (q (q (q (q (q (q (q (q (w 0x17ac2ee44018bde 0x17ca206c5710bde 0x108e20684bd04ee 0x9de2b8841704ed) (w 0x199c33283cf02e1 0xba20b8c51b0a42 0x1732174c31d102a 0x173c26186b5102a)) (q (w 0x25e454144278b96 0xffc0bc81090d82 0x177c04a85f9131e 0x203c34e855b1396) (w 0xd8435a82dd05f6 0x105c20282e906d6 0xec41868571081e 0x724310409581ea))) (q (q (w 0x5c41ff82450212 0x17cc1a2834b05ba 0x17f435a85e104ee 0x101404a868d0c7a) (w 0x2561868571082e 0x18f413b810b0be5 0x10042f585de82e3 0x1ad417d880f0d3a)) (q (w 0xba41b5836102da 0xec404a842702e2 0xc342b88417080a 0xbec34e89fa812b) (w 0x5c61b586b505b2 0x18d43db851f08b5 0x133c04a8171063a 0x166204ac3630826)))) (q (q (q (w 0x5c41d888ed0d3a 0xd8c04a836b0f62 0x19bc25581d4812b 0x1d0204ac363012a) (w 0x7943b4884f09f2 0x266445a821f108a 0xe5a0b8c36b05d6 0x61c0db85e7080a)) (q (w 0x132c2fc81fd0426 0xd840a08171081a 0x12ac18686b50536 0x1bbc1a9899905d6) (w 0x22b419a836b0fa6 0x2542098417080a 0x105c20284228283 0xc342fe88b50ae2))) (q (q (w 0x25435a8367069a 0xd0204ac1410c7a 0x26cc31741418006 0x12bc02841718002) (w 0x40412580fa83ab 0xa8417c829c848b 0x9de25b87728497 0xeea16cc45113ad)) (q (w 0x4f216ec4030676 0xc2a09ec4ab0f86 0x85c4fa42e98002 0x41bf857c85f3) (w 0x89c29383708617 0x149415781e3053a 0x78e157818514ee 0x14840f1851b0d6d))))) (q (q (q (q (w 0xc761c0834e83c7 0xa2a0b3c24d02cd 0x10642c5428b8596 0x170c4d286288597) (w 0x22ac00d81408677 0x18ba0a0c0830412 0x13bc3ab43458d3a 0x1a7431784d10afa)) (q (w 0x4334853908f2 0x10ec1ab83d1003a 0x10cc0ac83d10002 0x1f8430286330b86) (w 0x7f60fe85f882b3 0x1ea21a6c89b0779 0x35444b434f8f2e 0x1e744f289dd11fe))) (q (q (w 0x2664175821e86cf 0xd0e495834286e3 0xe0619a86f900a1 0xd121cbc6911129) (w 0xd0a1a2c47908f6 0xcd4456862d0622 0x12ac40087b68623 0xdb41b581ee8687)) (q (w 0x326064862a8763 0xeee00e80010e69 0x132c1dec51f03a9 0x280a1e8c5230c56) (w 0xda21ffc5b50116 0x14941b144018002 0xd4c1b781d5081b 0x17e2207c00900de)))) (q (q (q (w 0x18ac1b184cb1166 0xb9c00d806f03aa 0x58a0eac009081e 0x752207c62d0de2) (w 0x420741d58a42 0x7142fc440f8c2e 0x1d92207c009081e 0x41408685e701d2)) (q (w 0x100c1c689ac8847 0x185c1868a570846 0x10143fe44038012 0xe3409d86328847) (w 0x5842118553056e 0x298411287b10c52 0x85c20641618002 0x400e857d02c2))) (q (q (w 0x70404082070c2e 0x103c0048195143a 0x148406141618806 0x5940b485c30c52) (w 0x1aec36082cf023e 0x30e00480e911ee 0x100c06181610bcd 0x406440c391ce)) (q (w 0x14940b0c01d0bf2 0x322061c0c314ae 0x17e429084af0a4a 0x27b2064c001003a) (w 0x30c00480c90102 0x17a061c62703aa 0x30c2908a250a4a 0x1402fc001003a)))))) (q (q (q (q (q (w 0x7418340c38006 0xda432640c98002 0x18aa0b4c6450cba 0x4438c41c18996) (w 0x8f6290823c83ab 0x9a2183c7330de9 0xc0e2423d847a 0xda618d8890838b)) (q (w 0x1ee001807b0da5 0xc6402489c50085 0x672021c0690f2e 0x3e00781a500ce) (w 0x12622589f30891 0x2fa034c38d039d 0x1a5c22540bf82ea 0x26644058370833b))) (q (q (w 0x230c3b443198956 0x1274107437186e2 0x6640c6870d06aa 0x83e04087c705ce) (w 0x12040c982170345 0x5c00886808347 0x100e25d8058802f 0x103e0df81e306f1)) (q (w 0xd02213c22f0011 0x19a020c3550082 0xd4a0cbc195032e 0x1292214c20708de) (w 0x13a2216c6bb08e6 0xb6c46644298852 0x10be26e847685b7 0x1eb221bc4dd0be9)))) (q (q (q (w 0x131c028443b858e 0x42608485d6887f 0x18c2206c4cf0819 0x147c17444438a3e) (w 0x111628f881e85d3 0x263222bc4bb0fe9 0x26ea218c43d0862 0x233a065c5c90196)) (q (w 0x209a056c0ad09f6 0x277a1ecc02d07b2 0x10f64b4802d0d6a 0xc1a232c36b06a1) (w 0xc1e24682c905f6 0x2432233c4ed0a51 0x2044426446f89da 0x1654153447189ce))) (q (q (w 0x13e4318417f82fe 0x11ce4358630854f 0x54a220c4130881 0x11d64828151026a) (w 0x22b2240c001123d 0x416144858a4a 0x115e00084568587 0x18c2244c6e10c61)) (q (w 0x13b428942318462 0x125634886308917 0x18c222ec4ed08b9 0x13fc318449789fa) (w 0x8ee276823a8933 0x14da24dc5090c61 0x429c449d8002 0x128e0008532893f))))) (q (q (q (q (w 0x18c2254c0010a69 0x8dc31844ad89f6 0x116e276845a846f 0x1092258c4ed0ea5) (w 0x13b43b544258002 0x130e3e186308973 0x2362268c0010ee1 0x13b412f44d389da)) (q (w 0x1356276890884bf 0x18c226bc7430c61 0x13b43b441b38366 0x136e283863089b3) (w 0x270a277c4ed10dd 0x448d44f189da 0x196000806489e7 0x1792169c4ed05a5))) (q (q (w 0x13b411544f789da 0x13e639386308457 0xc209fc13f0c61 0x4210403189da) (w 0x9f6276827c8843 0xdda15bc001056d 0x13b440f437789da 0x12be27684ae89f7)) (q (w 0xde227ec4ed1449 0x13b40e8437989da 0xe6e1cd863083a3 0x58a09ec13d0c61) (w 0x433c41638002 0xb2e165863089ff 0x5da0b4c00102d1 0x13b41b841778002)))) (q (q (q (w 0xe5e1cb863086e3 0x2c2280c4ed14e9 0x13b420740b189da 0x10b6276842c881f) (w 0x9e2031c4ed00c5 0x4218427989da 0x32e27680ca8003 0x70a218c8810c61)) (q (w 0x43c07141c383b6 0x53c0a5814700e6 0xc17288ba83b7 0xb9433782e885cb) (w 0x74291807d0d02 0x1d7c049835e85d3 0x1d1c45e8325116a 0xb9433783bc89db))) (q (q (w 0xba400d819109da 0x52c00185230efe 0x162172c07d01d6 0x18ec02c42e98c7a) (w 0x46c17286da89db 0xb9617280088a0f 0x148c22d87410c79 0x39c28386c100a2)) (q (w 0x148c337450985ca 0x39c28386c10a17 0xb9400e850900b2 0x1b0428580508a13) (w 0x72428382e501ce 0x19bc02c42e58a12 0xf5417284428a13 0x1b5403b81f085cb))))))) (q (q (q (q (q (q (w 0x7c628382e5083e 0xb9600489130799 0xc03b81cb1155 0x107e4568058879b) (w 0x141e30c84c50c3d 0x158c2b084b512fd 0x142e0868290896b 0x17e2286c9d900b1)) (q (w 0x484099450f898e 0x8a41bb4121826e 0x1ac21543778c0a 0xf1c26a844280d7) (w 0xfce20983f28857 0xbc2288c4c100b1 0x11241c782b10cfe 0x3dc1e5863285e3))) (q (q (w 0x9fa289c43301c6 0x14760f2851584ea 0x197c2fc451f8ac6 0x2122290c20b0426) (w 0xfd402c452986f6 0xcd42a180348a57 0x141a272c66f09ca 0x86c02a8059077e)) (q (w 0x3f4081800d004e 0xa0c00e84af0c4e 0x360c08253030a 0x3430b81bb0eb5) (w 0x361298627029e 0x12e426c82b510bd 0x12dc00682c9004f 0x9a006c14f005a)))) (q (q (q (w 0x139a013c2c9096e 0x15b407183750436 0x12dc0c2848b059a 0x17e402a850c8593) (w 0x794071890513ba 0xeb42b384690ada 0x3401382c90756 0xb400e84af096e)) (q (w 0x14342fc400d829e 0x74257846913ba 0xb2625b821b00aa 0xcce4ec89650665) (w 0x277445180710051 0xccc2fc88d506ce 0x86c02a82c9080a 0x15b407189050c66))) (q (q (w 0x7425784b70302 0x34281814f005a 0x360a7802d004e 0x1362013c2b509b1) (w 0xb3418284eb03ca 0x12dc1f883a307e6 0x61400684b10576 0x614157846e801b)) (q (w 0x15424086248053 0x80c01685f901c6 0xc5c01d846b10ce 0x230c498827f0942) (w 0xad40f281df0e12 0x74257800d09b2 0x3625b8029029e 0x702101c2130701))))) (q (q (q (q (w 0xb3439980590ee6 0x80c312855f0936 0x17e400e800d096e 0x29841028a570426) (w 0x158c20d8181030a 0x56c0068515096e 0x86c28a420381c6 0xb32101c00d0406)) (q (w 0x19bc18542058826 0x814414827710f2 0x741018717089a 0x12dc2b1855f0936) (w 0x3428e800d029e 0xe840058386801b 0x53c33b80fd0202 0xdec19d895701be))) (q (q (w 0x241402a88c906ea 0x79415a84b701c6 0xf640c081850506 0x110a005c14f04a6) (w 0x2e006800b09b2 0x2592006c6f912c9 0x18cc2fc8a571396 0x84c530829d0942)) (q (w 0x11c413a84ad054e 0x10f431484d90abe 0x6040c2801d0f06 0x80e005814f096e) (w 0x1541b38a570019 0x18cc31480e3120a 0xabc0a784b7087a 0x1e0c00e81e5056a)))) (q (q (q (w 0x14aa005c2030016 0x12042fc400d803a 0x38c02a89dd0c4a 0x79415a801d096e) (w 0x77e00583f503be 0x53c4ff86e310f9 0x80c0ef89048407 0x320efc00b056a)) (q (w 0x15423e800d8cde 0x77c071821b05ee 0x14a2102c4b70016 0x201c2d242778906) (w 0x17e213bc4b704ee 0x58c004827f91fe 0x4ce09b81330222 0x13d209bc9850e79))) (q (q (w 0x4dc290862b00d2 0xfa401a855f0a06 0x16d4257841b100e 0x185c1148a910b86) (w 0x81413b815b0b7a 0x12dc0ef84db029e 0x79c23e40698016 0x140c31683770266)) (q (w 0x170c03485671082 0x12bc1298a910c2e 0x56c2de84b709b6 0x2c0ef820504ee) (w 0x2c1018629029e 0xad425b8a048017 0x116c1a1850880d3 0xad425b84db095e)))))) (q (q (q (q (q (w 0x7428b8035066a 0x3dc06541338b4a 0xf241ef83e90c4e 0x1694202841b0266) (w 0x2c25b84db00d2 0x9e0138069856a 0x272c065c01d0615 0x1a43a485f90267)) (q (w 0x107a034c02704ea 0x88c3154137803a 0x1ccc27184790382 0xa7452b4163826e) (w 0x125c228848902c6 0x84c53085f90e82 0x6040c2806905ee 0xad4013855f0596))) (q (q (w 0x6fc0094027896e 0x215c01a40698302 0x23544a284e509ce 0x132426585f90426) (w 0xeec22d862b096e 0x185c084828682c7 0x145c26c8029054a 0xa601384b702c6)) (q (w 0x9c0058a5b018d 0x18a425b84e706ae 0xcac13a819e818f 0x1074014885f09b6) (w 0x7942b1855f0752 0x31e01384b7018e 0x58e22185130c4d 0x70600e809500b1)))) (q (q (q (w 0xa413a8a57018e 0x4ec25b851f0512 0x28dc30b41df8052 0x79e1a284a883cb) (w 0x157c281862b0616 0x1dcc04a8617055e 0x740ef81e50d6a 0x31c25b84c30e2e)) (q (w 0x1140de42038052 0x16409181fb0a9e 0x179c2c6810700ba 0x4d435085890b6a) (w 0x80c3c1826f04da 0x7642eb862b0316 0x1d242fc8405004e 0x79435a8773012a))) (q (q (w 0x4ec0ef84c30e2e 0x2c00e80c70052 0xa409d8633096e 0x1ad43b981c08017) (w 0x158c2af83a90e2e 0x11625b800b054a 0x18cc31581e706fd 0x1c5c35a87730a06)) (q (w 0x136c2b1855f0752 0xa425b800b054a 0x9bc0bf4045808a 0x114120863309fe) (w 0x1ad438b8773012a 0xa426d801d03b2 0xa942b1855f0752 0x58a022c4b70016))))) (q (q (q (q (w 0x139c10d8629080a 0x157c1d4841d0656 0x136c0138563008a 0xa425b800b054a) (w 0x189c1e488228017 0x10c41da897d11a6 0xacc012814f141a 0x1894268862c804f)) (q (w 0x201c00e80270956 0x13a2013c1e102b6 0x4b42c38307011a 0x21e41228707014e) (w 0x156c19081871302 0x1c00284ab096e 0xee405a841912ae 0x201c2e3841b004a))) (q (q (w 0x86c18789828053 0x283c02a84e3130a 0x201c0a785c70052 0x2d420c815b12ae) (w 0x27a013c02703c2 0x28ea014c21b0096 0x9c0148187043a 0x7844038957004a)) (q (w 0x241420c814f02b6 0xb5c1f08310804f 0x2403780110c4a 0x274095804700ae) (w 0x53c508893911fa 0x7840128905004e 0x27644b2404582b6 0x74410887906fe)))) (q (q (q (w 0xdfc516805880ab 0x40c1268a0d12a2 0x2e44c0863300aa 0x8742fc81870566) (w 0x106c00e80450432 0x56c0f080250052 0x3ea022c14f120a 0x15609580470c12)) (q (w 0x4b40708a4b0749 0x61c15980b9048a 0x15447e8091043a 0x53c0f080250052) (w 0x9c166815b12ae 0x15648284190836 0x283407984dd01e1 0x61c50b824512fa))) (q (q (w 0x940148027043a 0x3ea014c14f120a 0x274095804711a2 0x53c02a802911fa) (w 0x56c4ab81e1004a 0x106420d8027059a 0x17ec0284029920a 0x208451a87050432)) (q (w 0xb344ab80450052 0x241420d841902b6 0x86428780508053 0x20842f8838b02b6) (w 0x106420d82cd0e0a 0x222022c029120a 0x11c42c8901011e 0x15604f809d0256)))))))) (q (q (q (q (q (q (w 0x25441bf8a2f00b1 0xacc4be824d141a 0x15410c89490bf2 0x7844ab8025008a) (w 0x9c00e814f02b6 0x106420d8029059a 0x83c0044027920a 0x11649a806a8053)) (q (w 0x188202ac4bf0775 0x46c2694059897e 0x1be03e83fa80d7 0x46446381ff0601) (w 0x226035800910b6 0x222046c89d030d 0x22629281930332 0x15631280550c5d))) (q (q (w 0x72446389bf042e 0x1a0403780090106 0x149403586d10392 0x2f431d406f8112) (w 0x24627e84ec811f 0x29e1558427053d 0x11740c380150121 0x1f436d80a70106)) (q (w 0x246292806b003a 0x13f4155808f00a1 0x23e044820700de 0x10ba05ec0bd09e1) (w 0x91c053855f0032 0x29e22e814d053e 0x29c063c10503a1 0x91c063829e814f)))) (q (q (q (w 0x23c05e80a7050a 0x1bc048820700d6 0x149431380890a2e 0x13840d6848e811f) (w 0x29e20882e708ee 0x534062833d1175 0x23c05388730232 0x11740488209040e)) (q (w 0x1ac28b808900de 0x1ae2fc85250c4e 0x1be31d8015030d 0x22044c1c500cd) (w 0x1932047c9cb0636 0x11340f040918132 0x29e28282e08133 0x82205ec32106a9))) (q (q (w 0x141402840418082 0x3c60b287a4818f 0x111a079c4f30c05 0x105c17841038882) (w 0x58e2aa84468247 0x189a0bfc2a912e5 0x1d84046419383a2 0x2da046c1c90342)) (q (w 0x6041cf40b78726 0x16d40ab85e68303 0x101c16241578b86 0x7cc06441ad8812) (w 0x6f61a187fc8193 0x13a0e8c01d049d 0x7412b404f837a 0x24540d780fc837b))))) (q (q (q (q (w 0x3f605a83dd02e6 0x226a0d7c01d05d1 0x1cc0a241d987da 0xbf41e3414582d6) (w 0x77e1ee86a9070e 0x9c20f2c14f1269 0x76402441e7803a 0x112a024c173078a)) (q (w 0x6b20b9c97b0826 0x127c07b823f05ea 0x6f621281bd093a 0x7da0ecc01d03f1) (w 0x7412d41f7803a 0x7ee00e896483f3 0xeca0bbc01d02ed 0x7403141ff803a))) (q (q (w 0x80e00e851080c7 0x14200ec01d0805 0xe641ce42058c76 0x86e25d87da841f) (w 0x19ba10ec3e50119 0x7c4035406f80de 0x56c1ff81528447 0x9064e58050847f)) (q (w 0xeea123c40d00a1 0x2040d7424d9442 0x116c02784af0a4a 0x93e4d685250102) (w 0x22b412bca5f00a1 0x81c098823c84b7 0x12bc0e083948263 0x4c40c18269135a)))) (q (q (q (w 0x149400280030ae6 0x81e0ca824f0d02 0x26b425781c102cd 0x15cc0988525040e) (w 0x65412786810006 0x17c24241c1800a 0x3bc1dd80050006 0xa4202fc9ad0382)) (q (w 0x522019c0330926 0xcd445688a30d5a 0x1c6548814f00e2 0x175a077c2190c5d) (w 0x57c25f80ef00e2 0xb942cc40719522 0xf419b86c310a2 0x2a4403889a50c4a))) (q (q (w 0xf43124071829e 0x10cc03881e081df 0x3d40f0407181ea 0x1044342800882bf) (w 0x18ac039836f04e6 0x1be419d862f0c5a 0x130428780f5029e 0x1c40af85f90996)) (q (w 0x10cc07a88630866 0x17e4077862c80e3 0x18bc26084bb097e 0x1a1c19b800881df) (w 0x76c004415f8d86 0x81e47f88928383 0x56c0a786f901e2 0x1a1c0e0423d81c6)))))) (q (q (q (q (w 0x56c0a7823d0e6e 0x1b0c07886f88383 0x70406d80d50012 0x53c2e1815b01c6) (w 0x1be20e0c0710866 0x7040a780ef06ce 0x3ba11ec0710b86 0x15c44d4424f829e)) (q (w 0x3540a2810504ea 0x1c42e182730012 0x1cc1a8830d0822 0xdbc3cd82e30c4e) (w 0x1c611e81c1049e 0x1962014c3370051 0x201c25a40d581a2 0x8440ad41458566))) (q (q (w 0x38400f82448383 0x93e3908008847b 0x282137c54d00a1 0x142050c3d3082a) (w 0x38401042718cde 0x1fc126402187c2 0x936291807d0bf2 0x5762da815d0bad)) (q (w 0x3ac0a7824d0295 0xb7c38d40eb8886 0x13402582cd030e 0x6a42938282849b) (w 0x8f4080809f0a32 0x9ce070814f003e 0x53c139844d02b5 0x3ac0a7809901d6)))) (q (q (q (w 0x3ac0a7809884e7 0x226c09580208133 0x2ec1264021889e 0x7c11e810101f6) (w 0x264070802102b6 0x86075814f04e6 0x53c010844d1209 0x1d54302402181d6)) (q (w 0x17e429185270c56 0x27c02b806d0416 0x56c00f804d012e 0x53c1ee8677120a) (w 0x55a010c02101d6 0x784036c151017e 0x1122010c0eb0042 0x56c0a983dd1136))) (q (q (w 0xc0c075814f02ae 0x2fc0a840998042 0x26400f809f83c2 0x3ac036401f81d6) (w 0x226c10786828133 0x3ec00280bb0892 0x53c04c83dd01c2 0x30422440bb803e)) (q (w 0xf7412280fb0176 0x140a7809901c2 0xf442fc4099803e 0x146414181a91182) (w 0x384080823d0a4e 0x56c0f0801f029e 0xfc0eb0132 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5756032731472638705696),(5,16174653495),(6,136904903016654),(7,1035919732711039073),(9,8486322025807343861928),(10,72846304045474638944657577),(11,1058448728514551943),(14,8188207211),(15,118761685311521),(16,118211459735585),(19,1085490670330953761),(20,71032915230462858698678410),(21,1117019163707097185),(22,132506252411040),(24,72846451614927477284282483),(25,302090921225099652417221550106),(26,136905372663886),(29,14027415695),(30,1058459723630903455),(32,8634008580482332409998),(33,936862535705043083),(34,968361891486474385),(36,123708950945945),(39,132506923581646),(40,999534),(41,819738702783381591),(42,16107815027),(44,1080966172600033338),(45,596757829582516449792287637680),(47,1058469619772547207),(48,963870386419859479),(49,15704416366),(50,9150666050926625734753),(51,1035928528602734689),(52,8486344547104082747565),(53,69823362131476081516896302),(54,1013428124262793249),(55,579424250590500499239879409775),(56,8671010133576036130849),(61,8486434621845811880075),(68,579425459257975626493840007265),(69,132506251927705),(70,1058448728514576526),(71,69520872494198690998509615),(72,1053968771675185248),(74,126458938499183),(76,123709487636513),(79,968360791504986145),(80,4564079491784342178976005706940556),(83,12281765935),(85,8302030242499689455758),(86,134702389682331),(88,950359589014364275),(89,517967289300508701),(91,64987621918987124745617555),(94,8634008583782410600586),(95,123709487816849),(97,117661637206151),(99,1499246),(100,131956831371311),(101,1917038),(102,614085967227477745284554842199),(103,9150670554528199868616),(105,123709554942109),(106,4464630033127011967007),(107,9150670557277851328681),(110,1085496716839944380),(113,123155772473377),(117,118208171401249),(119,131952134053999),(120,788217356501590155),(121,102266796097590),(123,53332488683552),(126,68010010214469245141696659),(129,8634116681719548084431),(132,10469466139),(133,123708950962329),(144,544750443661998666759114162314),(145,1013412731234263193),(148,123708548259985),(152,3772981326741708165829318463864974),(153,15705358383),(154,15100747921),(155,15436726394),(157,2039922),(158,8892389113149185663090),(159,74962403881174953736159346),(160,70730646882074903283318943),(161,132503029792784),(162,132504574402717),(169,86871888756769),(170,842258351462817825),(171,86871620321313),(172,74962071605560355104497695),(173,123155906691105),(174,85771570913305),(175,7637740264422146023577),(176,15436464250),(177,1103512215934927056),(179,14765465781),(180,74961887327304886346448928),(184,9150666050921726345264),(185,123709488234656),(187,8188207207),(191,842272646657949843),(192,8671005642625155195053),(198,1040445325121503367),(201,1053959974374236186),(203,824254950284402785),(205,123709554942097),(206,1085491219214500000),(207,9150670557827942711496),(208,1058448728514699406),(209,8892371099300633370793),(211,128104850071694),(214,4317051576938110976052),(215,131956832059514),(216,4665484109743848984188945919827994),(217,9002857887516289294450),(219,129754922918058),(220,1085496717980688559),(221,100065759387671),(222,2454453841690507192843842623889430),(224,8264938578374802260001),(225,4021854109070092787757),(226,8634008573885799587975),(231,1892438),(232,8188125263),(234,114363102060679),(235,128655343706227),(236,495422350444249102),(237,8265073677565986758689),(239,4564074538514724863389201629085830),(240,123155906756641),(241,12550856877),(242,968361341596360737),(243,4464575984431777832985),(244,70730646945142892467445960),(245,8892344074404871397580),(247,131951059410991),(248,118210050777247),(250,1053969871657287846),(251,495422350444281870),(252,30239925518358),(253,67078330368097),(254,97318255845422),(255,1523822),(257,8188207151),(258,131957100494970),(259,52896408282402276133486730),(269,4464630041924447559718),(270,71031734548770148672716938),(272,8188182587),(273,69822365953252905672663086),(277,1117025213840203891),(280,102816485367922),(282,819738703186255959),(283,102816350888050),(284,8634008563437687357575),(285,819754100241612915),(287,1085454381278830623),(288,128658296487983),(289,1053957225193111729),(291,12281921649),(292,53332220182560),(293,6936818038314202529935),(295,5903674260600002846854),(298,1013431426623332551),(299,12483190894),(300,252231818252902422),(301,126457663144051),(302,71032878246906568029356166),(303,9150688572223633391731),(304,56826413324833400894414988),(305,720663362091008134),(306,8670897558983347134623),(309,1085496716370075823),(311,7718420539),(312,128658297176186),(314,1892466),(316,74962256307208068730814579),(317,131957100691578),(318,71031291804385585078034547),(319,720663361822449710),(320,8560329705973458714759),(325,9187564045424532250829),(326,1085494515534741673),(327,544983388365709337),(330,121509860958346),(333,1121528814138654798),(347,544988887400505376),(348,711654513434615946),(350,1058470171138973835),(351,74962293205220159091564751),(352,579425459516324614718828396678),(353,67075511279647),(357,117110606110834),(360,4464621025927757422624),(361,74962293205220706565341299),(363,65289410557456870878118033),(364,1022380343170654263),(365,1085494517682487497),(366,36876333067288806208782358),(368,8188125231),(373,132506923434153),(374,698125016411553834),(379,132506923270320),(380,1085496718316134569),(383,87421241901089),(387,74962293200720958181728424),(388,8634112177563386011744),(393,117655462412310),(394,1085468127255675049),(396,8892389110400675070096),(398,8892389116998886039767),(401,8855364992571939094570),(402,1062978719843836079),(404,130307833028746),(407,1058467422225785007),(408,103366643605651),(411,932341340871843987),(412,36876333112330300040675354),(413,123155772538913),(415,8670902060383414247575),(416,1053956125546889354),(422,1013424278790725789),(423,936862532618076299),(428,569514986734587899313637974042),(429,614087780320789020779668578352),(431,8744698040578771058832),(432,132506252337312),(433,16108011631),(436,1062978718568669323),(440,74962293205210810155139187),(441,123709286916241),(444,842273197487636595),(447,1917051),(449,123709018071197),(450,87421711753363),(452,1080943080708104230),(455,123709622419609),(456,8670987641421523443881),(458,120958292951208),(459,71031291772857637833588850),(461,842269348122902642),(467,927803652155605024),(471,927828394523099279),(472,1013424829015400495),(474,64986551913254707258335368),(475,48384350765078),(476,64987289796530653948436616),(477,942190),(478,1761390),(479,522480784532529207),(480,391843957598208031),(481,136904298930380),(482,1013428677307007133),(486,8671005642625087955083),(490,1761403),(492,132506252402848),(493,932341341542989970),(501,1085491219147350155),(503,1085495068377948360),(504,14832836817),(506,2039931),(508,98967926202513),(510,67076383981594),(511,8892344039765488967711),(512,544988887064903712),(518,12281847919),(519,102816082665587),(528,436896997979717657),(529,132506923212893),(530,436897547735531551),(532,72845455409661261185933454),(533,8154433776309922652310),(534,581894387828566615445524963443),(539,72846525437937515333279914),(540,9150670557278186627245),(541,1117025214175772877),(543,8188157999),(544,8634116681719883628751),(545,1761394),(546,7932942224892393373842),(554,20106885903320517882488529357302497318),(555,7584178235),(557,15436898419),(558,15705333875),(562,1085491219147604110),(563,1117019165787865203),(566,8892380109248801398926),(569,842266599142613106),(570,10604478497),(581,1117027411990839411),(583,1117024664621293736),(586,842271545871089778),(587,134705409581170),(588,15235178610),(591,66527433523256),(593,66528238960728),(599,1007731),(602,1085488469898657973),(609,129757473316978),(617,6899902034917157068915),(618,121510196109427),(619,9003029042994028437618),(620,1117025211356913779),(631,74962256307208068395270259),(633,901179),(635,837756400364838942),(636,842273747041992818),(637,6899902032168378056819),(638,15704481907),(640,1103484175300837491),(642,1499259),(645,549471593488007199),(662,36876702128283715625492562),(676,71031291808897980798419078),(677,8892389113697934983342),(699,995414828620832910),(715,7895931630506990116944),(716,15705358447),(719,129207784562893),(721,1085491220019667089),(725,396364600662482975),(732,8670983143871089336523),(733,109407313256470),(734,102815075917981),(744,1117015867252736089),(762,8597218666330316988586),(766,131956831797359),(767,9150621011627119288416),(771,927841586246377526),(777,1085491219751624904),(798,131956832059503),(813,71032730677460326759514268),(823,128658297176175),(825,9150621011629736509529),(826,131953677680751),(827,119311441690777),(831,120960306487484),(832,1058448728514674830),(835,932333094467477639),(838,131957100691567),(842,14765433011),(846,132506923630800),(847,132506923581642),(850,1013428124329910414),(851,932341340871843994),(855,123709555335328),(858,15101305032),(863,7896026205551691227270),(864,932341340804694166),(866,932347937941610635),(869,455612715245090992391564951686),(878,102815008776326),(879,1062978718233223343),(883,549502382632525850),(885,1013426477813989488),(888,15704998011),(890,74962293200719307437891782),(896,9150670557827942449320),(901,102816485359770),(902,1040445877024571527),(903,968388282986643591),(904,968361341596418201),(905,1058442130840871051),(907,132506252378321),(910,118208171532426),(913,8633918497494601515146),(921,132505379938511),(925,129207784136843),(927,129207784038539),(928,132506923581610),(931,1058448728581857422),(932,1117025214175502509),(935,2040035),(938,463901001410535438),(940,7933045819780329840787),(943,130303873360014),(945,96218677321870),(946,932332544376094855),(951,1085481323139809415),(953,1085497268072218825),(955,129207784300717),(957,1085491220020134095),(959,1859799),(964,936862535503962271),(967,1085496717980688523),(969,134702725243050),(971,114363102093451),(972,968387730009702535),(973,936862535235395729),(974,788217356233130129),(989,517970587902730319),(1000,549492487027834906),(1001,1053956675907190982),(1003,896304297448423559),(1006,101716571013289),(1008,136351656902713),(1014,100615985488010),(1016,134155184070813),(1017,792729753094414482),(1022,132506923532469),(1028,8892393620046274076817),(1031,132506990485703),(1051,134156593627341),(1052,1085496717980852429),(1053,129207381745837),(1059,1085496718383653076),(1067,134156258058449),(1073,123155504037921),(1075,132506923507916),(1080,544997684567400496),(1081,842269349062525062),(1083,15705161839),(1094,87421443252359),(1095,842273747646120104),(1098,1058448728716075162),(1102,102816485294234),(1103,549492486356312090),(1105,1040428282691068039),(1107,1058449279075868826),(1108,119311374639250),(1109,8486322025257252274310),(1110,15436726383),(1112,124807925784691),(1113,1085463728604979342),(1114,936862535235526815),(1117,8634008580482332352650),(1118,8670987641421523443850),(1119,1013430876330262673),(1122,1040428282691272873),(1123,103366643761299),(1134,968376734960574611),(1137,7490224873471770607772),(1142,1049465171377447046),(1144,720663362090942603),(1145,716156463526002822),(1146,129207784546474),(1147,932345738918355079),(1148,396364601467789343),(1153,846779546095444138),(1154,123155906789409),(1155,8264857502583775559738),(1162,65289927079803932852248712),(1164,4482848325663525781442146834940040),(1168,69520872336584250657857686),(1169,117655865139289),(1172,8892389113697733558444),(1181,846779545893945483),(1183,1013428127618302105),(1185,132503232192687),(1191,1085491220020134100),(1192,134156593750204),(1199,1058449279075877039),(1203,1085481323139948679),(1204,1085491218744606873),(1207,1053956125748215946),(1208,941344690761965702),(1213,1013428127618662560),(1219,63227824889878),(1225,102265051635847),(1228,132506923434160),(1230,1117021364273741935),(1232,579425459516324627911827079302),(1238,1499250),(1242,6789226075725204021383),(1243,15704973435),(1244,8671005660219421343883),(1247,12685107368),(1248,62871780292669494613074056),(1252,846779546028318867),(1253,128658296397871),(1271,129206509478058),(1278,684613671532027926),(1283,1085495068646301872),(1284,123709555277984),(1285,129206173704365),(1292,932341891634348167),(1294,932341341542989959),(1296,126457662529583),(1299,517962341498150943),(1301,1085484071852146845),(1310,113259361722383),(1313,86871888846983),(1317,102814874558598),(1319,103915392925853),(1323,1523835),(1325,10469777501),(1327,12483256435),(1333,102266796204086),(1335,128655142281263),(1342,842273747645841542),(1343,1035951073422860384),(1349,1080990369439408224),(1355,842260551761551505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7c33b832d10ad 0x3ac010809903c2 0x94424584428177 0x7c1eb83e30176) (w 0x2ee075809903c2 0x19fa060c5230c55 0x8433b83f10176 0x3ac04c81e1003e)) (q (w 0x8606f82fe803f 0x1cc31284cd0441 0x1e742fc86170042 0x8619d80df01c6) (w 0x98a022c14f008a 0x2204cc01f029e 0x26205dc01f03ca 0x84022886301be))) (q (q (w 0x1160ae85c28043 0x53c226809987ba 0x7c00440e18706 0xbc05080d281d7) (w 0x2ec08888f10e22 0xd240ef402f829e 0x47c05780a3078e 0x37c3528147006e)) (q (w 0x3840178099008a 0xbe010801f029e 0x5ca022c14f0899 0xf4c1b94099829e) (w 0xbc01080990336 0x245407e89708043 0xf7400f814f01b2 0x189426480c0805f)))) (q (q (q (w 0x5dc3174099877a 0xdbc29180a18c56 0x2ee04c802102b6 0xdb40ab804902a5) (w 0x12601080990176 0x53c0ab893f02b5 0x11602480448133 0x123205dc0750bf1)) (q (w 0x86403a84e9034e 0x12f4265862f0bf2 0x18ac024809900a2 0xee400440c18042) (w 0x30416380251382 0x7c0a78045120a 0x9601080490132 0x8c0e08a4f0241))) (q (q (w 0x1d404b809b0aee 0x1340a7804302c2 0x2641f083d7059a 0x941ee89050092) (w 0x8404c809f0042 0x8628c81370092 0x17e2012c3f90bf1 0x148c01040438432)) (q (w 0xaa4096402187aa 0x45c49d40458172 0x12c15682610012 0x784010801f029e) (w 0x82024c15b120a 0x241408b82b10542 0x13f421f404b8042 0x7342fc80978c5a))))) (q (q (q (q (w 0x110c010804b038e 0xed40d489188097 0x11409781870046 0x2408a80d9016a) (w 0x8400f814f0096 0x1240ad890503c2 0x61c11780b6808b 0x2d416b8023059a)) (q (w 0x19dc1dc811501b2 0x114023804d0012 0x784482815b0092 0x8e010801f029e) (w 0xf740a781291411 0xbc22640458046 0xf7402281530012 0x1b4011801f029e))) (q (q (w 0x3d4036401f8046 0x2fc011402f8046 0x71c191404588ea 0x149c27d4047836a) (w 0xffc00380470886 0x1140a981170bce 0xf14010801f0046 0x170c1ee804502a6)) (q (w 0x1e011814f005e 0x1c0a788dd01d5 0x3b4222401f8042 0x46c0a481470072) (w 0x8400388dd003e 0x29ac1104007829e 0x10d42dd8352803f 0x148c4e5402186ae)))) (q (q (q (w 0xbe10985f88047 0x17e2022c1bf0bf1 0x5642f340478342 0x2342fc40498c52) (w 0xf2c21180f68097 0x189c0688312809b 0x23608a817e80db 0x14204cc6070c19)) (q (w 0x5dc2f9409b89ee 0x244028409f8bde 0x1a610980688123 0x1832059c0b30c4d) (w 0x60205ac611097a 0x5ec36540b78422 0x97c0c1821e8173 0x136417b89511012))) (q (q (w 0xeec13a40bf8956 0x2c21181868183 0x18a443b833905f2 0x17e42b883350c0a) (w 0x149430b810d099a 0x34416e40d38182 0xe3408685250c0a 0x34c00386270c2e)) (q (w 0xb2069c0c10ae2 0x61c43387fd0062 0x181417c800b0456 0x17e426283350c5a) (w 0x34c29280c1099a 0x1b2018c62504ea 0x181431486330796 0x219c309406d8a46)))))) (q (q (q (q (q (w 0x1b41b5822b0ee6 0xc425585230c4e 0x8a4019406d8a4a 0xe3408686150cc6) (w 0x181406a86288067 0x289c30240338066 0xcc1b581030792 0x1b430b85230c4e)) (q (w 0xeec25785250062 0xce20086288063 0x73a018c03104e9 0x1034279406d8796) (w 0x14bc1df40c18c2e 0x148c3138a270782 0x185c06086050452 0x9d401886330c5e))) (q (q (w 0x30620b88be8063 0x18ba069c6f100a1 0x9a200ec62d003a 0x13f413840d582ce) (w 0x37e22d804e81b3 0x12bc3a081b50a15 0x352070c22908b6 0x31420281310d2a)) (q (w 0xf2c1c689870fa2 0x149c00280810c4e 0x3560868067032e 0x18a075c4fd03f5) (w 0x2242fc40638d1a 0x3b604a877a8113 0x18a207ac38f01fd 0x38430280d501da)))) (q (q (q (w 0x167c169843910ce 0x116c12b88ad0b32 0x297c31986170062 0x3560188a5f0142) (w 0x110a06bc0d70279 0xca42b140e181aa 0x1a7417d819e81db 0x7142fc40fb8956)) (q (w 0x254261894e81fb 0x211c18280ce81ff 0x12ac26180ff0e2e 0xadc0d684a2819f) (w 0x109413682f308c2 0xf2c06881bd0b56 0x26b430280e10c4e 0x18ac31980d503fe))) (q (q (w 0x33c27940e18062 0x185c06a80e10c52 0xc452b80a10062 0x3542cc84f281ab) (w 0x18a206ac0310c2e 0x22cc0ce809d001e 0xdbc2fc80750432 0xd8c45684cb047e)) (q (w 0x53c319862b03fe 0x3e09c803101aa 0x1d0449481dd05ed 0x16430c409d8a96) (w 0xdbc03a842880b3 0x356170860c80eb 0x1dea05ac0b500a1 0x22070c09510ce))))) (q (q (q (q (w 0x19ca07fc337079a 0x1e242fc41018a46 0x40608085d08207 0x17cc2f784bd0135) (w 0x4361e7849e8137 0x17e2088c18f0bf1 0x7242fc41178396 0x4860ca85f8823f)) (q (w 0x17e2040c0810bf1 0x6442fc41298332 0x1f603e85f88257 0x17e2043c1f3010d) (w 0x85c2fc412d8402 0x4de0f981d2825f 0x17e209cc1f3043d 0x71c2fc413d8412))) (q (q (w 0x5660f985fc82a3 0x17e203bc0770bf1 0x8542fc40838106 0x5863af85f882bb) (w 0x17e20b9c7130bf1 0x1b7c2fc41778ec6 0x60623685f882ff 0x17e20c7c8ab0bf1)) (q (w 0x134c2fc41919176 0x65e46285f8832b 0x17e20ccc7490bf1 0x1fcc2fc419b9206) (w 0x6863ee85f8833f 0x17e20d3c8bd0bf1 0x1a042fc41a98366 0x6ce36085f8835b)))) (q (q (q (w 0x17e20dec9b50bf1 0xb042fc41bf916a 0x7164e485f88383 0xb4a0e3ca1d0bf1) (w 0xc542fc41c983e6 0x2760f9809c8397 0x17e20e6c5490bf1 0x7cc39141cf865e)) (q (w 0x77645185f883a7 0x17e20efc5f50bf1 0x196c2fc41e184ca 0x7ee45385f883cb) (w 0x17e2100c8950bf1 0x1a9c2fc42098eee 0x84619285f8841f 0x17e20dcc1b90bf1))) (q (q (w 0xaf42fc4015802a 0x8564af85f88427 0x17e2009c0130bf1 0xa342fc421784d6) (w 0x6360c685f88433 0x17e210fc7470bf1 0xe442fc4221867e 0x8fe1ed85f8847b)) (q (w 0x17e201ec03d0bf1 0x8742fc42459286 0x9360f98318843b 0x17e20d1c1a30bf1) (w 0x7cc1b8425186d2 0x5060a085f884af 0x17e212fc3970bf1 0x28642fc407b80f6))))))) (q (q (q (q (q (q (w 0x5e00b85f884c3 0x17e2131c40f0bf1 0x10b42fc4265886e 0x9b61cd85f884d7) (w 0x17e2139c8730bf1 0x1bc2fc40f181e2 0x1a603485f880df 0x17e213bc3cd0bf1)) (q (w 0x88c2fc41f183e2 0x97612e85f88447 0x17e2141c1f30ce9 0x4c42fc4207840e) (w 0x17e02f85f88263 0x17e2014c0290bf1 0xbe42fc415f82be 0x1d603a85f8850b))) (q (q (w 0x17e205fc1f3017d 0x3fc2fc40418082 0x2de05b85f881ff 0x26e20f9c0070c4d) (w 0x3c2f3407980f2 0xa3625780a0850f 0x6ca0afc16502bd 0x185c38e822905da)) (q (w 0x1d040da8467095e 0x116c0e4825304ee 0x72612d8287051a 0x6fa114c36303fd) (w 0xd5c019425b81f6 0x8a4221862704b6 0x2662019c1c9050e 0x9241ab835d0286)))) (q (q (q (w 0xcc31486250796 0x72411484430c4e 0xf60a7803c8067 0x18ac3128a5703a1) (w 0x18cc1438033007a 0x18ac26581fe8067 0x3ec1a940338066 0x3ee1b78073007b)) (q (w 0x37c0a1c36b04b5 0xcc0288363019e 0xdac12640cf850e 0x2540ac8a210b46) (w 0xa1c01980cf00a2 0x9fc47982068067 0xce52b8032812b 0xcc067c3f50141))) (q (q (w 0xcd42cf829a81bf 0x4ec01980df08b6 0x10c03a41c98066 0x116c0e4804e80eb) (w 0xce019813b01be 0x170c0dd80210841 0xf2c07b8a5b02be 0x20c12986330c52)) (q (w 0xcc01886270bce 0x252010c0330a46 0xca04ac0f102ca 0xb4431240df8a46) (w 0x189c31986290c5e 0x179a010c0df0042 0x8d2018c0330062 0x18cc13780ef02da))))) (q (q (q (q (w 0xc430b82530c4e 0x5ca010c0df0042 0xa401f811704d6 0x1641dd4029841e) (w 0x840a780310052 0xc4077826f0066 0x189a010c021029e 0xa142918187009a)) (q (w 0x18cc31480330016 0x1c402840298042 0xa430b854d0c52 0x8d2014c0310066) (w 0x189c016816d04a6 0xcc115852310ce 0x18cc01080310052 0xa6101862e8043))) (q (q (w 0xc630b80210a9a 0x272026c4c10775 0x148c313861705b2 0x8601980310042) (w 0x95a018c36f0f35 0x1661b5836102de 0x145c019802104e9 0x5d406040218066)) (q (w 0x840eb801c8067 0x18bc25d862c80e3 0x1bc4010827a813b 0x1c603882750042) (w 0x175a060c02101a5 0x25604a85230166 0x25429180530c4d 0x94c060859900da)))) (q (q (q (w 0x3c2f386330c2e 0x142029c6290042 0x25613a806d8b32 0x14e01086f100a6) (w 0x42c08483d90325 0xa3a059c08b02da 0xdac0df8627059e 0x3042cc88770a46)) (q (w 0x1c401080b30b86 0x3c2f386330c2e 0xf9c375405380a6 0x133c0b6802d12d2) (w 0x1bc40298094805b 0x18b4378843f0042 0x842cc40538042 0x145c02940218182))) (q (q (w 0xfbc41b40218042 0x10c0ce4053858e 0x22c0a9407186fa 0x256007809a8117) (w 0x4840de81670261 0x43c2b080090a02 0x20c0a58125024e 0x264c015409b8366)) (q (w 0x264c0d840b38c52 0x82429386270136 0x1414041845b0426 0x181411081b3020a) (w 0x2d204ac0950042 0x2242f640b58042 0x3c01085e30bee 0x182c07586148113)))))) (q (q (q (q (q (w 0x30604a868d0042 0x118c0c482cf0081 0xc2432785ff0436 0x194328864d0caa) (w 0x22404180c101fa 0x1812020c0950d1a 0x104032c021135a 0x22601086048083)) (q (w 0x10602080958a4a 0x146c02083f50169 0x10602085170082 0x224282800f013d) (w 0xd6204fc0890a36 0x104041805f0a0a 0x22411081b3020a 0x10604489ad013e))) (q (q (w 0x180c30884570c1d 0x9ea04fc0210082 0x10604f85050082 0x10204fc9a10681) (w 0x146c1434041812a 0x26c05940b58112 0x12ac0a181b304a2 0x66405a80890442)) (q (w 0xac048409b8082 0x2ce07e80918a0a 0xfac1a782670279 0xdac232843b0642) (w 0x224020809b0166 0x22428d80b50106 0x10604a8089135a 0x1040ac802101e5)))) (q (q (q (w 0x26c28280c88137 0x29c2f7409b8082 0x3c02080210bc6 0x10401080d4801f) (w 0x29c0108a6a814f 0x26b2059c0c7014f 0x1974033864d00b2 0x26c02080b30996)) (q (w 0x2ca05ac00f014e 0x2d602080b51396 0x259c1b5834d1325 0x149c1ab81688183) (w 0x30402080b30996 0x2d405380e90eca 0x1fc01e809b001e 0x90404d800f016a))) (q (q (w 0xf605385050082 0x23dc00480e503b5 0x3c03c8361029e 0x1814003814f0136) (w 0x1041208021007a 0x25401086050a0a 0x10428b80d4801f 0x146c007802107ea)) (q (w 0xa2c14d400f801e 0x297c123403d866a 0x194010862f0c0a 0x19631e83ba8083) (w 0x1e600780210131 0x3c22d804f0cdd 0xeec04485250082 0x180c03c801e801f))))) (q (q (q (q (w 0x3c4d6401f8042 0xa24007c095003e 0x86116800e803f 0x3a020c22f001d) (w 0xaac007404f8462 0x226154800e80f3 0x3a04ac11f001d 0x46c0074099892a)) (q (w 0x29e14c800e8137 0x3a059c113001d 0x45400740b58232 0x34e14e800e8183) (w 0x3a06ac2a1001d 0xa8c00740df8562 0x116022800e81cb 0x3a075c151001d))) (q (q (w 0x8cc00740ef846e 0x3ce149800e81e3 0x3a07ec2af001d 0x1e4c0074109852e) (w 0x44e41d800e821f 0x3a08ac6dd001d 0x11cc007411782fe 0x46e463800e8233)) (q (w 0x241a08fc195001d 0x66c007401f803e 0x4c60d3800e824b 0x3a0a1c1a9001d) (w 0x223c0074151835a 0x566198800e82a7 0x3a0afc8e3001d 0x71400741698e16)))) (q (q (q (w 0x5ce525800e82db 0x3a0bac1cd001d 0x554007417f952e 0x6560e7800e82ab) (w 0x3a0ccc1d3001d 0x13e4007419b83c2 0x69e0f2800e833b 0x3a0d4c1fb001d)) (q (w 0x6dc00741ad8402 0x6de108800e8363 0x3a0dcc1b9001d 0x85c00741bb842a) (w 0x11e023800e837b 0x3a0e2c27d001d 0x87c00741c9937e 0x73e27d800e839b))) (q (q (w 0x3a0e8c379001d 0x8f400741d383c6 0x76e125800e83af 0x3a0f0c21d001d) (w 0x97c00741e38fe2 0x1ee03d800e83cb 0x3a00bc017001d 0x227400741fb84c6)) (q (w 0x8062de800e83ff 0x3a101c26d001d 0x1a4007420784e6 0x7c60f8800e80d3) (w 0x3a104c223001d 0x1ac007420f8d8a 0x84653e800e80d7 0x3a091c123001d)))))))) (q (q (q (q (q (q (q (w 0x974007408d811a 0x12e025800e842b 0x61a007c78f001d 0x149c061421782ee) (w 0x87613c82688437 0x61a10fc9b704f5 0x86c0484221825e 0x88e4db80508123)) (q (w 0x2c423387590091 0x12940ff81cf0696 0x25447a804b035a 0x8e413040b188b6) (w 0x2c403142298102 0x9ea058c4af035e 0x8be04a822d86fe 0x8fc07e812b030d))) (q (q (w 0x4640ff80d50012 0x2c403d822f0233 0xdfc24c81d68257 0x394095863d00a2) (w 0x35407e81ff030e 0x8e2058c0b1045e 0x46c04c823f0102 0x110c491412b81a6)) (q (w 0x3f410b80bb0002 0x606980df00f2 0x82c1a9835702e1 0x8fc0cf80810036) (w 0x1ec00080ef0132 0x13c10b40018c66 0x8bc000862e8037 0x2c405084af0ae2)))) (q (q (q (w 0x7cc51385e68003 0x18cc0f983cb0c0a 0x2dc00d80d28133 0x24140ad80df0176) (w 0x22401282288037 0x4ac482815b02aa 0x8bc00080990036 0x4c2000c0b100f6)) (q (w 0x4032401b8e76 0x19600081ae804b 0x22606f8a5b074d 0x159401f8195063d) (w 0x125c1ad84a7022e 0x2240dd80d30416 0x194317801b012a 0x32c01280010162))) (q (q (w 0x179a012c0010c7a 0x18941e582d50b56 0x18140f986330c56 0x63148001004a) (w 0x9600d811f0261 0xbaa000c0cf0001 0x6c40c382170076 0x1a404a84ab037a)) (q (w 0x92000c001007f 0x4036402588b6 0x2043b78a2a80cb 0x1b606f82030596) (w 0x6000837f00c9 0xaa032c21b0055 0x22603281310006 0x116c0dc8a8b0775))))) (q (q (q (q (w 0x26b4000845b0112 0x404880898002 0x404489b704e2 0x5b2000c0010a36) (w 0x119a044c18701fa 0x266000809183e2 0x1ec0c887d7013d 0x12a050c1f10106)) (q (w 0x2c613b81e500fa 0x248431981f10b2d 0x63c00b8177038e 0x7840df8357012a) (w 0x18a400082770106 0x282c14a8564816f 0x13c24b81870966 0x1f402381c901a6))) (q (q (w 0x2dc00d8009019f 0x9dc05880b5033e 0x26604c8001012a 0x7c408181e901d9) (w 0x25bc121808312de 0x7c4041809f0452 0x6cc076c109016f 0x7c4041809f0032)) (q (w 0x26403d81410322 0xdfc04c82710002 0x55400f40998132 0x28400b80fe81df) (w 0x6ca00bc0830296 0x194321801f019a 0x7e0f8821b135a 0xac074807d0299)))) (q (q (q (w 0x26b40a880d880cb 0x2d4004807d0242 0x19600f80650136 0x6b403e80770421) (w 0x14b423140778096 0x26b4229838d0f76 0x193416a89b70c9e 0x29fc31b819b0c86)) (q (w 0x7c400f80650caa 0x27a00fc0990002 0x6cc02581910032 0x1960f8808300f6) (w 0x26603280250161 0x400f8065001a 0x12840b0835e801b 0x734023809508b6))) (q (q (w 0x7340df80930276 0x24e00b808303c2 0x424000809b016d 0x26c00f80930282) (w 0x4ea000c001001a 0x9c4000801f004a 0x146c00f83f50002 0x19bc0654001803e)) (q (w 0x111c2dc8466801b 0x77c503401f8ab6 0x6dc01d801e8127 0x9402581a9094a) (w 0x9ec050c45b012a 0x13ba05bc4af0002 0x9543e940cd81e6 0x3661b5822b03d6)))))) (q (q (q (q (q (w 0x40508467016e 0x405084af04e2 0x2de02781688143 0x16e503848700b5) (w 0x16c33780950195 0x25405b8187025e 0x41178443008a 0x1cfc08c405b8142)) (q (w 0x3f40c3849903ae 0x12c06a80e503fe 0x46205bc0a100b6 0x2dc11640d580f6) (w 0x75c03780ca816f 0x91400984430932 0x39406a80b700d2 0x4e050805b03fe))) (q (q (w 0x1c3a02dc09500c5 0x364233406f8102 0x254000805b0143 0x16e04a84fd04e2) (w 0x73452180330449 0x69a019c21502ee 0xec00f8447082e 0x7ec23385b90066)) (q (w 0x7e22d81b7094a 0x49c1a582b9078d 0xc7415f818f09aa 0x994233897b00de) (w 0x23d40db801f06d6 0x1ec22d8001094a 0x18c0508000803f 0x7e02d8013003e)))) (q (q (q (w 0x12bc00f802504e1 0x6ac0d2812c803f 0x170c3f0810c8077 0x18ac23d803b01ea) (w 0x47415c81a10146 0x1e406f80fd030e 0x27bc319807b0026 0x42218627012a)) (q (w 0x105c0f1405b803e 0x46c069811d015a 0x4317805b00c7 0xfc04a807b0026) (w 0x203a02dc22d007f 0xe3c177814302c6 0x10ec0bc8a43023a 0x110c1b5836100da))) (q (q (w 0x1d41b586f50002 0x4c000810900b6 0x1b601f807b003e 0x135c05788a90ef5) (w 0x884027810f027e 0x16c03480930886 0x401f845900da 0x181201fc01f0026)) (q (w 0x179c03087e104b2 0x4d40ae812d0312 0x290c0238037010a 0x126406980df0392) (w 0x25400f80010886 0x3401f80130036 0x22c0ab4013807e 0x111a00fc14f00e2))))) (q (q (q (q (w 0x6a401fc3470ab6 0xfc031404f8096 0xf0c259804f0066 0x23d40db80250636) (w 0x40098095094a 0x96257827b08b6 0xf0c2a0853d00a5 0xd419a82708067)) (q (w 0x400981b90066 0x4ec01284af08b6 0x9604880138026 0x2ac1b581130449) (w 0x78402381cd037e 0x502019c16f0106 0x5c032803301da 0xd6009800100f6))) (q (q (w 0x2d400480cf033d 0x25413b80b10262 0x3401a80250026 0xd4138400d806a) (w 0xd604c8012804b 0xd400d8033002d 0x3400982770e9e 0xfd401240138002)) (q (w 0x9a2006c00d0026 0xae40c381110342 0x25406980df00f2 0x8440ba80d303da) (w 0x26b422d81b70426 0x254006800100be 0x84422d873e8027 0x17c02581ad033a)))) (q (q (q (w 0x5e04a800d0002 0x3400d845b1359 0x32009c0170026 0x4c34680178446) (w 0x96293800c8037 0x27c47681fd09d1 0x3410d80eb004a 0x96000836b0dea)) (q (w 0x13a4017815301c9 0x3401281cb060e 0x32017c00106d6 0x6c01780338a36) (w 0x19bc00b40358026 0x2200bc013006a 0x9413840358242 0x3400989b70036))) (q (q (w 0x9603c81868027 0x4c0e581d301a6 0x67a01fc00d0036 0xfc01080f1048a) (w 0x5c00680130036 0x1dc10f40138066 0x26b200bc013001a 0x29c08487ed043a)) (q (w 0x2d401a8095008a 0x3400980170136 0x26c02f80088037 0x86c0e04021816a) (w 0x4f2019c09b03e2 0xd400d811500fa 0x3400b809b016a 0xbc13840178026))))))) (q (q (q (q (q (q (w 0x3403b89b7002e 0xcc13840178026 0x26b400b8021095e 0x146c009800d0002) (w 0x6b40654001801a 0x7d2006c1ad013a 0x2043868183091e 0x81c11d812905ce)) (q (w 0x332009c0950002 0x340098041012a 0x25427e8205008a 0x122009c00104ea) (w 0xc4a00bc17b01f2 0x5e403086af0792 0x148c4f7801701ea 0x68401d815d075e))) (q (q (w 0x406f8089032e 0x2940ff81a90096 0x3400981cf0152 0x4e27e801c801b) (w 0x7fc0c3400d801a 0x3413a401b83a2 0x6041a9400d8002 0x4a4173808108ee)) (q (w 0x68c0b481868043 0x3404a845d0002 0x841038041008a 0x3400081a3030e) (w 0xbe04a845d008a 0x5a42918015030d 0x26740284033808a 0x11740178032806b)))) (q (q (q (w 0xce000800d012a 0x64a01fc47f0501 0x17b2023c5d7020e 0x51401a8047056e) (w 0x81c094803f0d6a 0x61c1ca8041080a 0x42918627002a 0x13f422e8045001a)) (q (w 0xbe019802f012a 0x54103808d030d 0x56c021807503ba 0xbc003801f120a) (w 0x404a804508ba 0x86400d4007801a 0x9d40038001001a 0xdfc00e40078002))) (q (q (w 0x10140b3400d812a 0x40405c838d07fa 0x227a00ac0d10626 0x1754305801b871a) (w 0x56313845f002a 0xc8422082db0969 0x17b200ec22b06d6 0x7400a85d30036)) (q (w 0xdfc08480eb020a 0x1140d1818700ea 0x30429186270d7e 0x117401082070146) (w 0x1c000800d012a 0x148c0828192801b 0x254000800d002b 0x360008275000e))))) (q (q (q (q (w 0xec00480a3002d 0x61c01b80bb0342 0x7440b98079042e 0x40c680070d7e) (w 0x22c41aa4017801a 0x46c0ed815f047e 0x1844fe401b834e 0x28c313801701ea)) (q (w 0xec00482b90a46 0x85c0c380370342 0x18cc0e889ef00f2 0x40c681730036) (w 0x4c02a800d000e 0x12ac0d881868027 0x34009821903a2 0x9409240178002))) (q (q (w 0x137c3cb80088037 0x88403c81b10236 0x63410c81d10036 0x3400980070002) (w 0x400a8006801b 0x413a800d002e 0x428b80010a4a 0x1141048274800f)) (q (w 0x1aa006c0070002 0x1c00681f103a2 0x149400082750002 0x1e17080018002) (w 0x12bc00082e10c55 0x75404781f6801b 0xd4c215805702b2 0xb343998467101e)))) (q (q (q (w 0xea4105829b10ce 0x157c17b8327052a 0x1a7c0da81090ac6 0x43a084ab001e) (w 0x25c000400f88b6 0x416186248027 0x3200ac5e7095e 0x145c00640178a46)) (q (w 0x4026862e801b 0xdac09a82568037 0xf3c1e585c30c52 0xedc00ec6330002) (w 0x54009801b071a 0x5c31380d1001a 0x1494006c6050bce 0x7e293800c802f))) (q (q (w 0xeea010c51b0019 0x31c0064025899a 0xbc141800c805f 0x38432640338002) (w 0x116c32e883900ce 0xbc2658021002e 0x7c06180330002 0xbc5378015001a)) (q (w 0x1892006c00d0002 0x2fa00ac001004a 0x44043401781be 0x4da00fc149028e) (w 0x6640e7823b030a 0x340e280088043 0x1a7c1a38256804b 0x39c3bf80fb029a)))))) (q (q (q (q (q (w 0x37c06e402f8a46 0xb9c1b280bc8067 0x146401740358e1a 0x400d800d004a) (w 0xeec0008023002a 0x296c00e80f68047 0x7600a801b0c52 0x145c3138001002e)) (q (w 0xf423340178036 0x8c00a801b002e 0x41dd84c70c5a 0x1494015864c802f) (w 0x41dd84cb0a36 0xcc0104017802e 0x640ea803102fa 0x1e64061814901b6))) (q (q (w 0x144b3807f0eca 0x6c00680170006 0x32001c0150002 0x2cc00e4005822a) (w 0xc29186270a2e 0x149c0074017801a 0x3c3738644801f 0x5c32685dd0816)) (q (w 0x133400180b3020a 0xeec2b880010996 0x272a007c01b001a 0x1403f800f006a) (w 0xeec00a80030136 0xe00d800d0002 0x38c43183850011 0x51c0a4801100e6)))) (q (q (q (w 0x3ba002c14f041e 0x2cc071833b111a 0x340018015000a 0x146401e80c88007) (w 0x5425780010a2e 0x2402c80288013 0x5400184af0002 0x4ec001c013001a)) (q (w 0x3600189ac8013 0x9d2007c0030885 0x28f43aa40118006 0x79c319401383de) (w 0x242e186050c56 0x26b4000800f0c4e 0x200ac0110006 0x89c0fc40178266))) (q (q (w 0x23e41fb82b68033 0x3c31383cb000e 0x181431486330c56 0x342f380090022) (w 0x35c09c8700800f 0x4d400180010956 0xe240058011002a 0x2400a8625026a)) (q (w 0xc13a862b0316 0x2e0008605000e 0x82c0f783b11331 0x4d42da805d03b2) (w 0x62c00580150002 0x4302862b0996 0x179c003800304ea 0x1152003c003135a))))) (q (q (q (w 0x62c24f84cb0006 0x70c438400b8002 0xf2c23d800b041a 0x9c2b1400b8002) (w 0x2c315400f8956 0x7cc24886290022 0x3c31780090c66 0x1814003847501be)) (q (w 0x540a781228013 0x1c23a800d0012 0x3ba003c011002e 0x160a780050d0e) (w 0x2630280130c55 0x2e00a81650401 0x22340bf8115049d 0x36003801502d6))) (q (q (w 0x18a43198a5b056d 0x4ec22186270016 0x392005c003000e 0x52406280390032) (w 0x2cc0c58147003e 0x38c0a78605000a 0x44006800b0c56 0x1600380150002)) (q (w 0x4d4000802d0011 0x1c00280150216 0xc4d6800304ea 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h95 h96 h97 h109 h123 h125 h126 h128 h143
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1177 u95 95) u119 119),(R (R u45 Z2301 45) u173 173),Z4031⟩,⟨Z345,(R Z1441 u96 96),Z2680,Z345⟩,⟨Z616,(R u98 Z1837 98),(R Z2963 u125 125),Z616⟩,⟨(R u82 Z906 82),Z2059,(R u63 Z3270 63),(R u82 Z906 82)⟩⟩,⟨⟨Z176,(R Z1232 u96 96),(R u63 Z2388 63),Z4061⟩,⟨(R u65 Z434 65),(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R u65 Z434 65)⟩,⟨(R Z670 u109 109),(R (R Z1903 u97 97) u109 109),(R u127 (R u123 Z3057 123) 127),(R Z670 u109 109)⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3756,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),Z2474,Z4112⟩,⟨(R Z510 u66 66),(R u63 Z1572 63),(R u63 Z2815 63),(R Z510 u66 66)⟩,⟨Z755,(R Z1983 u167 167),(R u123 Z3105 123),Z755⟩,⟨Z1053,(R u123 Z2206 123),Z3923,Z1053⟩⟩,⟨⟨Z310,(R u123 Z1376 123),Z2600,Z4159⟩,⟨Z547,Z1782,Z2904,Z547⟩,⟨Z792,Z2031,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z792⟩,⟨(R u82 Z1108 82),Z2258,Z3957,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1181 u95 95) u119 119),(R u45 Z2331 45),Z4039⟩,⟨Z352,Z1447,Z2693,Z352⟩,⟨(R u45 Z628 45),(R u98 Z1841 98),(R u126 Z2997 126),(R u45 Z628 45)⟩,⟨Z917,(R u45 Z2065 45),Z3327,Z917⟩⟩,⟨⟨(R Z191 u66 66),Z1248,(R u63 (R u45 Z2396 45) 63),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u65 Z446 65),Z1532,(R (R Z2779 u50 50) u62 62),(R u65 Z446 65)⟩,⟨Z713,(R u98 Z1937 98),(R u123 Z3068 123),Z713⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3854,(R u82 Z1007 82)⟩⟩,⟨⟨Z277,(R u82 Z1325 82),(R (R Z2484 u111 111) u128 128),Z4121⟩,⟨Z519,(R u98 Z1736 98),(R u63 Z2823 63),Z519⟩,⟨(R (R Z774 u95 95) u111 111),Z1991,(R u63 Z3135 63),(R (R Z774 u95 95) u111 111)⟩,⟨Z1064,Z2223,Z3931,Z1064⟩⟩,⟨⟨Z330,(R Z1388 u95 95),(R (R Z2620 u59 59) u179 179),Z4165⟩,⟨Z555,(R Z1793 u97 97),(R (R Z2910 u119 119) u128 128),Z555⟩,⟨Z807,Z2043,(R u63 Z3232 63),Z807⟩,⟨(R u82 Z1115 82),Z2265,Z3969,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1211,Z2368,Z4046⟩,⟨Z395,(R Z1473 u157 157),Z2700,Z395⟩,⟨Z646,(R u45 Z1866 45),(R u126 Z3010 126),Z646⟩,⟨Z949,(R u45 Z2083 45),Z3496,Z949⟩⟩,⟨⟨(R u65 Z225 65),Z1268,(R u63 Z2402 63),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u65 Z452 65),(R u126 Z1536 126),(R u126 Z2787 126),(R u65 Z452 65)⟩,⟨Z720,(R u98 Z1950 98),Z3088,Z720⟩,⟨(R u82 Z1011 82),Z2170,Z3897,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1332 82),Z2488,Z4137⟩,⟨Z531,Z1752,Z2865,Z531⟩,⟨Z778,(R (R Z2008 u111 111) u119 119),(R u63 Z3139 63),Z778⟩,⟨(R Z1071 u81 81),Z2242,Z3938,(R Z1071 u81 81)⟩⟩,⟨⟨Z334,Z1404,(R u123 Z2635 123),Z334⟩,⟨Z562,Z1799,(R (R Z2933 u59 59) u185 185),Z562⟩,⟨Z814,Z2051,(R u63 Z3238 63),Z814⟩,⟨Z1126,Z2269,Z3976,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1218,(R u126 Z2374 126),Z4053⟩,⟨Z402,Z1490,(R Z2726 u181 181),Z402⟩,⟨Z656,Z1882,(R u127 (R u123 Z3050 123) 127),Z656⟩,⟨Z962,(R (R Z2115 u97 97) u109 109),Z3632,Z962⟩⟩,⟨⟨(R u65 Z232 65),(R Z1282 u81 81),(R Z2458 u176 176),Z4108⟩,⟨Z497,(R u63 Z1566 63),(R Z2802 u114 114),Z497⟩,⟨Z724,Z1961,(R (R Z3096 u59 59) u188 188),Z724⟩,⟨Z1038,(R (R Z2195 u59 59) u171 171),Z3912,Z1038⟩⟩,⟨⟨Z304,(R (R Z1366 u59 59) u155 155),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4154⟩,⟨Z542,Z1777,(R Z2884 u184 184),Z542⟩,⟨Z784,Z2015,(R u126 Z3222 126),Z784⟩,⟨Z1076,Z2254,Z3950,Z1076⟩⟩,⟨⟨Z341,Z1429,Z2647,Z341⟩,⟨Z612,(R u98 Z1827 98),(R u123 Z2940 123),Z612⟩,⟨(R Z824 u96 96),Z2055,(R u63 Z3245 63),(R Z824 u96 96)⟩,⟨(R Z1154 u151 151),(R u45 Z2294 45),(R (R Z4019 u32 32) u96 96),(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1178 u119 119),(R (R u45 Z2302 45) u173 173),Z4034⟩,⟨Z346,(R Z1442 u96 96),Z2690,Z346⟩,⟨Z617,(R u98 Z1838 98),Z2965,Z617⟩,⟨(R u82 Z907 82),Z2060,(R u63 Z3272 63),(R u82 Z907 82)⟩⟩,⟨⟨Z184,(R Z1233 u96 96),(R u63 Z2390 63),Z4062⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R u65 Z437 65)⟩,⟨(R Z695 u142 142),Z1905,(R u127 (R u123 Z3061 123) 127),(R Z695 u142 142)⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3774,(R u82 Z998 82)⟩⟩,⟨⟨Z244,(R u82 Z1316 82),Z2476,Z4115⟩,⟨(R Z511 u66 66),(R u63 Z1573 63),(R u63 Z2817 63),(R Z511 u66 66)⟩,⟨(R Z771 u95 95),(R Z1984 u167 167),Z3111,(R Z771 u95 95)⟩,⟨Z1057,(R u123 Z2210 123),(R (R Z3925 u32 32) u96 96),Z1057⟩⟩,⟨⟨Z320,(R u123 Z1382 123),(R (R Z2615 u59 59) u179 179),Z4160⟩,⟨Z548,Z1789,(R (R Z2906 u119 119) u128 128),Z548⟩,⟨Z795,Z2039,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z795⟩,⟨(R u82 Z1109 82),Z2259,Z3964,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1182,(R u45 Z2333 45),Z4041⟩,⟨Z353,(R Z1469 u157 157),(R Z2696 u114 114),Z353⟩,⟨(R u45 Z633 45),Z1850,(R u126 Z2998 126),(R u45 Z633 45)⟩,⟨Z935,(R u45 Z2070 45),Z3328,Z935⟩⟩,⟨⟨(R Z193 u66 66),Z1254,(R u63 (R u45 Z2398 45) 63),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u65 Z447 65),(R u126 Z1533 126),(R u126 Z2781 126),(R u65 Z447 65)⟩,⟨Z715,(R u98 Z1942 98),Z3071,Z715⟩,⟨(R u82 Z1008 82),(R u98 Z2161 98),Z3866,(R u82 Z1008 82)⟩⟩,⟨⟨Z287,(R u82 Z1328 82),(R (R Z2485 u111 111) u128 128),Z4122⟩,⟨Z522,(R u98 Z1739 98),(R u63 Z2824 63),Z522⟩,⟨(R (R Z775 u95 95) u111 111),Z1997,(R u63 (R u45 Z3136 45) 63),(R (R Z775 u95 95) u111 111)⟩,⟨Z1065,Z2229,Z3934,Z1065⟩⟩,⟨⟨Z331,Z1394,Z2624,Z331⟩,⟨Z556,(R Z1794 u97 97),(R Z2911 u128 128),Z556⟩,⟨Z808,Z2045,(R u63 Z3234 63),Z808⟩,⟨(R u82 Z1119 82),Z2266,Z3970,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1212,(R u126 Z2369 126),Z4047⟩,⟨Z399,Z1478,Z2716,Z399⟩,⟨Z647,(R u45 Z1872 45),(R Z3015 u114 114),Z647⟩,⟨Z950,Z2094,Z3517,Z950⟩⟩,⟨⟨(R u65 Z226 65),Z1273,Z2435,(R (R Z4077 u32 32) u96 96)⟩,⟨Z455,(R u126 Z1545 126),(R u126 Z2788 126),Z455⟩,⟨Z721,Z1955,(R (R Z3092 u59 59) u188 188),Z721⟩,⟨Z1021,Z2174,Z3902,Z1021⟩⟩,⟨⟨(R Z296 u66 66),Z1341,Z2499,Z4138⟩,⟨Z532,Z1754,(R Z2881 u184 184),Z532⟩,⟨Z779,(R (R Z2009 u111 111) u119 119),(R u63 (R u45 Z3140 45) 63),Z779⟩,⟨(R Z1072 u81 81),Z2250,Z3940,(R Z1072 u81 81)⟩⟩,⟨⟨Z335,Z1423,Z2636,Z335⟩,⟨Z564,(R u34 Z1800 34),(R (R Z2934 u59 59) u185 185),Z564⟩,⟨Z816,Z2052,(R u63 Z3239 63),Z816⟩,⟨Z1129,Z2270,Z3977,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1224,(R u126 Z2375 126),Z4056⟩,⟨Z403,(R Z1494 u95 95),Z2736,Z403⟩,⟨Z658,Z1894,(R u127 (R u123 Z3051 123) 127),Z658⟩,⟨(R Z966 u81 81),(R u98 Z2145 98),Z3639,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1285 u81 81),(R Z2459 u176 176),Z4109⟩,⟨Z498,(R u63 Z1568 63),(R u63 Z2808 63),Z498⟩,⟨Z736,Z1970,(R u123 Z3099 123),Z736⟩,⟨Z1043,(R (R Z2196 u59 59) u171 171),Z3915,Z1043⟩⟩,⟨⟨Z307,(R (R Z1367 u59 59) u155 155),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4155⟩,⟨Z543,Z1778,Z2897,Z543⟩,⟨Z786,Z2019,(R u126 Z3223 126),Z786⟩,⟨(R u18 Z1083 18),Z2255,Z3952,(R u18 Z1083 18)⟩⟩,⟨⟨Z342,Z1430,Z2652,Z342⟩,⟨Z613,(R u98 Z1828 98),(R u123 Z2942 123),Z613⟩,⟨(R Z827 u96 96),Z2056,(R u63 Z3246 63),(R Z827 u96 96)⟩,⟨(R Z1155 u151 151),(R (R u45 Z2297 45) u173 173),Z4025,(R Z1155 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),Z2329,(R (R Z4035 u32 32) u96 96)⟩,⟨Z348,(R Z1443 u96 96),Z2691,Z348⟩,⟨Z618,(R u98 Z1839 98),(R (R Z2990 u50 50) u62 62),Z618⟩,⟨(R u82 Z910 82),Z2063,Z3317,(R u82 Z910 82)⟩⟩,⟨⟨Z185,(R Z1234 u96 96),(R u63 Z2392 63),(R (R Z4067 u32 32) u96 96)⟩,⟨(R u65 Z440 65),Z1500,(R (R Z2752 u119 119) u125 125),(R u65 Z440 65)⟩,⟨Z700,(R u98 Z1932 98),(R u127 (R u123 Z3062 123) 127),Z700⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),Z3810,(R u82 Z999 82)⟩⟩,⟨⟨Z249,(R u82 Z1319 82),Z2479,Z4118⟩,⟨Z512,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2820 63),Z512⟩,⟨(R Z772 u111 111),Z1985,Z3112,(R Z772 u111 111)⟩,⟨Z1058,(R u123 Z2216 123),Z3928,Z1058⟩⟩,⟨⟨Z328,(R u123 Z1383 123),(R (R Z2616 u59 59) u179 179),Z4162⟩,⟨Z550,Z1790,(R (R Z2907 u119 119) u128 128),Z550⟩,⟨Z804,Z2040,(R u126 (R Z3228 u125 125) 126),Z804⟩,⟨(R u82 Z1113 82),Z2261,Z3965,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1186,(R u45 Z2338 45),Z4044⟩,⟨Z382,(R Z1470 u157 157),(R Z2697 u114 114),Z382⟩,⟨(R u45 Z634 45),Z1852,(R u126 Z3003 126),(R u45 Z634 45)⟩,⟨Z937,(R u45 Z2076 45),Z3488,Z937⟩⟩,⟨⟨Z194,Z1262,(R u63 Z2399 63),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u65 Z449 65),Z1534,Z2782,(R u65 Z449 65)⟩,⟨Z718,(R u98 Z1943 98),Z3085,Z718⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3895,(R u82 Z1009 82)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),(R (R Z2486 u111 111) u128 128),Z4135⟩,⟨Z525,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2826 63),Z525⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2005 u111 111) u119 119),(R u63 Z3137 63),(R (R Z776 u95 95) u111 111)⟩,⟨Z1069,Z2230,Z3935,Z1069⟩⟩,⟨⟨Z332,Z1398,(R u123 Z2629 123),Z332⟩,⟨Z557,(R Z1795 u97 97),Z2912,Z557⟩,⟨Z810,Z2046,(R u63 Z3235 63),Z810⟩,⟨(R u82 Z1120 82),Z2267,Z3972,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1214,Z2370,Z4048⟩,⟨Z400,Z1479,(R Z2721 u181 181),Z400⟩,⟨Z650,(R Z1875 u33 33),(R u127 (R u123 Z3045 123) 127),Z650⟩,⟨Z960,(R (R Z2111 u97 97) u109 109),Z3601,Z960⟩⟩,⟨⟨(R u65 Z227 65),Z1274,Z2446,Z4103⟩,⟨Z486,(R u126 Z1546 126),(R u126 Z2793 126),Z486⟩,⟨Z722,Z1958,(R (R Z3093 u59 59) u188 188),Z722⟩,⟨Z1023,(R (R Z2191 u59 59) u171 171),(R (R Z3903 u32 32) u96 96),Z1023⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1363 u59 59) u155 155),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4139⟩,⟨Z539,Z1763,(R Z2882 u184 184),Z539⟩,⟨Z781,(R (R Z2010 u111 111) u119 119),(R u126 Z3220 126),Z781⟩,⟨(R Z1074 u81 81),Z2252,Z3944,(R Z1074 u81 81)⟩⟩,⟨⟨Z336,Z1424,(R u123 Z2640 123),Z336⟩,⟨Z565,(R u34 Z1811 34),(R (R Z2935 u59 59) u185 185),Z565⟩,⟨Z818,Z2053,(R u63 Z3240 63),Z818⟩,⟨(R Z1151 u151 151),Z2273,Z3978,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨Z139,Z1227,(R Z2377 u109 109),Z4059⟩,⟨Z404,(R (R Z1495 u95 95) u125 125),Z2745,Z404⟩,⟨(R Z666 u109 109),(R (R Z1899 u97 97) u109 109),(R u127 (R u123 Z3055 123) 127),(R Z666 u109 109)⟩,⟨(R Z967 u81 81),(R u98 Z2148 98),Z3641,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1286 u81 81),(R Z2460 u176 176),Z4110⟩,⟨(R Z506 u66 66),(R u63 Z1569 63),(R u63 Z2811 63),(R Z506 u66 66)⟩,⟨Z751,(R Z1979 u167 167),(R u123 Z3100 123),Z751⟩,⟨(R Z1048 u17 17),(R u123 Z2199 123),Z3918,(R Z1048 u17 17)⟩⟩,⟨⟨Z308,Z1369,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4156⟩,⟨Z544,Z1779,Z2898,Z544⟩,⟨Z788,Z2020,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z788⟩,⟨(R u82 Z1103 82),Z2256,Z3955,(R u82 Z1103 82)⟩⟩,⟨⟨Z343,Z1436,Z2678,Z343⟩,⟨Z614,(R u98 Z1829 98),Z2947,Z614⟩,⟨(R Z829 u96 96),Z2057,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R Z829 u96 96)⟩,⟨Z1158,(R (R u45 Z2299 45) u173 173),Z4028,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1180 u95 95) u119 119),(R u45 Z2330 45),Z4038⟩,⟨Z349,(R Z1445 u96 96),Z2692,Z349⟩,⟨(R u45 Z622 45),(R u98 Z1840 98),(R u126 Z2992 126),(R u45 Z622 45)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2064,Z3318,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z190 u66 66),Z1235,(R u63 (R u45 Z2394 45) 63),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u65 Z443 65),(R (R Z1522 u32 32) u62 62),Z2753,(R u65 Z443 65)⟩,⟨Z701,(R u98 Z1936 98),(R u127 (R u123 Z3063 123) 127),Z701⟩,⟨(R u82 Z1000 82),(R u98 Z2158 98),Z3848,(R u82 Z1000 82)⟩⟩,⟨⟨Z275,(R u82 Z1323 82),(R (R Z2482 u111 111) u128 128),Z4119⟩,⟨Z518,(R u98 Z1735 98),(R u63 Z2821 63),Z518⟩,⟨(R (R Z773 u95 95) u111 111),Z1988,(R Z3123 u128 128),(R (R Z773 u95 95) u111 111)⟩,⟨Z1063,(R Z2218 u111 111),Z3929,Z1063⟩⟩,⟨⟨Z329,(R u123 Z1387 123),(R (R Z2619 u59 59) u179 179),Z4163⟩,⟨Z551,Z1791,(R (R Z2909 u119 119) u128 128),Z551⟩,⟨Z805,Z2042,(R (R u126 Z3229 126) u128 128),Z805⟩,⟨(R u82 Z1114 82),Z2262,(R (R Z3966 u32 32) u96 96),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1192,(R u126 Z2367 126),Z4045⟩,⟨Z387,(R Z1471 u157 157),(R Z2699 u114 114),Z387⟩,⟨Z645,(R u45 Z1860 45),(R u126 Z3004 126),Z645⟩,⟨Z948,(R u45 Z2077 45),Z3491,Z948⟩⟩,⟨⟨(R u65 Z221 65),Z1267,(R u63 Z2401 63),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u65 Z450 65),(R u126 Z1535 126),Z2783,(R u65 Z450 65)⟩,⟨Z719,(R u98 Z1948 98),Z3087,Z719⟩,⟨(R u82 Z1010 82),Z2166,Z3896,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1331 82),(R Z2487 u128 128),Z4136⟩,⟨Z530,Z1746,Z2859,Z530⟩,⟨Z777,(R Z2006 u111 111),(R u63 (R u45 Z3138 45) 63),Z777⟩,⟨(R Z1070 u81 81),Z2233,Z3936,(R Z1070 u81 81)⟩⟩,⟨⟨Z333,Z1403,Z2630,Z333⟩,⟨Z558,(R Z1796 u97 97),Z2919,Z558⟩,⟨Z812,Z2047,(R u63 Z3236 63),Z812⟩,⟨(R u82 Z1121 82),Z2268,Z3975,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1215,(R u126 Z2371 126),(R (R Z4050 u32 32) u96 96)⟩,⟨Z401,Z1481,(R Z2722 u181 181),Z401⟩,⟨Z652,Z1881,(R u127 (R u123 Z3049 123) 127),Z652⟩,⟨Z961,(R (R Z2112 u97 97) u109 109),Z3613,Z961⟩⟩,⟨⟨(R u65 Z231 65),Z1280,(R Z2457 u176 176),Z4105⟩,⟨Z489,(R Z1547 u96 96),(R u126 Z2794 126),Z489⟩,⟨Z723,Z1959,(R (R Z3094 u59 59) u188 188),Z723⟩,⟨Z1032,(R (R Z2193 u59 59) u171 171),Z3906,Z1032⟩⟩,⟨⟨Z300,(R (R Z1364 u59 59) u155 155),Z2525,Z4153⟩,⟨Z541,Z1765,(R Z2883 u184 184),Z541⟩,⟨Z782,Z2011,(R u126 Z3221 126),Z782⟩,⟨(R Z1075 u81 81),Z2253,(R (R Z3946 u32 32) u96 96),(R Z1075 u81 81)⟩⟩,⟨⟨Z340,Z1428,(R Z2643 u119 119),Z340⟩,⟨Z597,(R u98 Z1826 98),(R (R Z2938 u59 59) u185 185),Z597⟩,⟨Z821,Z2054,(R u63 Z3244 63),Z821⟩,⟨(R Z1153 u151 151),(R u45 Z2282 45),Z3979,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨Z172,(R Z1229 u96 96),(R u63 (R u45 Z2385 45) 63),Z4060⟩,⟨Z405,(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z405⟩,⟨(R Z669 u109 109),(R (R Z1900 u97 97) u109 109),(R u127 (R u123 Z3056 123) 127),(R Z669 u109 109)⟩,⟨(R Z969 u81 81),(R u98 Z2151 98),Z3670,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),Z2472,Z4111⟩,⟨(R Z509 u66 66),(R u63 Z1571 63),(R u63 Z2814 63),(R Z509 u66 66)⟩,⟨Z752,(R Z1982 u167 167),(R u123 Z3101 123),Z752⟩,⟨Z1051,(R u123 Z2204 123),Z3919,Z1051⟩⟩,⟨⟨Z309,(R u123 Z1371 123),Z2594,Z4158⟩,⟨Z545,Z1781,Z2901,Z545⟩,⟨Z790,Z2021,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z790⟩,⟨(R u82 Z1107 82),Z2257,Z3956,(R u82 Z1107 82)⟩⟩,⟨⟨Z344,Z1440,Z2679,Z344⟩,⟨Z615,(R u98 Z1836 98),(R u123 Z2953 123),Z615⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2058,(R u63 Z3269 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1167,(R (R u45 Z2300 45) u173 173),Z4030,Z1167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
