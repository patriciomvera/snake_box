import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1968179 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1414163272303001642) (lf 1693419988130136120) (lf 1917029)) (node (lf 117110136348821) (lf 1876173) (lf 3457359) (lf 117110136348821)) (node (lf 106113677893785) (lf 1777815) (lf 136349643374616) (lf 106113677893785)) (node (lf 35737416572945) (lf 1621353596925313064) (lf 16241770610) (lf 35737416572945))) (node (node (lf 11208417415) (lf 35738221912093) (lf 139104597410012) (lf 11208417415)) (node (lf 7969822186296669536392) (lf 1663051) (lf 3244397) (lf 7969822186296669536392)) (node (lf 1876141) (lf 50033349713947) (lf 136349911810076) (lf 1876141)) (node (lf 8929061900174174208146) (lf 129207784521898) (lf 12482986042) (lf 8929061900174174208146))) (node (node (lf 13624500363) (lf 139101174472877) (lf 3490079) (lf 13624500363)) (node (lf 85837127663781805736280084) (lf 663567) (lf 3391869) (lf 85837127663781805736280084)) (node (lf 8486322021408760414342) (lf 121510263619740) (lf 16912449566) (lf 8486322021408760414342)) (node (lf 101717107957911) (lf 15839592656) (lf 133053792796736) (lf 101717107957911))) (node (node (lf 720655664502898824) (lf 581699) (lf 3506491) (lf 720655664502898824)) (node (lf 18144022470673) (lf 1744981) (lf 138548129792016) (lf 18144022470673)) (node (lf 129204361715851) (lf 860261) (lf 16241680498) (lf 129204361715851)) (node (lf 136902151184567) (lf 139104933028083) (lf 786522) (lf 136902151184567)))) (node (node (node (lf 1597575) (lf 103916399648939) (lf 136905574121656) (lf 16644874360)) (node (lf 30238650327047) (lf 15503794375) (lf 3490139) (lf 30238650327047)) (node (lf 417827) (lf 118761350283414) (lf 11678220316) (lf 417827)) (node (lf 92484965266054652776169490) (lf 136904835915977) (lf 105565330604086) (lf 92484965266054652776169490))) (node (node (lf 110511187435657) (lf 106115557187765) (lf 3162371) (lf 110511187435657)) (node (lf 32437673631771) (lf 112163810721930) (lf 3482023) (lf 32437673631771)) (node (lf 100617059377319) (lf 1558295504352788506) (lf 12214255646) (lf 100617059377319)) (node (lf 12416622771) (lf 15906726093) (lf 15436562490) (lf 12416622771))) (node (node (lf 918828892453707914) (lf 9298010295745849426076) (lf 3227941) (lf 918828892453707914)) (node (lf 121506572181645) (lf 6510223437) (lf 3539325) (lf 121506572181645)) (node (lf 7046897705) (lf 53332287299617) (lf 12482723875) (lf 7046897705)) (node (lf 100617260679318) (lf 1666395641519816754) (lf 1597530) (lf 100617260679318))) (node (node (lf 1543675923) (lf 1630403) (lf 3408193) (lf 1543675923)) (node (lf 35736342749209) (lf 14832804051) (lf 11678187544) (lf 35736342749209)) (node (lf 8633913991695749628042) (lf 1908965) (lf 16912769148) (lf 8633913991695749628042)) (node (lf 106115288703129) (lf 139104664576181) (lf 1917018) (lf 106115288703129)))) (node (node (node (lf 1335443) (lf 102816283967642) (lf 1711436585663037532) (lf 16242229362)) (node (lf 10268893319) (lf 14027399367) (lf 3408225) (lf 10268893319)) (node (lf 1466531) (lf 66526963769369) (lf 10469531676) (lf 1466531)) (node (lf 102816485367955) (lf 15638012073) (lf 12214599734) (lf 102816485367955))) (node (node (lf 10403029131) (lf 103916399665309) (lf 3449251) (lf 10403029131)) (node (lf 50029859659787) (lf 14027432139) (lf 3342709) (lf 50029859659787)) (node (lf 127005875314855) (lf 68725987057755) (lf 1597470) (lf 127005875314855)) (node (lf 12416622741) (lf 16980484301) (lf 138550948364346) (lf 12416622741))) (node (node (lf 96216999387275) (lf 1441187618644951072) (lf 3359031) (lf 96216999387275)) (node (lf 8117414157133615939724) (lf 14027399313) (lf 9663922192) (lf 8117414157133615939724)) (node (lf 1400875) (lf 1585320401054597152) (lf 1597603) (lf 1400875)) (node (lf 66524816023607) (lf 134706483716275) (lf 1884227) (lf 66524816023607))) (node (node (lf 14161240211) (lf 630857) (lf 3547567) (lf 14161240211)) (node (lf 53330676293663) (lf 16443482325) (lf 10201096216) (lf 53330676293663)) (node (lf 11611234445) (lf 128108608643239) (lf 1425475) (lf 11611234445)) (node (lf 136902151184553) (lf 139104664330421) (lf 1876064) (lf 136902151184553)))) (node (node (node (lf 9597689991) (lf 68723570860077) (lf 139104664527069) (lf 16644915320)) (node (lf 1253401) (lf 15638077641) (lf 3539297) (lf 1253401)) (node (lf 1482915) (lf 14564270233) (lf 15369207836) (lf 1482915)) (node (lf 133602945163411) (lf 129758144512202) (lf 138550679928886) (lf 133602945163411))) (node (node (lf 11476787339) (lf 139100906021021) (lf 3359007) (lf 11476787339)) (node (lf 85772310036618) (lf 15906513101) (lf 3506553) (lf 85772310036618)) (node (lf 127005338427527) (lf 68725987057693) (lf 1884190) (lf 127005338427527)) (node (lf 1499191) (lf 15839592656) (lf 12885688384) (lf 1499191))) (node (node (lf 1187857) (lf 12953551008) (lf 3522871) (lf 1187857)) (node (lf 1288047087694594062) (lf 63228026183699) (lf 9664413712) (lf 1288047087694594062)) (node (lf 129205167038635) (lf 8634112179769926238370) (lf 1884195) (lf 129205167038635)) (node (lf 101717107974297) (lf 133605831098546) (lf 16241942642) (lf 101717107974297))) (node (node (lf 117108257235091) (lf 1745091) (lf 3260741) (lf 117108257235091)) (node (lf 53328528744465) (lf 1777875) (lf 15369175064) (lf 53328528744465)) (node (lf 11745443982) (lf 127558852821158) (lf 1425509) (lf 11745443982)) (node (lf 9150449853405433594024) (lf 9298276040562678857908) (lf 16643981408) (lf 9150449853405433594024))))) (node (node (node (node (lf 1138823) (lf 1414163272303001626) (lf 1693419987324829752) (lf 1917157)) (node (lf 1237015) (lf 1876181) (lf 3359067) (lf 1237015)) (node (lf 106113677893777) (lf 1728711) (lf 138548666662936) (lf 106113677893777)) (node (lf 1369121227708629008) (lf 16712016103) (lf 16644423800) (lf 1369121227708629008))) (node (node (lf 13356032135) (lf 68723839311917) (lf 139104597409980) (lf 13356032135)) (node (lf 7969822190145161576584) (lf 6107537483) (lf 3309933) (lf 7969822190145161576584)) (node (lf 1876149) (lf 1558296054712647754) (lf 138548935098396) (lf 1876149)) (node (lf 1482805) (lf 1941613) (lf 12483035194) (lf 1482805))) (node (node (lf 86321394720907) (lf 139101174472861) (lf 3522847) (lf 86321394720907)) (node (lf 85837127663781805736280076) (lf 614415) (lf 3416479) (lf 85837127663781805736280076)) (node (lf 1384489) (lf 138553297895580) (lf 1425443) (lf 1384489)) (node (lf 101167352135846) (lf 1990771) (lf 136352327729216) (lf 101167352135846))) (node (node (lf 936836693155233932) (lf 614467) (lf 3522875) (lf 936836693155233932)) (node (lf 35736342749213) (lf 7852466261) (lf 85772107743256) (lf 35736342749213)) (node (lf 129205167022219) (lf 893029) (lf 16643981347) (lf 129205167022219)) (node (lf 101717107875993) (lf 136905641320661) (lf 827482) (lf 101717107875993)))) (node (node (node (lf 1204363) (lf 103366643826858) (lf 136905573990584) (lf 16912449637)) (node (lf 100615582834835) (lf 15503777927) (lf 3539291) (lf 100615582834835)) (node (lf 811043) (lf 1777753) (lf 100066027552796) (lf 811043)) (node (lf 102816619602099) (lf 136904835915945) (lf 12214362166) (lf 102816619602099))) (node (node (lf 900812294115631238) (lf 106115557187757) (lf 3187075) (lf 900812294115631238)) (node (lf 50029859676187) (lf 1679437) (lf 3359091) (lf 50029859676187)) (node (lf 96218610196615) (lf 1810525) (lf 12482723870) (lf 96218610196615)) (node (lf 12685058227) (lf 15906726061) (lf 15704997946) (lf 12685058227))) (node (node (lf 1171471) (lf 9298023808193998979228) (lf 3326245) (lf 1171471)) (node (lf 6936696433977169445004) (lf 6510223433) (lf 3383707) (lf 6936696433977169445004)) (node (lf 12416524455) (lf 1585320401323098192) (lf 12483584058) (lf 12416524455)) (node (lf 1515577) (lf 1666395641519685682) (lf 786499) (lf 1515577))) (node (node (lf 10403094675) (lf 1663171) (lf 3440961) (lf 10403094675)) (node (lf 53328528793625) (lf 16443416787) (lf 100065759117336) (lf 53328528793625)) (node (lf 7315267629) (lf 1941733) (lf 12215238710) (lf 7315267629)) (node (lf 136902151184565) (lf 134706483601589) (lf 16241279066) (lf 136902151184565)))) (node (node (node (lf 1597587) (lf 1548349) (lf 1711436585663037500) (lf 16644882552)) (node (lf 12282175639) (lf 14564270279) (lf 3440993) (lf 12282175639)) (node (lf 1859747) (lf 16711885013) (lf 13087506460) (lf 1859747)) (node (lf 133603213615283) (lf 9150634525732254580904) (lf 15369420854) (lf 133603213615283))) (node (node (lf 11476770955) (lf 139100906021045) (lf 3514795) (lf 11476770955)) (node (lf 50031738740763) (lf 14832738507) (lf 3252619) (lf 50031738740763)) (node (lf 127004935774343) (lf 53332555816989) (lf 737310) (lf 127004935774343)) (node (lf 16443187381) (lf 16980484269) (lf 12885450816) (lf 16443187381))) (node (node (lf 96216999387271) (lf 106115490054304) (lf 3408183) (lf 96216999387271)) (node (lf 8117414157133615890572) (lf 114912656949392) (lf 11678122000) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 1859683) (lf 737315) (lf 102816082665643)) (node (lf 66524279136281) (lf 134156727894226) (lf 1884355) (lf 66524279136281))) (node (node (lf 14161436819) (lf 11953940565911115726914) (lf 3178821) (lf 14161436819)) (node (lf 53328528777241) (lf 14832803989) (lf 13087473688) (lf 53328528777241)) (node (lf 15906218155) (lf 128108608413863) (lf 1597614) (lf 15906218155)) (node (lf 136902151184537) (lf 9298276040563618513076) (lf 1884256) (lf 136902151184537)))) (node (node (node (lf 10134610055) (lf 68723570860061) (lf 139104664527037) (lf 16913350780)) (node (lf 6789122479188201341064) (lf 14027399305) (lf 3309923) (lf 6789122479188201341064)) (node (lf 1417385) (lf 16711884953) (lf 15436316700) (lf 1417385)) (node (lf 133603213598867) (lf 129758144512170) (lf 105565599039546) (lf 133603213598867))) (node (node (lf 13624270987) (lf 106115557138589) (lf 3408159) (lf 13624270987)) (node (lf 102265051635858) (lf 14027432077) (lf 3187075) (lf 102265051635858)) (node (lf 127005875298439) (lf 139103053717661) (lf 1916958) (lf 127005875298439)) (node (lf 1396146674501828646) (lf 1933544) (lf 15369502784) (lf 1396146674501828646))) (node (node (lf 88520417992841) (lf 12953518240) (lf 3359035) (lf 88520417992841)) (node (lf 1288047087694561294) (lf 16309199059) (lf 9664462864) (lf 1288047087694561294)) (node (lf 129204227498123) (lf 8929260084949279064226) (lf 1884323) (lf 129204227498123)) (node (lf 136901614297269) (lf 2007157) (lf 16644595832) (lf 136901614297269))) (node (node (lf 117110136283283) (lf 1679561) (lf 3293509) (lf 117110136283283)) (node (lf 53330676293657) (lf 14564352199) (lf 15436283928) (lf 53330676293657)) (node (lf 11745411214) (lf 127558852591782) (lf 1876142) (lf 11745411214)) (node (lf 9150418326558640242840) (lf 2039929) (lf 16912449632) (lf 9150418326558640242840))))) (node (node (node (node (lf 1204359) (lf 1414163272302936090) (lf 136905641238713) (lf 16242221170)) (node (lf 30238650343447) (lf 1026937276964864194) (lf 3391835) (lf 30238650343447)) (node (lf 106113677861009) (lf 1728663) (lf 10469228572) (lf 106113677861009)) (node (lf 1466419) (lf 15638257865) (lf 16912859260) (lf 1466419))) (node (node (lf 84122371432583) (lf 68723839311901) (lf 139104597278908) (lf 84122371432583)) (node (lf 7969822190145161560200) (lf 6107521035) (lf 3342701) (lf 7969822190145161560200)) (node (lf 1026919682631073954) (lf 1558296054712647706) (lf 1335326) (lf 1026919682631073954)) (node (lf 4094107701) (lf 1639370194458083372) (lf 12483076154) (lf 4094107701))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 3178789) (lf 95118293082253)) (node (lf 121506840682651) (lf 1504246260973486094) (lf 3441021) (lf 121506840682651)) (node (lf 3825606697) (lf 138553297830044) (lf 1425571) (lf 3825606697)) (node (lf 101167352135830) (lf 64329148424243) (lf 138551351017536) (lf 101167352135830))) (node (node (lf 936836693155233928) (lf 680003) (lf 3350935) (lf 936836693155233928)) (node (lf 53328528793629) (lf 7852433429) (lf 10200793112) (lf 53328528793629)) (node (lf 6862972516324592599178) (lf 958565) (lf 16644333688) (lf 6862972516324592599178)) (node (lf 136901614297257) (lf 136905641320629) (lf 1876058) (lf 136901614297257)))) (node (node (node (lf 1335435) (lf 103366643826842) (lf 136904768684216) (lf 16913309820)) (node (lf 10268893331) (lf 1035937878814244998) (lf 3318163) (lf 10268893331)) (node (lf 1368227) (lf 66526963769429) (lf 102265050841116) (lf 1368227)) (node (lf 100617462112403) (lf 16712016073) (lf 13087719478) (lf 100617462112403))) (node (node (lf 1006739467) (lf 106115557187741) (lf 3326211) (lf 1006739467)) (node (lf 50031738724379) (lf 7315497035) (lf 3506547) (lf 50031738724379)) (node (lf 127005338443943) (lf 53332555817045) (lf 12885426206) (lf 127005338443943)) (node (lf 16443154611) (lf 139104127639757) (lf 133053390143546) (lf 16443154611))) (node (node (lf 2080514063) (lf 1441187618913452064) (lf 3211569) (lf 2080514063)) (node (lf 8117288054694580748428) (lf 6510223377) (lf 83572547584016) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 1585320401323098144) (lf 12886237248) (lf 15637749927)) (node (lf 35737953558569) (lf 1666395090623021106) (lf 1597536) (lf 35737953558569))) (node (node (lf 12013723795) (lf 1728707) (lf 3506497) (lf 12013723795)) (node (lf 35736342749201) (lf 14832836821) (lf 102264782405656) (lf 35736342749201)) (node (lf 7315365933) (lf 2007269) (lf 12483674170) (lf 7315365933)) (node (lf 136901614280857) (lf 139104933028021) (lf 16643981402) (lf 136901614280857)))) (node (node (node (lf 873787397950750854) (lf 35738222026781) (lf 1711436585662906428) (lf 16913318012)) (node (lf 12282159251) (lf 15638012103) (lf 3490145) (lf 12282159251)) (node (lf 10773348927599370633250) (lf 14564368537) (lf 10469720092) (lf 10773348927599370633250)) (node (lf 133602810945683) (lf 130307900334251) (lf 15436529718) (lf 133602810945683))) (node (node (lf 13624254603) (lf 103916399599773) (lf 3547567) (lf 13624254603)) (node (lf 102814874558611) (lf 15906480331) (lf 3424633) (lf 102814874558611)) (node (lf 100617059360903) (lf 68725718605853) (lf 786462) (lf 100617059360903)) (node (lf 12685058197) (lf 15906480301) (lf 13087801408) (lf 12685058197))) (node (node (lf 79174434898054) (lf 12953551032) (lf 3424567) (lf 79174434898054)) (node (lf 10551681742394114621454) (lf 1728595) (lf 105562780467216) (lf 10551681742394114621454)) (node (lf 96218878664843) (lf 1594329250314862626) (lf 1335386) (lf 96218878664843)) (node (lf 66524816023577) (lf 134156727894194) (lf 1916995) (lf 66524816023577))) (node (node (lf 7748434236364146507923) (lf 1646787) (lf 3195205) (lf 7748434236364146507923)) (node (lf 53328528777233) (lf 16443416725) (lf 10201284632) (lf 53328528777233)) (node (lf 15906349229) (lf 127008828350631) (lf 1425498) (lf 15906349229)) (node (lf 136901614182553) (lf 9150688575524852891828) (lf 1917024) (lf 136901614182553)))) (node (node (node (lf 11208351879) (lf 35738221977629) (lf 139104664395965) (lf 138554706460786)) (node (lf 7969714099905612644488) (lf 15638143177) (lf 3211625) (lf 7969714099905612644488)) (node (lf 1482921) (lf 136903762026649) (lf 15704752156) (lf 1482921)) (node (lf 6863008549520194945170) (lf 129758144315562) (lf 12482797626) (lf 6863008549520194945170))) (node (node (lf 11476885643) (lf 139101174472885) (lf 3440927) (lf 11476885643)) (node (lf 102265051635850) (lf 15906611405) (lf 3219847) (lf 102265051635850)) (node (lf 6715398561535624495238) (lf 139103053652125) (lf 16241279006) (lf 6715398561535624495238)) (node (lf 1396146674501828630) (lf 1933520) (lf 15436611648) (lf 1396146674501828630))) (node (node (lf 114908697059465) (lf 106115490054304) (lf 3391803) (lf 114908697059465)) (node (lf 1318945) (lf 14295916691) (lf 15704653840) (lf 1318945)) (node (lf 102816082649227) (lf 8929278099347788546210) (lf 1916963) (lf 102816082649227)) (node (lf 106115288719529) (lf 68727597867123) (lf 16912449603) (lf 106115288719529))) (node (node (lf 99516339658901) (lf 1745097) (lf 3342661) (lf 99516339658901)) (node (lf 53330676293649) (lf 14564352151) (lf 15704719384) (lf 53330676293649)) (node (lf 96218677297294) (lf 127008761233574) (lf 1884334) (lf 96218677297294)) (node (lf 9150449853405299277976) (lf 1693419988130267224) (lf 1884261) (lf 9150449853405299277976))))) (node (node (node (node (lf 1335431) (lf 1414162721943142426) (lf 136905574121688) (lf 16643981413)) (node (lf 30238650327059) (lf 1630279) (lf 3440987) (lf 30238650327059)) (node (lf 88521156264080) (lf 1630359) (lf 10940022812) (lf 88521156264080)) (node (lf 63225878470707) (lf 15638257833) (lf 102266795671606) (lf 63225878470707))) (node (node (lf 92919001391241) (lf 68723570745373) (lf 139104060407996) (lf 92919001391241)) (node (lf 1269787) (lf 129206375243915) (lf 3285391) (lf 1269787)) (node (lf 1368103) (lf 1558296054712582170) (lf 1425438) (lf 1368103)) (node (lf 7852204085) (lf 16980484331) (lf 15369453626) (lf 7852204085))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 3195173) (lf 112710479126669)) (node (lf 121508719763613) (lf 1712209) (lf 3506557) (lf 121508719763613)) (node (lf 7046832169) (lf 53332555800609) (lf 12215148598) (lf 7046832169)) (node (lf 101167352037526) (lf 1666395641519816786) (lf 737347) (lf 101167352037526))) (node (node (lf 936836693155217544) (lf 811075) (lf 3375425) (lf 936836693155217544)) (node (lf 18144022437905) (lf 14564368595) (lf 10939990040) (lf 18144022437905)) (node (lf 8633913990596238000266) (lf 1876195) (lf 16912449571) (lf 8633913990596238000266)) (node (lf 136901614297241) (lf 139104664576213) (lf 1884250) (lf 136901614297241)))) (node (node (node (lf 1597579) (lf 103366643761306) (lf 2072701) (lf 1917158)) (node (lf 100615582834823) (lf 5973352521) (lf 3375457) (lf 100615582834823)) (node (lf 1400995) (lf 66526963769417) (lf 105563585773596) (lf 1400995)) (node (lf 133602945179827) (lf 16712016041) (lf 12214550582) (lf 133602945179827))) (node (node (lf 9597722763) (lf 139101174472891) (lf 3350935) (lf 9597722763)) (node (lf 32437673615371) (lf 5436448781) (lf 3539315) (lf 32437673615371)) (node (lf 100616656707719) (lf 53332555817037) (lf 548894) (lf 100616656707719)) (node (lf 12685090997) (lf 139104127639725) (lf 136351925076026) (lf 12685090997))) (node (node (lf 2080497675) (lf 1441187618913386528) (lf 3277107) (lf 2080497675)) (node (lf 8117414157133615939732) (lf 14027432081) (lf 85771570872336) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 1585320401323032608) (lf 1335363) (lf 15637881001)) (node (lf 35737953558553) (lf 134706483716307) (lf 1876163) (lf 35737953558553))) (node (node (lf 12013756563) (lf 1859779) (lf 3522881) (lf 12013756563)) (node (lf 53328528793617) (lf 16443449557) (lf 105563317338136) (lf 53328528793617)) (node (lf 12684992683) (lf 128108608643271) (lf 12886327360) (lf 12684992683)) (node (lf 106115288604825) (lf 136905641074869) (lf 16912449626) (lf 106115288604825)))) (node (node (node (lf 1543626759) (lf 68723839311931) (lf 1711436585126035516) (lf 16242262130)) (node (lf 12282159239) (lf 14564335817) (lf 3514795) (lf 12282159239)) (node (lf 1384611) (lf 16711885001) (lf 10469769244) (lf 1384611)) (node (lf 133603213631667) (lf 130307900137643) (lf 15704965174) (lf 133603213631667))) (node (node (lf 10403045515) (lf 139100906021037) (lf 3490077) (lf 10403045515)) (node (lf 102814874558603) (lf 14832771277) (lf 3449251) (lf 102814874558603)) (node (lf 127005875364007) (lf 68725987057741) (lf 1875998) (lf 127005875364007)) (node (lf 16443220149) (lf 9298226494919463764140) (lf 12885639232) (lf 16443220149))) (node (node (lf 95667109314694) (lf 106115490054304) (lf 3506487) (lf 95667109314694)) (node (lf 1288047087694594070) (lf 63228026200147) (lf 9664225296) (lf 1288047087694594070)) (node (lf 129204361732267) (lf 133606435250403) (lf 1335392) (lf 129204361732267)) (node (lf 106115288719541) (lf 134156727763122) (lf 1917123) (lf 106115288719541))) (node (node (lf 86321931657363) (lf 1679555) (lf 3227973) (lf 86321931657363)) (node (lf 53330676293661) (lf 9003002018649834406036) (lf 10201333784) (lf 53330676293661)) (node (lf 11745444006) (lf 127558852821190) (lf 1425504) (lf 11745444006)) (node (lf 7084382990303170461848) (lf 9298262528114529304756) (lf 16241279072) (lf 7084382990303170461848)))) (node (node (node (lf 13355835527) (lf 68723839311925) (lf 139104127525053) (lf 138555109113976)) (node (lf 7969822190145161576596) (lf 14564270217) (lf 3342697) (lf 7969822190145161576596)) (node (lf 1482925) (lf 136903761928345) (lf 133051376877596) (lf 1482925)) (node (lf 8929043885775664726162) (lf 1062978719843958954) (lf 13087752250) (lf 8929043885775664726162))) (node (node (lf 13624369291) (lf 106115557073053) (lf 3473695) (lf 13624369291)) (node (lf 102264984453258) (lf 663627) (lf 3375485) (lf 102264984453258)) (node (lf 8486285992611741450374) (lf 138553297895628) (lf 16643981342) (lf 8486285992611741450374)) (node (lf 101717107957927) (lf 1900752) (lf 15705047104) (lf 101717107957927))) (node (node (lf 114909770817679) (lf 1597507) (lf 3440955) (lf 114909770817679)) (node (lf 18144022470681) (lf 16309182611) (lf 136349106503696) (lf 18144022470681)) (node (lf 129205167055019) (lf 827491) (lf 1917091) (lf 129205167055019)) (node (lf 106115288719513) (lf 112434676543674628493180980) (lf 16913031292) (lf 106115288719513))) (node (node (lf 117108525703317) (lf 1745101) (lf 3359055) (lf 117108525703317)) (node (lf 88521223381137) (lf 1777863) (lf 133051108442136) (lf 88521223381137)) (node (lf 35737416605713) (lf 1908841) (lf 1917102) (lf 35737416605713)) (node (lf 1531963) (lf 1693419988130267192) (lf 1884389) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e2310c2970509 0x2cc06b44398996 0x11be21a846e8c47 0x11ac312c4b70969) (w 0x18a61ab83768c4f 0x124a18cc3190509 0xd4425ac4b5096e 0x10e424744b78802)) (q (w 0x18b6265848e8c57 0x110a22dc4cb08b5 0x4d40e34443886a 0x9bc1cc408f811e) (w 0x2cc06c462f84d6 0x3c407684da8c63 0x4440cd801481db 0x18d60e881ba8c67))) (q (q (w 0xe7231bc1b307f1 0xeac31cc1790076 0x21406d463b82ae 0x6a40ce463d81d6) (w 0x190622d84668c7f 0x3c410b824d0402 0x19161d383b88c87 0x1032323c13706f1)) (q (w 0xf841eb46498636 0x19361d383988c97 0x1242327c1e90249 0x101a328c4c10986) (w 0x125c24a4653871a 0x12062548480892b 0x11a2218c43108a9 0x120a22ac4c10986)))) (q (q (q (w 0x10cc23044a98996 0x1176261845c8cab 0x195424446578876 0x17242aa80148cab) (w 0x15a42ef80148aab 0x16d42a680148bbf 0x155c2e680148a9b 0x167c2a580148cb3)) (q (w 0x196e12082588a97 0xc62327c1ef0c9d 0x4dc0bb4319862a 0x2f400580ba8cbb) (w 0x2f626584508177 0x119a32fc6270801 0x6141014661817a 0xdac1b684208cc7))) (q (q (w 0x199e218843c8ccb 0x151e2c685470029 0x7220aac15502f1 0x130c2604669826e) (w 0x10ce21984408cd7 0x17e2220c31b0815 0x19b62c885b903a2 0x82a337c47304e5)) (q (w 0x108a338c10f0222 0x193c339c36b06da 0x15a409246718ce2 0x10bc22545698c1a) (w 0xf84205442f822a 0x183611582548897 0x114a33ac15f0739 0xd5c1cd445388ba))))) (q (q (q (q (w 0x11fe265847e8cef 0x35233cc4c30909 0x120421f40d58cce 0x4b41c3837a887f) (w 0x17ec32d81248903 0x15f22abc5570be2 0x9bc1be467b8706 0xe0c29c467d84d2)) (q (w 0x15142b980148cff 0xd9c1b683d28d03 0x1a160ae81788d07 0xe4a09fc10d027d) (w 0xe4e1de83bb0532 0x1022343c12902f5 0xefa344c36906da 0x1782345c297053a))) (q (q (w 0x1a3628b85fb066a 0x1a3e0b781750739 0x1a4608d811f03f5 0x7e2255c4cb0955) (w 0x9320fcc11b023e 0xdac1db445588aa 0x1a56233824c8d27 0x14fa25dc4bb0851)) (q (w 0x234bc54107ba 0x1402214c42b0852 0x15ba0e7c1cf03a2 0x118a215c56b03a2) (w 0xe8c20b4435886a 0x44c1b3835a88c7 0x140622d84be86b7 0x1a6601e803f0741)))) (q (q (q (w 0xeec1de829905a5 0xe401d83a08d37 0x1a761d3839a8077 0x6ea34fc15f02f1) (w 0xe9c21046a188a6 0x1a960e8852c8d47 0x74c04280d50379 0x1a9e0b7817881ab)) (q (w 0x952354c1870405 0xe141dc46ab83ba 0x1abe17884268d5b 0xa12358c1d30b85) (w 0x46c0fe46b385da 0x1ade17482848d6b 0x101c20681b307ed 0x5f60b0817c8d73))) (q (q (w 0x5209fc14b027d 0x962273c4f309ce 0x11ca279c25b035e 0x11ce13980010976) (w 0x107620e81b707f1 0x1ae208bc1170029 0x84225dc40706da 0xbbc21046bb832e)) (q (w 0x1afe21a82028d7b 0xd121acc36706b1 0x7221a1c34304fe 0x52c0924345832e) (w 0x7140e481af02b2 0x1b060cb820d0422 0x102a361c2f107a5 0x712362c407029e)))))) (q (q (q (q (q (w 0x130c21d418d831a 0xa8c15284728d8f 0x6f433380da854b 0x197e32f824c8d93) (w 0xefa1dbc2bd076d 0x40412b46cb8706 0x121636384848d9b 0xb3406c862b06a1)) (q (w 0x2a406b46c7809a 0x1b4619883268d9f 0x12241e384970959 0x1b560cb83d48da7) (w 0x492148c291077d 0x1b661f586d78756 0x1b641ea818f0dad 0x4f41c2814d050a))) (q (q (w 0x15141bb837d029a 0x1b5e1ab85730af6 0x15bc21580dd0499 0x83c11680cd0426) (w 0x2ac2b685090d82 0x11a424186d10166 0x130425f84c30996 0x160c2c283310822)) (q (w 0xf8c1f382f505e2 0xf4c2bb828507b6 0xc0c14483070a4e 0xfc1d185750dae) (w 0xe6c15082a7006a 0x15cc2bd85450742 0xfac0ce403586ae 0xd41e983d902c6)))) (q (q (q (w 0x120e005854506ae 0x130606b86670379 0xde2241c4830af9 0x49409884c3870e) (w 0xd41e9815b07d6 0xd62bd854506ae 0x15f2265c2cb06a1 0x59201ac483006a)) (q (w 0xf641d0863302e6 0x199e1ab857c8907 0x15142b980350906 0x9fc2b980350552) (w 0x120e11c8508806b 0x1b0619883330b0a 0x13a223ec47d04e5 0x4cc26146d7813e))) (q (q (w 0x46c36c46db824a 0xd5c1e983eb0db6 0x15ec2a280350afa 0x1b6604984e8806b) (w 0x1022228c62d08a1 0x58c319462d871e 0x193e327825a8db7 0xffa22cc47108b1)) (q (w 0x86c10144718396 0xd3c31580d88dbb 0x1b7e1d482848c57 0xd62bd8573006a) (w 0x13a2370c0f10a4d 0x3c4075856f0c9e 0x193e2bd854501ba 0xe2c1bc814b0819))))) (q (q (q (q (w 0x1b9609883788dc7 0x11dc13946e78716 0x1ba61c1840688ef 0x15ec1d482db0509) (w 0x108201ac0350ae6 0x11ec13946eb87c2 0xf640d683f888f7 0x12d41fe46ed87a6)) (q (w 0x1bc616783bc8ddf 0x2cc05584830ad9 0x122624b84888907 0xaa2379c07f05ed) (w 0x1bd61cd83990082 0x15bc21581d50db1 0x189e313824c8857 0xcc436cc4210b09))) (q (q (w 0x84c12a46f78656 0x1bee1bf83ba8df3 0x1bf6104816f02c9 0x9fc02085730551) (w 0xd41ab83990cee 0x140420a46ff8afa 0x15bc10b82010e03 0x4940ac82550ada)) (q (w 0x15ec2a2838b080a 0x6b40c283db02a2 0x1b8c0cc813c8e07 0xde401182ff002a) (w 0x1bb4198870306ee 0x1bf41e984270b0a 0x151433b83d90082 0xa142ba82b30aee)))) (q (q (q (w 0xe642bd85730dfe 0x15162be803506ae 0x36237ec3830771 0x78420546ff809a) (w 0xd6e137835a8e07 0x6821acc11306b1 0x43409e41a18222 0xfd61b683f4827b)) (q (w 0xd721fbc36d07ed 0x4440cf435d8226 0x5960878164833f 0xaa20b3c10f02cd) (w 0x4340a042a984d6 0xa36134828c8283 0x6721f9c36d07e5 0xdb431b419d8222))) (q (q (w 0xfe61b683f88c6f 0x18fa0b4c10f02d1 0xbc420e463f8222 0xe061b08380883b) (w 0x6221b2c36507bd 0xd8c1d241098212 0x42e08583548313 0x2152c2630549)) (q (w 0x111408a4001885a 0xe96223811486ab 0x9ca08ac4490229 0x11e413943df88ea) (w 0x10b624b843684e7 0xf7a1d2c4bd0749 0x12cc08a43df897a 0x10de2598476822b))))))) (q (q (q (q (q (q (w 0x11ea139c4a704e5 0x11940004445891a 0x43608680148003 0x5208cc1190029) (w 0x43c00a41138226 0x4460888014821f 0x52223c54f0029 0x156c00a44498a4a)) (q (w 0x11d62b0801488cb 0x5223bc5070029 0x157c00a44798aca 0x1e0038124802b) (w 0x492006c00d0249 0x154409240118022 0xd7c133810a824b 0xd6613783588217))) (q (q (w 0x10721aec36706b9 0x9bc089435f86da 0x107612f84468227 0x1122092c5cf0249) (w 0x174c23244478a62 0x11962ec84748893 0x11e223ac51308ed 0x175c00a44778bb6)) (q (w 0x11e61178670802b 0x1b7223dc0ef0d8d 0x70431f448d815a 0x3400381108383) (w 0x129e15e83bc892f 0x36209fc13f0391 0xba436144b3890a 0xf5417583d8897b)))) (q (q (q (w 0x141e06c852685d7 0x962289c3e30dd1 0x1c3404525847e 0xf5a2a7c00d0022) (w 0x156e0c2855185aa 0xa922afc1cb0df1 0xa96192832705b2 0x15f22b0c3a30821)) (q (w 0x75436b45658dd2 0x7562b781cb0856 0x15fa00ec01d0219 0x1114251442b874e) (w 0x12741c044a38312 0x9622ecc3a50b9f 0xf7436c46718456 0x6dc213468187b6))) (q (q (w 0x1b1e0db83f48d87 0xee2369c6d30645 0x121c31283fd06fe 0x109a36bc323090f) (w 0xe62363c4210d8e 0x5941cd46d98566 0x14241e786c1048e 0xcac19986f7084e)) (q (w 0xa8415886d68d83 0x1bd41cc82a70d82 0xd42a282d50cce 0x15d42c185730afe) (w 0x1b6437a42a78b02 0x15fc01a86670d46 0x16142b982a707b6 0x15ec2a742a78b02))))) (q (q (q (q (w 0x199e1c383ba8a9f 0xef2360c2470a9e 0x1b5e37a83990562 0x91c2a786670af9) (w 0x1b1c213850907e2 0xf0c19583330dee 0x1b02333c5770856 0xb1c1de46c187e2)) (q (w 0x124436ec34b0db3 0x120c29346f98cf2 0xf1c382c3db0846 0xd2c1a9848f0956) (w 0xc9415082bf0732 0xff21e3c57f0646 0x1bee1d385830df6 0xe9c24986250e0a))) (q (q (w 0x15bc07b85068e0b 0x15b411c822f0a12 0xe742118151040e 0xa8416183db078a) (w 0x10d431283270df6 0x126424987050886 0xe9c37c83c70dba 0x16142bb86670afe)) (q (w 0xa9e2ba8577054e 0x90c0ea824d0add 0x1b1c21382f50426 0x142419585830dee) (w 0xe041ff43c78666 0x153c0ea86250286 0xfc4121824708d6 0x1a0421383c705ea)))) (q (q (q (w 0x15fc1d386a30d8e 0xccc1ef8509093a 0x15e4195832f068e 0xf0c186830f0ae2) (w 0xcf414241d58b06 0xd1e21382f58676 0x3c4284856f0486 0xf1e2bd857301ca)) (q (w 0x149a235c6d9069d 0x142224ec3a7078e 0x15cc0558483068e 0xb0c06c45078af6) (w 0xe9c28383270ccf 0x12a424c84430afe 0x11ac283c527091e 0x7542bf83a7093a))) (q (q (w 0xd436b41d58aea 0x15cc2be857f06ae 0x75424ec581006b 0x7562c28577054e) (w 0x1af2153c42b0b09 0xadc1de442b85da 0x10ac14286c70d03 0x15ec2b983c3054e)) (q (w 0x7560ea849d0b0a 0x1b3421181e907e9 0x149c078856f0486 0x9ec13e86c70682) (w 0x13a42c281d5074e 0x11c2153c5830622 0x15bc1dd825d06fe 0x5b40c4425d81e2)))))) (q (q (q (q (q (w 0xa92215c411082a 0x622152c0d9002e 0xe141bb41898942 0x6b410644718512) (w 0x29c211856d07ea 0x149c37f84830166 0xee422182d109a6 0xd3c13e83850932)) (q (w 0x16141d382a703aa 0x141c1c283ba854f 0xf0c15380dd069e 0x15fc2c283a70afa) (w 0x2ac2598326854f 0x75407f85090a4e 0xb341dc84d3070a 0xb1c1a482bf0582))) (q (q (w 0x15f42c283a7054e 0x160c18884e90afe 0x120e3278526854f 0x142224ec57f0756) (w 0x39412e856f047e 0x1894241852701e2 0x9761ee849d098a 0x84c12c86e10add)) (q (w 0x9761ee825d082a 0xa9605982a50c45 0x1112241c6670da1 0x42c37a849b0556) (w 0x8340c283c906a6 0xa942b68483014e 0x10541d182130a4e 0x12a4255866b0822)))) (q (q (q (w 0x126424784910886 0x15e42b9825d069e 0xf742bf85430ae2 0x8d40f1854e84bb) (w 0x42410681c50346 0x142400080890ad6 0x2c4041856d030a 0xa941e480a70156)) (q (w 0x12a425580d901b6 0x10ac26484bf0886 0x42c36982d90a4e 0x11f4250844f0936) (w 0xb2421b8273088a 0x15e41a482bf0582 0xb12000c5430ae2 0xb541908309050e))) (q (q (w 0x61406d83cb0106 0x3fc269820d009a 0x15b405380ab0a12 0x84c29382a50906) (w 0x12a4255866b082a 0x123c248844308fe 0x97406e834f0932 0x15e415383dd0002)) (q (w 0xc34187830b0a86 0x62c1831109d2 0x15fc084c3a70775 0xe141e385068217) (w 0x15fc1d385270216 0x962085c5850afa 0xe140ea425d8486 0xd3416380dd0772))))) (q (q (q (q (w 0x161408583a70696 0x42e000857f0afa 0xb5c0a483df0b9d 0x189419183fd0802) (w 0x75625f84c50952 0x121c21b82d70645 0x104421583a30942 0xafc16582c903aa)) (q (w 0x10aa0eac3dd058e 0x127c252838104e2 0x5b40a481a5085e 0x104420a83fd0802) (w 0x1244249866b0c4a 0x42c1ee81d50696 0x160c2a185710af2 0x1b0421340018002))) (q (q (w 0x15fc1d386c70842 0xccc2c285090afa 0xf0c000832b0662 0x42e14483768003) (w 0x15f40b6c35708e1 0x42c0857f006a 0xef414c83ba8003 0x6961ab86ec806b)) (q (w 0xf4a0eac3570731 0x9ce1f3827185b6 0x962143c3e907a9 0x8ec00642998206) (w 0xa9e081825a854b 0x15d2155c3ab03a9 0x19441a640018002 0xde216cc41505af)))) (q (q (q (w 0x1bd2190c37d052a 0xc8e1ab81d50566 0x84410781ab033d 0xa5c14e8644833f) (w 0xa7605b820e852f 0xe141ad416382c6 0xd261d386450dea 0x15da1e3c1970385)) (q (w 0x78412a40018002 0xddc011813c8797 0xe3414243df86f2 0xc5c18982848857) (w 0x42e1c4810a8627 0xc7618f831d0509 0x96a18fc2c70d95 0xbc435c41f383e6))) (q (q (w 0x188221bc3830dd2 0xeea222c2ed056e 0x41d3844f8706 0x11fe1d6828488fb) (w 0x153a241c2170499 0xfbc1dd81f50756 0xe0c37486b9081a 0xeea243c57b0afa)) (q (w 0xe0c37483db0ac2 0xc7c1a7449b8b0a 0x3ac24d84c7092a 0x15dc243857d09d2) (w 0x161419880010a4e 0x15f423e85770aea 0x11f633d8000863f 0xeea18fc31f0afd)))))))) (q (q (q (q (q (q (q (w 0xc4c1c1857f0752 0xc7c00085730af6 0xbec2a2431f8afa 0x105217dc6290526) (w 0x564105445588aa 0x85c2b68487832e 0x13a407d84550426 0x7940f3856f0a9e)) (q (w 0xf7a0f3c1cb03c2 0x65c106449b8dc6 0xc7c17d857c893b 0xf5a17dc47d0afe) (w 0x79a250c3e50326 0x103424d83db07ca 0x15f42bf83570dd2 0x418f833108fa))) (q (q (w 0x79e2c282fb0aee 0x15d223ec04500c1 0x8e41a041e783ce 0x12961f086eb0846) (w 0x1592255c3b30845 0x79c18f82fb07c2 0xd5c08540018002 0x79e0b981648217)) (q (w 0x60e0c183a50899 0xef217dc3af0845 0xf7420a431f8756 0x113625a834c874b) (w 0x1ada259c27d0681 0x1bbc1a844b58566 0x134e1ee865e898b 0x812274c6330419)))) (q (q (q (w 0x21436445078caa 0x150e1f484228a13 0xc921fbc2ef07ed 0x57c1084545815a) (w 0x9340d384148ac3 0x6ac10841a7843e 0x342a3421f841e 0x151e00385930022)) (q (w 0xf4a2b2c3a70779 0x5ea173c2ef05ce 0x2cc23d456b80a6 0x15b60b0817888f7) (w 0x5ea2b9c15f041d 0x37412c457586e2 0x15e609683788aef 0xe841cd82b50551))) (q (q (w 0x151e2c985468afb 0x95a2c1c1ef04b5 0x164e11d858583d2 0x34a2e7c23b04ad) (w 0x502035c0d100d6 0xf941ea4141829a 0x4b40bb46218326 0x83c037820a8c8b)) (q (w 0x3d607a85048c9f 0x92a328c2b105a5 0x1b4088465f8356 0xf4c0d6819c8ccf) (w 0x5740cf467b87b2 0x1ade09b81c6833f 0xddc1be814d0279 0x4fe09f81c4827b))))) (q (q (q (q (w 0xe62350c6a10405 0xd020f3c3a103ce 0x1ae62128423057a 0x6ea344c6890c11) (w 0xe0c1bc41bb830e 0x1b0634586de8d7b 0x672363c3e10da9 0xacc0d5839f0412)) (q (w 0xe7e1d684210846 0x1cc1cf826d0625 0xeb61f083d507a6 0x48c1b584a50339) (w 0x1cc1cf82e7075a 0xb9e1f083d507a6 0x125c1d782370845 0x101c31f81a906d2))) (q (q (w 0x1cc173840b0d8a 0xf841ea83d304da 0xe6c15a83a085cf 0x14b407784d4873f) (w 0xbe41e943ad8b72 0x12961d5839a8843 0xe84107803f0551 0x5641cf839b02ea)) (q (w 0x18fc36281a9092e 0x9b41ea80730816 0xf4c210840706d2 0x19c07683ac807f) (w 0x1c232415981ba 0x152a210c605001a 0x11962d3800d000e 0x1c087810d02ed)))) (q (q (q (w 0x7226ac125001a 0x760bc8177006e 0x72232c01108c9 0x4426a463f8c9e) (w 0x18fe31f820e89ab 0x14dc26a86c982a6 0x3422346cd8a62 0x14dc0088537000e)) (q (w 0xf5417586368da7 0xefc15c86928c6f 0x113420046938776 0x11360d7820a8803) (w 0xfd236ac14b02ed 0x6a422643f58d5e 0xfce1fa83f2889b 0xfd619883330a45))) (q (q (w 0x1abe09083ab0725 0x13d2169c27f05a5 0x72236bc5ed0622 0xb341a846dd826a) (w 0x145419c85ee8dc3 0xf8421143f587ea 0x19415d80488dd7 0x19ac23142bb80c2)) (q (w 0x1bbe0af857c88c7 0x1a322a8c3db0aa1 0x7c412d468d87ea 0x1bde095856a8deb) (w 0x1be60298051088d 0x1bee00d802102f5 0x71c0e186678cce 0xbd415b83408e0b)))))) (q (q (q (q (q (w 0x47c366470785e2 0x1292366c1750236 0x9f4169470982ae 0x1c2e0b9817685a7) (w 0x1b540bd803902cd 0x272386c14b0236 0x8bc12a470f8052 0xe9c36186a28e23)) (q (w 0x108c38384268d87 0x1c4e1d980348e0f 0x1a3a38ac37102ed 0x12a429d83270542) (w 0xccc056834f091e 0x14b429a853301ee 0x91c120852b0a0a 0xb1c3898707046e))) (q (q (w 0xa861d985370a62 0x14ea389c3a70845 0xa1238bc67f0212 0xcc4299471985a2) (w 0x67400581e68e37 0x1b4c0f3c131025a 0xf4c1ec83e50db6 0xde238ec3570a62)) (q (w 0x79c1bc471f8716 0x5cc36d86d3070e 0xd5c29881d50742 0x130e09684c283cf) (w 0x1041ab86d302ca 0x109c13f86ec8e43 0x1c840b783230552 0x14dc2988073032a)))) (q (q (q (w 0x656020839706ae 0xe5e36981570a4d 0x1040ca828b088d 0x6541458632832b) (w 0x111a0cac0410a62 0x1c8e145872185be 0xd5c020819507b2 0xd5c25286d2832b)) (q (w 0xde409685268e4b 0xf4c1f58725070e 0xe7c144828505b6 0xd5c29b8531032a) (w 0xf4c1f581e6832b 0x79e1ab82eb05b6 0x14dc29880030dbe 0x1bb236fc19503aa))) (q (q (w 0xa2c39181e708fe 0x7541ab85370a62 0x65614486df032a 0x1c720f3c6e30da5) (w 0x1b4c1c583790046 0x6541ab81d502e6 0x8c0cc844688ff 0x1bf2011c37907be)) (q (w 0xe7c23f82b1056a 0xf8c29b8531050a 0x6661ab819507ca 0xd5c08d87090045) (w 0x664149838903ce 0xd5c1f2872307b2 0x1c8c1e94023832a 0xf4a011c3570046))))) (q (q (q (q (w 0x10320ccc3570606 0xa4c1c48321037e 0xe7c0cc83e3050a 0x63c37386d302b6) (w 0x65401185370a62 0x1b34369419986ae 0xa4c1c486e30936 0x1b6c1cd839f050a)) (q (w 0x14c41f183e5033a 0x2c00183570a6e 0xfc0cc81950046 0x6660ca83570332) (w 0x14c41cf82890509 0xd5c0cc82eb0a6e 0xa1434586e283cf 0x56c0ea86d30752))) (q (q (w 0xbac1f281e70082 0x654011819907aa 0x8e1ab85370a62 0x6561d483850509) (w 0x4f4369818f05d6 0x1040b0815b03aa 0x53429b85310006 0x8c314835706fa)) (q (w 0x1cc09c844682b7 0x18841e983d502ca 0x4e40b2419987ca 0xf540398193088e) (w 0x4e4390407387a6 0xfac1f486ed0a4e 0x14dc08f819900e6 0x56c011835706fa)))) (q (q (q (w 0x56e15083bc80e7 0xdf40a68073072d 0x1ce011862906ae 0x65436983eb04e1) (w 0x53429b8531094a 0xe6c011862906fa 0x1392011c35700e6 0x77412d40738622)) (q (w 0xe601c81768333 0x71c0e1806d0341 0x75614683088343 0x79e11f823b0da5) (w 0x5ea138c1610c71 0x7ac36940398072 0xbbc360429383e2 0xa8620686930812))) (q (q (w 0x14d215ac14d02f5 0x3b607684d101fa 0xd7207ec3f10509 0xdac1db42ef84de) (w 0x3b607683ac8643 0x160a1aec1010b25 0x9b425a4397820a 0xede0088496875b)) (q (w 0x6521efc0970db9 0x1a0c376419586d6 0x11fe08d86ae87e3 0xaa213ac2750691) (w 0x1061cc839b0082 0x67a1a4c125076d 0x9ec13a419f8016 0x17ec072852284eb))))))) (q (q (q (q (q (q (w 0x11962d38464876f 0xbae17583f907a9 0xfe60eb823d04a9 0x59a24bc2cd09c1) (w 0x126e0bb803902e6 0x129626a81d704a9 0x12d60ee81d709a9 0xeea293c2b10551)) (q (w 0xdac02045938936 0xd9c31cc2810c43 0x7740eb854e8d5f 0xda41b583ba8d83) (w 0x4dc09483928d9b 0x1b6e01e801c8727 0xe9236ec1e704ad 0x4423b46df8436))) (q (q (w 0x11de3048007001a 0x5da0adc3b302b5 0x8a426a460982ae 0x24c0e246e38456) (w 0x1bb61ca83ba8dcf 0x12aa31bc1970c6d 0x12d237ec3b307e6 0x4408944b586ce)) (q (w 0x1c761b38007001a 0x432390c18b0691 0x8a412a47238022 0x1c9e0af863e8e4b) (w 0x712394c1970415 0x860cb83c70042 0xdea395c3f30845 0x70a396c3590516)))) (q (q (q (w 0x154420a472f826e 0xfdc2064551864a 0x1cc60af864487ef 0x6f2399c1f10811) (w 0x1b5438e4735830e 0x79438e444d889a 0x7dc20541db83b6 0x3400884e683cb)) (q (w 0x7de27c800709f2 0x4400680070029 0x4a40e344e78c06 0x54c32741c783c6) (w 0x44003810e89f3 0xbae38e82ea8e6f 0x139a39cc0a90a29 0x1c38e810f0d3a))) (q (q (w 0xfec3448011001a 0x95411e8241024a 0x1cee36680068d3b 0xe3c12a841b0775) (w 0x1a741c787330d3a 0x1cce05987388d3b 0x7ac1d383b309cd 0x82a39cc69d03e2)) (q (w 0x1b3426a473d845e 0x7ac2a7c54f0e7f 0x5da3a0c69d03e2 0x12aa3a1c12702a2) (w 0x90434e83bb080a 0x1962202c7390e82 0x1a760068011000e 0x1ce605680b30a09))))) (q (q (q (q (w 0x136a3a0c0ab0a19 0x1a72073c0e701d6 0x1c224469d8be2 0x1d162ff800d0022) (w 0x10823a3c23d04ad 0x64c14344218022 0x234048810e850f 0xa6c02e802a8e93)) (q (w 0xdb41b484068057 0x82c0df817680bb 0x9b413c83f08537 0x65c1eb436d84de) (w 0x1ad608f86b487e3 0x1c2a3a5c507064d 0xc3c265474d826e 0x1d3e01d856c8997))) (q (q (w 0x1022342c0510d09 0x4b438f47518706 0x4540c4471f86ae 0x62621881ba822b) (w 0x154633586790aa1 0x19e61f281eb0815 0x11ca044c0890851 0xb940348017051e)) (q (w 0xd3c20a82af005a 0x30406c80d7069a 0x10cc24a84bf0186 0x80c230845b085a) (w 0x5e10d80a90672 0xb60d581a904a9 0xbd2034c3870211 0x2a61d98427006a)))) (q (q (q (w 0x1262060c7430401 0xf6c35140c38d7e 0x30606081ba8403 0x6ee0a781090e19) (w 0xd3c24c84430dfd 0x1a2c15e82848437 0x110c318428f877a 0x21e0438088855f)) (q (w 0x95a044c30f0695 0xbb4147425783d6 0xb960438354851f 0x198c19880b30aa1) (w 0x55c1ce43398166 0xefc1da842a8697 0xb3c38c4355877a 0x199a1aac355076b))) (q (q (w 0x4dc35b81c30072 0x6cc0d784228853 0x10b601c87048857 0x11ce01c816702ed) (w 0x1ab22a8c14f0dc9 0xb8c1b2466785a2 0xefa171c3ff0806 0xd1a168c38505a2)) (q (w 0x6bc0e143478cce 0x53c1dd44038356 0x68609481a08ccf 0x932150c2a10775) (w 0xcc42f646ad83a2 0x4d421646b78c3e 0x57414e41358012 0x3408681c8853b)))))) (q (q (q (q (q (w 0x1c840928011000e 0x1b960bd80008d7f 0x6060e6818104a1 0x10520e6c3630945) (w 0x8c29c44158662 0xe2c1bd40238a76 0x31c062820c8717 0x73c35884ee8947)) (q (w 0x4940068736839f 0xfb40f6840a8d63 0x4400680b887db 0x78c0ec86be8173) (w 0x181421041e3838a 0x1c74358839a8843 0xe461c883be8d7f 0x34382c10d0385))) (q (q (w 0xd04332470d800e 0x1362332c2810506 0x150238cc4e10662 0x2e4108471b8e36) (w 0xe0c20640b98d62 0x9bc13483768423 0x2e61a480b8881b 0x8d410781710195)) (q (w 0x1c361a4870c82e3 0xa32382c1110e09 0xe15483090006 0x78a39bc237090d) (w 0x52c1bc41e3832e 0x121c0f1414f829e 0x226165808883c7 0x272165c3a90de1)))) (q (q (q (w 0x1192378c2ed05e6 0x17a2232c247048a 0x143a3a9c61b0662 0x2dc2a6475581ca) (w 0x1d66072850c8eaf 0x1d6e120823d0e39 0x133e07280ef099d 0x15021dbc3b70a81)) (q (w 0xbaa3aec5b10c62 0x8a42c242eb8692 0xc2e18583088b0b 0x1c3609280110e19) (w 0x13423afc10504b5 0xef207ac4cf01ea 0x18e4358446388c6 0x145a267c71d0afa))) (q (q (w 0x3ac27740e181c2 0x3ec27244ef81e2 0x1c2aa40fb81e2 0x138a31cc011001a) (w 0x1412271c0eb01ca 0x3ce27184e501e6 0x16ba271c5e50c71 0xc4426645e58622)) (q (w 0xd341a782cd09be 0x140c188861e8c73 0x17962f284ec8ec3 0xd441a68331092d) (w 0x18e41988760892f 0x40c37a4497892e 0x3bc07c84e48deb 0x134407584cc81f3))))) (q (q (q (q (w 0x8ac24340f981f2 0x1c6436b86e0890f 0x17ba24bc639092e 0x2cc2f744cd8eba) (w 0xadc19f46e18b62 0x1d7608185248e33 0x4fa152c23f0549 0x1c8a09fc349000e)) (q (w 0x4960068125000e 0x4fa17dc24105f5 0xe1c349413f83ba 0x22c0c6411b8236) (w 0x1b3c31185148117 0x125e2478496831b 0x119200cc0190055 0x47c37e402b8472))) (q (q (w 0x4561b1811488cb 0xd5200bc0e5002d 0x48405443558242 0xa8636682a08153) (w 0x1c921b1c35707a5 0x1b3414746cf83ae 0x2a612380a8851f 0x1d1a0b9c1730d61)) (q (w 0x4fc38846fd83ae 0xf4a09fc22f0ce6 0x8a423b471184da 0x19f421442298456) (w 0x38429a467d826e 0x1cfa070c0f509b6 0x3d60cc800109e6 0x179a06fc0df0a2d)))) (q (q (q (w 0x156c2a247238662 0x151622d84a90406 0x95208ec11d0341 0x77421441a1847e) (w 0x173e0eb85ce8ab7 0x96a36fc3350dbd 0x1ccc29941df83be 0x1442b647258e72)) (q (w 0x13bc07d852c8adb 0x44c31b870481f7 0xb5c20a474786da 0x2d43ab42d78662) (w 0x143e29680e50a1e 0x1d5e03b80ff0135 0x323aac7550a59 0xb6c1eb4763804e))) (q (q (w 0x1d9e07f80ca8ecb 0x1d5407b80f10a09 0x16f4078853881ef 0x1da607884468eab) (w 0x143e07b850f016a 0x23b4c7690a99 0xacc154476b82f2 0x1dbe10b84548edb)) (q (w 0xb623b8c12902ed 0x10e424b42d987ba 0x3dc05b850e892f 0x1dce25e833e8a1f) (w 0x1dd629b80f10b75 0xce622e82170671 0x323b2c3e70ec9 0xdac1dc415582aa))))))))) (q (q (q (q (q (q (q (q (w 0xa5414643b986d2 0x8941ee8454852b 0x9b4009867a844b 0xe9c020477784de) (w 0x1cd422986a88ef3 0x81422d869488a7 0x1dee24d83bc8d2b 0x1c62192c0b30649)) (q (w 0x39c29a477d85a6 0x16fa073c0f909ee 0x16da07cc5f501e2 0x14ea3bfc53301e2) (w 0x8ec12b478181f2 0x18f6026863c84af 0xcfa310c3670c41 0x12423c1c27b04fa))) (q (q (w 0x85c166834f08c6 0x118e2f085b709b2 0x1bfa234c4690905 0x17d426e83390876) (w 0x118c01185bf0166 0x118e195877d01da 0x1a4a26cc1370ef5 0xd561c1851306aa)) (q (w 0x186419c81d108d1 0x1a52234c5f50b2e 0x4dc0e5817702a2 0x430784690852) (w 0x8c07c80b3042e 0x183c1aa85e90b7e 0xaf43b9435588c6 0xf5a231c32306ae)))) (q (q (q (w 0xba417884350cc6 0xaf420b833f0992 0x86a234c32b0746 0xadc253421b859a) (w 0x11a4248846a894f 0x2cc19582170672 0x17cc2de85e701e2 0xce61aa84630a72)) (q (w 0xd5605985070649 0x11a636585130e31 0x31c25e84b504a9 0x11fc25380f5067e) (w 0x1a42235c3430002 0x1d74080877d09b2 0xb438e85250342 0xba417884bd07ae))) (q (q (w 0x46c2538469067e 0x11a61a1860f0002 0x756002806d03a9 0x7540ce870308d5) (w 0xba417883d7005a 0x11a423184a7067e 0xce60ff83390f06 0xce430d84630c29)) (q (w 0x11a616f819c8673 0x11a20e0c06d0381 0x102c1e983d503d6 0xd742b444698e06) (w 0x1114147446b872e 0xce417c8683051f 0x145c07185348673 0x14ea25ac0f70b72))))) (q (q (q (q (w 0x10a42cb4325864a 0x119c12681cb03a2 0x129c14282f10a8a 0x186426e821505a2) (w 0x42fa821b0a3a 0x1ce419585bf0046 0x85630783390cca 0x180c26e82d105e9)) (q (w 0xce401180b30436 0x183c19585f5042a 0x136616880ec842b 0x141e03b808d0139) (w 0x1dd417a84d90c1d 0x85425a83390bea 0xe9c01a42158bd2 0xaf4139834089b3))) (q (q (w 0x17cc191c32306ae 0x5b42f945458672 0xce42f8854505ea 0x9ec259416d842a) (w 0x84c0c280c284f7 0xb1c3838765069e 0xe9c25383bd0682 0xce439c827b0656)) (q (w 0xce419186650bce 0xcec26c82848187 0x151619e84b38c42 0xce410a816d0186) (w 0x5b602887688187 0x85406185450969 0x70432540c38672 0xf8437441c1860a)))) (q (q (q (w 0x15162538340842b 0x85610a835904e6 0x854139c38d05e9 0x30c1f0840700ba) (w 0xeb400142158672 0x10ac35f868f0566 0x9ec19183a70dd6 0xf84362805d0896)) (q (w 0x101c0e0821504e6 0x30c1f0844b00ba 0x81a001c33903fe 0xdd42c942158cae) (w 0x674036830906de 0xd0425e8765005a 0x1b60ff8001094e 0xd6433d81d507b1))) (q (q (w 0x1b613d81ff00da 0xc03682e90a89 0x7540ce406d8672 0x1c1c1748765047a) (w 0xe9c25383bd0682 0xc0ff806d0646 0x1b613d83390cca 0x123c16a84a90649)) (q (w 0xb42fa863907ae 0x374081810107d2 0x2a412c81bb09aa 0x90c19582550d9a) (w 0x7fc19c800300da 0xbd20cec5e90002 0x12cc0ce41bb89b2 0x1b619c806d067a)))))) (q (q (q (q (q (w 0xd2438587070ef5 0xd642ad81370eb6 0x129c1a084bd0eca 0x413d866507f2) (w 0x20cec33903fe 0x4240ee814d085a 0xef402087070eb6 0x19940ce84a7074e)) (q (w 0x1b4001827b0672 0x1b3405484d4829b 0x412186ab07f2 0x53403680030672) (w 0xba40e0830880db 0xaf41c4836f050a 0x1d6c17d86eb06b2 0x1b1423481eb0e3a))) (q (q (w 0xf84225805d080e 0xce40ff800300da 0xc17685448007 0x19cc34582f480bb) (w 0x17419c80c30486 0x180c17a406d8006 0x1b418b833900ba 0x188417a40c38006)) (q (w 0xc5c061805d067a 0xe19c800300da 0x17613b8279067d 0x17420c83990bad) (w 0x9bc136826b07a6 0xd22001c00300bb 0x83c036c19302a6 0x30e06280c70946)))) (q (q (q (w 0xee41df83870b56 0xa7427440c58efa 0x53600185aa818f 0x1b6107806d0419) (w 0x94406d817f05c9 0x110c33581a70302 0x2c424c849108de 0xb34026821b069e)) (q (w 0x186426e859703a2 0x17d42ea855d0c02 0x5fe19585bf0046 0x1d1c35a815d0899) (w 0xf1c04a80930c6e 0x65c09b83df0392 0x6040bf861a8303 0x5fe3be86cb029a))) (q (q (w 0x720c0c1390ad5 0x2de05b80b5021e 0x82408782df07ad 0x67609686450072) (w 0x8d4118835f09ce 0xc8422780b7018e 0x60405b80c7046a 0x5fe1a1814d02fe)) (q (w 0x67426a87750d39 0x8d4190844f06be 0x60405b80c70462 0xd0c0a6817f01da) (w 0xd120bfc0010bd2 0x43a09dc13b012e 0x1ca424e803d016a 0x5fe0bf860e833b))))) (q (q (q (q (w 0xbac3ae80c50a49 0xd64289802d0236 0xbc425e82ed07ae 0x1b34253833f05d2) (w 0xd0c0bf80010006 0x5fe096838a818b 0x69e145813906f9 0x18cc05a810f0415)) (q (w 0x70a063c29d018e 0x4c60cb81db0262 0x43a0e0c13b0339 0x118c2d441d582ba) (w 0x18fa105c003018a 0x19d2136c24d0426 0xefa139c2bd0566 0x4340a080510efa))) (q (q (w 0xd240bb81790256 0xf5c0c9819b08fe 0x188417482f107e2 0x57c2318273067e) (w 0x436000820b018a 0x4ae1408283067d 0x50617482f107e1 0x30c38e801d02e1)) (q (w 0x12841eb86c50336 0xba417982f1097a 0x57c139833f0626 0x1b140f240c38256) (w 0x4ae17482f10942 0x16a41a180c30001 0xc062810d08c6 0x30c19185a88187)))) (q (q (q (w 0x30c0dd8003029a 0xe001814d0b4e 0xd043b286850c65 0x86c26e8181094e) (w 0x17d42bf851d0156 0x12d4061832b0046 0xe431940c58006 0x20c18480010516)) (q (w 0x2f431a81bd024e 0x6142f681d108ce 0x18941c082e2817b 0xd3c25b8493061e) (w 0x127c25882c706ca 0x50c1c3842f077e 0x88410e84ab09c6 0x64c05e824d0426))) (q (q (w 0xba4178876505da 0x744253834105c2 0x14542f685b70bc2 0x12d406285e30aa6) (w 0x30c20783c30656 0x2f630785970006 0x19d4169856d0551 0xd0400083a7077a)) (q (w 0xc062c0c3094e 0x3c429f40bd817a 0x3c4294410d8bf2 0xe1439641438b22) (w 0x8e40638139034e 0xbd43078001018f 0x2f400182390ce6 0xe9c33a41398186))))))) (q (q (q (q (q (q (w 0x58c154800102e3 0xc11c833d0272 0x1b9205ec0c3017a 0xe1c0a583bf00be) (w 0xd043b281930692 0x1a443398107094e 0x8bc12c822f04aa 0x183c0618003017a)) (q (w 0x9543648478820f 0x2f40838001045e 0x183a083c0c30006 0x19cc08382f5018e) (w 0x30c00180bd045e 0x8bc39340c78002 0x30c00180bd0002 0xe5421540bd818e))) (q (q (w 0xbb409540c7850e 0xd640bf8000820f 0x1b1417c82ff07a6 0x1ae411982370172) (w 0x41e33283e1020e 0x1b1405c82370d91 0x41c18d83ed0002 0x2f41f080030cca)) (q (w 0xbe432541078186 0xe7405c82090d8a 0x107c11982370566 0x4ae1f086b90682) (w 0x1b1405c82370955 0x4ac17482ed0942 0xc08382e706ce 0x101406180bd07c2)))) (q (q (q (w 0x194a083c0c3017a 0xf8411c86730626 0x8e433982f5067a 0x30c00180bd020e) (w 0x127401e8728817b 0x5340a08544820f 0xf7c000412b817a 0x65c0958239033a)) (q (w 0x4ae05e80c3029a 0x78c09780c703f9 0x1ca404b8021068a 0xcf411c8621033a) (w 0x30c0958003018a 0x25c09f4021817a 0x128c0e0819d0dfa 0x4ac243815f018a))) (q (q (w 0xc0cb822f0e7a 0x8605e80c30042 0x8cc11b81310e39 0x1b1c09d8113020e) (w 0x25e1f083f105be 0x76c22582fd0389 0xfc404b83590e6e 0xc1f086c7032e)) (q (w 0x17406180bd0042 0x1b7c280848c8007 0x80c28083a48043 0xb0c15f862a80bb) (w 0x364160834e812f 0x122c2548443091e 0x43a04bc097064e 0x2f60e483df012a))))) (q (q (q (q (w 0x1d441c183b307ed 0x12c3b540c3889e 0x31e1378710818b 0x41e0f881eb09a9) (w 0x4ae06b86230e81 0xd3a097c3950da9 0x113a098c2c9065e 0x7a421041398756)) (q (w 0x147c292825b03de 0x27422280668277 0x50600586da827f 0x10920a5c13706f9) (w 0x1c5c29f414d835e 0x5fe242832882c7 0x1a820cdc3830819 0x7d4324419d830e))) (q (q (w 0x5fc31841bb871e 0x4ac2d0417f8166 0x18bc383412b831a 0xac4020418d874e) (w 0x57c13641c18732 0x6dc0d583d68393 0x4a401c805483b7 0x9403241e38d0e)) (q (w 0x160c37141e580a6 0x6c04e41eb84b2 0x11c167806683e3 0x7f6116820e83eb) (w 0x9520a3c1470bb1 0x8c426a420383d2 0x85c3a5420b846a 0x186c19a851c843b)))) (q (q (q (w 0x16bc0e8859a8443 0x8e6055851c845f 0x38e2e180e30a41 0x19b2126c4ef0b71) (w 0x1292139c1cb04aa 0x8ac14d42778dc6 0x120a115c60d02a6 0x12213dc7350cc2)) (q (w 0x3fc387402f805e 0x27c14f86b281ff 0x16c04f409b8136 0x2d4065405b8142) (w 0x2d608280668143 0x14e42f980eb09f5 0x14d4074824c820b 0x17c2074c0fb09ee))) (q (q (w 0x184076424d8eea 0x8ac000428181ba 0xa1e36686e28507 0x95410480010ee2) (w 0xa6e0af839a8413 0x1c741b483790bfd 0x8240df81dd0692 0x1c320c5c2830316)) (q (w 0x183400086cf0252 0x17fa0dfc18b0386 0x62c0df857b0e5e 0x1b0432385fe8317) (w 0x62c1b3812106d2 0x77411582768243 0x4860c581210002 0x109c1fc800307e5)))))) (q (q (q (q (q (w 0x774216418b8846 0x18bc0b341bf8252 0x77401c8177085a 0x8f439f41678252) (w 0x62c12081670482 0x31c216418b8242 0x135409481dd023a 0xdac120841b047a)) (q (w 0x1aac1b584a48387 0x826090818b0386 0x8243a683af0c1d 0x149423b418b8316) (w 0x86a0ccc5cf0332 0x40c26f853f0166 0x17b4198819901ba 0x62c30f81210b5e))) (q (q (w 0xcc404b853e8333 0x16bc29080ad0c3e 0x39429f42098242 0x17b40cc85210412) (w 0x3740ef41998316 0x149407a41df81e6 0x77e06e81df01eb 0x77408e836d0859)) (q (w 0x77639f811d8252 0x8260eb802d0dcd 0x71210dc0b3012d 0x188c041822b805a) (w 0xd3424c844303ae 0x14e4016872e8483 0x1392120c24103ae 0x66412083110436)))) (q (q (q (w 0x8ec12a42418412 0x77c12081dc84ef 0x90609080010316 0x1d842a0847b09c1) (w 0x1a3407a835d0206 0x62c0ee82410662 0x9da07ac1210002 0x40c581dd03ae)) (q (w 0x20c09541038242 0x75c090818f038a 0x52415681148257 0x10041fe8411044e) (w 0x4ac2d683dd05b2 0x40c28680ab064e 0x110c2a481dd0346 0x19ac24784a90932))) (q (q (w 0xd3424986250922 0x77c07a85b10662 0x484000818b0332 0x40e09080f50a56) (w 0x3d408182090bc9 0x484000818b03ba 0x5dc09b85a881eb 0x407a85ab02ae)) (q (w 0x55c30741038242 0x4560bd8179026e 0x14ec095c1370c11 0x1d3430741498a72) (w 0xd3c163831f077a 0x5243188439091e 0x125a0a4c1150096 0x1a34266875d0202))))) (q (q (q (q (w 0x62c09081490662 0x52208ac1150096 0x40c08a852507ea 0x40c581df01ea) (w 0x5dc0ab85e881eb 0x40e07a85e7026e 0x17c328868f0c1d 0x96c0ba8035077a)) (q (w 0x5dc09b86a703c2 0x17e08183cb02de 0x17d2081c4290be5 0x17e02f85f30256) (w 0x1a740eb85cd0205 0x40e02f85cd037e 0xb6208ac1d70455 0x3d42f785eb0dae))) (q (q (w 0x1a340ed87030332 0x6dc18283010126 0xfe412a82130476 0x37408a81d70206) (w 0x78a08ac1d704b6 0x70c12481350dea 0x1a2438686ab02ce 0x138a095c3fb03c2)) (q (w 0x4ac0c580f5023a 0x454081805f0242 0x374279405f8002 0x40e1b5817281eb) (w 0x502045c1d90115 0x1b341474115801e 0x4863398706823b 0x30a095c361028d)))) (q (q (q (w 0x7a400340c3823e 0x8cc38e400783de 0x1a942944135846e 0x51e0e984008283) (w 0x32056c0ad0a2d 0x13da0a4c4cf0d5e 0x25a06fc0f301be 0x25a0b3c5e90472)) (q (w 0x55c1cf41738156 0xd5c38f82850292 0xf94357819b0216 0xec34f410b87c6) (w 0x15841e8803b8dde 0x62e000810b0b52 0xfc1a4844d0c59 0x15cc35d81ab046a))) (q (q (w 0x146c2d4815f0ac2 0x52c01f418f8002 0x63c1b183570606 0xfe35780010316) (w 0x62e0b081950ced 0xf540d386290222 0xd5c16f830305b6 0x16a2088c0c706c6)) (q (w 0x64c3aa818f8436 0x412016c023005a 0x17cc06e87550b06 0x18d433081c88327) (w 0x16542de812703a2 0x65c0fe8177030a 0x146c2d4815f0ac2 0x25c0b980a70166)))))))) (q (q (q (q (q (q (q (w 0x17cc00080230326 0x2cc2b085a8832b 0x7a412d4197814e 0x25c06e8755020a) (w 0x6543a2802d032e 0x1a8c23f86150662 0x44430985e70be6 0x40118003018e)) (q (w 0x1d540db8258818f 0x65404b874501ba 0x6662e985f30046 0x131400f86fb0615) (w 0xdfc15a8055079e 0x9c416381c1076a 0x5242b281930212 0xc36183a707ce))) (q (q (w 0x174c2f983db0d5e 0x1d140d68196803f 0x185419881950332 0x17cc2e9847f003e) (w 0x401186130bce 0x62c314401f818e 0xdb416f83030232 0x1abc1f583e9034a)) (q (w 0x5220c5c357034e 0xd5c0c587090986 0x7e00080c7003e 0x522063c10b0221) (w 0xf4c38482f90d8a 0x102409783ba8217 0x149c1ce4111871e 0xeac0ab863b077a)))) (q (q (q (w 0x42c0888148825f 0x19e43aa410b825e 0xf5c0cb82f9012e 0x1854198810b005a) (w 0x179c01180030d46 0x400f80c70be6 0x29c059803e805b 0x64c198809702e6)) (q (w 0xf941f081490c2a 0x179c2f9812f005a 0x4011801f018e 0x394292851c803f) (w 0x1b22016c0dd01f2 0x59c05985ab046a 0x42eb85e9012e 0xccc054851c807f))) (q (q (w 0x17a4016803f0ea6 0xa12016c5f50bae 0xe41d886330eca 0x46c144828b0936) (w 0xe1c240812d0776 0x2a61998172807f 0x91411e851d01f2 0x1b2063c3e9084a)) (q (w 0x29c05985ab0462 0x17a4000809702ce 0x3d407c406d8c06 0x139c063875300da) (w 0x175c2fa802d007e 0x7c30785e90c06 0x7e01180030002 0x8e1d481c10779))))) (q (q (q (q (w 0xfe27a80850b1d 0x2fc05d803101a5 0x1b608085248063 0x2ee002800b00a9) (w 0x24e0008093038d 0x31e06e80d10969 0x14fa069c10d0b85 0x8bc2c340f58282)) (q (w 0x8e01187788217 0x1d5a086c0dd0a49 0xc642834111811a 0x10b41ca86668237) (w 0x4a613781290ee2 0x33a03ac08d00e9 0xd7407040318062 0x40c1d0414181ce))) (q (q (w 0x23c38241038732 0x11f2045c1d90116 0x82047c053004a 0x85c2954021830e) (w 0x6c404e41678a5a 0x1ce428640a38146 0x62e39985a10156 0x1aa2017c02f00c9)) (q (w 0x10ec22e87350abe 0x5320c9c43d0862 0x1c541cd414d8366 0x9ac1d041958776) (w 0x1b2a0cbc15f04de 0x15320ccc44f0572 0x8120d2c08d0122 0x2cc19441ad8e02)))) (q (q (q (w 0x59409486be8363 0x158432f85728253 0x49438e86bc837f 0x8ec11f80108383) (w 0xcac36186b68387 0x63626c818c838b 0x39427f813b0b81 0x4ee06e80eb01e2)) (q (w 0x2cc28f820b0b59 0x2ae2c086050156 0x55c30883ab0329 0x2aa0e3c5810c2e) (w 0x15cc0af86110c8a 0x160405985ad0c2e 0x1afa055c5eb014e 0x18741d380690d86))) (q (q (w 0x17ac04b832b0662 0x184405586050276 0x14f42fb81c70c2e 0x40608085828157) (w 0x197209dc18d0ac9 0x4dc05e418d82be 0x17c32e81610b6a 0x15441ca8128838f)) (q (w 0xe40d481570692 0x6340e3867d02ee 0x17c2b781370b76 0x116421a80c08253) (w 0xcc410e40c1830e 0xcb4197866e82af 0x1d7412b81f6831b 0x64c06b41c78dea)))))) (q (q (q (q (q (w 0xef401a812081af 0x149c1b883c0806b 0x186434782710536 0x486107817502ee) (w 0x5c60b885270ac9 0x68c20b816b0305 0x5c430f824b066a 0x119c136824f028a)) (q (w 0x84c21d84390cd6 0x1c9c06c85ed025e 0x170c07181790096 0x1642ed85630c0e) (w 0x29c29f852102be 0x8a4398861280b3 0x1662ed80590e4e 0x87c309812108ed))) (q (q (w 0x57c309864502be 0x14c05b805881c7 0xde07180370bb6 0x176c01b80bb0039) (w 0x1b7200ec0e302be 0x1bd40e380eb0526 0x37407980e7021a 0x1660978000806f)) (q (w 0xbba039c0730a7d 0xf0c1ad40bb8786 0x4861e184ba81c7 0x9d20a2c3c3086d) (w 0xf0c0cf416b8786 0x60e1e1846482e3 0x2aa0c9c3c30e55 0xc055419f8556)))) (q (q (q (w 0x71e3bb80aa8007 0x2aa061c3c30185 0x150c055401f803e 0xa3414a82908157) (w 0x74411241d78612 0x10941d880fc83b3 0x34207ec123084e 0x104a035c06b017e)) (q (w 0x4cc1bd40bf8746 0x3942c840d18516 0x1642091c50b0a52 0x4ce275852901d6) (w 0x2e20edc0dd04b9 0x2e61cb86710b0a 0xd7429285830a8d 0x1622091c12301ba))) (q (q (w 0x4ce09981230286 0x50e2f483330a39 0x47e08f82370325 0x37432d82470969) (w 0x60c00184268327 0x1782001c1930766 0x1254354834f015a 0x2b6233846d08b6)) (q (w 0x60e0e8862707fd 0x17320a0c14101d9 0x64e004800f0ed2 0x914055816b0c1d) (w 0x46e009811a8157 0x2ac0b5c3a70f01 0x93417a833b076a 0xd1a055c0ed0026))))) (q (q (q (q (w 0x4c12280ab02d6 0x19a055c24d01da 0xe44008416b808a 0xed401480ab02d6) (w 0x3b412680e905ea 0x2ae19d801301ba 0x26c0f481ef0021 0x974055416b8026)) (q (w 0x39428c40ab81ba 0x2d20eec5f10a6e 0x2d61da82850052 0x2d4046807902d5) (w 0x2c009804900f3 0x77e1d8868082d7 0x77c0ee816b01bd 0x101400180dd01c2))) (q (q (w 0x3ca0b5c0ab096a 0x1240b5853500f2 0x101400181dd03be 0x2c05584b501c2) (w 0x29203cc0dd0026 0x32003c007004a 0x1d8a006c1e903de 0x3412980a5047a)) (q (w 0xbb41798007088e 0x2d4014802e800f 0x3cc00383b5050a 0x77403c85310a6a) (w 0xc06e80e103be 0x96a003c4b5080a 0x39423a400d801a 0x6c15d402f8cb2)))) (q (q (q (w 0x2401280b50de2 0x37c0068049005e 0x10140ef8003000e 0x37425a80e103ba) (w 0x1e0ed800380f2 0x3c407682d10b79 0x27400d86588013 0x56403280c90086)) (q (w 0x24074802901ba 0x64c14280ed076a 0xc19d833d00f2 0xa5c07c4009800e) (w 0x1c0c982850012 0xc19e833b00f2 0xa1414b853a8013 0xc19d8531067a))) (q (q (w 0x7c402b400d8012 0x19406480430df2 0xed4014800d00ce 0x1e406e80ed01d2) (w 0xcf40048531050a 0x1e00380030676 0x17c43ba82430ce5 0x14d2001c003000e)) (q (w 0x4bc0a4400781e6 0x3622883508013 0x48200dc1970e4d 0x962017c27d0712) (w 0x19541944049845a 0xa9202bc0b30d52 0x1b426a40658d9a 0x1b3414240678d9a))))))) (q (q (q (q (q (q (w 0x1e6366831880db 0x512008c6cd0021 0x1b3418940a58d9a 0x2d6366831c8157) (w 0x1c82064c6cd05e9 0x1b341c940f38d9a 0x48636686be81f3 0x5520a2c6cd0d61)) (q (w 0x1b341da41558d9a 0x4fe366813e82b3 0x82a083c6cd020d 0x1b3404d416b8d9a) (w 0x49636681248137 0x7020cbc6cd03d5 0x1b340e141c18d9a 0x4ee366813a8387))) (q (q (w 0x46a05cc6cd0171 0x160c033411b8d9a 0x3ac2d984f106ba 0x19a0edc0dd01e2) (w 0x682033c10106ba 0xb12080c1390d22 0x134166863d087e 0x53a026c26304c2)) (q (w 0xe1c1dd8645072a 0xa9c11d873f0343 0x40402684d70532 0x17540dc806709e2) (w 0x19143768578809b 0x5ac00d4101870e 0x98c0bf85c68373 0x2cc0ab417f84ca)))) (q (q (q (w 0x5fc06281510b8e 0x1342d981db04c6 0x1362ea813b0bba 0x1754026801b0b39) (w 0x8c43228148809b 0x16720abc12f02be 0x98c00f815700ae 0x13410985d504ca)) (q (w 0x171a026c5c70b96 0x13428880e50152 0x1672026c5710b96 0x15e12f81c90906) (w 0x2a635682130275 0x84c06482010305 0xeec09d84d906fe 0x98c0d84157874e))) (q (q (w 0x134297417f84ca 0xeac1a5404d8ba2 0x16740bf85c68307 0x1824297838701e6) (w 0x15c42e881370baa 0x162a0bfc04d0b16 0x6c62e8804d0cfa 0x72c02b81090bb9)) (q (w 0x14bc078817f0362 0x1342c5805f0b66 0x12242ea85710b96 0xf3425784ad08de) (w 0x7c1328267030a 0x25401c841c80af 0x4dc02b866907be 0x17442b8804d0b16))))) (q (q (q (q (w 0xf40198766809b 0x13c05880d88067 0x47c1198120807b 0xe9c034813b089e) (w 0x15e1f7806c809f 0x146a04ac11d03ad 0x17f42ac8539002e 0x36602685f30c2a)) (q (w 0xf601e80870319 0x47e377869902e1 0x5c6071860f0002 0x25c08280670ea9) (w 0xcc406c85390166 0x16a40c380230c2a 0x165430781710002 0xf206cc5e701c6))) (q (q (w 0x19ba01ec4cb009a 0x1340e64105809a 0x5e026801682e3 0x1a026c04d010d) (w 0x3940b9400781be 0x1714086846a810f 0x3c41db84e10a06 0x17ec2a080ef01d6)) (q (w 0x102c017805681bf 0x7ea017c0b503da 0x13ec12d84f30342 0x70a02bc00109fa) (w 0x14e429d82990202 0x79a05ac17b0df2 0x2d429c8299025a 0x26407480e7000e)))) (q (q (q (w 0x5b204cc00101d6 0x3c4295405380a6 0x3c42e240b58b36 0xdd40bb40e58a82) (w 0xa8c0b840e78742 0x12fc36880890822 0x118422d8489092a 0xf740738151040e)) (q (w 0x60c00881ed01a6 0x7c04f8027030e 0xc5416e811b0612 0xb8413f80dd011a) (w 0x1e0407b80fb00fe 0x2cc099833101da 0x86410b852d0252 0x1e04000813b01ca))) (q (q (w 0x2c154877f0eaa 0x22610980b504fe 0x794077c0430ed1 0x3dc07d80dd00c6) (w 0x702031c0ed00a6 0x4a637481bb07de 0x6b2081c71d0205 0x1d419580a70112)) (q (w 0xf740d981a905ee 0x43c00f809f05ba 0x3940a881610e92 0x37432683a1034e) (w 0x4a4069807f04f2 0x6e405a80fb062a 0x1d60c1810301ee 0xc241b786ed01cd)))))) (q (q (q (q (q (w 0x39618a808d05ba 0x6bc08c803302f1 0x9e404e809f004a 0x462019c31500fe) (w 0x9e401980910ada 0x40c03a80e500a6 0x3ec07b818301ba 0x5f408b403381da)) (q (w 0xe1c08d80d100a6 0x3740198027025a 0x9fc13c80f701f6 0x3bc030403381da) (w 0x46c04e80530122 0x9c0fa807f062a 0x37407680f701f6 0x64c0ac806280c3))) (q (q (w 0xe44036407581da 0x18403a801302b2 0x3ec07b802703ea 0x4f2030c0dd01da) (w 0x71c087407582be 0x10442808206813b 0x111c1d183310166 0xf741cc85550cb2)) (q (w 0x66c32685db0bbe 0x44c0a88187002a 0x346087854b04d6 0x1634073c14b0001) (w 0x43c134811301a2 0x5a40cf816481a3 0x44c068809d0296 0x276087826b04d2)))) (q (q (q (w 0x44c087826901cd 0x44c03a801481a3 0x34404e810f04d2 0x2f41ef80130892) (w 0x16602c853a802b 0x1d6a03ac3a70a75 0x14ec011813b00d2 0x2b204ec52d0a72)) (q (w 0x1b64109852b0656 0x2a40ab804f0d86 0x14e429d80750276 0x2a600f81630a62) (w 0x14ec05480690291 0x274294815b0a72 0x3e42018034813b 0x1d403480010242))) (q (q (w 0x1c5c04e85390a76 0x5201ac53102b6 0x4dc33e81610352 0x14e429d80698cba) (w 0x66405586e880eb 0x19c3b7852c813b 0x84200850500e6 0x14ac04e853f0d2e)) (q (w 0x72c0d781b30036 0x14d438d85330a62 0x7c29480350a82 0xb343af84d08153) (w 0x1254356834f0a5a 0x1324263807308de 0x1ce29f841505ae 0x84c12a801b02cd))))) (q (w 0x150434b8072815b 0x1cc33f82a080e7 0x1d40548529015a 0x16400081010da6) (w 0x1c6c2a085390a76 0x14c42998535006a 0x35803e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(1,16980353057),(3,10470228001),(4,129204697292968),(6,1400672816332406816),(8,98967590600851),(10,6752310067930112245898),(11,309515236545769524621889232925),(12,114910240563337),(13,129205234262191),(14,9150643509288452087928),(15,114),(16,37783396492986988307603485),(17,16980467938),(21,1139514620849135674),(22,15704891423),(23,623997043955417272257856348275),(24,66497856892333821558685842),(25,581901641789434282127286607905),(26,262174),(27,1121502420288675873),(28,11745411211),(29,129207784399023),(30,3925320458075749143908184765474441626986471447),(31,819738701105192983),(32,129758144512204),(36,106115422748829),(38,14351814606019314769930),(39,1139539913844678771),(41,58034896359533268515430433),(43,9150454355354316898328),(45,65288783350142316842197135),(46,309521584070553912365539541018),(47,1581239),(48,864787347064758305),(49,7674710322008694726689),(50,869298643206905995),(51,106114617417881),(52,1058472918307479727),(53,66497856892333821558620298),(54,116561924391106),(60,119310703411353),(67,436899747496976413),(68,64382384281953659326537761),(69,7158160958848662446218),(71,52896887902251792209158279),(73,12282306713),(74,8486497684885783888006),(75,3579082731495297900570),(76,6509830169),(77,547231159739103878495264227476),(78,136905574113474),(80,56826413324833400558870668),(81,7969808679346279465096),(82,9298280536465255104627),(85,136903761952962),(90,864793389546553377),(91,7158178969947429101702),(92,7121285473553605664913),(93,15705333875),(95,1711498158918238268),(96,130872676851656352961331255),(97,1121523313157709939),(98,1392655),(99,8117432186925086769185),(100,1139532215182966941),(105,136352327729185),(106,299598114081900267279946555406),(107,477879613958434222971333853206),(108,126456051949665),(111,16912449569),(112,10470162465),(113,15436898419),(114,581901642305992661284613726355),(116,12886147105),(118,12886081569),(121,842273747646120104),(122,1116998272918429726),(126,9335043403179238064309),(127,65289410557456870878118033),(128,129208119845033),(130,1747451636638908488),(131,1121502422503907500),(132,16980467944),(133,9150449853955188408377),(134,106114483200033),(136,6789108968389117878408),(138,11745321099),(140,873797843311214726),(141,7526992244335807979656),(142,14832836802),(143,8670987630975827435635),(145,869294793908731937),(146,98967590600871),(149,3874140543242767532066),(151,15772016813),(152,1585320401255899168),(153,12214255649),(154,1139535512979595432),(156,136904970133677),(157,16980467900),(159,4482892891504940055132043203412104),(160,12147884065),(161,128653330227293),(162,98967590625448),(163,299616551934913580619228512281),(166,139102986379445),(167,127008761127081),(170,810744151469572235),(171,626468691428348610828590047264),(181,851283145655648413),(192,127005338247303),(196,15532676456459941634086),(197,102265050619931),(199,69520097253536344995790879),(201,107215269806113),(202,1062978720179282090),(203,869297544165064857),(204,16711999693),(205,16711999683),(206,34758831188952601950732314),(210,864775251229229120),(211,127008761045127),(220,1058448728514691229),(223,623992811276126011666770133146),(224,1121523312889266344),(226,9150643505986225840221),(231,1116998270905163831),(234,7158178969948368552070),(236,309521584070553915114050027549),(249,136902150979737),(252,1116998273120780461),(257,106115490029721),(264,136904701575352),(266,1292565532004139034),(272,1135035759427559515),(312,129758144094347),(313,1116996073895493689),(317,309519768837001462063827255318),(320,864769203177062433),(323,869298644482121896),(326,126457260597382),(334,846779546028187787),(336,9298280537013198717100),(340,13691871370),(343,15975290227836303171598),(357,15772262545),(360,15503794321),(417,16913244316),(426,27808651527886044909617183),(430,106115020071065),(466,14020088512500852293692),(512,36574286124867380446691360),(533,139104060121269),(537,3514655),(544,136905573728409),(547,80273610948638),(551,16712040679),(553,34758831188952601950634006),(554,37783211921949166198521888),(557,3383611),(568,15503999177),(569,1053944579131539622),(586,3514721),(595,1810637),(602,12886179873),(608,16926990841650492131721238),(617,309521584070535900715876286496),(625,98967590600794),(633,12953493664),(636,846779546028318867),(644,16926990841650492131713038),(647,7084391982655930638369),(675,819754099772031030),(679,12081004712),(683,7121253952754528780384),(694,129204361502859),(698,1049465722005479566),(699,12953550881),(700,1044962122311000233),(702,129207784259722),(705,106114214789273),(706,869297544567718041),(754,9150422813660022513722),(794,11437526296992653131814),(799,873801694353678506),(800,2629947),(801,309514328670813196232205615135),(802,127005338452137),(807,103366643761299),(812,80273610948704),(813,139101174341792),(814,127005875364010),(820,1040432131183337622),(821,3416445),(830,127005942538415),(838,16912711773),(845,15839363216),(846,98967590600800),(847,129205167054990),(851,103915594293390),(852,11585073225236054728730),(854,11806461178467179749408),(858,1116998273120706712),(862,136904701657254),(865,139103993299125),(869,16711999696),(875,1116976276981891161),(880,1135009369000501275),(883,101167352135833),(887,1058470169796796554),(889,73752592536779443454320793),(891,96218610016391),(895,1288047087694594065),(905,139104597401788),(913,126452226596957),(914,10469466139),(915,1058452577677959343),(921,85765866643483),(925,98967590600839),(927,98967791960232),(929,11744403495),(932,873792346222944394),(935,129207784300683),(940,6862891410292029530143),(947,56825306493165181198278796),(948,7084207325725359611937),(950,14832722058),(959,105559626563617),(960,15705047073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1968179,get4 s1968179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1968179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x66c1c180c30541 0x1ce207801f00b3 0x43a786ef031d 0x7c039860f01c6) (w 0x1642f34073806a 0x16600f840f00e6 0x66c0cc80ab0421 0x38c011861480e7)) (q (w 0x7c02c80730c1e 0xf141aa85e680b3 0x16a410b84550c86 0x15f437785bd02a2) (w 0x1854097874f020e 0x183c07180230002 0x40400040758396 0x492054c1390382))) (q (q (w 0x186c35e814f0766 0x19ac20880a90176 0xf6c0d9834f0922 0x113c04e82c70746) (w 0x16403a819b0d96 0x130202cc01f006a 0x38c01d4075810a 0x183a054c1010077)) (q (w 0x1852055c0bb0af2 0x40408480ad8e46 0x27205ec38f0156 0x1ce039819b0366) (w 0x1cc30786c30159 0xcac00f80bd0a9e 0x4bc016405980b2 0xd400080590002)))) (q (q (q (w 0x1cc080869c80b3 0x17d42f98001025e 0xabc257405980b2 0xd4c1ca83c9018a) (w 0x117c139818880e7 0x54417b8207036e 0x49c32c857d00f6 0x1d3c0d3806d0606)) (q (w 0x1cc238837706f2 0x17ec1ee85cd0776 0x178405980590bf2 0x6e42d18187006a) (w 0x7c19586c30d1a 0x4042a780690b22 0x17d400085f3025e 0x16c06a84f680f7))) (q (q (w 0x5ec0d980550096 0xdcc14582f70e9e 0xd4183830306de 0x1302025c0690b22) (w 0x20c04680d7039e 0x16401a82dd0612 0x1a6a02ac01f030e 0x7c0d3818100e6)) (q (w 0xdc43a74073806a 0x15403981190072 0xe1403680810096 0x17ec1ee85cd00f6) (w 0x178405980590bf2 0x6e42d18187006a 0x7c19586c30d1a 0x4042a780690b22))))) (q (q (q (q (w 0x17d400085f3025e 0x1bfc0a882148073 0xb2c1d484db032a 0x1560e980748097) (w 0x12c01c807909ee 0x6e42d180b3030e 0x7c19586c30d1a 0x1642fc85cd006a)) (q (w 0x153c03485910bc2 0x42f9812f0202 0x19c2dc40398bea 0x8402e8517042e) (w 0x1d2402d4021830e 0x9c434d8575036a 0x42409d842b032a 0x842fd83a70046))) (q (q (w 0x12c02a84f700f2 0xd400f80b3030e 0x1a42c885e10b9a 0x145c0ec85b88043) (w 0x13c0dc82870bf6 0xe401085a30036 0x4042a780690b22 0x17cc02c85f9003e)) (q (w 0x862fa8001025e 0x11ca01cc18700a9 0x12e307802d026e 0xcac19886c30c29) (w 0x153c03485e7012e 0x40258093025e 0x13e01a81ff0042 0x179c01180ad012d)))) (q (q (q (w 0x4040a2402381c6 0x197403486b500ab 0x12c02780230cfa 0x8400081ff003e) (w 0x8e02f803500b2 0x179c32e806900a9 0x8c05985e9025e 0x32011c0350002)) (q (w 0x74c28481bd0582 0x17b401f84f50dae 0xcdc082400d8b1e 0x1154026830f061a) (w 0xf7410b827b09a6 0x16dc0e881570dc2 0x404271800d06ba 0x163c06c812f030e))) (q (q (w 0x17a42f185530bda 0x2cc39980af0b92 0x1904356403f83fe 0x4ec2f7404b8d52) (w 0x13e0258213042e 0x8f428a80170bdd 0x13c2db820300ce 0x4040c384e3001a)) (q (w 0x154c2f6858f025e 0x3606c85e90bc6 0x148c281835d0b89 0x4bc080854f0d86) (w 0x147403384fc802f 0x5e19580170b7e 0x11c409680fd0a9d 0xb4239861b0bae)))))) (q (q (q (q (q (w 0xf2027c01f0176 0x159c3058433092a 0x1d0c103403d8662 0x15622b84610c6a) (w 0x13c02a813b0079 0x74402584c10426 0x7fc0c38039002e 0xccc198832b01b2)) (q (w 0x8c01f800d012e 0x7c01a80590002 0x1b0c2a340178042 0x16642cb812f0202) (w 0x4bc080854e8073 0xe400b8619038a 0x3404b832b0662 0x4011803f01b2))) (q (q (w 0x7c01a80590042 0x57c1c380aa801b 0x2a430740178c8a 0x3cc00a4017802e) (w 0x197409b815302ba 0x8e01d860e802b 0x25c053812f037d 0x400d82870372)) (q (w 0x16dc0ec85ee8073 0x1a3401c858f0a2a 0x6e408f8287026a 0x5c00d869f003a) (w 0x21c28e401b8002 0x7611882330442 0x29c05b8143012d 0x18fc0ea8191041a)))) (q (q (q (w 0x175c0d3854f003a 0x6c05d85e9005a 0x8402c8035002a 0x8c00f8001002e) (w 0x13b200ac001003e 0x6e2d785e5028e 0x414160804d01b5 0x10cc24a8131069e)) (q (w 0x94409583fe803b 0x88c00e846d0972 0x16c4187830d08aa 0x166c08581570802) (w 0x16942a4801b06ba 0x161c0d185af0b3e 0x1c4a00dc0970162 0xf6c1ee86e10056))) (q (q (w 0x16bc2d080970036 0xcc436185b08037 0x6c0c5401d8656 0x153c034801d012e) (w 0x16a42d5812f0202 0x7c00080150b42 0x340108059006a 0x72c0598452801b)) (q (w 0x12412d82130b46 0x17c099808504b2 0x374074800709ee 0x196c34640078a6a) (w 0x2cc0c3805d021a 0x84c2fc869d0aae 0x9640f984f30b46 0x14d406e81970b06))))) (q (q (q (q (w 0x27a00ac0010bc2 0x23434e8079035e 0x4bc165810100ee 0x17cc2b681810cb2) (w 0x42e680dd0bea 0x1c00a80ed096a 0x6e2f0800d003e 0x34c02083dd017d)) (q (w 0xaa406f802f01ca 0x40409d801100da 0x12fc32c82d10596 0x17cc22d856d0302) (w 0x42e686a90bea 0x7c003801501da 0x14d42f080b3001a 0x4ec2fa401d8036))) (q (q (w 0x17d2010c2170bf6 0x6c010801d025e 0x1c00a85b90002 0x6e00f800d0bc2) (w 0x42e687270f01 0x7400b816a803b 0x5425a801b0b46 0x342f080070002)) (q (w 0x4bc34e4015803e 0x42fa85f300d2 0x342f080070126 0x1e00a8591003e) (w 0x16140c8850f0419 0x46a00ac00501ba 0x9c03b80a1008e 0x9640a284b501da)))) (q (q (q (w 0x37432784f9002a 0x560008007001a 0x1da437b808f0e75 0x406e84b501da) (w 0x6e06e8259002f 0x28c03c80470501 0x1da40c98091004a 0x5042c28053096a)) (q (w 0x1c00680dd0036 0x38200ac0150002 0x5414e84b50172 0x56000800d01ba) (w 0x6e04880250145 0x11c0a68079013d 0xcac198806b01be 0x3b43bf801501ba))) (q (q (w 0x6942da84b500fa 0x7600680070aee 0x3fc0d986f300d9 0x860388079013e) (w 0x1ac01880cf008e 0x1f4076801501ba 0x15dc0d285b5096a 0x129c0364023801a)) (q (w 0x34c06f805d0112 0x3fc3b481ed0192 0x3b406e801b013e 0x1dfc05984b500fa) (w 0x22c0998187034a 0x15dc05a801f0b6a 0x8c00e80150002 0x474006800701e2))))))) (q (q (q (q (q (w 0x15dc07885b50046 0x14ea00ec00d000e 0xb7404680950066 0x129c00d833f088e) (w 0x3b406e8003023a 0x42bb801d0a62 0x6e3b6800d000e 0x33c023808d0041)) (q (w 0x14c400d806b0062 0x5406e807d003a 0x342bb80ed096a 0x1cfc013811a8037) (w 0x12d406e8045008e 0x15dc00d801701da 0x7600680070002 0xa3433480a503f1))) (q (q (w 0x7c03c809b0612 0x1d9c0378071000a 0xa406480270022 0x3b403b808d027e) (w 0x37400a801d00d6 0x12d400d80170026 0x3400380010aee 0x37400e806b094e)) (q (w 0x3400a8577096a 0xa403f806c800b 0xa0406580c7056e 0x10c028811500c6) (w 0x3b4002800f0016 0x3406e8577096a 0x1e02002c001000e 0x400680ed0ada)))) (q (q (q (w 0xe00183428017 0x2c007c58300c9 0x1400680dd0006 0x9c03e81448007) (w 0x4541408179019a 0x3b4021805101ba 0x3b402886a7096a 0xc0028001001a)) (q (w 0x14427981548007 0xc2c1800f01c2 0x14000800d01ba 0x2e3ac852a8007) (w 0x49c00587250339 0x72c11f816f02ee 0x65c279825b0e7e 0x48c06e85830426))) (q (q (w 0x302005c00100be 0x17426480b301ea 0x34c1988187074a 0x110406f80b50266) (w 0x6dc12282310dce 0x1dfc10980010356 0x1c002800b096a 0xef2007c00d003e)) (q (w 0x1cfc35381750032 0x3c00b8111004e 0x3b425a80030002 0x7c00380050016) (w 0x1840044003801a 0x2c00181af0f02 0x3400f8001000a 0x3ac02b4001800e))))) (q (w 0x17c003803701ba 0xe006800101d2 0x4001809909c9 0xd000e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h88 h95 h107 h120 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s1968179 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1469 u31 31) u61 61),(R (R Z3094 u59 59) u64 64),(R Z4143 u53 53)⟩,⟨Z504,(R u98 Z1740 98),Z3684,Z504⟩,⟨Z815,(R u111 (R u107 Z2203 107) 111),Z3938,Z815⟩,⟨Z1199,(R (R Z2670 u51 51) u56 56),(R Z4031 u23 23),Z1199⟩⟩,⟨⟨(R u65 Z128 65),Z1514,(R (R Z3224 u125 125) u128 128),(R u65 Z128 65)⟩,⟨Z615,Z1852,Z3813,Z615⟩,⟨(R u82 Z912 82),Z2294,Z3959,(R u82 Z912 82)⟩,⟨Z1286,(R (R Z2752 u119 119) u125 125),(R Z4055 u109 109),Z1286⟩⟩,⟨⟨(R u65 Z239 65),Z1541,Z3465,(R u65 Z239 65)⟩,⟨Z694,(R u55 (R u39 Z1968 39) 55),Z3874,Z694⟩,⟨Z967,(R (R Z2377 u109 109) u112 112),(R Z3980 u79 79),Z967⟩,⟨Z1370,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z4076,Z1370⟩⟩,⟨⟨(R Z400 u88 88),(R u34 (R u1 Z1663 1) 34),Z3595,(R Z400 u88 88)⟩,⟨Z779,Z2117,Z3917,Z779⟩,⟨Z1065,(R u34 (R u18 Z2557 18) 34),Z4012,Z1065⟩,⟨Z1427,Z2992,(R (R Z4124 u109 109) u112 112),Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1478,(R (R Z3119 u123 123) u128 128),Z4150⟩,⟨Z529,(R u107 Z1780 107),Z3739,Z529⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u107 Z2220 107) u123 123),(R Z3943 u23 23),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1256,Z2681,Z4035,Z1256⟩⟩,⟨⟨Z185,Z1527,Z3317,Z185⟩,⟨Z621,(R (R Z1900 u103 103) u109 109),Z3830,Z621⟩,⟨Z948,(R (R Z2302 u47 47) u61 61),(R Z3964 u79 79),Z948⟩,⟨(R u82 Z1316 82),(R u120 Z2782 120),(R Z4059 u51 51),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1551,Z3491,(R Z298 u66 66)⟩,⟨Z715,(R u39 Z2013 39),Z3879,Z715⟩,⟨(R u18 Z985 18),Z2453,Z3985,(R u18 Z985 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),(R Z4084 u109 109),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z408 1),(R u98 (R u65 Z1689 65) 98),Z3615,(R u1 Z408 1)⟩,⟨Z783,(R u98 Z2148 98),(R Z3922 u23 23),Z783⟩,⟨Z1075,(R u98 (R u82 Z2583 82) 98),Z4016,Z1075⟩,⟨Z1432,Z2998,(R (R Z4128 u53 53) u109 109),Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1499 u95 95) u125 125),(R (R Z3198 u61 61) u64 64),(R Z4155 u51 51)⟩,⟨(R u107 Z547 107),(R u98 Z1826 98),Z3759,(R u107 Z547 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2242,Z3947,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1267,(R u120 Z2692 120),(R Z4041 u112 112),Z1267⟩⟩,⟨⟨(R u65 Z225 65),Z1532,Z3333,(R u65 Z225 65)⟩,⟨Z633,(R u98 Z1932 98),Z3849,Z633⟩,⟨Z952,Z2332,(R Z3968 u79 79),Z952⟩,⟨(R u82 Z1328 82),(R u120 Z2793 120),Z4064,(R u82 Z1328 82)⟩⟩,⟨⟨Z329,(R (R Z1631 u31 31) u64 64),Z3572,Z329⟩,⟨Z721,(R u120 Z2056 120),(R Z3897 u79 79),Z721⟩,⟨Z1023,(R (R Z2460 u47 47) u64 64),Z3992,Z1023⟩,⟨Z1401,Z2947,(R Z4091 u51 51),Z1401⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1719 34),Z3620,(R u65 Z450 65)⟩,⟨Z787,(R u98 Z2160 98),Z3926,Z787⟩,⟨(R u82 Z1108 82),Z2624,(R Z4020 u23 23),(R u82 Z1108 82)⟩,⟨Z1438,Z3010,(R Z4134 u112 112),Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1509,Z3220,(R Z4160 u53 53)⟩,⟨Z565,(R u98 Z1837 98),Z3764,Z565⟩,⟨(R u82 Z903 82),(R u107 Z2258 107),Z3954,(R u82 Z903 82)⟩,⟨Z1277,(R (R Z2747 u119 119) u125 125),Z4049,Z1277⟩⟩,⟨⟨(R u65 Z232 65),Z1536,Z3460,(R u65 Z232 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1943 98),Z3863,(R (R Z666 u79 79) u109 109)⟩,⟨Z962,Z2345,(R (R Z3975 u51 51) u79 79),Z962⟩,⟨Z1341,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z4070 u112 112),Z1341⟩⟩,⟨⟨Z353,(R (R (R Z1656 u88 88) u95 95) u128 128),Z3579,Z353⟩,⟨(R (R Z748 u31 31) u47 47),Z2083,(R Z3908 u109 109),(R (R Z748 u31 31) u47 47)⟩,⟨Z1058,Z2537,(R Z4005 u51 51),Z1058⟩,⟨Z1423,(R (R Z2964 u123 123) u125 125),Z4098,Z1423⟩⟩,⟨⟨Z489,(R u98 Z1732 98),Z3637,Z489⟩,⟨Z795,(R u111 (R u107 Z2197 107) 111),Z3933,Z795⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R Z4026 u23 23),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z1442,Z3017,(R Z4139 u112 112),Z1442⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1470 u31 31) u61 61),(R (R Z3096 u59 59) u64 64),(R Z4144 u53 53)⟩,⟨Z512,(R u98 Z1742 98),Z3733,Z512⟩,⟨Z817,(R u111 (R u107 Z2207 107) 111),Z3939,Z817⟩,⟨(R (R Z1205 u23 23) u56 56),(R u120 Z2678 120),(R Z4032 u23 23),(R (R Z1205 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1515,(R (R Z3225 u125 125) u128 128),(R u65 Z130 65)⟩,⟨Z616,(R u39 Z1854 39),Z3816,Z616⟩,⟨(R u82 Z914 82),(R (R Z2297 u47 47) u61 61),Z3960,(R u82 Z914 82)⟩,⟨Z1288,Z2753,(R Z4056 u112 112),Z1288⟩⟩,⟨⟨Z275,Z1542,Z3467,Z275⟩,⟨Z695,(R u55 (R u39 Z1974 39) 55),Z3875,Z695⟩,⟨Z970,(R (R Z2378 u109 109) u112 112),(R Z3981 u23 23),Z970⟩,⟨(R (R Z1389 u95 95) u123 123),Z2912,Z4077,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z403 u88 88),(R u34 (R u1 Z1666 1) 34),Z3596,(R Z403 u88 88)⟩,⟨Z780,(R u34 Z2131 34),Z3918,Z780⟩,⟨Z1069,(R u34 (R u18 Z2560 18) 34),Z4013,Z1069⟩,⟨Z1428,Z2994,(R Z4125 u109 109),Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1495 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),Z4151⟩,⟨Z541,(R u107 Z1792 107),Z3741,Z541⟩,⟨(R u18 (R u1 Z840 1) 18),Z2223,Z3944,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1262,Z2682,Z4036,Z1262⟩⟩,⟨⟨(R Z190 u66 66),Z1528,Z3318,(R Z190 u66 66)⟩,⟨Z622,Z1905,Z3833,Z622⟩,⟨Z949,Z2329,(R Z3965 u79 79),Z949⟩,⟨(R u82 Z1319 82),(R u120 Z2783 120),(R Z4060 u53 53),(R u82 Z1319 82)⟩⟩,⟨⟨Z300,Z1552,Z3496,Z300⟩,⟨Z718,(R u39 Z2016 39),Z3881,Z718⟩,⟨(R u82 Z998 82),(R (R Z2456 u47 47) u64 64),Z3986,(R u82 Z998 82)⟩,⟨Z1394,(R (R Z2935 u59 59) u61 61),(R Z4085 u112 112),Z1394⟩⟩,⟨⟨(R u65 Z437 65),(R u98 (R u65 Z1692 65) 98),Z3616,(R u65 Z437 65)⟩,⟨Z784,(R u98 Z2151 98),Z3923,Z784⟩,⟨(R u18 Z1089 18),(R u98 (R u82 Z2586 82) 98),(R Z4017 u23 23),(R u18 Z1089 18)⟩,⟨Z1433,Z3001,(R Z4130 u109 109),Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,(R (R Z3199 u61 61) u64 64),(R Z4156 u51 51)⟩,⟨(R u107 Z548 107),(R u98 Z1827 98),Z3760,(R u107 Z548 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2252 107),Z3948,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1268,Z2697,Z4043,Z1268⟩⟩,⟨⟨(R u65 Z226 65),Z1533,Z3337,(R u65 Z226 65)⟩,⟨Z634,(R u98 Z1936 98),Z3854,Z634⟩,⟨Z953,Z2333,(R (R Z3971 u79 79) u109 109),Z953⟩,⟨(R u82 Z1329 82),(R u120 Z2794 120),Z4065,(R u82 Z1329 82)⟩⟩,⟨⟨Z332,(R (R Z1653 u88 88) u95 95),Z3574,Z332⟩,⟨Z723,(R (R Z2059 u103 103) u112 112),(R Z3900 u23 23),Z723⟩,⟨Z1051,Z2488,(R Z3997 u109 109),Z1051⟩,⟨Z1404,(R (R Z2959 u123 123) u125 125),(R Z4092 u51 51),Z1404⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),Z3632,(R u65 Z452 65)⟩,⟨Z790,(R u98 Z2161 98),Z3927,Z790⟩,⟨(R u82 Z1109 82),Z2630,(R Z4021 u23 23),(R u82 Z1109 82)⟩,⟨Z1439,Z3013,(R (R Z4135 u51 51) u112 112),Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1510,Z3221,(R Z4161 u53 53)⟩,⟨Z612,(R u98 Z1838 98),Z3773,Z612⟩,⟨(R u82 Z906 82),(R u107 Z2259 107),(R Z3955 u51 51),(R u82 Z906 82)⟩,⟨Z1280,(R (R Z2748 u119 119) u125 125),Z4050,Z1280⟩⟩,⟨⟨(R u65 Z233 65),Z1538,Z3462,(R u65 Z233 65)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1944 98),Z3866,(R (R Z667 u79 79) u109 109)⟩,⟨Z963,Z2374,(R (R Z3976 u53 53) u79 79),Z963⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z4072,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z384,(R (R (R Z1657 u88 88) u95 95) u128 128),Z3589,Z384⟩,⟨(R (R Z749 u31 31) u47 47),(R u107 Z2093 107),(R Z3909 u112 112),(R (R Z749 u31 31) u47 47)⟩,⟨Z1059,Z2538,(R Z4006 u51 51),Z1059⟩,⟨Z1424,Z2965,Z4100,Z1424⟩⟩,⟨⟨Z495,(R u98 Z1735 98),Z3639,Z495⟩,⟨Z796,(R u107 Z2198 107),(R Z3934 u51 51),Z796⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R Z4027 u23 23),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z1444,Z3071,(R Z4140 u112 112),Z1444⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1471 u31 31) u61 61),Z3112,Z4148⟩,⟨Z518,(R u98 (R Z1745 u66 66) 98),Z3735,Z518⟩,⟨Z820,(R u111 (R u107 Z2209 107) 111),(R Z3940 u79 79),Z820⟩,⟨Z1235,(R u120 Z2679 120),(R Z4033 u23 23),Z1235⟩⟩,⟨⟨Z172,Z1516,(R (R Z3226 u125 125) u128 128),Z172⟩,⟨Z617,(R u39 Z1867 39),Z3817,Z617⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2299 u47 47) u61 61),(R Z3962 u79 79),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1299 18),(R (R Z2776 u53 53) u56 56),Z4057,(R u18 Z1299 18)⟩⟩,⟨⟨Z287,Z1545,Z3488,Z287⟩,⟨Z701,(R (R u39 Z1980 39) u47 47),Z3876,Z701⟩,⟨(R u18 Z981 18),(R (R Z2379 u109 109) u112 112),(R Z3982 u23 23),(R u18 Z981 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2922,Z4078,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z404 u88 88),(R u34 (R u1 Z1668 1) 34),Z3613,(R Z404 u88 88)⟩,⟨Z781,(R u34 Z2137 34),(R Z3919 u79 79),Z781⟩,⟨Z1070,(R u34 (R u18 Z2561 18) 34),Z4014,Z1070⟩,⟨Z1429,Z2995,(R Z4126 u109 109),Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1496 u95 95) u125 125),(R (R Z3122 u123 123) u128 128),Z4152⟩,⟨(R u107 Z542 107),(R Z1795 u103 103),Z3756,(R u107 Z542 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2235,Z3945,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1264,(R u120 Z2690 120),Z4037,Z1264⟩⟩,⟨⟨(R u1 Z195 1),Z1529,Z3327,(R u1 Z195 1)⟩,⟨Z628,(R u34 Z1911 34),Z3840,Z628⟩,⟨Z950,Z2330,(R Z3966 u79 79),Z950⟩,⟨(R u82 Z1323 82),Z2787,Z4062,(R u82 Z1323 82)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1629 u31 31) u64 64),Z3546,(R u39 Z309 39)⟩,⟨Z719,(R u39 Z2020 39),Z3895,Z719⟩,⟨(R u82 Z1000 82),(R (R Z2458 u47 47) u64 64),Z3988,(R u82 Z1000 82)⟩,⟨Z1399,(R (R Z2938 u59 59) u61 61),(R Z4086 u112 112),Z1399⟩⟩,⟨⟨(R u65 Z446 65),(R u98 (R u65 Z1694 65) 98),Z3618,(R u65 Z446 65)⟩,⟨Z785,(R u98 Z2154 98),Z3924,Z785⟩,⟨(R u18 Z1094 18),(R u98 (R u82 Z2587 82) 98),(R Z4018 u23 23),(R u18 Z1094 18)⟩,⟨Z1436,Z3004,(R Z4131 u109 109),Z1436⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1503,(R (R Z3200 u61 61) u64 64),(R Z4157 u51 51)⟩,⟨(R u107 Z554 107),(R u98 Z1828 98),Z3762,(R u107 Z554 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z2253 107),(R Z3951 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1271,Z2733,(R Z4044 u51 51),Z1271⟩⟩,⟨⟨(R u65 Z227 65),Z1534,Z3339,(R u65 Z227 65)⟩,⟨Z650,(R u98 Z1937 98),Z3860,Z650⟩,⟨Z960,Z2339,(R (R Z3972 u79 79) u112 112),Z960⟩,⟨(R u82 Z1331 82),(R u120 Z2795 120),Z4066,(R u82 Z1331 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1654 u88 88) u95 95) u128 128),Z3575,(R (R Z348 u79 79) u103 103)⟩,⟨(R Z745 u31 31),Z2064,Z3903,(R Z745 u31 31)⟩,⟨Z1052,(R (R Z2511 u51 51) u53 53),(R Z3998 u109 109),Z1052⟩,⟨Z1413,(R (R Z2960 u123 123) u125 125),(R Z4093 u53 53),Z1413⟩⟩,⟨⟨Z455,(R u98 Z1730 98),Z3633,Z455⟩,⟨Z792,(R u98 Z2163 98),(R Z3930 u109 109),Z792⟩,⟨(R u82 Z1120 82),Z2636,(R (R Z4024 u23 23) u109 109),(R u82 Z1120 82)⟩,⟨Z1440,Z3015,(R (R Z4136 u53 53) u112 112),Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1512,Z3222,Z4166⟩,⟨Z613,(R u98 Z1839 98),Z3794,Z613⟩,⟨(R u82 Z907 82),Z2265,(R Z3956 u53 53),(R u82 Z907 82)⟩,⟨Z1282,(R (R Z2750 u119 119) u125 125),Z4051,Z1282⟩⟩,⟨⟨(R u65 Z237 65),Z1539,Z3463,(R u65 Z237 65)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1948 98),Z3868,(R (R Z668 u79 79) u109 109)⟩,⟨Z964,Z2375,(R Z3978 u79 79),Z964⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R Z4073 u51 51),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z386,(R (R Z1658 u88 88) u128 128),Z3591,Z386⟩,⟨Z777,(R u107 Z2094 107),(R Z3913 u53 53),Z777⟩,⟨Z1063,Z2539,(R Z4007 u53 53),Z1063⟩,⟨Z1425,Z2966,Z4101,Z1425⟩⟩,⟨⟨Z497,(R u98 Z1736 98),Z3641,Z497⟩,⟨Z797,(R u107 Z2200 107),(R Z3935 u53 53),Z797⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R (R Z4028 u23 23) u51 51),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1446,(R (R Z3092 u59 59) u64 64),(R Z4141 u51 51),Z1446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1473 u31 31) u61 61),(R (R Z3118 u123 123) u128 128),Z4149⟩,⟨Z524,Z1746,Z3737,Z524⟩,⟨(R (R Z825 u79 79) u112 112),(R u111 (R u107 Z2214 107) 111),Z3942,(R (R Z825 u79 79) u112 112)⟩,⟨Z1248,(R u120 Z2680 120),Z4034,Z1248⟩⟩,⟨⟨Z184,Z1520,(R (R Z3227 u125 125) u128 128),Z184⟩,⟨Z618,Z1888,Z3823,Z618⟩,⟨Z917,(R (R Z2300 u47 47) u61 61),(R (R Z3963 u23 23) u79 79),Z917⟩,⟨(R u18 Z1303 18),(R u120 Z2781 120),Z4058,(R u18 Z1303 18)⟩⟩,⟨⟨Z288,Z1546,Z3489,Z288⟩,⟨Z713,Z2011,Z3878,Z713⟩,⟨(R u18 Z983 18),Z2448,Z3984,(R u18 Z983 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R Z4083 u109 109),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z405 u88 88),(R u34 (R u1 Z1669 1) 34),Z3614,(R Z405 u88 88)⟩,⟨Z782,(R u98 Z2145 98),Z3921,Z782⟩,⟨Z1074,(R u98 (R u82 Z2577 82) 98),Z4015,Z1074⟩,⟨Z1430,Z2997,(R (R Z4127 u51 51) u109 109),Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1497 u95 95) u125 125),Z3177,(R (R Z4153 u51 51) u53 53)⟩,⟨Z546,(R u34 Z1810 34),Z3758,Z546⟩,⟨(R u82 (R u65 Z862 65) 82),Z2240,Z3946,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1265,(R u120 Z2691 120),(R Z4040 u109 109),Z1265⟩⟩,⟨⟨(R u65 Z221 65),Z1530,Z3328,(R u65 Z221 65)⟩,⟨Z632,(R u34 Z1918 34),Z3841,Z632⟩,⟨Z951,Z2331,(R Z3967 u79 79),Z951⟩,⟨(R u82 Z1325 82),Z2788,Z4063,(R u82 Z1325 82)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1630 u31 31) u64 64),Z3559,(R u39 Z315 39)⟩,⟨Z720,(R u120 Z2053 120),Z3896,Z720⟩,⟨(R u82 Z1011 82),(R (R Z2459 u47 47) u64 64),Z3991,(R u82 Z1011 82)⟩,⟨Z1400,Z2946,Z4090,Z1400⟩⟩,⟨⟨(R u65 Z449 65),(R u98 (R u65 Z1695 65) 98),Z3619,(R u65 Z449 65)⟩,⟨Z786,(R u98 Z2157 98),Z3925,Z786⟩,⟨(R u82 Z1107 82),Z2623,(R Z4019 u23 23),(R u82 Z1107 82)⟩,⟨Z1437,Z3007,(R Z4132 u109 109),Z1437⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1504,(R (R Z3201 u61 61) u64 64),(R Z4159 u53 53)⟩,⟨(R u107 Z558 107),(R u98 Z1836 98),Z3763,(R u107 Z558 107)⟩,⟨(R u82 Z901 82),(R u107 Z2257 107),(R Z3952 u112 112),(R u82 Z901 82)⟩,⟨Z1274,Z2736,(R Z4045 u53 53),Z1274⟩⟩,⟨⟨(R u65 Z231 65),Z1535,Z3456,(R u65 Z231 65)⟩,⟨Z652,(R u98 Z1942 98),Z3861,Z652⟩,⟨Z961,Z2343,(R Z3974 u79 79),Z961⟩,⟨(R u82 Z1332 82),Z2804,(R Z4069 u109 109),(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1655 u95 95) u128 128),Z3578,(R (R Z352 u79 79) u103 103)⟩,⟨(R (R Z747 u31 31) u47 47),Z2070,Z3904,(R (R Z747 u31 31) u47 47)⟩,⟨Z1053,Z2525,(R Z4000 u112 112),Z1053⟩,⟨Z1421,(R (R Z2961 u123 123) u125 125),(R Z4094 u53 53),Z1421⟩⟩,⟨⟨Z486,(R u98 Z1731 98),Z3635,Z486⟩,⟨Z793,Z2166,(R Z3931 u112 112),Z793⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R (R Z4025 u23 23) u112 112),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z1441,Z3016,(R Z4138 u112 112),Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1513,Z3223,Z4167⟩,⟨Z614,(R u98 Z1840 98),Z3800,Z614⟩,⟨(R u82 Z910 82),Z2269,Z3958,(R u82 Z910 82)⟩,⟨Z1285,(R Z2751 u125 125),Z4052,Z1285⟩⟩,⟨⟨(R u65 Z238 65),Z1540,Z3464,(R u65 Z238 65)⟩,⟨(R (R Z670 u79 79) u109 109),(R u55 (R u39 Z1961 39) 55),Z3873,(R (R Z670 u79 79) u109 109)⟩,⟨Z966,(R (R Z2376 u109 109) u112 112),(R Z3979 u79 79),Z966⟩,⟨Z1369,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R Z4074 u53 53),Z1369⟩⟩,⟨⟨Z388,Z1659,Z3593,Z388⟩,⟨Z778,(R u107 Z2106 107),Z3916,Z778⟩,⟨Z1064,(R u34 (R u18 Z2551 18) 34),(R Z4008 u53 53),Z1064⟩,⟨Z1426,Z2990,Z4102,Z1426⟩⟩,⟨⟨Z498,(R u98 Z1739 98),Z3680,Z498⟩,⟨Z814,(R u111 (R u107 Z2201 107) 111),Z3937,Z814⟩,⟨Z1196,Z2647,(R (R Z4029 u23 23) u53 53),Z1196⟩,⟨Z1447,(R (R Z3093 u59 59) u64 64),(R Z4142 u51 51),Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
