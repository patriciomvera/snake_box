import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2568945 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16980123805) (lf 3227941) (lf 141838208024582)) (node (lf 954862087250813074) (lf 132505178546321) (lf 95667175669776) (lf 954862087250813074)) (node (lf 12081004712) (lf 139103053766869) (lf 12081004712) (lf 12081004712)) (node (lf 132504104607919) (lf 139104127639757) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 110510650499207) (lf 14228750536) (lf 3350935) (lf 110510650499207)) (node (lf 7969822190145161576584) (lf 14295916693) (lf 119857237147676) (lf 7969822190145161576584)) (node (lf 12416589993) (lf 9298154428528259072156) (lf 12416589993) (lf 12416589993)) (node (lf 1466515) (lf 1085498367919587536) (lf 1466515) (lf 1466515))) (node (node (lf 86321394720907) (lf 15638012041) (lf 3375457) (lf 86321394720907)) (node (lf 10478164982626875817996) (lf 122060287918230) (lf 123157785346106) (lf 10478164982626875817996)) (node (lf 3288702989) (lf 2900067) (lf 3288702989) (lf 3288702989)) (node (lf 12349390998) (lf 138554908508340) (lf 12349390998) (lf 12349390998))) (node (node (lf 7674638256168252833928) (lf 14027432077) (lf 3457393) (lf 7674638256168252833928)) (node (lf 53330676293649) (lf 1558296054712582170) (lf 53330676293649) (lf 53330676293649)) (node (lf 1071953480082833550) (lf 1630362445917470794) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1414162721943142426) (lf 139104597410012) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 9799024774) (lf 1135012671697354924) (lf 3359023) (lf 9799024774)) (node (lf 10268893319) (lf 1080978823225868432) (lf 131951059927056) (lf 10268893319)) (node (lf 11745435815) (lf 139103053766813) (lf 11745435815) (lf 11745435815)) (node (lf 106114751733905) (lf 1135039063399415980) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 900812294115631238) (lf 13490512007) (lf 3506497) (lf 900812294115631238)) (node (lf 50031738707979) (lf 16443416725) (lf 1425454) (lf 50031738707979)) (node (lf 15637881001) (lf 1843297) (lf 15637881001) (lf 15637881001)) (node (lf 12148170901) (lf 16443531443) (lf 12148170901) (lf 12148170901))) (node (node (lf 1171471) (lf 7181393995) (lf 3514795) (lf 1171471)) (node (lf 14832345229) (lf 6510288921) (lf 119859653066816) (lf 14832345229)) (node (lf 11611234445) (lf 16040878247) (lf 11611234445) (lf 11611234445)) (node (lf 4362543157) (lf 860249) (lf 4362543157) (lf 4362543157))) (node (node (lf 12013707411) (lf 183623811153990) (lf 3252619) (lf 12013707411)) (node (lf 106113677893777) (lf 999920078253867162) (lf 106113677893777) (lf 106113677893777)) (node (lf 35737416622121) (lf 130307900137643) (lf 35737416622121) (lf 35737416622121)) (node (lf 12953542829) (lf 3227907) (lf 12953542829) (lf 12953542829)))) (node (node (node (lf 11208302727) (lf 175926222979104) (lf 3522863) (lf 11208302727)) (node (lf 1253401) (lf 14698586323) (lf 102264782405656) (lf 1253401)) (node (lf 1433767) (lf 123709890863261) (lf 1433767) (lf 1433767)) (node (lf 8855301943827497320616) (lf 1974511) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 13624254603) (lf 14564270279) (lf 3359055) (lf 13624254603)) (node (lf 102814874558603) (lf 14564352151) (lf 1835104) (lf 102814874558603)) (node (lf 102815948431499) (lf 1585320401054597152) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443187381) (lf 16376414386) (lf 16443187381) (lf 16443187381))) (node (node (lf 3154239495) (lf 119860459298954) (lf 3359083) (lf 3154239495)) (node (lf 35736342732825) (lf 15101272217) (lf 123159932829786) (lf 35736342732825)) (node (lf 1417357) (lf 127558517047462) (lf 1417357) (lf 1417357)) (node (lf 12953526441) (lf 2072701) (lf 12953526441) (lf 12953526441))) (node (node (lf 12013756563) (lf 6510223377) (lf 3416479) (lf 12013756563)) (node (lf 123708011454609) (lf 68725987057755) (lf 123708011454609) (lf 123708011454609)) (node (lf 62125695688721) (lf 1071986469458493610) (lf 62125695688721) (lf 62125695688721)) (node (lf 16980074677) (lf 3482023) (lf 16980074677) (lf 16980074677)))) (node (node (node (lf 13355835527) (lf 106115221553312) (lf 3391803) (lf 13355835527)) (node (lf 6789122479188201341064) (lf 14698569875) (lf 138548666662936) (lf 6789122479188201341064)) (node (lf 3825606697) (lf 9298167940976811344076) (lf 3825606697) (lf 3825606697)) (node (lf 1482931) (lf 1657386792527921232) (lf 1482931) (lf 1482931))) (node (node (lf 11476885643) (lf 15638077641) (lf 3391835) (lf 11476885643)) (node (lf 837755303000948874) (lf 14967005335) (lf 105564793733166) (lf 837755303000948874)) (node (lf 837765199746654346) (lf 1013431976714698912) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 101167016493206) (lf 8389566517) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 7674566190327676371080) (lf 14832738507) (lf 3244397) (lf 7674566190327676371080)) (node (lf 53330676293661) (lf 1008925627771322520) (lf 128657893703776) (lf 53330676293661)) (node (lf 1360113478899417126) (lf 7584161833) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1531963) (lf 208915598770268) (lf 1531963) (lf 1531963))) (node (node (lf 10182981059645284720658) (lf 123709085556881) (lf 3383707) (lf 10182981059645284720658)) (node (lf 160532187676712) (lf 123709890978005) (lf 160532187676712) (lf 160532187676712)) (node (lf 106114751783085) (lf 13429734148749316948012) (lf 106114751783085) (lf 106114751783085)) (node (lf 12953493661) (lf 3277077) (lf 12953493661) (lf 12953493661))))) (node (node (node (node (lf 1138823) (lf 16980025501) (lf 3260709) (lf 1138823)) (node (lf 954862087519248530) (lf 132506252353681) (lf 102264245534736) (lf 954862087519248530)) (node (lf 1368103) (lf 121510733455517) (lf 1368103) (lf 1368103)) (node (lf 132503030849681) (lf 139104127639725) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 110511187370119) (lf 1630279) (lf 3375425) (lf 110511187370119)) (node (lf 1269787) (lf 14832836821) (lf 123155772080156) (lf 1269787)) (node (lf 11879653513) (lf 15101321435) (lf 11879653513) (lf 11879653513)) (node (lf 12550824083) (lf 1085498367919587504) (lf 12550824083) (lf 12550824083))) (node (node (lf 112709673787531) (lf 8560262142083443769480) (lf 3408225) (lf 112709673787531)) (node (lf 14832345243) (lf 122060287819926) (lf 128655343566906) (lf 14832345243)) (node (lf 7315267629) (lf 1925347) (lf 7315267629) (lf 7315267629)) (node (lf 11946737814) (lf 958569) (lf 11946737814) (lf 11946737814))) (node (node (lf 5570207763) (lf 15906611405) (lf 3482023) (lf 5570207763)) (node (lf 88521223381137) (lf 121510733439179) (lf 88521223381137) (lf 88521223381137)) (node (lf 1450033) (lf 1630362445917470762) (lf 1450033) (lf 1450033)) (node (lf 12550824091) (lf 1958111) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 2617368583) (lf 1135009372759752860) (lf 3408175) (lf 2617368583)) (node (lf 1253527) (lf 1728595) (lf 138548129792016) (lf 1253527)) (node (lf 1384615) (lf 139103322218709) (lf 1384615) (lf 1384615)) (node (lf 132504104607913) (lf 1135037413930401964) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 900812294652502150) (lf 1630343) (lf 3522881) (lf 900812294652502150)) (node (lf 10404224881745549475850) (lf 9003002018649834406036) (lf 1523770) (lf 10404224881745549475850)) (node (lf 1400875) (lf 1585320401323098192) (lf 1400875) (lf 1400875)) (node (lf 16443154611) (lf 16443400371) (lf 16443154611) (lf 16443154611))) (node (node (lf 1140973575) (lf 120410282221707) (lf 3539297) (lf 1140973575)) (node (lf 8117288054694580748428) (lf 15101272277) (lf 123158187999296) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 15235342503) (lf 15906218155) (lf 15906218155)) (node (lf 4362543129) (lf 860217) (lf 4362543129) (lf 4362543129))) (node (node (lf 10403111059) (lf 183623811153934) (lf 3187075) (lf 10403111059)) (node (lf 123705863938193) (lf 999920078253801626) (lf 123705863938193) (lf 123705863938193)) (node (lf 62125695688745) (lf 131407411962027) (lf 62125695688745) (lf 62125695688745)) (node (lf 12953542813) (lf 3293443) (lf 12953542813) (lf 12953542813)))) (node (node (node (lf 13355786375) (lf 175926222913568) (lf 3162419) (lf 13355786375)) (node (lf 48932092846101) (lf 1794259) (lf 119856968712216) (lf 48932092846101)) (node (lf 11745419399) (lf 139103322218653) (lf 11745419399) (lf 11745419399)) (node (lf 1466419) (lf 16175194287) (lf 1466419) (lf 1466419))) (node (node (lf 10403045515) (lf 15638012103) (lf 3408207) (lf 10403045515)) (node (lf 120407060603019) (lf 14967054535) (lf 1917034) (lf 120407060603019)) (node (lf 129204227498123) (lf 123710025212121) (lf 129204227498123) (lf 129204227498123)) (node (lf 1482901) (lf 16376283314) (lf 1482901) (lf 1482901))) (node (node (lf 96216999387275) (lf 128656552321162) (lf 3391851) (lf 96216999387275)) (node (lf 53328528777241) (lf 14564270233) (lf 128657491050586) (lf 53328528777241)) (node (lf 1941677) (lf 130857454583974) (lf 1941677) (lf 1941677)) (node (lf 12953526425) (lf 1711436585663037532) (lf 12953526425) (lf 12953526425))) (node (node (lf 14161240211) (lf 7583965201) (lf 3473789) (lf 14161240211)) (node (lf 1008911880453062808) (lf 53332555816989) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 62126769446957) (lf 1071985919098699946) (lf 62126769446957) (lf 62126769446957)) (node (lf 12550774941) (lf 3514795) (lf 12550774941) (lf 12550774941)))) (node (node (node (lf 11208417415) (lf 1679561) (lf 3473723) (lf 11208417415)) (node (lf 7969714099905612644488) (lf 5973385237) (lf 1277980) (lf 7969714099905612644488)) (node (lf 11879653543) (lf 8265136760400524181660) (lf 11879653543) (lf 11879653543)) (node (lf 12550840499) (lf 1657386792527921200) (lf 12550840499) (lf 12550840499))) (node (node (lf 13624369291) (lf 14027399305) (lf 3490139) (lf 13624369291)) (node (lf 981886983751221386) (lf 14161600663) (lf 131953073193006) (lf 981886983751221386)) (node (lf 1053937981860438154) (lf 1013431976446263456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12349489318) (lf 16980549845) (lf 12349489318) (lf 12349489318))) (node (node (lf 7674638247921714299016) (lf 15906480331) (lf 3285391) (lf 7674638247921714299016)) (node (lf 35736342700049) (lf 1794139) (lf 131956428636256) (lf 35736342700049)) (node (lf 1360113478899417102) (lf 16175145161) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 172627285393450) (lf 139104664527069) (lf 172627285393450) (lf 172627285393450))) (node (node (lf 86321931657363) (lf 132505178579089) (lf 83572547584016) (lf 86321931657363)) (node (lf 1417385) (lf 123709890977997) (lf 1417385) (lf 1417385)) (node (lf 97318524526737) (lf 139104396091627) (lf 97318524526737) (lf 97318524526737)) (node (lf 16980123829) (lf 3244315) (lf 16980123829) (lf 16980123829))))) (node (node (node (node (lf 1204359) (lf 16979959965) (lf 3326245) (lf 1204359)) (node (lf 10268893331) (lf 1080987069898653896) (lf 105562780467216) (lf 10268893331)) (node (lf 161630893957126) (lf 139103053766861) (lf 161630893957126) (lf 161630893957126)) (node (lf 132504104607917) (lf 139104396091565) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 92919001391241) (lf 179225227747334) (lf 3408193) (lf 92919001391241)) (node (lf 50031738724379) (lf 16443449557) (lf 128653330300956) (lf 50031738724379)) (node (lf 15637815465) (lf 1843423) (lf 15637815465) (lf 15637815465)) (node (lf 3825639445) (lf 1085498367919390896) (lf 3825639445) (lf 3825639445))) (node (node (lf 95118293082253) (lf 1663051) (lf 3473761) (lf 95118293082253)) (node (lf 14832378013) (lf 122059885166742) (lf 131953878499386) (lf 14832378013)) (node (lf 11879686315) (lf 16040927459) (lf 11879686315) (lf 11879686315)) (node (lf 1515577) (lf 958553) (lf 1515577) (lf 1515577))) (node (node (lf 3422773267) (lf 14832738445) (lf 3506545) (lf 3422773267)) (node (lf 106113677893785) (lf 999920078253867210) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737416622125) (lf 1630362445917274154) (lf 35737416622125) (lf 35737416622125)) (node (lf 102816283967642) (lf 1949918) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 4764852231) (lf 1581121) (lf 3457327) (lf 4764852231)) (node (lf 1237139) (lf 1745107) (lf 85772107743256) (lf 1237139)) (node (lf 11342766215) (lf 123709890928797) (lf 11342766215) (lf 11342766215)) (node (lf 132503030800529) (lf 1135039063399170220) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1812062219) (lf 1646665) (lf 3547567) (lf 1812062219)) (node (lf 102814874558611) (lf 14967054547) (lf 1572928) (lf 102814874558611)) (node (lf 58827831894059) (lf 1585320401323098144) (lf 58827831894059) (lf 58827831894059)) (node (lf 1515701) (lf 15235440819) (lf 1515701) (lf 1515701))) (node (node (lf 3154255887) (lf 129207314768011) (lf 3162467) (lf 3154255887)) (node (lf 1318945) (lf 14564368537) (lf 128655746220096) (lf 1318945)) (node (lf 1450157) (lf 130857454813382) (lf 1450157) (lf 1450157)) (node (lf 12953526453) (lf 729145) (lf 12953526453) (lf 12953526453))) (node (node (lf 12013723795) (lf 1712209) (lf 3375485) (lf 12013723795)) (node (lf 106113677861009) (lf 999919527894007962) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737416622097) (lf 1071986469458690250) (lf 35737416622097) (lf 35737416622097)) (node (lf 16980123835) (lf 3326211) (lf 16980123835) (lf 16980123835)))) (node (node (node (lf 10134610055) (lf 1441187618644951072) (lf 3309875) (lf 10134610055)) (node (lf 119307280490633) (lf 14698569875) (lf 128653061865496) (lf 119307280490633)) (node (lf 1368199) (lf 139103053717661) (lf 1368199) (lf 1368199)) (node (lf 168228769128466) (lf 1958123) (lf 168228769128466) (lf 168228769128466))) (node (node (lf 11476787339) (lf 13490512009) (lf 3490127) (lf 11476787339)) (node (lf 120409073885339) (lf 14564253847) (lf 1966192) (lf 120409073885339)) (node (lf 102816082649227) (lf 1013431976714764496) (lf 102816082649227) (lf 102816082649227)) (node (lf 2007221) (lf 15168323762) (lf 2007221) (lf 2007221))) (node (node (lf 96216999387271) (lf 128657491845258) (lf 3457387) (lf 96216999387271)) (node (lf 35736342732817) (lf 123709622493337) (lf 131956025983066) (lf 35736342732817)) (node (lf 15906218125) (lf 130857051930790) (lf 15906218125) (lf 15906218125)) (node (lf 12416524441) (lf 208915598835820) (lf 12416524441) (lf 12416524441))) (node (node (lf 14161436819) (lf 62128917192721) (lf 3506557) (lf 14161436819)) (node (lf 1008911880453062800) (lf 68725718605853) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62126769446953) (lf 1941613) (lf 62126769446953) (lf 62126769446953)) (node (lf 16980074669) (lf 3547567) (lf 16980074669) (lf 16980074669)))) (node (node (node (lf 13355901063) (lf 1745097) (lf 3506491) (lf 13355901063)) (node (lf 7969822190145161576596) (lf 14832804051) (lf 102265050841116) (lf 7969822190145161576596)) (node (lf 12416524455) (lf 9298167940976811344028) (lf 12416524455) (lf 12416524455)) (node (lf 12550824083) (lf 1657386792527724592) (lf 12550824083) (lf 12550824083))) (node (node (lf 13624500363) (lf 15638143177) (lf 3539291) (lf 13624500363)) (node (lf 1286173) (lf 14966907031) (lf 105565599039546) (lf 1286173)) (node (lf 1053944578930204810) (lf 1013430876934635680) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12349489302) (lf 16980549813) (lf 12349489302) (lf 12349489302))) (node (node (lf 7674638256168252850316) (lf 14832771277) (lf 3375473) (lf 7674638256168252850316)) (node (lf 53328528744465) (lf 1558296054712647754) (lf 138553498501216) (lf 53328528744465)) (node (lf 1360113478899384334) (lf 16175145129) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 172627285393434) (lf 16980549869) (lf 172627285393434) (lf 172627285393434))) (node (node (lf 99516339658901) (lf 132506252353737) (lf 85771570872336) (lf 99516339658901)) (node (lf 1482921) (lf 139103322218715) (lf 1482921) (lf 1482921)) (node (lf 132503030849709) (lf 132507057873101) (lf 132503030849709) (lf 132503030849709)) (node (lf 12953428125) (lf 3522845) (lf 12953428125) (lf 12953428125))))) (node (node (node (node (lf 1204363) (lf 864793395117523100) (lf 3309863) (lf 1204363)) (node (lf 10268893319) (lf 1008921229187940496) (lf 119856431841296) (lf 10268893319)) (node (lf 11745435815) (lf 121510733389981) (lf 11745435815) (lf 11745435815)) (node (lf 132503030833297) (lf 1135039063399416012) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 110511187435657) (lf 1646791) (lf 3473729) (lf 110511187435657)) (node (lf 50031738707987) (lf 16443482325) (lf 138548935098396) (lf 50031738707987)) (node (lf 12416524425) (lf 1827035) (lf 12416524425) (lf 12416524425)) (node (lf 1482931) (lf 1085498367650955440) (lf 1482931) (lf 1482931))) (node (node (lf 112710479126669) (lf 6107537483) (lf 3490145) (lf 112710479126669)) (node (lf 121506572181645) (lf 1777753) (lf 138550948364346) (lf 121506572181645)) (node (lf 1417387) (lf 16040878279) (lf 1417387) (lf 1417387)) (node (lf 35737953542169) (lf 958521) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 5570256915) (lf 8707854109071898132620) (lf 3539313) (lf 5570256915)) (node (lf 123705863938201) (lf 8191345281055680184474) (lf 123705863938201) (lf 123705863938201)) (node (lf 62125695688749) (lf 1630361895557480490) (lf 62125695688749) (lf 62125695688749)) (node (lf 12953542837) (lf 3162371) (lf 12953542837) (lf 12953542837)))) (node (node (node (lf 10134560903) (lf 175926222979120) (lf 3506479) (lf 10134560903)) (node (lf 1237127) (lf 14295916691) (lf 1245208) (lf 1237127)) (node (lf 11745419399) (lf 139103322218701) (lf 11745419399) (lf 11745419399)) (node (lf 132504104607889) (lf 16175194347) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 11476770955) (lf 14027399367) (lf 3342663) (lf 11476770955)) (node (lf 120407060603027) (lf 14564352199) (lf 1785946) (lf 120407060603027)) (node (lf 129204361732267) (lf 1585320401323032608) (lf 129204361732267) (lf 129204361732267)) (node (lf 12416622741) (lf 16376414418) (lf 12416622741) (lf 12416622741))) (node (node (lf 3154239499) (lf 128657491853515) (lf 3342691) (lf 3154239499)) (node (lf 18143888220177) (lf 15101272265) (lf 131954281152576) (lf 18143888220177)) (node (lf 15906250925) (lf 130857454813350) (lf 15906250925) (lf 15906250925)) (node (lf 12416622745) (lf 7852597337) (lf 12416622745) (lf 12416622745))) (node (node (lf 14161207443) (lf 7584096337) (lf 3391869) (lf 14161207443)) (node (lf 123705863905425) (lf 1810525) (lf 123705863905425) (lf 123705863905425)) (node (lf 62126769446959) (lf 1071986469458690218) (lf 62126769446959) (lf 62126769446959)) (node (lf 12550840477) (lf 3350935) (lf 12550840477) (lf 12550840477)))) (node (node (node (lf 11208351879) (lf 12953460897) (lf 3359035) (lf 11208351879)) (node (lf 119309428007061) (lf 1728659) (lf 131951596797976) (lf 119309428007061)) (node (lf 1384489) (lf 139103053652125) (lf 1384489) (lf 1384489)) (node (lf 12550840499) (lf 1958063) (lf 12550840499) (lf 12550840499))) (node (node (lf 13624270987) (lf 14564335817) (lf 3359067) (lf 13624270987)) (node (lf 120409073868947) (lf 14967005383) (lf 2064508) (lf 120409073868947)) (node (lf 129205167022219) (lf 1013431976714764448) (lf 129205167022219) (lf 129205167022219)) (node (lf 12416606359) (lf 2007157) (lf 12416606359) (lf 12416606359))) (node (node (lf 6493974569610265067656) (lf 14027432139) (lf 3506539) (lf 6493974569610265067656)) (node (lf 53328528777233) (lf 123709622395033) (lf 138553095848026) (lf 53328528777233)) (node (lf 1433647) (lf 1908841) (lf 1433647) (lf 1433647)) (node (lf 864792845361676440) (lf 208915598835804) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 7748434236364146507923) (lf 132506252353741) (lf 3539325) (lf 7748434236364146507923)) (node (lf 434217) (lf 68725987057693) (lf 434217) (lf 434217)) (node (lf 62126769446929) (lf 68727060930667) (lf 62126769446929) (lf 62126769446929)) (node (lf 16980074653) (lf 3383707) (lf 16980074653) (lf 16980074653)))) (node (node (node (lf 84122371432583) (lf 1745101) (lf 3522875) (lf 84122371432583)) (node (lf 7969822186296669536392) (lf 16443416787) (lf 105563585773596) (lf 7969822186296669536392)) (node (lf 15637749927) (lf 9298167940976811278492) (lf 15637749927) (lf 15637749927)) (node (lf 1532083) (lf 1657386792259289136) (lf 1532083) (lf 1532083))) (node (node (lf 7453250302387237781643) (lf 14564270217) (lf 3318163) (lf 7453250302387237781643)) (node (lf 10478164982626875818004) (lf 122060287918278) (lf 119859250413626) (lf 10478164982626875818004)) (node (lf 1417261) (lf 1859683) (lf 1417261) (lf 1417261)) (node (lf 101167016493206) (lf 16443416757) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 7674638256168252850312) (lf 15906513101) (lf 3408241) (lf 7674638256168252850312)) (node (lf 53330676293657) (lf 1558296054712647706) (lf 131957099724906) (lf 53330676293657)) (node (lf 1071953480082866342) (lf 131957033337000) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 172627285327898) (lf 16980549853) (lf 172627285327898) (lf 172627285327898))) (node (node (lf 117108525703317) (lf 123709085524113) (lf 1179664) (lf 117108525703317)) (node (lf 1482925) (lf 123709890977949) (lf 1482925) (lf 1482925)) (node (lf 106114751783081) (lf 132507057873069) (lf 106114751783081) (lf 106114751783081)) (node (lf 16980123821) (lf 3178789) (lf 16980123821) (lf 16980123821))))))
set_option maxRecDepth 65536 in
private def p2568945 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e2270c293057d 0x12120bbc17102ee 0x5de0bb848102de 0x108a240c2370441) (w 0xb2424b44b988f2 0xfd4215449789b6 0x136e1a1834c8857 0x1022271c2d30441)) (q (w 0x11e420b44e588f2 0x102625c8408882f 0xb9225cc1c50379 0x95c24044e78526) (w 0x13ae23c845c89d3 0x1172276c2670441 0x5bc10a44ef89ca 0x13ce04482c289e3))) (q (q (w 0x12ac27ac12d02b5 0x68c00444f78952 0xffc23584128347 0xf02209c0f9032a) (w 0xee41ea44f98362 0x5ac1ac839a89f7 0x13f61bd83a082d7 0x12da27fc111069d)) (q (w 0x111a280c4ad0402 0x141621485038892 0x10d2283c213065e 0x103e20784358892) (w 0x142623784710849 0x1104285c479086d 0xfce1f9841c8a1b 0x10ea20cc4710831)))) (q (q (q (w 0x142c23643f387e6 0xfe422d84028a1f 0x88203cc07901f2 0x12ca1fcc30f0616) (w 0xb342714403825a 0x138e088815e88b7 0x1032288c5050425 0x576213815d07e2)) (q (w 0x70a206c3f50821 0xc1411044118222 0x11be238846e860b 0x144e25685070961) (w 0xfbe07c83ef0809 0x10c20aec15d0425 0x1456220840588f2 0xd4a21cc4710871))) (q (q (w 0xd4a084c10906ba 0x20a28bc111072e 0xa3c16041a98352 0x47c1d3428f859a) (w 0x8dc11e83a68a33 0x14761f884608a37 0x128c26e82f509a1 0x51c0a9837089bb)) (q (w 0x114623c845086e3 0x15a23cc12d03bd 0x842017c02f006a 0x114423645098a12) (w 0x148609482428a3f 0x41ff846b07cd 0x8fc01443e781f2 0x56c2048212847f))))) (q (q (q (q (w 0x117e237845e8813 0xd9a238c4710815 0x107a28fc3d70a3e 0x105c23643f587ea) (w 0x10c62758430883f 0xfc623083f1084d 0x1152180c3010609 0x115620d830588c6)) (q (w 0x77a230c1b507c1 0x76a22ac36508aa 0xd6c1d0446387ea 0x13be277815a89d7) (w 0x1222229c47108a5 0x55c0b784bb02da 0x12ee1bb83d888e3 0xe72291c29305d9))) (q (q (w 0xbec110452586ee 0x14a615182208a4f 0x14ae16582cf0441 0x149a296c0fb03ad) (w 0x11b41ec452785f2 0x6d41e043f787ee 0xcda298c3df0a5f 0x882299c2c1053a)) (q (w 0x67c0e1427d84fa 0x14de0cf81e48a6b 0xcb229cc2a507c1 0x87c18f453b8a22) (w 0x1124232431d863a 0x119622d84f2863f 0xba2279c2a7075d 0x2e229ec2ed04b2)))) (q (q (q (w 0xed20f1c07103c6 0x54c1f0453f833e 0xb9401d82528a83 0x3ac144454385d2) (w 0x87c10e8335066e 0x1516131838a8513 0xfde16e83f7086d 0xaae15d82b50555)) (q (w 0x9f215ac37706c1 0x53c2a2427784ee 0xcb213ec3a70742 0x111a21bc2df0a1a) (w 0x67c1d8431f863e 0xe76137839c888f 0xfa2a2c26f065d 0xd741a745478082))) (q (q (w 0x152e1c685498216 0x222a6c2c90659 0x7540e0454f8342 0x112c21582108aa3) (w 0xafc00e82c08aa7 0x154e2a9832c803b 0xebc1da81ab0781 0x155e09081c08aab)) (q (w 0xf4a2acc39507c9 0xf241e2839908be 0x157600f80588ab7 0x157e1358515065d) (w 0x94221dc4490875 0x9461b7836d007a 0x6a2224c3f907c1 0xc9c291406980d2)))))) (q (q (q (q (q (w 0x148e15385308353 0xa22147c085051d 0xfac0004289861a 0xfb61f6800087d7) (w 0x3e2000c3e90001 0x100407c43e987fe 0xff621683fc81f3 0x21ffc46b0899)) (q (w 0x11a407c400188d2 0xfae21f83ea81f3 0x221f6c42107d9 0xc942ac44018456) (w 0x10b621c84328843 0x4ea21fc2630749 0x1cc226c1e5028e 0xa742794469800e))) (q (q (w 0xec414f83b488d7 0x13ce1c883e4853f 0xe841d3814f0715 0xf6428782e08a63) (w 0x702287c2f5014a 0x3ac19c4561822a 0x4ea2b1c31104f2 0x9242874565806a)) (q (w 0x64c25c456786ee 0x23404780088973 0xb122b5c2c50ad3 0x8ac162456d852e) (w 0xddc12483f68adf 0xdcc0a5838c87ef 0x15ce03580088ae3 0x14ea1ccc3770731)))) (q (q (q (w 0x534080457581b2 0x89600682248aef 0x10ba2bcc5030655 0x882006c00d07da) (w 0x9a21f6c315062e 0x1542112c26b044a 0x15ee04585518216 0x84229cc2a30a71)) (q (w 0x11641bc457d81be 0xe441ad834c86f3 0x86c1284459844e 0xe9411c83a28aff) (w 0x136e1ca84da8b03 0xe541b6c34306d9 0xeec14683ae8b07 0x161e04582c28b0b))) (q (q (w 0x16260cc83bd0761 0x13f22c5c18f0431 0x23c2b744fd871e 0x163611382be8adf) (w 0xd3a034c069013d 0x94204fc3550466 0x8ce1a1836d04b2 0x13f2128c22b0585)) (q (w 0xce212cc237047a 0x1d423444fd84ee 0xe441ad853088d3 0x67c0dd45318436) (w 0xc1c18182208b1f 0x164e11482c28b23 0x12020c7c18f0749 0xba2240c2a304ba))))) (q (q (q (q (w 0xd5c1a64595815e 0x166601280a08b2f 0x136a284c50907ad 0xb922cdc231047a) (w 0x15822cec26304b6 0x9bc1cc4087810e 0xfa61ff83e88ac3 0xfba1ffc21d0635)) (q (w 0x8820b9c17302ea 0x5d61bd82590a72 0xe7a12cc2990b29 0xfcc0ef437b863e) (w 0x14e60c981ba87e7 0xcc221ac43508ad 0x1bc004437b86f6 0x18c03c45958036))) (q (q (w 0x504049829b034a 0x30405f82df0232 0xff428582110426 0x1e622584410856) (w 0x141a049c2d10585 0xd0c1b940c185e2 0xa6e12482e08283 0x141e16481cb0aa5)) (q (w 0x167e188830d0441 0x8422d0c2f30ae9 0xcfc2cb41c7838e 0x168e12483668b2f) (w 0x1456196851504d5 0xdb61b683430ae1 0x12ea1e7c3cf07a5 0x13ba1e9c479083e)))) (q (q (q (w 0xa1a20fc525025a 0x1b4004447984ae 0x13be14983b480db 0x124a2b8c1110381) (w 0x114c1b245a581be 0x114e113822086cb 0xd521c6c1530719 0xb0a2d3c0170032)) (q (w 0x5b410945a9844e 0x76c08185388b57 0x14e620683f502b2 0x96e1b7825b06e5) (w 0xe7a2d6c04d08fd 0xdfc1b745af84e6 0x9bc135438f871e 0x96c1c6836e8b63))) (q (q (w 0x10b6216826a8b67 0x924292843104d5 0xec414f84f88863 0xe9c12f838a8b6b) (w 0x4740af438b8746 0x14f412943a38242 0x8c04d425385da 0xbc417984a68047)) (q (w 0xe9e137833085db 0x1232253c21f050d 0xb2424945b78592 0x16ee202826a8b73) (w 0xfbe1f7844f0681 0x9aa134c24904d1 0x43c0e1444f8492 0x16f61388330821f))))))) (q (q (q (q (q (q (w 0xbb425082f709ad 0xddc25944dd89ba 0x9e413f82208b7f 0x5400d81608b83) (w 0x6ec03683e30037 0x2cc17545c38382 0x129e10e84a685d7 0xf8c0a5814f02bd)) (q (w 0x58401a813c8b8b 0x1726013809a8b8f 0x14c610e82770a61 0x35c07085010935) (w 0x16b40ae450187a2 0xc94049415d8206 0xe141c884ea8127 0x12a40ae84ac89d7))) (q (q (w 0x14040b1817d030a 0x11fc1c883530b02 0x13ac11c822f0502 0x18c209415d870a) (w 0x2fc0ee8119034a 0xff41fa84370422 0x144c22580790856 0x36417980a5065e)) (q (w 0x882031c4ad0962 0xa4c1dd82e504ae 0x18c2574079864e 0xeec03c827700c7) (w 0x18a03cc26d07be 0x1e41f084490602 0x8140ff84ab0936 0xe1409f826d03ea)))) (q (q (q (w 0x5341c883a480c7 0x12c2031c063070a 0x874275815d04ee 0xc8c2a1406380c6) (w 0x2e601d80b880f3 0x65205fc2810441 0x101c20a810501ee 0x77c005806507d6)) (q (w 0x105c0ac815b03b6 0x4b4107842309ca 0x56c01681de8017 0x2c21184e5082e) (w 0xd8a005c12d041e 0xbc42574065825a 0x52c2a4810081ef 0xe542c1837306da))) (q (q (w 0x4a40e041058686 0xf40d084008233 0x8ac14b800882bb 0xd0c01e815d076a) (w 0xdbc0a9810082bb 0x152a0cac343072a 0xebc1df819501f6 0x89c110828d0b0a)) (q (w 0xe540ae836f04b6 0xefc082415d8686 0x87c1468585075e 0x16d40de41058686) (w 0xd3a0d2c199032b 0x694080810b0232 0x8841c085550576 0xdcc2c1814b020a))))) (q (q (q (q (w 0x89c1a1839502ba 0xdf41ad8220820b 0xd7c10d836c8233 0xa7c0aec3bd0232) (w 0x160c08081990762 0xd5408f803d0266 0x41426d8343072a 0x240898138807b)) (q (w 0xebc1d880750336 0x4cc1df815c8267 0x47c0a583690202 0x136c1a1839506aa) (w 0x6f209cc03d020a 0x6c41de85550b2a 0x3fc09983bf0356 0xf4082834306aa))) (q (q (w 0x4540044133872a 0xf0203ac07502bb 0xf403a83b1053e 0xe541aa813307a2) (w 0x57203ac1050686 0xd7a0aec3550342 0xed414c81390afe 0xd5408f803d02ba)) (q (w 0x41426d8343072a 0x139422e85ae8273 0x16c23f817102b2 0x8e412080090b4e) (w 0x18c25a835f0272 0x5741da8075096e 0x5140a4812f0952 0x4ac01e81330202)))) (q (q (q (w 0xd5408f810306ae 0x41426d8343072a 0x1d62c48100807b 0x136c1aa811f0706) (w 0xd0c01e836f020a 0x96c1c6412f872a 0xd0c01e836f025e 0x69c14f412f872a)) (q (w 0x4bc1c781190202 0x41426d8355023e 0xe541a1803d06de 0x416164848e807b) (w 0x57a08cc1d10431 0x51c271412f806a 0x4e611d80288267 0x5160fe81f90201))) (q (q (w 0x402097c12f02c1 0x5820a4c18b030a 0xf920aec125023e 0x8d4014419b872e) (w 0x11fc07084b0834b 0x6ae295833a81c3 0x12b20d8c32709c1 0xe4408440e181c2)) (q (w 0x43e047810e8213 0x141a119c3950465 0x140c196423581be 0x906138848a8473) (w 0x57c097814b0279 0x52e00a81c0827b 0x96e1a7809f06bd 0x9cc25880f108fd)))))) (q (q (q (q (q (w 0x924259427784de 0xa661a483b08503 0xa7e0cc81110375 0xaee0f481e70201) (w 0xf92180c08b0379 0x67c2da4357864a 0xda6085858e86c7 0x14aa1b6c32707c9)) (q (w 0x65c080436f8622 0x12ec22f8524832f 0xb14118852886e7 0x140c1d3437d8582) (w 0x52e00b814a8703 0x65a1c2c17108fd 0xe360de81c10216 0x79c1c7c10b0201))) (q (q (w 0x4040e881bb03d2 0xe9e0cf81e903ce 0x4021d8c03d0965 0x7021d1c1ad0746) (w 0x14521dec1d5020e 0x13d21dfc04d0492 0x11521b2c12d06ca 0xbcc1df43eb825a)) (q (w 0x127426084bf0906 0x92426843bf8986 0x35c069847a87fb 0x101e052849a8803) (w 0x103e0ad840f04d5 0x35c1948271077d 0x6c206bc49d0906 0x57a1dfc22f046e)))) (q (q (q (w 0x5bc1094415829a 0x11c40bb84ce8893 0x1156090819082ef 0xeca032c37700c9) (w 0xdac09d445f833e 0x3fc296413b872e 0xb861f982e086d7 0x2a1f9c1110b89)) (q (w 0x53c02e41c98392 0x72c2be415582aa 0xfbe1dc83ee88e3 0x10ba195c3cf0655) (w 0xf3411c417382e6 0xf5c2848475079f 0xf1c1e28552885f 0x3e41bc43c5885e))) (q (q (w 0xde61c983e481f3 0x27404c8011047d 0xba2008c1ad0366 0xb542e0423f8646) (w 0xf9a16ac3370672 0x98c110435986b2 0xf5a1f3c3a50a36 0x8e422b442f85e2)) (q (w 0xf9e15183e68473 0x2fa241c24905c1 0x4b40ed40bf84f6 0x4bc00d806c893b) (w 0x6e08885710376 0x103a036c12f0b85 0xf2c1cd44e18492 0x69c0d681ba89d7))))) (q (q (q (q (w 0xb5607782d489eb 0x69c07e80110371 0x9c413784888023 0x12260fa81008373) (w 0x6f40ea81cf0201 0x5b402684088a03 0xe760b7839c8a0f 0xc7e1ce831f0a89)) (q (w 0x121e24582f1090d 0x13c207bc0f7096d 0x12da245c5450a0a 0x7cc2804505878a) (w 0x3d4045819f0a13 0x137428284b081eb 0x7541c64505864e 0x22c0fa8501032e))) (q (q (w 0x63428c81c0832f 0x14121c6c3e303aa 0x3d407180cd032e 0x64c18040f5895a) (w 0x13de27b83b08a03 0x5b42d5842309ca 0x12a4066847f0b5a 0xf3c20e450581ea)) (q (w 0x714180819303ba 0x77c01e8402879f 0xf3c1088423082e 0x38c24d840705e6) (w 0x12c425584af0a0a 0xc9c07a84a9019a 0x14741cd40f5895a 0x160423c83a483bf)))) (q (q (q (w 0xc0c03f80ca8737 0x26603e80988607 0xf121e7c1d50b31 0x664180440385e2) (w 0x10402c4479839e 0xe3413d845a8a0b 0xd3a13dc08b079e 0xd3e1f18129023a)) (q (w 0x19c00083fb0155 0x67c284849a8003 0x12dc07b83c501b2 0x12ac0cb83270116) (w 0x8240a880ca80cf 0x18c13d81008157 0x5bc0b684b508fe 0x18e031810082a3))) (q (q (w 0x11e404581c10216 0x5b40ea806282db 0x29c1ac406388f2 0x106422e81e1073e) (w 0x56409f840b09ca 0x64c081810b0202 0x4b404583010382 0x714005410388f2)) (q (w 0x103c02780510206 0x72403184b504de 0x12cc124812d02a2 0x11e419384af007a) (w 0xd9c1f783d6809f 0x106c20b830508da 0xee419f851e80a3 0x76c0c98413032a)))))))) (q (q (q (q (q (q (q (w 0x4b40b2816900a2 0x14e423b83d680a3 0x14400581c5078e 0x12dc07b82e1014e) (w 0x12cc0968249009e 0xc9c257808b007a 0x12c407a84a900ce 0xa6c259404f895a)) (q (w 0x7fc0fd810080a3 0x19e1c284b480c7 0x1a604580690601 0x35c225812d08c5) (w 0xe3c0e040d78662 0x7ec0ff81d30116 0x162a081c04f01eb 0xb1c034413f81da))) (q (q (w 0xa1c01480d7043e 0xe942c0808704da 0x69c10580fb02a6 0x12cc19383010326) (w 0x39406683e30206 0x13c0e9813f0432 0x22c00840298952 0x61409f8101042e)) (q (w 0x13c0e980290316 0x9bc29284b68023 0x4b429c8467096a 0x8640b184b30956) (w 0x13c0e984a901da 0x12d2014c0110206 0x1a625584b7083e 0x12cc2d681b900ce)))) (q (q (q (w 0x12a408180110052 0x79c1b481008023 0x4402781d303d2 0xe6c1b840118962) (w 0x15dc08083e306fe 0x74c09f8301034e 0x402014c04f0022 0x5341808087834e)) (q (w 0x157a06bc04f03a6 0x3b42d680cd0372 0x7fc12284dd0962 0xc040d3810106e2) (w 0x35c10c80e5064e 0x12a40e983e30052 0x462bd804f0022 0x126a014c0df091d))) (q (q (w 0x402027c48f01a6 0x35e0e880d383fe 0x110401e850b00a1 0x12bc17980a5065a) (w 0x12ac24782c9064e 0x55c008849b074e 0x55c008804f0652 0xb2423d40df8652)) (q (w 0x3b6196832f04e2 0x75a06fc20101bd 0x37c25641038022 0x123406e847c81bf) (w 0xb2424c413f8802 0x101c14d83b082a3 0x56625584410a16 0x16dc28782490761))))) (q (q (q (q (w 0x5a6164849082cb 0xdd4136818f092d 0x594076832f0a8a 0x440b483e302b2) (w 0x440a8832902ae 0xb6c19484dd02ae 0x5a619384ae82cb 0x10340ab85ad09ed)) (q (w 0xbc4120416d8896 0x5b40c2c331065a 0x5b417880ec831f 0x55c008818f02a2) (w 0x594196416d8652 0xbc40a8416585da 0x5a20a8c18501da 0xbb40ac416582ca))) (q (q (w 0x7e40b2c16502d2 0x4040fe8164830b 0x13a0b2c2bb030a 0x55c0088165028a) (w 0x10bc25b41658652 0x8620c2c44308de 0x63e0c480e981d2 0xee4124824701f1)) (q (w 0x11fc0b8827104d6 0x12dc17883d90286 0x110c0c2840508de 0x5a40b681510882) (w 0xca40ab80110b5a 0x7440c781eb022e 0x9bc24b40f982ca 0x45e194832d065e)))) (q (q (q (w 0x3f407c83a70415 0x123a07cc16501f6 0x63c23f80dd81ba 0x5940e880f9009e) (w 0x12b419481570022 0x83427980df81be 0x6ec1a483b481f3 0x13e415281b08287)) (q (w 0xa4c2da83b3068e 0x87c153854282cb 0x3f4105416989f2 0x16e42de416d81f6) (w 0x3b60768151090e 0x5b20a8c34b0589 0xc62074c18901d2 0x9c42dd416d84ba))) (q (q (w 0x59c1f441718882 0x149427d816b0682 0xf4259837700ca 0x110c228851d08de) (w 0x9bc1988441088a 0x12ac25b80f9096a 0x3a6074814480cb 0x40207cc3c307a9)) (q (w 0x7340e8816783fa 0x13c06e847f01d2 0x196164809100ca 0x3ec0c5835d0715) (w 0x50c0c9849c81bb 0x156425984ab0526 0xbcc0ac40e987ca 0x80424d80e9095e)))))) (q (q (q (q (q (w 0xb24198844b07ea 0xf941c884b504de 0x3a6032820d01be 0x2440748201009d) (w 0x73406b40e980ca 0x12d2032c06501d2 0xe9c03240d784de 0x119c13a852480cb)) (q (w 0x62429c84b508fe 0x8640a281630292 0x123c072812d03f2 0xf425984b700ca) (w 0x101c24140e58956 0xfd4280849c81d3 0x13cc25a84bb08ee 0x12cc072849b05ee))) (q (q (w 0x123c10680df007a 0x39625584b700ca 0x19407281d3091d 0x196032848e81cb) (w 0xe9c03280f501c9 0x39625d84d480cb 0xe241c3825f02a9 0x50e0ab817681eb)) (q (w 0x13fa0a0c3950281 0xe5c1d14149872e 0x6e1cb801a82ab 0x462036c3e300d9) (w 0x68405c41198312 0x5661da82e905ca 0x6d427a829907c9 0x2941e9416b8332)))) (q (q (q (w 0xf941cb84a882ef 0x11fc1398068830b 0x1a62d684b300ce 0xbd40bb41898ab2) (w 0x12ac259849b095e 0x12c4078818882ef 0x12d41d384a900ca 0xebc1a382c48313)) (q (w 0xa4c0b28169036e 0x5a60cd818882cb 0x9e42e0852b0a65 0x5de0bb84b48317) (w 0x8640a6816b0415 0x5de0bb84b682d7 0x5dc2ac816506d9 0x15641d384a902d6))) (q (q (w 0x7ac0b2c19b02d2 0x5ae124836482d3 0x12a42ac80690969 0x5de2c6822080d3) (w 0x62403481190289 0x6a034c16502d2 0x1a200dc1d102fe 0x11ac2aa40698336)) (q (w 0x1a6279806882cb 0x56614982fd02b1 0x123c24d80cf08fd 0x5a62e3815e819f) (w 0x15140c4c50d0535 0x1a20c7c0a505e6 0x194258419383da 0xbf417241978952))))) (q (q (q (q (w 0x91412484af0526 0x12d413b8067081e 0x15aa078c0f10b5a 0xba417283470076) (w 0x56614982fd02b2 0x12ac259812d01e1 0x1a42ac81930952 0x46406940f1832e)) (q (w 0x12bc13984e08233 0x16b425a847f00ce 0x12ac0ac84b3025a 0x15640f684a907ca) (w 0x80408c8069032e 0x66c03480f103f6 0xa4256406789e6 0x4661c0842881e3))) (q (q (w 0x13c20acc2f10975 0xdec22583cb0856 0x13c20c9c16f0662 0xf241e6839f07e2) (w 0x80c08041b782de 0xf2c1cf41c9840a 0xa341d941d3842a 0x12b406c849a83b7)) (q (w 0x79e18482e883c3 0x1ce03880730769 0x7720f4c46b0631 0x10a420e82110972) (w 0x76e1dd81da83bb 0x7e60d082970769 0x26a0fdc24b05c9 0x15a42b641fd8542)))) (q (q (q (w 0x7ec2a141ff8012 0x87c148854283f7 0x6c622981b08407 0x130c26284bb098d) (w 0x2840d780828417 0x39426940838136 0x924096840e81cb 0x4f609e83a4841b)) (q (w 0x5600c80150585 0x12cc24d85670969 0x129c0b64019895e 0x85611a848e82db) (w 0x8662588217895a 0x1322120c0a505c1 0x15e423a42458b4a 0x12cc25a826f0976))) (q (q (w 0x9d6026840e848f 0xc8213bc32509e5 0x8cc1a1826308d6 0x12cc09680e884f3) (w 0x4b4283847e81d3 0xc6213dc4b3095a 0xcba143c21b043a 0x5c6138804d02e2)) (q (w 0xa461c9827b0951 0x86213dc0e104f5 0x4f40be810108f2 0x764177811106ba) (w 0x5b4070829104fa 0x4f613b827b0952 0x5b613b84030961 0x5b40ecc3c509a1))))))) (q (q (q (q (q (q (w 0x5b6256827705de 0x4bc0e180550a9d 0x60c045811102c2 0x58400883e482c3) (w 0x5b409e84b101e2 0x7a209ec39104ee 0x586119834304c6 0x4f20b6c25d087d)) (q (w 0x51209ec27702c2 0x51618e839101ba 0x5120b2c33f02c9 0x9dc0b0813d04ee) (w 0xa2c0bb413d896e 0x12cc186831107ee 0x4f41778019096a 0x3a40c24019864a))) (q (q (w 0x6600c84ae81d3 0x12d41bb826f0ab5 0xbbc25882470966 0x19a00cc13d0032) (w 0x9fc19d413d864a 0x5842108018828b 0x10840b040198032 0x15841118596830b)) (q (w 0x114428e826906c2 0x9bc2368473080a 0x7a612484bb06ee 0x12d210cc28105b9) (w 0x542ae427b8b7e 0x6600c84b684fb 0x3a613c82ef01d1 0x109423784f301c9)))) (q (q (q (w 0x12840e580d10422 0x9e407484930992 0xdbc00c82d105de 0x12c2072c0670032) (w 0xbbc27980e9848e 0x640728161058e 0x5f423c810081cb 0xbbc07483e70212)) (q (w 0x120415983e3058e 0xccc14382d90022 0x58400c82a301ca 0x6600c80e50666) (w 0x12da072c2490569 0x10ac22440198032 0xb7c21e84ad096a 0x66c25484af080e))) (q (q (w 0x33a074c1770516 0x33e07480cd028a 0xcea074c2270b0d 0x33a077c27f01de) (w 0xc3c17784f301d2 0x6418983f90616 0x4261148464819f 0x128c1fe812d0481)) (q (w 0x6dc0c9414589b2 0x127c0c784ce82c3 0x8d424a418f899a 0x45c220850b0536) (w 0x10ac1e682108327 0xa2c16f8437087a 0x63c0c9808b0582 0x12c20c7c4070962))))) (q (q (q (q (w 0x12bc0c7819383c2 0x63e06782ef09e6 0x45c04585a90441 0x12c410c850b0882) (w 0xc5c18a81770516 0xfb208bc2ef0032 0x45c25880f101d2 0x13cc0c780cf0032)) (q (w 0x22c0ee40cf895e 0xa6c11a843b091e 0x12c420384ad0966 0x1052074c32505de) (w 0xef40888101028e 0xf8c00884790116 0xb2411c4117864a 0x44096848f06ce))) (q (q (w 0x116428b833f0952 0xfb4124822706b6 0x12c419282ef0966 0x5cc112418f864a) (w 0x101428e81c703a6 0x1104222848f0856 0x9bc2a281170896 0x12b425984b50492)) (q (w 0xbbc1f6822d031e 0x6407483250962 0x21404d4173819e 0xc94258418f80f6) (w 0x6dc08b80f0836f 0x33e25780cf02e6 0x161418d41178ab2 0x5ce119834304c6)))) (q (q (q (w 0x47c03a41b78032 0x89c1c1809f09b6 0xfb400c82330686 0x45c1f18325036e) (w 0xffa03ac0cf0032 0x23c2c9409f8436 0x45e0338074819f 0x640cb801b00c5)) (q (w 0xef4069401b864a 0x1d2031c08b08f2 0x89200dc1170036 0x2a405385b1001a) (w 0x12cc028824904d2 0xb3c1fc400d84de 0x10ac0b1820e80a3 0x10f409581c502be))) (q (q (w 0xb842b883970222 0x294254808b0536 0x128c0a282d907fa 0xbbc04f84d90996) (w 0x6400d80510546 0x137c0b785a080eb 0xcb2052c4cd094a 0x2940c984070312)) (q (w 0xbbc03a819b0952 0x6402884f3058e 0x6402881730036 0x22c2b840758036) (w 0x12a42158211038a 0x15d4196816f0896 0x134425084d501b2 0x27c16c80750992)))))) (q (q (q (q (q (w 0xb1c00c82ef00a2 0x1d6279801b0546 0x6403a83130961 0x3600684b4814b) (w 0xcb422084050a16 0x8b425682ef0052 0x116c15182c705b2 0xc5c18984f30036)) (q (w 0xa6052801900ea 0x116c151859b05b1 0xc5c189801b0052 0x12a2014c01900ea) (w 0x124c0e5848b0a2e 0x116c11e8231048a 0x132426884d507da 0x1d418983170052))) (q (q (w 0x6c00c82ef09e6 0x640b980e88053 0xa400d83330326 0x46c0434075895e) (w 0xf6c0a783b306a6 0x3424083e70742 0x101411e822d07c6 0x3c419684410a16)) (q (w 0xc5c22d84b1058e 0xccc156807507da 0x6400d80290566 0x1d41f6859b05de) (w 0x36257801b0032 0xb6403380630021 0x3402882a3013e 0x3410080190036)))) (q (q (q (w 0x9dc18e400d8032 0x155419f80e48033 0xfdc236828b08a2 0x130c26384c50416) (w 0x11bc13d83d88037 0x12d40b78213084a 0x66c25484b7095a 0xc7400c832505de)) (q (w 0x123c068849a8053 0xa60148063895a 0x70c161834b0329 0xb44192819f0116) (w 0x3400d8029063a 0xc7200cc2ef0032 0xb2c15f834706ae 0xc9400c829d08d6))) (q (q (w 0x662578279063a 0xc7400c832500d1 0x92413982748033 0x50c26684cf090a) (w 0xa612481708037 0x1302034c08904a1 0x6203ac4bd078a 0x12c0004087818a)) (q (w 0x9ac16e829b005a 0xcbc22084050a16 0x12aa000c24904e2 0x423f402d801a) (w 0x4d40aa40018966 0x234045800906d6 0x44408781c30b1e 0x27e016804b833e))))) (q (q (q (q (w 0x1212052c5310b3d 0x12c2014c4cd0052 0xbbc13b80bd0002 0x1d2000c019001a) (w 0x6405284c705de 0x23c29a4075801a 0x49c02b408f822a 0x4042b28369031a)) (q (w 0x7bc06481f303ca 0x21c00c819f0186 0x603a8001013e 0x135c26480a503b1) (w 0x600c82ef0002 0x4840708127005d 0x11340f2810106d2 0x67c06181ef03e6))) (q (q (w 0x9dc00080870956 0x60068019013e 0xecc0d380dd02cd 0x5b418c829d054e) (w 0xde40c08393064a 0x9dc03284c080eb 0x6400080750952 0x6400081eb001a)) (q (w 0x1d60f584be8003 0xc34188836f02ed 0xcac2b04087864a 0x1144281845d08da) (w 0x27e137837708ae 0x130404f816501c9 0x13141fb828b010e 0x27e17784c3098e)))) (q (q (q (w 0x6a052c3250335 0x56c2728423041e 0x49c01781430b5a 0x4ac1b481c508aa) (w 0x31425481e50202 0x7fc05881ef03e6 0x21c11383ad011e 0x6e05283250b3e)) (q (w 0x6c043c523088d 0x12e025809e8037 0x16b425884090051 0xbc254814301c2) (w 0x40422a81270256 0x3140ff858f0a6e 0xd2406181ef03e6 0xbbc04783e5068e))) (q (q (w 0x404f801b0096 0x14d200dc00d0032 0x12e22f810b0572 0x7bc0f985230202) (w 0x64000809f0036 0x3404f8087001a 0xd5200dc0010032 0x27e1cb822b0226)) (q (w 0xa2052c27b063d 0x12ba014c32f0a22 0x7a4260401b8036 0xbbc26184c7098a) (w 0x29e09e81eb072e 0x7ac26080650951 0x64006813d014e 0x3403a801b0002))))))))) (q (q (q (q (q (q (q (w 0x60c2801b0032 0x3614e82a708bd 0x6624d80d508fd 0x6e429d80290991) (w 0xb7200dc143027e 0x12cc2578249085a 0x90c13685c10b5a 0xdac0f88101024e)) (q (w 0xa2c2c784a90116 0x5dc1a483450586 0xe5c1fc8051044e 0x4177830f010e) (w 0x14601683e5001a 0x50c00d80290b71 0x3cc03084b10372 0x48409381d50326))) (q (q (w 0x7d414c81010b1e 0x66c25483df03e2 0xf940cf800105de 0x3418d826504ba) (w 0x36016805109e6 0x12a00dc1ad0201 0x340f8848907be 0xb40fb802d0002)) (q (w 0xa62ac800d8002 0x7dc19281730001 0x4006802d0052 0x340f6802c801b) (w 0x10406540018002 0x32c04a8060801b 0x1ac0f24029808e 0x37c265402d833a)))) (q (q (q (w 0x6d40d383b28097 0x3f407f819080a3 0x1d616b80ee80cb 0xba2043c527066d) (w 0xe72053c2e50172 0x11a412940a987e2 0x112205bc007016e 0x38c2e440a98152)) (q (w 0x2f614482848173 0xd52061c0f10961 0x3261f180c5857a 0x32068c0f70961) (w 0x3340c980e10162 0x12dc06880a481a7 0x29625a84b1095a 0x3561f1836d0001))) (q (q (w 0x5fc08381d100d9 0x73414f406d8202 0x3760a3815e81b3 0x1b40bc83e30265) (w 0x6a036c19701b2 0x41c0b4401b823a 0x51c01640d98202 0x14dc0a3801a81bf)) (q (w 0x37c09d853e8037 0xb6003802d00de 0x67c0de801b0385 0x6c1a480728037) (w 0x6e0cf802d0386 0xb6277829302a1 0x12b2037c1e70325 0xc9c27340198032))))) (q (q (q (q (w 0x39610d810881bf 0x62a074c3250355 0x38c01440ef864a 0x87c10e80bc8053) (w 0x3ce08c84f0817b 0x19c192806d00cd 0x1b612b824e80cf 0x12b207bc54d0961)) (q (w 0x10ac23880fd80ce 0x126c17980f70896 0x12c402784af0962 0x13e1928327091e) (w 0x4bc12d817d0201 0x22c08880090aa2 0x4404f83e303f2 0xf5c25b40f7864a))) (q (q (w 0xedc076844308de 0x1614193828d075e 0x75a076c0f701e2 0x5242b8805302ba) (w 0x44400480c907c6 0xf14025409f813e 0x3c425484b7064a 0x3dc2c280ed013e)) (q (w 0xc9419380d103f2 0xc9425880670b0a 0x12dc06084ac813f 0x40c0de40c1895e) (w 0xd5408f80670822 0xae41f182b7069a 0x13a064c3b5064a 0x852076c3250022)))) (q (q (q (w 0x12a402584b101a2 0x19c1aa81110022 0xf8c1938325056e 0xd5408581010a82) (w 0x3541f182b70756 0x138c07640c98192 0xf8c1028147029a 0x42c06281c081db)) (q (w 0xf040768101069e 0x3241d7809f07c6 0x31608d8556813f 0x2ea064c24309d9) (w 0xdc12a40ed8066 0x4404583bc81e3 0xd0c04f40f7864a 0x40e09685a281ff))) (q (q (w 0x38425880d70181 0x3060b1817d02f6 0x41e1b0843504d5 0xec2027c205009d) (w 0x40e25784ab0206 0x13c25880d1042d 0x372027c325064e 0x10441d483e10182)) (q (w 0xc9c1f183f30222 0x22c192801101aa 0x27c0808067009e 0x13e22d818e8023) (w 0x84421184510205 0x36425481c50096 0xf8c06285350382 0x42c07d833f064e)))))) (q (q (q (q (q (w 0x3dc061809f01fe 0x12d2060c3250022 0x2941f083750152 0x12a41d484b10096) (w 0x494094812f0376 0xaf42b4835306ba 0x3dc08580c30182 0x354192832707c6)) (q (w 0x19c04f80ff0022 0xae40d681bc8023 0x1de04280768097 0x14400881990095) (w 0x15cc17440118022 0xa4c00e824d0582 0x123a025c01101be 0x71418080518396))) (q (q (w 0x1474275820e813f 0x29623b84730856 0x14ac2e082830179 0x6c2054c56301d2) (w 0x149c17d82f9059e 0x2060c001017b 0x6bc04d40c58a4e 0xdc13340d58142)) (q (w 0x3760d4800081b3 0x104207bc01109e5 0x1ca035c1a100d6 0x1d429340738686) (w 0x1c0d9808081ff 0x2660e780988103 0x6406680ef0675 0x64c03182d1064a)))) (q (q (q (w 0xc8c03a808681df 0x9cc026844e810f 0x2a607580a8809b 0xf5421383c303bd) (w 0x40e17f800081d7 0x29610980a501d5 0xb52075c2fd047d 0xc9416880870002)) (q (w 0x64c0318019019a 0x11fc06d848e810f 0x426029854681b7 0xa1207fc0ff05a9) (w 0x88402582cb02ea 0xefc14982570a86 0x1c41d9404b81be 0x43e0a6820880e3))) (q (q (w 0x182088c2d1066d 0x1ba089c187008a 0xec065406f81d6 0x38c00640318062) (w 0x3340188192801b 0x86c2cf84fc8063 0x4419a403b843e 0x2a619280a881c7)) (q (w 0x27206dc0db0959 0xb44073818f024e 0xd0c2d940e780f6 0x3fa075c137072a) (w 0x2141be40ff8646 0x3a41878338822b 0xa5c03b40e9864a 0xb6193802c822f))))) (q (q (q (q (w 0x35208cc29305d1 0xb0206ac089003e 0x20e008808303fa 0x8e16980890045) (w 0x15a038c29700e1 0x83202fc05f04c2 0x2a406d411b84e6 0x1840908576823b)) (q (w 0x4041148520823f 0x11602380450442 0x9f200ac01500b1 0x167a094c0cd0022) (w 0x4a4070833d01ca 0x39603380cd0022 0xcf42cf80210029 0x4407280c301b6))) (q (q (w 0x167a00ac067019a 0x44061833d019e 0x8a010c067019a 0x8e19e859f018e) (w 0x28404d807f0089 0x8c070801f01aa 0x33400a80210112 0x7c041401580ce)) (q (w 0x5403180190112 0x560028067019a 0x44c0c680990201 0x33400f80610112) (w 0x3840c9845b008e 0x86033801505a2 0x184032811f0295 0x11c066805900aa)))) (q (q (q (w 0x7c01080e10326 0xb4403380e108b6 0x4740614015802a 0x19c00a802180c6) (w 0xb442cf8336802b 0x4406d80e10032 0x5411d8067019a 0x170416582c28047)) (q (w 0x3c011801f0186 0x5403380110026 0xb2c146801c801f 0x19c00880db0b82) (w 0x40c19b4013802a 0x7e1688011003b 0xb4404180cd0026 0x1406680130112))) (q (q (w 0x1a40614013801e 0x8e00980670022 0xcfc0838249095d 0x12400b835f06a2) (w 0x43c104805f01f6 0x32c259807d06ee 0x9b406680bb007a 0x98411b8193001e)) (q (w 0x38416680bf096a 0x97c1f08003096e 0x8ac00280150902 0x4c061802308b6) (w 0x13a424080df00ce 0x540618023059a 0x6fa007c01300ce 0x19c0618089021a))))))) (q (q (q (q (q (q (w 0x8ac16283ab0026 0x40405d80cb012e 0x6d4297820501be 0x1400180cd001e) (w 0x13a424080890326 0x8c166845b04c2 0x19c00a80130186 0xb9a001c08f0022)) (q (w 0x160088295015e 0x4400282eb0011 0x1603381930006 0xc00480b301b9) (w 0x3e00280670326 0x1ec2c8845b0171 0x14183800f010a 0x19c07081930186))) (q (q (w 0x2bc03784b6800b 0x19c0c98011052a 0xc240598118801f 0x4400784b70012) (w 0x3e03381930006 0x4e006807d021d 0x8bc00982e3057d 0x884013805900ae)) (q (w 0xdc125830308b6 0x30c06680110082 0xf4403380e10326 0x1644013804e8027) (w 0x69c0554015860e 0x1ec14a8077002a 0xc06680130012 0x19c07081930186)))) (q (q (q (w 0x2bc004401387a2 0x1400780130166 0x1600180670326 0x4417f80cd0221) (w 0x14033811d000a 0x18c07f8018801f 0x16002800f00ce 0x16402e81230055)) (q (w 0x19c0548086801f 0x63c07381388027 0xb4400180cd010a 0xb44066801c802b) (w 0x4c00880db0032 0x34416e401380ce 0x9a412484330872 0x12bc13683d10762))) (q (q (w 0xa2c0098223000a 0x5c0e484b6802f 0x64c06682af079e 0x4c061808b01c2) (w 0x15440e4401780ce 0x30c0458193003b 0x3e41cc402380ce 0x8c25b84b506ee)) (q (w 0x10cc202846f08ba 0x14257826d04d2 0x38416680bf0446 0x22c00880170582) (w 0xec403380130186 0x8e00882c4802f 0xf425980d107ed 0x12d425b828b095e))))) (q (q (q (q (w 0x2fc0c98023003a 0x19c06182cd01c2 0x30c00b80050116 0xafa00ec0670026) (w 0x161a011c011051a 0x74061802b8022 0x4e00b80670026 0x200bc0810195)) (q (w 0xb4c05c401d800a 0xfac03584a8808b 0x954124826706ea 0x28c00380730966) (w 0x11c06584ab095e 0x3340228221003a 0xa3c0428013000a 0x63a003c07b0022))) (q (q (w 0xb440738093034a 0x19c066800701c2 0x21407780850006 0x419e400780ce) (w 0x1160098005019a 0x12a2011c2ab0045 0x3d4027c3eb0306 0x8c110826706ea)) (q (w 0x9240da81ad013a 0x53425981c90202 0x1740a08025004e 0x28c076803900b2) (w 0x4c06680cb0062 0x10400284af0956 0x64c00180070012 0x74033804501c2)))) (q (q (q (w 0x18409080a08047 0x36402e4039804a 0x724080810f02a6 0xb0c11382210072) (w 0x4400980cd0116 0xc00380090082 0x1fc03e801d01c2 0x19c02281930046)) (q (w 0xdd40b1816a803b 0x50413380290966 0x14c07684a90002 0x4c0248037006a) (w 0x88400284af0956 0x2402082cd05a6 0x3840c98003000e 0x8e033801d05a2))) (q (q (w 0x9241ba804f0711 0xc425980a304ce 0x12bc000803d001a 0x19c07081930082) (w 0x9404a814d0392 0x104011805900ba 0x38425580090442 0xb4416682d30326)) (q (w 0x19c0668007003a 0x1e00980050006 0xe22006c033002d 0xf412a826702a6) (w 0x11c01d800f001a 0x14ac16582cf06de 0x18c06d80e9008a 0x1400980070186)))))) (q (q (q (q (q (w 0xc03380cd0022 0xefc01b8504800b 0x4542c88009004e 0xa4c08c81a90a7a) (w 0xc0668011016a 0x19c07081930186 0x1ec08b4007800a 0xc00481a3015a)) (q (w 0x19c0c980c3000a 0x16405f80ea801b 0x4040128141006e 0x3340fb81f303de) (w 0x4dc07080410186 0x140338193001a 0x1fc00080d2801f 0x1400380c3001e))) (q (q (w 0x3e0338193001a 0x116c11082270191 0x3340308267024a 0x40401280d300fe) (w 0x1c00081f303de 0x140c9800d0082 0x4e03380e10186 0x5bc23781590995)) (q (w 0x9b422784310866 0x12bc25a83890026 0x424254800f0966 0x7dc25b81f30092) (w 0x1040588007007e 0x64c00280e1001a 0x634030401380ce 0x4040128013017e)))) (q (q (q (w 0x34c0f981ef00fe 0x1c06180cd0002 0x64c0068041000a 0x12da000c06701c2) (w 0x12d40fb80d106e6 0x1640b1818d04da 0xd40808025005e 0x3c25980070262)) (q (w 0x34070804103de 0x1403380c30326 0x1b402c4013819a 0x7cc080401d804a) (w 0x4c0008037003a 0x34020800f03de 0x30c00280cd000e 0x603380e10326))) (q (q (w 0x33414785c10675 0xc00482d10022 0x5419d40078002 0xb4400380190012) (w 0xc03380cd0022 0xe03380210002 0x104165836f002d 0x32c15085c0800f)) (q (w 0x167a006c103067a 0x1c00682bf044e 0x1406680b10082 0x244031800301b6) (w 0x3e008800100ce 0x32c2e082a908bd 0x1c006800f067a 0x18c06d80b10082))))) (q (q (q (q (w 0x400280cd0122 0x2001c0670006 0x1603380870152 0x123c002801f0031) (w 0x19c06680010006 0x12a4008819a8003 0x1600883e48007 0x1e12c81fb0011)) (q (w 0xc24003400d8022 0x6fa003c0110526 0x81c046802d06d6 0x118416880a703c6) (w 0x7ec2ce8335000e 0x12c08c80790ade 0x1e00882fd0526 0x1c401684f9037d))) (q (q (w 0x3405385690342 0x2f4101811903f6 0x1c00882930ade 0x3600882d4800f) (w 0x1d2007c01103f5 0x4405b40138022 0x584001401182ae 0x3f425a84b104de)) (q (w 0x4c062800c802b 0x34028800a801b 0x16b408d847e8017 0x5bc1d884af0016) (w 0x12ac256803d000e 0xc0338015096a 0x7c4003c0f70002 0x360cf80068017)))) (q (q (q (w 0x1a009c535000d 0x163c003401586c6 0x6622f8006802f 0x1a00ec08f000d) (w 0x6c00340118022 0x1e0fa80068037 0x7e258810501e5 0x27c00f80f70969)) (q (w 0x12b4061800d0006 0x440078008803f 0x3e00180bd0526 0x16c1ee80f104cd) (w 0x14ac15880430032 0x49c09085c101c6 0x134009801708fe 0x108c257810b080a))) (q (q (w 0x3c00481010182 0x27c00e800b09e2 0x1400381db0036 0x3dc25a84b3001a) (w 0x292002c0030002 0x12cc00284b706ee 0x3dc25a84ad02de 0x7c01e80030002)) (q (w 0x35c0b0400780ce 0x12c400180f7096a 0x52000c001095a 0x1401580130696) (w 0x1c168808b0602 0x12b401e8001001a 0xce 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568945 : (runProg 5 (evenMask 217) (s2568945,get4 s2568945 0) p2568945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h15 h39 h59 h79 h94 h95 h115 h124 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u60 := (R (R (R Z3979 u15 15) u79 79) u124 124)
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have u27 := (R u63 (R u60 (R u59 Z3025 59) 60) 63)
  have u91 := (R (R (R Z3964 u15 15) u27 27) u79 79)
  have u107 := (R (R (R Z3970 u15 15) u43 43) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have good : Claims4 f s2568945 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u94 Z1542 94),Z3491,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z509 u66 66),Z2056,Z3900,(R Z509 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2361,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1217,Z2787,Z1217,Z1217⟩⟩,⟨⟨Z174,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3613,Z174⟩,⟨Z616,(R u98 Z2152 98),Z3951,Z616⟩,⟨(R u82 Z1007 82),Z2380,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2906 u128 128),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z275,(R u98 Z1841 98),Z3758,Z275⟩,⟨(R Z695 u30 30),(R (R u107 Z2219 107) u123 123),Z4056,(R Z695 u30 30)⟩,⟨(R u18 Z1088 18),(R (R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51) u57 57),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z3017 u114 114) u124 124),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩,⟨⟨Z405,(R u98 Z1944 98),Z3829,Z405⟩,⟨Z797,(R (R Z2300 u47 47) u61 61),Z797,Z797⟩,⟨(R Z1180 u95 95),(R (R Z2721 u55 55) u61 61),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3224 u125 125) u128 128),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u94 Z1548 94),Z3536,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u107 Z547 107),(R Z2060 u103 103),Z3914,(R u107 Z547 107)⟩,⟨(R u115 Z950 115),Z2365,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1225,(R Z2801 u114 114),Z1225,Z1225⟩⟩,⟨⟨(R Z190 u66 66),(R u107 Z1781 107),Z3618,(R Z190 u66 66)⟩,⟨Z638,(R u98 Z2163 98),(R (R Z3963 u15 15) u79 79),Z638⟩,⟨(R u82 Z1011 82),Z2435,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),(R u121 Z2947 121),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z300,(R u39 Z1866 39),Z3763,Z300⟩,⟨(R u94 Z717 94),(R u60 Z2242 60),Z4069,(R u94 Z717 94)⟩,⟨(R u82 Z1108 82),(R u115 Z2633 115),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u60 Z1407 60),(R u60 (R u59 Z3079 59) 60),(R u60 Z1407 60),(R u60 Z1407 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3854,(R u65 Z440 65)⟩,⟨Z817,(R Z2325 u125 125),Z817,Z817⟩,⟨Z1187,Z2736,Z1187,Z1187⟩,⟨(R u94 Z1528 94),Z3321,(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1629 u30 30) u31 31) u64 64),Z3543,(R u65 Z117 65)⟩,⟨Z565,(R u121 Z2096 121),Z3924,Z565⟩,⟨(R u115 (R u91 Z961 91) 115),Z2370,(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,⟨Z1230,(R u127 (R u115 Z2837 115) 127),Z1230,Z1230⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1827 98),Z3680,(R u65 Z227 65)⟩,⟨Z652,(R u107 Z2200 107),(R (R Z3972 u15 15) u79 79),Z652⟩,⟨Z1057,(R (R Z2460 u47 47) u64 64),Z1057,Z1057⟩,⟨(R u82 Z1329 82),(R (R (R u121 Z2960 121) u123 123) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1900 u97 97) u103 103),Z3801,(R u39 Z319 39)⟩,⟨Z789,(R u107 Z2256 107),Z4124,Z789⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R u115 Z2644 115) u123 123),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u91 Z1425 91),Z3177,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨(R u65 Z449 65),(R u39 Z2020 39),Z3875,(R u65 Z449 65)⟩,⟨Z823,Z2332,Z823,Z823⟩,⟨Z1192,(R Z2750 u125 125),Z1192,Z1192⟩,⟨(R u94 Z1533 94),Z3335,(R u94 Z1533 94),(R u94 Z1533 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1657 u95 95) u128 128),Z3591,(R u65 Z127 65)⟩,⟨Z612,(R u121 Z2109 121),Z3939,Z612⟩,⟨(R u18 Z981 18),Z2376,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2880 u55 55) u64 64),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1837 98),Z3735,(R u65 Z237 65)⟩,⟨(R Z665 u79 79),(R u107 Z2209 107),Z4019,(R Z665 u79 79)⟩,⟨(R Z1070 u81 81),(R Z2485 u128 128),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R u91 Z1388 91) u95 95),(R u60 Z2978 60),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨Z401,(R u98 Z1936 98),Z3813,Z401⟩,⟨Z793,(R Z2275 u124 124),Z4136,Z793⟩,⟨(R (R Z1151 u31 31) u55 55),(R u60 Z2665 60),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1447,(R (R (R Z3201 u30 30) u61 61) u64 64),Z1447,Z1447⟩⟩,⟨⟨(R Z483 u2 2),Z2052,Z3881,(R Z483 u2 2)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2356,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1210,(R Z2776 u50 50),Z1210,Z1210⟩,⟨(R u94 Z1538 94),Z3417,(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z1545 94),Z3493,(R u65 Z24 65)⟩,⟨(R Z510 u66 66),Z2057,Z3902,(R Z510 u66 66)⟩,⟨Z917,Z2362,Z917,Z917⟩,⟨Z1218,Z2788,Z1218,Z1218⟩⟩,⟨⟨Z176,Z1746,Z3614,Z176⟩,⟨Z618,(R u98 Z2154 98),Z3952,Z618⟩,⟨(R u82 Z1008 82),(R u127 Z2411 127),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u121 Z1280 121),(R Z2907 u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z277,Z1850,Z3759,Z277⟩,⟨(R u94 Z707 94),(R (R u107 Z2221 107) u123 123),Z4060,(R u94 Z707 94)⟩,⟨(R u18 Z1089 18),(R u121 (R u115 Z2525 115) 121),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R u60 (R u59 Z3073 59) 60),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z1948 98),Z3830,(R u1 Z415 1)⟩,⟨Z814,Z2307,Z814,Z814⟩,⟨Z1182,(R (R Z2722 u55 55) u61 61),Z1182,Z1182⟩,⟨(R u94 Z1479 94),(R u127 Z3260 127),(R u94 Z1479 94),(R u94 Z1479 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 Z1551 94),Z3538,(R u1 Z100 1)⟩,⟨(R u107 (R u91 Z548 91) 107),Z2064,Z3917,(R u107 (R u91 Z548 91) 107)⟩,⟨(R u115 (R u91 Z952 91) 115),Z2367,(R u115 (R u91 Z952 91) 115),(R u115 (R u91 Z952 91) 115)⟩,⟨Z1226,(R Z2804 u114 114),Z1226,Z1226⟩⟩,⟨⟨(R Z191 u66 66),(R u115 (R u107 Z1792 107) 115),Z3619,(R Z191 u66 66)⟩,⟨(R Z639 u15 15),Z2166,(R (R Z3965 u15 15) u79 79),(R Z639 u15 15)⟩,⟨Z1023,(R (R Z2456 u47 47) u64 64),Z1023,Z1023⟩,⟨(R u82 Z1323 82),(R u121 Z2948 121),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u39 Z307 39),Z1887,Z3764,(R u39 Z307 39)⟩,⟨Z719,(R u107 Z2250 107),Z4070,Z719⟩,⟨(R u82 Z1109 82),(R u115 Z2636 115),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u60 Z1413 60),(R u60 (R u59 Z3080 59) 60),(R u60 Z1413 60),(R u60 Z1413 60)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3866,(R u65 Z443 65)⟩,⟨Z818,(R Z2326 u125 125),Z818,Z818⟩,⟨Z1189,Z2739,Z1189,Z1189⟩,⟨(R u94 Z1529 94),Z3325,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1630 u30 30) u31 31) u64 64),Z3553,(R u65 Z118 65)⟩,⟨Z581,(R u121 (R u107 Z2102 107) 121),Z3930,Z581⟩,⟨(R u115 Z962 115),Z2371,(R u115 Z962 115),(R u115 Z962 115)⟩,⟨Z1235,(R u127 Z2841 127),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1828 98),Z3682,(R u65 Z231 65)⟩,⟨Z653,(R u107 Z2201 107),(R (R Z3976 u15 15) u79 79),Z653⟩,⟨Z1059,Z2462,Z1059,Z1059⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R (R u121 Z2961 121) u123 123) u125 125),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z329,(R (R Z1901 u97 97) u103 103),Z3803,Z329⟩,⟨Z790,(R u107 Z2258 107),Z4128,Z790⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R u115 Z2645 115) u123 123),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u91 Z1426 91),(R (R Z3198 u61 61) u64 64),(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩,⟨⟨(R u65 Z450 65),(R u39 Z2021 39),Z3877,(R u65 Z450 65)⟩,⟨(R Z826 u79 79),Z2333,(R Z826 u79 79),(R Z826 u79 79)⟩,⟨Z1197,(R Z2752 u125 125),Z1197,Z1197⟩,⟨(R u94 Z1534 94),Z3337,(R u94 Z1534 94),(R u94 Z1534 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1735 98),Z3594,(R u65 Z128 65)⟩,⟨Z613,(R u34 Z2132 34),(R (R Z3940 u15 15) u79 79),Z613⟩,⟨(R u82 Z997 82),Z2377,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u121 Z1268 121),(R (R Z2881 u55 55) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1838 98),Z3739,(R u65 Z238 65)⟩,⟨(R Z670 u79 79),(R u107 Z2211 107),Z4030,(R Z670 u79 79)⟩,⟨(R Z1072 u81 81),(R Z2486 u128 128),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R u121 Z2997 121),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨Z402,(R u98 Z1937 98),Z3823,Z402⟩,⟨Z794,Z2276,Z4137,Z794⟩,⟨(R (R Z1153 u31 31) u55 55),(R u115 Z2679 115),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z3220,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z486,Z2053,Z3895,Z486⟩,⟨(R u82 Z906 82),Z2357,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1211,Z2781,Z1211,Z1211⟩,⟨(R u94 Z1539 94),Z3445,(R u94 Z1539 94),(R u94 Z1539 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z1546 94),Z3496,(R u65 Z25 65)⟩,⟨(R u107 Z542 107),(R Z2058 u103 103),Z3903,(R u107 Z542 107)⟩,⟨(R (R (R Z941 u17 17) u27 27) u51 51),Z2363,(R (R (R Z941 u17 17) u27 27) u51 51),(R (R (R Z941 u17 17) u27 27) u51 51)⟩,⟨Z1223,Z2794,Z1223,Z1223⟩⟩,⟨⟨Z184,(R (R (R Z1770 u33 33) u43 43) u51 51),Z3615,Z184⟩,⟨Z628,(R u98 Z2157 98),Z3956,Z628⟩,⟨(R u82 Z1009 82),(R u127 (R u107 Z2414 107) 127),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1302 18),(R Z2909 u128 128),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨Z287,Z1852,Z3761,Z287⟩,⟨(R u94 Z713 94),(R (R u107 Z2222 107) u123 123),Z4061,(R u94 Z713 94)⟩,⟨(R u82 Z1103 82),(R u115 Z2621 115),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1394,(R u60 (R u59 Z3074 59) 60),Z1394,Z1394⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1949 98),Z3831,(R u1 Z423 1)⟩,⟨Z815,(R Z2323 u125 125),Z815,Z815⟩,⟨Z1184,(R (R Z2724 u55 55) u61 61),Z1184,Z1184⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1606,Z3540,(R u1 Z101 1)⟩,⟨(R u107 (R u91 Z554 91) 107),(R u121 (R u107 Z2093 107) 121),Z3918,(R u107 (R u91 Z554 91) 107)⟩,⟨(R u115 Z953 115),Z2368,(R u115 Z953 115),(R u115 Z953 115)⟩,⟨Z1227,(R Z2805 u114 114),Z1227,Z1227⟩⟩,⟨⟨(R u1 Z205 1),Z1799,Z3620,(R u1 Z205 1)⟩,⟨Z650,(R u107 Z2197 107),(R (R Z3966 u15 15) u79 79),Z650⟩,⟨Z1038,(R (R Z2458 u47 47) u64 64),Z1038,Z1038⟩,⟨(R u94 (R u82 Z1325 82) 94),(R u121 Z2958 121),(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨(R u39 Z310 39),Z1898,Z3765,(R u39 Z310 39)⟩,⟨Z777,(R u107 Z2253 107),Z4074,Z777⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R u115 Z2641 115) u123 123),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u91 Z1421 91),(R u60 (R u59 Z3081 59) 60),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u65 Z446 65),Z2011,Z3873,(R u65 Z446 65)⟩,⟨Z820,(R Z2328 u125 125),Z820,Z820⟩,⟨Z1190,(R Z2747 u125 125),Z1190,Z1190⟩,⟨(R u94 Z1530 94),Z3327,(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1631 u31 31) u64 64),Z3560,(R u65 Z125 65)⟩,⟨Z606,(R u107 Z2103 107),Z3935,Z606⟩,⟨(R u115 (R u91 Z963 91) 115),Z2374,(R u115 (R u91 Z963 91) 115),(R u115 (R u91 Z963 91) 115)⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),(R u127 (R u115 Z2843 115) 127),(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1829 98),Z3686,(R u65 Z232 65)⟩,⟨Z654,(R u107 Z2205 107),(R (R Z3977 u15 15) u79 79),Z654⟩,⟨Z1063,(R Z2482 u128 128),Z1063,Z1063⟩,⟨(R u94 (R u82 Z1332 82) 94),(R (R (R u121 Z2964 121) u123 123) u125 125),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z332,(R (R Z1904 u97 97) u103 103),Z3806,Z332⟩,⟨Z791,Z2262,Z4129,Z791⟩,⟨(R u82 Z1121 82),(R (R u115 Z2646 115) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u91 Z1428 91),(R (R (R Z3199 u30 30) u61 61) u64 64),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨(R u65 Z452 65),Z2031,Z3878,(R u65 Z452 65)⟩,⟨(R Z827 u79 79),Z2339,(R Z827 u79 79),(R Z827 u79 79)⟩,⟨Z1200,Z2753,Z1200,Z1200⟩,⟨(R u94 Z1535 94),Z3339,(R u94 Z1535 94),(R u94 Z1535 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1736 98),Z3595,(R u65 Z129 65)⟩,⟨Z614,(R u98 Z2148 98),Z3945,Z614⟩,⟨(R u82 Z998 82),Z2378,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u91 Z1273 91),(R (R Z2883 u55 55) u64 64),(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1839 98),Z3741,(R u65 Z239 65)⟩,⟨Z671,(R u107 Z2214 107),Z4050,Z671⟩,⟨(R Z1074 u81 81),(R Z2487 u128 128),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R u121 Z2998 121),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩,⟨⟨Z403,(R u98 Z1942 98),Z3826,Z403⟩,⟨Z795,(R (R Z2297 u47 47) u61 61),Z4140,Z795⟩,⟨(R (R Z1154 u31 31) u55 55),(R u115 Z2680 115),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R u94 Z3221 94),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z497,Z2054,Z3896,Z497⟩,⟨(R u82 Z907 82),Z2358,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1212,Z2782,Z1212,Z1212⟩,⟨(R u94 Z1540 94),Z3458,(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u94 Z1547 94),Z3505,(R u65 Z28 65)⟩,⟨(R u91 Z546 91),(R Z2059 u103 103),Z3908,(R u91 Z546 91)⟩,⟨(R u91 Z948 91),Z2364,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1224,(R Z2800 u114 114),Z1224,Z1224⟩⟩,⟨⟨Z185,(R u115 (R u107 Z1780 107) 115),Z3617,Z185⟩,⟨Z637,(R u98 Z2160 98),Z3960,Z637⟩,⟨(R u82 Z1010 82),(R u127 (R u107 Z2420 107) 127),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R Z2910 u128 128),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z288,(R u39 Z1854 39),Z3762,Z288⟩,⟨Z715,Z2223,Z4064,Z715⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u115 Z2632 115),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1406,(R u60 (R u59 Z3075 59) 60),Z1406,Z1406⟩⟩,⟨⟨(R u1 Z424 1),Z1955,Z3832,(R u1 Z424 1)⟩,⟨Z816,Z2324,Z816,Z816⟩,⟨Z1186,(R (R Z2726 u55 55) u61 61),Z1186,Z1186⟩,⟨(R u94 Z1527 94),Z3317,(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z1628 u30 30) u31 31) u64 64),Z3542,(R u65 Z116 65)⟩,⟨(R u107 (R u91 Z558 91) 107),(R u107 Z2094 107),(R (R Z3919 u15 15) u79 79),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z960 91),Z2369,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z1228,(R u127 Z2834 127),Z1228,Z1228⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1826 98),Z3651,(R u65 Z226 65)⟩,⟨Z651,(R u107 Z2198 107),(R (R Z3971 u15 15) u79 79),Z651⟩,⟨Z1053,(R (R Z2459 u47 47) u64 64),Z1053,Z1053⟩,⟨(R u82 Z1328 82),(R (R (R u121 Z2959 121) u123 123) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1899 u97 97) u103 103),Z3774,(R u39 Z316 39)⟩,⟨Z788,(R u107 Z2254 107),Z4075,Z788⟩,⟨(R u82 Z1115 82),(R (R u115 Z2642 115) u123 123),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u91 Z1423 91),(R u60 Z3085 60),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨(R u65 Z447 65),(R u39 Z2019 39),Z3874,(R u65 Z447 65)⟩,⟨Z821,Z2329,Z821,Z821⟩,⟨Z1191,(R Z2748 u125 125),Z1191,Z1191⟩,⟨(R u94 Z1532 94),Z3328,(R u94 Z1532 94),(R u94 Z1532 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 Z1646 94),Z3589,(R u65 Z126 65)⟩,⟨Z607,(R u121 (R u107 Z2106 107) 121),Z3936,Z607⟩,⟨Z970,Z2375,Z970,Z970⟩,⟨(R u91 Z1262 91),(R u127 (R u115 Z2850 115) 127),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1836 98),Z3733,(R u65 Z233 65)⟩,⟨Z663,(R u107 Z2207 107),(R (R Z3980 u15 15) u79 79),Z663⟩,⟨Z1069,(R Z2484 u128 128),Z1069,Z1069⟩,⟨(R u91 Z1370 91),Z2965,(R u91 Z1370 91),(R u91 Z1370 91)⟩⟩,⟨⟨Z400,(R u98 Z1932 98),Z3808,Z400⟩,⟨Z792,Z2267,Z4132,Z792⟩,⟨Z1129,Z2647,Z1129,Z1129⟩,⟨(R Z1446 u124 124),(R (R (R Z3200 u30 30) u61 61) u64 64),(R Z1446 u124 124),(R Z1446 u124 124)⟩⟩,⟨⟨Z455,Z2051,Z3879,Z455⟩,⟨(R u18 Z891 18),Z2345,(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1202,Z2755,Z1202,Z1202⟩,⟨(R u94 Z1536 94),Z3341,(R u94 Z1536 94),(R u94 Z1536 94)⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1739 98),Z3596,Z172⟩,⟨Z615,(R u98 Z2151 98),Z3946,Z615⟩,⟨(R u82 Z1000 82),Z2379,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2884 u55 55) u64 64),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z244,(R u98 Z1840 98),Z3756,Z244⟩,⟨(R Z694 u30 30),(R (R u107 Z2217 107) u123 123),Z4055,(R Z694 u30 30)⟩,⟨Z1076,Z2488,Z1076,Z1076⟩,⟨(R (R u91 Z1391 91) u123 123),(R u121 Z3001 121),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨Z404,(R u98 Z1943 98),Z3827,Z404⟩,⟨Z796,(R (R Z2299 u47 47) u61 61),Z4158,Z796⟩,⟨(R Z1177 u95 95),(R (R Z2699 u114 114) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R u94 Z3222 94),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z498,Z2055,(R (R Z3897 u15 15) u79 79),Z498⟩,⟨(R u82 Z910 82),Z2359,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1213,Z2783,Z1213,Z1213⟩,⟨(R u94 Z1541 94),Z3488,(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568945 ok2568945)
