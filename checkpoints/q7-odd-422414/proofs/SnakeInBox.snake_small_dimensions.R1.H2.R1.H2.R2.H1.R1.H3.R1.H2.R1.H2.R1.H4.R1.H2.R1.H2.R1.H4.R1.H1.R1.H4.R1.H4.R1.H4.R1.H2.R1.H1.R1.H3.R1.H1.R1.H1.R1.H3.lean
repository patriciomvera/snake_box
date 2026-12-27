import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 17314168838) (lf 126456051843126) (lf 17314168838) (lf 17314168838)) (lf 58827831861259) (lf 7583948873) (lf 66528306159701)) (node (lf 1269909) (lf 1378133375436881971) (lf 118211594469526) (lf 3473695)) (node (lf 32437673615371) (lf 1116994424628740248) (lf 105180088500219139439820828) (lf 3424599)) (node (lf 53328528744465) (lf 126458200129735) (lf 13282160193960348811304) (lf 3441021))) (node (node (node (lf 5033385995) (lf 1785946) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 63228026200147) (lf 66527500640313)) (node (lf 1237015) (lf 7852171315) (lf 66526963769369) (lf 3326247)) (node (lf 981886983952629915) (lf 846779546229620890) (lf 6510338079) (lf 3514795)) (node (lf 160532187676712) (lf 1044953874296258696) (lf 1630362445917274154) (lf 113259361976336))) (node (node (node (lf 25840603750407) (lf 123159664394326) (lf 25840603750407) (lf 25840603750407)) (lf 11142112670088899674126) (lf 1744981) (lf 208914994659388)) (node (lf 12282224791) (lf 31339772698647) (lf 9150593986187843240136) (lf 3424567)) (node (lf 8117414157133615939732) (lf 103916332482716) (lf 123709823844512) (lf 3359083)) (node (lf 127005338443943) (lf 128657491869899) (lf 7315497005) (lf 128653061865496))) (node (node (node (lf 2214731791) (lf 131956831289446) (lf 2214731791) (lf 2214731791)) (lf 62125695688721) (lf 16443416725) (lf 3350935)) (node (lf 119307280490633) (lf 66524279136309) (lf 120960977617050) (lf 3293509)) (node (lf 88521357582479) (lf 1630279) (lf 1612345298024710182) (lf 3506547)) (node (lf 11342766217) (lf 5302214727) (lf 132506990739632) (lf 117658348077086)))) (node (node (node (node (lf 2617434119) (lf 1523770) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 7583948817) (lf 8121131093)) (node (lf 1466519) (lf 12282405043) (lf 48934106603545) (lf 3211553)) (node (lf 10404224882845128286218) (lf 33539064487979) (lf 121510733455517) (lf 3359067)) (node (lf 88521357631633) (lf 5973286983) (lf 136904835915977) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 1966192) (lf 112711552868493) (lf 112711552868493)) (lf 11611234445) (lf 1522279352254496851) (lf 1693419987324829752)) (node (lf 47830433718279) (lf 12416622771) (lf 119311441764505) (lf 3457325)) (node (lf 51131384569883) (lf 846779546229620890) (lf 6376054863) (lf 3260771)) (node (lf 12081004712) (lf 58829979639883) (lf 129207851638955) (lf 128652524994576))) (node (node (node (lf 81605370723237347941498886) (lf 136353804124246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510351) (lf 6241853525) (lf 2040049)) (node (lf 1253401) (lf 11437260579666835849238) (lf 51133398278171) (lf 3277113)) (node (lf 18144022454295) (lf 4228341791) (lf 194621209362531) (lf 3506539)) (node (lf 126455515512999) (lf 7315497035) (lf 130307900154029) (lf 100066027552796))) (node (node (node (lf 97316511015053) (lf 136355146301546) (lf 97316511015053) (lf 97316511015053)) (lf 97318524493969) (lf 48934106587159) (lf 3514795)) (node (lf 6789122479188201341064) (lf 66524279119897) (lf 1810525) (lf 3342663)) (node (lf 87971601760398) (lf 47834057990151) (lf 127558852821190) (lf 3252619)) (node (lf 15637815465) (lf 12322848423038629232654) (lf 63228563054643) (lf 128653464518686)))) (node (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 102266259734699) (lf 7584096329) (lf 136905641320629)) (node (lf 1728691) (lf 16308936883) (lf 66526426882121) (lf 3195173)) (node (lf 120407194837147) (lf 11584834534455804051498) (lf 1008927827197329612) (lf 3490139)) (node (lf 123705863954577) (lf 598025) (lf 1117024664621465768) (lf 3506559))) (node (node (node (lf 17043571204107) (lf 119860592590926) (lf 17043571204107) (lf 17043571204107)) (lf 15906250925) (lf 133605361361107) (lf 16712016089)) (node (lf 47832447049751) (lf 12416622741) (lf 136903762043081) (lf 3506479)) (node (lf 121506572230797) (lf 4094124077) (lf 53332555800609) (lf 3408231)) (node (lf 56628540153895) (lf 12175328513094859710474) (lf 129758144315562) (lf 100065759117336))) (node (node (node (lf 113811198828687) (lf 131956025983066) (lf 113811198828687) (lf 113811198828687)) (lf 96768768688294) (lf 14564368595) (lf 3162371)) (node (lf 84628054252200188107210760) (lf 101717107859607) (lf 12765570287955625000986) (lf 3522875)) (node (lf 34636696870935) (lf 11732412989545260630046) (lf 16242229475) (lf 3285391)) (node (lf 3288670247) (lf 7315628109) (lf 131957301805228) (lf 119857237147676))) (node (node (lf 97316510998665) (lf 132503030800529) (lf 12617996333166656798742) (lf 3244303)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 53332555816989) (lf 3457359)) (node (lf 18144022470673) (lf 12027736546106405347334) (lf 1908841) (lf 3449251)) (node (lf 8560118009301034123400) (lf 113813011087502) (lf 1666395090623021106) (lf 100067235512366)))) (node (node (node (node (lf 1812062219) (lf 133053390143546) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 12396644405983100600336) (lf 2039929)) (node (lf 14295441557) (lf 16308986035) (lf 53332287332377) (lf 3326245)) (node (lf 12550660251) (lf 103916399648939) (lf 1008927826794610844) (lf 3375457)) (node (lf 123705863905425) (lf 13490512009) (lf 59930565173323) (lf 86871082516496))) (node (node (node (lf 43433863553039) (lf 131955220676686) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 14698602707) (lf 7852630077)) (node (lf 14429659287) (lf 9002857885867424759956) (lf 136903762026649) (lf 3277107)) (node (lf 121508719730837) (lf 103916399665309) (lf 15101305049) (lf 3178857)) (node (lf 56628540137479) (lf 129207314800843) (lf 7315742797) (lf 117657945423896))) (node (node (node (lf 113261375897743) (lf 128657893703776) (lf 113261375897743) (lf 113261375897743)) (lf 1450033) (lf 16443449557) (lf 3260675)) (node (lf 119307280507017) (lf 101167352037526) (lf 121510733373595) (lf 3178821)) (node (lf 86441664369572614550798350) (lf 1679561) (lf 57731273482279) (lf 3359091)) (node (lf 7046832169) (lf 15906611405) (lf 7584161841) (lf 136349911810076))) (node (node (lf 792721505079378060) (lf 32439284441139) (lf 972895731106496662) (lf 3490077)) (node (lf 32437673631771) (lf 136901614297241) (lf 6241869853) (lf 3293523)) (node (lf 53328528793617) (lf 127008023060679) (lf 66527500755017) (lf 3219847)) (node (lf 58827831877675) (lf 6510207053) (lf 134156727763122) (lf 113261912113206))))) (node (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 10994520702001000833034) (lf 5302198289) (lf 66528306159669)) (node (lf 1466517) (lf 1378164161762459699) (lf 1777753) (lf 3490079)) (node (lf 50029859659787) (lf 1116994424628641944) (lf 123709890978005) (lf 3473751)) (node (lf 10625473221738958618640) (lf 126458200178887) (lf 13282196226605859799080) (lf 3506557))) (node (node (node (lf 5033517067) (lf 1835104) (lf 5033517067) (lf 5033517067)) (lf 90673421238059478307651596) (lf 63228026216531) (lf 1693419988130267224)) (node (lf 17044108140551) (lf 4094107701) (lf 66526426767385) (lf 3162411)) (node (lf 1286173) (lf 103366643826858) (lf 6376087639) (lf 3539297)) (node (lf 1417385) (lf 1663051) (lf 1630361895557480490) (lf 119856431841296))) (node (node (node (lf 43432789794823) (lf 126458199326806) (lf 43432789794823) (lf 43432789794823)) (lf 11142112670088899641358) (lf 5973385299) (lf 208914457788476)) (node (lf 14429708439) (lf 30239992635415) (lf 9150593986187708924056) (lf 3506487)) (node (lf 8117414157133615939724) (lf 103915929829532) (lf 1859683) (lf 3391851)) (node (lf 127005875314855) (lf 1679437) (lf 13429734148749316948012) (lf 131951596797976))) (node (node (node (lf 3288473615) (lf 133056342933606) (lf 3288473615) (lf 3288473615)) (lf 11216124826914660876304) (lf 9003002018649834406036) (lf 3416479)) (node (lf 119309428007061) (lf 31339772715033) (lf 120960977551514) (lf 3342661)) (node (lf 720663361889681550) (lf 47834058006599) (lf 128108608643271) (lf 3539315)) (node (lf 15637749927) (lf 5302214671) (lf 1990771) (lf 119857371365406)))) (node (node (node (node (lf 4764917767) (lf 113262180548666) (lf 4764917767) (lf 4764917767)) (lf 129204361732267) (lf 7584096333) (lf 8121131061)) (node (lf 1728663) (lf 133602945179827) (lf 53332287348809) (lf 3244321)) (node (lf 10404369013426366930954) (lf 33539064487963) (lf 121510733389981) (lf 3391835)) (node (lf 123705863954589) (lf 7047028807) (lf 136904835915945) (lf 3408255))) (node (node (node (lf 112161729937549) (lf 1982578) (lf 112161729937549) (lf 112161729937549)) (lf 15906218155) (lf 120410953392339) (lf 16712114393)) (node (lf 47832447000599) (lf 12685058227) (lf 123709622509769) (lf 3359023)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 6376054815) (lf 3309923)) (node (lf 1368103) (lf 50033081278475) (lf 129758144512202) (lf 131951059927056))) (node (node (node (lf 96217938927759) (lf 123159932829786) (lf 96217938927759) (lf 96217938927759)) (lf 97318524477583) (lf 7852466261) (lf 2040033)) (node (lf 48932092846103) (lf 11437260579116744491030) (lf 51133398212635) (lf 3359035)) (node (lf 18144022454287) (lf 4228309039) (lf 194621209395299) (lf 3539307)) (node (lf 126456052383911) (lf 761933) (lf 132507057627309) (lf 102265050841116))) (node (node (node (lf 88520417992841) (lf 133057014022256) (lf 88520417992841) (lf 88520417992841)) (lf 132503030849705) (lf 47834326425623) (lf 3547567)) (node (lf 7969714099905612644488) (lf 66524279021593) (lf 53332555817045) (lf 3162443)) (node (lf 87421510402190) (lf 56630151012359) (lf 127558852821158) (lf 3375481)) (node (lf 12416524425) (lf 113813078204559) (lf 1666395641519816786) (lf 131951999451166)))) (node (node (node (node (lf 109962438246537) (lf 126456320278586) (lf 109962438246537) (lf 109962438246537)) (lf 128654538801323) (lf 6510157841) (lf 134706483601589)) (node (lf 945853788618670228) (lf 12550856883) (lf 48934106505241) (lf 3227941)) (node (lf 12550643867) (lf 11584834534455804051482) (lf 1008927827197329564) (lf 3539291)) (node (lf 88521223381137) (lf 7047159881) (lf 1117020816129196200) (lf 3539327))) (node (node (node (lf 43431850270727) (lf 123159127523406) (lf 43431850270727) (lf 43431850270727)) (lf 12684992653) (lf 14698586323) (lf 16711884985)) (node (lf 47832446984199) (lf 16443187381) (lf 119311441666201) (lf 3522863)) (node (lf 121508719730843) (lf 4094124061) (lf 6510321697) (lf 3424615)) (node (lf 30239724199943) (lf 120410416455883) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 95668115996815) (lf 133055537627226) (lf 95668115996815) (lf 95668115996815)) (lf 96768768688270) (lf 14832804051) (lf 3187075)) (node (lf 119307280507029) (lf 101167352135846) (lf 12765570287955624935450) (lf 3162431)) (node (lf 34636696870927) (lf 630857) (lf 16242262243) (lf 3375473)) (node (lf 3825541159) (lf 14832738507) (lf 1974385) (lf 123155772080156))) (node (node (lf 6493974569610265067656) (lf 1080961229026328744) (lf 12617996332616565440534) (lf 3522841)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 6241869909) (lf 3490127)) (node (lf 53328528793629) (lf 12027736550504451858438) (lf 66528037642343) (lf 3506553)) (node (lf 1400875) (lf 13893189774) (lf 134706483716307) (lf 1425454)))) (node (node (node (node (lf 2885804043) (lf 136351925076026) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 1728595) (lf 66528306077785)) (node (lf 99516339658901) (lf 1482805) (lf 66526426865689) (lf 3162407)) (node (lf 14698143899) (lf 103916399648923) (lf 6510338139) (lf 3408225)) (node (lf 1008894837821505688) (lf 15638143177) (lf 59930564976683) (lf 100065222246416))) (node (node (node (lf 25840603750411) (lf 133054732320846) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349391) (lf 16309215443) (lf 7852499005)) (node (lf 100615985504407) (lf 1499191) (lf 123709622395033) (lf 3309875)) (node (lf 121508719730829) (lf 103916399599773) (lf 123709890961569) (lf 3211625)) (node (lf 10847144907794660253702) (lf 119860593524939) (lf 7315742765) (lf 119856968712216))) (node (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 26941189365777) (lf 14564368533) (lf 3285391)) (node (lf 101715631349909) (lf 100617260679318) (lf 120410684874907) (lf 3195205)) (node (lf 86441664369572614550765582) (lf 1745097) (lf 1612345848116297798) (lf 3391859)) (node (lf 7046897705) (lf 14832738445) (lf 1657386792527921200) (lf 100066161770526))) (node (node (lf 792721505079378056) (lf 63225610018867) (lf 118761685926038) (lf 3359007)) (node (lf 50029859676187) (lf 136901614280857) (lf 6510321749) (lf 3342675)) (node (lf 18143888220177) (lf 127008023109831) (lf 66527500754985) (lf 3375485)) (node (lf 32438747488267) (lf 7583948877) (lf 133605831098546) (lf 117659958689846))))) (node (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 10994736874783114616842) (lf 7584096335) (lf 7852679253)) (node (lf 1728661) (lf 1378164162030895155) (lf 53332287348821) (lf 3522847)) (node (lf 50031738740763) (lf 1116994424494424216) (lf 123709890977997) (lf 3490135)) (node (lf 10625756950164750401552) (lf 1646665) (lf 132506789404873) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 1884262) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 1522266157846528083) (lf 1693419988130267192)) (node (lf 30238650343447) (lf 7852204085) (lf 123709622509781) (lf 3309867)) (node (lf 33537319477275) (lf 103366643826842) (lf 6376087631) (lf 3162467)) (node (lf 1482921) (lf 50033081294923) (lf 130307900334251) (lf 123154966773776))) (node (node (node (lf 43433863667727) (lf 128657222615126) (lf 43433863667727) (lf 43433863667727)) (lf 11142112669538808283150) (lf 6241820755) (lf 778303)) (node (lf 14429905047) (lf 11437260579666835947558) (lf 1794139) (lf 3522871)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 63229100089443) (lf 3441003)) (node (lf 127005875364007) (lf 630859) (lf 132507057873101) (lf 136349643374616))) (node (node (node (lf 3288604689) (lf 136354877866086) (lf 3288604689) (lf 3288604689)) (lf 97318524526737) (lf 1761367) (lf 3449251)) (node (lf 119309428072601) (lf 66524279136297) (lf 990912328639266970) (lf 3162439)) (node (lf 87971601793174) (lf 56630687899719) (lf 128108608413863) (lf 3277173)) (node (lf 12416589993) (lf 5302181903) (lf 64329148555347) (lf 123155906297886)))) (node (node (node (node (lf 4765048839) (lf 117660227125306) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 6510190609) (lf 13724918087124272185396)) (node (lf 1466523) (lf 12550840499) (lf 66526963769431) (lf 3293473)) (node (lf 10671595675) (lf 33539064422427) (lf 123709890928797) (lf 3440987)) (node (lf 88521357598865) (lf 729161) (lf 128108608430249) (lf 3441023))) (node (node (node (lf 112161730035853) (lf 2031736) (lf 112161730035853) (lf 112161730035853)) (lf 12685025453) (lf 133605092925651) (lf 16712114361)) (node (lf 30238650327047) (lf 16443154611) (lf 136904298930391) (lf 3408175)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 6375989279) (lf 3342691)) (node (lf 30239724216359) (lf 58829174300683) (lf 129758144512170) (lf 136349106503696))) (node (node (node (lf 113810124972175) (lf 126458467762266) (lf 113810124972175) (lf 113810124972175)) (lf 96218744414351) (lf 6241820693) (lf 1974497)) (node (lf 48932092911641) (lf 101717107957927) (lf 50033349713947) (lf 3391803)) (node (lf 18144022421519) (lf 4228309023) (lf 133606435250403) (lf 3244397)) (node (lf 126456052433063) (lf 893005) (lf 131957302050988) (lf 1277980))) (node (node (node (lf 97316511015049) (lf 136355548954736) (lf 97316511015049) (lf 97316511015049)) (lf 132503030849681) (lf 12617996333166656897094) (lf 3383707)) (node (lf 7969822190145161576596) (lf 11511025036863824265240) (lf 53332555817037) (lf 3342667)) (node (lf 1318945) (lf 56630687883271) (lf 127558852591782) (lf 3408249)) (node (lf 15637881001) (lf 13893189830) (lf 1666395641519816754) (lf 133051511095326)))) (node (node (node (node (lf 109962438312073) (lf 128655343566906) (lf 109962438312073) (lf 109962438312073)) (lf 128655344107691) (lf 7583899665) (lf 134706416484532)) (node (lf 10537345173) (lf 133603213631667) (lf 66526426882073) (lf 3260709)) (node (lf 14698127515) (lf 11584834534455803985946) (lf 1008927827197264028) (lf 3342685)) (node (lf 123705863938201) (lf 14564270279) (lf 1117024664621220008) (lf 83572547584016))) (node (node (node (lf 25840603766799) (lf 126457662455886) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 16309199059) (lf 136904835801273)) (node (lf 10671562903) (lf 12685058197) (lf 136903762043033) (lf 3244337)) (node (lf 103914654638229) (lf 4094074909) (lf 6510288929) (lf 3457383)) (node (lf 56628540203047) (lf 129206509478091) (lf 1941613) (lf 1245208))) (node (node (node (lf 113260302041231) (lf 136354072559706) (lf 113260302041231) (lf 113260302041231)) (lf 96768768655502) (lf 16443416787) (lf 3195139)) (node (lf 101715631349911) (lf 101167352135830) (lf 12765570287405265141786) (lf 3350935)) (node (lf 34636696838159) (lf 696397) (lf 1892455) (lf 3441009)) (node (lf 7046766631) (lf 15906480331) (lf 7584194665) (lf 128653330300956))) (node (node (lf 720655664502898824) (lf 1080961228892078224) (lf 119311441748167) (lf 3244315)) (node (lf 1269787) (lf 101717107875993) (lf 51133398294557) (lf 3244369)) (node (lf 18144022437905) (lf 118211393167559) (lf 62129454243913) (lf 3539321)) (node (lf 32438747504683) (lf 13893157006) (lf 134156727894226) (lf 102266795671606)))) (node (node (node (node (lf 5033287691) (lf 1687630) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 50033618231379) (lf 66528306077753)) (node (lf 117108525703317) (lf 3825639475) (lf 66526963769417) (lf 3211559)) (node (lf 120409073901723) (lf 103916399583387) (lf 6510338135) (lf 3440993)) (node (lf 1008894837821505680) (lf 14564270217) (lf 1630362445917470794) (lf 102264245534736))) (node (node (node (lf 43432789794827) (lf 136353267253326) (lf 43432789794827) (lf 43432789794827)) (lf 25841409253391) (lf 16309248211) (lf 208914994790492)) (node (lf 118208171548823) (lf 31339772796967) (lf 136904298930329) (lf 3326259)) (node (lf 6936696433977169445004) (lf 103916332548268) (lf 15101304993) (lf 3309929)) (node (lf 10847144912192706764806) (lf 128656686547147) (lf 7584194637) (lf 123155503644696))) (node (node (node (lf 1140973581) (lf 136354475212896) (lf 1140973581) (lf 1140973581)) (lf 62125695688749) (lf 16443482325) (lf 3293443)) (node (lf 119307817394325) (lf 1515577) (lf 120960977617098) (lf 3227973)) (node (lf 86441664369572064459407374) (lf 1745101) (lf 1612345848116297766) (lf 3424627)) (node (lf 11879653543) (lf 1062970472097464460) (lf 16175177905) (lf 1294366))) (node (node (lf 792721505079361672) (lf 63225878454323) (lf 972895731106496662) (lf 3408159)) (node (lf 32437539397643) (lf 136901614182553) (lf 6510321741) (lf 3359063)) (node (lf 53328528777241) (lf 117661570236615) (lf 66528037642313) (lf 3391869)) (node (lf 58827831894059) (lf 5302231057) (lf 2007157) (lf 119858981978166))))) (node (node (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 10994736881380184383498) (lf 6510206993) (lf 7852679221)) (node (lf 1269911) (lf 102816619602099) (lf 66526426882133) (lf 3178785)) (node (lf 50031738707979) (lf 1531963) (lf 123709890977949) (lf 3539287)) (node (lf 88521357631641) (lf 598087) (lf 132506789404841) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 1917034) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 1522279351986061395) (lf 1693419988130136120)) (node (lf 47830836387863) (lf 7852236853) (lf 136903762043093) (lf 3326251)) (node (lf 51129505521691) (lf 103366643761306) (lf 6376087583) (lf 3228003)) (node (lf 1482925) (lf 58829979623499) (lf 130307900137643) (lf 126453501706256))) (node (node (node (lf 81605370651179753903570950) (lf 131955757547606) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 97318524510375) (lf 7852433491) (lf 25636356158)) (node (lf 118209782210711) (lf 11437260579666835947542) (lf 51133398278219) (lf 3211577)) (node (lf 1302559) (lf 4228341807) (lf 194620672491619) (lf 3457387)) (node (lf 100067236446375) (lf 6241755211) (lf 132507057873069) (lf 86871887822876))) (node (node (node (lf 79724190736521) (lf 131957099724906) (lf 79724190736521) (lf 79724190736521)) (lf 132503030849709) (lf 48934106587207) (lf 3482023)) (node (lf 119309428007049) (lf 66524279136281) (lf 120410617757850) (lf 3211591)) (node (lf 87971601793166) (lf 56630687948871) (lf 127008828350631) (lf 3309941)) (node (lf 11879653513) (lf 43435743043599) (lf 64329148424243) (lf 126454441230366)))) (node (node (node (node (lf 92919001391241) (lf 119859250413626) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 7583932433) (lf 136905641320661)) (node (lf 1728667) (lf 133603213615283) (lf 53332287348761) (lf 3178789)) (node (lf 102815008792731) (lf 32439015923739) (lf 123709890863261) (lf 3473755)) (node (lf 123705863954585) (lf 860233) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 1171471) (lf 117661569302606) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 14430150867) (lf 136905641107641)) (node (lf 47830836371463) (lf 12685090997) (lf 123709622509721) (lf 3457327)) (node (lf 121506840682651) (lf 4094124085) (lf 1843297) (lf 3359079)) (node (lf 56628003282983) (lf 58829979607051) (lf 1062978719843958954) (lf 86871619387416))) (node (node (node (lf 113811198713999) (lf 128657491050586) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 7852433429) (lf 16644964576)) (node (lf 84628054252200188107210772) (lf 101717107957911) (lf 12765570287955625001034) (lf 3506491)) (node (lf 17044242358287) (lf 4228243487) (lf 15705358563) (lf 3309933)) (node (lf 1384489) (lf 630797) (lf 130307833036972) (lf 113260167282716))) (node (node (node (lf 97317584773263) (lf 136355683172466) (lf 97317584773263) (lf 97317584773263)) (lf 132503030833297) (lf 12617996333166656897046) (lf 3211535)) (node (lf 7969822186296669536392) (lf 11511308765289616048152) (lf 6510321755) (lf 3408207)) (node (lf 18144022470681) (lf 12027664488512367419398) (lf 127008761233574) (lf 3424633)) (node (lf 15637749897) (lf 113813011087502) (lf 1666395641519685682) (lf 136350046027806)))) (node (node (node (node (lf 1006739467) (lf 131953878499386) (lf 1006739467) (lf 1006739467)) (lf 1417261) (lf 7584096273) (lf 136355885252788)) (node (lf 12147957909) (lf 16308953267) (lf 66526963769429) (lf 3309861)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 995415378645057692) (lf 3318163)) (node (lf 123705863938193) (lf 15638012103) (lf 1925227) (lf 85771570872336))) (node (node (node (lf 43432789811215) (lf 128656685744206) (lf 43432789811215) (lf 43432789811215)) (lf 8707709976289488486540) (lf 133605361377491) (lf 1121530463204868280)) (node (lf 12282175639) (lf 16443220149) (lf 123709622493337) (lf 3162419)) (node (lf 121508719763613) (lf 4094009373) (lf 12986944728738600517664) (lf 3506535)) (node (lf 56628003266567) (lf 129207314784459) (lf 7584194667) (lf 113259898847256))) (node (node (node (lf 113261375783055) (lf 126458870415456) (lf 113261375783055) (lf 113261375783055)) (lf 96218677297294) (lf 14832836821) (lf 3227907)) (node (lf 101715094462601) (lf 828762948696850582) (lf 121510733439179) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 178126521466952) (lf 57731273482311) (lf 3482023)) (node (lf 3825606697) (lf 13758980237) (lf 62129722695729) (lf 131951865233436))) (node (node (lf 792713258540826760) (lf 1466419) (lf 118761685926086) (lf 3326235)) (node (lf 17044376608779) (lf 136901614297257) (lf 6241869901) (lf 3162451)) (node (lf 53328528793625) (lf 127007486189767) (lf 62129454243881) (lf 3187075)) (node (lf 58827026571307) (lf 113813011087502) (lf 134156727894194) (lf 1490998)))) (node (node (node (node (lf 2885902347) (lf 1753174) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 63227757764691) (lf 66528305946681)) (node (lf 954862087519273109) (lf 4094074931) (lf 53332287234073) (lf 3309863)) (node (lf 14698373275) (lf 102816351084699) (lf 6510338127) (lf 3490145)) (node (lf 1008894837687255184) (lf 15638012041) (lf 1630362445917470762) (lf 1179664))) (node (node (node (lf 43433863536651) (lf 119861129461846) (lf 43433863536651) (lf 43433863536651)) (lf 11142112670088899674150) (lf 1089990970954121427) (lf 208914994790460)) (node (lf 118209782161559) (lf 31339772796951) (lf 136903761928345) (lf 3359031)) (node (lf 8117288054694580748428) (lf 103916332548252) (lf 15101272225) (lf 3342697)) (node (lf 100617059377319) (lf 128657491853515) (lf 7584194605) (lf 126454038577176))) (node (node (node (lf 26940249612303) (lf 128658296356966) (lf 26940249612303) (lf 26940249612303)) (lf 62125695688745) (lf 14832803989) (lf 3326211)) (node (lf 101715094446217) (lf 31339772813337) (lf 990912328639266970) (lf 3260741)) (node (lf 88521357615247) (lf 14228750536) (lf 1612345848116068390) (lf 3473779)) (node (lf 12416524455) (lf 1695823) (lf 16175145137) (lf 113260301500446))) (node (node (lf 1237141) (lf 63225878470707) (lf 118761685827734) (lf 3440927)) (node (lf 50031738724379) (lf 1116994424628740264) (lf 6510321693) (lf 3408215)) (node (lf 53328528777233) (lf 126457663258823) (lf 66528037642281) (lf 3416479)) (node (lf 58827026554891) (lf 6510207049) (lf 8121131123) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fca438c43708ed 0x902439c79f04c2 0x1e243974875806a 0x19ee3c4867a8e5f) (w 0xc9243bc4a10f7d 0x13c1f94879810e 0x1ccc3b8867e90f7 0x219443b885690fb)) (q (w 0x21fe3b8876e90ef 0x1d563b787710ea9 0x15a2440c1051021 0x12cc1af48838a9a) (w 0x221e3b8871c910b 0x15cc31148898ede 0x223633d87189117 0x19a4447c7910c8d))) (q (q (w 0x56c449c6831123 0x19b43c38646912b 0x1daa44cc76b112f 0x1e243c3489b8f12) (w 0x1daa3c3c6470e32 0x222c2ad889d8e5e 0x1e24365489f8ae6 0x1fac20b87988d97)) (q (w 0x1b8438b86969143 0x189a451c3570342 0x199c39a48a59132 0x222a453c5610e6b) (w 0x226c35f48999132 0x226e1dc84dc8d7f 0xfb2454c36107d9 0x78c2ca48ab86f6)))) (q (q (q (w 0x22be21b84dc915b 0x22c605b829705a9 0x17ec459c56705b5 0x19a43b948b5852e) (w 0x22de1da83f28ee7 0x95a342c66b0d09 0x6d411f48b9841e 0x22f614a83229177)) (q (w 0x22fe35787570d01 0xfd2460c36107ed 0x21c0b348c386c2 0x46419248c582d2) (w 0xfd2464c299118f 0xbc46148cb809a 0x15840d582da919b 0x234620b879e919f))) (q (q (w 0x1f72469c3470fe5 0x235e3fb88d5869a 0x1ed423d80bf017a 0x120c24684a1103e) (w 0x236e21e83be91b3 0x56246ec11b09c1 0x7b416948df820a 0x902470c1c30ada)) (q (w 0x6440b448e383fa 0x1ade3bb86b691cb 0x239e0d082830d1e 0x164a474c0c702d5) (w 0x185a475c3970aca 0xcbc31f48ed8566 0x15fc2ed48ef8c16 0x1d542ed48f184be))))) (q (q (q (q (w 0x1d562db85730c52 0xd340bb80a502b5 0x23d60ca882291e7 0x15aa36ec7690db9) (w 0x1dfc38d48f7838a 0x2f40b448f98efa 0x20743ee881f00a2 0x1440b348fb8fe6)) (q (w 0x23fe336877a91fb 0x1bc2480c7210e3d 0x1c8437946f18eae 0x1b0633286c08de7) (w 0x1c64481c7890e11 0x241e33486ce920b 0x19f4484c77f0d99 0x241e48387109217))) (q (q (w 0x191a486c9030ef5 0x12a4442478d8f1a 0x199e33386ae910b 0x243e411851d103d) (w 0x24463ee852b103d 0xc4a3b9c7730c4d 0x19a4361491384ee 0x245634182c90d87)) (q (w 0x19fc48bc7710e01 0x1bf248dc4711233 0x24763b586fd8f12 0xb2a48fc6c10cfd) (w 0x1f72361c6830d86 0x1d5c3c749218692 0x90c357c6470d5e 0x1ace33586b29247)))) (q (q (q (w 0x1dcc38249258486 0x249e0e282da8ee7 0x1ffc3fd848d100d 0x24ae37e87189253) (w 0x1a0a496c77f0ef9 0x1de434846698cd2 0x1ae2341c1a10d8e 0x196e34a82850cb6)) (q (w 0x1a62497c6d906ad 0x592330c1a10cc2 0x24c608c8699816a 0x10e423d49339012) (w 0x24de21c8820926b 0x14449cc34b0fe5 0x16c249dc81d0fee 0x1440b5493d841e))) (q (q (w 0x25060618164927f 0x5924a1c54d0b59 0x1dfc38549458236 0x13444a4c6ff128f) (w 0x25362a685fa9297 0x15824a7c37b07e9 0x161c2b649518bd2 0x14c1fa49538382)) (q (w 0x246e48d815a80a7 0x95a4aac1c50ad9 0x15cc4144957838a 0x2566325864d105a) (w 0x256e41084231055 0x25763ee834f0fe5 0x20824afc5730abd 0x258640f811b0a46)))))) (q (q (q (q (q (w 0x21624b1c5450fd1 0x3ec42549658a8a 0x22fc0ad49678fa6 0x16ba4b4c34f0486) (w 0x16be1da820b0b92 0x11ea2e5c5cb0bc1 0x25b6254896b885e 0xb523c8c7210f21)) (q (w 0x25c605b896f8526 0x25ce3e984f91095 0x25d611382350b61 0xc523a0c7890e81) (w 0xc024bbc33303fa 0x139a180c303034a 0x1dc43ae43038836 0x1e263c487588ebb))) (q (q (w 0x2f44bcc18702c9 0x68c0d382fe92f7 0x25fe20b87a292fb 0x26063fe81b51099) (w 0x16744c1c7410ef5 0x1d6647f8758930b 0x1e0247fc76b0c51 0x19963b786410cca)) (q (w 0x1dbe15482af0649 0x19423b6c92d0ed9 0x434787818eee 0x7dc0ff89878342) (w 0x262e2b886249313 0x189a4c6c6010c4d 0x17fc3f7498f8942 0x264e3bf875a9323)))) (q (q (q (w 0x1cc24cac1fd0489 0x4a3adc75b0efe 0x1944000439d873a 0x17fc2f746518ca6) (w 0xb2435f86288ca7 0x26661128214932f 0x13824cdc77f0d59 0xd8423c499d823a)) (q (w 0x19ae33586d088f3 0x1582368c2e7131d 0x1b2c3bd498f836a 0x26861dc83f6933f) (w 0x20e24d1c3b907e5 0x15cc31449a5882e 0x26a620b87ea934f 0x139a4d5c3250421))) (q (q (w 0x10e427349ad8236 0x22c0b249af823e 0x26ce1ba83ec9363 0x1d1a4dac11f09c1) (w 0x8b412947478eae 0x77412949b7844e 0x26ee0fe85a09373 0x168a4dec77f0e85)) (q (w 0x19ac18849bf8a8a 0x9044cd87429383 0x1bda4cdc6450b46 0x270e36c86f78eee) (w 0x139a375c7770dd5 0xe5c0f849c58772 0x1443f949c78732 0x190a4e5c9111393))))) (q (q (q (q (w 0x23c27149cd8b6e 0x16ca4e8c4dd139f 0x2442a883431356 0x139c21e81a3034a) (w 0xfcc02889610392 0x140c282835f06ee 0x244448789d10a0e 0x2084294881d0772)) (q (w 0xee41f6881f0a46 0x148c4108529103a 0x14f44d849ab903e 0x274e08d84e309ce) (w 0x148c4108911121e 0x15a441249d5903e 0x16742b889590a86 0x198c3a987430bb6))) (q (q (w 0x90c35586ad0cda 0x1344e583eb10e6 0x2444322802f00a2 0xe8c40f8529103a) (w 0x243c32688290b6e 0x14f404588dc8cc7 0x198c08d816702d6 0x209c488890f0356)) (q (w 0x148c41089d51356 0xb9c41646ab903e 0x1d0e1fa881c8d5b 0x27a4d5c3770ad1) (w 0x275e04982b108b6 0x11ec1ba84a506bd 0xecc21c89d98902 0x276e3ee85271042)))) (q (q (q (w 0x11ec4eec39506fd 0x7144f0c48113bf 0x5940c880570872 0x2084063811b02d6) (w 0x207429685250fba 0xfac24049e38d56 0x31408d816b0872 0x1484410881d0fba)) (q (w 0x11fa4f2c51b0a3e 0x27a625589e786ea 0xfac4f5c08f0901 0x23a24f6c16902ca) (w 0x11ec23f808f07d6 0x3144ed89ed0a7e 0x1aac4f2882313c6 0x278e204882893b7))) (q (q (w 0x46c0b2853d13a1 0x27be21b84e693cb 0x147c41180c713c9 0x1494410852d0fba) (w 0x11ea4f2c6ab13b6 0x1dc439949f18a76 0x46c49b84e68e67 0x1dc635589db098a)) (q (w 0x11ec4f9c53f02c9 0x208c35580c713eb 0x1dc63b888210a36 0x27de0e481df05a9) (w 0x31c40e8051011a 0x12041bd877107e6 0x31c4f2881d13b6 0x27e604787718d56))))))) (q (q (q (q (q (q (w 0xb540ef88ab0391 0x27e40b580510122 0x276c35580c70ee2 0x138a3b8c9e5103a) (w 0x14141af49f98a0a 0x27f628184dc93f7 0x27644ffc50509b9 0x208421c80c51403)) (q (w 0x1f7429085271046 0x276c4f2881d0ee2 0xccc3e647718d56 0x279622b835e93b7) (w 0x280e41089ad0fb9 0x2816411851b0a42 0xd7a503c05107e5 0x149c41089fd13fe))) (q (q (w 0x281c1f687dd06ea 0x22ac5028771039a 0x149450149fd8d56 0x27f64fe881d0a5a) (w 0x2072501c9e91039 0x149c3ee49b39366 0x10e40e68821140e 0x1dc4355881d1156)) (q (w 0x14f44a04a0593fa 0x14b43ee89d10236 0x1aac50285251042 0x24de28d8936940b) (w 0x1aac4fe8a051046 0x28164ec882293fb 0x85441083b50a36 0x5ac04781190236)))) (q (q (q (w 0x27f435582530186 0x1384043847a9413 0xd7c25285031417 0x208c41084390766) (w 0x28243ee85210a4e 0x7340e581a303ba 0x1dc4355837b06ea 0x27c42704a0993fa)) (q (w 0x283608d816a93e3 0x1f744108a0f8186 0x282440e852d0a4a 0x10243cf4a098d56) (w 0x284e1ca847a9423 0x277e21c83eb13bd 0x237250aca111051 0x11ec252835f07a6))) (q (q (w 0x30c21c89df06f2 0x14943ee88231042 0xfac40e852d0a3e 0x277e4fe86ab1412) (w 0x207425283b306bd 0x1f74290852d1046 0x10e424084770186 0x28264ef89fd0d56)) (q (w 0xed450bc5530ad1 0x78c21d842f06be 0x14406181c70902 0x1494293881d0fba) (w 0x277c3b88a091042 0x27a250cc6ab13fa 0xeec41187dd0186 0x1aac262851b0a4e))))) (q (q (q (q (w 0x208a50dc35913fa 0x30c25587dd0a42 0x10e450ec48108ee 0x1aac50c8a1b1042) (w 0x28743554a1993be 0x1443ee4a1b93be 0x10e441083bb0a4e 0x27f435583591436)) (q (w 0x27f63b88a19039a 0x149c504ca091041 0x20742928a089437 0x27f450d87dd00a2) (w 0x7363b88a19039a 0x283441085250e85 0x7344ef86ab0186 0x1f7429687428d57))) (q (q (w 0x7360e689df0d56 0x207a355c1a704e9 0x12ac1af47438902 0xb643fb4771894a) (w 0x11ea4efc2dd05ce 0x5a429f89fd811e 0x149c40f88230fba 0x282641085230a36)) (q (w 0x1f7448885211409 0x282426d83b30236 0x14fc26d847a940b 0x208c410881f02d2) (w 0x147c29285290fba 0x136e502881d0a5a 0x1f72502c56f1049 0x136c2968a0982d6)))) (q (q (q (w 0x208c2908a089433 0xecc26d843913b2 0x244250cca19103a 0x286626d8a1902d6) (w 0x286441085271411 0x9dc16d44db89b6 0x154c3aa8a049413 0x1ed446d849513be)) (q (w 0x209c29e818f11ba 0x46c1dc83b302ca 0x144026882110e6 0x73440f89110a46) (w 0x192c41684db07d6 0x1f723aac64d1052 0xecc410852713da 0x1d5423f853f0ee2))) (q (q (w 0x12023aac4db07d6 0x1d544878823126e 0xc1226dc4db07d6 0x10e44fa47558346) (w 0x208c29687dd0236 0x207c29288210a3e 0x136e26d881d0a52 0x209a28fc1fd1011)) (q (w 0x114c1af48db8b62 0x24442968a0293db 0x23c50049f58fba 0x208426d811b1222) (w 0x14b408d87dc9403 0x2806500881d1042 0x20b2501c50313f5 0x28662ff8a058c96)))))) (q (q (q (q (q (w 0xd7c4fa853d02c9 0x280441085030a0a 0x136c4108a0109c6 0x6d4492877493eb) (w 0x17fc3fb8625124b 0x2444ef882b05b6 0x63c23d87b50876 0x25640e686450a7e)) (q (w 0x18a2500c64b105a 0xb6c4ef87f7124a 0x120c257808d0f6a 0x21cc500854102ca) (w 0x20b4414802f009a 0x192c326895907e6 0x281c3f981cd0c8a 0x22ac41285270fba))) (q (q (w 0x148c40f8525103a 0x592492c4db13ea 0x280623d89df811e 0x1f7449285390a7a) (w 0x27d4291881f0a4e 0x27d61928808924b 0x139a50dc4950c4d 0x14843ee811b126e)) (q (w 0x208c28d882109b6 0x1f7226dc925121e 0x208c29089258186 0x135c4d9493789b6) (w 0xd7c1ef837508ee 0x24dc28287710a06 0x20942a28826926f 0x287629e81669367)))) (q (q (q (w 0x24dc40e852d1249 0x21c270493789b6 0x136c045893709b6 0x20842938924926f) (w 0x2442492c4db126e 0x190a49bc92512c2 0x1d1c2d04961930a 0x266c19a8988930b)) (q (w 0x20942b7854312c2 0x6cc0da85b710e6 0x1444e5804d035a 0x198c414802f07d6) (w 0x141c3e6864d143a 0x73449b84e109d2 0xee441383a3121e 0x14a440e80c10fee))) (q (q (w 0x136c40f85231042 0x136c04589251222 0x73449289d4839b 0x136e0ef81c8839b) (w 0x234331c9f705b5 0x24460608165121f 0x19b6336877b0c85 0xd5c00087810db1)) (q (w 0x1e0613c89868db3 0xb6a492c2b70c2d 0xa541954937852a 0x266e1ca837c92c3) (w 0x144e289835d0a29 0x17d228ac43708f5 0x10c427089cb88ba 0x287e0c7893093ab))))) (q (q (q (q (w 0x1382510c3b907d9 0x284c2404a238a0e 0x196e32d81a09427 0x1382512c4590c2d) (w 0x55a513c4e707a6 0x17ea514c52b014e 0x159c2a84a2b852a 0x28be14482d4945b)) (q (w 0x2292518c77f0cf9 0x1e1c29b4a338bfe 0x28d64a3878a8f0f 0x13bc51bc647099e) (w 0xeac36c4a398a36 0x12b423d4a3b874a 0xb1c48f815a947b 0x290608e8324947f))) (q (q (w 0x290e2d1830f0be1 0x19b6267866d0e11 0x47427385a90655 0x29162db859c8e13) (w 0x7ac523c3990029 0x4141a481569493 0x1c2e518870a9497 0x28c608284d31496)) (q (w 0x10641ab86dd0de9 0x1b7620e86d88833 0x1bd625d84b706bd 0x29361d480fb09a5) (w 0x293e15682b70645 0x1f2528c1891189 0xdec2404a53802a 0x295e27784d294ab)))) (q (q (q (w 0x14da4dcc9b904ad 0x1d8252cc4d1120a 0x296e38885eb0e42 0xec432f86d50dd9) (w 0xd844654a5d8002 0x29860c6816894bf 0x17da531c3b307e5 0x4440b34a65852a)) (q (w 0x1c04443853694cf 0xfc601783f08e03 0x221e237891902b5 0x29a60e185870ad5) (w 0x1c12535c1dd0391 0x11c43c8c6470f22 0x29be4498a4a94db 0x1e1a538c78b0c8d))) (q (q (w 0x13bc3c34a7389fe 0x1df43bf878a94eb 0x1e2e31e877d8c8e 0x18fa371c6e306ad) (w 0x150c2d94a778ef6 0x2246448871094f3 0x18f23c7c78f0c8d 0x1c843824a7b91f2)) (q (w 0x2c41a68a6c8e0b 0xc5c335879294db 0x1b5c3624a7d8c8e 0x191c16387930d8b) (w 0x2a0605582e714ff 0x190a541c1990a81 0x1c7e38f87210f06 0xccc18947838a6e)))))))) (q (q (q (q (q (q (q (w 0x2a1e36282ca950b 0xfb2544c37f08ed 0x192c30b4a8b8702 0x2a3e0588156951b) (w 0xb62548c5730ab5 0x22c16a4a9383ca 0x2a5e0e1856a952b 0x1d4436f840b06ad)) (q (w 0x15a254cc60d0eca 0x22b42b74a9b86fa 0x1dfc53848ad8ad2 0x1dfe18a86cd8d9a) (w 0xc5a54ec2b70649 0xbe416c4a9f820a 0x2a8e1da8a8a9543 0xedc4ff4aa586be))) (q (q (w 0x2a9e08284d293ff 0x11dc24080bf0985 0x1b8637083569553 0x185a555c5430be9) (w 0xab62fa85fb055a 0x160a556c1730a6d 0x2abe2ad856103aa 0x1c424e1c9c306ad)) (q (w 0x2c416347118e42 0x118e04e84629563 0x16aa559c5a91515 0x1b341894ab58776) (w 0x191c51a84d08d9b 0x2ade1bd8476946b 0x5201bc03702b1 0x11744924ab983c2)))) (q (q (q (w 0x23ce29088f29577 0x292a4b6c0b912d9 0x146c52b4a4b8a4e 0x2a3e1a68a8e94af) (w 0x28fa55ec93311ad 0x146c53a4a3f869a 0x296628d8a5894eb 0x232ec65d0001)) (q (w 0x1954000465f8cbe 0x195e32b80008cab 0x682000c6590001 0x1a440d046598d1e) (w 0x1a4634981a08d1f 0x682349c6950341 0x1aa411141a18d2e 0xd4636983508447))) (q (q (w 0xd5a34ac6db06ad 0x1e4c32343578dbe 0x88e3ab82228c8f 0x19ca33cc7210cf1) (w 0x1ddc39246738dae 0x1aa63bb86e48d2f 0x1a8a34dc7770d35 0x1ddc1a846a38eee)) (q (w 0x19563bc865486a3 0x1a52347c7790d1d 0x1da439346958ef2 0x195e3b486568da7) (w 0x1ca2348c7690d21 0x1d4400046d78ea2 0x1a4e3a886928003 0x1a321abc75106ad))))) (q (q (q (q (w 0x1c5c37c468d8e2e 0x197638b865c8db7 0x19da36fc7170dc1 0x1b5435046778daa) (w 0x1a9e36a86a68d43 0x197a35ec6d50d79 0x78c475465f8daa 0x1b862958a8e8dab)) (q (w 0x28c2372c34712ed 0x14ac53646f98a4e 0x124424386de8e2f 0x11cc0a783e88e43) (w 0x251c48b86f109aa 0x1c96538878d0f1e 0x2a12377c9470ddd 0xe34451472781fe))) (q (q (w 0x15e42bd88a28e53 0x1d5e26d82da8ea3 0x84a3b4c08b0cc5 0x1dde1958325044e) (w 0x197435d4779811e 0x23ae1d98a8a8f27 0x272a4bbc0fb0dc1 0x11542fd49cb88a6)) (q (w 0xefc1f64a318bee 0x2a16057865e94db 0xe8c1f94a8f82b6 0x2b0648684d2957f) (w 0xccc27c80ff0c86 0xda41b186d89587 0x2aae20d8aaa958b 0x1cb2563c5430bf5)))) (q (q (q (w 0x197c37d4ac98cbe 0x2b3620d85f89597 0x2b3e14b80c105a9 0x2b4607a841b09c1) (w 0x30c569c43b0901 0x19a40ab4ad586f6 0x1bbc2674ad7911e 0x1cc6496873095b3)) (q (w 0x11ba486c90d09a1 0x29c56dc4d11292 0x190256ec423092a 0x243619980ff121a) (w 0x133c2f585990c79 0x1bc41f44599925a 0x1c9c2f384d095bf 0x8ac2e84ae18c82))) (q (q (w 0x16ac572c5b315c7 0x2ba6055846e95cf 0x28ea332c6650c4d 0x1b7c39e4aeb86c6) (w 0x29c0ba888695db 0x1b7c3a74887892a 0x16023a7c2210b86 0x3ba39dc68f0e76)) (q (w 0x13e44864aef8026 0x16fc2de88a2921b 0x197c374837095e3 0x2bd620d847a95e7) (w 0x2b8627c80ff15c1 0x2bde07d84f909a1 0x1c323b4c0910ed1 0x296c2674af98eba)))))) (q (q (q (q (q (w 0x514040814294b7 0x2bf61b0848095f7 0x28da57fc9c3084d 0x76c2c04a378752) (w 0x2c0e05e847a9603 0x18f2582c41b099d 0x22c23b4b078b6e 0x15a2585c47f1613)) (q (w 0x15a2586c3790b0a 0x15345864b0f86f2 0x2c4e05e847e9623 0x152421386db0e55) (w 0x2c5617882d48db7 0x16aa58bc54d0559 0x2fc23f4b198a9a 0x2c76214846c9637))) (q (q (w 0x2c063118b010c4d 0x151a58fc2bf0501 0xedc2d54b218e56 0x198439f4b238b8a) (w 0x2c9e47c8536964b 0x17fc5834b298c82 0x2cae00781f0960f 0xe5e2b783970ad5)) (q (w 0x153458c83d31569 0x2cbe14c832a965b 0x27fa598c0950125 0x2cce28283b7139e) (w 0x190259ac08d05a9 0x120c2a04b378efa 0x17e407a89129673 0xe8c5824b3b89c2)))) (q (q (q (w 0x2cf60578a3a960b 0x1de259fc36708d9 0xde458547798122 0x2d0e0508af49683) (w 0x2d1613b841b0bdd 0xb4a5a3c3a309c5 0x1fc0794b49852a 0x14241af4b4b81e2)) (q (w 0xf645714b4d8a16 0x15aa571c5ab0b66 0x17142d54b4f838e 0x12c4253835e96a3) (w 0x2d4e2c485688963 0xd7a2c4c589161d 0x138225fc4bf0972 0xb403b4b0f822a))) (q (q (w 0xc8c046832696ab 0x1964351820296af 0x1e343ae85ea8d47 0x2d6e14982da96b3) (w 0x134a5aec00f01e1 0x2cfa5afc537120a 0x3d40b24b3f8846 0x1e463c88b3e96c3)) (q (w 0x17ea27ac4f50db1 0x2940ab4b3f887a 0xf641ea84dc96c7 0x2d9e14a832496cb) (w 0x2da6308828f0bf1 0x2dae2fa80910bed 0xfb25b6c54d0b11 0xe8c4544b6f876a))))) (q (q (q (q (w 0x2b861998ae09153 0x2dc6026818902cd 0x133a5b9c3a307d9 0x1bf4481846d1152) (w 0x2dd657189d09153 0x59a5bbc37b0ad1 0x114444d4b79809a 0x2df61d988aa96f7)) (q (w 0xd7a5bfc3b313a1 0x8ac1084b81876a 0x24bc37583b09707 0x2e16012813c8dd7) (w 0x2a3a574c48f15d1 0x2dd207bc15901ee 0x2d342714a8f8772 0x181c13d85ec970f))) (q (q (w 0x11b400583709713 0x22c23f4b8b88de 0x2dea55bcab706f6 0xddc1f64b7b88ae) (w 0x2e3e1dc88aa971b 0x226a5a8c3b516a1 0x19024e7c3b9139e 0x26404948f991f2)) (q (w 0x2e462ff86408133 0xdba444c8890a6d 0x157434a800d0dce 0x15ec0d8855c801b) (w 0x1a56058815a8363 0x1832454c4231151 0xfd23b3c6df0ece 0xf4c4f24b93805e)))) (q (q (q (w 0x2e562b8856c93cb 0x2e5e447871109a5 0x2e66153844b0ecd 0x2e6e321863d0816) (w 0x31423d4b9d8822 0x183c2fa4b9f8876 0x190c5cc863c9743 0x10f408f84e69733)) (q (w 0x2e9621d847a9747 0x22aa551c3591545 0xd742604ba7877e 0x2c452544c186b2) (w 0x2eae2da85e09753 0x26aa5d6c3a307ed 0xf4c4f649ab8b0a 0x1ae635c828093db))) (q (q (w 0x2ebe2a181f30b45 0x13825d8c4e9139d 0x8042d14bb38866 0x2ede21e8b0e976b) (w 0x2ee6047808714a9 0x2eee2b4839b1159 0x2d4a5dec7050ec1 0x7740e34b5386ee)) (q (w 0x2f06211846e977f 0x58a589c8851625 0x108c2364bc3821a 0x2f1e14c8324978b) (w 0x11ca5e4c0c102c9 0x21c25e5c4cf1292 0xdd423b4bcd86ea 0x1af635e86e2979f))))))) (q (q (q (q (q (q (w 0x2ca23c1c4ff0f05 0x5fc5944bd189fe 0x2ec0b44bd389fe 0x19962ff866497ab) (w 0x2f5e1cd81e90b29 0x2f66305860915e1 0x22b25edc0ff09a1 0x69c2e84bdd8a9a)) (q (w 0x105c3cd4bdf8c2e 0x2f8e20287f897c3 0x16d42db85b11005 0x2f9e257847e97cb) (w 0x2fa640284050ffd 0x139a5f5c20f1005 0x2fb621c848107d6 0x16ca5f7c20f0655))) (q (q (w 0xccc3214bf18a9a 0x2f8e5f1880497e7 0x1fc42db8beb17c9 0x15f42bf8af08fe3) (w 0x15fe4d388008afb 0x269e3ff8be11009 0x6a25f0c4a10f0d 0x2fae19d8be58672)) (q (w 0x19025fac1010cbd 0x40c32e4bf7854a 0x143c286835e97f3 0x2ff61da887a97f7) (w 0x2ffe19382ab0655 0xfc25dfc24b177d 0x13c452c43f18746 0x116422885f49803)))) (q (q (q (w 0x30165b7835e9807 0x300a603c20f064d 0x99c1294c098a9a 0x46c05a816a9817) (w 0x26e40e58256981b 0x2f14211894a981f 0x30462f18a2c9297 0x95a4fdc45713f5)) (q (w 0x23e24ccc2551332 0x29c48d48f98bfe 0x304e0e0856a9237 0x3056087818b02cd) (w 0x133a60bc05107e9 0x11b2482c537120a 0xeea4a4c4d51292 0x16cc60cc5ad07aa))) (q (q (w 0x1e40f38a469837 0x22742af4c1d80ea 0x307e2b9889d8c52 0x2b92610c1e30395) (w 0x17da572cb190a9a 0x2912611c28f0c22 0x7041284aab9556 0x504119802a984b)) (q (w 0x3fc372402b827e 0x3ec2938158984f 0x30ae1bb835e9853 0x30b61af845709c1) (w 0x1f92617c7330ab9 0x17aa4d4c7991352 0x30c62b0875b8eb6 0xd0a619c5fd0c6d))))) (q (q (q (q (w 0x30de1168c358556 0x18fa61cc077033d 0x30c4a24c3b8b76 0x30f621c89e0928b) (w 0x17ea61fc4090f49 0x86c4c34c41886e 0x289c1ca8c2c9887 0x30b2622c48108f6)) (q (w 0x71416c4c2d944e 0x3126072819e988f 0x15a42b781e3038d 0x31362a185a29897) (w 0x2e0e2d98b830b55 0xdec2b74c4f8a86 0x314e1cc80ea98a3 0x168a62ac3610ac1))) (q (q (w 0xde41af4c578e8e 0x316e1bd8c4a98b3 0x261a62ec41b0be1 0x19020d7c1b7035e) (w 0x150c2fe85610e62 0x1e72398c5fb0bf2 0x16d42d84c5f84c2 0x264c2f74c618746)) (q (w 0x3196359823e98c7 0xfd2633c27f0589 0x8d42e84c6988ea 0x31b613b865298d7) (w 0x120423d83791859 0x31c6261847a98df 0x31ce217845708f5 0x31d608d808b02d5)))) (q (q (q (w 0xb6463bc08905a5 0x1db63b6863e98f3 0x17e263dc1b510ad 0x7cc5974c7d8116) (w 0x9e4197831098ff 0x6ac5044c81868a 0x320e2db863e9413 0x6f632a869d0379)) (q (w 0x16ca642c3950701 0x1e72643c5ad07aa 0x2072644c80b0812 0x32364118c8b880a) (w 0x1fda647c4051045 0x11444a49399272 0x324e20288289923 0x11ba63dcc7b0ffd))) (q (q (w 0x32344144c958162 0x1f740bc879e992f 0x10143f241799046 0x27e264dc7df1933) (w 0x43c0b249f9876e 0x2fa65f487f8993b 0x16b264fc4ff0a6d 0x326c3f54ca18b8e)) (q (w 0x28fe0588a3e9937 0x328e3f584050fbd 0x321c2d68c6b064d 0x27064e0864698d7) (w 0x329640e80450fb9 0x80c653c65d0d49 0x32a608e832a8407 0x1faa655c11b0d31)))))) (q (q (q (q (q (w 0x108c52c4c999932 0x32be34b854a995b 0x6a23b6c76d0c49 0x102440e4cb18412) (w 0x2d5a65ac79f1967 0x257417882f51962 0x32de46b89211012 0x1d0a65cc4171045)) (q (w 0x2bdc2b0842306c2 0x1d0e32289030e5e 0x1db62db85730ed9 0x13e438c88d91559) (w 0x193441087431046 0x1db4414811f011e 0x20b432285ff0a8a 0x28c44764743904a))) (q (q (w 0x2ab641588d98bee 0xb742cb854f0e86 0x2b0432047438656 0x20842fc84f90bfa) (w 0xe8c2a8811f011e 0x1d0c413893d0b5a 0xb44166832b01ea 0x94432281ab038a)) (q (w 0x8b419d82350f9a 0x32c40d48cb7065a 0xbe417a87dd1012 0x24844ae88d705e2) (w 0x24f612887f28e87 0x2ec49b8809068e 0x17b43ac8b909583 0xb6c411827709fe)))) (q (q (q (w 0x202419d87cd0c9a 0x20a412887f3068e 0x20ac2ff85450eda 0x20b419688251582) (w 0x6a411682270176 0x1db608c832a8eb3 0x4340b24ac1844e 0x6a4560833f030e)) (q (w 0x32de20388229583 0xb345604cbb8f3e 0xb7417a80bb0eb2 0x24ca3acc2af0e86) (w 0x25f41a28343030e 0xabc3a187590fee 0x2b060e582508eb3 0x24e40d48227045a))) (q (q (w 0xabc3ac82f905fa 0x99c50a893a8eb3 0x32c4128825704ca 0xd1440489390352) (w 0x287c65b4cbd8fee 0x954025893b0f3e 0xd1440489390e86 0x5aa65fc1e50fee)) (q (w 0x330e05a8cc18232 0x231a662c3a91041 0x202465f8cbd0552 0x1d643a187f7068a) (w 0x32f63268822918f 0x2c0c40f8cbf891a 0x189c2b984831052 0x17b43c4876b0c4a))))) (q (q (q (q (w 0x24441585ff0a8a 0x1d0c16e8277052e 0x231c17c882d104a 0x231c3a180bb05b6) (w 0x331e2ff890c918f 0x2072664c82b0846 0x33364118ccb880e 0x3940b44ccf8f3e)) (q (w 0xb3446c4cd19606 0x334e2ff882b0c32 0x334c17f82a911b1 0x165c2a785ff1056) (w 0x334e30c88c703be 0x335646381df0395 0x30c61b384231861 0x1d1c3268a451051))) (q (q (w 0x17ac277875f1046 0x2c0a66bc64514b6 0x335c20d848113ba 0x20942a28c31103e) (w 0x2ab41d483df0356 0xb343a180bb0c32 0x153c66988c719aa 0x222431349dd8b2e)) (q (w 0x13e440f848d1113 0x3943e688231606 0x19140b68187031e 0x722556c74305ba) (w 0x335e0b48c3180a2 0x15ec20683351145 0x21fc3bd86250c82 0x1c34481849d092e)))) (q (q (q (w 0x5ac07a84d114b2 0x208c20d84f91862 0x63c55687cd0f3e 0x335c0b68187031a) (w 0xb7432289dd103a 0x6a410b87430176 0x231c66a81df05e2 0x207a4eec82519a6)) (q (w 0x10e45e98aad891a 0x1f3441180930666 0x61c0c780db1012 0x46c655879f0642) (w 0x30340e4824d0096 0x2ec16689dd1042 0x1d0c3228cd319aa 0x36e46381df0eb2))) (q (q (w 0x20b43acc2f90395 0x36e46381df01b6 0x12c463c4070f3d 0xaa415789f493bb) (w 0x1fdc17f834513eb 0xcac113832497a7 0x6a43f983471012 0x2f4c17882cd038a)) (q (w 0xb3417f4bd383be 0x2af2669c1df0552 0x202255ec7f7068a 0x7143f98119068e) (w 0x335e08c880899ab 0x335666a87f7068a 0x24ea66cc09109cd 0x208c0b58cdb880e))))))))) (q (q (q (q (q (q (q (q (w 0x6340c780d50f3e 0x1d0c06d8cd5157a 0x2af417c8bd2957b 0x36e06d874319aa) (w 0xb6c1a382931011 0x207449d80510fe6 0x2f4e4698808957b 0x2af40b581191332)) (q (w 0x1e7c41184070b2e 0x1d0c0c6818f01aa 0xe5c1be40d581b6 0x337608c8164957b) (w 0x337e404874301aa 0x338616d808d1791 0x35466f83450fee 0x1d0c05a874301b6))) (q (q (w 0x36e05a816881ab 0x1db265cccb90f3d 0x6a41068b5b059a 0xd1c17882f51012) (w 0x209c3a187f31272 0x63c65542cd81aa 0x13e441188210edb 0x63c65b4cdf89fe)) (q (w 0x14440e874302ca 0xb343a1804b0f3e 0x33962a6856e99c7 0x339e4128367103d) (w 0x2072674c54d0ad5 0x338c0b54ceb918e 0xbc43fb4ce38e86 0x33b640481a9068a)))) (q (q (q (w 0x954107820b03ca 0x337c2694cef84ae 0x46c38887cd1042 0xe8c2ae8737021a) (w 0x16b42d885730a86 0x6a413382311052 0x354413864505e2 0x20940ef81ab01ea)) (q (w 0x91c3a18ce319aa 0xc8c4044737859a 0x1fdc17f8345055e 0x77c16682470e6e) (w 0x33b239bccd3105a 0x1cda669c20f0416 0x1d0c6718cd50eb2 0x33bc0ef8cd304a6))) (q (q (w 0x35616680d5104e 0x332239bc4171051 0x278440f83670e62 0x13e440e86450aaa) (w 0x1fdc16d81ab0666 0x33544124731868a 0xbe441682db0e62 0x1f3441083450fee)) (q (w 0x434047811b1266 0x354028815f011a 0x2d43a182cd19c6 0xabc19140d58e86) (w 0x1cc604785f8859b 0x1d0e0f281df04a1 0x32d23acc3610add 0x1c3a499c0510096))))) (q (q (q (q (w 0x7946584cb5914e 0x24ea664c25704aa 0xef2669c04b118e 0x337e2738a2700a2) (w 0x202a671c04b1421 0x33b63ce8811080e 0x33be12b820b1331 0x33c6195820d0ef1)) (q (w 0x33ce10489b7064d 0x2692166c2a90599 0x105c40849a5880e 0x5a267ac8170f3a) (w 0x2ec6684cf7831e 0x2ee4529805699a3 0x8443318229044a 0x23416d815f049a))) (q (q (w 0x23c240847b072a 0x33543314cf9818e 0x31c04682db19f7 0x67c256830499fb) (w 0xb6c0b481df19ff 0x8a403b81a7018e 0x31c16d82471492 0x2d565fe8b549a03)) (q (w 0x67c4ec83b5140d 0x340410a8b55018e 0x33f40e2824706fe 0x292423d8395021a) (w 0x33e40b4808f0902 0x35404682db03be 0x14fc6244a49818e 0x20a25aac47b04da)))) (q (q (q (w 0xbcc4168b55183e 0x43416e88250352 0x11ec24181df0356 0x714047848106c2) (w 0x31c0b4808d05b6 0x69c1328cfe96ab 0x43406a825316aa 0x11ec04682db03be)) (q (w 0x31c0b48a49011e 0x31c04682db19f6 0x27840e280569493 0x307e52a8c3096ab) (w 0x292460f8cd513c1 0x23404782db03be 0x10144284a49818e 0x12843dd4c319062))) (q (q (w 0x322440b4c4990aa 0x202c20388110c9a 0x23a4025879d00a2 0x12c3cf4c899492) (w 0x33ee52488e919f3 0x208c47480511995 0x27ca665ca4919f6 0x19146634cfb818e)) (q (w 0x10e44158821140a 0x33ec23d8b9f0836 0x3224665818b0f9a 0x2f4c0638a4902ca) (w 0x29261a287f6940b 0x1cb42a44c899012 0x4344a04cc78cc2 0x33ee21d89e09997)))))) (q (q (q (q (q (w 0x250267eca051911 0x322c41449418232 0x34063248c9699ff 0xcaa681c4050f55) (w 0x341614982db049a 0xef24ebc9d708f5 0x5aa1dec4e7144e 0x33f408c80c319f2)) (q (w 0x10e466f8a0e99f3 0xc0266fc20f023a 0x275c149847b0c66 0x341e67e80c301aa) (w 0x133c1b08adf0e1d 0x1dbc1a1832495bf 0x33f468380910412 0x5aa683ccfd0232))) (q (q (w 0x336c4114d098186 0x5841268b5b19b7 0x341c0c5810f1a12 0x33f44a08cfd19f2) (w 0x34365aa8b5a9a17 0x343418084ad19b5 0x14467c805b08f6 0x30c67e811902d6)) (q (w 0x244195430181aa 0x342c08c830119b7 0x18d45bb430199fa 0x10bc1af4cf9956e) (w 0x343617b81a89a17 0x2d52687c64d13c5 0x5ac0ef8c1f0312 0x25041498b5b13ae)))) (q (q (q (w 0x6a24ebc0c70232 0xa4c6788b558ede 0x4645ad81df1272 0xc0449c89d7018e) (w 0x5aa180c0d519fa 0x2b641f449d780ae 0x13fc3e84ad98c8a 0x101c4184c1f89de)) (q (w 0x2b6e3228ada99e3 0x1fe267ec0890649 0x1c045e04d1186ce 0x344e2a288008e03) (w 0x34561d583a50db9 0x306a68bc7370f3d 0x17ec4154c1b841e 0x346e10785b29a33))) (q (q (w 0x216a566c5fd1599 0x1e8261fc833187e 0x30fc3d0c9a51a06 0x340e08c8166987f) (w 0x145a4d8c9b10779 0x20a268ec35906b6 0x343c4114d1f8c9a 0x1e7c49d8d21880e)) (q (w 0x24e46818d238096 0x25ce60f89729a4b 0x1fa2398c731178d 0x349446b4d278b6e) (w 0x9ac13381a89a4b 0x34ae1058ca09a53 0x75c15183cb0e51 0x176c31f863d043e))))) (q (q (q (q (w 0x68c10a87428e53 0x34be2b985da9a5b 0x2c7a698c01101d5 0xea42694b1f853a) (w 0x34d608b84e09a67 0x2c2a3adc75b0ab5 0x7f42cf4d3786fe 0x34ee27787e29a73)) (q (w 0x34f61cd83951105 0x2d3a69fc58b0ad5 0x68c1058b4f8b2a 0x15ac0f482549a83) (w 0x19343f24d438382 0x17142c2835e9a8b 0x1ade35b86589a8f 0xcfe19f81a70681))) (q (q (w 0xd062a288a70f1d 0x2e5a453c4231795 0x3b21a3c34701fe 0x12543d84b9781aa) (w 0x12543de4d49900e 0x123c42e4d4b891a 0x1ee26a6cd4b0f8a 0x3382420c8410942)) (q (w 0x21044244ce18182 0x123c41748419a9a 0x24416a48498f6e 0x123c3e04d4d88f6) (w 0x31c6a647c190b2 0x353e2a785fa9a9b 0x123c40f83011a99 0x354624187b51046)))) (q (q (q (w 0x125440f8a051a99 0x354432587b5105a 0xd2418384830fba 0x20c5cb4a059492) (w 0x20b432487369a9b 0xe64589881f091a 0x20c077801306b2 0x35340c688230f3e)) (q (w 0x2ec16c82d5037e 0x2f4c06a84830fee 0xd161838345140a 0x2ec5cb808102c9) (w 0x120c1a2818f1912 0xd243ee8a05060e 0x2f045de85f0868b 0x78c12a47378846))) (q (q (w 0xefc1f94a0583d2 0x5bc5b14b1386b2 0x151465a84d496c7 0x25ca5cbc6450752) (w 0x1bb265ac4e909c2 0x26c07946a78d4e 0x27ee25589fa8ddb 0x2a9a49dc93b11ad)) (q (w 0x14ac64a4aa78a4e 0x2f062918bc0992b 0x2932605c20b1815 0x149c57b4a4d8a4a) (w 0xde296803695ef 0x1a5246fc52711bd 0x148c56e46958a56 0x1e46292879095bb))))))) (q (q (q (q (q (q (w 0x23aa4d8c11b1361 0x14ac44348eb86b2 0x25262918948910f 0x246a5e5c5231795) (w 0x14b4392491b8a56 0x2ba628e8ae88e4b 0x2f121a4c34911bd 0xd3434a48df8a46)) (q (w 0x1cc614c87308d2b 0x252a51bc525146d 0x148c453494b8a46 0x22a629188a8914f) (w 0x2f1632b86710091 0x17da6a6c4d9077d 0x21ea6a8ca310c2e 0x17fc3b94d538772))) (q (q (w 0x108c600477391be 0x355627484e09803 0x32b61a280ff1959 0x30826abc5450ab9) (w 0x19143c14d598aca 0x1e5c20387ce8f07 0x1e0e19987828f2f 0x94c2d3822b0429)) (q (w 0x2b0a6adc051140e 0x6240164ac38752 0x1ec03b83590452 0x12c1298593073e) (w 0x305c40e84070f3e 0x1b560e281bf0daa 0x954028804b19d5 0xd9c2af46d58daa)))) (q (q (q (w 0x292436a8cbc9abb 0x1b561838bd31242 0x1e0a6afc0c1145d 0x294446287cd02da) (w 0x2074203879f0096 0x19342da8d5b1046 0xc1c5e983450bc2 0x192436a47839242)) (q (w 0x1cb42a546d58f06 0x356e047816a8f07 0xc0416a809113c1 0x358e15582d49ac3) (w 0x2f225e8c64517a1 0x6244684d65821a 0xb6a6b4c7cd1acf 0x2f4a6b5c0c1052e))) (q (q (w 0x356a6b6c3071266 0x2b3a6adc5f90182 0x35b414b8d5b0c5a 0x292436a89211052) (w 0x35b62db859e9ab7 0x1b5441489331241 0x6a2499c30717a6 0x209c1798d6f8416)) (q (w 0x2342118b9705aa 0x5ac07a811b1042 0xd9c0df81ab1242 0x2f4c52481c5104a) (w 0x20ac49080c1060e 0x24cc12a82531ab6 0x2e5e1838bd31492 0x2e5c40f80c71ac1))))) (q (q (q (q (w 0x9540e2892107be 0xc1c5e98a491266 0x2c4e5898380972f 0x6a41058d5b982e) (w 0x43416a8d0705e6 0x24840b5811b011a 0x2f4c52481bf038a 0x2e5c40e80c1060e)) (q (w 0x24cc12a82531242 0x24ce1838bd31492 0x2cd25cbc4f11959 0x305c40e4cad8602) (w 0x1cbc2af836106ce 0x20942b986290ed6 0xb540d58cd505ba 0x234416834505b6))) (q (q (w 0x1b544148cad103e 0x24841838bd31266 0x5f43e649339492 0x2924060893282fb) (w 0x30452449339242 0x341e0b58cad9242 0x207467189211266 0x2f4c4998cad127e)) (q (w 0x1b544148921060e 0x15ac1cb85948dab 0x15c41b08954872f 0x32b6203883c9267) (w 0xbb2671cb7309a9 0x2f22176c68f0d8e 0xfd2363c0c1166a 0x2ec0b24d71809e)))) (q (q (q (w 0x35d610885ac9ae7 0x29225afc4f116bd 0x9940d489211abe 0x357e36a88d304d2) (w 0x20842fc8b971055 0x5b43e6811b011e 0x3044628a51127e 0xaa418082b3103e)) (q (w 0x9a413281a91abe 0x24843cf881d0096 0x101446986d51492 0x192c1824b97882e) (w 0xb6c0ef8275034e 0x24fc67b808d05aa 0x207441180510182 0x1b54524879f0812))) (q (q (w 0x357e5cb85d311a6 0x6446bbc0c102d1 0x29246af804b1046 0x23925cbcb9711a6) (w 0x2e5c49048e58096 0x357e1998b90972f 0x35e62d68c870ba1 0x218e431857310dd)) (q (w 0x208a55ecabd0add 0x30459a4d7b8c96 0x5aa59ac0c1127e 0xea426a4d7d8182) (w 0xaa406082da9aff 0x6a45248d8198f2 0x2e5c414826b04ce 0x168a6c1c6d511a6)))))) (q (q (q (q (q (w 0x7146c14d858752 0x32da6c1c8d31492 0xd8460b4d878316 0x19163228b5e9b13) (w 0x32f25afc30105a9 0x20843e6816d0c8a 0xe8c08d810d02d2 0xd1440e8a070182)) (q (w 0x234c5cb88291492 0x252a6c5cd0701ea 0x17e21a2c34509f2 0xd144158acf0566) (w 0x207c41087cd06ce 0xa2408d808f021a 0x360c4128a491ac2 0x20a413582670352))) (q (q (w 0x3d436a88d3172e 0x3046c583df1a0e 0x92c6c043459492 0x99c0d48a49068a) (w 0x234c5cb882904d6 0x942125c9210daa 0xf542e743458416 0x1de027807687ab)) (q (w 0xb52175c2eb1145 0xa5446c46d5817e 0x35440e1854e91a7 0x1dc2490c2951692) (w 0x13e456e494b8a1e 0xa1c0d44a4981f6 0x1f6427c8854972f 0x35862ff88069a0f)))) (q (q (q (w 0x18926a4cd490ff5 0x33641924d818ae6 0x83c5ab4cd9823e 0x362e21b85f49b07) (w 0x94a6c6c11709c5 0x44c1904d8f84da 0x3646043832a8643 0x25726c9c29305a5)) (q (w 0xfec3714d958e86 0x366624a8bc09b2f 0x16b25decbbd0bdd 0xb526cdcd790462) (w 0x7141694d9d818a 0x355620d8d549b3f 0xb5416c81c3172d 0x368e3be8b909b43))) (q (q (w 0x2b362688acd0c81 0x223c44b87110ef6 0x23e647c85369b4b 0x265a6d3c3670fbd) (w 0x265e17384950156 0x6a26d4c27f058d 0x34326d5c2cd0e86 0x2a745324d0d85e6)) (q (w 0x223c37983e8953b 0x36be1048b569b5b 0x36c641a81b50ff1 0x1f426d9c28905a5) (w 0x1ee26dac10501f2 0x11ea3dcc0b1014a 0x2f843d94db78142 0x319a5f0c1cd1022))))) (q (q (q (q (w 0x4143e34c678496 0x29c3fd4db981fe 0x29323dcc7b90f62 0x6d44b447fb928e) (w 0x29361d185a092d3 0x3112632cc650c8d 0xf2c36c4dbb886e 0x36fe125878e9b7b)) (q (w 0x37061b3804507d1 0x310a6e1c0b10591 0x6e121823f0036 0x1b325b1c0f916c5) (w 0x22423d46cd8496 0xcac2d48a2a9887 0x2e8e08f8ba3087a 0x234e469862d14c9))) (q (q (w 0x23b26e2c62d0bf1 0xe8c53c4dc788b2 0x16b42ee8d9a94f3 0xa5c63e82d48bbb) (w 0x31f60448c7c9b93 0x372e0e982a50341 0x14426e6c0451065 0x373e0a0813d004e)) (q (w 0x20a26e8c34f0fb9 0x6d442f4dd390e6 0x375612188e31006 0x34e26ebc1e504e5) (w 0x79c1394dd98b6e 0x17e26edc07900ea 0x2446214ddd852a 0x1d560d387549bbf)))) (q (q (q (w 0x190a6f0c4fb0dbd 0x33f40b245c18b82 0x379614c8b3e9bc7 0x1b8a6f3c2171af1) (w 0x37826f4c4fd09f6 0x1cac2a44de189fa 0x37b61c786229bd7 0x304a6f7c4e90a81)) (q (w 0xa341924df18b0e 0x240dd4df38226 0x15ac50283969beb 0xb941708660940b) (w 0x31de63b8c469bef 0x23dc0e2839703da 0x37ee01789a29bf3 0x26d234cc10d0d31))) (q (q (w 0xbc55f4dfd887a 0x380602581669bff 0xfd2701c7470b3d 0xb341824e058ace) (w 0x38262d484e69c0f 0x1942705c43d0bf1 0x70469f4e0d8202 0x36fa707c54d1a7f)) (q (w 0x16c2708c5b71c06 0x268a709c5c5076a 0x166c2694e1580a2 0x251c566459b8c86) (w 0x14145bf4acd925a 0x93e0d5824e9c2f 0x1b6270cc0ad0ca1 0x5c2278003071a)))))))) (q (q (q (q (q (q (q (w 0x55c29b8641079e 0x1dec096812b02b2 0x1b2c33c86691202 0x3e427f83130d9e) (w 0x5e290824b0666 0x2e0a095c893006d 0xe2c2c1412d8772 0x262a1e7c55d0ac2)) (q (w 0x6b4162444f90fe 0x53c165452185ca 0x383432c4679848a 0x19e419881b3035a) (w 0x1acc53e83111902 0x92c323866b0d8a 0x224e2a5855c8d97 0x262e12581fd1381))) (q (q (w 0x270632c86970a8d 0x386e020803b0cb9 0x2b323f0c7b90fc1 0xb5270ec4ef020a) (w 0x244c70e4e1f91b2 0x2a9a489c24b020a 0x8c42d84e1d8752 0x7f41884e21844a)) (q (w 0x389601280789c47 0xfca63bc1c518ed 0x15142f84e27809a 0x2a5e0f68a969c53) (w 0x151453889bd0b45 0xf3e39f83ce9c57 0xb4e15582af05a5 0x225a716c0450691)))) (q (q (q (w 0xa5c59f4e2f8496 0x26ee1d489ba967f 0x1682718c1bf18f1 0x29d44104dff9bfe) (w 0x32b62468cac9c67 0x21523c9c7930509 0x32b429b4e3589de 0xcac1138342995b)) (q (w 0x19d40854e37864a 0x22fc1224e398cae 0x19dc37d48bf82b6 0x1fca085c4290216) (w 0x13bc320467784aa 0x17262e485b09c77 0x263a71ec40510cd 0x3c0774e3f86ce))) (q (q (w 0x390e0d588b89c83 0x2252722c20d0b91 0x391e3ee87f3194a 0x32b429b848d0f59) (w 0x32b427f8796995b 0x32b61cf80128f2f 0x1ed2724c58b0ad9 0x13bc6784e4b891e)) (q (w 0x13bc59b4cf18a6e 0x39361328252966f 0x1ab43da4e4f8412 0x1ee405587ae8d5b) (w 0x1140ad4e5188ca 0x9a40df82549ca7 0x1c4423484d09cab 0x248e0da89229caf))))) (q (q (q (q (w 0x1e1c4478e5715ad 0x1c14264846e9caf 0x3966447878715ae 0x295a3d1c4ef0f45) (w 0x3ec4284e5b87c6 0x41472b47d78fae 0x397613b86cc9caf 0x1ff272fc1c318f1)) (q (w 0x2d2241fc83f0162 0x19a46144e618386 0x19041e6874e9853 0x9bc712474f8c7a) (w 0x251c1e284d29c4b 0x4fa731c4ed14e2 0x96403e4e65804e 0x39a604d80e89ccf))) (q (q (w 0x2d72449c6971125 0xffc6f44b5d85ea 0x8342e382369cd7 0x9fc3664237804a) (w 0x195c33a81089cdb 0x19d60da8d5c8213 0x357641b85b71071 0x39be25c809d01d9)) (q (w 0x39c613f84230be1 0x39ce12c802f00f1 0x4fa73ac1e10391 0x1972119c33d0466) (w 0x17fc5ac4107820e 0x1a0e34182ee9cef 0x1f3273cc41f0db1 0x7f454f4e7b82e6)))) (q (q (q (w 0x39f66478828953f 0x108c5e0814909a1 0x40c1d784d49cff 0x3a0e11281a89d03) (w 0x17c2742c1b51aad 0x360443444cd899a 0x206a743c85f10ce 0x3a2640988171b02)) (q (w 0x3a2e40b81fd10cd 0x1ed262fcc5f102d 0x29c72c4e8d82ee 0x128441e4e59891e) (w 0x128440d4e8f8f6e 0x1eb425087949d23 0x1eb629b8e8f080e 0x1eb2747ce910f65))) (q (q (w 0x123c3df4e9189de 0x176c2028d5c9d27 0x3a5e6ae86429d2b 0x33c274cce5f0aa1) (w 0x1eb474887a31892 0x1eb65dd847e8f47 0x130a678c9730f0d 0x14bc6784e9186ba)) (q (w 0x21ae519886a99e3 0x22b23d6c37b0f59 0x3a6e1bd8bbb1682 0x11fa435c86b10d9) (w 0x225c47f4e9d86f6 0x68274fc57311ff 0x76c1764ea184ba 0x3a96455881e9d47)))))) (q (q (q (q (q (w 0x3b2517c0b7145d 0x3a9e05f86d50106 0x34ba0e4c1c918f1 0x101441b4ea98b6e) (w 0x3ab62db878a9d57 0x211a5bac3b716e9 0x2112423c7c3091e 0x2f8440d47c18f82)) (q (w 0x2f8608d8bc8908b 0x1f644378ae110a9 0xf4c6a6486f9036 0x2d7e0638b5e9a9b) (w 0x37ca6e9c2391ba5 0x61c34c4df38672 0x394615d8e509d5f 0xc52189c24b0625))) (q (q (w 0x92c18b43158496 0xc461258310862f 0x1c9a1a8c24b06a1 0x92c47147278496) (w 0x149e2938e8091c7 0x370243cc08910f1 0xa1c54e45298a52 0x2d8e1a68b62953b)) (q (w 0x8da5d1c2991745 0xabc6b1423784de 0x28fe2958a3e9ac7 0x29f2491c34b1245) (w 0x92c6ea4a7d8496 0x5e0b980169b83 0x1dfa648c52d1921 0x146c380477f8496)))) (q (q (q (w 0x2b861258ae08e03 0x36b2490c1a51241 0x14b40954dad8a4a 0x3de29580f68257) (w 0x39fa28ec51d0f2d 0x92c59d452b8a46 0x19e61a786788a5b 0x17d23cbc51b1225)) (q (w 0xd346e149138a9a 0x36a61258da89677 0x2ac2290c34b0a41 0xcec11b4ab1869a) (w 0x14962928d32846f 0x2a7a699c24b1c45 0x148c39b4a9f8496 0x146e28d8b368a47))) (q (q (w 0x2dd239bc34f1921 0x4745e44b379646 0x324611581a896eb 0x21626e1c2250425) (w 0x264c2cc4dd58b6e 0x369c3f34599928e 0x26861b089a09b4f 0x7f474582610f51)) (q (w 0x203c27c87ca8f53 0x39fe20d8d349c47 0x11c45e083671099 0x23c44778cc69d03) (w 0x35e2478c5b71bb2 0x12344084cc7846a 0x435c480d901a 0x23fc51988628003))))) (q (q (q (q (w 0xa4c5af46b990d6 0x27fc3b88a8890c7 0x3e4189486b886e 0x4140954e8b8666) (w 0x2bd62418af48257 0x239a6afc4f91abd 0x91410f829f03a2 0x7f44718a9f062a)) (q (w 0x1a044848667153f 0x206a340c1050cfa 0x28242b0480d901a 0x11fc20d83610be2) (w 0x6ac4cc4a0988f6 0x92c3408e2c9d63 0xa4c6ce4e2d808a 0xc0618086c69d67))) (q (q (w 0x3672504c5451411 0x9403e4eb5852e 0x3ae606289349d6f 0x1e7a75dce8d0fb9) (w 0x329412241818302 0x2a7654e8d509d7b 0x3afe14a89f7126d 0xfd2760c1891791)) (q (w 0x3143314b139626 0x17fc28d4ec38526 0x3b1e06a89709d8b 0x2dc4b884db16b5) (w 0x3b2e0c689309d93 0x2fc23d8b450cc5 0x120c415881f0bfe 0x2fc5044b45891a)))) (q (q (q (w 0x29860258a609413 0x2c9e2778b271c75 0x193a766c09105b5 0x27dc5ad4ecf8a5e) (w 0x257406089f78526 0x3b4e27887009da3 0x207c3da80d50da9 0x390276ac48d0942)) (q (w 0xa4c1924e4185ea 0x5cc08987cc9daf 0x1ed20b9c1190fba 0x13446841818302) (w 0x1ed405f89349db3 0x120c24684a1103e 0x3b760c68d729db7 0x3b7e04a819301d1))) (q (q (w 0x1234770c47b103d 0x39ec3ee4ee38906 0x23404386629cf7 0x3a3c5258c489dcb) (w 0x1ebe05080bf0f5e 0xcaa624c0c516b5 0x3b9e1078e8f8526 0x209c4108d7f1039)) (q (w 0x3b41ce80e89aff 0x3ba60088074873b 0x1be2775c01d0dd5 0x38c18246f9957e) (w 0xb6c04981bf0562 0xa5c21d8eb5173e 0x120c6db42b1818a 0x123407d8c009ddb))))))) (q (q (q (q (q (q (w 0x3006415881f0f9a 0x1ed2777c0bf0f69 0x209441588271412 0x12845a287b49413) (w 0x14dc2cc871a968b 0x209c76a84230bfe 0x29d276ac82b103e 0x2d163c6875d168a)) (q (w 0x2d12714c4231c51 0x13bc3a74b459da2 0xa4c2778ed49da3 0x3bc63aa8b549dab) (w 0x3acc0df8ef381aa 0x2d1476a80c516b6 0x3b545568a749dab 0x20aa77acb451dce))) (q (q (w 0xd044134ef79466 0xd8477cc8251056 0x6ac77b848308fe 0x3acc16e80c516b6) (w 0x2d147738ed51dea 0x83c2a78a9c968b 0x2c9a54ec2950656 0x31f440f85fd091a)) (q (w 0xcb454e8ebf1d86 0x20845a28295064a 0x3b561258808968b 0x29d23d7c0c70f5d) (w 0x3b8a77acb4517a6 0x128440f87af0ed2 0x19a477a87af891a 0x3bd65a28bd3111e)))) (q (q (q (w 0x123477bced514e9 0x3bda77dcb45103e 0x171c2f04efd968a 0x92c77c4eff84ce) (w 0x225c3bd8ed09e03 0x127424b855f0c36 0x2094125878d0e66 0xd842e98f010b2e)) (q (w 0x3b3c062848308fe 0x3b8c76681ab1012 0x2d1477d80c51dfa 0x2d141588efa968b) (w 0x6fc12842b19dea 0xac44104b4584d6 0x13a43bc8d348563 0xcb45e88b290f9a))) (q (q (w 0x7cc62b4ed19dae 0xe8c2f58b450ebe 0xce4271841b0352 0x1f342748d350676) (w 0x3b5c1968bd11652 0x20ac41385451da2 0x1f342748e7e8ebf 0x2d16539878716b2)) (q (w 0x3b3c41385450ebe 0x31d23afc82b104a 0x62427183b900ae 0x2ca43e684e91a6a) (w 0x2dd476b832d17a2 0x155c2364b7592ba 0x1c1469a86230836 0x2d143e684e90ed6))))) (q (q (q (q (w 0x29cc3c38897111e 0x17fc40f8ee716ea 0x3b9c7614b459056 0x2094158875f168a) (w 0xac476d882b0bfe 0x3540ef83048ebf 0x15c45d54b458ede 0x207a5bac6230c7e)) (q (w 0x2d642ab846d0872 0x188c27484e10836 0x38bc3b585ff0f0e 0x209444787051012) (w 0x20ac76d88090496 0x2a560488a948aaf 0x155e158875f0aad 0x1d7e1ca839901dd))) (q (q (w 0x13825d5cce71039 0x2f461588557087a 0xc9421e8abb1bb9 0x3b6c3c34c57852a) (w 0x34d65e884e90562 0x34d41588c571da9 0x33c2158c55717a2 0x2ab408c811312ba)) (q (w 0x38ca2abc2b11d86 0x2f4c44786690f5e 0x300441045578aae 0xe9c3a847af8fba) (w 0xa6c31183370842 0x17fc5c88a5909a6 0x208441381a90f9a 0x1c6448188251056)))) (q (q (q (w 0x1c7443f871b125a 0x1eba38dcc1f0a6e 0x1c6a3d7c1190226 0x6fc3c380d50eaa) (w 0x44c75982db183e 0x3d43d7808d010e 0x11ea2abc5570562 0x12842418aad1dde)) (q (w 0x3bdc158808f0aae 0x23c77145579042 0xac42ab871b810e 0x2ab627f87cc8aaf) (w 0x2f4676a81150f0e 0x1d745044bd3823e 0x1284241878d0e66 0x2f4c76a848d103e))) (q (q (w 0x155e1588557023e 0x16cc24083eb04a5 0x306c043808f0bba 0x155c3d78ec3041e) (w 0xac408f82b10aa2 0x155c76a8e328aaf 0x2f422eec2b10e36 0xac42ab85dd1db6)) (q (w 0x17763af83808aaf 0x1c6e046808f0bf5 0x1d7e2a785570562 0x3bfa3d7cee50561) (w 0x6fc1ad81a90b26 0xb6c2fc82b311da 0x234043808f05aa 0x1d7c76782b10f5e)))))) (q (q (q (q (q (w 0x14943ef42b18aae 0x13bc29545578fd2 0x2572295c82b1042 0x2f223afc16d1792) (w 0x14ac3ee47af82da 0x1e345388917128e 0x1ebc295c81f091a 0x2082504c2b10ebe)) (q (w 0x373c196882b1d8a 0x39ec297817902da 0x282404a896d17a3 0x1d7c3d78ebb1cf6) (w 0x3044874a098562 0x14aa600ca0917a7 0x2fc487452b92ba 0x28246008ebb0a56))) (q (q (w 0x3b2475d452b8562 0x2eac0828ce2921f 0xd8440488210fba 0x10ec40f848d08da) (w 0x2dc04a80930836 0x29c448b8947052e 0x3aec73d890f0f1a 0x14ac158875f0f5e)) (q (w 0xb5c73a80e88a57 0x23404380810eae 0x5b42958bd31d76 0x5b45f042d78562) (w 0x2dd23abc90f0a57 0x50409f832d00e2 0xb7476f8011169a 0x1dac3bd85ff1466)))) (q (q (q (w 0x20244158edb1c5e 0x2574297817902da 0x39ec75d8095016e 0xac416b87570a56) (w 0x2dc59840719d9e 0x3aec038843d052e 0xac416b852b1cf6 0xb5c2958e7b022a)) (q (w 0x15146c240718562 0x1d5e4e5851085af 0x20ac41385451ced 0xa4c049841b1d8e) (w 0x25405b88251dce 0x188a3afce7b1d76 0x106c1e48ee30ea2 0x13443c5832f0662))) (q (q (w 0x13bc2ff8da314ae 0x4144158bd10882 0x1dac3ee88211012 0x3b545388947112e) (w 0x39ec75d8095016e 0x1c43d788250ebe 0x164c2f043c98562 0x8d409f851106b2)) (q (w 0xbc46e7833d004a 0xb6c16a8435037e 0xf2454e82970126 0x39ec13680b7012a) (w 0x14bc3d78ebb02f2 0x3b3c03882b102da 0x1f340bf879e8793 0x4340b4804b0f5f))))) (q (q (q (q (w 0x1d42487c16d010e 0x182c3048a57078a 0x29c445288ff128e 0x2cc60278d8e9413) (w 0x20840d482171411 0xb540df82dd05e2 0x21c0478ee305b6 0x20940b98ed5011a)) (q (w 0xf2407a890f1d76 0x1d7a10bc0710562 0x1c410b852b153a 0x34ac0d443c98562) (w 0x151476f8827001e 0x17fc51985ed05ba 0x2dc049828904ee 0x35c45d5475f812a))) (q (q (w 0x10e440f846d06c2 0x245c3ae875f0836 0x154476d882b0f1a 0x14bc0bc8e7b104a) (w 0x3b5476780711d76 0xac410b852b0792 0x10f414b809280e3 0x3aec05b809500e2)) (q (w 0xac410b852b1cf6 0x85c2958e7b022a 0x85e41680718562 0x1382158c16d0a81) (w 0x95c3f943c98a7a 0xa5c21d85fa8ebf 0x27a468589d8921f 0x2a766ef866293b3)))) (q (q (q (w 0x2b4a5bac0c51879 0x10e44da4ad3818a 0x2f4e54b8e5e97a3 0x1dc2600c41b0ca5) (w 0xed43b84c3d8766 0x1f8262bc8ab156e 0x2fbc3f947e19ca2 0x1dc45e6835e99c7)) (q (w 0xab44f68ae2979b 0x30c5d24cf19396 0x342e21e88dc974b 0x1ec69ac22f0059) (w 0x31644384d8f80ea 0x39461df83f690e3 0x1492356c6ad0fed 0x25a43fb4e5f9122))) (q (q (w 0x7343ee8ca5104a 0x20742db8ac292d3 0x20a43e68821104e 0x4142684ac3839a) (w 0x292c3858e77839a 0x1ed40b787dc9cff 0xc344e6416f8f9a 0x1c443bd85a10a4a)) (q (w 0x36fc44788970e8e 0x3b160e685b70496 0x38764288e1d0fd5 0x3692763c4051021) (w 0x36960e6824b1cba 0x15341ec89cb0a2d 0xd6c2884e5d965a 0x1abc1224ec986b2)))))))))) (q (q (q (q (q (q (w 0x1d5a768c1cd036a 0x1d5e596854d07b2 0x1f7441381051cbd 0x73412584e9103a) (w 0x1f744488e76965b 0x2cb43ab8a890836 0x2e94764824b09d2 0x224641081cd0c9a)) (q (w 0x29c44a38525104d 0x3b12596c1cd0496 0x20a44138e5f8752 0x3b162748891103a) (w 0x2082596cb2d1039 0x3fc6d24edb9d8a 0x10144254ee58666 0x3bd644888289ddf))) (q (q (w 0x3bde2748ee50f99 0x73458b8b0515c9 0x3bee08287dc960b 0x150c5484da59b4a) (w 0x11dc1568efd86c2 0x2c1473b88250836 0x14342878ba50fba 0x3b6c2748ef51dee)) (q (w 0x1e343998a71128e 0x20b40e6824b1122 0x2c164108891192e 0x2db472e8bfb0ead) (w 0x20a25b6cb051d8a 0x39dc64c4cb99972 0x207454484e90836 0x251c3258ec9174a)))) (q (q (q (w 0x22441258b6d14e2 0x2c125b6c1cd160a 0xffc57f4b058c96 0x1e5a64cc44307f2) (w 0x349c3f547979212 0x20c45828eee9a4f 0x22464488b6d10a2 0x2242582c4051061)) (q (w 0x3d45964b6d8a72 0x3b160c380bd02ca 0x3b1476dcefb1659 0x130c3ab851309d2) (w 0x22445b68ec908ae 0x375442d4ec59042 0x2db46808ec49bab 0x2cb40c38b609d8b))) (q (q (w 0xab404588211db6 0x130a596c4c30a9e 0x158276dc4571d5e 0x1b541f087f7057a) (w 0x251c3998277154e 0x29c43c68a7d05ba 0x1f7441281051412 0x92c6d283311046)) (q (w 0x16c42a181f3039a 0x207476d882d0b56 0xf4c1ec848309d2 0x2cb441084570986) (w 0x1444764851309d2 0x3b145b6889108ae 0x26ea15ecb6d1a02 0x5dc3f546d58b6e))))) (q (q (q (q (w 0x7343c384050f86 0x224670e88668f87 0x1fda4ddc3a91489 0x28260e686ad14fe) (w 0x952596ce7b1045 0x2e40754b6d84da 0x6044114da5812a 0x15341bc8c4a8303)) (q (w 0x3b1654887e69c3b 0x1f343ee87fb14e1 0x34940e6881d104e 0x20245d28b9f09d2) (w 0x144c29c853d057a 0x3b6e21d8a888ff7 0x1df60e6877d1d2d 0x28dc4de85fd1555))) (q (q (w 0x2aae1d48a711d5a 0x3b6a77ac2bd1011 0x14e43fd8d1d1cba 0x2aaa289c8210a26) (w 0xe41f447fb839a 0x2074413879f0752 0x6d43cd4039839a 0x3b443fb47a78f4e)) (q (w 0x2aae6e88ca5104a 0x33b2147c28f1961 0x3b544224ced978e 0x13a46768193178e) (w 0x4bc09b816d057a 0x4be32485130c9a 0x1cda357c1cd0d5d 0xa3c1924845814a)))) (q (q (q (w 0x1934667428f864e 0x397606282da99db 0x10ec2fc4ed5838a 0x2aec0d48c250632) (w 0x44c5e3833b0672 0x3bd4676826d0c92 0xa643bb4ced8a26 0x11e277fc10f1def)) (q (w 0x125c57f44798836 0x3c0e01282129e03 0x1c642678c990a6d 0x73433e867b128e) (w 0x11fc20d8ade9933 0x2b7e24181cd08f6 0x391c1d487870142 0x208c40e8827194a))) (q (q (w 0x25743f9864d09d2 0x33b42898ef51dfe 0x44c5b34e47839a 0x391e72388209e0b) (w 0x3bfe2898ced1dfd 0x34c71d832d1b9d 0x11dc24084410c12 0x3d41fc836115fe)) (q (w 0x106c29283ff07d2 0x28dc4a3892d0de2 0x32941d48a710f1e 0x5e475d882d104e) (w 0x24e43f98cbd1dfe 0x20742f184e908ca 0x391c15e864d1012 0x734289812f19da)))))) (q (q (q (w 0x3c14099877681a7 0x33b440480d3052a 0x192441082bd0a26 0x272c21d82ac81a7) (w 0x2162069c0d30a9e 0x1924069412f946e 0x25ee087897a81a7 0x33b629c8b4117f5)) (q (w 0x20a26e7c113178d 0x33b432747fb8ff6 0x205a723c51301a6 0x2732763c80b1d8e) (w 0x216442d89bb1306 0xbc64c815a9307 0x101c3d5826904aa 0x119420281cd0fd6))) (q (q (w 0xea471e47ab8bc6 0x3c07947ab8f56 0x1eac0bc8ebb05fa 0xcec09b81a91306) (w 0x373c2b3832d0272 0x2da423d84770142 0x2e942a1864b09d2 0x10ec5d2881d11ae)) (w 0x9cc64b1d8e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520910950406),(6,59485062437019035034756677438475403335),(11,436881602803654685),(13,6125441223305713281891541409120262),(21,66498447071048940483936400),(27,86441110967250403264249873),(28,100953939941868726341124143),(41,932353986195079312),(56,9150620989087667724382),(59,7637744776267170939016),(76,7859258829188887683222),(105,73451135926196073838338254),(106,12416393279),(109,87971601784974),(123,1012721393541556220450100715534),(131,1824007880823758854),(132,2139957435934103912454),(133,282277532887434866873424109578),(149,27505977261052074471448593),(150,8670987648569691291822),(151,579423641773645631237808316478),(156,1526547414815269526152785086931602065140496190758021980218),(183,86871888822305),(185,102814739865633),(188,123155906691105),(190,85768416796697),(192,123155504037921),(208,222104838832168),(215,3800263492206267260938),(216,13208413748962376736809),(222,3763379007409476419590),(228,1035929081647317160),(230,95),(257,2140029502325308604422),(267,1117019163706794078),(273,128452353101016640017219596),(281,544750745893543643508466991252),(283,8892389092256384262289),(293,516155),(295,792729753094307879),(327,8965964399368870363290),(342,1117026313418997970),(344,123709823844385),(350,8966113035201688485947),(358,102816753819818),(361,103916131229862),(363,109412029908202684592807978),(373,299606879753503323454850826265),(374,2103172047373022330904),(384,968374535937318975),(385,120410080493651),(392,1414163272303001642),(393,1414163272303001626),(394,1414163272302936090),(395,1414162721943142426),(400,846779546229620893),(415,12685099164),(416,34760565381074805980643366),(418,1058442681200779430),(419,28413151371721600143843357),(420,10551947470165694996494),(424,1751934893287653406),(427,220457719136328),(459,9150666051479267508390),(462,55616786528941771532173456),(478,1053962723422486682),(484,1013430326775783578),(487,1010267275345448851108805279782),(490,130307833028780),(504,113812741644303),(524,3542153207406987378704),(551,1896143544348737592),(561,73752592536779443454320793),(572,972895727079022663),(600,136903762043084),(607,136903761952921),(608,1117015867454570701),(614,111829881506892948152139803),(621,126456253759655),(634,28110882955774699495309318),(649,8966113035201688486044),(650,1094495120471548054),(653,522470889196339260),(654,871584748658485019619367772192),(655,102261762416683),(656,11437526291494759424041),(657,34760233285634986286137366),(658,12765628834750780792858),(659,12765628834200420605963),(660,100949106358957323512569887),(661,120408805466145),(662,777500098112323837167787278395),(683,856725236946700783730016108570),(702,4464621032526035189812),(703,931000429492393648415188647990),(708,1121523315976626377),(716,1032477055856009047308482863186),(717,7708172336237054321208571025776666),(727,8670987641972487217325),(736,1711418441103540269),(740,1058458625931321514),(741,1085495067303870637),(750,69521130730622216419066004),(802,240187873930720264126225162266),(803,28991799358),(808,26105430022),(809,1666398390298755122),(810,26373865478),(811,26642300934),(812,213308745809960),(813,4206118886174890491944),(814,27179171846),(815,27447607302),(816,224853617901608),(817,1035928531555958934),(818,4464630030378300047416),(819,3481903),(820,3514655),(821,3547451),(822,32644465531862044113453116),(825,3547417),(826,108202698242195238399959087),(827,96768164479022),(828,6288294709540321106910483858055195),(829,3383583),(832,47688366808425346987982027124308697102),(833,4427475311459307946008),(834,3547423),(838,3318049),(839,216057524879400),(840,218256548134952),(841,220455571390504),(842,10551929453568162258958),(843,3187043),(844,87971601817753),(845,3186983),(848,3350823),(849,17531343052985563827470346),(851,2711851),(852,3187015),(853,1080963428250878096),(854,136351656902713),(855,2482238),(857,3547439),(859,168778524885032),(860,5030636817228663613330864235593784),(862,168780672630856),(863,3088695),(864,3449143),(865,10588710351726105116694),(866,3547447),(867,101167351988383),(869,28411933724469953783218207),(870,423371354281492506),(872,13872496542762679066649),(873,3252579),(874,109411956121219791879364655),(875,3285347),(876,378344154972897286),(877,4206317070399367184467),(878,27506272503542194532073478),(879,222656742391880),(880,10551929453568162258970),(881,224306009833544),(882,11585037195888474431514),(885,32039633624114613744893962),(886,65288783476248604570755208),(887,2842959),(888,3481935),(889,3514703),(890,123709622419609),(891,3187027),(892,512550096525354522710328467478),(894,3383639),(896,284755528881373903497283764246),(898,3514711),(900,71032767710572707816292511),(901,2842911),(904,3514715),(907,396364600662482975),(909,16309305499),(911,194071050813500),(912,1824024375511933004),(914,225331384312137681361747558431),(915,1414180314733232157),(916,7708226808319567020413126003294265),(919,3383655),(920,134156727582907),(921,3449191),(922,3481959),(923,355810211233259542),(925,33853797224871843798024232),(928,3383659),(929,101716571013289),(931,3481963),(935,114852233012476310769533000),(936,36573880323514957748928556),(938,136351858401432),(939,73450914551758039910400206),(940,127008760971335),(941,35063091988392191936053318),(942,3449203),(943,93469629595694),(947,36272091640008665385730100),(948,126457998663854),(950,123709756268697),(951,102816753819802),(952,123709622509772),(953,36574249204355436173115448),(955,1053945129088696474),(956,128657021952174),(958,72544183180896352560726076),(959,423371354281426970),(960,17833685210871661313736710),(961,224308023345251),(963,3579091739248066805792),(964,3383667),(965,522476936711864382),(966,28186492990),(967,28454928446),(968,34760417753075723381891134),(969,4206118886174890213382),(971,126039482249344109966221343),(976,131955220938849),(977,7140022264638931450027755482890272),(979,8486322008206566809616),(980,594281947880267333963476230187),(982,74962256293718162583183510),(983,85771571437601),(988,963870386016215063),(992,8634085150470546735193),(993,594258977035104407958980255806),(1003,8855419025868774957083),(1008,7896026205551489114135),(1016,61057653792539602598674478),(1021,73451098460679846719250494),(1030,9150593984536695742522),(1055,8043744286519219970071),(1056,1117015867252736089),(1058,2914833287466285522969),(1059,8855401009271242760281),(1060,7896134288640320413774),(1073,968376736504078399),(1077,601709891971112877298493800648),(1079,517286693199934869029998259543934761680958),(1080,73450766923757856256327884),(1081,95667176218673),(1082,91276186993368266130579473),(1083,9150621011629736509529),(1084,12617998487),(1085,113813010899089),(1086,2941215),(1087,3449209),(1088,8264979067335235330075),(1089,1094503917638443206),(1090,119311441690777),(1091,299607786669183913019509448718),(1092,299616551934922590019721297952),(1093,13872496542763753201752),(1094,2892063),(1095,28723363902),(1096,7018308004812538888719964559761467),(1097,117581244339748101895807014),(1098,3468267126628559273998),(1099,27716730942),(1100,36574286196931022201487422),(1101,1058466873409683663),(1102,36573843430029008950460454),(1103,36574286196931022469922886),(1104,1080950781651984414),(1105,3099395317540793450536),(1106,4464634535077439062072),(1107,34760011924705551143452694),(1108,124829228345221518832894039),(1109,127008023109834),(1110,9150666051479267770566),(1111,1094495670428688586),(1112,133603012305049),(1113,8523418188582915293334),(1114,8966158066798841749654),(1115,129206509478030),(1116,1058448728514674830),(1117,91277699689437103546294314),(1118,1094478076094898346),(1119,1906700021514556485133593624100878),(1120,113813010628679),(1121,13892698183),(1122,10738720910),(1123,9664471119),(1124,133603280773279),(1125,113812742332561),(1126,13892116495),(1127,108205613165563492789141574),(1128,9664602209),(1129,1094498966815842487),(1130,10603716663),(1131,12215107647),(1132,1117026313418776754),(1133,129755929460842),(1134,120960977617055),(1135,12618090910408166268998),(1136,1040440377856114857),(1137,11142315338119512449038),(1138,1013406134097330321),(1139,4206100871776381009960),(1140,968374535870169230),(1141,1035948325181448397),(1142,136355885252793),(1143,1711434386102509621),(1144,517290349550164463064450039035320150122540),(1145,10551974489564368805902),(1146,88521223381088),(1147,1044962122311065775),(1148,299616249703467686362427654176),(1149,5903647201614279065630),(1150,932341340871843994),(1151,4464580491881910616120),(1152,3514721),(1153,3383643),(1154,240188780772735502628699062304),(1155,2842939),(1156,3416379),(1157,2580767),(1158,4280068013498871275549),(1159,133605831139511),(1160,1035928531287408799),(1161,1099011915513651410),(1162,10588710352276196474902),(1163,3449175),(1164,2810143),(1165,217903743633626957657296543758),(1166,3088727),(1167,2547999),(1168,74962366987671961165291689),(1169,3800452647788931833870),(1170,136355885252797),(1171,1040432131183337622),(1172,9150593984536427307062),(1173,2892119),(1174,3416445),(1175,213310893555784),(1176,102815075917977),(1177,1040432130981437511),(1178,120411020517526),(1179,1094477526070509718),(1180,12215238719),(1181,100065155334207),(1182,96768433111086),(1183,932341340804694166),(1184,118210050654367),(1185,1094504467595583658),(1186,120410952958111),(1187,3416411),(1188,27506309415048039130251290),(1189,1013431426757615773),(1190,1094503917571162290),(1191,127008023109774),(1192,108203104070562660382826534),(1193,1085494517078286505),(1194,1044962120432017583),(1195,1040432130981970062),(1196,15100354663),(1197,133055537406035),(1198,11678236735),(1199,13208413754460270542886),(1200,1094477526070542490),(1201,8633787858466026315806),(1202,8634085096041432768608),(1203,8265123215508995563547),(1204,569514684466311517818929283094),(1205,118761685950614),(1206,14430150809),(1207,102816686727318),(1208,102816686727321),(1209,123159933321309),(1210,129206173802669),(1211,86441553801710807428620317),(1212,716158662750707862),(1213,968376734893449369),(1214,136351858475181),(1215,981863891188064346),(1216,8486484158686758821927),(1217,4868357728518248352369821824442428),(1218,1914089222441615402),(1219,234211372563513350),(1220,3947837444795876573190),(1221,3948026603128125538351),(1222,13872496542212319518776),(1223,13208332681418425950255),(1224,1116979576859156510),(1225,3416435),(1226,91277847263391892178780174),(1227,36573843357957120254591001),(1228,1053944579131490446),(1229,119311374598343),(1230,990912328639144095),(1231,3121467),(1232,1058466322848006215),(1233,129207314800782),(1234,131955220553745),(1235,1080987068086222902),(1236,1080987066475610142),(1237,1085494518957596873),(1238,120410617757855),(1239,120410953302203),(1240,1053962723153674399),(1241,128658296430691),(1242,120960977617083),(1243,103915594293390),(1244,96218677321870),(1245,13355951674954057736271),(1246,3416427),(1247,13355960682153647882282),(1248,3911169165217732329512),(1249,186372858675272),(1250,1058466323049865370),(1251,7416487435123968778406),(1252,113810124955694),(1253,133605831188693),(1254,1711429987989159996),(1255,129207382008015),(1256,14765744330),(1257,123709756620959),(1258,1094498968963555482),(1259,7600842272125008134288),(1260,1013428127551553686),(1261,10469482555),(1262,788217355561607247),(1263,116009215451286),(1264,1035946125889749142),(1265,16106774545),(1266,121510599155912),(1267,972895730905194646),(1268,1013428127551529110),(1269,118210788810902),(1270,121510196502728),(1271,1094495120404332698),(1272,68010157995616555272192150),(1273,1013429223841546390),(1274,101716973535290),(1275,1035930730914758806),(1276,1058469622188712090),(1277,1013431426891849943),(1278,118761685475478),(1279,1058469622188753101),(1280,972895727750733974),(1281,123709890977992),(1282,74962256293718159898493070),(1283,113813010899103),(1284,9150404799259163901974),(1285,990912329042026706),(1286,120407194779790),(1287,120410952949902),(1288,9664602191),(1289,118211594494102),(1290,16107307087),(1291,1089999768255258822),(1292,15100452979),(1293,13872496542762007986201),(1294,1013431422864801934),(1295,123707608785049),(1296,129207314800838),(1297,1013430326775750810),(1298,136355885293748),(1299,120410617782426),(1300,86441406115155582617075737),(1301,1094498968359362743),(1302,133056142303399),(1303,101167352160409),(1304,133605831123122),(1305,4464630031477811691576),(1306,3468402267056396288026),(1307,3948017612972844769342),(1308,436899197137535038),(1309,3357685767219580567558),(1310,1121520016703504534),(1311,26296202859679909463449614),(1312,986391685037965471),(1313,7505387856700126030729720984199195),(1314,1630365194696540234),(1315,109412682498185),(1316,36574249204354882658869273),(1317,10551947470165694996502),(1318,1630414672786972714),(1319,134702725243050),(1320,87421711687822),(1321,60452784991338113027678348),(1322,1040449725517127830),(1323,1558298803491651610),(1324,29319845736440270149648410),(1325,287236849347507371761057022026),(1326,3911061066183834943494),(1327,113810124972103),(1328,788217356233130129),(1329,120410416455822),(1330,1099011914909311159),(1331,986376289995956366),(1332,1085494518957400233),(1333,126455716888743),(1334,1053962173465329862),(1335,28413114347620815381717014),(1336,27918057534),(1337,3579091737047298474013),(1338,436899197540089888),(1339,226507180834876),(1340,129204025581643),(1341,194071587815516),(1342,423370803921633306),(1343,3468267139824309649430),(1344,36573474423075646063656985),(1345,1013430876934185105),(1346,1842020078430904330),(1347,15975159621249294188566),(1348,8486475169637500305608),(1349,1035945575932575944),(1350,134705275633844),(1351,1080993118353580239),(1352,13208413754460270772294),(1353,824256049930616982),(1354,14161477815),(1355,1040455771153162409),(1356,297140974715081602774772285492),(1357,8560329705974331457736),(1358,8486475169635688104086),(1359,3501628076212217709971441120048440999378370574),(1360,1121496923670519958),(1361,1058472370632253645),(1362,8671005660219757420744),(1363,12765561280205473407007),(1364,614085967264501865862003212471),(1365,8486430115495793778730),(1366,10469777501),(1367,891425031574052344718489616454),(1368,11437373169657520209951),(1369,71032878427068147458179243),(1370,8707921672962785788108),(1371,127008090284239),(1372,109962371203209),(1373,136355885326525),(1374,1040455773099507878),(1375,13892698187),(1376,8486322025807343861928),(1377,8855491117553982603323),(1378,3210111814629971255306),(1379,133604757094499),(1380,23823728646),(1381,22749986822),(1382,1032515441575013017177448480794),(1383,133603012305055),(1384,120960976576539),(1385,133605092802743),(1386,1094501717474140319),(1387,3468267126628559306774),(1388,227808473316528056540720521230),(1389,227808473537925018619830550550),(1390,299616249518986732073845473305),(1391,532359555005559852862892752910),(1392,940939013525358918276846411805),(1393,1080993118353596618),(1394,8966198612941531087050),(1395,1080993118353457354),(1396,12618009843415447429145),(1397,27506272508047443628711942),(1398,198467486580808),(1399,534850550051423518200377278608),(1400,4169455099202062680104),(1401,3763487111394866839558),(1402,118207567044691),(1403,1558295504352436253),(1404,3039579),(1405,990895282853224588),(1406,118211594076231),(1407,4206245004558790656072),(1408,931039717331005828323848421448),(1409,972895731106177177),(1410,981897976048525402),(1411,14020070494803673833564),(1412,118761685827735),(1413,14497276102),(1414,1085494518957662409),(1415,120960977617053),(1416,8966203116541158547657),(1417,8634112174271495790734),(1418,824258249557745814),(1419,9150679564477508780242),(1420,1094504467595583690),(1421,972895730301067417),(1422,6937420966373282454330931436748870),(1423,1378133375638200343),(1424,222108463186019),(1425,1085496717980950733),(1426,198465338834984),(1427,35062427860562944377454624),(1428,35062427860563494133268512),(1429,70124486732194071539032209),(1430,123155906789409),(1431,133603213525146),(1432,1085481321395208337),(1433,129207717552333),(1434,932346290217803935),(1435,129207784661197),(1436,123709823385689),(1437,11437373169657520111647),(1438,225331384385924658206475542551),(1439,133605831172279),(1440,127008090284233),(1441,118761684885527),(1442,9150427335406289895487),(1443,120960977158219),(1444,1094477526137757862),(1445,972878685320454280),(1446,121510733349021),(1447,614090803558139179633424580776),(1448,1085496717980852429),(1449,1121523315976560841),(1450,842274846687953050),(1451,12617998506),(1452,4280162592940142247998),(1453,102816619479190),(1454,65288746528717261354746001),(1455,968374537145278527),(1456,87971601760283),(1457,86441664356074460052430873),(1458,130306826453197),(1459,1094478076094898330),(1460,1121529911972421813),(1461,16376553698),(1462,1085463728604979342),(1463,129206509478086),(1464,932332544577454225),(1465,13893156939),(1466,1035948325248549047),(1467,1044962122311327951),(1468,932333094467485841),(1469,1058466323519676623),(1470,1040451924875927757),(1471,120960977592525),(1472,1058462474557808840),(1473,1058470170803519662),(1474,56825896815999337094086801),(1475,986399382491603098),(1476,1666395090622799925),(1477,6937391252185562137352696987500616),(1478,127007486197961),(1479,1058472920723677391),(1480,1711434386572542012),(1481,13893156879),(1482,127006881923177),(1483,842273747646120104),(1484,940870701837821535947617566792),(1485,7707612789455618561985613360996424),(1486,940870701837844062742384443481),(1487,133605160050871),(1488,1121529913046376658),(1489,1094503916765667511),(1490,133605160050847),(1491,8634116677871190270156),(1492,86441553801713007995387935),(1493,126458200178759),(1494,113812742193227),(1495,1630427871154364490),(1496,129207314800733),(1497,120960977641626),(1498,13355924648406880313355),(1499,133605428519069),(1500,127008023109787),(1501,9150666051479267909830),(1502,1544798451580682290),(1503,100067437764751),(1504,12618090910408166268950),(1505,720663362091008142),(1506,2877899249878648832006),(1507,133603280773274),(1508,100616052662426),(1509,27808651550416138681237526),(1510,73450545562828421784527052),(1511,972895731106570441),(1512,120960977658043),(1513,127008761110697),(1514,824246703410585742),(1515,1117024664621359281),(1516,4464639049123836264488),(1517,104575551798932480008347677),(1518,74962367014719950362837190),(1519,9150688574425945243852),(1520,120408805474463),(1521,1080977172481187894),(1522,851283145454321821),(1523,1013428126947156118),(1524,1080987069697146934),(1525,103916399558813),(1526,8080642292014457733263),(1527,1058448728716075162),(1528,1094503917571096746),(1529,1711427238203187229),(1530,1842004685268148230),(1531,1711418439962665013),(1532,1824007878944710662),(1533,123709890822301),(1534,1058459725644292241),(1535,102816485294234),(1536,1666447868724928562),(1537,133605831155925),(1538,1058462474557784262),(1539,1058449279075868826),(1540,1094503917571219669),(1541,1085496714558021774),(1542,120407194804366),(1543,1035927981598785678),(1544,124807925784691),(1545,1044962122311000233),(1546,1013412731167154318),(1547,113812742463647),(1548,8670987648019868508330),(1549,8670987648019868377263),(1550,7342524800849396482188),(1551,119857237205085),(1552,128108541165735),(1553,1121529913046163637),(1554,1040428282691272873),(1555,11585037213481465929757),(1556,129660651740331165289259022),(1557,1040448076048335047),(1558,986407629500252314),(1559,1896072624640639014),(1560,1080983771161567322),(1561,1121523865061097589),(1562,103915862720668),(1563,103915862761628),(1564,554650336276467643687254458504),(1565,1711431637256339501),(1566,8302021240799134081227),(1567,131956429406352),(1568,1094498968963571890),(1569,118761685926067),(1570,986406529988247702),(1571,1040432681274695830),(1572,118210050842790),(1573,1040455772025569454),(1574,1630427866859126826),(1575,1058456975590146147),(1576,1040455773166624934),(1577,65289410746611903719719060),(1578,1612398074918617126),(1579,1058472921126330575),(1580,1040449725651321031),(1581,8523413693780991590574),(1582,1666447868322136114),(1583,8855274904080005603375),(1584,129204025663563),(1585,1878064824006098994),(1586,3468267135425726201894),(1587,11437499272096421175334),(1588,977399330801049742),(1589,8855495625550381531290),(1590,1666430276538884178),(1591,8523382168583801094294),(1592,614085967264501865862002835606),(1593,121510465020054),(1594,120410684514446),(1595,127005942538415),(1596,12349530278),(1597,8486511180284925698087),(1598,16376553623),(1599,133603213393963),(1600,1414162722278776874),(1601,1711431637659377724),(1602,126458401571015),(1603,129207784546474),(1604,12483739711),(1605,13825351777),(1606,15034073201),(1607,15033311311),(1608,130304208887976),(1609,16106922063),(1610,12617969311018801094687),(1611,16107962574),(1613,1080987069696950302),(1614,842261101920100502),(1615,12986944728738331623453),(1616,1085496717980573866),(1617,1080977170870575134),(1618,113260301246479),(1619,20065632262),(1620,986391134678106271),(1621,120407261962393),(1622,128104380104841),(1623,213862662881379),(1624,842272098110234792),(1625,13825351697),(1626,1008921775722152029),(1627,15033032721),(1628,16107962512),(1629,15033565263),(1630,1974368),(1631,132499272048727),(1632,102815008735374),(1633,102815008759950),(1634,119853948723275),(1635,8855504637700055998634),(1636,6899915548466227757198),(1637,118208238706845),(1638,15034073105),(1639,15034073232),(1640,64987511270063823201181838),(1641,6715403060185838395455),(1642,1040423333815083071),(1643,10671579194),(1644,120410080772283),(1645,116011027480730),(1646,102815075917974),(1647,8080642281020750913695),(1648,100616455323807),(1649,1058448728715903022),(1650,1094503917571063974),(1651,126458199138375),(1652,1094503917638443174),(1653,13825605729),(1654,1040455223813529757),(1655,837765749569536142),(1656,74962367014719950027464904),(1657,842269349196808334),(1658,1080987068354658362),(1659,1013397337601654926),(1660,9187519004480523329721),(1661,1094501167718318230),(1662,103366643630231),(1663,16107815009),(1664,16711942350),(1665,102815075917966),(1666,6899906538516784529551),(1667,1117012564825276509),(1668,118208171557006),(1669,133605428519071),(1670,136901614297260),(1671,15100141585),(1672,7600878270131204579382),(1673,8486321992267675230262),(1674,27506272503543844001349638),(1675,16107307105),(1676,124258908258418),(1677,1058470170803527855),(1678,121510666248348),(1679,1843312),(1680,647185),(1681,819751350120341567),(1682,102816552321087),(1683,1080992564033462302),(1684,132503232192687),(1685,1085496717980590253),(1686,1053944579802652841),(1687,13577348635934797389872),(1688,65289410570967669760229521),(1689,11585037196439035723823),(1690,112162065580173),(1691,1035946675981107400),(1692,13355929156955920621615),(1693,981871586695684126),(1694,1094503917571219657),(1695,1121523315976298665),(1696,5030631863957386563715866889134251),(1697,1040455770481959054),(1698,132501755133982),(1699,8892398125847945208020),(1700,9150548930945954291766),(1701,1008889887535603799),(1702,128657693171867),(1703,1094503367748239538),(1704,1117026313418735794),(1705,1058466322848276625),(1706,120406858768467),(1707,13208386729564038815782),(1708,128106460790951),(1709,579425459663930110099156361358),(1710,1080992567254687822),(1711,14020070494802197045277),(1712,1116992770998689846),(1713,103916131229846),(1714,100616052662429),(1715,725166961718075489),(1716,725166958765154332),(1717,133602945056927),(1718,1630365194696540202),(1719,1058444880224018600),(1720,113812742463633),(1721,824246703410593945),(1722,8707921672960638042284),(1723,100616052662414),(1724,1080993118353195178),(1725,2039904),(1726,100615985512590),(1727,104580717454789894455574554),(1728,13872496542763753201720),(1729,129205234262191),(1730,13355924648408021327914),(1731,725166961717796881),(1732,113811198828615),(1733,1099011914909573335),(1734,990912328102273181),(1735,7526992243785515253896),(1736,102816283967639),(1737,102816686727334),(1738,833259400894595135),(1739,1837530776011923528),(1740,103367622207080622914215958),(1741,1080993118353236138),(1742,118209849516210),(1743,1040432681274720431),(1744,8523238036351483216022),(1745,4464630031478080127036),(1746,7969961801733878521992),(1747,8486430102296889712670),(1748,11437499272096421175318),(1749,842274846889312426),(1750,3357663246472329019406),(1751,103366643802285),(1752,8486430115490425069607),(1753,101167352160422),(1754,981870484633411611),(1755,118761685925911),(1756,711654509138894875),(1757,1094495120403939478),(1758,418880949665742854),(1759,28454928443),(1760,747786514375139103323181146126),(1761,128654740144299),(1762,1121529911972405426),(1763,136355885293753),(1764,134156727550135),(1765,1819518574713471015),(1766,8265069139324829949967),(1767,133603280773277),(1768,10603716655),(1769,131951059410991),(1770,1080992568462647392),(1771,1080965627274182828),(1772,13355951674954057474095),(1773,72541969418522507976229004),(1774,1099011913835569335),(1775,14497276083),(1776,222657614946376),(1777,846779545021571226),(1778,133605831172283),(1779,1080993118353178669),(1780,224306882388040),(1781,222109000056931),(1782,1693419988130136137),(1783,123709554950237),(1784,1085494518957334697),(1785,12550840477),(1786,10847144907794660253719),(1787,1842038771873669164),(1788,9150666051479267631279),(1789,129207314800655),(1790,133605428519099),(1791,13356375013869389955087),(1792,788217906391629969),(1793,1914089222441812010),(1794,1040456322385240206),(1795,9150427335406491336856),(1796,8670992152169519866010),(1797,134156727836850),(1798,1751932692720738310),(1799,9187573052624927580329),(1800,4169446099700865785898),(1801,1085496716705767594),(1802,1058466322848276639),(1803,123709756661965),(1804,1751930493697449994),(1805,222654258995215),(1806,73450914551753090765602990),(1807,9150679559526484951190),(1808,129206173704365),(1809,981886983817895994),(1810,8892109854235006476430),(1811,113813010768017),(1812,111829881547431942942285874),(1813,34760565381074806249078826),(1814,2312459641490674747247342876098591),(1815,27716730939),(1816,101167352111273),(1817,981838050986803232),(1818,1117012562409168989),(1819,842272098311438490),(1820,3320675157441081589766),(1821,1711431636585504828),(1822,1080992560543703119),(1823,108202661326189092844003375),(1824,65288746528713412862705809),(1825,1058448728514478119),(1826,1058458625931436205),(1827,614091710363206884592988119246),(1828,1121523314097201318),(1829,83569393999959),(1830,788225053955334286),(1831,842269349196734606),(1832,8634058125027982229646),(1833,708130115142863273691581767702),(1834,824254950418817166),(1835,1967626492090249233019706968113183),(1836,240188780735823985785763520537),(1837,12765583798203945533455),(1838,118209782366374),(1839,4169446096402129739835),(1840,8966158054153451397289),(1841,3579091738697572794394),(1842,66498483964537087903039633),(1843,720655664368648241),(1844,55617266144289887205113992),(1845,224306882388047),(1846,4243174508307478405146),(1847,75263491412736369298186390),(1848,111829881506892948957519927),(1849,720655664367935503),(1850,126455515504777),(1851,12765561280206010277919),(1852,34759827421229969580310534),(1853,86871888371745),(1854,16107962447),(1855,27808651527885493341773846),(1856,6937153602757642903437406078885910),(1857,98967926169768),(1858,108203104088588605979025455),(1859,931005871798913197877985361976),(1860,931005871798895159290219675704),(1861,1414162721943052317),(1862,83569393541151),(1863,102816619511962),(1864,9150593986187239162008),(1865,8486186877131357364311),(1866,911196413097220790224933363760),(1867,114856808354500720858873916),(1868,1089995916742942889),(1869,9150666051479267893455),(1870,1040450275608486038),(1871,36574175471425635465281592),(1872,14905478146905801613352),(1873,3874072990348069928984),(1874,127007486197846),(1875,7969961814929762943129),(1876,13577348635934730281008),(1877,1053955570086527073),(1878,4280153590688689913918),(1879,10671595673),(1880,1053944579131293735),(1881,118210050850999),(1882,133605092688055),(1883,6494033124652764766344),(1884,120411020517559),(1885,86871619936289),(1886,91281500151065700165042214),(1887,8966153550553756844182),(1888,824246153520562321),(1889,1035946124346056878),(1890,886434587192676242981432901662),(1891,1080987069697179706),(1892,123160135155913),(1893,102815008759953),(1894,116010759012502),(1895,16644964449),(1896,3800308532600788828174),(1897,284755528844466903997535723542),(1898,1040449723704950959),(1899,103366643867802),(1900,932332543637594209),(1901,8966153566498823192776),(1902,824246153319227537),(1903,6789108968389319205000),(1904,118761349890134),(1905,945838393240854617),(1906,1094425293093298205),(1907,1058448729051619482),(1908,7416311777693990502540),(1909,32039633624114613744893967),(1910,118211593576471),(1911,1008926170882457679),(1912,9150427335406357004440),(1913,9150427335406357004351),(1914,8966113035201688486074),(1915,1094503364862263450),(1916,73148646198791157179727910),(1917,86867525984283),(1918,13208891183300980121703),(1920,299615947471990261408126828616),(1921,8633859946850014077069),(1922,1094478076094898333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c61282690f41 0xcb419d83190352 0x18ac2fc881d1b9e 0x10ec5b485430272) (w 0x4e6274864b1d8e 0x37740e2862d1691 0x192c763843b0272 0x1e860e08e488273)) (q (w 0x373c19d8d3f0351 0xaf476381391846 0x144c723864b01a6 0x192c6e78ec68273) (w 0x260e1d488268f57 0x3b1c3d581331ded 0xaf472381390c96 0x4e641080d30a26))) (q (q (w 0xaf42898dcf1011 0x21a45ec88668f57 0xe140e786430c82 0x2fec0d4892d146e) (w 0x29946928a710efa 0xce419d81371576 0xab420d84e9065a 0x1eac0e6854f1396)) (q (w 0xaf406981391012 0x34c32741cf8a26 0x3b1a0e7c821039e 0x192c0e7477d8c96) (w 0x373c09b89408f57 0x1fee46b87fa9397 0x12d43fd87c310b1 0x28da3e1c8d70906)))) (q (q (q (w 0x106c0978e3d11ae 0x272c46b87c31512 0x1df43d5881d1d92 0x34c09c81cf057a) (w 0x243a097c4e90a26 0x4be09c812f0a9e 0x214441887ab1ddd 0x2a22069c12f01a6)) (q (w 0x2cba097c45308ae 0x83c2898dcf0266 0x33c2099cef501a6 0x2b8a09cc54d1c3a) (w 0x6d42ae85430776 0x1ccc41287f712b2 0x193409c850f0f1a 0x24e43f9851301a6))) (q (q (w 0x2e7a09cc1cd0266 0x4e628981391296 0x3b6c261897b1555 0xf4c2d881f3025e) (w 0x144c097851107b2 0x4cc3f98ec91dea 0x4be06981390eae 0x4bc06987571d85)) (q (w 0x34e77a81330272 0x3404069412f8c96 0x245472940d3825e 0x2c0c3da412f839a) (w 0x4e6369874c8267 0x1c9a0e7c1cd1469 0x222215ecd5f133e 0x7340ab4511839a))))) (q (q (q (q (w 0x56e0e6815a82af 0x14da236c1cd08d9 0x7340ac4513839a 0x5760e6815c82b3) (w 0x1342269c1cd09a5 0x73426744d1839a 0x11c60e68470899f 0x11ba239c1cd08e5)) (q (w 0x73426a446f839a 0xfa60e683e889ab 0x19b229bc1cd1129 0x7343c3466d839a) (w 0x1d360e68a328da7 0x2a023abc1cd14fd 0x73444b477d839a 0x1eae0e6890c8f0f))) (q (q (w 0x191a3e1c1cd1149 0x7343c64647839a 0x1fee0e68a708f1b 0x1e3a444c1cd111d) (w 0x73452d478f839a 0x22560e68a7c911f 0x2b5a44bc1cd1639 0x73457048a5839a)) (q (w 0x243e0e68e2e921b 0xd1a48ac1cd1715 0x7345ed4347839a 0xd060e68340933f) (w 0x22624e5c1cd16b1 0x7343c54899839a 0x28ce0e68da28f17 0x2d8a366c1cd0d99)))) (q (q (q (w 0x7346df4a35839a 0x29c60e68e1094b7 0x262a2cdc1cd0b35 0x734566498b839a) (w 0x1b2e0e686ca94fb 0x319253fc1cd1c55 0x73472b4a81839a 0x248e0e689229513)) (q (w 0x1dfa566c1cd1cc5 0x73472c477f839a 0x2b860e68e6c95af 0x3a7a35cc1cd0d71) (w 0x7347564b1d839a 0x22fe0e688be96b3 0x21ba5b1c1cd1d01 0x73464f486f839a))) (q (q (w 0x1e8e0e687a29717 0x29ca47fc1cd11fd 0x7342cc4a73839a 0x23e60e688f88b33) (w 0x3be2038c1cd00e1 0x7346bf4bdb839a 0x2c9e0e68b2698cb 0x29ba594c1cd1651)) (q (w 0x7347294a6f839a 0x24160e689049933 0x13520e6c1cd042d 0x30a4444421781ea) (w 0x327e38888889853 0x1f6a678c70508e1 0x1f323dcc7b90fc2 0x18440d447e18316)))))) (q (q (q (q (q (w 0x5d43cf461196d6 0x20241998d329abf 0x11ca699c8270f9a 0xd9c23949199232) (w 0x267e483899e9aff 0x368e33e894709a1 0x1b8a610cc2104a1 0x367224cc499093e)) (q (w 0x13a44e6449f8512 0x384607c81589b7f 0x38c2190c2930641 0x111436c4e1d83ca) (w 0x113622686d89c57 0x2caa717c43914a9 0x2cae0e1858705ea 0x38c6087818902c9))) (q (q (w 0x57471ec6691111 0x392609d807c9c8f 0x2252729c92d0ff5 0x28b41fa4e5783fa) (w 0x83c02782570b5a 0x39661ca8a20945b 0x21d256bcdd115ad 0x21d60a38dd104c2)) (q (w 0x92c4048119127d 0x1f3427888229ba3 0x59471881911cc7 0x319437783e89cdb) (w 0x5461ef815102aa 0x251c1f4815318c9 0x11cc38186ff0de2 0x398a0a8c3df02a2)))) (q (q (q (w 0x1f740b381910312 0xfa40178bcb02a2 0x3d41d487030de2 0x11cc37f894718ca) (w 0x165c1ef84c506ce 0x305427a87cc82a7 0x101c20180331046 0xbc00c81530f3e)) (q (w 0x251c1f483cb18ca 0x2f2c38186ff0de2 0xf7c125880908e6 0x165c1d481510fba) (w 0xd42019c367098a 0x1c3c49786f10072 0x31944a480ab0926 0x5ac67b80f50f6a))) (q (q (w 0xe63ee80a1098a 0x13e43e6818b1939 0x5443ee824b1012 0xea465b80a1098a) (w 0x54e01983670b2e 0x54c3cf81191cd9 0x5443ee824b1012 0xd9c26285970752)) (q (w 0x208a0a9c0330142 0x5a40c8818d1c96 0x13142cb81510fba 0x2b6401780330142) (w 0x133c386891708da 0x5561b383a902a6 0x33dc01c84890f69 0x1e7c1fe84071046))))) (q (q (q (q (w 0xbc48b846d02aa 0x54c2678ad90e1a 0x5443ee80330142 0xd9c1ef85970752) (w 0x35ec4164033898a 0x345201cc495091e 0x2f04410415187fe 0x11ec047832a82a7)) (q (w 0x3acc1798cb10526 0x25740df824b1012 0x23c192415591ae 0x55418282af08f6) (w 0x35414981bf0906 0x202446b895d1d66 0x92c4fa43518496 0xff4658832a87fb))) (q (q (w 0x25747598293037e 0xff6125880911ae 0x209c2a28afd0ac1 0xe8c38c8e450e5e) (w 0x20ac27886450a26 0x12c42568ddd1046 0x6ac3aa81550c5e 0x3d41a881c5104a)) (q (w 0x5bc3e6811f1042 0x202475980d50226 0x235c1fe808f0496 0x256444e415592ba) (w 0x20940d5848106c2 0x23c16e8351038a 0x6a4179882d07fa 0x257475981bf02aa)))) (q (q (q (w 0xd46125880911ae 0x20b41a880711045 0x3acc0aa81a905e6 0x6fc0e2824b1012) (w 0x36420aac8d712ba 0x5d43da43518526 0x20246c988d687fb 0x235c4ae81bf0496)) (q (w 0x47c04583bc8807 0x124e324882c8913 0x21c5158ee70a9d 0x13d65a481c50116) (w 0x1bbe1258eb31011 0x1c3630c80711979 0x124a387c24d07e9 0x257463b872f8e1a))) (q (q (w 0xcb46df489d91ae 0x2b6676b89b513eb 0x11cc2f8836d0001 0x2b6441084230a4e) (w 0x245c3ae87110ef6 0x167c3a287490e82 0x151444e88290b6e 0x32c414d8c77104a)) (q (w 0x1f741a688d703e6 0x2024413881f1056 0xd444ae84030496 0x13d405080870116) (w 0x1bbc125880912ba 0x83c1a8429b91ae 0x257412588090536 0x92c404896f11ae))))))) (q (q (q (q (q (q (w 0x2924410429b91ae 0x1dbc6f9811f0f9a 0x1ed43ee824b1012 0x235c179882d01aa) (w 0xacc532882b0536 0x20241078cb10a9e 0x7140df829b0496 0x381a201c8d712ba)) (q (w 0x35412588090c32 0xcec19044f58536 0x2b6c2478d7a8643 0x3543da881f014e) (w 0x1bbe27c87dd0536 0x108c415862d1bb9 0x47c04788210dde 0xc843e6832b01ea))) (q (q (w 0x13d441682f30352 0x6fc0aa881f0806 0x2574125880905b6 0x278a0aac29b11ae) (w 0x247450d44038c92 0xcc60d882689eb 0x92c40484c50846 0xa4c0aa4033903a)) (q (w 0x55646b824b1012 0x3654128822d0351 0x202410782cd0646 0xb3c168895d0496) (w 0x1bbe14d88d702aa 0x55412583511011 0x1dbc658474591ae 0x257412588090536)))) (q (q (q (w 0x13d23a4c155010e 0x11c227acd990bfe 0x286c1b0876b0dfa 0x31f42a785fd11c2) (w 0xb7427a882b11b2 0x1ed424a86ef0142 0x1d2417b882d01aa 0xb3c1688e5d103e)) (q (w 0xa6c46b81550e8a 0x31f4332882a8ddf 0x20844da84e91576 0x125443c832d0dde) (w 0x22c3a482f7105a 0x207c06a87b505ba 0x55416782d11cba 0x20243a288d70536))) (q (q (w 0x83c60741558496 0x20940198d5b0537 0x11940aa824b1012 0x1f82019c8211272) (w 0x11c2167c82309f2 0x144c38c86fd1b12 0x55429e8823091e 0x1224274816d0f6a)) (q (w 0x2844da832b041e 0x24e404580890232 0x20240608d25016a 0x3b4a332c1550496) (w 0x192c3e68823091e 0xcc69f81a91be6 0x5b449c882b0aa6 0x208412588091a4a))))) (q (q (q (q (w 0x208c2478b268067 0xcc2fc85fd0c96 0x2fbc4108d2502da 0x55408c832b0412) (w 0xce12588091272 0x305c40e8ac71b09 0x1bf43a0847106c2 0x17e42fe86270ed6)) (q (w 0x209c410893902aa 0x13d441546ef905a 0x20b435684950dde 0x1ed419581f30066) (w 0x46449c8bef1042 0xcb4125880902aa 0xb3e27782ce8067 0x58433280330649))) (q (q (w 0x22404580b51a4a 0x92c40481190182 0x6a2019c0a102aa 0x9b4414416199e6) (w 0x644687879e89eb 0x358c11381a88ccb 0x24dc4b08b670386 0x1d060e18b5a8ddf)) (q (w 0x4746d0876f0352 0x92c404803302aa 0x3b5c1138e8e8e8b 0x202408e87450e93) (w 0x1d223a2c1550496 0x5541258809023a 0x208c0c583428e93 0x227617b82d48fc3)))) (q (q (q (w 0x6a444e81cd0fc1 0x1d2476b82931ac6 0x202408e803302ca 0x1d163a281550496) (w 0x32dc4ac85ff0eb5 0x1194673804b0f3e 0x20ac2a2841b1276 0x24e449f83bd087a)) (q (w 0x202408e816b0e8a 0x20940aa80330496 0x100c4164749904e 0x12c3cf893b0e92) (w 0x24e45f7803302d6 0x20240aa811d0e8a 0x8d461a44038496 0x83c60385ad026e))) (q (q (w 0x2442a889b5077a 0x24fc0b284030532 0x47401987451272 0x100e125880902aa) (w 0x26d4203853d1045 0x24ec0b28bef0122 0x1d1449c804b0f3e 0x92c404811d02d6)) (q (w 0x1d2641081550066 0xcac2a9824d1579 0x1d241de8091087a 0x1d1449c893f0806) (w 0x2024410811d02d6 0xcc23281550496 0x1aec58f85ee8807 0x28ec32e898d0c02)))))) (q (q (q (q (q (w 0x20223a2c3ab0496 0x1d260aa824b19ba 0x1d223adc1c50add 0xd8c3a247e18066) (w 0x1bf43c4887f11be 0x241428987190e3a 0x1f3476984f10152 0x62441187b51a96)) (q (w 0x5540b68191031a 0x1bf63f084030846 0x1bf438ecd210f3d 0x5540198dd08dfb) (w 0x5541258cd68e8b 0x3b5c6b18e368f13 0x1e240b2818b0526 0x554019824b1012))) (q (q (w 0x1bf440e87451272 0xb540e18ef28fc3 0x4640e6829316b6 0x1d1449c87e11046) (w 0x202430c86fd103a 0x1bf601981550496 0x296405483af0211 0x13bc4138701120a)) (q (w 0x123c0918321041a 0xbcc3da819f0352 0xa4c16a889d01aa 0x5940b5816d009a) (w 0x5540a3824b1012 0x208c20184230066 0x92c40481191272 0x38c446340a982aa)))) (q (q (q (w 0x208c40e824b1012 0x38da084c1550066 0x202414982d505e6 0x42449c80330496) (w 0x552054c0a90f12 0x208c40e810993ba 0xcc0aa8789127e 0x92c4048cc10152)) (q (w 0x1bf4416803302aa 0x2a637e882d0c96 0xc861258cc11011 0x1bba1d7c1550066) (w 0xa540aa866319aa 0x92c4048939126e 0x55237ec0330ddf 0x27741d743218642))) (q (q (w 0x20ac37e81551046 0x55237ec64b0152 0x1d1601987490cca 0x83c1d7815f165d) (w 0x55412588091272 0xb5408c8b4482bf 0x20240aa8295126e 0x57c69243af8496)) (q (w 0xcc1258809075e 0x5ac084893882bf 0x1d14411803302aa 0x43c32287cc8213) (w 0x554125880901ea 0xebc692810902da 0x12340af88270752 0x1bf441687451046))))) (q (q (q (q (w 0x100c019824b1012 0x1bba084c0a91056 0x42440e8789127e 0xcc0aa80a91056) (w 0x2a60ef81a88067 0x2d9c16a8227055e 0x42614a893712c2 0x207a0afc3011a49)) (q (w 0x20240aa803310c6 0x171c63543018496 0x30c0aa43af8b5a 0x57a201c033103e) (w 0x554019881f0cca 0xc0449d824b1012 0x100c0aa878902d6 0x334c044832082bf))) (q (q (w 0x24e40af882302aa 0xc86691893882bf 0x5aa0afc30102bd 0x2d7c19043018806) (w 0x554019881f02be 0x55408c81550602 0x73a019c24b1012 0x108c26a41558846)) (q (w 0xc062a2886882bf 0xeea190c70b09a9 0x90c3f9440387a6 0x199660581a88c8b) (w 0xbf617e82fb0351 0x1bbe3da80ab0fed 0x1bf6110821d0629 0xd223a2caf909a1)))) (q (q (q (w 0x1fd2190c1050642 0x1d266e088131246 0xc523c4c42309a1 0x108c23947e19216) (w 0x17b43ae878c8feb 0x1254053846e90c7 0x235e27c8ee4918f 0xf1c1d886a70409)) (q (w 0x39dc26a821b0046 0x19ac38883170626 0x4142f887630ec2 0xc5e0ba8536840b) (w 0x39321d8c4f914f9 0x1c1423946a78416 0x57423583e88ec3 0x318c3fd47638de6))) (q (q (w 0x1b62482c42311b3 0x251c27b84f30a4e 0x1fec51b836906c6 0xd8e21183a90e4a) (w 0x1e3a48ec04502b9 0x143c7324939930a 0x257627785129277 0x9ca4b7c1e500f9)) (q (w 0x1e3a4c2c1a5034e 0x1e1c53b498d8e8e 0xecc61549dd8b6e 0x135250dc3f307ea) (w 0x76439d4a498bd2 0x24e61d489388e77 0x13524adc95b18c9 0x29de2118a598752)))))))) (q (q (q (q (q (q (q (w 0x2b1e3fe87f91006 0x1f8c3f48a770fd9 0x1acc3a447ed8fbe 0x29de1e983ec8e93) (w 0x90c12287a918bd 0x2b664d188208f53 0x1b8a56dca911049 0x201a57ec4850916)) (q (w 0x10046cb457f8afe 0x1eae2ff87aa963f 0xd9c5a2ccf11111 0x2f2e2ff878a96bf) (w 0x104e2068413125d 0xfcc1fa839513c9 0x22c2a78a2a872b 0x302e1078b49038a))) (q (q (w 0x208262fc0330ff5 0x318e41588a7914e 0x207c05082b318fa 0x441ba80eb0dda) (w 0x15042748bfb0a0e 0x6a404d893b0dea 0xfd41b0887b0746 0xb403a46ed809e)) (q (w 0x24a635c3d30022 0xae264ec0ed0552 0xcfc64e80d70112 0x25b41c08913145a) (w 0x1d402783f5077e 0x117422f81a9005a 0x174450189ed06be 0x21ec1e9839518d6)))) (q (q (q (w 0x222215cc6ed009e 0x1bb6236833f8e0a 0x24c148c2911055 0x364376841b0846) (w 0x6a4410807501c2 0x1bd440f8a6307ae 0xae42a08483095e 0xfd41b0887b0066)) (q (w 0x13e43ea42b9809e 0x168e4c685a28ddb 0x83c37a82cd01d9 0x2ebc52742cd97fa) (w 0x20ac37685f90bf6 0x1c443a3842309a6 0x207c444878f1292 0x35342a08483095e))) (q (q (w 0x234040808f059a 0x208409080870352 0xd8443d83a30066 0xb3607a804f07ea) (w 0xecc376c6f50a81 0x20fc3f144d989b2 0xcfc3eac8df08e2 0x28bc04785f91056)) (q (w 0x51407382ab056e 0x1bd440f802700ea 0xd842418539095e 0x1364019804f07ea) (w 0x2fea4a4c09b10f6 0x25242a081311dd2 0x36c26c82cd0352 0x36e027887b0572))))) (q (q (q (q (w 0x4c63fb87170fb9 0x9a4132826d01b5 0xae602688c481b7 0x34ca098c4830261) (w 0x11b420d809304ee 0x222432387050cd6 0x2d5c09084830066 0x8b406c80e1028a)) (q (w 0x376c03a8361044a 0x1fcc257881f07ea 0x15b43a4864681b3 0xbc12c80b7177e) (w 0x19ac35c886e859b 0x191c45687110ef6 0x13662a988890f0e 0xb6c0d586af0485))) (q (q (w 0xbfc26c82970d5f 0xb3407482dd03ca 0x2f5c25d848304b2 0x136601784bd0066) (w 0x154c323856f0e91 0x21416a85f9177e 0xb3426c808301c6 0x2f5c12c8afb16ae)) (q (w 0x12f425b86170066 0x44c49d40e3805e 0x8b419e8343012a 0x370c03686f501c6) (w 0x26143f980d907d6 0x279432683b507ae 0xae406d84bb0dea 0x1f4455387ca81b3)))) (q (q (q (w 0x133c42940e38f8e 0xd1c40c42cd8be2 0xb34234882111be 0x35c049827718c6) (w 0x1e343ae87050242 0xcc444871101c6 0x3b40508c6281af 0x16b45ab854301ae)) (q (w 0x1d41188225045a 0xe044898d351bb6 0x117422f896d103e 0xe8c5fd89ed06be) (w 0x15041e983bf09d2 0x375a06bc3610fe6 0x25403a80f3045e 0xfac06b8d1d0022))) (q (q (w 0x150432682b901b6 0x2dc4be40d781b2 0x8be07980eb1bae 0x8bc22f80950a2d) (w 0xf4c06b83f500da 0x36432685410c96 0x3ec26940d781b6 0x1fec4a3882101c6)) (q (w 0x20c35740d98066 0x25f43f980b7045e 0x2d2c01780d51bae 0x280c69a801100ea) (w 0x19342a0864b0a0e 0x96406b83b30dea 0x1abc4be40d581b6 0x1fc04180f11bae)))))) (q (q (q (q (q (w 0x192c12c8539045e 0x4c206bc7f30c9a 0x7742b5854d1d32 0x8c41398dd70b9a) (w 0x2f5c40f8c8507ba 0x35c2a084af0dea 0x1b403483610066 0xfcc1f6802f009a)) (q (w 0x35406d864d0c96 0x356746882280db 0x225206bca870c8d 0x242c74540db84fe) (w 0x3092071c27f146a 0x16dc526413184d6 0x47c3bc83bc845f 0x92c0528a6e859b))) (q (q (w 0xefe0c98d30868f 0x83c12981dd1171 0x30942a88c1a89b3 0x13641078269009e) (w 0x3bc03580ec8a2f 0x14e6089813c81df 0xfa2357c87902d5 0xa1c16a4749808a)) (q (w 0x246434a428785e2 0x30bc3c647d18162 0x214e2a288629033 0x20ba431cbbd08dd) (w 0x20ec41b88351c52 0x3543f2483b9062 0x259442b486f9d76 0x1e562478794915b)))) (q (q (q (w 0x245c3698d5508dd 0xd9c3fa490b8f1a 0x24661eb802c8feb 0x20ac0a9c153103d) (w 0x259601988889293 0x2592423c84710b5 0x10144b3485b99e2 0x34ec3f247d78fae)) (q (w 0x1f7439b881c92cf 0x5b4039817892fb 0x261672989cc80e7 0x144a4c6c37b103d) (w 0x10144244a2d911a 0x38f41a44847908e 0x298e2778a889093 0x1842543c2f71cc1))) (q (q (w 0x22c54a88ed113a 0xa545328a2b1462 0x2d2e0ef8b54913b 0x391a5aac3a31489) (w 0x11c246ac14711aa 0x2ef62478baf8156 0x14447e808702d1 0x1dec64187e8977f)) (q (w 0x11b25ebc7870a6e 0x12344164c2f8836 0x19242418b9f103e 0x17f4288882c98c7) (w 0x307c73d8ddd05ba 0x44c08c808f05aa 0x144614a8087023e 0xa5449380b70f69))))) (q (q (q (q (w 0x1ddc2a6889c98d7 0x2d9c113829518d6 0xdec569489d92c2 0x1924288889c95a7) (w 0x208c32481cd18c6 0x37245a582da913b 0x2584113829518fa 0x3aec5934c6396ce)) (q (w 0x37f404988210182 0x185c55d845508c2 0x318c19685fd056e 0x2b4c420851116ce) (w 0x22740648649052a 0x23c63144559046 0x11540e645119bba 0x193440e86491046))) (q (q (w 0xd44113887888ab 0x25841138b4a913b 0x25342b38e50964f 0x6a42f989b71d7e) (w 0x2c9c08f81df0566 0x18b4476835d05b6 0x318e14a82d50a22 0x19f2635c94d14d9)) (q (w 0x1f3441081590762 0x318c01782b10fba 0x46432788ed08b2 0x2aec19d80f5023e) (w 0x6a4316832d164e 0xb540ef85110566 0x31aa158c29505b6 0x159c31688ed06ba)))) (q (q (q (w 0x2d9c6d7811f1d7e 0xacc2f981a90562 0xb6c16a81df0a22 0xa5416a88d3052a) (w 0x17ce0458a2a8563 0x192c3ee80d502b5 0x19a4545835b0c2e 0xfcc01782450d62)) (q (w 0x70c3f982130b52 0x2845a48c0b0356 0x7cc06080b7018a 0xadc44e81a906a2) (w 0xac443c85f30a22 0x84c2a68ab28d63 0xac0b68bd69567 0x3324107804f005e))) (q (q (w 0xd6c1ae8ab31052 0xb443168abb0c2e 0x17f415b8e370d62 0x21c060807f113a) (w 0x17cc062851106a2 0xac40508879065a 0x115414a8033103a 0x20ac71488208057)) (q (w 0xa564138825103e 0x209c41288531055 0xd46246888a8563 0x30ba22ac48d0a25) (w 0x1a140ae451186ce 0x5c43cf45f38e0e 0x3520b8c7cd0fba 0x83465040d58192))))))) (q (q (q (q (q (q (w 0x1ac61788a2e8c5b 0x3b02429c34f1931 0x9c4595489d821a 0x22ee1a588ba945f) (w 0x384249dc1971275 0x6640364ab38496 0xd3e1a788be80db 0x29ba45fc03317b5)) (q (w 0x1446ad4a6f8496 0x2a261258a88964f 0x4ba595c0331d79 0x51c56b412f869a) (w 0x1f5623287d4869b 0x1a02158c0330561 0x92c54f46818496 0x1c630c80708497))) (q (q (w 0xd321a5c34b1da1 0xcc504417782ee 0xebe10783ae869b 0x36235cc6190d71) (w 0x41412540d9828e 0x101420b80488497 0x282611a85ce8093 0x35fa4bcc11112f1)) (q (w 0x46c6dd4a9f8162 0x2d9e017894e95af 0x98a5ebc3311875 0x1f82131c6910d6a) (w 0x1f0a35acab301f2 0x1c2c0ac47e18bfa 0x174455a470b89a2 0x5b40a0816e97b7)))) (q (q (q (w 0x1eec05287fc9817 0x8ce1198140985f 0x309261dc2e70f85 0x2962631cc1303d2) (w 0xa642fd4a59820a 0x7745494c6b8876 0x21646ea89389527 0x1e4a641c84b1066)) (q (w 0x24044444793853a 0x326605c8ede990b 0x202264ec8851b49 0x208440e879f0256) (w 0x1f92095c0330fba 0x2e40494ca19b9a 0x3356277883099a7 0x11b266bc2991c15))) (q (q (w 0xf143754cdd86ce 0x33c605b8c468dd7 0x1ed43ee886f068d 0x21ec086819e868f) (w 0x1582687cbbf127e 0x6d42a1878d0e66 0x343c3f98b831a43 0xd1c061848106c2)) (q (w 0xd2a1a3c8090066 0x32442d94d0f805e 0xba41754c918b56 0x16aa174c49b0946) (w 0x157a175c5410806 0xbc2ec83ef06c2 0xfbe1a588bb036a 0x23f2201c1cd1045))))) (q (q (q (q (w 0x242a1e4c11b0792 0x207c1e48823091e 0x283c050816d0f6a 0x46c49f88fd181a) (w 0x31d21e4c0510066 0x35921e4c3c900a2 0x5fc3e6817902da 0x1f9a0bfc8230f3e)) (q (w 0x1efa24dc8010162 0x337423788010156 0x17663d788228947 0x126a3d7c4371415) (w 0x11bc2368c951a22 0x299a505c46d1b4e 0x39ac2894d11830e 0x34961b0846c9a47))) (q (q (w 0x353a29cc0950a71 0x2b4e14b843b15a6 0x15fa15ec27f0579 0x327c292457f9a92) (w 0x1e3c37883e89a63 0x3ec6dc87ca9a6b 0x55a3e5cdb5101e 0xe0c1d04d3b9b46)) (q (w 0x256e64f895a8707 0x1dfa3b1c6690ec5 0xf2c2674c9f83fa 0x20a458e88249a97) (w 0xd845ee8baa9a9b 0x1fbc6d38ec497bb 0x16344414d4f8fd6 0x156a2c6c3611756)))) (q (q (q (w 0x27bc069400d801a 0x7ec01f834a9aab 0xf141e6859c807f 0x76c0e9855c879b) (w 0x35fe32681789ab7 0x362614b8087124d 0x11ea6c8c54d0e35 0x310a6c9c42d0952)) (q (w 0x10b62168a311806 0x204e40a85451025 0x303a621cd131005 0x7f445d4d1380a2) (w 0x2dec72c835e9b2b 0xbc721880896f7 0x23cc52582c91b2f 0x191c01986850d8a))) (q (q (w 0x14bc06a86ad0066 0x36863da87f7014a 0x36a400280191c71 0x1b1447981570592) (w 0x2e2c31387750d0a 0x35425080330bfe 0x365a6d1c0a50a5e 0x1b1447982c91b52)) (q (w 0x365e05280330d0a 0x36846cb87231b45 0x1ed435687f7105a 0x368601986469b2f) (w 0x1401d83910899 0x23cc06880cf0592 0x368434286730d8a 0x128401985130796)))))) (q (q (q (q (q (w 0x3214052852f01aa 0x1ed40198d970fe6 0x33e35687f7105a 0x3a741bd8b6f1109) (w 0x51c5fe817881a3 0x5b41a588fb0fe6 0x207429780331c66 0x1f345968a728723)) (q (w 0x226c5f6850b0236 0x14bc23280330722 0x7cc23a802f103a 0x16c41f683f30fee) (w 0x12d42e283b5039a 0x3444128483110a 0x2d453040d1903a 0x209c1d48a7e8723))) (q (q (w 0x1fcc49f8c1b103a 0x131441280330696 0xd843bc8480889b 0x1fcc0da85970682) (w 0x16ca23ac7f70066 0x24424089e107d6 0x5ac23a88270656 0x11d62f18551104a)) (q (w 0xd842e2c6f307d1 0x128424946739112 0x307c20286d31052 0x63471888230f6a) (w 0xcc40e80570322 0x23ee0b2816d02d6 0x11d447d8cdb14a9 0x14fc65b4475898a)))) (q (q (q (w 0x1e7c40e832b1bbe 0x59423a893f0096 0x19cc2b7447582d6 0x209c2a983a9089a) (w 0x24fc126820f103a 0x7cc01785e30066 0x154c2d488aa889b 0xd2c41288fb18b6)) (q (w 0x11d40f9844d0fe6 0xbc26285e30fee 0x8345a5444d82d6 0x39467c875488eb) (w 0x154c10988fb156e 0x312412684db08ea 0x178c22681651d66 0x2d6a072c16b098a))) (q (q (w 0x11d419544db818e 0x11d626d8eb30526 0x208466f82930eed 0x20ac23a8e8f01ca) (w 0x2712072c0c70212 0x11d640e843d0236 0x34d226dc0c31b75 0x34d229fc03319ce)) (q (w 0x2cfc0e3835f0b1a 0x14fc2a68abd13aa 0x289c27383a309b6 0xcc025811b087a) (w 0x11d438e83df005e 0x136e352820688eb 0x25922c6c64d1ba5 0x1c760ac86738cd2))))) (q (q (q (q (w 0x23ee32386851565 0x6a2559c033067d 0xa645f74c4985e2 0x2074017853e990b) (w 0x336e27383a3138a 0x1554232843d022a 0x339e0088a0299bf 0x1554232843d19b5)) (q (w 0x34d601988fa99b7 0x339c0754d979012 0x5bc4ff86f50a82 0x1546cb816d165a) (w 0x339e3e687dd005e 0x27fc37a8c531405 0x5b4596816f1442 0x339c47d8c539136))) (q (q (w 0x47c04080871012 0x337c3e68cdb087a 0x11d43ee8033005e 0x2c40d580d691f7) (w 0x17ec3fb8abd04ee 0x10f46c88b3f138a 0x119447d88250a9a 0x35e23a87dd0066)) (q (w 0x31040448d911b75 0x17ee06b881f0a9a 0x21bc47dc50702dd 0x138405080b90a6e) (w 0x1f74019802f1b76 0x35c40f843708ea 0x208c1998b2899b7 0x226c62989ff09d2)))) (q (q (q (w 0x27842fe848316f6 0x21c40485f90a2a 0x1f3408f808d0102 0x10dc23a8cdb022a) (w 0x35e2fd80d7103e 0x32143f98c7f0695 0x11d606287f7005e 0x11d4404810511a9)) (q (w 0x30c06287dd0fee 0x35c410802f0142 0x25744114475904a 0x226e241864d0bf7) (w 0x414019802f1c8d 0x2ca640480d71042 0x17e4261862f1d69 0x20a2261c43b052e))) (q (q (w 0x28f4326882d1132 0x17e423085fd0986 0x2943fb82970126 0x209401987b51652) (w 0x12041ba847b0906 0x118621d847513c2 0x1e3c160873512bd 0x1fdc4148d4d11aa)) (q (w 0x20b441181cd01a2 0x41423084b5095e 0x20944108033005e 0x12041b0847b0906) (w 0x10ec23a89e107be 0x263a068c0d71012 0x7343c787f70e6a 0x1fda230c8250066))))))))) (q (q (q (q (q (q (q (q (w 0x12d425383470986 0x2094410882308c2 0x150c4f983478876 0x1f7402887f31706) (w 0xd8423d80d701a2 0x278424083eb06ea 0x1fca068c43b08ea 0x321463587f71a42)) (q (w 0xd841ef80d10056 0x10ec23a848113c2 0x20a2068c8250066 0x19ec20b87191136) (w 0xcc411817902b2 0x20a2230c79f0fba 0x28f4416864d113e 0x13c241836108c2))) (q (q (w 0x12042a185fd00a2 0x3d42fc8cfb08f6 0x23404780870e36 0x35c410802f01a2) (w 0x5cc7194461904a 0x1fcc3268823068e 0x120c38d85430066 0x12041ba847b06c2)) (q (w 0x29d21a3c08f010e 0x12b425a882310de 0xd1c414889f105a 0x17f4241836107d6) (w 0x17e423d84810a86 0x23404780870e36 0x118406b882101a2 0x3a12068c8250066)))) (q (q (q (w 0x7bc65643478ae6 0x118404a80ea88c3 0x29b458b88830116 0x1e7c204881d06ee) (w 0x16a459744618dea 0x202407a841b055a 0xe8c55384d3099e 0x2b8a23ac8890e22)) (q (w 0x13a423a83ed1dfa 0x11d63c78735105a 0x209c5b585fd16b1 0x13a440e84750a9e) (w 0x1ed42308409104a 0x5b43cf8bfb02ea 0x143c32688290066 0x5e428388210a1a))) (q (q (w 0x12ec2a0446182e2 0x15a43188bba88eb 0x302469e835e894f 0x10cc5a68b0e8987) (w 0x1234550882c8c5f 0x3d413b8e569137 0xff61fe8536913f 0xb6416d81ed172d)) (q (w 0x2b8e1da8b829543 0x39a2594c70508dd 0x22c0844b8385e2 0x3a3a515ca2b011e) (w 0x1d042a84b97823e 0x22c04389c48e83 0x109e22284269813 0x20842ff8423111d))))) (q (q (q (q (w 0x1504274882d1056 0x207c3aa81990dea 0x73a029c64b00a6 0x23c0488e370f96) (w 0xbc420d84e90066 0x280c410847b1d4e 0x5bc2578541017e 0x2dd2447cb2d02da)) (q (w 0x223c1ba8d1d06f2 0x2fc5f384af0a82 0x2fe0b78b2d02da 0x1640e285910705) (w 0xe84227878c8707 0x20ac2ff838307d6 0xb6c2738d8f0bf2 0x20416e88ed010a))) (q (q (w 0x3c44168d1d0106 0x192c5ae854101d6 0xd6c32684bb0022 0x2cb40b6803306b2) (w 0xe0e05f817102de 0x25342b4854300a5 0xa4c06c40538cc6 0x29b422f80ed00a6)) (q (w 0x27b41e9804f06be 0x13a41f683f50746 0x19342ca85411406 0x2d7435881a90706) (w 0x5b4325816f02e2 0x1d12029c0bf165a 0x9dc14986530f96 0x24c07a815481b3)))) (q (q (q (w 0x20ac21180d90743 0xcc229845f116a 0x192c41684e9103e 0x2cb42a08a031042) (w 0xe0c029838102da 0x37c1d0444f817e 0x10fc21180d905aa 0x2fc40f80331056)) (q (w 0x37e41084e902de 0x37c14b88b316d5 0xd7c30b83db00fa 0x20b40298381089e) (w 0x15043258a030d62 0x1b41c180bf02da 0x14e0b78b2d02e2 0xf6c03e80e705a9))) (q (q (w 0x5b414b80530dea 0x2cb40b8806d016e 0x25c409040df82de 0x38407380d90126) (w 0x20b4410807d0846 0x12f450183db087e 0x14c1c186f5096e 0x2dc05f881f02da)) (q (w 0x5c40b78b2d00da 0x36606f882b09d2 0xb744c98c6d05a9 0x108c46f87730dfe) (w 0x207c4158b7f1042 0xa5c4598e1e81bf 0x2dc1b0838101be 0x285c0e440df82de)))))) (q (q (q (q (q (w 0x3c07385951162 0x2dbc1eb804f00fa 0x20b406f83ed07ea 0x120c37a84bd0c9a) (w 0x1b4029838301b2 0x2fc0b7816d016e 0x2e7a029c171165a 0x301a05fceb50c66)) (q (w 0x1aaa06ccbef186a 0xbc3e840df834a 0x275415640e186c2 0x2cb2090c71b087a) (w 0xe5a0e4c16d02ca 0x1e3a1c0c56b03da 0x7bc2ca43838066 0x1dbc07641ef873e))) (q (q (w 0xe7e04780851c6e 0xe7c04980971c6d 0xe7e4c683f4812f 0x37aa1d0ccc70b59) (w 0x7f447188bb1c36 0x386c1a5854887af 0x97c32c81a10d2e 0x7f46ec83d704ba)) (q (w 0xf6e315891287af 0x292a227c64b187d 0x1444a74453814a 0x624061816888bf) (w 0x151c4e544bd8096 0x197451d872b0c0a 0x215a2c8c3ab0752 0x71455e46339d26)))) (q (q (q (w 0x1bfe0c58d648d57 0x1d1642c8d311065 0x1f2e10783a11b05 0x214a447c48d1715) (w 0x123423848b3814a 0xe8c52b48b586ce 0x23b617382c89177 0xb524c6c495175d)) (q (w 0xaa449349ed85f2 0x2d760e28070942f 0x2dd612a8d5907e9 0x7760f481dd0ad9) (w 0x3925c5c22d1b55 0x2e2c19140e58232 0xa4c0e282511b3e 0x108c1904b8b841e))) (q (q (w 0x5d4604882b1042 0xe8c3cf80551286 0xbc71082650462 0x4142f942318fba) (w 0x17ce01988211292 0x1bc09e816f0a6d 0x17cc4e2805500d2 0xb4c41685f9092a)) (q (w 0x8c40d482f30566 0x1fc3ee881f0f6a 0x30404580c5016e 0x9443a1802f010e) (w 0x20240e2803312ae 0x249c0508d9f1716 0x27147048abc80d3 0x21c04581c51cba))))) (q (q (q (q (w 0x207a037c92700d2 0x25342f942318072 0x2e2c404806f0462 0x22c0e28e5d0142) (w 0x2dc3da80c10fba 0x292a118c02f124e 0x2b7434284e91816 0x20844a481050e0e)) (q (w 0x207c3da84950fba 0x20b4489806f1056 0x6a417982b305a6 0x1fc118825503ca) (w 0x3040458087016e 0x714034820b1cba 0x249c0508b8b1012 0x5d40ad40699b3e))) (q (q (w 0x8c601988fe80df 0x246c27288fb01a9 0x148c01783611042 0x150c2d4825512aa) (w 0x2a5c54981ed0e86 0x2440448c79060a 0x7140198289011a 0x324415806904ee)) (q (w 0x186440f80a7028e 0x1e7c2f089e289cb 0x20742d282550096 0x2a5c54981ed0e86) (w 0xaa40468305127e 0x13943ee808918f2 0x32403481c50c32 0x1f7405385f289cb)))) (q (q (q (w 0x102440e8051138a 0x34a413288290f3e 0x82c6778251005e 0x24463c82f70352) (w 0x20240e28289011a 0x20b45c5881f00d2 0x139640f803909ca 0x1f7441084230409)) (q (w 0x102440e8051138a 0x255c13285430f3e 0x6a417c88290702 0x24463c8d291d06) (w 0x165c0e28289011a 0x20ac03482771012 0x207c3f98b8b1c3a 0x8163f984e50f6a))) (q (q (w 0x94415482f51add 0x13943da820518ee 0x8163f98069038a 0x6a2272c29700d1) (w 0x148e03482898512 0x2240488a551965 0x99c13288290f3e 0x148e70e80690a46)) (q (w 0x22546d689930999 0x31bc1b088210ff6 0x7b440e854312aa 0x6a452a808d152e) (w 0x7cc105802f1d9a 0x94412a80890552 0x20ac102852318ee 0x2024034827709ca))))))) (q (q (q (q (q (q (w 0x1fcc0e280331716 0x139c3b9882080d3 0xfac40f88231136 0x1d6c1b08c510c9a) (w 0x7141c0882d05ba 0x120c6ef41ed98ee 0xc140f68abd11fe 0x20ac0e28033105a)) (q (w 0x1a42a988f70ae2 0x1fcc63b82a905ba 0x33120f6c091011a 0x207455e83e91d72) (w 0xd840348827038a 0x1ba102c7f30eb6 0x1e7c3ee881f014e 0x814027805118a2))) (q (q (w 0x191c3c786850de2 0x7b417c86350f6a 0xbc47b81c50066 0x1fcc63b80690aa6) (w 0x1a42a98bd30112 0x1fcc03481c51332 0xc7c67e8aa080df 0x71403782090632)) (q (w 0x1fcc034855311ee 0x32c4169887880df 0x85405b875483db 0x14dc0278d5e840b) (w 0x39743ee8abd05a7 0x3a0c12a80c1005e 0xcc17c82f30f6a 0x2a5c49380a1038a)))) (q (q (q (w 0x1a42a9806f1b3e 0x2a5c0f682050fe6 0x71403789271b3e 0x1be3f980690aa6) (w 0x2af43da82d30fb9 0xcc06280b70182 0x154c050802f038a 0x1fcc037895700d2)) (q (w 0x207c053831683db 0x20740288c510fba 0x1e7c17c87b50812 0x34a413288290702) (w 0x311c49382a90352 0x944631802f03da 0xcc2a9806f12ae 0x1be03487f3038a))) (q (q (w 0x249c05080b707f9 0x1443ee806f052e 0x11c20f6c0330fe6 0x35ac02a42d39266) (w 0x7b43f981c500de 0x2246cf41ed8f3e 0x89413a8a9303ca 0x7140f6825512ae)) (q (w 0x106c44343178fe6 0x39746ee87dd103e 0x20b43da89990182 0x192415982f1124e) (w 0x31dc13581a90516 0x255c12a8225062e 0x1fcc0e2803303da 0x7b63cf806f00d2))))) (q (q (q (q (w 0x24dc66480870edd 0x89601789991692 0x89218bc1e51891 0x7140f6806f00d2) (w 0xa2c76a41ed8fe6 0x99413481a900de 0xb4a112c1ed0fe6 0x125444488ff0e0a)) (q (w 0x1ed44168225103e 0x28416e831705e6 0x6a414589271b3e 0x1fcc019826504d2) (w 0x812112c1ed00de 0x4f40b742059de2 0x1d2c342815b02da 0x192441485b70b3e))) (q (q (w 0x81468682270452 0x7cc63b88270066 0x36246b587dd005e 0x1fc05b80a100d2) (w 0x397455e8543124e 0x13c128806f052e 0x7b411281c504aa 0x12543f041ed8fe6)) (q (w 0xbdc696882d1bba 0x2dc40f87b503da 0xa5c4938e5d0116 0x1a40378c7705ba) (w 0x1a601987f3038a 0x216a0f6c10502b9 0x3fc3e64205892a 0x8a66e988e2844b)))) (q (q (q (w 0x7cc27189f5064d 0x16dc522859f0746 0x49c0928b9085a7 0xc5e0198898824f) (w 0xc6641584370a59 0x27721fec3331465 0x15144dd44e58bfe 0x14b619986cc8a47)) (q (w 0x28cc57084c911b1 0x20aa264c5ff04fe 0x14cc26945a599ca 0x13ac276892e8be7) (w 0xfd40138c1c89d7 0x18d60fe86ca89db 0x1d1c13f827907ad 0x191c3c786350d66))) (q (q (w 0x1424258887084f3 0x310441543d78a16 0x36c56888d88c8f 0x130c3d746cb84fe) (w 0x1dce3cb882a8e97 0x108c3dd849510a9 0x1ed23cbc47108e6 0x163c2f047e1814a)) (q (w 0x221e3c0831090f3 0x106c2a185e91a31 0x226e20d8b288bd3 0x24920f6c04503d9) (w 0xe1c36f445988b2 0x23ee025816a91ef 0x83c5ff84d902c1 0x23fe597882a82c3)))))) (q (q (q (q (q (w 0x2f1a48dccfb1055 0x1c6c2fb8a31124a 0x139441449338532 0x2e428a44e5904e) (w 0x12bc46b88211293 0x25563e68b2d02de 0x209c2d884d70bf1 0x19044e685b50bfa)) (q (w 0x255e19984e917e6 0x27fc2fe89dd104d 0x327c41349cd8bf2 0x2eac5ee806913c7) (w 0x11b464a87f700a6 0x12ec37a89cd0836 0x245c4aa881f0906 0x1b3413b80330f1a))) (q (q (w 0x5bc19987dd01f2 0x255659688290f9a 0x5b44aa89570a81 0x9dc01987870ef6) (w 0xccc3bf81f30d9a 0x20a43e687dd01f2 0x1b36596864b165a 0x1f3436688d71041)) (q (w 0x2cb2366cb2d0c9a 0x13a437649558c9a 0x20b42728b911666 0x251c48688210c96) (w 0x1e1c3fd877b1212 0x5b4019882b12aa 0x1f34596816f0666 0x192c59646cd8d9a)))) (q (q (q (w 0x255e1f184d292ab 0xe1c003801d0db9 0x1fdc058871711aa 0x273620d85fd1bba) (w 0x27343c5857d0c45 0x134c3c6887f083a 0x11ea4e6c7fb128e 0x292e25789f58172)) (q (w 0x20240b789cd103e 0x106c09283350d9a 0xcc3fd894715ee 0x134c1e28b2d0f9a) (w 0x49401987fb128e 0xa642fc43c58f9a 0x207a4e6c5fd0836 0x150464a8503179a))) (q (q (w 0xfec40e802b0fee 0x1e2c4e683c302da 0x245c1e185bd0dea 0x47c0844a938f1a) (w 0x11bc64a80a10fee 0x15f42208b16952f 0x2d643c58623104e 0x20b454b841b139a)) (q (w 0xcd43c6891710fe 0x68447b87168afb 0x18e469781d705da 0x18e644c8b1d0c12) (w 0x32431c857d1049 0xcd43c38753105a 0x12bc4a44337866e 0x20845498337103e))))) (q (q (q (q (w 0x20b40b78033078a 0x1b344048b2d12aa 0x1fda19bc7cd1052 0x17dc53282771562) (w 0x167c2fe861f0a86 0x1e3436085b716b2 0x1fda1e2c78f0e8e 0x6ac05080b1126e)) (q (w 0x268c6528b2b02ba 0x209c06b820f0fe6 0x1e3c33381f3078a 0x15f601988890cd2) (w 0x187c39482e515e1 0x9dc3fb8ab10c42 0x15f430fc323117a 0x252440f8491090e))) (q (q (w 0x1b04366880902de 0x1e1c3bd87530f1a 0x187a2bec4830066 0xfcc652461f8922) (w 0xf14413820f0fe6 0x574017861f03e6 0x1d4c3c686c108d2 0x222433487870ef6)) (q (w 0x207a1e2c4430066 0x106c1d183c513ea 0x15f44108af709a6 0xcd409283370906) (w 0x2554416816f065a 0x1fec4a386cd1012 0x49601987cd1052 0xcde07d829914f9)))) (q (q (q (w 0x17f419b8cd71041 0x1b3440481250c82 0x1f343c3877b0ff6 0x37f441041258066) (w 0x202409284e909f2 0x19343ee87cd0d9a 0x11438e4125965a 0xf163668808866f)) (q (w 0x1fe440580e30f9d 0x272a071c7df0f6e 0x1e2a2bec4230bfe 0x135230fc4f70b7a) (w 0x20a2310c1030756 0x184c489463995b6 0x99c1a24613962e 0x1b363888956868b))) (q (q (w 0x20aa38ec9431055 0xa2c4154437886e 0x17de2fb882a8517 0x20aa2fac5f51055) (w 0x153441545f98bf2 0x18562f186148a9b 0x154a14cc2991055 0x10c441545538bc6)) (q (w 0x10d621a882a8863 0x20aa21fc5e3087d 0x10ec415443d887a 0x183e307882a8877) (w 0x20aa14bc2971055 0x27bc41547299192 0x15462f185508f9f 0x20aa405c9d51055)))))))) (q (q (q (q (q (q (q (w 0x24dc41542ad855a 0x226658b882a90ff 0x20aa464cb111055 0x2b3c41548839106) (w 0x244e518882a91ef 0x20aa49bcb191055 0x2e7c415494396d6 0x255e601882a9293)) (q (w 0x20aa4e6cbb71055 0x308c41549d595ca 0x28c65e3882a93df 0x20aa398c7311055) (w 0x362c4154a659aa2 0x22f645e882a9527 0x20aa54bcb491055 0x2da441549219242))) (q (q (w 0x145628a882a9543 0x20aa567cdbb1055 0x2e8c41548d391a6 0x2b766f2882a95b7) (w 0x20aa572cc7d1055 0x2fc44154a7d94fa 0x2c4670f882a95e3 0x20aa58bcdfd1055)) (q (w 0x383c41548b19162 0x1ae62f186b89633 0x22fa435c86b1055 0x2cfc41548bf8bc6) (w 0x1c6e38d882a9657 0x20aa069c0d31055 0x22bc4154b2f9b9e 0x2cfe782882a915f)))) (q (q (q (w 0x20aa147c28f1055 0x2e94415487190e2 0x235e46b882a9693 0x20aa5b4cef71055) (w 0x25844154b6b9a16 0x2e2e6e2882a92c3 0x145a308c6111055 0x253441545178bc6)) (q (w 0x2e7e674882a929b 0x20aa3f6c5e30fd9 0x2a1c415402b8056 0xa562f18294950f) (w 0xac241dc5e31075 0xec441542b18bc6 0x426084882a8763 0x20aa56bcad71055))) (q (q (w 0x178c4ad4ba19742 0x1ebe3d7882a92b7 0x20aa5d1cd551055 0x31ac4154ad395a6) (w 0x2ebe6c8882a974b 0x20aa261c4c31055 0x35c4154ad595aa 0x1d062f1874081af)) (q (w 0x20aa5dbcc851055 0x364c415442d885a 0x2fe05f882a978f 0x20aa230c4611055) (w 0x4844154a2b9456 0xf6e1ed882a8243 0x20aa5e6cd6b1055 0x178c03740d181a2))))) (q (q (q (q (w 0xf5e1eb882a80df 0x20aa2f1c74b1055 0x494415474b9266 0x184e309882a824b) (w 0x2072322c8730c89 0x20ae412882105ae 0x21ce01984f91a61 0x289c4f88c730a31)) (q (w 0x30fa499cbd1026e 0x30444f982511a52 0x24cc60d848108f6 0x5ac0258941127e) (w 0x2ffc195809116ae 0x24ce41380c30232 0x24c15a81350685 0x24cc107882693e3))) (q (q (w 0x10ec10489f09267 0x24cc47f82991462 0x24ce08c80c31282 0x116c09a82b5013d) (w 0x27e23d809301ba 0xc9206ec44d1041 0x192461f4135813e 0x10e406e843a889b)) (q (w 0x116e08c80c30576 0x37608c82bb01b9 0xef406e82990269 0x24fc499859708b6) (w 0x37608c80c31282 0xa64518843b013d 0x1fda04fc0c31282 0x374061816b1a0a)))) (q (q (q (w 0x166c18a40dd8232 0x4d607f84f90666 0x332c25e818b1975 0x1e1c3bd81350f9a) (w 0x1fec48488890e22 0x208a22dc0dd1012 0xe8c20384df0a76 0x11ec3cf836107d2)) (q (w 0x10e447d802f0902 0x208408d8945141e 0x207444486f308b6 0x322441380c308be) (w 0x10e4637445b81ba 0x27cc65b44bd8236 0x12c3cf845f103a 0x1c9a29dc47b02d6))) (q (q (w 0x361c3e6459b933e 0x106c21d827f0b36 0x12c167879f0a76 0x374404816b02ca) (w 0x17ea167c45f103a 0x1b3c4168901147a 0x11ec39382bd0906 0x2ebc04787cd04fe)) (q (w 0x12f441082cf021a 0x116c06180dd1012 0x116e48687cc859f 0x14ee3c785451c05) (w 0x17ee0198835106e 0x1b3e425848d10a9 0x1e3e40189390ff1 0x1fee0508927107d)))))) (q (q (q (q (q (w 0x355a361c6c302b9 0x9fc15849338ae6 0x3a143fb499f8fee 0x395a4f8c825104e) (w 0xd647484a0f84fe 0x2f7627f83fc947b 0x2f025f8c18f0d59 0xabc17f433f867e)) (q (w 0x2fec01386ec85ff 0x9dc2fc4bc18022 0x17d620d85f49807 0x302e0508e9d0f71) (w 0x2752611c507168d 0xedc6c64c418746 0x314e2a687ca9893 0xfcc5ba83d50bc1))) (q (q (w 0xd449143d5809e 0x68c1048ac096eb 0x89611288209583 0x3fe3ec80ff10a9) (w 0xb1e1638df50589 0x238a3ecc26f1d6d 0x5f44114c6b80c2 0x224567417d8f6a)) (q (w 0x55a639c6470e36 0x17f460141578066 0x31de39e8b009807 0xd961c783650ab5) (w 0x13ac35484231229 0x10fe228843e922b 0x1b4a228c0331905 0xb9c3a64847908e)))) (q (q (q (w 0x31f6055833f10aa 0x17fc3a682bf11b1 0x1eec3e28423067e 0x22e42a947b18f62) (w 0x1e563ca87a48f8b 0x1e964b988471905 0x1aba423ce3510b9 0x31fe08c8b57049a)) (q (w 0xe8c1e48973114d 0x9d40c88b71140e 0x2efc0b580a10bbe 0x15bc0f483610232) (w 0x154c02882550ad6 0xb41238c3884eb 0x32a45208a1d026e 0x291c5df88dd144e))) (q (q (w 0x5ac04581c11986 0x22222efc0510232 0x208421187618ec2 0x5ac05080890bbe) (w 0xd8401980510232 0x2ffa13acc1704ea 0x13642efc1a90232 0x14413a88a7841e)) (q (w 0x154c55e4051903e 0x185431b4275841e 0x266c1be864f06b6 0x5940f481dd0316) (w 0x36404481a91a52 0x4646d58bef17fe 0x9440288abd0aa6 0x28ca0eec05104ea))))) (q (q (q (q (w 0x7a641087cd09f2 0x7740e0824d0bbd 0x208463a899c83bb 0x1f3451984e909f2) (w 0xcc1968339105a 0x154c6f88cb884eb 0x30540c481a909b2 0x4640b382750686)) (q (w 0x177e272882c84eb 0x170a30acded1601 0x22e209cc5470272 0x1d645a245c398fe) (w 0x207c66188411337 0x26762e185530066 0x9dc52087590f2d 0x1ab44cd8d490eae))) (q (q (w 0x266e40f878d122e 0x26744cd818f1a05 0x266e2e185530066 0x5ac07a811d12b5) (w 0x256c050899a92b7 0x31fc2e18033103e 0x256e6a181a88b87 0x77402882750b85)) (q (w 0x154c0288abc84eb 0x30fc0c687a48b87 0x31fc0f9864b0672 0x5b4019811917fe) (w 0x22c0b383bd0c92 0x6a42e18cc10232 0x229c02885531a7e 0x1aaa2e1c1dd04ea)))) (q (q (q (w 0x7742e181c50f8a 0x1e22028c7f300a2 0x18ec46c41dd89f2 0x9fc2118ae102aa) (w 0x18ee2db853a8b87 0x1502355c4af1605 0x9845ba47a58a0e 0xcc5c9853684c3)) (q (w 0x229e01987608f8b 0x276c404499b8836 0x276e20b8c7a933b 0x8163da82051059) (w 0x2f3a3d3c9db0f4d 0x31f43fb49db8116 0x27423d8c0330f62 0x2ac4764a41876e))) (q (q (w 0x291e2a18a7091db 0x2d162cf85430bed 0x1d842218acb0851 0x64021836716be) (w 0x11c2214c537114a 0x134c68a83e10166 0x1c1429983ff039e 0x2ada565c8890e22)) (q (w 0x2aec2fc4b758962 0x2d3408a81409577 0x15345a884c2979f 0xd7c22e85e29873) (w 0x15344648b231526 0x178e2a6812c88bb 0x2532464c4ad156d 0x2a4e49f808b0112))))))) (q (q (q (w 0x952495c92b08a9 0x15346fc4c7b84d6 0x320e0c48e0098ff 0x16b2642cb8d170d) (w 0x250c1dd8bdf0e1e 0x16541ac835b13aa 0x220c0f1864d0c96 0x78e2a68c4b0b4a)) (q (w 0x84414b81a714c9 0x78c0e2854d1456 0x244a2cac64b0b4a 0x2f7c4a1470f852e) (w 0x165438e8c871a8e 0x220c0f1870f0c96 0xddc1dd41e38a9a 0x15346438af106be))) (w 0x59583c6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2140065535520910950406),(6,7261360160768925175141195976376392),(11,436881602803654685),(13,6125441223305713281891541409120262),(21,102816619053134),(25,63),(27,86441110967250403264249873),(28,5973401625),(31,3800385095994014294027),(36,81606662225022581280423942),(40,69823362131476081516896302),(41,7637776292119451017247),(52,15503646766),(54,1013423727491358865),(55,127005874872366),(56,126456119107681),(57,67706339863979995392180257),(59,7637744776267170939016),(75,534846620821112814623561818262),(76,7859258829188887683222),(79,968376734893424754),(84,101716906573991),(95,136903627563122),(103,74962071605560355104497695),(104,71032878373021100350234738),(105,995415378846400626),(106,123147517157401),(107,129207314276466),(108,8670811983992618975386),(109,517946396431958042),(110,118210050777247),(111,131953543487632),(112,60149335686491133622616095),(113,510087517951515250858572800078),(114,118210050842783),(119,65288783350142316842197135),(123,1012721393541556220450100715534),(127,9150566931048664883227),(131,1824007880823758854),(132,842273745968218226),(133,282277532887434866873424109578),(144,136354610241650),(146,86871888511009),(147,14020070494798304485403),(149,8043708259925788590112),(150,8670987648569691291822),(151,195611453197918226425913270294),(152,1085494515534741673),(153,972895731106177048),(154,114860719424477891580616733),(156,33853944816855327812714540),(168,29319808824934975241019398),(169,12618554848791562485782),(170,4243165518152533000218),(171,1288047087694594070),(172,10551816850933027127310),(173,10551816850933027094542),(174,10551816850382935736334),(175,12765664862997775466522),(176,1058448728514576526),(183,86871888822305),(184,86871888756769),(185,102814739865633),(187,3579078225697653907481),(188,123155906691105),(190,123155772538913),(191,123157584412705),(192,123155504037921),(208,222104838832168),(215,3800263492206267260938),(216,13208413748962376736809),(222,3763379007409476419590),(228,1008892088773951521),(230,136354878382177),(231,414381199000584218),(238,12765664862997775097882),(241,8671010169867101323378),(244,8043483044207405809724),(246,708129208448498569317777137686),(247,136355549880457),(257,2140029502325308604422),(258,1116976276310638614),(267,1558330689328922698),(273,128452353101016640017219596),(274,119857236893723),(276,91282754466637057448337422),(279,1630414673122517034),(280,66527433523256),(281,66497783078335928956305556),(283,8892389092256384262289),(293,52178324404540921896257016676437188622),(295,792729753094307879),(304,4169428061659701960721),(305,4132304886632550826000),(314,5030609574688195362243500926296179),(316,34156102286600664210858015),(323,842273747780182166),(324,100617327837352),(325,100617462112370),(327,6936818041063652671602),(328,12148170866),(330,111834272426527470155358258),(331,12282388594),(332,12550824050),(333,8671005645374336917646),(342,1117016966630621298),(344,1053968764427460658),(348,113810192195729),(350,4464630029826598035485),(355,6288274916705013683695291581448232),(358,1053962723153895598),(359,69823399002447880066097184),(361,940943845724080294948726726754),(363,109412029908202684592807978),(372,4464512927989814886425),(373,584378731273543600310540943520),(374,2103172047373022330904),(382,136901614207129),(383,1116996623853338792),(384,9150638968851158327395),(385,120410080493651),(392,1414163272303001642),(393,1414163272303001626),(394,1414163272302936090),(395,544999334170386520),(396,777500097263769103972054827067),(400,27506087995559712257204238),(411,2914864812663677116442),(415,4243161012903638188054),(416,4243233078742872473638),(418,1085496714558021798),(419,886401642377635721902182293551),(420,10551947470165694996494),(421,463901001343385614),(422,1116992773346967574),(423,14206428078128464511811598),(424,113643491678320666228826199),(427,220457719136328),(433,34760565327027762765479967),(434,1612345298024849481),(448,9150666051479267647654),(449,424),(456,96217938993297),(458,121510599188622),(459,9150666051479267508390),(462,55616786528941771532173456),(463,127007485706326),(464,1080993118353334442),(471,8670987630975357657242),(472,126037084249175721389563930),(478,1053962723422486682),(479,65289410557456870878118033),(482,102265185861665),(484,120410416210079),(486,199018786078797),(487,1010267275345448851108805279782),(490,596757828733772546724802691217),(491,75264155662188648540119154),(493,9187537021627946123378),(500,1504245711217672206),(503,7261850416460390540085379914391594),(504,113812741644303),(510,4464630030376555208733),(513,136354878718135),(521,213311766036497),(524,3542153207406987378704),(531,1522279352455839827),(532,2312449737668424247283055329533974),(534,124259244089458),(536,120410819158130),(538,14295916658),(539,120410953375858),(541,14430134386),(542,14698569842),(543,981904030141407347),(550,136904231731344),(551,136905305473168),(552,72544183262030423676157994),(553,86441553675610017862246425),(554,12987052816778924843040),(556,136355885293757),(557,114860719424504831226372155),(558,8892389116448727556210),(559,1040449725315539103),(560,74961554988635502066016287),(561,73752592536779443454320793),(566,1540279456911474758),(567,1540279456911474710),(568,1540279456911376406),(569,1540278906820018198),(570,1013430875927609497),(572,972895727079022663),(580,1053962723153895575),(585,1974392),(588,1837521980254421017),(589,8486322015906839584791),(591,118209849516213),(593,846820506821127387566534443087),(595,1080990919330308294),(600,136903762043084),(606,1040451924875534486),(607,136903761952921),(608,1117015867454570701),(609,1058472920589369458),(612,36574249204341140709924919),(614,111829881506892948152139803),(615,1558296054712647754),(616,1558296054712647706),(617,1558296054712582170),(618,1558295504352788506),(620,1058448728514699406),(621,14905446625006609326090),(626,8855491064221560979516),(629,1747449987975569480),(630,62569475050789542951002254),(634,97318524297328),(648,12618523262569463603279),(649,1585320401323098144),(650,986407080079573106),(651,71032435525044950306791539),(653,522470889196339260),(654,871584748658485019619367772192),(655,102261762416683),(656,11437526291494759424041),(657,109412029935226482185691215),(658,12765628834750780792858),(659,12765628834200420605963),(660,100949106358957323512569887),(661,120408805466145),(662,32438948700186),(667,279240771163570190),(668,6936818032816577257612),(669,4243237584543737692202),(671,1035945567341592590),(678,129208120270962),(680,15436898419),(681,15705333875),(683,856725236946700783730016108570),(702,4464630033677036478526),(703,7626800098753644282063944331755574),(708,1121523315976626377),(710,123704722202671),(712,2332729671694044334416522490920966),(714,71032915311551294981095538),(716,126034796857422979273547858),(717,3394610782212584783901),(721,481939041164967978),(722,1058472919313989746),(727,8670987641972487217325),(736,1711418441103540269),(737,34759975013189260312764442),(738,1932087675817869326),(740,1058458625931321514),(741,1085495067303870637),(748,123155772473377),(750,69521130730622216419066004),(751,9150666053121084997692),(753,71032915284523648158122098),(756,97863179329587),(761,12765583798203610046490),(762,134155586125907),(763,134155586650226),(764,134154512908402),(765,70730646877534465519370282),(775,136905641074802),(776,1121520563573293170),(777,9150643533480057020530),(778,113652309244507547402813528),(783,522479685289484350),(784,12765556771658379026443),(790,1085496717980688557),(791,120410819068061),(793,8486511163792654278743),(794,3947868974391784497183),(796,13208949747138566045766),(797,4243260102541874544682),(802,91280319496422626523660302),(803,1017933926738837618),(808,26105430022),(809,1666398390298755122),(810,26373865478),(811,26642300934),(812,213308745809960),(813,4206118886174890491944),(814,27179171846),(815,27447607302),(816,224853617901608),(817,1035928531555958934),(818,8892389088408227872910),(819,3481903),(820,3514655),(821,3547451),(822,3984911101120263831612),(825,287),(826,108202698242195238399959087),(827,96768164479022),(828,6288294709540321106910483858055195),(829,3383583),(832,5821333838919109726230351664373774),(833,4427475311459307946008),(834,3547423),(838,3318049),(839,216057524879400),(840,218256548134952),(841,220455571390504),(842,10551929453568162258958),(843,3187043),(844,87971601817753),(845,3186983),(848,3350823),(849,17531343052985563827470346),(851,1058442131310518414),(852,3187015),(853,1013428127752511641),(854,136351656902713),(855,846779544954421390),(856,12282405017),(857,3547439),(858,18136064199188913963900942),(859,168778524885032),(860,72544035224150439612629048),(862,168780672630856),(863,3088695),(864,3449143),(865,153521189446252416439614095374),(866,3547447),(867,101167351988383),(869,544759810254353795049513738282),(870,15827720796441594249231),(871,9150593986729276547159),(872,13872496542762679066649),(873,436899747295903776),(874,109411956121219791879364655),(875,3285347),(876,378344154972897286),(877,4206317070399367184467),(878,27506272503542194532073478),(879,222656742391880),(880,10551929453568162258970),(881,224306009833544),(882,11585037195888474431514),(885,3911088088881111302154),(886,1013430876128936089),(887,100065759387671),(888,3481935),(889,3514703),(890,123709622419609),(891,3187027),(892,512550096525354522710328467478),(894,1414190210337841178),(895,123707340349597),(896,284755528881373903497283764246),(898,3514711),(900,71032767710572707816292511),(901,227808473316451472254693490702),(902,132506587684985),(903,124259109625970),(904,3514715),(907,396364600662482975),(909,15167873138),(910,1062978720179241074),(911,194071050813500),(912,1824024375511933004),(914,225331384312137681361747558431),(915,1414180314733232157),(916,103366643671154),(919,16175120567),(920,134153036587122),(921,3449191),(922,3481959),(923,355810211233259542),(925,33853797224871843798065196),(928,8375664083211111284851),(929,101716571013289),(930,579423645831947342402778808346),(931,3481963),(932,12322780866295170981919),(933,136354609979506),(934,544998782736515128),(935,114852233012476310769533000),(936,36573880323514957748928556),(938,136351858401432),(939,279253966913945622),(940,127008760971335),(941,1040455772025577647),(942,3449203),(943,93469629595694),(944,391858252256100374),(945,8701369146621527943908864100089870),(947,36272091640008665385730100),(948,126457998663854),(950,123709756268697),(951,102816753819802),(952,123709622509772),(953,126034722989373092901904415),(955,1053945129088696474),(956,128657021952174),(958,4464503913093844582425),(959,32989308600346),(960,17833685210871661313736710),(961,224308023345251),(963,3383358),(964,12765664863547799822362),(965,63778922922046),(966,3440702),(967,579418204780369403677260562474),(968,34760417753075723381891134),(969,4206118888923669282822),(970,8264825971336050040848),(971,846825948315481241548315213846),(976,1121523314097250473),(977,871584749101432061770966245408),(978,1013430327178428573),(979,69521499588920504027045927),(980,6125881982250684735367682497757198),(981,4464630029828141572125),(982,74962256293718162583183510),(983,990912329042026610),(984,74961444416261848979669079),(988,963870386419859479),(992,8634085150470546735193),(993,544999332492329016),(994,932353976664580118),(997,1080993118353318063),(999,986406529451376754),(1000,26297162157928485549760526),(1002,846816880043695580120248672326),(1003,72543814300093258337083419),(1004,8892109854235006476424),(1008,83566574952471),(1014,7018293144695921463842028973703194),(1016,61057653792539602598674478),(1018,103367400792108542871592982),(1021,571994192503022884788084400151),(1029,1017933926604423282),(1030,9150593984536695742522),(1033,8634112156672665083962),(1036,468430992672538662),(1045,109416273159295822887477290),(1053,7505070978810781986970028349177906),(1055,8043744286519219970071),(1056,1117015867252736089),(1058,2914833287466285522969),(1059,1117015867520909405),(1060,3357586677029776121870),(1065,10551893420373096783894),(1069,48384350666774),(1073,35063091916325800731099158),(1077,581901340000777810079152406642),(1079,123155906756641),(1080,69823546729544850863652978),(1081,481935193209544730),(1082,11142342353119804121105),(1083,9150621011629736509529),(1084,1085497266058690729),(1085,113813010899089),(1086,2941215),(1087,842273746773524594),(1088,8264979067335235330075),(1089,1058473471284658290),(1090,119311441690777),(1091,6368825186185023938097789209231366),(1092,3506238),(1093,13872496542763753201752),(1094,2892063),(1095,12987052816778588848157),(1096,7018308004812538888719964559761467),(1097,117581244339748101895807014),(1098,32438948806682),(1099,846853145309220565352855535686),(1100,9150643533480191475826),(1101,1932160244524965910),(1102,100615985537169),(1103,806229552631603247),(1104,1080950781651984414),(1105,3099395317540793450536),(1106,279240771163602966),(1107,47834259308566),(1108,124829228345221518832894039),(1109,127008023109834),(1110,8634112177563386011744),(1111,990912328974811250),(1112,101167351930994),(1113,86441110935733452277014553),(1114,103367622153040725921095702),(1115,129206509478030),(1116,1058448728514674830),(1117,1558357078010716186),(1118,846779546565165170),(1119,1053968764359983142),(1120,113813010628679),(1121,13892698183),(1122,10738720910),(1123,12618117929806504124441),(1124,1121523315909517519),(1125,113812742332561),(1126,13892116495),(1127,108205613165563492789141574),(1128,9664602209),(1129,1017916332539568242),(1130,247715023680618510),(1131,62678270173213),(1132,522480784197009458),(1133,129755929460842),(1134,120960977617055),(1135,12618090910408166268998),(1136,1040440377856114857),(1137,11142315338119512449038),(1138,1013406134097330321),(1139,4206100871776381009960),(1140,968374535870169230),(1141,1035948325181448397),(1142,93696215524046854884212761),(1143,1711434386102509621),(1144,517290349550164463064450039035320150122540),(1145,10551974489564368805902),(1146,88521223381088),(1147,101167351980146),(1148,36574249231379233027620896),(1149,788217356300238993),(1150,932341340871843994),(1151,102815746965618),(1152,3514721),(1153,3383643),(1154,4280162589091381624882),(1155,2842939),(1156,3416379),(1157,542264284430116438528821035030),(1158,114860719424482289627127837),(1159,3383355),(1160,1035928531287408799),(1161,124259109585010),(1162,56826829549478661405584010258208637000),(1163,3449175),(1164,111611974221965),(1165,1035946125620854898),(1166,86441110967258649601458198),(1167,2547999),(1168,74962034734607802572284018),(1169,463901001410535438),(1170,136355885252797),(1171,1040432131183337622),(1172,9150593984536427307062),(1173,12655011423452152913952),(1174,3416445),(1175,213310893555784),(1176,102815075917977),(1177,108203325485551235583762470),(1178,120411020517526),(1179,1062978720179503218),(1180,3984978655114472964138),(1181,8301958157414907936913),(1182,96768433111086),(1183,932341340804694166),(1184,118210050654367),(1185,16376414322),(1186,120410952958111),(1187,3416411),(1188,118761685704818),(1189,1013431426757615773),(1190,1058472920119394418),(1191,127008023109774),(1192,108203104070562660382826534),(1193,1085494517078286505),(1194,136899802136609),(1195,124259378307186),(1196,15100354663),(1197,8523413674537390538894),(1198,1585320401255989280),(1199,13208413754460270542886),(1200,842273747041992818),(1201,8633787858466026315806),(1202,428),(1203,1008926173902381086),(1204,569514684466311517818929283094),(1205,118761685950614),(1206,14430150809),(1207,6826056503580221866120),(1208,102816686727321),(1209,123159933321309),(1210,129206173802669),(1211,86441553801710807428620317),(1212,986375740105891990),(1213,968376734893449369),(1214,927828387811295254),(1215,981863891188064346),(1216,8486484158686758821927),(1217,128648968003659),(1218,508965587939475516),(1219,234211372563513350),(1220,3947837444795876573190),(1221,481918149437308975),(1222,12618117929805699014681),(1223,13208332681418425950255),(1224,1116979576859156510),(1225,3416435),(1226,91277847263391892178780174),(1227,36573843357957120254591001),(1228,1053944579131490446),(1229,116004315774998),(1230,12483526717),(1231,8634112154473709068347),(1232,1058466322848006215),(1233,129207314800782),(1234,131955220553745),(1235,1080987068086222902),(1236,1080987066475610142),(1237,1085494518957596873),(1238,120410617757855),(1239,120410953302203),(1240,1053962723153674399),(1241,128658296430691),(1242,120960977617083),(1243,103915594293390),(1244,96218677321870),(1245,13355951674954057736271),(1246,3416427),(1247,13355960682153647882282),(1248,3911169165217732329512),(1249,186372858675272),(1250,1058466323049865370),(1251,7416487435123968778406),(1252,113810124955694),(1253,522480785270915134),(1254,120960977182834),(1255,129207382008015),(1256,14765744330),(1257,123709756620959),(1258,8855495628300301713522),(1259,7600842272125008134288),(1260,1013428127551553686),(1261,972895730905194647),(1262,522479686363103292),(1263,116009215451286),(1264,1035946125889749142),(1265,1053875302113337370),(1266,121510599155912),(1267,972895730905194646),(1268,1013428127551529110),(1269,118210788810902),(1270,1121496924475826326),(1271,1121520564580032626),(1272,108207494967663784778072111),(1273,1013429223841546390),(1274,118761685926041),(1275,1035930730914758806),(1276,1058469622188712090),(1277,1013431426891849943),(1278,118761685475478),(1279,1058469622188753101),(1280,972895727750733974),(1281,123709890977992),(1282,74962256293718159898493070),(1283,113813010899103),(1284,130307833036989),(1285,846820507706706249576388157522),(1286,120407194779790),(1287,4243233054552609906714),(1288,9664602191),(1289,118211594494102),(1290,16107307087),(1291,8523229028602338467990),(1292,15100452979),(1293,1040451924674601102),(1294,1013431422864801934),(1295,123707608785049),(1296,129207314800838),(1297,1013430326775750810),(1298,136355885293748),(1299,120410617782426),(1300,86441406115155582617075737),(1301,124257364795506),(1302,1292586425544015904),(1303,8892371075658583056529),(1304,103366643630194),(1305,544998783004950588),(1306,10551803352778528759833),(1307,3948017612972844769342),(1308,436899197137535038),(1309,3357685767219580567558),(1310,1117015867454496920),(1311,26296202859679909463449614),(1312,129207382008013),(1313,7505387856700126030729720984199195),(1314,1630365194696540234),(1315,1022379245001203754),(1316,104576326593708772664172570),(1317,123709488251033),(1318,1630414672786972714),(1319,134702725243050),(1320,87421711687822),(1321,60452784991338113027678348),(1322,1040449725517127830),(1323,1558298803491651610),(1324,104576031409769848825667615),(1325,3473467),(1326,3911061066183834943494),(1327,113810124972103),(1328,788217356233130129),(1329,29319808824923429026398239),(1330,1117016964482875506),(1331,986376289995956366),(1332,1085494518957400233),(1333,126455716888743),(1334,1053962173465329862),(1335,409860003831472150),(1336,508965588342104106),(1337,436897546527571997),(1338,436899197540089888),(1339,121509928083654),(1340,129204025581643),(1341,194071587815516),(1342,126037084249176273226006554),(1343,4243233078743140909098),(1344,279249568330498086),(1345,1013430876934185105),(1346,1842020078430904330),(1347,9187518983037898793074),(1348,29319845736439718850330655),(1349,1035945575932575944),(1350,134705275633844),(1351,1080993118353580239),(1352,13208413754460270772294),(1353,71032915230462858631528562),(1354,14161477815),(1355,842274297670320242),(1356,297140974715081602774772285492),(1357,8560329705974331457736),(1358,8486475169635688104086),(1359,103366957998188231465033759),(1360,1121511768487010418),(1361,1058472370632253645),(1362,8671005660219757420744),(1363,12765561280205473407007),(1364,614085967264501865862003212471),(1365,8486430115495793778730),(1366,10469777501),(1367,891425031574052344718489616454),(1368,11437373169657520209951),(1369,343),(1370,8707921672962785788108),(1371,127008090284239),(1372,109962371203209),(1373,9150580471538992431218),(1374,1040455773099507878),(1375,13892698187),(1376,8486344547104082747565),(1377,8855491117553982603323),(1378,3210111814629971255306),(1379,7018293144695921571928420030791706),(1380,23823728646),(1381,1967619063240940091142041434857498),(1382,436899196801892378),(1383,986406526230118514),(1384,120960976576539),(1385,1053960524197716082),(1386,1040449725315407986),(1387,986406526565662834),(1388,129206508961882),(1389,1058466321506164850),(1390,124259512311922),(1391,532359555005559852862892752910),(1392,517946946456313882),(1393,8670987641972487307438),(1394,16375799922),(1395,1080993118353457354),(1396,12618009843415447429145),(1397,27506272508047443628711942),(1398,198467486580808),(1399,534850550051423518200377278608),(1400,1058472919582457970),(1401,3763487111394866839558),(1402,118207567044691),(1403,1558295504352436253),(1404,3039579),(1405,990895282853224588),(1406,1837521980254511180),(1407,4206245004558790656072),(1408,931039717331005828323848421448),(1409,972895731106177177),(1410,981897976048525402),(1411,14020070494803673833564),(1412,118761685827735),(1413,14497276102),(1414,1085494518957662409),(1415,120960977617053),(1416,9150602974692983881842),(1417,8634112174271495790734),(1418,824258249557745814),(1419,120960977428594),(1420,9187537021625127215218),(1421,972895730301067417),(1422,4464621029226359275576),(1423,224307956056143),(1424,222108463186019),(1425,1085496717980950733),(1426,198465338834984),(1427,70730646931632093517963423),(1428,1932092624492707862),(1429,124259512279154),(1430,123155906789409),(1431,103366643654770),(1432,1085481321395208337),(1433,129207717552333),(1434,932346290217803935),(1435,129207784661197),(1436,123709823385689),(1437,11437373169657520111647),(1438,225331384385924658206475542551),(1439,846779546565058674),(1440,127008090284233),(1441,118761684885527),(1442,109416789487935323655462954),(1443,120960977158219),(1444,118761685508210),(1445,842274846687944858),(1446,121510733349021),(1447,614090803558139179633424580776),(1448,1085496717980852429),(1449,1121523315976560841),(1450,1630414673122517090),(1451,12617998506),(1452,522479686363349054),(1453,102816619479190),(1454,824254950284402785),(1455,3800425643785434152982),(1456,87971601760283),(1457,846820508149126327687409426454),(1458,130306826453197),(1459,127008023109647),(1460,1053945128820097138),(1461,120960977199218),(1462,1085463728604979342),(1463,129206509478086),(1464,932332544577454225),(1465,13893156939),(1466,1121523315238363340),(1467,1044962122311327951),(1468,932333094467485841),(1469,1058466323519627468),(1470,1040451924875927757),(1471,120960977592525),(1472,1058462474557808840),(1473,55315034689386229911437448),(1474,56825896815999337094086801),(1475,986399382491603098),(1476,1666395090622799925),(1477,1121511768352768114),(1478,127007486197961),(1479,1058472920723677391),(1480,1711434386572542012),(1481,13893156879),(1482,127006881923177),(1483,120409074098346),(1484,940870701837821535947617566792),(1485,7707612789455618561985613360996424),(1486,940870701837844062742384443481),(1487,1058473471284396146),(1488,1121520566325100658),(1489,8154429267762761384050),(1490,124259243876466),(1491,8634116677871190270156),(1492,86441553801713007995387935),(1493,126458200178759),(1494,113812742193227),(1495,129208119681138),(1496,129207314800733),(1497,120960977641626),(1498,13355924648406880313355),(1499,1058448728514576498),(1500,127008023109787),(1501,9150666051479267909830),(1502,12618009843414642122777),(1503,113811198836895),(1504,68007981018575742002372745),(1505,720663362091008142),(1506,2877899249878648832006),(1507,968391028141899890),(1508,100616052662426),(1509,544998784078938174),(1510,100616455315570),(1511,8080574727575089422484),(1512,120960977658043),(1513,127008761110697),(1514,824246703410585742),(1515,1711431637256331309),(1516,4464639049123836264488),(1517,72544220164525770350887084),(1518,4464630033125334278173),(1520,120408805474463),(1521,1080977172481187894),(1522,851283145454321821),(1523,1013428126947156118),(1524,1080987069697146934),(1525,103916399558813),(1526,8080642292014457733263),(1527,1058448728716075162),(1528,9150598470542459920441),(1529,1711427238203187229),(1530,1842004685268148230),(1531,1711418439962665013),(1532,1824007878944710662),(1533,123709890822301),(1534,1058459725644292241),(1535,102816485294234),(1536,1666447868724928562),(1537,115456573587507),(1538,1058462474557784262),(1539,1058449279075868826),(1540,129207314800791),(1541,69823436008529866393845783),(1542,120407194804366),(1543,1035927981598785678),(1544,124807925784691),(1545,1044962122311000233),(1546,1013412731167154318),(1547,113812742463647),(1548,8670987648019868508330),(1549,8670987648019868377263),(1550,7342524800849396482188),(1551,119857237205085),(1552,8597218666330316988586),(1553,1013430323218956363),(1554,1040428282691272873),(1555,11585037213481465929757),(1556,3357586662186302021646),(1557,1040448076048335047),(1558,986407629500252314),(1559,8043600154838469697559),(1560,1080983771161567322),(1561,1121523865061097589),(1562,103915862720668),(1563,103915862761628),(1564,8892389116448593272946),(1565,4464634531777159290905),(1566,8302021240799134081227),(1567,131956429406352),(1568,8855495628300300992587),(1569,8634112154473641828406),(1570,986406529988247702),(1571,1040432681274695830),(1572,8670960626971792859293),(1573,1040455772025569454),(1574,1630427866859126826),(1575,1058456975590146147),(1576,1040455773166624934),(1577,8855495628299160641650),(1578,1612398074918617126),(1579,1058472921126330575),(1580,1040449725651321031),(1581,8523413693780991590574),(1582,1666447868322136114),(1583,416),(1584,129204025663563),(1585,1040455770481967273),(1586,12766200861180406939674),(1587,11437499272096421175334),(1588,977399330801049742),(1589,91277847249875045982674961),(1590,1666430276538884178),(1591,8523382168583801094294),(1592,614085967264501865862002835606),(1593,124259512541298),(1594,120410684514446),(1595,1000369195234265582234898202696),(1596,12349530278),(1597,1085463728806477966),(1598,614084150185865115193309585433),(1599,74962256311735307723989106),(1600,1414162722278776874),(1601,788217356501598353),(1602,8523382164185217736858),(1603,129207784546474),(1605,13825351777),(1606,15034073201),(1607,15033311311),(1608,1058470170803470504),(1609,16106922063),(1610,12617969311018801094687),(1611,16107962574),(1612,7932928700348474990728),(1613,1080987069696950302),(1614,7933018773990558343304),(1615,481918149437284378),(1616,8265069173412978876431),(1617,1080977170870575134),(1618,113260301246479),(1619,20065632262),(1620,986391134678106271),(1621,120407261962393),(1623,213862662881379),(1626,1008921775722152029),(1628,16107962512),(1630,1974368),(1631,132499272048727),(1633,102815008759950),(1637,118208238706845),(1638,15034073105),(1639,15034073232),(1640,64987511270063823201181838),(1641,7933045805483725889684),(1642,981897974974750798),(1644,120410080772283),(1646,12618036865563303231567),(1648,100616455323807),(1649,1058448728715903022),(1653,13825605729),(1654,1040455223813529757),(1656,1040432681274695833),(1657,842269349196808334),(1658,1080987068354658362),(1659,1013397337601654926),(1660,9187519004480523329721),(1663,16107815009),(1664,16711942350),(1667,1117012564825276509),(1668,118208171557006),(1671,644071375254183978),(1672,986375740105891982),(1673,8486434619096563007647),(1674,27506272503543844001349638),(1675,16107307105),(1676,124258908258418),(1677,1058470170803527855),(1678,121510666248348),(1679,1843312),(1681,15054128484548048707616),(1682,1540340479873966162),(1683,1080992564033462302),(1684,132503232192687),(1685,1085496717980590253),(1687,13577348635934797389872),(1689,11585609222867453886511),(1690,265729972281516046),(1691,1035946675981107400),(1692,13355929156955920621615),(1693,227808473316451472254693490710),(1695,1121523315976298665),(1696,5030631863957386563715866889134251),(1698,132501755133982),(1699,8892398125847945208020),(1701,1558295504352813130),(1703,7261716728910819167369514036420638),(1705,1058466322848276625),(1709,1612345298024603689),(1710,1080992567254687822),(1712,1116992770998689846),(1713,103916131229846),(1714,100616052662429),(1715,725166961718075489),(1716,725166958765154332),(1718,1630365194696540202),(1720,113812742463633),(1721,824246703410593945),(1722,8707921672960638042284),(1723,100616052662414),(1724,1080993118353195178),(1725,2039904),(1726,100615985512590),(1727,132501755527201),(1728,13872496542763753201720),(1729,129205234262191),(1730,13355924648408021327914),(1734,990912328102273181),(1738,91277847448039477437923375),(1740,103367622207080622914215958),(1741,1080993118353236138),(1742,118209849516210),(1744,432),(1746,7969961801733878521992),(1748,11437499272096421175318),(1750,3357663246472329019406),(1751,103366643802285),(1752,8486430115490425069607),(1753,101167352160422),(1755,118761685925911),(1758,418880949665742854),(1763,136355885293753),(1765,1819518574713471015),(1769,131951059410991),(1770,1080992568462647392),(1772,13355951674954057474095),(1775,14497276083),(1776,222657614946376),(1777,846779545021571226),(1779,1080993118353178669),(1780,224306882388040),(1783,123709554950237),(1784,1085494518957334697),(1785,12550840477),(1787,1842038771873669164),(1788,9150666051479267631279),(1789,129207314800655),(1791,13356375013869389955087),(1792,788217906391629969),(1794,1040456322385240206),(1798,1751932692720738310),(1801,1085496716705767594),(1802,1058466322848276639),(1803,123709756661965),(1804,1751930493697449994),(1805,222654258995215),(1808,129206173704365),(1809,981886983817895994),(1810,8892109854235006476430),(1811,113813010768017),(1812,111829881547431942942285874),(1813,3431468238265322127366),(1814,2312459641490674747247342876098591),(1815,1040451924875927702),(1817,981838050986803232),(1819,842272098311438490),(1821,1711431636585504828),(1823,108202661326189092844003375),(1824,65288746528713412862705809),(1828,66800125195689629997736072),(1829,83569393999959),(1831,842269349196734606),(1834,824254950418817166),(1835,481917599077490714),(1837,12765583798203945533455),(1838,118209782366374),(1839,4169446096402129739835),(1842,66498483964537087903039633),(1843,720655664368648241),(1847,75263491412736369298186390),(1848,111829881506892948957519927),(1849,720655664367935503),(1850,126455515504777),(1851,12765561280206010277919),(1852,34759827421229969580310534),(1853,86871888371745),(1854,16107962447),(1855,27808651527885493341773846),(1857,98967926169768),(1859,931005871798913197877985361976),(1860,931005871798895159290219675704),(1861,1414162721943052317),(1862,83569393541151),(1866,911196413097220790224933363760),(1867,114856808354500720858873916),(1869,9150666051479267893455),(1872,14905478146905801613352),(1873,3874072990348069928984),(1874,127007486197846),(1876,13577348635934730281008),(1877,1053955570086527073),(1879,10671595673),(1880,1053944579131293735),(1885,86871619936289),(1889,1035946124346056878),(1891,1080987069697179706),(1893,102815008759953),(1894,116010759012502),(1895,16644964449),(1899,103366643867802),(1900,932332543637594209),(1902,824246153319227537),(1903,6789108968389319205000),(1904,118761349890134),(1905,945838393240854617),(1907,1058448729051619482),(1909,32039633624114613744893967),(1910,118211593576471),(1917,86867525984283),(1920,299615947471990261408126828616),(1921,8633859946850014077069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x366c12981a3169d 0xeec1f5864d0ba2 0x321c578871d052e 0x1654489835b03c6) (w 0x2e021ddc64b0a9a 0x10ec1be459586ee 0xd6438ec64b1132 0x78c2a68595156a)) (q (w 0x256c1084595926e 0x192c14b82911a82 0x2ad432683eb0532 0x16541ad835d1226) (w 0xeec0f1854d126e 0x256e32689d48b2b 0xeec2ca85a706ba 0x2d3c38e81e2969f))) (q (q (w 0x169c1ac895a83c7 0x2a3238ec3bb0b2a 0x2b8c51581c7034a 0x15344a1835f049a) (w 0x169c38e81e307e6 0x256e5a783bb0b2a 0x185e0d2858b0c2d 0x15ac30b8611072d)) (q (w 0x78c5a8895b1286 0x8ac5a7871d06be 0x78e2a683bb0b2a 0x8ae01e810302b1) (w 0x25721ddc1c118f5 0x2f941474595911a 0x1c7652b8cbc8c2f 0x9ce529822d04e5)))) (q (q (q (w 0x6940d181130679 0x9c1ac823904e6 0x65c57d864d032e 0x11e42f8495b804e) (w 0x120c23d44798ab6 0x1f3e1dc87ce94a7 0x11ba04cc42f0131 0x643c9442f9c56)) (q (w 0x1b8434a82cb1676 0x1f72546c6850d8a 0x5d63da879f02ea 0x1ffa5a7c3e508e1) (w 0x29ec4ae4b8194ea 0x1c5c40f4a7b89de 0x2dda5efc36106f6 0x38ba1cdcab70736))) (q (q (w 0x22744eb4be5818a 0x288a4ebc0c1021a 0x27fc3b84a238222 0x11ea3d7c4370f5e) (w 0x13c461849ff8876 0x10b444c4c7b8da6 0xf6a216c54d0876 0xf6e21689ff0876)) (q (w 0x134a5e1c1891785 0x1c5794bad975a 0x22943b0848b0032 0x1d86211833f0a6e) (w 0x15e42ad83890c45 0x9dc2fe85f68ab7 0x135400c8dbc8af3 0x121c51d8dad099e))))) (q (q (q (q (w 0x28ee01984230922 0x2062421c6331085 0xccc47c48198066 0x38642754c8989fe) (w 0x1b4c33483ff0456 0x1502444c0331112 0x173c2f04cad832a 0x5822e7c1a304d6)) (q (w 0x1a54370802f01ea 0x28e60198a389963 0x6546d281eb01d9 0x2d5a0f5c095095e) (w 0x152659c33b041a 0x198a26cc4d90a2e 0x223422a45178472 0x372c0dc865c8cc7))) (q (q (w 0xcc0588ab10596 0xd041618472911b 0x3845104cb78066 0x151443340e19346) (w 0x2904219835e9977 0x1e1a520cb4d09c2 0x1340b147878066 0xcc369418d831a)) (q (w 0x55601981548da7 0xf6a660c1c51799 0x2fc6e34cc58186 0x2d2447b82970bf2) (w 0x5b466540bf8876 0xcc0da88ec91ef 0x1ec5e08078998f 0xcc3e1406d80da)))) (q (q (q (w 0x1f0e1df835e80f7 0x7ac009839917cd 0x2f0605c81eb9b4a 0x332605b829713d9) (w 0x902121c0330485 0xcc11f42418066 0x9160198244847f 0x5620adc03302b5)) (q (w 0xcc0ae41598066 0xb2601982c882bb 0xb2a162c0330589 0xcc29b42cb8066) (w 0x28a60198a288a6f 0x29d23a6c0330e99 0xcc3ab4a758066 0x1df6019877c8eaf))) (q (q (w 0x1e32392c0330e49 0xcc51b478d8066 0x229601988a4946f 0x1e4201bc033006d) (w 0xcc1a047918066 0x272e01989ca8683 0x1e2a4cbc033132d 0xcc00d478b8066)) (q (w 0x28ce0198a328037 0x29fa66bc0331b59 0xcc5404a7f8066 0x146e019851a9503) (w 0x3da566c0331599 0xcc35c40f78066 0x2c760198b1c8d73 0x29ca5acc03316b1)))))) (q (q (q (q (q (w 0xcc7194a738066 0x73e01981ce99b7 0x2f2a3d4c0330f51 0xcc5af4bcb8066) (w 0xd8e019836296bf 0x2772614c0331851 0xcc2d149dd8066 0x24e601989388b47)) (q (w 0x298a485c0331215 0xcc46c4a638066 0x30ee0198c3a91b3 0x1c2a66fc0331a75) (w 0xcc424470b8066 0x1d8e01987629093 0x16423a2c0330e89 0xcc0f645918066))) (q (q (w 0x9e6019827883db 0x187a264c0330991 0xcc19b461f8066 0x1b2e01986ca866f) (w 0x19122bec0330af9 0xcc27246458066 0x7a601981e889cb 0x18ea5eec03317b9)) (q (w 0xcc1fe463b8066 0x1b0e01986c287fb 0x247219fc033067d 0xcc4c2491d8066) (w 0x14ee019853a930b 0x1e3a4cac0331329 0xcc2ef478f8066 0xb1e01982c68bbf)))) (q (q (q (w 0x170a63ec03318f9 0xcc47645c38066 0x10a6019842891db 0x8aa565c0331595) (w 0xcc546422b8066 0x2e060198b80951b 0x241263dc03318f5 0xcc3b049058066)) (q (w 0x1d8608989608067 0x2bde57b894718bd 0x300e03d8c030ead 0x582029c14700a5) (w 0x51c2304ce58232 0xb3e15d82ce88c3 0x197a13ac0dd04e9 0x34d43e64ce78082))) (q (q (w 0x164c2e54ce99012 0x72e0d181ca8b27 0x20242e5cae10fed 0x247e48f82ca99df) (w 0x138267dc03d0cbd 0x8741014cfd886e 0x8761d48d850b3a 0x1fca681c41b0641)) (q (w 0x38842c94d059332 0x22ac10886490346 0x8461da83591c26 0x1d5c4b285e71651) (w 0x164e17380ab1876 0x2a043a985590bb5 0x13c5b645e78f0e 0x366c1284b29838a))))) (q (q (q (q (w 0x2db6559846e84a3 0x150c4674c3b8906 0x17d2467c2971622 0x17d64458cdd0bfa) (w 0xc4a1d6c3ad1769 0x190a588c311003e 0x209a5dac3310dfa 0x10fc049451f8a3e)) (q (w 0x342e05a8bc2887f 0xa440468b850351 0x7b459e8a56970b 0x19a438881cd00d2) (w 0xffc56589650fee 0x1f74082882d091a 0x343430785f89a1b 0x207c0aa8435170a))) (q (q (w 0x13bc220852f02f2 0x2f3c41087dd020a 0x3aec04e835b02da 0x27675d896d1cf6) (w 0x36a1adc6c51b41 0x241c3c4444181ea 0x6ac1224315862a 0x1fcc1fb856f005e)) (q (w 0x13a40aa475b8eb6 0x2e1605082ca920f 0x2662686c5b71271 0x2bf20e5c2150396) (w 0x3d40ac421587f2 0xd9c2e289649a43 0x12f606184bc8b8b 0x311a2acc5590bd9)))) (q (q (q (w 0x10442754a17942e 0x10c1b583e889d7 0x2084082880886d7 0x34c62778bca9a5b) (w 0x38644448497125d 0x34d64b286690456 0x2022132c26502f1 0xaa42fc409d813a)) (q (w 0x7ec4c342a98566 0x7ec3c042b383ea 0x19ac189877f03ea 0x13e43e647819b42) (w 0xaf43e64d3b9466 0x1b9e32a86e6857b 0x36a269ece1911a9 0xb226a0c74d1dda))) (q (q (w 0x27042f64d438142 0x383469e49c18a42 0x7d40d681b30cb2 0x1acc120824303f6) (w 0x37840d04d3d9b42 0x134457c86529a93 0xf9e1f384d495f3 0x5ee3cf817b0f99)) (q (w 0x95412b81e51d05 0x2d340088c9c83cb 0xaac11942558a16 0x10e466982550282) (w 0x2cb4437816d012a 0x506596811502f2 0x5ba119cdef1465 0x2c3a12ac4391496))))))) (q (q (q (q (q (q (w 0x10e412a82578a0e 0x5b44a241418282 0x267457041418282 0x90a155c0f504ab) (w 0x25166d086b31cce 0x70c07381a90052 0x338436389110356 0x5b415587f70d62)) (q (w 0x2f453087f31012 0x23c5818885005e 0xfa2014c17d0bb2 0xd844b286f31306) (w 0xa448d8baf0902 0x1764017804d103a 0x2084047817d017a 0x2f40b681690282))) (q (q (w 0x2f40b6816502fa 0x120c55b402982fa 0xa647b802881cf 0x1d403c81e70029) (w 0x5ee0bd87b4802b 0xaae05e89df0d55 0xa447b816d02f6 0xaae0b682aa82f7)) (q (w 0xfa60b680c31401 0x246c404894d1585 0x27cc4ad808f011a 0x1fcc069864d0ee2) (w 0xaac1f480c311ca 0x208469d882c8557 0x5b4665899d0d57 0x1f341fe882c8d8f)))) (q (q (q (w 0x12b436348e59012 0x5b415c83e90556 0xae6061896a8557 0x5ec01481410555) (w 0x5ee4ed89e88053 0x12bc155c54117f6 0x5b40ba817902e2 0x5ec5fd83c487d3)) (q (w 0x12b6014816d0a82 0x27d2363cb310fe5 0x34b429981cf0836 0x50441087dd1046) (w 0x1fca256c029095a 0x319c4ff48f7809e 0x3b43fb82dd036a 0x5b405c8095153a))) (q (q (w 0x12bc201495b8fe6 0x150c643496b895a 0xd841a5856103e6 0x1ccc45b8b6f005e) (w 0x26522b0c1b50f1a 0x15844138d951ce6 0x1acc4b587f7036a 0x20240b687f31b42)) (q (w 0x12a41af8027104a 0x12bc59683e90966 0x193a2b0c029095a 0x1584027807904da) (w 0x12a41af802702da 0x12bc59683e90966 0xcf2254c029095a 0x13c13981a50346))))) (q (q (q (q (w 0x143c01384ed15f6 0x1dc4155427386b2 0x21bc0b7864d04e6 0xa40b683e90952) (w 0x188c4ac88248557 0x397c448433d8bfe 0x3a2474384e91042 0xcf424180cd0a82)) (q (w 0x25943c387110ed6 0xfa6326816d0bfe 0x1504252843b0559 0x5042a783e901a6) (w 0x21bc0b687b5103a 0xfa6014882d0556 0x246c57d892515c9 0x15042528771004e))) (q (q (w 0x5b4155814101a6 0xa4437817502de 0x13a42da8bca894b 0xcf4241854105d6) (w 0x12942a887870ed6 0x5b4437882d07d2 0xbae15580290282 0x347458583991939)) (q (w 0x12bc2a08d3706b2 0xbac155814102da 0xfa66988822867b 0x154455a83591a6d) (w 0x20b415583e90b6a 0x129619e81411042 0x17b4184851b1045 0x26f4413854505ae)))) (q (q (q (w 0x20b42ff8c5f1326 0x9b41378d748953 0x188c2b8864f0bc2 0x5e42a884a50906) (w 0xfa425485b50bfe 0x20943c3876b105a 0x50441082ab103a 0x9be014833d1012)) (q (w 0x9bc19ec0b91235 0x3992137c2ab05d6 0x25b423d835f011e 0x256a155c0b9012a) (w 0xf4c43d8da10d8a 0xefc1af837f0556 0x2e404a896d08fe 0x5e44048825096a))) (q (q (w 0x9bc325886f165a 0x236a137c02902da 0xabc0d48227146e 0x3c20d808f027a) (w 0x5b46d2847b01da 0x50441080950172 0x1e1c3b54227903a 0x120c2f085710c46)) (q (w 0x20b42ff864f04da 0x188c69e8ea2855f 0xcbc3b587dd194a 0x28cc3c382590442) (w 0x16403c874d1796 0x20b42ff82af0fe6 0x34c1138483096a 0x9c1ec83d31156)))))) (q (q (q (q (q (w 0x5b45fd835f1012 0x25b406480290282 0xefa110c4e904de 0x111436d42278966) (w 0x26f426984d50b3a 0x16d44b28c5f0e22 0x209c1e083a907ba 0x208407a8555175e)) (q (w 0x16d41f442af903a 0x1c442f98ca085d7 0x188a1bfc96519ae 0x249c2e543d38bfe) (w 0xf741d1837f0fe6 0x20741b082af05d6 0x2024410882d0902 0x23c0468bb9065a))) (q (q (w 0x51425784b501ea 0x88401382ab027e 0x5b4232822706be 0x25b405c80290282) (w 0x7aa0a2c09504de 0x5b40a28179095e 0xa41e280b90052 0x150467683c4828b)) (q (w 0x7ae137802902da 0x1fca110c64919fd 0x1a4356422784da 0xf7411a85cc855f) (w 0xabc3a681e30782 0x9cc57d80590472 0x252c013864d002a 0x1dc441684830956)))) (q (q (q (w 0x5bc0ba864b03d6 0xa4137814510de 0x4f2014c16d0282 0x14e209ec09b0672) (w 0xa40b680250676 0x960bc8b2d10de 0x6a4007896f1931 0xa40b68113027a)) (q (w 0x940bc8b2d10de 0x6a41468098827b 0x2541df800f06be 0x221464e81130172) (w 0x5e4012813d004e 0xa40b6886f165a 0x25c0088bfa801f 0x244042854101d6))) (q (q (w 0x5b405c847b011e 0x9600784af0052 0x12bc0128bc102e1 0x28ca012c00f02da) (w 0x8cc21d409789d2 0x92402c409988f6 0x5ec1cc8c1d1c92 0xcac2a08bfb0276)) (q (w 0xcb404c808b08ee 0xa40898ddf064a 0x3c0b6864b105a 0x266012816f02ea) (w 0x20945f78a5500b1 0x17e42ff831709ca 0x214041807f065a 0x9c49d801515f6))))) (q (q (q (q (w 0x12ac4a58771144a 0x37cc41480990906 0x192c326882d0226 0x5b4012816f02ea) (w 0xa44a0800f0052 0x624665400f82da 0x11fc6348480802b 0x14cc10f8642804b)) (q (w 0x2f6436f85db0342 0x188c20886090816 0x1d4c3b582e505c2 0x317c3c38231125a) (w 0x2efc3f94029891a 0x22945a181ce8133 0x29bc1fc8d3481d7 0xcc42e08356827b))) (q (q (w 0x50617786830d92 0x5060a082a317ed 0x107c302848510c5 0x7ae1c38470828b) (w 0x1b4a119c0050595 0x1aa41b84235891a 0x3d4485426f925e 0xabe13b82ca84e7)) (q (w 0xb2a175c04317e9 0x14dc362802f1d62 0x1c1a042ef9b42 0x842d14357800a) (w 0x9fc1654021803e 0x75c0e9823e86e3 0x82610487f2847f 0x1fca1bfccf30fe5)))) (q (q (q (w 0x55441043d98f42 0x9dc2f443dd9a5a 0x12960da8e3f0596 0x1fe43fe87911001) (w 0x208c06787dc8953 0x12ae65887f2819f 0x12b64b2889b1805 0x259429b8705169d)) (q (w 0x5860b087f289cb 0x13b630b833b051d 0x143e40e8b5f1049 0x345432f878306c9) (w 0x14ce62987f286cb 0x10ba2b0c02102b1 0xe1c00380190796 0x229429b86d30e0a))) (q (q (w 0x212c217c96510b6 0x13bc73f45c1867e 0x6ac16445cb8846 0x17a60038bc48b9b) (w 0x1c1446f83871229 0x1b4a2f9c9650da6 0x270c44b461789d2 0x245c1e584fb07fe)) (q (w 0x20c2354c78d0da6 0x2ac48b833f16c6 0x1fca254c4a90f1a 0x197434f46c99a36) (w 0x108c407469f8376 0x220442546db84fe 0xf408088d48ee3 0xb940dd869d0caa)))))))) (q (q (q (q (q (q (q (w 0x1b1413f8da90596 0x245c0a9469d9b42 0x18a435f8c668f07 0x2c41b846298ae2) (w 0x203c4068a7486e3 0x1e862468a748d7f 0x2bf242dc4171789 0x17cc0198acd150a)) (q (w 0x99e1338ac090c7 0x1f9c426849b0065 0x200c1b187fc8937 0x52448385409103) (w 0x5b446f88a70906 0x224621189650e0a 0x2b1a44bc4230f55 0x794623489b8dc2))) (q (q (w 0x13bc3318ba891b7 0x237e2b980288cc7 0x2292483c19d0739 0x1c7c22a49158162) (w 0x249e05887f68e3f 0x24ee20284551079 0x1fca2a5cac90a95 0x40c36e425384a6)) (q (w 0x71450b88da9297 0x22940ac80a1005e 0x34d246dc9650cd2 0x396c0ac495987fe) (w 0x256e41189650cd2 0x208462f89471a5a 0x15f437e813892d7 0x296426a83a507d2)))) (q (q (q (w 0x20244168423020a 0x25ac007881f1042 0x251c48485d30aaa 0x10b4406413998be) (w 0x24043b8810512ba 0x251c4ad813912ca 0x3c0451b43a598be 0x206c40a845507fe)) (q (w 0x4141fc84ef12ba 0x4e41d2895b0ee2 0x25944808c5f128e 0x235472d88228273) (w 0x251c08287f70162 0xe96007881f18be 0xe921f4c1f30efd 0x73a1d2c23900d2))) (q (q (w 0x251c2778a5702a2 0x208c007881f18be 0xe943f981ed015e 0x202408289650cd2) (w 0x208409c800f103e 0xf6c40f41398c9a 0x57a0a8c0a10162 0x253c40f81ed957e)) (q (w 0x317c4248947005e 0x4e440e43a5820a 0x39e073881e885b 0x10b41d2c3a51011) (w 0x1aee70d86ba8dfb 0x29dc53642838506 0xddc2c288828ee3 0x2d4414b891306be))))) (q (q (q (q (w 0x340c554477f8a9a 0xd641ae83a3005e 0xdec5d388ab07ea 0x1bf4216877f0c9a) (w 0x1a041a4480d9012 0x207c5318cbc8d03 0x2952406c809101a 0xbc190841b0172)) (q (w 0x22ac1fa8a3d0746 0x19341bd8ab7174e 0x1bf455b8c391012 0x198c4114321885a) (w 0x207c32687f7105a 0xc861908809101a 0xfd40d5802f1329 0x6ac314442d8ade))) (q (q (w 0x2adc6288b770906 0xc8619088208c53 0x189c3118bb51d45 0x1dac3bd827d0cd6) (w 0x1e244548af90e26 0x35441184ef091a 0x17fc007881f0846 0x34b4404882d0c9a)) (q (w 0x4e440e82bb1042 0xe8c38e40d58642 0x1c44125802f07e6 0x36844b286b30cd6) (w 0x34b4404877f104e 0xaec59487f301aa 0x20740a38d7f1042 0xf5206ac1390642)))) (q (q (q (w 0x9b6027826d1c4a 0x198e5ef8b9311a9 0x20b40828823091a 0x1fdc058864d1012) (w 0x207c410881d01aa 0x35609c8321001e 0x4e619b88db0fe5 0x2222190ce190cb1)) (q (w 0xaaa09ec13d093a 0x207a155c1931682 0xbc01d894f10c6 0x155442488db0fe6) (w 0x207a37ec10507be 0x120c246871d956e 0x1c243826e901b 0x229c19f815d0712))) (q (q (w 0xf1c6d08685123a 0x108c4b2871109aa 0x2fec155400782aa 0x208c2578b41133a) (w 0x2c409e87b5103e 0x1a143fb8cef08a6 0x368453781390256 0x34b44108147103a)) (q (w 0x2c41cf412b9012 0x1fdc4248a6f005e 0x20841d2812a827b 0x32444ca88268257) (w 0xb6c5e982f10356 0x15f413b854305aa 0x57c3da83a30ca6 0x53405386b31326)))))) (q (q (q (q (q (w 0x368462f87110142 0x15540378965000e 0x207c21188091a5a 0x20b4410812b001e) (w 0x1c2e187f6800f 0x20b4095800f103e 0x1e4108d2d1012 0x38b441381e3191d)) (q (w 0x202441082bb00d2 0x149437d84268257 0x2c4413865f18ca 0x1c44021803d02a2) (w 0x1fdc4b2884914de 0x2084003881d0256 0x35441488091a5a 0x209c5b386808257))) (q (q (w 0x1a415d8e9b0a9a 0x208c2758a8882a3 0x78c6ec882684df 0x1944395854904de) (w 0x26f4020803b1c36 0x54440f8c5f1092 0x2084003855500d2 0x4ac06a88291012)) (q (w 0x2084404812b027a 0x13c0e289988257 0x1cb42a489ba827b 0x1d8c021803d0cbe) (w 0x78c4138c650752 0x1c444de84051046 0x155440e896518be 0x20a46968821000e)))) (q (q (q (w 0x4ac007881f01aa 0x2dc04a87c282a3 0x31fc57184c30e1e 0x5e4437854d024a) (w 0x2f7c5c9426f83c6 0x1fdc05886628557 0x208c246826f073f 0x34b4003814703c6)) (q (w 0x3c40f882d01aa 0xa0a06ac1510256 0x92c72b8c9f053e 0x19ac35982bb00d2) (w 0x12341cf824b9b42 0x207c41388211046 0x1843cf426f801e 0xd844c687b4873f))) (q (q (w 0xbc1cf83f500da 0x92c3fb80b111aa 0x209c4b2870504de 0x2024416815101aa) (w 0x207c09288211a5a 0x1c095816d001e 0x12646914007828e 0x4ae6f08c7681ab)) (q (w 0x22940218bf50429 0x191a0a8c53709ca 0x8562a683db0112 0x13a45a6899d11f1) (w 0x106c070424b939e 0x125c2ff874e81c3 0x138c1ff84e90da6 0xcdc48780f50ef6))))) (q (q (q (q (w 0x207441688090b2e 0x11dc20d88d884df 0x1f345a684b306f2 0x1fdc13f85ff002e) (w 0x20b400389d11012 0x1234058842e873f 0x33c1cf83a5903e 0x51c137806f0fee)) (q (w 0x174c411882d000e 0x180420f89ca84df 0x1ba4371854706e6 0x1d240058bf50e5a) (w 0xfe44b286f307fe 0xdce40e83370e6e 0x22141cfc0b91269 0x1bc3fb80cf074a))) (q (q (w 0x9bc1d183b706e6 0x165c0038555028e 0x33e411882d1012 0x1aa408084fb1589) (w 0x207419b83f90da6 0x1a449384e484df 0x117440f848d04de 0x202400384c5019e)) (q (w 0x33fc40e8823105a 0x123412540cf9046 0xee45c78b8d103e 0x123430b89ce8497) (w 0x208c4168b8f103e 0x202a067c007019e 0x280a1b9c54d175e 0xee44e783a5971a)))) (q (q (q (w 0x151c2ff89ca876f 0x1d240058bf50e5a 0x1384271841b0746 0x259407a85070de6) (w 0x329439b833719d2 0x1c2cb8555028e 0x20744168809019e 0x141c4ce8b9087b7)) (q (w 0x2c3c3e6442789d2 0x109c3298e8b0836 0x36843bd875d0cd6 0x1c067890f0f1a) (w 0x20243fb827f105a 0x22621edc3db00de 0xf6c1b9c373087a 0x1c06783b7000e))) (q (q (w 0x11bc2438ac4819f 0x404270841b114e 0x1c14334891d01ea 0x10be1fd83db92ca) (w 0x2e34229cb4d139d 0x141c376445d8772 0x28420f846e8933 0x2e0c3bd87050e9e)) (q (w 0x28bc0d4890f12ca 0x12ce2ff848d080a 0x17fc487877b0e9d 0x2c413f814509d7) (w 0x20a43ec84b30fee 0x2d3420283850022 0x5e4437816d09d2 0x3c40f8823028e))))))) (q (q (q (q (q (q (w 0x13f427544b3903a 0x1d8a1a9c35306aa 0x150c4e589d10746 0x6a21aac9651536) (w 0xd540088b830fb2 0xd4c1ed80a10292 0x1dac2ff86230ae2 0x1bc5178ca5121e)) (q (w 0x12340bc886f02da 0x12cc40e881f1046 0x20244168147078a 0x33c00780070b2e) (w 0xf6c34e43558ba6 0x123438b835306d2 0x174c1aa87f70162 0x208c007881f0aaa))) (q (q (w 0x51c1e284b3103a 0x165c0678809105a 0x11744118cff000e 0x51c06783c5000e) (w 0x1c14692888286a7 0x24dc4ea89651a8e 0x142c44c841b09ae 0x3c40f848d0a12)) (q (w 0xf1400389cd105a 0xd4c0678823028e 0x29c37687b486a7 0x20240b6806f085e) (w 0x1934414881d1666 0x1c1a983c50a0e 0x3c40f882d028e 0x1bb41a64355819e)))) (q (q (q (w 0xd543fb80b104fe 0x141c40f880902da 0x3c5998147078a 0xedc1a98007019e) (w 0x141c4e6800706a6 0x51c06783c506a6 0x2c40a840cf800e 0x115449d886c82a3)) (q (w 0x74400481bc86a7 0x1cdc08088e3132a 0xaec0378139194a 0x1acc40e8555028e) (w 0x2f743e640099b42 0x207c5868b4d06ab 0xf6e40484e908aa 0xffc37184971a45))) (q (q (w 0x754163442f87f2 0x1a846fb862518ce 0x17fc5eb8635085e 0x1b0400487f704fe) (w 0x1c643b5877b0f1a 0x20b4413881d0f0e 0x208c2aa80cf1012 0x26540d58abc8013)) (q (w 0x20242a9806f194a 0x7566d086b3104e 0x1c5c1b486350d39 0x3c40f827f0162) (w 0xb1c0ea87f6858f 0x24007881f091a 0x20b44138823103a 0x33c2aa81471012))))) (q (q (q (q (w 0x106c5878aac8013 0xf6c216836108da 0x1acc38c87050da6 0x36843c38965091a) (w 0x154c0378be5103e 0x22120eac8271012 0x18a435682c796fa 0xaac34a43db956e)) (q (w 0x1a141ed881f091a 0x33c2a980071b42 0x208c41688090012 0xf6c41642ab8fee) (w 0x75415543db8fee 0x33c41680070012 0xcb464f41d59046 0xddc2388bcf0292))) (q (q (w 0x1acc382842d06c2 0x154c0378da112ca 0xaae007881f02da 0x9fc13686350fe5) (w 0x123404a82ab0fee 0x207c4378b2d02f2 0x51c0ea816d001e 0x20b440480070012)) (q (w 0x75641180cf104e 0x39e401d810102b1 0xd84238846d015e 0x1234208840b085a) (w 0x2594382882d1046 0x25415544b380de 0x51c259886f165a 0x368434286b30aa6)))) (q (q (q (w 0x209c414882d091a 0x6ac2b742ab9046 0xaac3fb8bdf06e2 0x207c6d0848d0d8a) (w 0x20b441181d51d36 0x1c2a980091012 0x31452a4009819e 0x3d467e40c5886e)) (q (w 0x28436988a509d2 0x2adc21b848314aa 0x120c516885283ab 0x142c50988710142) (w 0x27342748b4d0a12 0x2b40ad42ab886e 0x135e567881e8967 0x2f5c2dd85fd1689))) (q (q (w 0x9cc45244eb83f2 0x2c4300c48d04e7 0x267435a87cc8c2f 0x208c00380090556) (w 0x33c413880903fa 0x1a40a38ca5103a 0x207c246826e8557 0x2400384c50556)) (q (w 0x1a4411882d1012 0x4041b481bc84df 0x239a0dec91d08e2 0x327c72b821f053e) (w 0x9140e881bd0292 0x19a438286b30482 0x207c24689651b42 0x2074652826f001e)))))) (q (q (q (q (q (w 0x20b40048555028e 0x1a40fe82bb1046 0x6f606788271012 0x13a408a8b2d08a9) (w 0x24041d189d109ce 0x2cac2a189650b46 0x6f4062881f087a 0x1c004806903fa)) (q (w 0x209c4168809028e 0x2292062c823019e 0x197a0dec53705d6 0x10bc0e8c1bd015a) (w 0x31cc2a183ad043f 0x26f43fb88271012 0x1e1c38c881d18be 0x123405884e484df))) (q (q (w 0x20743fb826f103e 0xaae18782ca84df 0x150c3b185a30356 0xab41f083e50ada) (w 0x1b045a685090b0a 0x325420d80b10f1a 0x1c5c1b089650e0a 0x20744138809139a)) (q (w 0x207c24687f7165a 0x51c062826f001e 0x208c00380cf0012 0x208c40e8c93105a) (w 0x75430b881e84df 0x1fdc411882d0012 0xbae003826f018a 0x312c0fe85430b45)))) (q (q (q (w 0x9b41f687f30746 0x18f21d6c16d104e 0xe1c30e8bd71a92 0xeb441485b70052) (w 0x106c60182e505c2 0x1c5c3bd8705192a 0x243c3896517be 0x9bc06788271012)) (q (w 0x12340a38179165a 0x207c058882d1046 0x3143fb82eb001e 0x21c2014c64d0013) (w 0x316281850513f6 0x26742d08115168d 0x177c21381fd0b6e 0x26f4404882d104e))) (q (q (w 0x1fcc3c38c5f0ef6 0x240148df91052 0x9be0678553000e 0x7f4175ca471655) (w 0x202441380691052 0x1c13780cf0052 0xeb6257851484df 0x1e7a272c7e10699)) (q (w 0x28d401b87b50332 0x13943fb450381f2 0x140c0ca87cc89cb 0x140e6fb8b1e832b) (w 0x2ac405084831dc1 0x106c2818da90e9a 0x2c1c3298331088a 0x20b4404827f0bbe))))) (q (q (q (q (w 0x1dec3fb881d104e 0x1e343ae86c10f0e 0xa4414826f019e 0x17f418c881e8a07) (w 0x2fcc4ee86e109d2 0x20243e6899d01f2 0x152453843198b6e 0x22940de830f0e5a)) (q (w 0x13963fb87e109ca 0x1cb4271854916a9 0x6f645281bd01ea 0x28405883ad103d) (w 0xc6428384e5037a 0x26f401488290a06 0x317c3bd86690cd6 0x1fdc3c389651b42))) (q (q (w 0x15544048827103a 0x9bc00480cf000e 0x6f60278a1a8053 0x2adc0628c3d115d) (w 0x207c05882ee818b 0x9fc31a87f307b6 0x202400380290aa6 0x9bc3fb80cf104e)) (q (w 0xc6428389cc8053 0x3684334877b0cd6 0x193441489650f0e 0x1c41387f70052) (w 0xa61378009019e 0x235218cc4831505 0x6ec2d08005061a 0x1964280869b078e)))) (q (q (q (w 0xb94222871506e2 0x23643a38df70d82 0xcc43c6875716b2 0x9e452d85b7065e) (w 0x177c13f81230bfe 0x20b441383c51052 0x15540a3864d1012 0x14bc0678007098a)) (q (w 0x3c40f80b10012 0x6ee13780290fee 0x2eec26e854316a9 0x1c5c64a83610836) (w 0x1d1c38285410906 0x209c4148a5b12ca 0x494283864d1012 0x3c40f87f70376))) (q (q (w 0x24137802902da 0x1e0a38007019e 0x1fca004c7451095 0x12743a74029849e) (w 0x1dec2778a75092e 0x16ec2cf41bb8f0e 0xc84176424f83f2 0x8c186821b114a)) (q (w 0x1ccc6ad859d0a76 0x1972137c2a30f1a 0x86c45281a10146 0x14ec1378023061a) (w 0x1e343998d5b0b3a 0x292444a40238546 0xee40f988211a5a 0x20242d585ad0746))))))))) (q (q (q (q (q (q (q (q (w 0x1fda051c9650e22 0x25c270426f80e2 0x272c2f6841b0616 0x3d43c6875d0bfe) (w 0xc2c60084e0812f 0x17fc5e5863f09d2 0x7343fb42a381ea 0x207421781d105db)) (q (w 0x25c15185b50146 0x20b440485510202 0x1d743c3877b0e32 0x9ba04bc0070f1a) (w 0x17fc40485ed04fe 0x2c6a190c78d0eba 0x74c3fb855f06c2 0x37a43da81a11bee))) (q (q (w 0x1274250881f1bc2 0x18943118483091a 0x13f427d83310ea2 0x20245e5863f11de) (w 0x1e1c3bd876b0bfe 0x10ba1d6c78d0e66 0x16d4051881d19f6 0x5640018321075a)) (q (w 0x6ec4108097114a 0x20b42ff88250aa2 0x259433487870e32 0x32f42e98597000e) (w 0x1b8c6fb826e812f 0x102c24b849d0b7e 0x1e1c3b58d81075a 0x1c4128829062e)))) (q (q (q (w 0x1502051c82d0bfe 0x16fc17487b511ea 0x109c3e682a30b7a 0x1dec4048d2d01f2) (w 0x120c3c6875d0f0e 0x254076426f9046 0x208448687cd11ea 0x1c443c3877b1012)) (q (w 0x2844b28da10cd6 0x2a0c3cf42a3914a 0x109c4d1881d006e 0x32c01787b50546) (w 0x208c13788a502b2 0x360424182dd0146 0x209404b8829062e 0x1dec3b5882d0bfe))) (q (q (w 0x1c4b286690f0e 0xdc386899e806f 0x1c404882d0bfe 0x36042db8022812f) (w 0x209c04b88290bbe 0x1dac4de80371366 0x2094404878718be 0x8e41685ff000e)) (q (w 0x2bf201bc3f51079 0x2d7416c40978816 0x17140a784288147 0xa8e23a835e84df) (w 0xba605080b109ad 0x28e0518b5d03c9 0x2d74051828b05b5 0xa2e1458b148147))))) (q (q (q (q (w 0xc863538e550351 0x2784467841b07cd 0x1e3439989650e22 0xf1e2438b1e875b) (w 0x11521edc0b11169 0xd9c46743e79762 0x2294050878d0e66 0x29d424180ea89af)) (q (w 0x2bd44ae44e589de 0x19ec4a3871909a2 0x6a227dc4ef0cfa 0x279c1af44fd8552) (w 0x1b344b24501910a 0x2bfa281c81d1092 0x2b340e78609093a 0x13bc53181bb14ea))) (q (q (w 0x15b627786f88a0b 0x34b441085051011 0x20b465e85d30b2e 0x125c77545058046) (w 0x29d452b8405093a 0x34b44168823159a 0x208442488290b2e 0x14144b287111012)) (q (w 0x135c1d6881e8b7b 0x12bc0698540875b 0x2c43f0881f032a 0x209440e83ad0fee) (w 0x29bc05088491a5a 0x259433488091042 0x65601180070b7a 0xeb61f983b513b1)))) (q (q (q (w 0xb7426a84691639 0x1ed41f988b10746 0x20941d6881f014e 0x1c440508d2d1042) (w 0xeb440f461792ca 0x65430b87f70162 0x2124050802f0b7a 0x8c282882914de)) (q (w 0x2084003882d1012 0x125c57f81ce832b 0x336c2778a63093a 0x20b40118821159a) (w 0x347a282c8091a5a 0xf4222865f163e 0x34b440e8c650a4a 0x29bc4248003104e))) (q (q (w 0x259438888091042 0x1fdc569881e8007 0x1b43da87e11452 0x34bc031879f032e) (w 0x20a409a85b70f9a 0x141441180030c9a 0x1dec33487110cd6 0x25946d0802f0ea6)) (q (w 0x209c53788490f0e 0x8c4108d2d032a 0x1c412882d1012 0x1c40e887f68007) (w 0x1c644048101085e 0x87c3fb41958f0e 0x2843f9803d0146 0x654452833702b2)))))) (q (q (q (q (q (w 0x1e1c4b287190cd2 0x35c003882d1012 0x207441180030046 0x65606b89a28147) (w 0x28e00180230146 0x138c40f83a304dd 0x3e43e685070f5e 0x746262880901ea)) (q (w 0x87e21b8a1310d5 0x87c40f84d7124d 0x20740e888a50142 0xc00388250046) (w 0xc01181950146 0x74659587f68147 0x207c24682730162 0x8c001882d18e6))) (q (q (w 0x87e05180070a9e 0x3e427085070f99 0x308c3e6443781ea 0x131407a80f904de) (w 0x20a41e385f484df 0x56401e864d0cbe 0x207c21480af04de 0x2094404881d18e6)) (q (w 0x19a43c3876b098a 0xa8a137c9650e0a 0x138c3da83b311ea 0x106c2188507118e) (w 0x3d407c84370f9a 0x1b840e840f99046 0x9bc639881f01f2 0x19a4382821f1046)))) (q (q (q (w 0xc051854f12ca 0x1c0118809105a 0x1fd40578a3a8007 0x1c44382879106ce) (w 0xd9c448402392ca 0x207c4328855107a 0x11d454540a3801e 0x134c630864281f3)) (q (w 0x2d7c24886dc83a3 0x17140a68043007a 0xf6007881f09aa 0x337445384911679) (w 0x13dc279803d098e 0xd9c4b287110e0a 0xf210fc00f103e 0x9be29283a90796))) (q (q (w 0x11ac1fa802f02b9 0x13c62742a386c2 0xfb41f983611522 0x1b74002895e809f) (w 0x11a4248846702ba 0xeac0578364878f 0x2594388826f16be 0x3c40f878d0e66)) (q (w 0xfec1d583c706cb 0x1ccc334800f103e 0x1c4426981cf0f1a 0x120c3d243ab92ca) (w 0x11c21e5c46f078f 0x120c28843c7878e 0x17141d187a509ba 0x5b41b383c7029a))))) (q (q (q (q (w 0x2594382800f103e 0x354c3f9414d8a0e 0x33741b2803c878f 0x207c246802307f2) (w 0x25943888705001e 0xd842778bac807b 0x2c446a8717005e 0xf440e84030fee)) (q (w 0x208469689650e22 0x208c2468007104a 0xc007881f105a 0x123438b82ec807b) (w 0x2eac40f882d1046 0xbb60018007001e 0x26521b2cd710fe5 0x209c3f9802f036a))) (q (q (w 0xd845108d7107ea 0x20246d087170d66 0x12340a38179104a 0x3c40f882d1046) (w 0xbb420187f7007a 0xeaa01ec0070006 0x8c3268829043e 0x20b440f88211a5a)) (q (w 0x3c40e803d104a 0x18e210fc0070006 0x53441242ed9366 0xf14003881d043e) (w 0x53601e81470006 0xe8c46380f90f69 0xf740af842309d2 0xf4416881f02da)))) (q (q (q (w 0x1c146968821029a 0xc00789650e22 0x150c15640f9800e 0x73c151841b0c72) (w 0x19a441684e90a1a 0x87e3c6873312ca 0x11d455284b70a81 0x207c0b68175043e)) (q (w 0x3c0a68147078a 0xf469680f90c9a 0x87e00380031042 0x15042a189570559) (w 0x106c15184e90c72 0x13c1d184d509a6 0x53440f816d043e 0x1ccc4b287110cd2))) (q (q (w 0x1934414800f0f1a 0x2094696882d01f2 0x1c0018821007a 0x16dc03285da809f) (w 0xe9c20c421f8f3e 0x73c2698385083a 0x1c4429784e917f6 0x17f44a141cf92ca)) (q (w 0x73c2a08483062e 0x153c413821f00b6 0x19344148573009e 0x34b43c3875301f2) (w 0x3c40f816d1042 0x51c00183c5105a 0xf7c01e8007104a 0xc24538404f829a))))))) (q (q (q (q (q (q (w 0x17fc4d988270562 0x20b42a88a8f0bbe 0x141c32689cd1052 0x202401e814d009e) (w 0x1c0a38003078a 0x12ca01ec6490007 0xbcc24f40438086 0x3e60e9869e809f)) (q (w 0x1ef20a6c95d1861 0x120c25a8c2f14ea 0x11fc2158c58839f 0x3e4165421f88f6) (w 0x1f1207cc27f1b52 0xd243d942a397be 0x253c25a802f185e 0x2c4052881f156e))) (q (q (w 0xd261b087c4862f 0xeae0d58b950461 0x87a1e2c41b1389 0x13042614419910a) (w 0x10ae25787e08853 0x110221bc8e3104d 0x106c15289c50566 0x17c42f681b3035a)) (q (w 0x1d5c360875d06e2 0xace058827f0f1a 0x207a220c4f90b35 0x11ae531846789ca) (w 0x11e41538577130d 0x1d7439983130bda 0x2846d0866b0f1a 0x17b422384248627)))) (q (q (q (w 0x13a45cd44758be2 0x1dec2d083a309c6 0x16dc62f89bd0f0e 0x7e444689dc88f3) (w 0x1b0423c830f061a 0x122c30081010f1a 0x7e607a80b11216 0x73c0d888470da5)) (q (w 0xa9c18986590906 0x86c10085ed1c32 0x2b8413f80db0a8a 0x2b43c6875d0e66) (w 0x1220e7c8a5014a 0xb2a024c6570ce2 0xd2a100c7371b62 0x2c40a581b50556))) (q (q (w 0x207a155c00f103e 0x262a186c00f11be 0x562189c27d065e 0x327c334829f0506) (w 0x1b4a141c9651cae 0x23642128443088a 0x7d40eb81a1054a 0x6d41a5892318ce)) (q (w 0x1cb437d84750a8e 0x2b40a78bf50cba 0x1b04080810504fe 0x2602222c78d0eba) (w 0x1fcc10082cb025a 0x80405884448403 0x165c082878d0d82 0x41613f85510fe6))))) (q (q (q (q (w 0xfca070c0e11389 0x152412742019176 0x2b4373836e888b 0x9ec4c4436f8162) (w 0x1b0429b82cb0082 0x14c45ac449f8f1a 0x12ce20d85fd192a 0x10416587930591)) (q (w 0x1ada25bc019036a 0x248c142821904be 0x136a263c14b0696 0x248c00f82190cba) (w 0x136e056814f0696 0xdd44428b090a01 0x12dc0ad44dd86be 0x12de34286c502ae))) (q (q (w 0x11e02386550cdd 0x18e6ca80630695 0x2404369845501cd 0x224c20940e792ca) (w 0x18e0fe80628827 0x28e2280c5ff0375 0x41c59045058846 0x88a083c5c31ce2)) (q (w 0x23c4471833100ba 0x88e2748b6a80bb 0x532286c48d1911 0xd4e1a98847091a) (w 0x151c3968df71a81 0x17b4198841b103e 0x17fc2648653120a 0x3684362827f0aaa)))) (q (q (q (w 0x331a288c78d0eba 0x229a292c7070d8a 0xfc2a580b3094a 0x1b142cb83671c7e) (w 0x12963c687331b42 0x166e41e8cd508a9 0x168a2dec58f06bd 0xf841b3872b0a92)) (q (w 0x123422a86a91bc2 0xf864b2890107fe 0x4b22faca750d51 0x21da30bc3b9140e) (w 0x2fca314c483156e 0x281c3f9463589fe 0x19562db86348c73 0x144c27489cf12e5))) (q (q (w 0x1eda289c9651202 0x2102251cae90946 0x156431246298c52 0x156613f85ff18ce) (w 0x265a32bc4950b25 0xcd43b346638ae6 0x6fe0df87f28cdf 0x1fca0e3c239038d)) (q (w 0x83c3f9420b8416 0x15e11c8056841f 0x84a135c26b0fe5 0x7143f942138472) (w 0x12e02587f2838b 0x162126c24d0fe5 0x9243f940598472 0x7060e087f28493)))))) (q (q (q (q (q (w 0x1fca134c2690fe5 0x16bc3f94247848e 0x19c64db87f28b5f 0x1fca340c87b0fe5) (w 0x8e43bc469b9372 0x1a7e11c87688d3b 0x1fca350c9530fe5 0x303c3f946a797fa)) (q (w 0x1ad660b87f28d53 0x316a35bc2391895 0x30943f946cd8472 0x1ba669487f28dcf) (w 0x1fca376c7430fe5 0x34ac3f946f99836 0x1c3e45c87f28e1b 0x1fca38ac93f0fe5))) (q (q (w 0x1dc3f9472d966a 0x1d0e59387f280ef 0x1fca3a2cdaf0fe5 0x8e46ba474f9be2) (w 0x1d8e58c87f28eaf 0x1fca3b4ce550fe5 0x8e476147799c9e 0x1e9611c89108f27)) (q (w 0x27da096c2390259 0x3b9c3f947af8472 0x1f0e11c8a6a8f7b 0x1fca3ecc2391ce9) (w 0x34fc3f9428f851e 0x1dde11c8776908f 0x3c0a424c23916d1 0x19943f9486b8472)))) (q (q (q (w 0x21c661087f28ccb 0x1fca43bce010fe5 0x301c3f9487b9b06 0xebe1d787f29107) (w 0xb32442c8fd0fe5 0x4c43f942cd8472 0x222660987f28263 0x1fca446ca610fe5)) (q (w 0x33c43f943c98792 0x225667287f29127 0x1fca44ccc630fe5 0xe443f948a99a26) (w 0x22be5db87f28723 0x2b8a3e5c7cb0fe5 0x3643f948b18472 0x22e647d87f281b3))) (q (q (w 0x19121a2c3450fe5 0x1fec3f946458472 0x22ee50287f28ff7 0x1fca22fc45f0fe5) (w 0xf543f9426784ce 0xb3e16787f287ab 0x1fca06ec0dd0fe5 0x2a4c3f9427584ea)) (q (w 0xeee1dd87f2919f 0x1fca276c4ed0fe5 0x8e44eb429b8536 0x173e2e787f291b7) (w 0x1fca26cc4d90fe5 0x320c3f948df9982 0x84611c821091cf 0x1fca0f2c1e50fe5))))) (q (q (q (q (w 0x72c3f942ef85de 0x99613287f28397 0x1fca27ac4f50fe5 0x8e4082425184a2) (w 0x23be70a87f2820b 0x1fca11cc2390bc5 0x9b43f943218642 0x6f60de87f284db)) (q (w 0x207a09ec13d0fe5 0x32bc40c45e3801e 0x18412147f38d0e 0x20660c1806180ca) (w 0x27040fa83310621 0x1b14335875d05c2 0x9fc6d0878d0e9a 0x13ac13b898a91e3))) (q (q (w 0x19463544eb8662 0x23f62478c7c91f7 0x24162a18e710a99 0x1c72488c789103d) (w 0xfd238ec483091e 0xd841d549358aca 0x24de00187dc8757 0x2d220c3c1870131)) (q (w 0x1b6249dc81f0906 0x297c3cf44918922 0x2f1c26e46d98abe 0x18e406183b5127f) (w 0x1234250881f0f6a 0xf244108cdb0a02 0x4443e749438b2e 0x1ed42508cdb0a26)))) (q (q (q (w 0xb2410880a1127e 0x1e1c3b588230ab2 0x1e343ae8da10d8a 0x2082289c1b51012) (w 0x154428087cf825a 0x84449f49538b2e 0xaec28986ad017a 0x12341f38cda8423)) (q (w 0x250c4a98211103e 0x174c49b87870e32 0x84641188250c9e 0x208435680b512f1) (w 0x2f7428085590f9a 0x209432785d30b2e 0x1b143c3876b1046 0x20243c6875d1b42))) (q (q (w 0x246a289c9370576 0x12342fa49438186 0x250c4a9c81f1756 0x207441189370a26) (w 0x22343cf42118422 0x2d7c05086ef080e 0x5b415d8099103a 0x58a289c8250bc6)) (q (w 0x58e07a830f1a1e 0x1a3c344840d0305 0x1e0419883330ea2 0x182c05080b302c6) (w 0xb24162857b0c12 0x12340b6823100f6 0x36843628cc7036a 0x13243e7440d8bc6)))))))) (q (q (q (q (q (q (w 0x1b62264c8090aa2 0x208428d80610c3a 0x1acc0da84c9032a 0x20943c687331b42) (w 0x1a3c34488188993 0x368435983310666 0x261c0fa83108663 0x2d7c01f80b3057e)) (q (w 0xb8419884c9103a 0x19ac663840d05ca 0x144c0da8da10d8a 0x24dc0018809104a) (w 0xfe10885e3091a 0x208a108c6990bb1 0xb1201fc82d007e 0x2d2440f44c98af2))) (q (q (w 0x62c34c87b5092a 0xfa40e845138906 0x1dec410822509f2 0x1f344b287110f0e) (w 0x207c061851483a3 0x7443b687b5092a 0x15642418513133a 0x1b143c3876b163a)) (q (w 0x20243c6875d1b42 0x1a644ce81d087d3 0xfa43568bf10eda 0x24dc01f8809104a) (w 0xfc32688290576 0x37ec696403f905a 0x7463ee86e10d2a 0x202441284a51039)))) (q (q (q (w 0x23642b88c3287d3 0x11ec1b0841b0abe 0x1b1416580a108fe 0x11fe3c687331b42) (w 0x7cc5478d2d01b5 0x319c0d5855104a2 0x94667f8da10d8a 0x14dc537802f15b1)) (q (w 0x11fc25a87b48ab3 0x156416080a508ff 0x1a1413f81d1103e 0x1f74412803f1b42) (w 0x94467f857985ba 0x94640488230fba 0x6263e681890f3d 0x264410890d1ad1))) (q (q (w 0x185c2bdc8231052 0x1e1c3bd82510aa2 0x25943888da10cd6 0x319a128cc971012) (w 0x1b144128579036a 0xcda2bcc8091b42 0xaec3ee881d020a 0x94440488230af2)) (q (w 0x2840268bc2820b 0x105c16587cd0f3e 0x20a441081b5121a 0x6322bcc27f104a) (w 0x4b42bc460b81ea 0x1e1c3bd88090aa2 0x1c446d0866b0d8a 0x208c0828cff12ca))))) (q (q (q (q (w 0x3bec2e1410584a2 0x325a128c5e31042 0x15444048251151e 0x2646454579820a) (w 0x15e430ec8231052 0x170a344c10502da 0x1544096882116c2 0x20940da82cb0142)) (q (w 0x3684362880904fe 0x4142f1816d192e 0xfc32585790d12 0x20840c5845a820b) (w 0x116e40486170132 0x7444108d2d08cd 0x1a143ee8823032a 0x4144118cff1b42))) (q (q (w 0x15e662a8a2088cf 0x119e01f864b08cd 0x185e23388ef192d 0x26420b88d70311) (w 0x202441188291042 0x325c30b8467020a 0x35c4d0898e8313 0x4140968543104a)) (q (w 0x62430bc78d0e66 0x17542af4689992e 0x102c4658b9906c2 0x105c277879f0822) (w 0x20a466d8821036a 0x1ccc3c3877b104a 0x1a2467f855f8f1a 0xfc30c81891046)))) (q (q (q (w 0xfc3258467020a 0x2641e381788313 0x2afc55343c782da 0x1c4441187dd09de) (w 0x23dc410880912ca 0x2640c483c702f2 0xf1e64b818902da 0x6040be804b14cd)) (q (w 0x15e2233c16d1956 0x8fa2bcc12d0a86 0xb2c19786830612 0x2c43b98b3b176a) (w 0x208c3ee84ef0556 0x1e1c3bd8c5f0bc6 0x368433586c50d66 0x208443780c9036a))) (q (q (w 0x6d4252881d0af2 0x41430c88251012 0x1e3439981890bc6 0xf1a155c3c7007e) (w 0x178c1e383e90c2e 0x58a252c1050312 0x9dc53e85f90116 0xa946ad868282c7)) (q (w 0xb1405580b30a96 0x16fc0b182cb1622 0x317c28d86430bfa 0x1ccc33587870ef6) (w 0x1b140da84ef0f1a 0x3d410040ab9b42 0xaec05086ef031a 0x58e02688230bc6)))))) (q (q (q (q (q (w 0xc2c52b83a307dd 0x1b1435982cb0612 0x1ccc4b287111b42 0x23420c6c1b50f1a) (w 0x2084055818d02c6 0x165c41288231052 0x1c442f1816d0c32 0x624082880912ca)) (q (w 0x129415583c7007e 0x178c08283c707d2 0x2ae01f864b0312 0x4164108d2d09c9) (w 0x20820b1c1030dd5 0x19b20c4c8230b96 0x16cc2d683a30b6a 0x1f740588188831b))) (q (q (w 0x1bbc24787008313 0x8063e681870f6a 0xfe01f86490155 0x208c40e81510fb9) (w 0x122c0e981408157 0xdc455881450a62 0x208c3ee80b10e2e 0x1dec43780c90bc6)) (q (w 0x9fc6d086c50f0e 0x34b427785028283 0x51641187dd1042 0x1f720a8c0150f3d) (w 0x23bc3ee42a58792 0xc2622f87dc8557 0x208c410848d0be5 0xf1e2aa830b905a)))) (q (q (q (w 0xaac40f83df007e 0x33c184803f019e 0x3abc3da42ab807e 0x325a1f4c7cd0613) (w 0x239c61f42ab8556 0xfc06787dc87df 0x129601f82cf08bf 0x26440e83911421)) (q (w 0x207c3be87b5031e 0x140e414882d04fe 0x1294155845f1012 0x117c0b6861c8557) (w 0x3c28144a58556 0x2024252845f0556 0x36a475786ee8557 0x123431387750d8a))) (q (q (w 0xaec167881f0bfe 0x129475786ac894b 0x207a252c82d0576 0x12943e682cf0a1a) (w 0x202401f882d1046 0x1bbc1a644a588be 0xd362f182bb1d5e 0x140e2ec839102f9)) (q (w 0x1294404827f069a 0x1934155434d88be 0xee475242ab869a 0x5465c434d87ce) (w 0x10141f3830a88bf 0x20a4411882d192e 0x207c22f835487cf 0x208c487871907ce))))) (q (q (q (w 0x33c3ee8555105a 0x288a1aac809007e 0x144432988210836 0xd5413f87dd0b2e) (w 0x20243c6875d105a 0x20821aac03f019e 0x194c29684e915a2 0xd543e682bd07fa)) (q (w 0x9fc416878d0eba 0x17fc47842bd9012 0x165c4118355891a 0x6cc32e43e78bc6) (w 0x1b2c165872b03f6 0x20842348547084e 0x144432988f10bda 0x1b143ae83e70bfe))) (q (q (w 0x243c6d0878d0ef6 0x165c404882d04fe 0x178c01f82ab0aaa 0x120c09942bd857a) (w 0x194c47886d10836 0xfc2aa85970bfe 0x2024487876b04fe 0x207a099c78d0eba)) (w 0x15542cb813306aa 0x1f7441688090556 0x4ce411803f019e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2140065535520910950406),(1,16644522015),(3,136354945515551),(4,70730425570698803507068954),(6,7261360160768925175141195976376392),(7,1761313),(10,118208171581585),(11,436881602803654685),(13,747734221765796391423100370950),(16,58830448975883),(17,36574249258400280969076767),(18,968387732626915470),(20,792727002435403815),(21,102816619053134),(25,2332729673507765141262236626706454),(27,1117001568769474638),(28,5973401625),(30,16174759967),(31,129208052826167),(33,10551893424771143294983),(35,2877827192284610904070),(36,4169401035111987757062),(37,87420906364974),(39,136903627563189),(40,69823362131476081516896302),(41,932345738648887327),(43,113259362508847),(44,113260302032943),(46,21344475568940193089567645228682122330983071164872064349061137),(48,1360112928539549713),(49,91277847448039477437915153),(52,15503646766),(54,68009715026031669142495374),(55,127005874872366),(56,126456119107681),(57,67706339863979995392180257),(59,7637744759774160945198),(61,66528238829624),(75,1837530776884420695),(76,113810192195630),(78,527419283112039371703518355489),(79,968376734893424754),(81,5030607102133806601611902011580447),(84,101716906573991),(85,67707446668594175959031840),(95,118209782210674),(98,8523409192380924551282),(103,1117021915707818015),(104,71032878373021100350234738),(105,995415378846400626),(106,123323420545412667009138713),(107,129207314276466),(108,8670811982342277775406),(109,517946396431958042),(110,118210050646062),(111,131953543487632),(112,581898014790398278840720031775),(113,510087517951515250858572800078),(114,118210050842783),(115,8523328073703642333216),(117,65289926773522866186215450),(119,65288783350142316842197135),(123,123623216985036756825120782),(124,6287831734170838832583886128627718),(127,9150566931048664883227),(130,8043748792318340366367),(131,7504776311600451459777818459037702),(132,842273745968218226),(133,282277532887434866873424109578),(144,136354610241650),(146,86871888511009),(147,14020070494798304485403),(149,7626485627525516440347943625228360),(150,8670987648569691291695),(151,195611453197918226425913270294),(152,1085494515199189038),(153,9150643529630155169847),(154,114860719424477891580616733),(156,8523219964218478682138),(158,70730683775565250262343726),(160,554644894597461671141515386913),(162,67707889606679159571439648),(166,106394327545140722933628960),(168,118208171581456),(169,12618554848791562485782),(170,517964540790104090),(171,1288047087694594070),(172,1288047087694594062),(173,1288047087694561294),(174,1288046537603203086),(175,12765664862997775466522),(176,1058448727105191982),(177,262470794490301177482996604955),(183,86871888822305),(184,86871888756769),(185,102814739865633),(186,86871620321313),(187,3579078225697653907481),(188,123155906691105),(189,1013428677844263113),(190,123155772538913),(191,123157584412705),(192,123155504037921),(195,932332544577445934),(196,554663029886708449526910738464),(198,71032730596343301026758716),(202,129207314800754),(208,222104838832168),(215,3800263492206267260938),(216,13208413748962376736809),(221,36574286192429072042909728),(222,8523382166934332252206),(223,100616656707630),(224,127004935774254),(226,127005875298350),(227,100066833784879),(228,1008892088773951521),(229,70730646787499310839873582),(230,136354878382177),(231,167636615139593080950309778860582014949032569692479514),(232,708172734500929679620015841312),(234,571994494771501847447356047391),(238,12765664862997775097882),(241,1058472921126355058),(242,833264898251276334),(244,981870488794849340),(245,1540279456911400982),(246,104579720988286314479280154),(247,136355549880457),(252,2442086786775935095271995637090824382457307163),(256,281784042972629037093279707874683187888156),(257,2140029502325308604422),(258,1116976276310638614),(260,102815948431406),(261,129204227498030),(263,129205167022126),(264,8264862008383701647393),(265,128654404575279),(266,1058472920723677298),(267,1558330689328922698),(270,7342497225312352008643822783381510),(271,8523382169133892862102),(272,16711794785),(273,120407194484829),(274,119857236893723),(275,132503030603822),(276,91282754466637057448337422),(277,10551947481160811274251),(279,1630414673122517034),(280,66527433523256),(281,11437229051168694591495),(282,544988887400505376),(283,8892389092256384262289),(284,71032915284523648157630511),(287,1360118426701742121),(288,1360113478899417102),(289,1360113478899384334),(290,1360112928808026126),(291,97318256042030),(292,97318255845422),(293,4766938251352618808998129379844128),(294,94019452526638),(295,1630361895557357613),(296,8043492048104367513633),(297,96768432914478),(298,6862891420187701469210),(299,123709756686493),(304,4169428061659701960721),(305,4132304886632550826000),(306,8264938577274283081761),(307,8892366574258851520558),(308,97318121644078),(309,132503030800430),(310,596757828733772537927501488174),(311,7018013336695551142553788138905626),(313,66192267688615845080326166),(314,614088081851533394453029871662),(316,4169446078257771700255),(321,282282669899700414925699801114),(323,842273747780182166),(324,100617327837352),(325,824258247879999602),(327,6936818037214422122542),(328,12148170866),(330,111834272426527470155358258),(331,12282388594),(332,12550824050),(333,8671005645374336647214),(337,69823103431138356519755798),(338,120410415153182),(340,115461137539186),(342,1117016966630621298),(343,1396214294466838550),(344,1053968764427460658),(345,39050514736427039979787215294714732575),(348,118761685950623),(350,9150666053675605975095),(354,1396146674501828646),(355,8523382169683648700569),(356,1396146674501730326),(357,1396146124410372118),(358,1053962723153895471),(359,8523364123388563275808),(361,940943845724080294948726726754),(363,109412029908202684592807978),(372,8080367521303252688919),(373,66195440645704412119392298),(374,108207716346633456483983430),(375,579412155465537102289748353046),(382,136901614207129),(383,1116996623853338792),(384,9150638968851158327395),(385,120410080493651),(388,10671595544),(389,614085967374745421759193399328),(390,4464621029226963197985),(392,1414163272303001642),(393,517972784979550255),(394,284754017687187867269845041178),(395,389324404664698830578083149166215768039447),(396,1013430872706261081),(400,8670793972341076508718),(408,1237373078465157399831206424723480),(411,355810211233259546),(414,1035946125620879474),(415,517963990832963606),(416,517972787932479526),(418,1085496714423746606),(419,886401642377635721902182293551),(420,932284157676216342),(421,463901001343385614),(422,871580820572192237172778868768),(423,14206428078128464511811598),(424,113643491678320666228826199),(425,7140022271288687837966529754488864),(427,517972787932028935),(429,311),(433,4243233072146943696927),(434,113812742217774),(437,12322888955435275247623),(439,23576710133417695275835402),(440,93695994163116321102151711),(441,1117021915708088434),(447,842268248410013742),(448,9150666051479267647654),(449,424),(456,87421443252270),(458,121510599188622),(459,9150666051479267508390),(461,1040455773166624969),(462,55616786528941771532173456),(463,120411020517529),(464,1080993118353334442),(466,8523409193480704614602),(469,8522940745992001486887),(470,8670983142771040370830),(471,8670987630975223283758),(472,126037084249175721389563930),(475,1058472921126363343),(477,1085494515131858990),(478,1053962723422486682),(479,65289410557456870878118033),(482,1058466322848104531),(483,614088083216754554153208496160),(484,120410416078894),(485,846818997028947997464743002134),(486,199018786078797),(487,1010267275345448851108805279782),(489,1693419988063158360),(490,596757828733772546724601143342),(491,75264155662188648540119154),(492,1121523314097201198),(493,846787560677709626745616261151),(494,8043618148896148742175),(496,2454453844713153936413725003431968),(500,10670538776),(503,72543814246051717311578158),(504,113812741644303),(513,136354878718135),(518,26420860842832211546966486843767660574),(521,7261384920476626684954891247730705),(524,8523382168583398432918),(532,74962071826276326110314610),(533,8302012232489628852247),(534,747785607533313106172325617711),(535,15054128497742792220704),(536,120410819158130),(538,14295916658),(539,11142887295272188502030),(541,14430134386),(542,14698569842),(543,539807449250148082442568892531),(544,409872650027286557),(546,109420847483397314911363117),(550,136904231731344),(551,136905305473168),(552,72544183262030423676157994),(553,1058466322848481437),(554,12987052816778924843040),(556,136355885293757),(557,517286693199902677753531910207390085963822),(558,1058472920723611805),(560,9150580435250074361887),(561,73752592536779443454320793),(563,1008926723724918817),(565,3579078210303484485658),(566,1540279456911474758),(567,1540279456911474710),(568,1540279456911376406),(569,1540278906820018198),(570,111838108831314865575084082),(572,36390740172831102361783388209915953194),(575,5050852361140989566391968971669528),(580,1053962723153895575),(584,36573289955647005005004806),(585,1974392),(588,8302021233648617103513),(589,38219726894767858523100628846864089120),(591,19109822793423367188100046196108943382),(593,56829162284100301369451494536578220087),(595,1080990919330308294),(596,569518312129322200471960215577),(597,708172733762614003680923615263),(598,36574212297355938035589142),(600,136903762043084),(601,56829466532602900906766336955311726623),(603,8782565639842110285384908540207126),(606,127008291610783),(607,136903761952921),(608,1117015867454570701),(609,1058472920589369458),(611,155187536750620208121331455836306624733211),(612,93700089475438910080737318),(614,111829881506892948152139803),(615,1558296054712647754),(616,1558296054712647706),(617,1558296054712582170),(618,1558295504352788506),(619,5030490702218178994472247483424794),(620,581897712522198550910600110126),(621,262474420308425731350280232983),(622,968390482010407065),(626,7932536850888888934426),(629,114861308819568322664587309),(630,6899838974626769027118),(634,97316510761006),(637,86748360332894614919053338),(638,945857638117474418),(640,36574249298940924623806496),(641,1008893738174758945),(642,517967289569173578),(647,1035941169899167766),(649,8301750991829834023001),(650,986407080079573106),(651,1035928531555762223),(654,871584748658485019619367772192),(655,128655343083563),(656,11437526291494759424041),(657,109412029935226482185691215),(658,103669853607938883508887577),(659,12765628834200420605963),(660,100949106358957323512569887),(661,120408805466145),(665,8855495628299160141870),(667,17594266599438),(668,6936818032816577257612),(669,517973337956999210),(671,1035945567341592590),(678,129208120270962),(680,15436898419),(681,15705333875),(683,856725236946700783730016108570),(684,8670901992204095709206),(685,113652235457531251960594505),(687,326709291971057590087742969164677073199136),(688,86442144147048117584379915),(694,512550096709821963447423983638),(701,517286693199915056549203599770946195906606),(702,544998783407841367),(703,7626800098753644282063944331755574),(708,1121523315976626377),(710,123704722202671),(712,284757040001714396291079405574),(713,4464630028179209642009),(714,1292586425476907040),(716,126034796857422979273547858),(717,871584749101432031530571120672),(721,58830449360938),(722,1058472919313989746),(727,8670987641972487200814),(734,1085495617529675945),(736,554663028300166861996138160150),(737,4243161012352003268634),(738,463918595677175822),(740,1058458625931321514),(742,1396207697464320022),(743,8892384613397848989742),(748,123155772473377),(750,69521130730622216419066004),(751,1117024664687632444),(753,704545),(755,34156139364758386114945066),(756,2878011856362074660874),(761,284757040223115862520848039968),(762,34457964923731832398725152),(763,134155586650226),(764,134154512908402),(765,70730646877534465519370282),(768,66193153172863779785138198),(773,7637668202979213320219),(775,136905641074802),(776,1121520563573293170),(777,9150643533480057020530),(778,113652309244507547402813528),(783,63779258458189),(784,12765556771658379026443),(788,9150593980686123450457),(790,1085496717980688557),(791,120410819068061),(793,8486511163792654278743),(794,1711427238538731549),(796,113813010767918),(797,517976086736068650),(802,11142482000992471924750),(803,1017933926738837618),(808,26105430022),(809,1666398390298755122),(810,14020034461607534223389),(811,544998782669348889),(812,213308745809960),(813,4206118886174890491944),(814,27179171846),(815,27447607302),(816,224853617901608),(817,36574175471421784959795225),(818,8892389088407757897774),(819,3481903),(820,3514655),(821,3547451),(823,297140974714950986839901052957),(824,103915459821614),(825,287),(826,108202698242195238399959087),(827,96768164479022),(828,6288294709540321106910483858055195),(829,3383583),(832,113813010653230),(833,4427475311459307946008),(834,3547423),(838,3318049),(840,218256548134952),(841,220455571390504),(842,10551929453568162258958),(843,3187043),(845,93469830922286),(846,128657021952047),(847,126457998663727),(848,1085494517078237230),(849,17531343052985563827470346),(851,1058459725644046382),(852,1035927981263011886),(853,1117012564825235516),(854,136351656902713),(855,846779544954421390),(856,12282405017),(857,3547439),(858,113812742332462),(859,1040455772025569327),(860,8855473049823051710520),(861,168778189234191),(862,168780672630856),(863,614085967375191324302462369824),(864,3449143),(865,16624574865262352122691598),(866,3547447),(867,1085481321059459118),(868,1058470170803527726),(870,8523413693780991590447),(871,9150593986729276547159),(873,53332488683552),(874,109411956121219791879364655),(875,3285347),(877,65893319875754501448589363),(878,27506272503542194532073478),(879,222656742391880),(880,10551929453568162258970),(881,224306009833544),(882,11585037195888474431514),(883,1040428282355720238),(884,132503232192558),(886,101716235460654),(887,100065759387671),(888,3481935),(889,3514703),(890,123709622419609),(891,3187027),(892,8670987648019868377134),(894,4685749180932399450771056817864735),(895,123707340349597),(898,3514711),(900,71032767710572707816292511),(901,27808651527870649867649038),(902,1085496717980573742),(903,1058448727910498350),(904,3514715),(906,932332544376094766),(907,396364600662482975),(909,15167873138),(910,1040445319886348313),(911,36573990976962201026789408),(912,1824024375511933004),(914,27506272499040244306853919),(915,1414180314733232157),(916,103366643671154),(918,932346290217672750),(919,16175120567),(920,134153036587122),(921,3449191),(922,3481959),(923,355810211233259542),(925,33853797224871843798065196),(928,8375664083211111284851),(929,70730646931632093517832238),(930,103366643785774),(931,3481963),(932,12322780866295170981919),(933,136354609979506),(934,66528171720760),(935,1085494518957285422),(936,36573880323514957748928556),(938,136351858401432),(939,8707921672960638025775),(940,127008760971335),(941,747785607533313108377456795690),(942,3449203),(943,93469629595694),(944,842273747042017394),(945,9187537021624724111406),(947,36272091640008665385730100),(948,824251650273296430),(951,102816753819802),(952,1053963823470993606),(955,1053945129088532527),(956,842268247806033966),(958,544983387359035417),(959,8892389116447921987698),(961,15533140412437671641110),(963,413),(964,12765664863547799822362),(965,7785513052),(966,420),(967,70729761325728686972256298),(968,4243215057748501389391),(969,1035946124346056751),(970,8264825971336050040848),(971,846825948315481241548315213846),(976,544988887333396512),(977,871584749101432061770966245408),(978,1035928530347876399),(979,69521499588920504027045927),(980,747788327911460538984306098190),(981,4464630029828141572125),(982,74962256293718162583183510),(983,1035930730914562095),(984,74961444416261848979669079),(988,963870386419859479),(990,1058448729051447342),(992,8634085150470546735193),(993,126455716831279),(994,932353976664580118),(997,1080993118353317934),(1000,26297162157928485549760526),(1002,846816880043695580120248672326),(1003,72543814300093258337083419),(1004,126455045496879),(1008,83566574952471),(1014,7018293144695921463842028973703194),(1016,61057653792539602598674478),(1017,10662731543242737508390),(1018,103367400792108542871592982),(1021,571994192503022838055887429655),(1029,1017933926604423282),(1030,1040445321497026649),(1033,8634112156672665083962),(1045,109416273159295822887477290),(1053,7505070978810781986970028349177906),(1055,8043744286519219970071),(1056,1117015867252736089),(1057,8486511197880870289497),(1058,2914833287466285522969),(1059,1121523315976249390),(1060,1053945127477592111),(1065,10551893420373096783894),(1069,34155733423769634547515398),(1073,19109721485375612037220242445979303946),(1077,8633846428353745231919),(1079,123155906756641),(1080,8597218666330316947502),(1081,481935193209544730),(1082,11142342353119804121105),(1083,720663361889640494),(1084,1085497266058690729),(1085,129205234262062),(1086,2941215),(1087,842273746773524594),(1088,579421831557859770564293869599),(1089,1058449279075696686),(1090,932333094467485742),(1091,6368825186185023938097789209231366),(1092,1044962122310950958),(1093,13872496542763753201752),(1095,12987052816778588848157),(1096,68006320514335243818508319),(1097,1040432681274515502),(1098,1058448727440736302),(1099,4464630029828477116445),(1100,1040455770146414638),(1101,470998320466051795553780915749505871372314),(1102,100615985537169),(1103,806229552631603247),(1104,1080950781651984414),(1105,3099395317540793450536),(1106,17594266632214),(1107,47834259308566),(1108,8486434619096227373102),(1109,127008023109834),(1110,8634112177563386011744),(1111,1058448727104962606),(1112,8670987641972487307311),(1113,86441110935733452277014553),(1114,103367622153040725921095702),(1115,129206509478030),(1116,716157013214765102),(1117,74962256293718159294316590),(1118,846779546565165170),(1119,1053968764359983142),(1120,113813010628679),(1121,13892698183),(1122,10738720910),(1123,12618117929806504124441),(1124,1121523315909517519),(1126,13892116495),(1127,71032915230454062202634286),(1128,9664602209),(1129,1017916332539568242),(1130,247715023680618510),(1131,62678270173213),(1132,63779392602162),(1133,927842139223859247),(1134,120960977617055),(1135,1040432129907769390),(1136,1040440377856114857),(1137,11142315338119512449038),(1138,1116994972639191132),(1139,716158662750642222),(1140,968374535870169230),(1141,1035948325181448397),(1142,11437526309087280939033),(1143,1058466322848145454),(1145,10551974489564368805902),(1146,88521223381088),(1147,113809185431598),(1148,36574249231379233027620896),(1149,11142315338119445225489),(1150,74961444114490435496763417),(1151,102815746965618),(1152,3514721),(1153,3383643),(1154,916146661986501892092209881143),(1155,4543715363933145492492729298616464),(1156,3416379),(1157,66194370657973198062354454),(1158,114860719424482289627127837),(1160,12766110732555360362522),(1161,124259109585010),(1162,391843406298734618),(1163,3449175),(1164,111611974221965),(1165,1035946125620854898),(1166,10551893420373029634070),(1167,1292563332980850710),(1168,74962034734607802572284018),(1169,463901001410535438),(1170,136355885252797),(1171,100061396852759),(1172,9150593984536427307062),(1173,12655011423452152913952),(1174,3416445),(1175,213310893555784),(1176,102815075917977),(1177,108203325485551235583762470),(1178,1049465720663236750),(1179,16644522142),(1180,486447589735653418),(1181,87418825547862),(1182,96768433111086),(1183,7933032308978427805810),(1184,118210050654367),(1186,48362382970945260535201806),(1187,3416411),(1188,118761685704818),(1189,225331384349017657608155389958),(1190,1058472920119394418),(1191,127008023109774),(1192,108203104070562660382826534),(1193,569517103203227865716364009504),(1194,136899802136609),(1196,2454411749915450809171218067087383),(1198,1585320401255989280),(1199,13208413754460270542886),(1200,842273747041992818),(1201,8633787858466026315806),(1202,428),(1203,1008926173902381086),(1204,569514684466311517818929283094),(1206,14430150809),(1208,102816686727321),(1209,123159933321309),(1210,129206173802669),(1211,86441553801710807428620317),(1212,986375740105891990),(1213,968376734893449369),(1214,927828387811295254),(1215,981863891188064346),(1218,62129588371516),(1219,234211372563513350),(1220,3947837444795876573190),(1221,481918149437308975),(1222,12618117929805699014681),(1223,13208332681418425950255),(1224,1116979576859156510),(1225,3416435),(1229,116004315774998),(1230,12483526717),(1231,8634112154473709068347),(1233,129207314800782),(1234,131955220553745),(1235,1080987068086222902),(1236,1080987066475610142),(1237,1085494518957596873),(1238,120410617757855),(1239,120410953302203),(1240,1053962723153674399),(1241,128658296430691),(1242,120960977617083),(1245,13355951674954057736271),(1246,3416427),(1247,13355960682153647882282),(1250,1058466323049865370),(1251,7416487435123968778406),(1252,113810124955694),(1253,63779392733266),(1255,129207382008015),(1257,123709756620959),(1262,63779258589244),(1264,1035946125889749142),(1265,1053875302113337370),(1266,121510599155912),(1269,118210788810902),(1270,1121496924475826326),(1271,1121520564580032626),(1272,108207494967663784778072111),(1276,1058469622188712090),(1278,118761685475478),(1281,123709890977992),(1284,130307833036989),(1285,846820507706706249576388157522),(1286,120407194779790),(1287,4243233054552609906714),(1288,9664602191),(1290,16107307087),(1292,15100452979),(1293,1040451924674601102),(1294,1013431422864801934),(1295,123707608785049),(1296,129207314800838),(1299,120410617782426),(1301,124257364795506),(1303,8892371075658583056529),(1304,103366643630194),(1305,66528171753532),(1307,481935743771099215),(1308,53332421525578),(1311,26296202859679909463449614),(1312,1058466322378367130),(1313,7505387856700126030729720984199195),(1314,1630365194696540234),(1318,1630414672786972714),(1319,134702725243050),(1320,87421711687822),(1321,118211594076249),(1322,1040449725517127830),(1323,1558298803491651610),(1326,3911061066183834943494),(1330,1117016964482875506),(1332,1085494518957400233),(1334,1053962173465329862),(1336,508965588342104106),(1337,53332219789341),(1338,53332421574688),(1340,129204025581643),(1341,4280131067192793563168),(1343,517972787932512298),(1344,26391433527334),(1345,1013430876934185105),(1347,9187518983037898793074),(1350,71946777681972486200700469567958466566),(1351,1080993118353580239),(1354,14161477815),(1355,842274297670320242),(1356,297140974715081602774772285492),(1359,103366957998188231465033759),(1360,1121511768487010418),(1361,1058472370632253645),(1365,8486430115495793778730),(1366,10469777501),(1367,891425031574052344718489616454),(1368,11437373169657520209951),(1369,343),(1371,127008090284239),(1372,109962371203209),(1373,9150580471538992431218),(1374,1040455773099507878),(1375,13892698187),(1377,8855491117553982603323),(1378,3210111814629971255306),(1381,240187873930778819719017537562),(1383,986406526230118514),(1385,1053960524197716082),(1386,1040449725315407986),(1387,986406526565662834),(1389,1058466321506164850),(1390,124259512311922),(1391,532359555005559852862892752910),(1394,16375799922),(1395,1080993118353457354),(1396,12618009843415447429145),(1397,27506272508047443628711942),(1398,198467486580808),(1399,534850550051423518200377278608),(1400,1058472919582457970),(1401,3763487111394866839558),(1403,50033282244637),(1406,1837521980254511180),(1407,4206245004558790656072),(1408,931039717331005828323848421448),(1410,981897976048525402),(1411,14020070494803673833564),(1415,120960977617053),(1417,8634112174271495790734),(1419,120960977428594),(1422,544997684231733304),(1424,222108463186019),(1425,1085496717980950733),(1426,198465338834984),(1429,124259512279154),(1430,123155906789409),(1431,103366643654770),(1433,129207717552333),(1435,129207784661197),(1436,123709823385689),(1437,11437373169657520111647),(1439,846779546565058674),(1445,842274846687944858),(1446,121510733349021),(1448,1085496717980852429),(1449,1121523315976560841),(1451,12617998506),(1452,63779258589276),(1453,102816619479190),(1458,130306826453197),(1462,48384350765078),(1464,932332544577454225),(1465,13893156939),(1466,1121523315238363340),(1467,1044962122311327951),(1468,932333094467485841),(1469,1058466323519627468),(1470,1040451924875927757),(1471,120960977592525),(1472,8264961050187745640480),(1474,1396198901304148006),(1475,986399382491603098),(1476,1666395090622799925),(1477,1121511768352768114),(1478,127007486197961),(1479,1058472920723677391),(1483,120409074098346),(1484,940870701837821535947617566792),(1486,940870701837844062742384443481),(1487,1058473471284396146),(1488,1121520566325100658),(1489,8154429267762761384050),(1490,124259243876466),(1493,126458200178759),(1495,129208119681138),(1497,120960977641626),(1500,127008023109787),(1502,12618009843414642122777),(1508,100616052662426),(1509,66528171884636),(1510,100616455315570),(1512,120960977658043),(1513,127008761110697),(1514,824246703410585742),(1515,1711431637256331309),(1517,72544220164525770350887084),(1518,544998783340470301),(1519,8523328116583991533599),(1520,120408805474463),(1521,1080977172481187894),(1522,1040451924875927735),(1523,1013428126947156118),(1524,1080987069697146934),(1525,103916399558813),(1526,8080642292014457733263),(1532,1824007878944710662),(1533,123709890822301),(1535,102816485294234),(1537,63473070155292609173970966),(1538,1058462474557784262),(1540,129207314800791),(1541,69823436008529866393845783),(1542,120407194804366),(1544,124807925784691),(1546,1013412731167154318),(1548,8670987648019868508330),(1551,119857237205085),(1555,11585037213481465929757),(1556,409845160357371918),(1557,1040448076048335047),(1558,986407629500252314),(1559,8043600154838469697559),(1560,1080983771161567322),(1562,103915862720668),(1563,103915862761628),(1565,119302850756630),(1566,8302021240799134081227),(1567,131956429406352),(1568,8855495628300300992587),(1569,8634112154473641828406),(1570,986406529988247702),(1572,8670960626971792859293),(1574,1630427866859126826),(1576,1040455773166624934),(1579,1058472921126330575),(1582,1666447868322136114),(1583,416),(1590,1666430276538884178),(1591,8523382168583801094294),(1592,614085967264501865862002835606),(1593,124259512541298),(1594,120410684514446),(1596,12349530278),(1597,72543592885088743304986653),(1600,1414162722278776874),(1602,8523382164185217736858),(1605,13825351777),(1606,15034073201),(1607,15033311311),(1610,12617969311018801094687),(1611,16107962574),(1613,1080987069696950302),(1615,481918149437284378),(1617,1080977170870575134),(1618,113260301246479),(1619,20065632262),(1620,986391134678106271),(1622,1013430876934217881),(1625,129205167038621),(1626,1008921775722152029),(1627,6936868843000473018281953585455155),(1628,16107962512),(1629,8855491060922825105507),(1630,1974368),(1631,132499272048727),(1633,102815008759950),(1634,1058472920454783090),(1635,93696215596118192817561625),(1636,136901479833714),(1638,15034073105),(1639,15034073232),(1640,64987511270063823201181838),(1641,7933045805483725889684),(1642,981897974974750798),(1644,120410080772283),(1645,119853277708320),(1647,27808651527870649867649046),(1649,1058448728715903022),(1651,1841998088198283274),(1653,13825605729),(1658,1080987068354658362),(1659,1013397337601654926),(1660,9187519004480523329721),(1662,990912328974418034),(1663,16107815009),(1664,16711942350),(1666,1053944578527313966),(1667,1117012564825276509),(1668,118208171557006),(1669,716158662683533454),(1670,508965587872505898),(1672,986375740105891982),(1675,16107307105),(1676,124258908258418),(1679,1843312),(1680,1288114707726852110),(1683,1080992564033462302),(1686,119859249930267),(1687,13577348635934797389872),(1688,544998784078979163),(1689,11585609222867453886511),(1690,20106541055307373028807192243696033815),(1692,13355929156955920621615),(1697,1396198901371297830),(1698,132501755133982),(1701,1558295504352813130),(1703,7261716728910819167369514036420638),(1710,1080992567254687822),(1712,1116992770998689846),(1713,103916131229846),(1714,100616052662429),(1715,725166961718075489),(1718,1630365194696540202),(1721,824246703410593945),(1723,100616052662414),(1724,1080993118353195178),(1725,2039904),(1726,100615985512590),(1727,132501755527201),(1728,13872496542763753201720),(1734,990912328102273181),(1738,91277847448039477437923375),(1740,103367622207080622914215958),(1742,118209849516210),(1744,432),(1748,11437499272096421175318),(1753,101167352160422),(1755,118761685925911),(1769,131951059410991),(1770,1080992568462647392),(1772,13355951674954057474095),(1775,14497276083),(1776,222657614946376),(1777,846779545021571226),(1779,1080993118353178669),(1780,224306882388040),(1785,12550840477),(1787,1842038771873669164),(1791,13356375013869389955087),(1794,1040456322385240206),(1798,1751932692720738310),(1803,123709756661965),(1804,1751930493697449994),(1805,222654258995215),(1809,981886983817895994),(1811,113813010768017),(1812,111829881547431942942285874),(1813,3431468238265322127366),(1815,1040451924875927702),(1819,842272098311438490),(1821,1711431636585504828),(1823,108202661326189092844003375),(1824,65288746528713412862705809),(1829,83569393999959),(1838,118209782366374),(1847,75263491412736369298186390),(1851,12765561280206010277919),(1854,16107962447),(1862,83569393541151),(1866,911196413097220790224933363760),(1867,114856808354500720858873916),(1869,9150666051479267893455),(1872,14905478146905801613352),(1876,13577348635934730281008),(1877,1053955570086527073),(1879,10671595673),(1891,1080987069697179706),(1893,102815008759953),(1894,116010759012502),(1895,16644964449),(1899,103366643867802),(1900,932332543637594209),(1902,824246153319227537),(1903,6789108968389319205000),(1905,945838393240854617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ce099864d0579 0xb2a155c111170d 0x1ada15ec0b30366 0xd56050847106c2) (w 0x5ac1268c1915e1 0x233c3098abd0116 0x33145d781210352 0xf9e2a6870d0e9e)) (q (w 0xf9c327812103c5 0x28448543e78a9a 0x35c088816b07fb 0x12345398cdb0f9a) (w 0x1f74662881f1046 0x20b401f8133019e 0x117e1b981e2884f 0x109e099803f084e))) (q (q (w 0x368403d86c50991 0x6ac2b88b9e80f7 0x1ee2a6807b0462 0x208446b80950f99) (w 0x1ab41aa80ed06e6 0x1234382807b05ba 0x2024416882312ca 0xf9c2f1816d0a9a)) (q (w 0x3c21480cf0fba 0x4cc15d803f084e 0x1ee01f813308be 0x2082067c4830da5) (w 0x4ce01f8809120a 0x1d742f686db1395 0x323c07143558f1a 0x2e441480c30c5e)))) (q (q (q (w 0x1624258835f043e 0x2ac40440e3951e 0x3d41f7899c8157 0x3b1c13f80db0622) (w 0x35e40f98a8f0156 0x3684335881f0c92 0x2741af40ab80f6 0xc440088823065a)) (q (w 0xbec04d84bf01e6 0x21bc596881d04fe 0x5b4233880902f2 0x2a3c6d0866b0156) (w 0x211c0d480e303e6 0x19246bc85d10eae 0x2cdc15d803f00f6 0x17c407a83028137))) (q (q (w 0x1e343ae827f01b6 0x18dc2b18476813b 0x17c416e85fd0836 0x150c13f8da90bda) (w 0x1e343ae8da10d8a 0x7cc04e88088157 0x150c64b83b90b62 0x46c38a409d8136)) (q (w 0x19242e8809c81b7 0x9fc40440e380f6 0x106c3c6875d0be2 0x26c2a1809d16ca) (w 0x26e03d864901c6 0x2764088505101d 0x15ec6d0868503a1 0x368433587870ef6))))) (q (q (q (q (w 0x942071c9650e22 0x746071816d0132 0x17f431b856307d9 0x150c25f82fd06aa) (w 0xe8c57485ab0f66 0x2044407809d0846 0x26c4b2870503a2 0xfc5ba881f0ba2)) (q (w 0x36dc055409d80f6 0x150c2f8841b0962 0x2ae3c6875d04fe 0xfc0558133103d) (w 0x2f6c03d878d0eba 0x27604e809b1d8e 0x207c3ee81051045 0x22ac01f40ab81c6))) (q (q (w 0x1a9c0558cf481c7 0x18e2055c09b013a 0x2ae04e80ab076a 0x5e40c081870bb1) (w 0x27604e86a70156 0x1f7441184ef07b9 0x89457483088157 0x208c41085c30846)) (q (w 0x61e4b287050267 0x156204ec09d192d 0xfc15d87dd062e 0x202403d8da10d0a) (w 0x1ed40268d0a83a3 0x105c38e87cd0f3e 0x20a44108cdb0e4e 0x202413f8da10cd6)))) (q (q (q (w 0x74601f882303a2 0x1d7415e81071041 0x178c6d0878d0d8a 0x165c0e8880904fe) (w 0x325c083c03f0aaa 0x1ec324809b013a 0xb3c099881e8137 0x5c08a87cc813b)) (q (w 0x208c152827f01c2 0x17245ba881f1012 0x82c03d803f0772 0xed407140178136) (w 0x26e03d803f16ea 0x62421184410401 0x9fc277809b103e 0xaec40488231042))) (q (q (w 0x46c1e24017802e 0xacc3ae87dd0be2 0x9fc09685430f1a 0x20245c7881f0137) (w 0x192401f8017020e 0x1ec3248c9700f6 0x38622e8b2c802f 0x5b4404809b0132)) (q (w 0x325c01f80170bc6 0x94204dc07b0c92 0x5c2f18809030e 0x5e03d864b0136) (w 0x1e7a04dc4351741 0x20842b6841711ee 0xd7a071c8231052 0x1d8c04d86110b5e)))))) (q (q (q (q (q (w 0xd7a083c54d16a6 0x41c04dc09b1162 0x5c64b854d16a6 0x1ec325807b007e) (w 0x1e7200bc07b0c92 0x291420b83a30d02 0x204c40a88171022 0xfe00b8c5f137a)) (q (w 0xbba03dc4b5073d 0x1ec3da82a5014a 0x24dc00b803f04fe 0x181c0e9865880f7) (w 0x1b841b88ab11c1a 0x209c4d9899f049e 0x1b1434282bb054a 0x9fc62f89bd1b42))) (q (q (w 0x6e417787e6820f 0x9fc08380b30596 0x1b1403d881f1012 0x1ee64b80171b42) (w 0x2914083c8f7157d 0x209c0e78294830f 0x209441188291a5a 0x5c3c6875d0576)) (q (w 0x1f7401f807b04fe 0xfc0a28808807f 0x74c341403f80f6 0x368436283711562) (w 0x181c3ee827f0bc6 0x317c4de85ff049e 0x1e343ae85450bda 0x202443780c904fe)))) (q (q (q (w 0x5c01f8827104a 0x27240e588a8807f 0xfc64b80170576 0x3d40888254807f) (w 0x51665d886080f7 0x5c15d8a19133d 0x209a01fc809007e 0x20a440e88210a46)) (q (w 0x175c69c4189904a 0x209c4d989f11b2a 0x202415d88251052 0x1e343998da10d66) (w 0xfc00b8c5f137a 0x72e47b8cb8807f 0x1407c41cf929e 0x2c434a86e10202))) (q (q (w 0x8440c0400586e2 0x40602580f982da 0x20a441181cf1915 0xc002881f0c96) (w 0x1a1401f85550fba 0x164048da10d8a 0x2740e7c2a519fd 0x1c1401f81471046)) (q (w 0x276404800512ca 0x177c3be83091339 0x7463258017105a 0x1401f82cf103e) (w 0x1604e880904fe 0x18640d587590281 0x154c3ee800306e2 0x5c6d086c50bc6))))) (q (q (q (q (w 0x2760028809007e 0x192c01f80070fb9 0x1ec0994007813a 0x5b4404810102ce) (w 0xfe4b287050bc6 0x178c404827f03a1 0x160028007007e 0x20a441382790fb9)) (q (w 0x5c0028809000f 0x106c26f8820807f 0x2c1c32984e90996 0x60a03dc3a301ea) (w 0x33fa04ecbbd0d1a 0x20b46bd8d1716e2 0x34cc07a85a100f6 0x9fc0fe8a0f0b6e))) (q (q (w 0x20244148827007e 0x368433587870ef6 0x317c4de878d0eba 0x1832002c017000a) (w 0xfe5ac86d30896 0x1ee05085cd1a09 0x5a440e80a11169 0x20b43ee81010132)) (q (w 0x5b400188251046 0xd4441141338bc6 0x1f7408088c48283 0x74e0268a5083a3) (w 0x5a2100c4b5156d 0x5b400b810100f6 0x416639810480f7 0x2c437081f901c5)))) (q (q (q (w 0x202464b8105103e 0x208c4138829000a 0x368434288250a9e 0x359c04c4105802e) (w 0x1f340828c970fba 0x20243c3877b0caa 0x208c00b88271052 0xaec18b80e2820b)) (q (w 0x38e082864f1012 0x11e4024830f0465 0xa8c07a80190916 0x207c05886e10d2a) (w 0x202400280e303aa 0x209c414864f0c32 0x1b1434281051046 0x20a464580171b42))) (q (q (w 0x73c66d40e39046 0xb3c3da881f091e 0x1f3407187dd1d5e 0x20243c3877b0caa) (w 0x208c00b88271052 0xd940bc40e3820a 0x14d438b83611756 0x3c2f18823028e)) (q (w 0x123c287410581c6 0x3abc04c87b50dde 0x178c0b681050fba 0x1e1c3bd86550f9a) (w 0x209c40482bb01c6 0x4164148823002e 0x142425c843108c5 0x7560de81cf8c1e))))))) (q (q (q (q (q (q (w 0xfdc3b3848b17bd 0x10741d183a7065e 0x39dc52b898516b2 0x7544108d2d09de) (w 0x193c30c800511ee 0x1f344b287110bc6 0x20243c3877b0caa 0x4144148017104e)) (q (w 0x51c0bc88231d1a 0x7444118cff01c6 0xfa071c0e302da 0x6843498de10eca) (w 0x1044640825f04ba 0x3684538866b0bce 0x193c30c8005104a 0x7f441485b71046))) (q (q (w 0x5c413880901c6 0x20841c282aa820b 0x1d9401f84ef1bc2 0x1cac36b87cd0746) (w 0x152432a8c810b42 0x1dec33589bd0fba 0x368462f827914e2 0x15540fe85b70f0e)) (q (w 0x18644048005020a 0x5c41388290c9e 0x27201fc0e31046 0x9744c381a106da) (w 0xd2c2f3801d04be 0x2764b287050bc6 0x2d6420584470ecd 0x2ba45de83871bc2)))) (q (q (q (w 0x1524395868d0306 0x32042d0805b013a 0x1c144de8d170caa 0x9e4538877b0cd6) (w 0x1e1c6d0896518be 0x38c0fe803f0bc6 0x20a441388230b6e 0x186400b8809000a)) (q (w 0x73c50d403f8c9e 0x2644d88ac2813b 0x202400b818f1d5e 0x144c3e640e3807e) (w 0x207c6398821026a 0x1ed43568b1d092a 0x142a7882501c6 0x209c414803f1012))) (q (q (w 0x1dec00187dd105a 0x1c446d0866b0f0e 0x38e00b82bb12ca 0x4d441082a51361) (w 0x209c0c78eaf0f9a 0xeac4c641058fba 0x1ab44768495039f 0x207c082c1050f6a)) (q (w 0x1c1438880e3059e 0x25943bd86c50cd6 0x20b43ee87871b42 0xfc40482bb0006) (w 0x74601f864b002e 0x24da0eac18b0131 0x82e01f81f98c96 0x374c3cf8d2f00b9))))) (q (q (q (q (w 0x208202ec5b703fa 0x389c40e86d50242 0x16841d1812180ba 0x20b46ec85b70a86) (w 0x1d4c1c1820b000a 0x26f46d086b30ef6 0x209c0fe882918be 0x74440480170f0e)) (q (w 0x744325803e83a3 0x1b14335810483a3 0x368438287110ef6 0x38c41689650f0e) (w 0x178c01f88090576 0x82c0a3801703a2 0x20b2071c03f0c96 0x1dec3a983830242))) (q (q (w 0x150c6d086b30f0e 0x16dc2d083a31bb2 0x317c4de81fd1052 0x1441380070c96) (w 0x5c071803f1012 0x1e4e48d04800b 0x160a01fc3910bb1 0x17fc15840e3964a)) (q (w 0x202413f8121905a 0xc42b04147802e 0x51a018cda10d0a 0x120a3c0050c92) (w 0xf43ee41d18c9a 0xfa2105c005007b 0x336c41084a1026a 0x31cc4a9881c826b)))) (q (q (q (w 0x51c2a781350792 0x368433587870ef6 0x82c40489650e22 0x208c2498017104e) (w 0x1f320e8c1d1000a 0x331c44787b51a22 0x51c2a78c73103e 0x82c36287870e32)) (q (w 0x7f41a5802f1b42 0x5c4128809104e 0x51e416882303a2 0x18c3e68151103d) (w 0x208466d8c27091a 0x19ac359882d028e 0x82c0e888091b42 0x208c4128017104e))) (q (q (w 0x1432680050c92 0x11c41b6804680c7 0x262c00c82bf116a 0xb94198805f193e) (w 0x331c2468c810696 0x7f46ca81b5081a 0xc099882d0fba 0x368433586c50d66)) (q (w 0x209c2f189650e0a 0x20944048063002e 0x193400286491046 0x239c3cf4047800a) (w 0x2ab440e8111080e 0x208c09a84550792 0x19ac3c3877b0e32 0x20b44b287111b42)))))) (q (q (q (q (q (w 0x20b4167881f020a 0xc02388090fba 0x368433586c50ef6 0x209c4b287110e0a) (w 0x17e15d80170f0e 0x10bc40e880d0c29 0x14845eb86610e7e 0x142e9827f0bfe)) (q (w 0x1dac38c80470aaa 0x320436287870ef6 0x20246d0866b03fa 0x39c1118cda80c7) (w 0x350a088c047101a 0x19846fb8ad7035a 0x13141f084eb103e 0x317c4de86c50ef6))) (q (q (w 0x368433581fd1902 0x4ce3c38719085e 0x125c2468aff146d 0x4cc4108cdb09de) (w 0x44440e83f907fe 0x20b465e880900c6 0x1441380030fba 0xfa02fc05f002e)) (q (w 0xaec03d86ad1d5e 0x20b408280030fba 0xc02382bb1012 0x19ac36287870ef6) (w 0x259438887051b42 0xfe02f85e3002e 0x1a3421b80650305 0x2f5c4c381a10032)))) (q (q (q (w 0x2f742c98521057a 0xc507827f0bfe 0x1b1435987870ef6 0xfc41381fd1902) (w 0x202400b8da10cd6 0x178c4168823091a 0x764540406380be 0x19617281ad0462)) (q (w 0x1a2c34b84450d21 0x2cc0f5407b8d0e 0x221c30481a10dbe 0x3f432085bb0b72) (w 0xccc27f86e50c6a 0x259438287870ef6 0x1946d0866b1902 0x23b2059c1fd091a))) (q (q (w 0x368436282e7039e 0x60a07ec9650e0a 0x1ec05980fd11f6 0x208c246806300ca) (w 0x26f435980470aaa 0xc02f85e318be 0x209c0fe8c81105a 0x5c6d0866b007e)) (q (w 0x1924002864d1012 0x3b3c4114005800a 0xfe00287f6802f 0x1e6a023c10d0e29) (w 0x34b4235405f8d02 0x1f74031c8091042 0x1964118551151e 0x1ee1798321033d))))) (q (q (q (q (w 0x5a4023872d05f2 0x1944e4803f0182 0x290c0af4065802e 0x1e343ae89650e22) (w 0x2ce2118c5f137a 0x2912031c0631045 0x20a4082c8271366 0xe8c62f89bd0223)) (q (w 0x1960e5806507e6 0x940d58361117d 0x1e4e480c7000e 0x1f7206dc0c101b5) (w 0xfcc1dc813380c6 0x153c5958132826b 0x4d6032803f026a 0x302421e8b8b05a9))) (q (q (w 0x153c5954147852e 0x26a20a3c14702a3 0x19401f814700c6 0x18e09a88f7002e) (w 0x1cb404c804700f5 0x11e4e480c11992 0x11c03dc0bf0e85 0x194031803f01b6)) (q (w 0x1a401f4047802e 0xc82023c04700c7 0x5e443788f70d62 0x2fe0808d7680cb) (w 0x11c3fb816d00ca 0x9940d44065800a 0x29fc0f982530d62 0x209447b83f30746)))) (q (q (q (w 0x26209ac17910de 0x2cac589414782da 0x5e447b8769026a 0x19441381470a9e) (w 0x1402387f7001e 0xc84178889280cb 0x2fc0bc886f11ee 0x4f40bc40bf82da)) (q (w 0x4d600287f7017e 0x2fc09a81011a09 0x11c3fb8065038a 0x1963258047800a) (w 0x116c02340bf926e 0x1c443bd8551017e 0x36844b287870cd6 0x1d540ef84fc827b))) (q (q (w 0x192c3968bcd011e 0x30438a8cf7027a 0x11c01f80bf1392 0x5a64e48d76827b) (w 0x754032899d0bbd 0x11e09e8047017e 0x19641489dd104d 0x11c05f80db00f5)) (q (w 0x11e031813d007e 0xfa031c1f30319 0x351400187ef00e2 0x192402380038006) (w 0x2cc42c407b808e 0x73440888ad1096 0x2ce40f83f30746 0x67c016822700ed)))))))) (q (q (q (q (q (q (q (w 0x43416d8ab90eaa 0x5a4396808d12da 0x941ba835f0e2a 0x2042016c9c90182) (w 0x225c3e940778d7e 0xc5205fc85d1096 0x1c442a842300c6 0x4344ce8973017e)) (q (w 0x207c060871501ea 0x154403d88ef00ee 0x33446384063807e 0x1cb41ba808f06ba) (w 0x11c0318025005a 0x1ec06087151392 0x96023864d007e 0x193406d80070165))) (q (q (w 0x272401f8047004a 0x1e023864900f6 0x1992012cad31625 0x23c5e682a9037e) (w 0x272406087150e5a 0xb406d8024805b 0x1c03d89c9008e 0x1e01f8069007e)) (q (w 0x1c02381470005 0x26432681348007 0x1c0b680470006 0x145a001c0470c92) (w 0x1e06388e9011a 0x108c1d182171af9 0x2084003881f07e6 0x1e0018551025a)))) (q (q (q (w 0x9f437184210bdd 0x7d40d7865f0c06 0x904207841503f6 0x19146e9879f036e) (w 0x2084003802f009a 0x20244148825105a 0x25943888551025a 0x1e343ae8da10d66)) (q (w 0x9649b8003007e 0xb606082970a2d 0x9401f8003126e 0x5ac44f8516804b) (w 0x202449b80478182 0xfc0018025104e 0xbc026822880c7 0x3684359806300ef))) (q (q (w 0x940018809104e 0x9601f872f126e 0x22ac21683a31899 0x307a031c1fd06f6) (w 0x32e4026889d1346 0x24dc012882301ce 0x336a03dc82d007e 0x208c012880d0496)) (q (w 0x1dfc012408d905a 0x1ee03d803f011a 0x1acc017804d0f51 0x36840d5811b1afa) (w 0x154c5e98003072e 0x238a046c025126e 0xbc359838f0e76 0x1dac3bd8bd70c46))))) (q (q (q (q (w 0x17fc1898d7d1b42 0x2024413811b0f0e 0x174c40685550006 0x24dc01f807b011a) (w 0x18a059c82d004a 0x317c40f86b3137a 0x209c41085f31b42 0x155400183df1012)) (q (w 0x2cc012807b101a 0x39a031c823105a 0x9449b80630446 0x336a031c823105a) (w 0x20b40318025101a 0x1bfc3e640639046 0x24dc41084230f56 0xedc40f880900f7))) (q (q (w 0xfc012806318ae 0x2cc11c81e28167 0x2ce03180250006 0x3a6c40f808d00f5) (w 0x23640480250aa6 0x193401f80b300c6 0x293471340bf80c6 0x209c28f805d0b6e)) (q (w 0x17640480031052 0x1d4c3bd86b3137a 0x1e1c6d08c5f0706 0x193449b80bf0166) (w 0x5f2031c82d00c6 0x5fc026889d17aa 0x14ac49b40b382da 0x2fe00280630fee)))) (q (q (q (w 0x1ec4ce8e231465 0x359405f81e30bc6 0x1fdc49b80b302da 0x1ee012800500c6) (w 0x215407f8d0702a9 0x5b46b2807b1036 0x2cc05f81e30bc6 0x24dc03180050fee)) (q (w 0x2340594025804a 0x18c3fb8025126e 0x1acc4de805d000a 0x317c1c187530ef6) (w 0x24dc01287871b42 0x1fdc059864d105a 0x96002893700c6 0xc2a8812d0265))) (q (q (w 0x1740ca813280bb 0x208c37e882080bb 0x18e01f88090fba 0x1f343ee80f715f9) (w 0x2884017837708a6 0x2594205866907e6 0x22ac40f88230da6 0xee44e7882909d2)) (q (w 0x18c02e407b80ba 0x2d4c04d407b80f6 0x17403d808d8a9a 0x9432580250006) (w 0x442ee8c0480bb 0x2dc76f80951cde 0x5e4596800f02da 0x38403dc86f05f2)))))) (q (q (q (q (q (w 0x178a04dc025007e 0x26c055c8210156 0xc03d808d00ba 0x192c02e8025007e) (w 0x147c31d405d804a 0xc02e8825104e 0x34b4141407b9052 0xc0028809104e)) (q (w 0x17401f81510137 0x392a03dc7dd00f6 0x22c048846d13da 0x1d6c26f83610836) (w 0x1f341d18b4d022a 0x207c2db86550b42 0x154c0318b5317ca 0x20a4404807b007e))) (q (q (w 0x26f4411851f104e 0x25943828c5f125a 0xc02e8da10d66 0xbac04d4063804a) (w 0x20a4404803f00c6 0xc02e851f104e 0x218c0a7803280c7 0x192c03187dc80f7)) (q (w 0x18ec4144063804a 0x174404882703fa 0x19c1f9409b8006 0x25408a8edf027e) (w 0x5e40b68b4d016e 0x18a033c86f05f2 0x8bc41440ab8156 0x20945a980ab00ce)))) (q (q (q (w 0x154c62f89bd0136 0x7f401f8053004a 0x2024001805d104e 0x3324437405d80c6) (w 0x17401f802500c6 0x19243ee80250c96 0x3b64003405d804a 0x208c388805d1052)) (q (w 0x11a003c03f12ca 0x1acc02e882700ee 0x1c01f80031b42 0x22743e640079012) (w 0xc016803e808f 0x345a003c00700ba 0x20a44138655008e 0x208c3bd805d1012))) (q (q (w 0x336a016c03f0f0e 0x11e55b8e2f0906 0x13476681ab0c89 0xee408d84e7005e) (w 0x18e001805d1346 0x1ed40aa860b0f3d 0x208424784ef082e 0x11c40f806319b6)) (q (w 0x20a46d086b300ba 0x17401f88230182 0x94001808d000e 0x31c52a4003800e) (w 0xe001802c800f 0x1c2a98cf91529 0x1924001400795a6 0xe012864b004a))))) (q (q (q (q (w 0x143fb864b0165 0xe012805d0006 0x120c4a44025992e 0x1760638ad6805b) (w 0x2f82031c1f90049 0x207450880678322 0x18c01280031052 0x24344044025807e)) (q (w 0x1e7c44e87cd11ae 0x10243888909125a 0x2074410896518be 0xfc00188091052) (w 0x1ca012c02500c6 0x2512031c7d90f86 0x6ac3ec8063005e 0x1934012406382da))) (q (q (w 0x1de1fc80d480e7 0x239201ec03d0049 0x1ed2046c823155a 0x1fda04dc8211b32) (w 0x5b401e80051aca 0x2ac281803c8157 0x1e7c0018ccc8157 0xe00287f7113a)) (q (w 0x23401e80250c9a 0x1fd43df407380e6 0x139a046c7b70f76 0x192403940b38d3e) (w 0xc01e4073804a 0x20b444788228007 0x207c06ac7cd017f 0x208c556823481b7)))) (q (q (q (w 0x207c00180e1905a 0xf401f807300ba 0x384016881e80bb 0xfc039882319b6) (w 0x94326800300ba 0x2ebc4ce89e2805b 0x20246b980f50f4a 0x5b4055800302fa)) (q (w 0xb43fb8073007a 0x1924012864d000a 0x161838003804a 0x964148d2f1059) (w 0x652016c269187d 0xc1dc86c90aa2 0xa01fcc97007b 0x18ec432405d915e))) (q (q (w 0x14ea055c86d00e7 0xef2070c8571baa 0x39e001832b0122 0x200434a85b71bfd) (w 0x1d1c6d086850c76 0x1f9a07bc81f0706 0x3de41480f70c76 0x2092070c0e110b1)) (q (w 0x3fe41488270c76 0xa086c1f3007e 0xce40014115851a 0x4b610680028237) (w 0xa099c20f0005 0x47c00141358532 0x45e08b8002823f 0xa08ec11d0005))))))) (q (q (q (q (q (q (w 0xc6c001413d863e 0x43e0878002828f 0xa08cc1190005 0xc8c00141138226) (w 0x5a6193800282a3 0xa0bfc3290005 0xcac0014183864a 0x6be0028206831b)) (q (w 0xa020e2c0050509 0x82400141cd800a 0x7461498002839f 0xa0eac33b0005) (w 0x24c400141df863a 0x7d64b8800283d7 0xa0fcca1f0005 0x21fc00141fb8e12))) (q (q (w 0x81e527800283fb 0xa104c69d0005 0x26d4001420b982a 0x83e47f8002841b) (w 0xa108cb570005 0x14101421793de 0x87e5ad80028407 0xa111cde30005)) (q (w 0x1be400142259986 0x8be39880028453 0xa118c70f0005 0x2504001423386fe) (w 0x8e63b78002846b 0x1a8a125c7f10005 0x22f4001424f800a 0x95654b800284a3)))) (q (q (q (w 0xa132c9210005 0x2a84001427999b2 0x9fe3a2800284fb 0xa140c8d30005) (w 0x2b6c00142839be6 0xa3656e8002850b 0x42a149cb170005 0x1de4001410b800a)) (q (w 0x8de11b8002852b 0xa14ccbeb0005 0x1ebc00142a38f26 0xaa676b8002854b) (w 0xa0b9c1730005 0x3b2c00142ab8f7a 0xace59780028563 0xa15dcb3f0005))) (q (q (w 0x38dc001428f851e 0xafe4bd8002857b 0xa167c7770005 0x363400142e79092) (w 0xbbe4b0800285d7 0xa178c87b0005 0x338c00142fb9106 0xc1e1d780028607)) (q (w 0xa184c4890005 0x2f4400142cd859a 0xae0158002861f 0xa188ca870005) (w 0x1abc00143139696 0x4260848002862b 0xa18bc0050cb5 0xa1c001431b8c5a))))) (q (q (q (q (w 0xc765d28002850f 0xa18fc8950005 0x2e5c00143218e82 0x600280008647) (w 0xa192c7cb0005 0x28ac00140d981b2 0x3960728002864f 0xa169c2d30005)) (q (w 0x2ffc00143298e96 0xcbe65480028657 0xa133c2670005 0x27c00143319462) (w 0x37606e8002813f 0xa13ac2750005 0x3124001405180a2 0xce629980028667))) (q (q (w 0xa19dc4ed0005 0x26bc00143518ec2 0xa6e14d800286ab 0x2a320b0c1610005) (w 0x12ac0014365800a 0xdce659800286e3 0x8721bac4d90005 0x1ca4001421d800a)) (q (w 0xe29c800286ef 0x12da1bfc00509b5 0x14263438f800a 0xe4634d81a8800b) (w 0x2fb21cbc7b90a6d 0x56429b80f50142 0x368434286a9005e 0xcac1198390873f)))) (q (q (q (w 0x1a5407a802f0467 0xe7c40f87f70dc2 0xe7e0868da10d0a 0x105c3cc88f70d51) (w 0x4341cf87eb0fca 0x1514169410d992e 0x209c5968825022e 0x1dec3a3810d1052)) (q (w 0x43601f87870706 0xfc1cfc54f0519 0xbc014410d821a 0x1a1405886950596) (w 0x101401540298d8a 0xbdc0df8c788757 0x105c03c8794837f 0x32d440f89190da6))) (q (q (w 0x66c123824d09ce 0x13c6d98a9501c2 0x6a417982830d62 0x7cc0e7811f1656) (w 0x6fc01f88290a9e 0x434191810d002e 0x13e17c81f4807f 0x43401f886f002e)) (q (w 0x2d342c785ce802f 0xfe21c830f144e 0x2dfc2e784330b79 0x20b422a84e9041a) (w 0x46c0d4803f103e 0x1e1c38c813304ce 0x1ed4250882c807f 0x32d466980798da6)))))) (q (q (q (q (q (w 0xaf415a80db0872 0x60c3c38719007e 0x1c6405f403f802e 0x20f206dc787017f) (w 0x12343f78865153e 0x38640f8a0b1252 0x43609984390779 0x17aa0cdc22719d5)) (q (w 0x3820facc431ac2 0x106c4b28705021a 0x4cc411803f077a 0x38637087dc807f) (w 0x48201fc11f007d 0xfc09982f784ee 0xc061808864875f 0xfe01f83af0269))) (q (q (w 0x6320cdc19b1045 0x4dc03e43af823e 0x24f40f083430276 0x24437481a9041a) (w 0x58417d832b00aa 0x99c1d7811f00fb 0x83601e803f002e 0x38634280e10fed)) (q (w 0x6a451388710b9d 0xcac0c680910dd2 0x5c01f811f04ce 0x1f4181403f841a) (w 0x4cc01e8b2d022e 0xf5203ec01704ce 0xd9c4cd420d844e 0x2c4106881d077a)))) (q (q (q (w 0x5e441281170fba 0x178c3fb807d165a 0xfe00b8267007e 0xfe01f8649002d) (w 0x5c03ec6490805 0xcb40a84017807e 0xebe4158826807f 0x6221dac63b1001)) (q (w 0x11421dbc3830e8e 0xa6a1e2c1f30266 0x20e21eac159005e 0xb5e430885105ae) (w 0x20fa1eec9270a6d 0x2594452871102be 0xbc58943e1903e 0x368434283e98d2a))) (q (q (w 0x2bc42d880487df 0x55c3708159003a 0x3684342881f07c2 0x1aa447b897e803b) (w 0x2134427863b03e6 0xfde2a8832510a2 0x18ec4c2821b0405 0x11ec20d8a3914ba)) (q (w 0x29d4277840b0906 0xf7c29b80a1015a 0x254416542038206 0x1241d181b91472) (w 0x53c1fa836107e6 0x36843628203005e 0xfdc08183830e6a 0xcb46ef81828093))))) (q (q (q (q (w 0x29d427786430906 0x1e1c3bd885f0b6e 0x105c1d1805e8373 0x1244018c43148a) (w 0xc941c187470372 0x2aba024c3f70aa2 0x38641b7805f8e72 0x19441b0805e8373)) (q (w 0x14dc017835707ea 0x219c53a838d0372 0x1244308805028a 0x1cd41ef86190206) (w 0xfdc2a883250706 0x1af2024c3f709ca 0x121415081cd074e 0x38a452285eb0916))) (q (q (w 0x20144018c431702 0x207c24d842307de 0x1d1c1ef83f70092 0xc943c6875d0706) (w 0x41c2ce40498aa2 0x1fa469388a112c6 0xc941c187470fce 0x139400e405f8aa2)) (q (w 0x17c1fb804901ea 0x761ef864f002e 0x1a140ac802f0d51 0x17e0998da10093) (w 0x1f72083c4fb07a9 0x4cc10780f500be 0xfa43fe405f803a 0x6e66d08685103e)))) (q (q (q (w 0x200c20585b71731 0x13bc24583ef100a 0x317c49681b914ea 0x153c30c831d103e) (w 0x10444968b988373 0x349c62f86d30816 0x17c0dc87eb12ce 0x193c30c8017003a)) (q (w 0x17e6ae85fa803b 0x17c20282d710cd 0x93c2bb800c8373 0x151410d82a70c0a) (w 0x357441b8e970f16 0xc94202840b106a 0x1cd43c3877b0aa2 0x73608184ef0706))) (q (q (w 0x20e443380430439 0x139408181cd028a 0x1a142a8832508ca 0x80e1c187471b42) (w 0x133c23983e30bd1 0x108c05886950206 0x6e4101881f1136 0x30c427789a5071a)) (q (w 0x1c143888747029a 0xe0c5f186850e32 0xc946d0878712ca 0x1720a6c5511946) (w 0x20a458284e501ea 0x6e600b801d029a 0x6e440f867306e1 0x5820dcc01d17c6))))))))) (q (q (q (q (q (q (q (q (w 0x55c0ad80f5005e 0x102c6ae8b9882af 0x2574277838d080a 0x1c6430c8829160a) (w 0x328c0dc87870ef6 0x193c00b801d029a 0x325c47b829a803b 0x2c4a0a6c01d02f2)) (q (w 0x39f440e81b991ee 0x74007814d02f2 0x58200ec823002e 0x106c07a847d07d6) (w 0x2841d184cf09a6 0x207c342890302ae 0x120c24687850ef6 0x17fc2778a7b0c7a))) (q (q (w 0x16b42d985b51042 0x536099882d0aa2 0x83c07a8087020d 0x12439141078266) (w 0x13bc083881f08aa 0x53410780f51042 0x1f74099882d002e 0x126411801d0c92)) (q (w 0x7402486c702f1 0x154411440498266 0xfe469a8156820f 0x20746d0849d0d0a) (w 0x1fdc410882d19b6 0x208c00b80490fba 0x1720a6c01d0c92 0x41c0a68b2d0226)))) (q (q (q (w 0x228a024c0170092 0x127424b85bb0b72 0x336c29d81b104f6 0x209441389b30242) (w 0x93a0a6c3830e6a 0x9ec69880310b76 0x4843cf814d0362 0x1cd441288271366)) (q (w 0x99c10688210706 0x12400e87dd105a 0x207a018c7f7002e 0x20b466d848d063a) (w 0xc400b80490a9e 0x5361a483408063 0x208c00e86490061 0x74133820d02f2))) (q (q (w 0xf6c41240318092 0x55e41687f7103a 0x10bc021822b0cbd 0x20b43fb881d1042) (w 0x1e1c38c8da10d0a 0x208c01880170fba 0x2172101c01d0c92 0x14d40a5864904de)) (q (w 0x259438b85c50e22 0x20743ee83670752 0x1fdc41388251042 0x12401882030bc6) (w 0x100c00ec017003a 0x12632483248063 0x532101c551104e 0x31e416a81ab0142))))) (q (q (q (q (w 0xa540d4828905e6 0x53646881bf11ee 0x7cc19680f502fd 0x80c0a688288437) (w 0x23dc14a414d904a 0x258c0c388a0849f 0x80c0a687470fce 0x154402488290706)) (q (w 0x3c0dc8178829b 0x61c324814c830f 0x7401885510092 0xbcc63c414d802e) (w 0x6fc0e7824d0352 0x5360a68822830f 0x17c27284110399 0x328c618840508ca))) (q (q (w 0x3a5c10d87888373 0x20ec66a805f04ee 0x1c443ae8405105e 0x1e340dc8c310ef6) (w 0x5c414878712ca 0xc42a88049029a 0x15141b5821c80bf 0x192402f41b98752)) (q (w 0xea4392405f8062 0x20743ee83670846 0x178c41388251042 0x1d1c11581b8837f) (w 0x25941c186690de6 0x215c42588591066 0x5340df805f0fca 0xc400b85510092)))) (q (q (q (w 0x19241d58828802f 0x208c00e8031002e 0x59409b80d8802f 0xbec048808911ba) (w 0x7608e83070606 0x128a018c3c9002d 0x7d428e848d1d5e 0x1d7438c88b9105a)) (q (w 0x1e1c20d808b122e 0x207c01883bd0f1a 0x154406e801d023a 0x26c2018c823002e) (w 0x74018816d110a 0x7600b8551023a 0xc608389c9063d 0x1d0a024c4f102a9))) (q (q (w 0x5c06e801d0062 0x536280886880bf 0x108c0a683a91471 0x166c1a985d31042) (w 0xc43c38719103e 0x108c65b414d81ba 0x6e641983671c52 0x1ffc42b884b10b2)) (q (w 0x1e3448b875d029a 0x74018881f00be 0x1d0a02fc01701ba 0x7ac3da414d81ba) (w 0x5b440f87f711fa 0x5c00e805f01ba 0x215c0dc884a80bf 0x1e3448b875d00be)))))) (q (q (q (q (q (w 0xc441387f7029a 0x5c06e881f003a 0x202c21e82ac803b 0x17e08e805d0a9e) (w 0x336a00ec01d002e 0x37440f882d091a 0x764118017003a 0x4060b6810102cd)) (q (w 0x5c08c8017003a 0x26fc421401d8806 0xe0c48587470f82 0x7cc6068d19103e) (w 0x153c06e86a90112 0xfcc1d180a1007a 0x47438a808b1392 0x19246bc414d802e))) (q (q (w 0x4cc02e8551060e 0x6e600b811d003a 0x22e40dfc44d0039 0x6e400b811d0612) (w 0x10f41de414d829a 0x5360a688228373 0x3744e481611625 0x734083805c839b)) (q (w 0x5340e681be8407 0x6fe00b816b0096 0x23210dc48f0951 0x1c140df80a1016a) (w 0x5340e6821b12ca 0x23600b80dd103e 0x20a42fe89dd1d55 0xcb432481350bee)))) (q (q (q (w 0x153c00e808d0662 0x5c0a681cd0406 0x40441180170232 0x23600b8119002e) (w 0x4060c380c11419 0x40608081d1065d 0x5c04680c10e29 0x1d1c3248188829b)) (q (w 0x153c193814d0706 0x5c00e81010556 0x5e00b8119011a 0xc3c61e817b1405) (w 0x209a00ec01706aa 0x7cc00e864d01ee 0x63200ec03d002e 0x7601e801d05ee))) (q (q (w 0x60c196864d0bbd 0x7409983bd0122 0x24412b403d802e 0x8440c683070686) (w 0x5c01e80e70656 0x60a00ec01d0aa2 0x2ac2ef832d18da 0x19343c6875d104e)) (q (w 0x2361ee87dc807b 0x7600e805d073d 0xc92055c9250bed 0x30ba07bc5510c9a) (w 0x2594334815b1852 0x1f9c31d87e88203 0x5ee19685de829b 0x3dc17b80f70306))))) (q (q (q (q (w 0x61e00b864d002e 0x6fe2ef832d02d1 0x232101c24b0f1d 0xc7440f8b13005e) (w 0x74099854f030e 0xd94021881c811b 0x6ac33b40438162 0x10e34a8043005e)) (q (w 0x207c02182030ff9 0xf040f9831d1052 0x2594334808d0266 0x61c099854f1b42) (w 0x349c49c4043803a 0x80e3f487df0fc6 0x20a44168ea91049 0x96441387870ea6))) (q (q (w 0x7404682030086 0x1fda00ec13303e6 0x2594334881f0d2a 0x5c326801c8087) (w 0x201200ec187041e 0x1faa046c803076a 0x12bc4fe414d829a 0x1b8405087e1103e)) (q (w 0x19a407a8017114a 0x7cc099808d12ca 0x4cc0f9801d029a 0x72046c0170c9a) (w 0x1d1c1d74187823e 0x3dc00b421b8706 0x15f4279800c843b 0x15cc583861f0ab6)))) (q (q (q (w 0x26443f587e312c6 0x1cd40ac87e70fd2 0xe0c3b5877b0cd2 0x20b41ef878712ca) (w 0x87432686a9005e 0x23400e80f5002e 0x27f440f400d830e 0x259438886691136)) (q (w 0x3d408388a50142 0x229440f87e1095e 0x3d400b889b0fee 0x25943888669003a) (w 0x1f740c3800d020e 0x79c0f0893c801b 0x7407a83d4811b 0x1fda083c7dd0ce6))) (q (q (w 0xc7440f80f50dc2 0x1f744b286690a9e 0x36083801d001a 0x246a00ec0b1123d) (w 0x249c4524107810e 0x5420f0c81f030f 0x19341d040ab8156 0x5c2a8811f05f6)) (q (w 0x87402e41e78266 0x8ae089812480bb 0x36006821d00ba 0x3432681f301fd) (w 0x5ec10840ff802e 0x3400b80ff0c9a 0x342a7832881ff 0x2eac176400d81fe))))))) (q (q (q (q (q (q (w 0x192c00640ff905a 0x22c270400d802e 0x4744e48715143a 0x7cc20d803c843b) (w 0x79c10e80e7077a 0xf60068017023a 0x1e5a0f3c09b1059 0x1ad40c783610dde)) (q (w 0x2594382881f0132 0xe0c3a3818901ba 0x5c01e80310c9a 0x17c0064031801a) (w 0x4640e640318062 0x2012018c031001a 0x2eac4c6403d8afe 0xf402fc7b5105a))) (q (q (w 0x1c143b581f90d5a 0x37440f89650f0e 0x1934018800d002e 0x3600b864b002e) (w 0x207441088730f99 0x3dc0154031904e 0xf6006801707be 0x213204cc11f00b9)) (q (w 0x1cd41d88d4f09ae 0xa5c015838318be 0x41c128832d103e 0x44c32581250f9a) (w 0x26411485430aa2 0xf4099800d002e 0x5c326805d01ea 0xac0bd82a8807b)))) (q (q (q (w 0x192c01e800d07be 0x17600b864d002e 0xc2454a831305b5 0xef40e7800d03a2) (w 0x63204cc05d007a 0x266006809903a2 0x3419381f30435 0xf402e80990a9e)) (q (w 0x3dc1db82ee81ef 0x3401e805d0132 0x47c02ec0170c9a 0x1ce03988688133) (w 0xb440478a530d71 0x3472e8d9d05ba 0x56207bc05d027a 0xbc47b811302e2))) (q (q (w 0x17407a803d1626 0x26403980f7075e 0x25941c186690e8e 0xf441481f3029a) (w 0x17401e854f0e36 0x177a02ec0170c9a 0x74402e803d007e 0xbc3af403f801a)) (q (w 0x1ce4b2866902b2 0xa5c04cc9130155 0xf42a7800d007e 0x192c00b864d00ba) (w 0x93410f4017802e 0x5c00680c102d6 0x46400681d1031a 0xc0c2ef400d802e))))) (q (q (q (q (w 0x229a00bc183065a 0x1b3c49484230162 0x2594382881f0faa 0x208201fc8c3007b) (w 0x2aea02ec7f712ee 0x209a055c293087a 0xe0c3a380f79ada 0xc0c083c54303e6)) (q (w 0x5e00b88290652 0x209c40e8d0d1041 0x5ee0f980f6829b 0x1f7200bc0170319) (w 0x63e01781898086 0x4cc2a98e9b1176 0x73c08a81a90382 0x5320e6c00d002e))) (q (q (w 0x86e0488829077a 0x4cc00b81f3039a 0x5d60748174839b 0x22ec1c081ef11ee) (w 0x2240d481c11112 0x73c0068083022a 0x86c0b681330aa6 0x5c09981f3039a)) (q (w 0x20820e6c017026a 0x2c436181ef81f6 0x24f40d587f70fba 0x6a414c822d0f9a) (w 0x1ab447a80e88437 0x3643fb87dd147e 0x86c0d186ed011a 0x295440f864f0a5e)))) (q (q (q (w 0x5840178277138a 0x20c195809105f6 0x12040c440d98112 0x6a4116893d0ace) (w 0x24417d8161005e 0x73419280890656 0x1b9a074c00d002e 0x154074821b84d2)) (q (w 0x5c006816101b2 0x7340df40d9839a 0x7540b840d981b2 0xcac11981a911ee) (w 0x3a60e680d902d2 0x3bc0f484bb1859 0x2241b98b2d02de 0xbfc0d480910106))) (q (q (w 0xbec1958055065a 0x3a40df882d02c2 0x3a606c81cd002e 0x9a4041808902e9) (w 0x3a437386ed011a 0x5c00680d902da 0x5e0e6820f039a 0xe6c1aa89e5061d)) (q (w 0x1c644474083956e 0x1a5433d87cd1046 0x123447c408d8fba 0x20b406cc823155a) (w 0x154c3a781a90506 0x3a619681cf0266 0x24a43ff84ff11f1 0x207a077c8070f92)))))) (q (q (q (q (q (w 0x9341fa40e981d2 0x3a40bac37b18a2 0x60c32681330aa6 0x19da074c017001a) (w 0x45407441cd926a 0x5c006874f0352 0x3a60998553039e 0x2c429b83e5114d)) (q (w 0x3bc06c87ef107a 0x1d3c0d4811b065a 0x207c0e781330aa6 0xef420d84390c9a) (w 0x4cc0748017001a 0x87644087f881d3 0xcb4074811b0d55 0x154c3a781a90306))) (q (q (w 0x73c00680170266 0x1f340f7803081d3 0x3ec439424b8fba 0x200c3fc87fd0f92) (w 0xd8c40e42518fb6 0x99e3ee88271042 0x154c3a781150351 0x3a40e7800d002e)) (q (w 0xd8c41040e98266 0x1d3c14181a884df 0x154c074864d165a 0x5c0068133039e) (w 0xa2606c881e81d3 0x19342b38481165a 0x6a41b983450e1a 0xcac0488089065a)))) (q (q (q (w 0x4c4416830305f6 0xa4e074800d002e 0x207c326808d01dd 0x6a4017808303aa) (w 0xcac119882d065a 0x154c09880e702d2 0x6a40ea86aa8107 0x4c40b4832b065a)) (q (w 0x3a400680170106 0x39c13740838526 0x5e43ee826d103a 0x178c3268827165a) (w 0x3a4149808302da 0x11642fc4083802e 0x11ba046c43b156e 0x1ee431488231256))) (q (q (w 0x17e4572841b073a 0xadc15a8973033a 0x73c0d482ff0676 0x13bc38f40e9903e) (w 0x106c3e887fd0ffe 0xd742da89250bf2 0xbc1b085cf0bc2 0xeec2c3826b0d42)) (q (w 0x834326855501d2 0x207c19681cf0266 0x1f7441680ab011a 0x340418331026a) (w 0x4cc0dc808d802e 0x10ec2fc40e98106 0x28242f040ef856e 0x17e4492835d0263))))) (q (q (q (q (w 0x6a42c3826b0876 0x73c00b800d01de 0x3be09980830306 0x1a841be83590261) (w 0x46c0d4858704d6 0x60c07480ef0496 0x73c0998017001a 0xea42d1408d811a)) (q (w 0x20740dc85431042 0x5e408d826d14ca 0x2340b68125104e 0x7cc09981350306) (w 0x83c00b80830c9a 0x13e40aa40178106 0x61c046c7e30107 0x207c089811f0f9a))) (q (q (w 0x4cc2a9800d1d36 0x5a074c01701ea 0x10ac45240ef823e 0x1fdc63d8203078a) (w 0x23c3e6847b0906 0x7cc07a80870226 0x3bc09980e9002e 0x207c44d87ec82ab)) (q (w 0x19a438880ef02aa 0x5c07a80e912ca 0x20c41040e98266 0x3d408f81130f9a) (w 0x5c07480838bc6 0x1f2402487fe81d3 0x207c45280b10ff6 0x251c3c486ce8093)))) (q (q (q (w 0x2c433e867f0f06 0x207c4b987f70dc2 0x5d4089864d0fba 0x154c00b80f5001a) (w 0x55607780e90266 0x25cc23d80cf0011 0x19340438113011e 0x3a4099801701ea)) (q (w 0x872067c15501de 0x33c40f87dd122a 0x5c07a80ef02aa 0x44c59640cf8266) (w 0x3a4067864d02ab 0x4cc08340cf802e 0x33c00b871b1052 0x1b8433d80be81d3))) (q (q (w 0x1f3440f87f70fba 0x19341598bb9017f 0x5c0ef80f501d2 0xaca074c00d019e) (w 0xc4067801703be 0x3a4099801701ea 0x8ac00b40e981de 0x32067c0cf01d2)) (q (w 0x37c1a140e99772 0x1d7c49e88f7045a 0x251c0ee8820820f 0xfd401781590cfa) (w 0x207c3ee81071822 0xbc41d087cd01d2 0x5c07a811f0226 0x21c4f54107819e)))))))) (q (q (q (q (q (w 0x1cc0c3cc1102eb 0x41c11487dd01ea 0x7840778017019e 0x1ce00b80f50fba) (w 0x1ff42db84f91795 0x23448a88051006 0x3a6c40f81130f9a 0x5c07a800d105a)) (q (w 0x41e07780730aa6 0x3d4018c1130061 0x41c0eec0ef002e 0x1934144407380e6) (w 0x44c1788107865a 0x1cc00b882d01d2 0x24f4113805481d3 0x8a40ba8c110ebe))) (q (q (w 0x20844b9878880ab 0x8340708712841b 0x15440f864d01c3 0x3a407780f50226) (w 0x1560678073002e 0x1cc41681070421 0x340678bb90226 0x3bc0184073802e)) (q (w 0x5c07a805500e6 0xc404180168063 0x81c70285f68063 0x23dc3af83910522) (w 0x2ee40c44055849e 0x33c00b8253005e 0x8b41a14073801a 0x15403980df0422)))) (q (q (q (w 0xc406780170226 0x5d40f04055801a 0x24f438d85670fba 0x3d40068031019e) (w 0xce40ee4073802e 0x8ac0188055001a 0x2fa02ac031002e 0x193407a8bb90226)) (q (w 0x20e00b800d00aa 0x154326819b00e5 0x5c018822b0106 0x73200bc00d00d2) (w 0x342b4856f049a 0x2eca018c1330aa6 0xecc31b835f072a 0x3433b83f30aca))) (q (q (w 0x3cc605853680ab 0x4c0ce87dd0c62 0xbc12688f70ad6 0x8e4141864b00aa) (w 0x4540c182b7056a 0x2d4c0e788470352 0x1f5202ac00d002e 0x1ce40f84831566)) (q (w 0x6743ee80f30201 0x73401788f70026 0xdec02a80730c6e 0x192c5a9803106c2) (w 0xad414187cd0472 0x6a408a8183056e 0x5c0998553108e 0x2fa2009c1cf001a))))) (q (q (q (q (w 0xf9440e40318d2a 0x19a40188927114e 0x106c40f8c9b12ca 0x5c32583bd021a) (w 0x3aa018c1330026 0x31ec618848301f6 0x4cc0f98203078a 0x12407d8c3080ab)) (q (w 0x25cc10183c500aa 0xa0c3e680130062 0x6a408a81f30c96 0x5c0998553108e) (w 0x3da009c1cf001a 0x19445387470bca 0x10cc04980a10706 0xcb40f98829037a))) (q (q (w 0x6a408a8183056a 0x5c0998553108e 0x122018c1cf001a 0x1f743e6803103de) (w 0x207c325828301be 0x211c0d48115129e 0x15bc1b08249039e 0x154c00b8013048e)) (q (w 0x30fa018c00d0266 0xf143a98e9509ea 0x192c09982590f0e 0x15c40188abd021a) (w 0x154c00982470ad6 0x4e00680170266 0x6a432582831659 0x340998553108e)))) (q (q (q (w 0x4e0098017039e 0x1240464031823e 0x2ee402a4049903e 0x44c3e689730092) (w 0x192c09e80f50062 0x55400b800d0026 0x4e00b80130c96 0x2240488c6f031d)) (q (w 0x4c006818d0466 0x1260ea81688063 0x1560b0864b0395 0xa66d08029134d) (w 0x2264032c29902d1 0x5c02a80738aa6 0xdc202ac013001a 0x3ec385401d803a))) (q (q (w 0x7600e87fd0846 0x24f440f81ab1352 0x23dc61b897314aa 0x9dc0488089005e) (w 0x58417d864b0f9a 0x4c00680170606 0x129a041c0550062 0x154c0068ab706f6)) (q (w 0x9dc61b8028811b 0x93c0c681691352 0x22640d4808d103e 0x192c009800d0aa6) (w 0xcac00b80550106 0x298026 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,243222970602962950),(1,846764701413220492),(2,18943791107252536569136287516289392667),(3,75264266387686887511220383),(4,70730425570698803507068954),(6,1884206),(7,1761313),(9,8855256904531614523438),(10,118208171581585),(11,16644292654),(13,747734221765796391423100370950),(14,21468236327268949086118758156881183922425084223502),(16,58830448975883),(17,36574249258400280969076767),(18,13577920662906461806640),(20,594273787483474085252885233696),(21,12281856078),(22,8855446074958693081134),(24,594277414260932929140409352224),(25,2332729673507765141262236626706454),(27,1117001568769474638),(28,5973401625),(30,5030592244737567310704912154279967),(31,41210611668890152331739954088728485919),(33,963870377963151374),(35,8523364149783218102304),(36,95119165595802),(37,87420906364974),(39,16711606425),(40,8523359626942741372974),(41,932345738648887327),(43,113259362508847),(44,113260302032943),(46,86446239702565086440972317),(47,846825948758482372526382702647),(48,1360112928539549713),(49,569520124079097514771484106785),(50,93469763936410),(51,1013430324963827857),(52,15503646766),(54,68009715026031669142495374),(55,127005874872366),(56,126456119107681),(57,70730683608916119184629806),(59,15054128484547444342809),(60,1116976276981907488),(61,19109721485375612037220242445979213834),(62,132506588020919),(75,1837530776884420695),(76,1117016964348592242),(77,103371201042080603333910550),(78,616563963110808357464184045682),(79,118208171556978),(81,5030607102133806601611902011580447),(84,101716906573991),(85,1117013116796158066),(89,8486488673287744471087),(98,8523409192380924551282),(104,71032878373021100350234738),(105,995415378846400626),(106,12987624843754884227104),(107,129207314276466),(108,67705601827569013833039904),(109,1117015858728927261),(110,14429708334),(112,4543799548087057266981729600798746),(113,36271907132028932963270696),(114,14429905055),(115,1053962723153756314),(123,1630431715552673834),(124,123155973799969),(126,8522940745993075220505),(127,886440030384639507988194377843),(130,13356496678130075705418),(132,100615649935474),(133,34457706651298199509360650),(135,10671595675),(136,13356523701934580719690),(137,1286299),(139,14698127515),(140,1302683),(141,12685058205),(142,14698143899),(143,1794203),(144,1117021365884313650),(146,86871888511009),(147,14020070494798304485403),(149,7626485627525516440347943625228360),(150,15772000427),(151,195611453197918226425913270294),(152,8892384613397849153712),(153,15771983918),(154,1466482),(156,8523219964218478682138),(158,12013887643),(160,113647291730119498471891031),(162,8855491124144945102947),(163,12685041819),(166,1053962173397475370),(168,12617924778),(169,12618554848791562485782),(171,846825948758446330531533217823),(172,1288047087694594062),(173,1288047087694561294),(174,1288046537603203086),(175,12765664862997775466522),(176,129202952192046),(177,262470794490301177482996604955),(180,12617859226),(183,86871888822305),(184,86871888756769),(185,10402668577),(187,3579078225697653907481),(188,123155906691105),(189,1630431719445110882),(190,123155772538913),(191,103366039781530),(192,123155504037921),(193,12617924762),(195,1022435324121538675),(198,11946770586),(202,129207314800754),(208,222104838832168),(215,1342130966025822218),(216,13208413748962376736809),(220,1053962723153625202),(221,36574286192429072042909728),(223,9150666053124776738931),(224,127004935774254),(226,168232929886259),(227,100066833784879),(228,1008892088773951521),(231,11611234350),(232,1499315),(233,113810125070481),(234,12684992669),(239,12684976283),(241,1058472921126355058),(242,833264898251276334),(243,103372308143979643743690774),(244,981870488794849340),(245,10738720921),(246,104579720988286314479280154),(250,916150591106109664907825397814),(252,15100797081),(253,8670992152169519923359),(254,100616455241842),(256,1121523315238363289),(258,1116976276310638614),(260,15705202735),(261,123705729720462),(263,11409768562),(264,1540266),(265,128654404575279),(266,1058472920723677298),(267,136904365744242),(269,1040424983753531438),(271,12282282134),(272,16711794785),(273,103364831731866),(274,10671562894),(279,16376103026),(280,129203757498414),(282,14429716639),(283,1085496714423672977),(284,12416622746),(287,1360118426701742121),(288,1360113478899417102),(289,1360113478899384334),(290,1360112928808026126),(293,1053962173397844124),(295,113811064496174),(296,70730204155713533485744182),(298,101167352037490),(299,123709756686493),(304,4169428061659701960721),(305,4132304886632550826000),(306,9150639004040094359666),(307,8634058124475138728023),(308,97318121644078),(309,132503030800430),(313,66192267688615845080326166),(314,74961924031618763497300014),(316,14698496188),(318,136903292002418),(319,12617883694),(320,124257230577778),(321,1482909),(322,129207314604146),(323,100617461899414),(325,824258247879999602),(326,15168397426),(327,846769099258085422),(328,12148170866),(330,95117487751214),(331,12282388594),(332,12684951709),(337,126458267099183),(338,126456119345199),(340,12617965722),(342,1117016966630621298),(343,1396214294466838550),(344,10671562897),(345,12617752690),(348,118761685950623),(349,103366375219314),(350,98967993155738),(351,118208171581593),(354,1396146674501828646),(355,8523382169683648700569),(356,1396146674501730326),(357,1396146124410372118),(358,128657558978607),(359,128654807089199),(361,114861309292472125686112354),(371,128653196148783),(372,8080367521303252688919),(373,120960977551517),(381,129205233991726),(382,136901614207129),(384,9150639029324633497699),(385,129204562903086),(389,614085967374745421759193399328),(390,4464621029226963197985),(391,14765744343),(392,1121523313090568306),(393,101716369662106),(394,103364764582030),(395,513438948245471272),(396,1013430872706261081),(397,132506923581613),(398,15168364658),(400,1022417732069671027),(401,14698340522),(402,131957167767598),(404,16644849778),(405,12148097178),(407,120408470012063),(408,12617728114),(409,1058466873409642653),(411,355810211233259546),(412,1080993118688264238),(414,1035946125620879474),(415,517963990832963606),(416,517972787932479526),(419,886401642377635721902182293551),(421,463901001343385614),(422,871580820572192237172778868768),(423,14206428078128464511811598),(424,100616723734642),(429,311),(433,4243233072146943696927),(439,23576710133417695275835402),(441,15772000413),(442,71032435610610043953504302),(443,12617769074),(447,32040334496790677406572567),(449,424),(455,1072090532207275337998464704534),(456,810742502336348206),(459,64684246675877797279555598),(464,1080993118353334442),(466,8523409193480704614602),(470,8670983142771040370830),(477,1085494515131858990),(479,65289410557456870878118033),(483,614088083216754554153208496160),(485,846818997028947997464743002134),(486,199018786078797),(487,1010267275345448851108805279782),(489,1693419988063158360),(491,75264155662188648540119154),(492,1121523314097201198),(494,819702963084976142),(496,539806541374907979988367302682),(499,9150643533476633919534),(504,113812741644303),(510,66194370901172525810245664),(513,136354878718135),(521,7261384920476626684954891247730705),(524,8523382168583398432918),(541,14430134386),(543,539807449250148082442568892531),(551,136905305473168),(554,12987052816778924843040),(558,1058472920723611805),(560,9150580435250074361887),(566,1540279456911474758),(568,1540279456911376406),(570,111838108831314865575084082),(575,5050852361140989566391968971669528),(584,36573289955647005005004806),(588,8302021233648617103513),(591,19109822793423367188100046196108943382),(596,569518312129322200471960215577),(598,36574212297355938035589142),(601,56829466532602900906766336955311726623),(606,127008291610783),(608,1117015867454570701),(609,1058472920589369458),(614,111829881506892948152139803),(615,1558296054712647754),(616,1558296054712647706),(617,1558296054712582170),(618,1558295504352788506),(622,968390482010407065),(626,7932536850888888934426),(640,36574249298940924623806496),(650,986407080079573106),(651,1035928531555762223),(657,109412029935226482185691215),(658,103669853607938883508887577),(659,12765628834200420605963),(660,100949106358957323512569887),(667,17594266599438),(671,1035945567341592590),(678,129208120270962),(680,15436898419),(681,15705333875),(683,856725236946700783730016108570),(685,113652235457531251960594505),(687,326709291971057590087742969164677073199136),(702,544998783407841367),(710,123704722202671),(712,284757040001714396291079405574),(714,1292586425476907040),(716,126034796857422979273547858),(721,58830449360938),(722,1058472919313989746),(736,554663028300166861996138160150),(738,463918595677175822),(748,123155772473377),(751,1117024664687632444),(753,704545),(762,34457964923731832398725152),(763,134155586650226),(764,134154512908402),(768,66193153172863779785138198),(775,136905641074802),(783,63779258458189),(784,12765556771658379026443),(793,8486511163792654278743),(797,517976086736068650),(802,11142482000992471924750),(803,1017933926738837618),(809,1666398390298755122),(811,544998782669348889),(814,27179171846),(815,27447607302),(816,224853617901608),(817,36574175471421784959795225),(819,3481903),(820,3514655),(823,297140974714950986839901052957),(824,103915459821614),(825,287),(826,108202698242195238399959087),(827,96768164479022),(828,6288294709540321106910483858055195),(829,3383583),(834,3547423),(842,10551929453568162258958),(843,3187043),(848,1085494517078237230),(853,1117012564825235516),(854,136351656902713),(856,12282405017),(857,3547439),(859,1040455772025569327),(861,168778189234191),(864,3449143),(866,3547447),(870,8523413693780991590447),(873,53332488683552),(878,27506272503542194532073478),(880,10551929453568162258970),(881,224306009833544),(887,100065759387671),(888,3481935),(889,3514703),(890,123709622419609),(891,3187027),(895,123707340349597),(898,3514711),(904,3514715),(907,396364600662482975),(910,1040445319886348313),(912,1824024375511933004),(919,16175120567),(921,3449191),(922,3481959),(923,355810211233259542),(931,3481963),(932,12322780866295170981919),(934,66528171720760),(936,36573880323514957748928556),(938,136351858401432),(942,3449203),(952,1053963823470993606),(961,15533140412437671641110),(963,413),(966,420),(968,4243215057748501389391),(976,544988887333396512),(977,871584749101432061770966245408),(979,69521499588920504027045927),(982,74962256293718162583183510),(984,74961444416261848979669079),(988,963870386419859479),(994,932353976664580118),(1000,26297162157928485549760526),(1003,72543814300093258337083419),(1004,126455045496879),(1008,83566574952471),(1017,10662731543242737508390),(1018,103367400792108542871592982),(1055,8043744286519219970071),(1056,1117015867252736089),(1058,2914833287466285522969),(1059,1121523315976249390),(1065,10551893420373096783894),(1077,8633846428353745231919),(1079,123155906756641),(1082,11142342353119804121105),(1083,720663361889640494),(1084,1085497266058690729),(1086,2941215),(1093,13872496542763753201752),(1096,68006320514335243818508319),(1100,1040455770146414638),(1106,17594266632214),(1107,47834259308566),(1110,8634112177563386011744),(1113,86441110935733452277014553),(1115,129206509478030),(1119,1053968764359983142),(1120,113813010628679),(1121,13892698183),(1123,12618117929806504124441),(1124,1121523315909517519),(1126,13892116495),(1128,9664602209),(1130,247715023680618510),(1132,63779392602162),(1133,927842139223859247),(1134,120960977617055),(1135,1040432129907769390),(1136,1040440377856114857),(1141,1035948325181448397),(1145,10551974489564368805902),(1147,113809185431598),(1152,3514721),(1155,4543715363933145492492729298616464),(1157,66194370657973198062354454),(1160,12766110732555360362522),(1161,124259109585010),(1163,3449175),(1166,10551893420373029634070),(1169,463901001410535438),(1172,9150593984536427307062),(1175,213310893555784),(1177,108203325485551235583762470),(1181,87418825547862),(1182,96768433111086),(1183,7933032308978427805810),(1187,3416411),(1189,225331384349017657608155389958),(1190,1058472920119394418),(1191,127008023109774),(1194,136899802136609),(1196,2454411749915450809171218067087383),(1199,13208413754460270542886),(1202,428),(1204,569514684466311517818929283094),(1206,14430150809),(1209,123159933321309),(1210,129206173802669),(1211,86441553801710807428620317),(1212,986375740105891990),(1214,927828387811295254),(1218,62129588371516),(1220,3947837444795876573190),(1223,13208332681418425950255),(1225,3416435),(1233,129207314800782),(1236,1080987066475610142),(1237,1085494518957596873),(1238,120410617757855),(1241,128658296430691),(1245,13355951674954057736271),(1246,3416427),(1250,1058466323049865370),(1251,7416487435123968778406),(1252,113810124955694),(1253,63779392733266),(1255,129207382008015),(1257,123709756620959),(1264,1035946125889749142),(1272,108207494967663784778072111),(1276,1058469622188712090),(1290,16107307087),(1294,1013431422864801934),(1303,8892371075658583056529),(1305,66528171753532),(1307,481935743771099215),(1312,1058466322378367130),(1314,1630365194696540234),(1322,1040449725517127830),(1326,3911061066183834943494),(1332,1085494518957400233),(1334,1053962173465329862),(1337,53332219789341),(1338,53332421574688),(1340,129204025581643),(1344,26391433527334),(1345,1013430876934185105),(1351,1080993118353580239),(1354,14161477815),(1356,297140974715081602774772285492),(1361,1058472370632253645),(1365,8486430115495793778730),(1366,10469777501),(1371,127008090284239),(1374,1040455773099507878),(1378,3210111814629971255306),(1381,240187873930778819719017537562),(1383,986406526230118514),(1386,1040449725315407986),(1387,986406526565662834),(1391,532359555005559852862892752910),(1395,1080993118353457354),(1397,27506272508047443628711942),(1398,198467486580808),(1399,534850550051423518200377278608),(1401,3763487111394866839558),(1403,50033282244637),(1406,1837521980254511180),(1408,931039717331005828323848421448),(1411,14020070494803673833564),(1415,120960977617053),(1424,222108463186019),(1425,1085496717980950733),(1430,123155906789409),(1433,129207717552333),(1436,123709823385689),(1437,11437373169657520111647),(1446,121510733349021),(1448,1085496717980852429),(1449,1121523315976560841),(1452,63779258589276),(1462,48384350765078),(1465,13893156939),(1466,1121523315238363340),(1467,1044962122311327951),(1468,932333094467485841),(1469,1058466323519627468),(1470,1040451924875927757),(1474,1396198901304148006),(1475,986399382491603098),(1476,1666395090622799925),(1477,1121511768352768114),(1478,127007486197961),(1486,940870701837844062742384443481),(1489,8154429267762761384050),(1493,126458200178759),(1500,127008023109787),(1508,100616052662426),(1519,8523328116583991533599),(1523,1013428126947156118),(1524,1080987069697146934),(1532,1824007878944710662),(1533,123709890822301),(1537,63473070155292609173970966),(1540,129207314800791),(1544,124807925784691),(1557,1040448076048335047),(1560,1080983771161567322),(1562,103915862720668),(1563,103915862761628),(1565,119302850756630),(1567,131956429406352),(1568,8855495628300300992587),(1569,8634112154473641828406),(1570,986406529988247702),(1579,1058472921126330575),(1582,1666447868322136114),(1583,416),(1591,8523382168583801094294),(1594,120410684514446),(1596,12349530278),(1602,8523382164185217736858),(1605,13825351777),(1606,15034073201),(1607,15033311311),(1610,12617969311018801094687),(1611,16107962574),(1613,1080987069696950302),(1618,113260301246479),(1619,20065632262),(1622,1013430876934217881),(1628,16107962512),(1631,132499272048727),(1635,93696215596118192817561625),(1639,15034073232),(1645,119853277708320),(1647,27808651527870649867649046),(1651,1841998088198283274),(1662,990912328974418034),(1663,16107815009),(1664,16711942350),(1668,118208171557006),(1676,124258908258418),(1679,1843312),(1680,1288114707726852110),(1701,1558295504352813130),(1712,1116992770998689846),(1713,103916131229846),(1714,100616052662429),(1725,2039904),(1727,132501755527201),(1728,13872496542763753201720),(1744,432),(1779,1080993118353178669),(1780,224306882388040),(1787,1842038771873669164),(1803,123709756661965),(1804,1751930493697449994),(1805,222654258995215),(1813,3431468238265322127366),(1821,1711431636585504828),(1823,108202661326189092844003375),(1824,65288746528713412862705809),(1854,16107962447),(1867,114856808354500720858873916),(1869,9150666051479267893455),(1872,14905478146905801613352),(1900,932332543637594209),(1902,824246153319227537),(1905,945838393240854617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc1b983750351 0xa40188013001a 0x207c00e8c9a80ab 0x24f40d58c110902) (w 0x1f340178c3712e6 0x9dc04880890c96 0xc94181816105f6 0xa40188013002e)) (q (w 0x1f5c0ac401d80aa 0x3a5c0d48671005e 0x1dec4b28669065a 0x1ce64d89730f0e) (w 0x154c44c805502d2 0xa400e8013001a 0x192c00b401d8062 0x76009832b003a))) (q (q (w 0x2ee440f864b01c1 0x44c07a800d002e 0x155a014c01d023e 0xc63f187c709f2) (w 0x56401781870461 0x15607a89650cd2 0x1544a38911107d 0x3d464d8c5f114a)) (q (w 0x1563258973064a 0x25cc00484e51861 0x1b8440f80f50c96 0x259433487110062) (w 0x44c02a80f504a2 0x5c00e8029023e 0xdcc10d81a88013 0x22432581c902f2)))) (q (q (q (w 0x23dc1c8401d8606 0x1944aa4029849e 0x2400e85531132 0x7600680170026) (w 0x74018c11312a9 0x4c19580170012 0x2600b80090062 0x4e47b82690ced)) (q (w 0x17f40858e3b1045 0x229c0f286370886 0x1b8401780190906 0x19a43bd87170162) (w 0x25943c387f707ba 0x207c3ee832d0c96 0xd842c581c106f6 0x34004801707b2))) (q (q (w 0x1ac09f40198246 0x9a401381f10cee 0x11ec1af807f187e 0x17e45c5862b0c1e) (w 0x192c5d1843b06f2 0x5c2c581c107b2 0x1f445f4401d801a 0x19dc5c5802f0836)) (q (w 0xb4325881f03e2 0x1f7432581cf0352 0xf0400e837d0732 0x4d41a180190372) (w 0x70400483390662 0x6a41ec83610b16 0x83c0068017039e 0x1ee445240198012))))) (q (q (q (q (w 0x2e2c31589a901da 0x23c040822f033a 0xdec00982b3010e 0x7040ef80f50c96) (w 0x5c1ec8009027a 0x9a44e34013801a 0x18ac23d837d187e 0x21c047822f1716)) (q (w 0xf6409e81df0c96 0x4c00681c1002e 0x640e781a90012 0x54408983428027) (w 0x754159401d826a 0x26a44838396805b 0xbc04780811716 0x68c32581470ce2))) (q (q (w 0x2ee40438009005a 0x7413f800d002e 0x4c00c80090052 0xd0c09a8150803b) (w 0x47c03982108053 0x192c08980290346 0x640068339002e 0x4e004801d0026)) (q (w 0x6a42cf8543108d 0x34107802d03e6 0x16dc1c187470226 0x4c09288271052) (w 0x340048339002e 0x1d1c07b88288027 0x7cc19c80198706 0x85c2a1800d0656)))) (q (q (q (w 0x7600480170026 0x325a014c08f04f9 0xa400e402d8c96 0x192400480170026) (w 0x260068069002e 0x193c10589c90299 0x4d419888290156 0x73c13a813303e6)) (q (w 0x4d415e8009001a 0x2400681cf04ea 0x272433881688027 0x14f446e81e8802f) (w 0xcb4048808902ca 0x12441682110606 0x4c32780dd00a2 0x4c0df800d0012))) (q (q (w 0x62009c013041e 0x7cc2fb801d8a86 0xa44147832b056e 0x6940d382750672) (w 0x4e004800d0026 0x4a014c1190011 0xa52009c0090232 0x1bbc16540318096)) (q (w 0x113c00940498fee 0xc40e78029002e 0x3400480dd00a2 0x150c0f980188063) (w 0xce400981a9108e 0x660e7800d0062 0x12e0b688770bb1 0x7cc00c801d042d)))))) (q (q (q (q (q (w 0x3401883390026 0x2408c8031041e 0x193419680d88027 0x73c40f821106e6) (w 0x7a200cc0dd00a2 0x39c0b4832d03aa 0x73c41680170032 0x7a200bc0dd00a2)) (q (w 0x22419681d5065e 0x5c0b6816502d2 0x73c0148649105a 0x2406e800d00a2) (w 0x4c41bb40178026 0x1a844e4837d06b2 0x6a41dd858704d6 0x19241f380dd039e))) (q (q (w 0x4c004800d002e 0x6408c820e8033 0x36a00cc0170012 0xa3c08d87cd0c9a) (w 0x6406e881f034a 0x4c00480170c92 0x1934147811b0096 0x6940098009002e)) (q (w 0x4e00481190032 0x4c46f800d00de 0x1e0a004c00d0012 0x20b43fb848d0162) (w 0x23344af400d903e 0x2aac009c1b50696 0x7cc412882d0fee 0x20a400483830e6a)))) (q (q (q (w 0x6603687cc802f 0x1fda00ec37f02b1 0x1cd4412882d0026 0x4e55588290706) (w 0x9200ec01d0a6d 0x7411d85ad0b6a 0x1f742cb88250fee 0x1e1c3a989650cd2)) (q (w 0x5c00485510026 0x1fdc1a388268027 0x1cd4012c825105a 0x2400988290706) (w 0x9dc1d0817e8027 0x9405881b50596 0x1cd42a887dd104a 0x1e3436088290706))) (q (q (w 0x5c00985e30fee 0x11fc1f040138012 0xb1433c82dd05be 0x97c12e81a104f6) (w 0x1b041c186671502 0x6ba00bc1b50f1a 0x1a9400b81f31bce 0x22dc57383a31c36)) (q (w 0xbc652803b151e 0x165c2a88825003a 0x1f743fb89650cd2 0x9ec37d8474802f) (w 0xdbc4c4865f0a46 0x7fc24f80ad0162 0x18ec1a085750aee 0x209c4f889b3036a))))) (q (q (q (q (w 0xa61c18735104a 0x317c4c989bd0fee 0x2441480170fba 0x386c75040138026) (w 0x199c1a58a81047e 0x63200bc1b50706 0x9dc13d801703e6 0x20940da8b3b0596)) (q (w 0x178c058878d0d82 0x20a43ee80090fee 0x19a400e40138026 0x1394411401792ca) (w 0x760a7864d1042 0x1ab4018c96d09b9 0x12c00e82c88097 0x5c0178b511346))) (q (q (w 0x1e3436081b50b2e 0x32fc3c1401d8012 0x268c00e881f0162 0x1e342a88013194a) (w 0x242cb8017005e 0x1fdc3ee8825105a 0x9ec17082c4803b 0x19740d881a08097)) (q (w 0x2b40ff81f70a8a 0x1cd429b834b002e 0x1b040da804b0706 0x197c1e740518f1a) (w 0xd2c05681d903fe 0x6d42ae85371246 0x109202ac3830e6a 0x1ce439e86f717f2)))) (q (q (q (w 0x236422183930b02 0xb04161874d0c4a 0x17fc3c3876b035a 0x7643124065815a) (w 0x90c122898905ca 0x22fa025c0650096 0xbc65280699186 0xda028c1b500a2)) (q (w 0x1541b0802f008a 0x1441808869131e 0xde1c187350ba6 0x1463ee8009104a) (w 0x28cc31f83d11c55 0xd0202ac001053e 0x8402a81b70016 0x2594334853702b2))) (q (q (w 0x1e343ae85ed0ef6 0x1dac1c187350ab6 0x37a4519400b8f0e 0x432f87ff053e) (w 0x2c020803b0c9a 0x358440185ed0ab6 0x1f6c0fa8c43100e 0x1cd43ae80511002)) (q (w 0x1e1c1c1878d0ed6 0x60098009003a 0xd2c0ec81f701c5 0x106c4e5400b9246) (w 0x4c3248000803b 0x75c10c82628003 0xfa010c9230696 0x11440e864d1346))))))) (q (q (q (q (q (q (w 0x35fc02d8021005e 0x9ec164800f0ba6 0x2c43c686c10596 0x1fdc00481b50bc6) (w 0x209400980010c92 0x35fc02d8020807f 0x1a440e40518ba6 0x9ec028802f008a)) (q (w 0x2c40da82c90596 0x1e3436085e30fee 0x4c01f88250012 0xdba000c7dd0002) (w 0x199c12040138716 0x329c0d7403f8706 0xe84108401f803e 0x1ed445b803080ab))) (q (q (w 0x56401788a5014a 0x259433486e1103e 0x3d40ac8ca501ea 0x244b286690002) (w 0x1572018c7f70fba 0x1cd40a2898f0026 0xda009c1b50706 0x2401888250c92)) (q (w 0xdc0148012806f 0x22940ac803b104a 0x19a400080f5066e 0x1d741c1874712ca) (w 0x1f7400480310f1a 0x253c40e40138fee 0x11401786e1103e 0x2072014cda10d0a)))) (q (q (q (w 0x1b340044031808a 0x207c0588536806f 0x10644fc8c8e80d3 0x3d440e88290f6a) (w 0x1a1405080a502b2 0x4c0348da10a6e 0x11ec2a3801c80d7 0x17fc5fc84af0e56)) (q (w 0x20b43da8821192e 0x2c40568159103e 0x14dc34280a1014a 0x165c2aa806b1b42) (w 0x763ee8013005a 0x90c1228219003d 0x2b403286b3003f 0xcdc4be8da10162))) (q (q (w 0x2bb2032c82d103a 0x194004406b87f2 0x19242e985970aaa 0x763ee8013003a) (w 0x1f7400e80310011 0x50c4358168803b 0x4a43e6819300cb 0x177c583832d09d2)) (q (w 0x209c41487b5142a 0x1dec036c0f5105a 0x56429b80a50f0e 0x207400489650cd2) (w 0x2400e802d0062 0x209c2ff804a80df 0x1e1c3b586c5105a 0x15540568da10d66))))) (q (q (q (q (w 0x240ac86490ba6 0x259433486950a6e 0x24009806f0062 0x7a00ec7dd003a) (w 0x150c20d85f10586 0x56440f803714aa 0x1d7405080b1015a 0x1e3429b86690d66)) (q (w 0x7e00489651b42 0x121466f8163099d 0x165c00f403189de 0x154c01b8068803f) (w 0x253c00e401f803e 0x35ea01bc02f0026 0x62019c8210066 0x1e7c02e809b0332))) (q (q (w 0x19a41ef882d0616 0xf7c01989650e0a 0x207c0048035005e 0xa40a789a3006e) (w 0x7c01785550012 0x176a019c013003a 0x8ec24f82c903b6 0xe8c2db85a1047a)) (q (w 0x1b1401783f3104e 0x26f43c387531b42 0x53c414800918be 0x2400f80330052) (w 0x2bca00fc013003a 0x207c2e0803d0712 0x208c3d0882c8053 0x108c01840379042)))) (q (q (q (w 0x20b430088228063 0x1b3401ec81f0162 0x193432480090aa6 0x2c41ef80288097) (w 0x1934020803b103e 0x19242aa85370096 0x1b3440f80b1003e 0x4c00e80330aa6)) (q (w 0x4e3fb87dd0012 0x8e40e1812d0351 0x7616a82db031a 0x4e405080f503a2) (w 0x4c004881d12fa 0x664078401f8fba 0x32c16c87b50fb2 0x222c6c0848305ba))) (q (q (w 0x25f42ff8a150142 0x2094414881d105a 0x325c32587870ed6 0x7e00f80090026) (w 0x192014c3a315cd 0x13a409487cd032e 0x1dec2ef8b07065a 0xcdc50a878701ea)) (q (w 0x2440e8827105a 0x20a40168c97003e 0xce324801f8fba 0x9dc329841b18dd) (w 0x4ac22a404b803a 0xffc025881f091a 0x1d7405080f51042 0xcdc28089010ed6)))))) (q (q (q (q (q (w 0x25943c3878d0e6e 0x1554411882d0bfe 0x12e00485d30b2e 0x336c1d484ef15bd) (w 0x1cdc05082cd1042 0x99a02ec827008a 0x208c02e881f059a 0x4c00f80330096)) (q (w 0x207400f864d0012 0x7c39780128067 0x1ed200fc7dd0066 0x11c40f80a7009e) (w 0x192c41185370142 0x11e03d88208067 0xec4a7881f1346 0xf7c2aa8033005e))) (q (q (w 0x12e32588230012 0xa9440f80a10061 0x208466d838d0546 0x208c0258551151e) (w 0x19242cb83df0012 0x7c4b287110c96 0x47c16740318026 0x11c025c00903a2)) (q (w 0x253c40f864b1046 0x1554019802f0076 0x2082019c3df0012 0x145c1698277099a) (w 0x14dc0ac80a101ea 0x1e1c3bd89650cd2 0x317c4de878d0eba 0x8f446088be808f)))) (q (q (q (w 0xe8c31d8047005e 0xcc08888251366 0x317c4de80091052 0x7c0188649104e) (w 0x9dc62e40318026 0x1eb400e8a550a86 0x273c1d2864e8067 0x2fe4590405d8772)) (q (w 0x19641688210afa 0xcc40f80af00ba 0x1d74050815901ea 0x25943c685370cd2) (w 0x4c2cb85550062 0x1940f64033803e 0x259438885971042 0x1044a7881f00ba))) (q (q (w 0xc40048033005e 0xb3a019c01f0aaa 0x3d4032c00903a2 0x1a64b2866902b2) (w 0xe8c453814f02bd 0x108c1fa83f306c2 0x2594388881f1042 0x3a6c034804b005e)) (q (w 0x4c00f80330aa6 0xa8c00440338062 0x1ed405b851680d3 0x207c4108423118e) (w 0x25943828009105a 0x1544547806903a2 0x3dc11e804680d3 0x20a44d98933020a))))) (q (q (q (q (w 0x1ccc4168827104a 0x2462f89bd0f1a 0x7c018803300d2 0xd3441040338026) (w 0x174c41688230a02 0x19344b289010b2e 0x1a61e9882c808f 0x2adc5bb84830ae2)) (q (w 0x1e1c3b580470aa6 0x12c326830a80df 0x11c2aa83df103e 0xcc018801300de) (w 0x1934201401f803e 0x4c018801f0066 0x87c18982d48027 0xc8c096811f1812))) (q (q (w 0x4c3ee401f83a2 0x1ed424c87cc8027 0x20b448e8657024e 0x2c40b68009103a) (w 0x1e1c3bd89650cd2 0x325c59980130bc6 0x208a018c02d0fee 0x2b12006c00f001a)) (q (w 0x108c08188a707f6 0x1e0c410891d090e 0x2c440e882d1052 0xc43c689650cd2) (w 0x4c2f187f7001e 0x1b2018c02d0012 0x2074416891d0cae 0x259433487f70162)))) (q (q (q (w 0x4c2f187870ef6 0xb6018802d0012 0xb9420f806b0b01 0x1d3464a80690716) (w 0x1934411848d0e2e 0x1c143b58649105a 0x178c40e89650f0e 0xb42e985550026)) (q (w 0x2bac6a5402d8fee 0x2352018c369158a 0x178c3fb80b1194a 0x407a80090026) (w 0x74415e402d805a 0x24740508287023e 0x1f34325882d024e 0x2594334800902de))) (q (q (w 0xce00987870ef6 0x60c1b088e10531 0x194c1d182770e92 0x141c416841b05d6) (w 0xcc325811704ae 0x1e34379875d192e 0xb4004881d12ca 0x106c0b683ca8067)) (q (w 0x178c4b2870504ae 0x1c84057833e808f 0x151c30f872b0cba 0x20b41b185ff0afa) (w 0x188467f88230c96 0x207441488210846 0x178c4b287110aaa 0x31e2019c0130066)))))))) (q (q (q (q (q (q (q (w 0x1124267404b85f2 0xe241b480310b22 0x2594388833f114e 0xa6415440318846) (w 0x2cb44378117145e 0xa1c0d440698c9a 0xc441380a1046e 0x2cb44378a2f06c6)) (q (w 0x207421186210aaa 0x178c4b287111042 0xcc3268d7f00d2 0x2ca019c02d0026) (w 0x45c02285c50746 0x178c4128b2d103a 0x14fc599802880d3 0x2074325804501fe))) (q (q (w 0x1e343998551001e 0xcc009802d00d2 0x1f6407840298012 0x28424182f90096) (w 0x8c3fa8791105a 0x209440e886f1042 0x178c4b2870502da 0x2bc2c884d48097)) (q (w 0x218401884010292 0x108c31080a30046 0x2594388864b1042 0xcc01485e30096) (w 0x20740048013005a 0x16409d80748047 0x138c5c382790022 0x21bc08b85c50746)))) (q (q (q (w 0x1142f1816d165a 0xcc41280090c9a 0x4c011881d1afe 0x2084448804a8023) (w 0x209440e83670022 0x178c004802d0066 0x45c64240118026 0xd7c2198b0e8047)) (q (w 0x193a014cb2d169a 0xecc2a9802916a6 0x2cb400880230772 0x2a3c032402d8026) (w 0x45c01685510002 0xb60088013165a 0x17fc41384e916b1 0x1bd4416805d1506))) (q (q (w 0x5bc0b888290c96 0x44009802d1c2e 0xbac1dc82088063 0x2401882570a0e) (w 0x92018c02d0022 0x2a3c41480530c96 0xc43c687330aa2 0x44009802d0012)) (q (w 0x45c0328000805b 0xc42a88a8f005a 0x162c0d4402d8022 0x60c17e811b0c6e) (w 0x17ac2f885fd04ee 0x1d741b986b70a86 0x108c45383610f1a 0xfc426a40318bc6))))) (q (q (q (q (w 0xce4b2871111aa 0x3d401885530d6d 0x229c24183610066 0x443fb80b1192a) (w 0x2084211886f165a 0x178c00489650e0a 0x21bc027802d0026 0x343c640318026)) (q (w 0xc6018864e801b 0x20843e6842315ed 0x12e009802d0bc6 0x9dc0c685a907d9) (w 0x1e343ae85430be2 0xcc07a86b70aa6 0x208421188a706c2 0x178c3fb80b10012))) (q (q (w 0x14e0098011005a 0x4c2f183611121 0x17c413b88e080b3 0x6a202ec5430352) (w 0x16402e856f0386 0x1d7415481d50236 0x14c41084230f1a 0x178c01680310096)) (q (w 0xc602581130026 0xce45383610065 0x1fdc00080b101ea 0x208421180310022) (w 0x13c00985e3005a 0x502025c01310de 0x20a4025882d0bfe 0xc43c3876b104a)))) (q (q (q (w 0x54a025c0130bc6 0x133c0a484e91672 0x2a8c57383a302be 0x1c142a8800f02da) (w 0x178c21189650e22 0x1dc42a0404f9042 0x5245b9815e80a7 0xd840298483067e)) (q (w 0x2594388816d1122 0x12c410804f0bc6 0xb400980310022 0x154c4d58028805b) (w 0x44011845d0766 0xc60098b2d005a 0x32025c2710bc1 0x4c01680310c92))) (q (q (w 0x8dc35881a8801b 0x1242027c86f165a 0x1c14453846d015e 0x9c001405392ca) (w 0x14c1b08a6d0532 0x149c2cc84f309ee 0x5b44b28c5f0e22 0x178c211886f165a)) (q (w 0x28bc02788270bfe 0x20b40188821001a 0xb40088d7f0c92 0xca001c01310de) (w 0x3d408b88210846 0x178c3fb80010162 0x4c0018b2d0022 0x2dc04a83be8003)))))) (q (q (q (q (q (w 0x23ac032802916f6 0x35fc4378113001e 0x45968003005a 0x3902006c0130022) (w 0x2dc04a81a9087e 0x8dc15481d10236 0x22b42be40118226 0x1c400688210022)) (q (w 0xc0008649105a 0x178c0078b2d10de 0x1934009802d1afe 0x59a000c7dd005a) (w 0x2240b5400380ae 0x3422006c00900ae 0x46000800900ae 0x36004800d059d))) (q (q (w 0x1f343da803914e5 0x1b4a009c1d30562 0xac455687b50e3a 0x20a441188d103a6) (w 0x1912013c001192e 0x1346d086b30f4e 0x20a4061816b005e 0x208c00988d08053)) (q (w 0x24014881f1052 0x4640008027192e 0x7400340138002 0x2406381d10546) (w 0x7600f8064800f 0x123c3cf8edd0f69 0x20a44118cdb082e 0x400e8007103e)))) (q (q (q (w 0x408c8013192e 0x4e29f881c800f 0x325c02680b50301 0x400fc16502ce) (w 0x408c800702da 0xac402b8224800f 0x154c3668024804f 0x30c76c816a804b)) (q (w 0x208c4148c970002 0xb61588cb88053 0x1fdc00086570f6a 0x1c4168029103e) (w 0xc2a014c0010232 0x155464b8405003a 0x20a42018823103e 0xa4003800101ca))) (q (q (w 0x7a003c0010232 0x1c0b680010232 0x1e200ec649000f 0x24043d1801512e6) (w 0x208c25e801f92ca 0x146422b82b88053 0x7e00f830f1646 0x30c00f820913c1)) (q (w 0x15c00a80290aa2 0x30c0b58823004e 0x207c377890a802b 0x7400380151082) (w 0x1ec40048001004e 0x1c00a8841103e 0x240008027003a 0x7c3a6885c803f))))) (q (q (q (q (w 0x9c35680151082 0x1c0008009003a 0x207c42087b0802b 0x236c6b182bc803f) (w 0x240e882a90182 0x5fa00ac0150002 0x30400040299ac6 0x69411c8aee8063)) (q (w 0xd0c1ac86490982 0x25d409b819f0a32 0x10e4219808502ca 0xee44e78279009a) (w 0xce4d189c51812 0x208c41685011041 0xcc2cb85d30c92 0xce0008007002a))) (q (q (w 0x13e000804d1a11 0x410480c31889 0x30c00040538012 0x2e241c9800a80b3) (w 0x209c4d989f119b6 0x1ccc41187f7104a 0x1b3430c878d0eba 0x2e0b5802f0aa6)) (q (w 0xf3424b825b0ea1 0x336c3cf89231712 0x209441389b313e2 0x1ccc41187f7105a) (w 0x317c4de878d0eba 0x5ac017800b00bb 0x1b34027805300b2 0x542e980010012)))) (q (q (q (w 0x2e0198553000e 0x24027c089059d 0x1adc00440538066 0x26b41f586490242) (w 0x24167820904ee 0x5ac0198553000e 0x166000801500a6 0x7402e83df078d)) (q (w 0x5ac017804d00b2 0x24005881f00a6 0x2e01980150002 0x6a41908a690805) (w 0x7446b1818d025a 0x1c32480310552 0x408c800b00ca 0x161402581a88017))) (q (q (w 0x4b42d38a410506 0x22c197817d135a 0x240018089004e 0x2c0b68165000e) (w 0x9c00f40158002 0x1924005800f0012 0x2f2400a80070002 0x56000800b02da)) (q (w 0x26b452085a710f1 0xd2c319401d84e2 0xa0c0d4801d0952 0x9c045817d0f6a) (w 0x6340f980c10fee 0x154418d80030112 0x178c0038009002a 0x5b40b28167005e))))))) (q (q (q (q (q (q (w 0x7a00ac0010016 0x5940038649016a 0x3c0b68015059a 0x2f2400480010016) (w 0x464000800b02da 0x13407c40078002 0x5608c816d02ce 0x1e000800b000e)) (q (w 0x44005c1910469 0x592008c0070002 0x22c00ec0570322 0x2af4009401f98ea) (w 0x7ec15e81a5038e 0x5940b38089005e 0x7c4d683a30322 0x400480070022))) (q (q (w 0x4c02b8a1c8027 0x1c004801f11ba 0x740b540138002 0x400480130182) (w 0x192c3554013800e 0x644111832d003b 0x7e0008013000e 0xc54196801d000d)) (q (w 0x4004801f00ae 0x195c41640138026 0x1fdc325801d8f6a 0x35940038011103e) (w 0x1c00080130316 0x4e0c88b788023 0x16b402a85c71869 0xfa00fc18d0422)))) (q (q (q (w 0x2400f81f30b1a 0x1c62b85510026 0x4061816b005e 0x7e37781e68027) (w 0x1c00083b913a5 0x1c14325801e804f 0x207c003802712ca 0x207a008c0110026)) (q (w 0x192c3fb8235003a 0x400380110316 0x4b46b183428023 0xaa40c686ff0182) (w 0x1c000801103a2 0x4e32580068023 0x1c0c8804f02c9 0x400680090002))) (q (q (w 0x9468f400d8022 0x243c687330c96 0x36003800d0022 0x207c009801d0fed) (w 0x84c014400d801a 0x145c0e18755060a 0x744060821f05aa 0x24008800d0026)) (q (w 0x7e4003400d8002 0x408c800d0002 0x1e2a6831c8003 0x209405281b5025d) (w 0x1ed43ee87f7103a 0x28407a8108801b 0xac004885302b2 0xac00480450002))))) (q (q (q (q (w 0x22008c6730002 0x1ee4437801392fa 0x150200ec001000e 0x49428383330986) (w 0x4c00081e302da 0x400387b9003a 0x8643308076803b 0x19ec4b4834f0e32)) (q (w 0xb8c16f80a5036a 0x3294412800d11e6 0x208c3fb881d0f6a 0x368200fc86f0fba) (w 0x9e0528025871e 0x7e00e801f0011 0x86436083170595 0x6d44b4867f069e))) (q (q (w 0xb8c3f082df1166 0x1ed46528825001a 0x43ee87f7103a 0x17a006c01d0012) (w 0xa63da88250a4a 0x178c3fb864b105a 0x7400f800d001e 0xa0454a400d8012)) (q (w 0x414b854d129a 0x7e00887dc803b 0xce4378031801a 0x1ed45d580a70409) (w 0x178c007801d0fba 0xc4019864b001a 0x1fdc42287dc801b 0x21bc00487b5103a)))) (q (q (q (w 0x1fdc3f0897c8063 0x106c46340338012 0x12544b28c030e0a 0x1ab441680010f6a) (w 0x178c3fb87b90c96 0x1f740188033001e 0x150c0f980988063 0xea42db89bb0b42)) (q (w 0xc400780108067 0x19cc48e403f8fba 0x1f743da881f014e 0x3d4000802b0012) (w 0x34018803f00ca 0xc62748cfc801b 0x191c56782771709 0x474018403f823a))) (q (q (w 0x3c0008cdb0da6 0x88441684a1001f 0xc641187b5001a 0x240be810f05cd) (w 0x3f4014404b8002 0x207c2478d01105a 0x1ed400488230062 0xc632580298fee)) (q (w 0x12b2005c00b1429 0x2c40f86ef092a 0x1ed440e800d0002 0x20b435680290fee) (w 0x2e014864d0062 0x408e80c10211 0x43c0be8cda8053 0x3401480c10212)))))) (q (q (q (q (q (w 0x20b425080010016 0xc63da88231a02 0xa40f180c10a2d 0xa600082970012) (w 0x285401980671041 0x209c14b881d1052 0x192c0008c5f137a 0x2c00680310052)) (q (w 0xa32005c0310c9a 0xca2006c0010a9a 0x242a014c0010a9a 0x6d43314031823a) (w 0x1fdc4148825105a 0x2943e240338f6a 0xac3ee87b50fee 0x4005837b07be))) (q (q (w 0x1fdc0138824809b 0xac00487dd0f6a 0x9e000800b07be 0x2084052859502b5) (w 0x1f743da87f71046 0x2adc5be802f0906 0xac4648b75129e 0x13e000800b07be)) (q (w 0x9ca029c54d151d 0x1f743da88230e3a 0xac02787b9103e 0x192c000800b07be) (w 0x20840bb8d7a80ab 0x15400487dd0f6a 0x652027c04f103e 0x13c01340558002)))) (q (q (q (w 0x15e1bf84e4809f 0x16640f849501f9 0x1fdc027882d009a 0x400583df0056) (w 0x30aa013c0270f6a 0x2409a86b71226 0x13600083df0056 0xf7c01580fd0fed)) (q (w 0x1ed424a80010016 0x178c437864b105a 0x1934019404f804e 0xac2f18009009e) (w 0x192c000800b07be 0x331a013c02710de 0xc466d403386b6 0x1ed401c88230dde))) (q (q (w 0x207c32583df0056 0x4005802715aa 0x1640008ad48063 0x1fdc01887b5105a) (w 0x2c1ef802b004e 0x1542af40318002 0x1fdc00080091046 0xf7c01586490c96)) (q (w 0x186401880270016 0x9dc024404f8002 0x47401f82cf103e 0xac3fb80270012) (w 0xfe000800b07be 0x24325855f1045 0xf7c01587f70c32 0x13bc5ce40598002))))) (q (q (q (q (w 0x1e1c3bd800119b6 0x17641385b71042 0x1640da835b007d 0xf7c01587f7104a) (w 0xc4027854f0012 0x400580270c92 0x207c08c809e807f 0x20b46d086c5198e)) (q (w 0x41ef802b0fee 0x9c3da88250012 0xc60058031007e 0xc4014864b0029) (w 0x20b201fc0270016 0xfc025864b01fa 0xc43fb85e30072 0x1ed400083df0056))) (q (q (w 0x18fa013c00b004e 0x17f412e85bf0036 0x106c1b685f9062e 0x3341718b6d08e2) (w 0xb244148277053a 0x1b1438286490092 0x2594416877b0d66 0x6d401987871b42)) (q (w 0x1ed43778027104a 0xc43fb85e30012 0x400583df0056 0x1cdc1c788348017) (w 0x6e00480011b42 0x22013c3f912b1 0x852012c001004a 0x142c19940318002)))) (q (q (q (w 0xe605c85148067 0x6e40f80b10035 0xfe0008195192d 0x12600580010679) (w 0x200449483670be9 0x207c00d87ff0ff2 0x192400680010092 0x40ca87dd007e)) (q (w 0x9200dc001050a 0xfe3fb88250162 0x339a003c001000d 0x14dc2058afd0206) (w 0x20840588a75114a 0x1263fb88231052 0x20a464586cd103e 0x1f7400d80091046))) (q (q (w 0x4a025c0010a9a 0x15c01240138162 0x2084024804f903e 0x243fb8823104a) (w 0x6c2cb804b0fba 0x473e802a8093 0x329400b40498092 0x13a00bc7f7104a)) (q (w 0x208c4128821007e 0x122025c0090fee 0x1e8441e404f8c92 0x2c439b88331062) (w 0x6c0048007103e 0x132003c7f7009e 0x42a6800716a2 0x165c02540078092))))))))) (q (q (q (q (q (q (w 0x1e3ee80070036 0x1c024801d00f9 0x1fda00dc64b000f 0x14c018881f0026) (w 0x4e00080070c9a 0x2c00084af0071 0x1a5443e8674803b 0x20a42b9801d103e)) (q (w 0x193400487f7104a 0x20b4003881d194a 0x268c00480130036 0x5a009c00101ae) (w 0x400981e30b2e 0xeb200bc009000e 0x207c01280d10142 0x1fdc4128017007e))) (q (q (w 0x1c000801303c6 0x2f7a003c01f0fba 0x6cc2d2865f012e 0x4e00480010356) (w 0x75c14e825d062d 0x4c59d82cb0486 0x2c400088d50206 0xe0c333878d0d82)) (q (w 0x310426940138012 0x4c017814b116e 0x13bc62f8947192e 0x4414800d1042) (w 0x208c00385e30fee 0xda44a5400d8c92 0x1c5c5b683f907fe 0x1234058881d1596)))) (q (q (q (w 0x3401440138bc6 0x17e42fe861e801b 0x10401d841b14ba 0x140ae84d109a6) (w 0x2cec1658277053a 0x1e3433487110d82 0x15441084ef12ca 0x2c42cb8c8d07be)) (q (w 0x20940da88230bc6 0x2400387f7001a 0x192441440058002 0xc344144005800a) (w 0x5e00387f71046 0x14a471f81f314f1 0x1acc3788735048a 0x55c65287070e06))) (q (q (w 0x1fdc0da85e3103a 0x8200dc009000e 0x2cec1fa82e1005e 0x1e3438b86c106c2) (w 0x123400b85d30036 0x20940da8005105a 0x16c0048823001a 0x1c2f187f702f2)) (q (w 0x2dc00540058fba 0xb5414580a8801b 0xd44096800d03fa 0x5e0058001052e) (w 0x49400b864b0009 0x126200dc001000e 0x5c002816d0066 0x400381250016))))) (q (q (q (q (w 0x15cc3f98184803b 0x20944168261036a 0x32400080091052 0x165c00e81e30016) (w 0x193429787f70246 0x1c0928017000a 0x163ee801b0002 0x122c24283351531)) (q (w 0x2c41398b59130a 0x2ab467f8201103e 0x186400580011052 0x19243e68005104e) (w 0x41eb8cfc800f 0xbc04e4017822e 0x2c0008c970a6e 0x5c40f80b10c92))) (q (q (w 0x19ba003c823000e 0x26141c6840b0896 0x20a45568a7316b2 0x1441386190002) (w 0x9200bc6490f9a 0x209400b811705d2 0x1fdc0008823000e 0x208c02e8828800f)) (q (w 0x192400280070c32 0x9c4be40078fba 0x34841744017903a 0x19a4000897d194a) (w 0x2ada00dc00912ca 0xf4005801b058e 0x208200ec7f7000e 0x5e411882d002e)))) (q (q (q (w 0x7e00e80070012 0x120c010ccdb1045 0x7e00e801f156e 0x1c00f8037103d) (w 0xc7200ec7f7003a 0x74002854f0002 0x18040128864803f 0x9442b40278162)) (q (w 0x7c40f80b1004e 0x7e3fb8007003a 0xf0c0818e19125d 0x207c050893f09ca) (w 0x5c0128497093a 0x20944108021006e 0x2c0008823105a 0x7c003801d0012))) (q (q (w 0x1f7400887dd0fee 0x29142a186b6800f 0x8c04e83a307d6 0x2c3248829192e) (w 0x49462f89bd104e 0x1400480070002 0x34642598828802f 0xb2c13b86490bee)) (q (w 0x5c2a78825036a 0x1b0441180b1104e 0x24000878d122e 0x1c2f187f7000a) (w 0x5fc2a1817a802f 0x17f40b981350bee 0x20a44c28b59065a 0x317c4de88270c92)))))) (q (q (q (q (q (w 0x400b882109de 0x1f744118007000a 0x1b8c3048b00802f 0xf340fb8df70e7e) (w 0xab42a185a3148a 0x400485551806 0xaba00ec7870ed6 0x153c4128d19036a)) (q (w 0x2d341d18385003a 0x106c58784e70a12 0x209c411848d192a 0x26f40588017105a) (w 0x1e3448b86c118be 0x178c3fb80050012 0x1c0008125022e 0xe8c1ae801c803f))) (q (q (w 0x209c00983ed14da 0xe1c62f89bd0162 0x1c5c1b0801f1042 0x208c2468c950836) (w 0x1e3448b8017105a 0x1c3fb85e3000a 0x71435d80508027 0x2cec165882905c2)) (q (w 0x4c41281b5061a 0x5c41680011046 0x243c686c10162 0x1f7400385e30fee) (w 0x6ac00681fc8027 0x7cc0008009048a 0x992006c3830cce 0x2c000831105ea)))) (q (q (q (w 0x7600082ba802f 0xbd400b806304a9 0x4c1a8886b0016 0x409280050012) (w 0x7200bc00702f2 0x49400980170532 0x192c003c001000e 0x2c401a85368027)) (q (w 0x5e40f87f70f3e 0x19a437080f505cd 0x6c0628965103e 0x1400080090fee) (w 0x32b4125401b800e 0x42578ab701a6 0x7600280070016 0x66401780191949))) (q (q (w 0x207c00b804312ee 0x20844b28669003a 0x1c00580090fee 0x257c68f40178036) (w 0x207c0508be706c2 0x20b401f81b5004a 0x2c00487f7104a 0x5c009878d0e66)) (q (w 0x49200bc7dd000e 0x1c0008017008e 0x2fec18c8bde8033 0x20741d18b8d07da) (w 0x1a5c2a489bb148a 0x402d81850d0e 0x48c3fb852f0192 0x2c32688290aaa))))) (q (q (q (q (w 0x6cc36e8c3a8037 0x105420781ff0a82 0x11843cf887500c2 0x209c41088290036) (w 0xe0c3338c5f137a 0x5b405880130032 0x19343fb85e3000a 0x1c0008017024a)) (q (w 0x4c19440078012 0x1400080070a9e 0x1e00880058fba 0x4941a8800d0009) (w 0xac0048045000e 0x163ee8001000a 0x2b5a003c1eb0015 0x360058001017a))) (q (q (w 0x46002802d0015 0x2adc20d8a371039 0x25cc41084831dc6 0x2f415f800d001e) (w 0x209c41688230016 0x3600286490052 0x123408e83fd12f1 0x3440f803701aa)) (q (w 0x208c41687870e32 0x4400286490016 0x2408e82e6801b 0x5b4003400f8002) (w 0xa003c005001a 0xac40054003821e 0x4e667800d800a 0x186c22587330825)))) (q (q (w 0x6d40dd878d14ea 0x1e7c02a882d1042 0x243fb8823104a 0x165c009800d0ba6) (w 0x1c00880010c92 0x8401b893a800f 0x443248007001e 0xa003c001000a)) (q (w 0x1c2ec816d002a 0x7e40028009001a 0x422001c00b000a 0x1400180bb0232) (w 0xb0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h40 h55 h59 h61 h73 h95 h96 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z4044,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,Z1043,(R u40 Z2017 40),Z2968⟩,⟨(R u73 (R u65 Z437 65) 73),(R (R Z1256 u9 9) u17 17),(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨Z632,(R Z1443 u96 96),Z2351,Z3719⟩,⟨Z795,(R (R Z1796 u67 67) u97 97),(R Z2670 u50 50),Z3876⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4069 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),Z2070,Z3091⟩,⟨Z512,(R u18 Z1297 18),Z2242,Z3506⟩,⟨(R Z668 u69 69),(R Z1494 u95 95),(R u63 Z2392 63),Z3763⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1850 u104 104),(R (R Z2724 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z317,Z4115,Z317,Z317⟩,(R Z1153 u55 55),Z2117,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u73 Z550 73),Z1349,Z2270,Z3575⟩,⟨Z720,(R (R Z1550 u96 96) u126 126),(R (R Z2483 u104 104) u111 111),Z3801⟩,⟨Z950,(R (R Z1904 u69 69) u97 97),(R u62 Z2773 62),Z3935⟩⟩,⟨⟨⟨(R u40 Z362 40),Z4154,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1192,(R u98 Z2163 98),Z3328⟩,⟨Z606,Z1398,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z755,Z1746,(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨(R u82 Z999 82),(R u40 Z1959 40),(R (R Z2908 u104 104) u119 119),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4050 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,(R u40 Z2021 40),(R u62 Z2977 62)⟩,⟨(R u73 (R u65 Z446 65) 73),(R u73 Z1264 73),Z2227,Z3470⟩,⟨(R Z639 u9 9),Z1452,Z2362,Z3733⟩,⟨Z805,(R u34 Z1801 34),Z2681,Z3881⟩⟩,⟨⟨⟨Z289,(R (R Z4075 u32 32) u96 96),Z289,Z289⟩,(R u82 Z1108 82),(R (R Z2089 u9 9) u33 33),(R (R Z3096 u59 59) u64 64)⟩,⟨Z521,(R u82 Z1316 82),Z2253,Z3531⟩,⟨Z681,(R Z1498 u125 125),(R u63 Z2399 63),Z3771⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1866,Z2745,Z3913⟩⟩,⟨⟨⟨Z323,Z4122,Z323,Z323⟩,Z1158,(R u34 Z2128 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z565,(R Z1366 u59 59),Z2283,Z3585⟩,⟨Z725,(R u63 Z1569 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3808⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1911 34),Z2789,Z3944⟩⟩,⟨⟨⟨Z382,Z4160,Z382,Z382⟩,Z1214,Z2174,Z3337⟩,⟨Z612,Z1410,Z2329,Z3651⟩,⟨(R (R Z775 u95 95) u111 111),Z1764,(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R u82 Z1009 82),(R Z1984 u55 55),Z2932,Z3976⟩⟩⟩,⟨⟨⟨⟨Z185,Z4056,Z185,Z185⟩,(R (R Z1070 u69 69) u81 81),(R u40 Z2028 40),Z2995⟩,⟨(R u73 (R u65 Z452 65) 73),(R u73 Z1271 73),Z2231,Z3489⟩,⟨Z648,(R Z1469 u61 61),(R Z2376 u126 126),Z3739⟩,⟨Z812,(R u40 (R u34 Z1812 34) 40),(R Z2695 u114 114),Z3885⟩⟩,⟨⟨⟨Z302,Z4104,Z302,Z302⟩,(R u82 Z1115 82),Z2096,(R u128 Z3114 128)⟩,⟨Z531,(R u82 Z1328 82),Z2257,Z3542⟩,⟨Z706,(R u62 Z1509 62),Z2448,Z3786⟩,⟨Z926,(R Z1875 u33 33),(R (R Z2750 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨Z346,Z4129,Z346,Z346⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3317⟩,⟨Z590,Z1375,(R Z2299 u61 61),Z3596⟩,⟨Z736,(R Z1574 u32 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3823⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),(R (R Z2805 u114 114) u126 126),Z3951⟩⟩,⟨⟨Z391,Z1227,(R Z2195 u59 59),Z3385⟩,⟨Z616,Z1423,Z2333,Z3684⟩,⟨Z779,(R Z1769 u33 33),Z2647,Z3861⟩,⟨Z1021,(R (R Z2007 u104 104) u119 119),(R (R Z2938 u59 59) u61 61),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4062,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u40 Z2033 40),Z3071⟩,⟨(R u73 Z489 73),(R u73 Z1280 73),Z2236,Z3496⟩,⟨(R u73 Z656 73),Z1478,(R Z2381 u126 126),Z3758⟩,⟨Z821,(R u98 Z1829 98),Z2706,Z3897⟩⟩,⟨⟨⟨Z310,Z4110,Z310,Z310⟩,Z1129,(R u73 Z2103 73),(R u62 Z3195 62)⟩,⟨(R u73 Z542 73),Z1337,Z2265,Z3559⟩,⟨Z716,Z1532,(R u128 Z2473 128),Z3793⟩,⟨Z937,Z1892,(R u62 Z2761 62),Z3929⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4136,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1182,(R u98 Z2157 98),Z3323⟩,⟨Z600,(R (R Z1392 u95 95) u123 123),Z2311,Z3632⟩,⟨Z748,(R u98 Z1735 98),Z2598,Z3833⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R u40 Z2878 40),Z3959⟩⟩,⟨⟨(R Z403 u104 104),Z1236,(R Z2218 u111 111),Z3456⟩,⟨Z621,Z1430,(R u62 Z2339 62),Z3704⟩,⟨Z786,Z1780,Z2655,Z3868⟩,⟨Z1032,(R u40 Z2013 40),(R (R Z2961 u123 123) u125 125),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1044 u17 17),(R u40 Z2018 40),Z2969⟩,⟨(R u73 (R u65 Z440 65) 73),(R (R Z1259 u9 9) u17 17),Z2223,Z3465⟩,⟨Z633,(R Z1445 u96 96),Z2356,Z3721⟩,⟨(R Z798 u32 32),(R (R Z1798 u67 67) u97 97),(R Z2673 u50 50),Z3878⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4070 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1100,Z2076,(R (R Z3092 u59 59) u64 64)⟩,⟨Z517,(R u18 Z1299 18),Z2243,Z3517⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3764⟩,⟨(R u82 Z906 82),Z1852,(R (R Z2726 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z318,Z4118,Z318,Z318⟩,(R Z1154 u55 55),(R u34 Z2119 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u73 Z551 73),Z1355,Z2275,Z3578⟩,⟨Z721,(R (R Z1552 u96 96) u126 126),Z2488,Z3803⟩,⟨Z952,Z1905,(R Z2776 u50 50),Z3936⟩⟩,⟨⟨⟨(R u40 Z363 40),Z4155,(R u40 Z363 40),(R u40 Z363 40)⟩,(R Z1208 u32 32),Z2166,Z3331⟩,⟨Z607,Z1402,(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨(R Z772 u111 111),Z1751,Z2623,Z3841⟩,⟨(R u82 Z1000 82),(R u40 Z1962 40),Z2912,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4053,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1053,(R u40 Z2025 40),(R u62 Z2978 62)⟩,⟨(R u73 (R u65 Z447 65) 73),Z1265,Z2228,Z3471⟩,⟨(R Z643 u9 9),Z1453,Z2364,Z3735⟩,⟨Z807,(R u34 Z1802 34),Z2682,Z3882⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4076 u32 32) u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1109 82),Z2091,(R u128 Z3109 128)⟩,⟨Z522,(R u82 Z1319 82),Z2254,Z3536⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),(R u63 Z2401 63),Z3773⟩,⟨Z917,Z1867,(R (R Z2747 u119 119) u125 125),Z3914⟩⟩,⟨⟨⟨Z334,Z4124,Z334,Z334⟩,Z1161,(R u34 Z2131 34),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z575,(R Z1367 u59 59),Z2285,Z3589⟩,⟨Z726,(R u63 Z1571 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3809⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 (R u34 Z1916 34) 40),Z2795,Z3945⟩⟩,⟨⟨⟨Z384,Z4162,Z384,Z384⟩,Z1215,Z2185,Z3339⟩,⟨Z613,Z1414,Z2330,Z3661⟩,⟨(R (R Z776 u95 95) u111 111),Z1765,(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨(R u82 Z1010 82),Z1997,(R (R Z2933 u59 59) u61 61),Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4059,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1072 u69 69) u81 81),(R u40 Z2029 40),Z3001⟩,⟨(R u73 Z455 73),(R u73 Z1273 73),Z2232,Z3491⟩,⟨(R u73 Z650 73),(R Z1470 u61 61),(R Z2378 u126 126),Z3741⟩,⟨Z814,(R u34 Z1813 34),(R Z2697 u114 114),Z3886⟩⟩,⟨⟨⟨Z307,Z4105,Z307,Z307⟩,(R u82 Z1119 82),(R u73 Z2097 73),(R u128 Z3116 128)⟩,⟨Z532,(R u82 Z1329 82),Z2258,Z3543⟩,⟨Z707,(R u62 Z1510 62),(R u40 Z2450 40),Z3787⟩,⟨Z934,Z1880,(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4130,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3318⟩,⟨Z595,(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3606⟩,⟨Z738,(R u34 Z1719 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3826⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z2859,Z3952⟩⟩,⟨⟨Z400,(R Z1230 u96 96),(R Z2196 u59 59),Z3439⟩,⟨Z617,Z1424,(R u62 Z2335 62),Z3686⟩,⟨Z781,(R Z1770 u33 33),Z2652,Z3863⟩,⟨Z1023,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2946,(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),Z2064,Z3085⟩,⟨Z497,Z1288,Z2239,Z3498⟩,⟨(R u73 Z657 73),Z1479,(R u63 Z2385 63),Z3759⟩,⟨(R Z826 u96 96),(R u98 Z1839 98),Z2710,Z3901⟩⟩,⟨⟨⟨Z314,Z4111,Z314,Z314⟩,Z1132,(R u73 Z2106 73),(R u62 Z3196 62)⟩,⟨Z544,Z1341,Z2267,Z3560⟩,⟨Z717,Z1534,Z2474,Z3794⟩,⟨(R Z940 u17 17),(R (R Z1900 u69 69) u97 97),(R u62 Z2762 62),Z3930⟩⟩,⟨⟨⟨Z353,Z4137,Z353,Z353⟩,Z1185,(R u98 Z2158 98),Z3324⟩,⟨Z603,(R (R Z1393 u95 95) u123 123),Z2320,Z3633⟩,⟨Z749,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),(R (R Z2881 u55 55) u64 64),Z3964⟩⟩,⟨⟨(R Z404 u104 104),Z1239,(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨Z622,Z1436,(R u62 Z2341 62),Z3706⟩,⟨Z788,Z1789,Z2656,Z3873⟩,⟨Z1037,(R u40 Z2014 40),(R (R Z2964 u123 123) u125 125),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1046 u17 17),(R u40 Z2019 40),(R u62 Z2971 62)⟩,⟨(R u73 (R u65 Z441 65) 73),(R (R Z1260 u9 9) u17 17),Z2224,Z3467⟩,⟨Z634,(R Z1446 u96 96),Z2357,Z3722⟩,⟨(R Z803 u32 32),Z1799,Z2679,Z3879⟩⟩,⟨⟨⟨Z287,(R (R Z4073 u32 32) u96 96),Z287,Z287⟩,(R u82 Z1103 82),(R (R Z2086 u9 9) u33 33),(R (R Z3093 u59 59) u64 64)⟩,⟨Z518,(R u18 Z1303 18),Z2250,Z3524⟩,⟨Z674,(R (R Z1496 u95 95) u125 125),(R u63 Z2396 63),Z3765⟩,⟨(R u82 Z907 82),Z1854,Z2733,Z3909⟩⟩,⟨⟨⟨Z320,Z4119,Z320,Z320⟩,(R Z1155 u55 55),(R u34 Z2122 34),(R u63 Z3246 63)⟩,⟨(R u73 Z554 73),(R Z1363 u59 59),Z2276,Z3579⟩,⟨Z723,(R u63 Z1566 63),Z2499,Z3805⟩,⟨Z961,(R u40 (R u34 Z1906 34) 40),Z2782,Z3938⟩⟩,⟨⟨⟨(R u40 Z373 40),Z4156,(R u40 Z373 40),(R u40 Z373 40)⟩,Z1211,Z2170,Z3333⟩,⟨Z610,Z1403,(R Z2327 u125 125),Z3642⟩,⟨(R (R Z773 u95 95) u111 111),Z1754,Z2630,Z3847⟩,⟨(R u82 Z1007 82),(R u40 Z1965 40),Z2920,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,(R u40 Z2026 40),(R Z2989 u50 50)⟩,⟨(R u73 (R u65 Z449 65) 73),(R u73 Z1267 73),Z2229,Z3473⟩,⟨(R u73 Z645 73),Z1455,Z2368,Z3737⟩,⟨Z808,(R u40 (R u34 Z1810 34) 40),Z2683,Z3883⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4077 u32 32) u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1113 82),Z2093,(R u128 Z3110 128)⟩,⟨Z529,(R u82 Z1323 82),Z2255,Z3538⟩,⟨Z695,Z1500,(R u63 Z2402 63),Z3774⟩,⟨Z922,Z1868,(R (R Z2748 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨Z335,Z4127,Z335,Z335⟩,Z1167,(R u34 Z2135 34),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z584,Z1369,Z2294,Z3591⟩,⟨Z729,(R u63 Z1572 63),Z2525,Z3813⟩,⟨(R (R Z969 u67 67) u81 81),(R u40 (R u34 Z1917 34) 40),(R (R Z2801 u114 114) u126 126),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨Z385,Z4163,Z385,Z385⟩,Z1218,(R Z2191 u59 59),Z3341⟩,⟨Z614,(R Z1415 u32 32),Z2331,Z3670⟩,⟨Z777,Z1766,(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨(R u82 Z1011 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4060,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1074 u69 69) u81 81),(R u40 Z2030 40),(R (R Z3016 u114 114) u126 126)⟩,⟨(R u73 Z486 73),Z1274,Z2233,Z3493⟩,⟨(R u73 Z651 73),(R Z1471 u61 61),(R Z2379 u126 126),Z3749⟩,⟨Z816,(R u98 Z1827 98),(R Z2699 u114 114),Z3895⟩⟩,⟨⟨⟨Z308,Z4108,Z308,Z308⟩,(R u82 Z1120 82),(R u73 Z2100 73),Z3117⟩,⟨(R u73 Z539 73),(R u82 Z1331 82),Z2259,Z3547⟩,⟨Z709,(R u62 Z1519 62),(R u40 Z2453 40),Z3789⟩,⟨Z935,Z1881,Z2753,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4131,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3319⟩,⟨Z597,(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3613⟩,⟨Z741,(R u34 Z1723 34),Z2594,Z3828⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),(R u40 Z2871 40),Z3956⟩⟩,⟨⟨(R Z401 u104 104),(R Z1234 u96 96),Z2198,Z3445⟩,⟨Z618,Z1428,Z2336,Z3691⟩,⟨Z782,Z1777,Z2653,Z3864⟩,⟨Z1025,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R (R Z4067 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),Z2065,Z3086⟩,⟨Z498,(R u18 Z1290 18),Z2240,Z3500⟩,⟨Z660,Z1481,(R u63 Z2388 63),Z3760⟩,⟨(R Z827 u96 96),(R u98 Z1840 98),(R (R Z2721 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨Z315,Z4112,Z315,Z315⟩,Z1141,(R u73 Z2109 73),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z545,Z1343,Z2268,Z3561⟩,⟨Z718,(R (R Z1548 u96 96) u126 126),(R u128 Z2477 128),Z3799⟩,⟨(R Z941 u17 17),(R (R Z1901 u69 69) u97 97),(R u62 Z2767 62),Z3931⟩⟩,⟨⟨⟨(R u40 Z357 40),Z4139,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1186,(R u98 Z2160 98),Z3325⟩,⟨Z604,Z1394,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z750,(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u82 Z997 82),(R Z1955 u104 104),(R u128 Z2900 128),(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨(R Z405 u104 104),Z1242,(R Z2220 u123 123),Z3462⟩,⟨Z626,Z1440,(R u62 Z2343 62),Z3716⟩,⟨Z790,(R (R Z1794 u67 67) u97 97),Z2664,Z3874⟩,⟨Z1038,(R u40 Z2015 40),Z2965,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1048 u17 17),(R u40 Z2020 40),(R u62 Z2972 62)⟩,⟨(R u73 (R u65 Z443 65) 73),Z1262,Z2226,Z3469⟩,⟨Z638,Z1447,Z2359,Z3724⟩,⟨Z804,(R u40 (R u34 Z1800 34) 40),Z2680,Z3880⟩⟩,⟨⟨⟨Z288,(R (R Z4074 u32 32) u96 96),Z288,Z288⟩,(R u82 Z1107 82),(R (R Z2088 u9 9) u33 33),(R (R Z3094 u59 59) u64 64)⟩,⟨Z519,(R u18 Z1306 18),Z2252,Z3525⟩,⟨Z675,(R (R Z1497 u95 95) u125 125),(R u63 Z2398 63),Z3769⟩,⟨(R u82 Z910 82),Z1860,Z2736,Z3912⟩⟩,⟨⟨⟨Z322,Z4120,Z322,Z322⟩,Z1156,(R u34 Z2125 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z557,(R Z1364 u59 59),Z2281,Z3582⟩,⟨Z724,(R u63 Z1568 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3806⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1910 34),Z2783,Z3940⟩⟩,⟨⟨⟨Z380,Z4158,Z380,Z380⟩,Z1212,Z2172,Z3335⟩,⟨Z611,Z1404,(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨(R (R Z774 u95 95) u111 111),Z1763,Z2636,Z3848⟩,⟨(R u82 Z1008 82),Z1971,Z2922,Z3975⟩⟩⟩,⟨⟨⟨⟨Z184,Z4055,Z184,Z184⟩,Z1064,(R u40 Z2027 40),Z2994⟩,⟨(R u73 (R u65 Z450 65) 73),Z1268,Z2230,Z3488⟩,⟨Z647,Z1464,Z2370,Z3738⟩,⟨Z810,(R u40 (R u34 Z1811 34) 40),Z2692,Z3884⟩⟩,⟨⟨⟨Z300,Z4103,Z300,Z300⟩,(R u82 Z1114 82),(R u73 Z2094 73),Z3113⟩,⟨Z530,(R u82 Z1325 82),Z2256,Z3540⟩,⟨Z701,(R u62 Z1507 62),Z2435,Z3784⟩,⟨Z924,Z1872,(R Z2749 u119 119),Z3919⟩⟩,⟨⟨⟨Z336,Z4128,Z336,Z336⟩,(R Z1176 u95 95),(R u34 Z2137 34),(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨Z588,Z1370,(R Z2297 u61 61),Z3595⟩,⟨Z735,(R u63 Z1573 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3816⟩,⟨Z970,(R u40 (R u34 Z1918 34) 40),(R (R Z2804 u114 114) u126 126),Z3949⟩⟩,⟨⟨⟨Z387,Z4165,Z387,Z387⟩,Z1224,(R Z2193 u59 59),Z3384⟩,⟨Z615,(R Z1420 u32 32),(R u62 Z2332 62),Z3682⟩,⟨Z778,(R Z1768 u33 33),(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R u82 Z1012 82),(R (R Z2006 u104 104) u111 111),(R (R Z2935 u59 59) u61 61),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4061,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1076,(R u40 Z2031 40),(R (R Z3017 u114 114) u126 126)⟩,⟨(R u73 Z488 73),(R u73 Z1277 73),Z2235,Z3495⟩,⟨Z654,(R Z1473 u61 61),(R Z2380 u126 126),Z3756⟩,⟨Z818,(R u98 Z1828 98),Z2700,Z3896⟩⟩,⟨⟨⟨Z309,Z4109,Z309,Z309⟩,Z1126,Z2102,(R Z3121 u123 123)⟩,⟨(R u73 Z541 73),(R u82 Z1332 82),Z2262,Z3553⟩,⟨Z713,(R u62 Z1520 62),(R Z2458 u64 64),Z3791⟩,⟨Z936,Z1886,(R u62 Z2755 62),Z3928⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4135,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3321⟩,⟨Z599,(R Z1391 u123 123),Z2307,Z3620⟩,⟨Z747,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2597,Z3830⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),Z2872,Z3957⟩⟩,⟨⟨(R Z402 u104 104),Z1235,(R (R Z2217 u111 111) u123 123),Z3449⟩,⟨Z620,Z1429,(R u62 Z2337 62),Z3697⟩,⟨Z784,Z1778,Z2654,Z3866⟩,⟨Z1027,(R (R Z2010 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),(R (R Z4068 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),Z2067,Z3087⟩,⟨(R Z511 u66 66),(R u18 Z1293 18),Z2241,Z3505⟩,⟨(R u73 Z663 73),Z1490,(R u63 Z2390 63),Z3762⟩,⟨(R Z829 u96 96),(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z316,Z4114,Z316,Z316⟩,(R Z1151 u55 55),(R Z2111 u97 97),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z548,Z1344,Z2269,Z3572⟩,⟨Z719,(R (R Z1549 u96 96) u126 126),(R u128 Z2480 128),Z3800⟩,⟨Z948,(R (R Z1903 u69 69) u97 97),(R u62 Z2768 62),Z3934⟩⟩,⟨⟨⟨Z361,Z4153,Z361,Z361⟩,Z1189,(R u98 Z2161 98),Z3327⟩,⟨Z605,Z1397,(R Z2324 u111 111),Z3637⟩,⟨Z752,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R u82 Z998 82),Z1958,(R u128 Z2903 128),Z3969⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1248,(R (R Z2221 u111 111) u123 123),Z3463⟩,⟨Z628,(R Z1442 u96 96),(R u62 Z2345 62),Z3718⟩,⟨Z792,(R (R Z1795 u67 67) u97 97),Z2665,Z3875⟩,⟨Z1039,(R u40 Z2016 40),(R u62 Z2966 62),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
