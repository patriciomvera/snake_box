import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (lf 3825541159) (lf 129206509478091) (lf 13282196226605859799080)) (node (node (lf 5301739535) (lf 100066161770526) (lf 5301739535) (lf 5301739535)) (lf 35737416605713) (lf 132505178595529) (lf 134156727894226)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 12416639127) (lf 119311441649815) (lf 3522841)) (node (lf 1302559) (lf 35738222010417) (lf 123709890978005) (lf 3342663))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 7315497035) (lf 1630362445917470762)) (node (node (lf 927828394254614662) (lf 117659958689846) (lf 927828394254614662) (lf 927828394254614662)) (lf 63225475784723) (lf 50033618231379) (lf 2039929)) (node (node (lf 48929945346069) (lf 1982578) (lf 48929945346069) (lf 48929945346069)) (lf 35737953542169) (lf 66526426865689) (lf 3211559)) (node (lf 12953313437) (lf 56630687899719) (lf 6376087639) (lf 3424599))) (node (node (node (lf 900812294652502150) (lf 128652524994576) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 44535523139599) (lf 132507057873101)) (node (node (lf 3422773267) (lf 136351925076026) (lf 3422773267) (lf 3422773267)) (lf 1089973376486105234) (lf 133605092909203) (lf 1056863)) (node (lf 32437673615371) (lf 1531963) (lf 136903762026649) (lf 3359031)) (node (lf 15101075609) (lf 127008023044231) (lf 123709823844560) (lf 3490145))) (node (node (node (lf 11476885643) (lf 133051108442136) (lf 11476885643) (lf 11476885643)) (lf 3288653839) (lf 53331750412365) (lf 132507057660081)) (node (node (lf 30238247673875) (lf 131955220676686) (lf 30238247673875) (lf 30238247673875)) (lf 16443220149) (lf 14832836821) (lf 3350935)) (node (lf 120409073901723) (lf 35738222026781) (lf 12765570287405265141786) (lf 3350935)) (node (lf 56628540153895) (lf 14564335817) (lf 128108608643271) (lf 3391851)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 129206375243915) (lf 136904835915977)) (node (node (lf 2080497671) (lf 117658348077086) (lf 2080497671) (lf 2080497671)) (lf 62126769446929) (lf 132505178595473) (lf 133605831098546)) (node (node (lf 118209782161559) (lf 136354475212896) (lf 118209782161559) (lf 118209782161559)) (lf 12282290327) (lf 972895731106496662) (lf 3408159)) (node (lf 1288081172555055118) (lf 1441222253865304112) (lf 121510733389981) (lf 3359055))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (lf 3959775243) (lf 14027432139) (lf 130307900137643)) (node (node (lf 10035389090457605750792) (lf 128655075131446) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225878437907) (lf 50033618214931) (lf 13872528070710125199416)) (node (lf 12416393367) (lf 66524816023577) (lf 66526426767385) (lf 3309867)) (node (lf 15100797081) (lf 56630687883271) (lf 6376054815) (lf 3359067))) (node (node (node (lf 1812062219) (lf 85772107743256) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 12322848423588720623630) (lf 130307833036972)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 1089990970819895442) (lf 8658034753)) (node (lf 50031738707979) (lf 32439015923739) (lf 136903761928345) (lf 3506487)) (node (lf 1008911880251736208) (lf 1035945575462789254) (lf 194621209362531) (lf 3309923))) (node (node (node (lf 15944059559947) (lf 100066027552796) (lf 15944059559947) (lf 15944059559947)) (lf 166029477330958) (lf 62127843434513) (lf 132506722107568)) (node (node (lf 47830836387863) (lf 119861129461846) (lf 47830836387863) (lf 47830836387863)) (lf 31339772796967) (lf 16443416725) (lf 3547567)) (node (lf 8043618171440365453450) (lf 11658630518499183001628) (lf 120960977617098) (lf 3473729)) (node (lf 56628540137479) (lf 15638012041) (lf 127558852591782) (lf 3178861)))) (node (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (lf 11342766217) (lf 129207314768011) (lf 132506789159081)) (node (node (lf 113809185431691) (lf 128653464518686) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607913) (lf 132506252353737) (lf 1675403390463148084)) (node (node (lf 118209782210711) (lf 136354877866086) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813337) (lf 53332287348821) (lf 3522847)) (node (lf 10671579279) (lf 1581233) (lf 1008927827197329564) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 100065222246416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736881380184383498) (lf 14832771277) (lf 129758144315562)) (node (node (lf 14027202705) (lf 105565599039546) (lf 14027202705) (lf 14027202705)) (lf 133602945179827) (lf 12470512453668838203410) (lf 136905641238713)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 123709622509769) (lf 3457327)) (node (lf 10537345169) (lf 118211393167559) (lf 106390194929471084095537232) (lf 3490139))) (node (node (node (lf 5033385995) (lf 105563317338136) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 114912858267791) (lf 62129722695729)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 6241820755) (lf 3162371)) (node (lf 120407194837147) (lf 1414162721943142426) (lf 1794139) (lf 3359035)) (node (lf 160532187676712) (lf 5973352521) (lf 16242229475) (lf 3424615))) (node (node (node (lf 95118293049483) (lf 117658213859356) (lf 95118293049483) (lf 95118293049483)) (lf 3288702993) (lf 53331750363153) (lf 1666395641519816786)) (node (node (lf 47830836371475) (lf 136353804124246) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501828646) (lf 48934106587159) (lf 3391755)) (node (lf 10478164998020038606868) (lf 1581243) (lf 120410617757850) (lf 3178821)) (node (lf 127004935774343) (lf 58829979639883) (lf 62129454243913) (lf 3375473)))) (node (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 1053962173263995018) (lf 1925227)) (node (node (lf 113810124955783) (lf 1294366) (lf 113810124955783) (lf 113810124955783)) (lf 1466419) (lf 8265082710607389065360) (lf 134706483601589)) (node (node (lf 7896026205551489900690) (lf 1917034) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 66524816023607) (lf 48934106505241) (lf 3260709)) (node (lf 1302671) (lf 1745101) (lf 6510338139) (lf 3162451))) (node (node (node (lf 84122371432583) (lf 117657408552976) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 15906480269) (lf 62129722712141)) (node (node (lf 3422724115) (lf 123157785346106) (lf 3422724115) (lf 3422724115)) (lf 133603213598867) (lf 133605361361107) (lf 136905574121656)) (node (lf 32437539397643) (lf 136902151184537) (lf 119311441666201) (lf 3162419)) (node (lf 15100780689) (lf 118210990497927) (lf 12987084341976450662480) (lf 3318163))) (node (node (node (lf 11476770955) (lf 123155503644696) (lf 11476770955) (lf 11476770955)) (lf 15906349229) (lf 114363102478478) (lf 13577312604388730732592)) (node (node (lf 954862087250813074) (lf 119860592590926) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154611) (lf 14564368595) (lf 3260675)) (node (lf 120407060603019) (lf 846779546229620890) (lf 50033349713947) (lf 3178813)) (node (lf 12081004712) (lf 14027399367) (lf 1612345848116297798) (lf 3178857))) (node (node (node (lf 1171471) (lf 128653330300956) (lf 1171471) (lf 1171471)) (lf 7583703081) (lf 123709085573325) (lf 134706483716307)) (node (node (lf 47832447049751) (lf 128657491050586) (lf 47832447049751) (lf 47832447049751)) (lf 12416639155) (lf 12617996333166656798742) (lf 3522833)) (node (lf 14832345237) (lf 1532063) (lf 53332555816989) (lf 3342661)) (node (lf 126455112851590) (lf 12175256455500821782538) (lf 66528037642313) (lf 3539313))))) (node (node (node (node (node (lf 141838208024582) (lf 3178869) (lf 141838208024582) (lf 141838208024582)) (lf 2751782921) (lf 113813212455051) (lf 136905372803303)) (node (node (lf 2080497675) (lf 102265185058846) (lf 2080497675) (lf 2080497675)) (lf 62126769446957) (lf 114912858284177) (lf 134156727894194)) (node (node (lf 118208171548823) (lf 128657893703776) (lf 118208171548823) (lf 118208171548823)) (lf 12282388647) (lf 118211661586583) (lf 3244315)) (node (lf 17044242358287) (lf 1441187618913452080) (lf 123709890977997) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (lf 3959791659) (lf 6241787981) (lf 1630362445917274154)) (node (node (lf 1187857) (lf 119858981978166) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 63227757764691) (lf 66528306077785)) (node (node (lf 48929945346057) (lf 2031736) (lf 48929945346057) (lf 48929945346057)) (lf 66524816023605) (lf 66526963769417) (lf 3309863)) (node (lf 15100797085) (lf 56630687948871) (lf 6376087631) (lf 3473751))) (node (node (node (lf 900812294652559497) (lf 131951059927056) (lf 900812294652559497) (lf 900812294652559497)) (lf 3288703019) (lf 44535523106831) (lf 132507057873069)) (node (node (lf 5570256915) (lf 1523770) (lf 5570256915) (lf 5570256915)) (lf 1089973376620322962) (lf 133605361344659) (lf 25636634718)) (node (lf 50029859659787) (lf 33539064487979) (lf 136904298930377) (lf 3408183)) (node (lf 15101075601) (lf 1035945575865450695) (lf 1859683) (lf 3514795))) (node (node (node (lf 13624369291) (lf 136349643374616) (lf 13624369291) (lf 13624369291)) (lf 2886000655) (lf 53331750412361) (lf 132506990739664)) (node (node (lf 47830433718291) (lf 133054732320846) (lf 47830433718291) (lf 47830433718291)) (lf 16443154581) (lf 16443449557) (lf 3449251)) (node (lf 120409073868947) (lf 33539064438813) (lf 121510733439179) (lf 3375425)) (node (lf 3691307015) (lf 15638077641) (lf 127008828350631) (lf 3441003)))) (node (node (node (node (lf 9799024774) (lf 3252619) (lf 9799024774) (lf 9799024774)) (lf 7046897705) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 43432789794823) (lf 119857371365406) (lf 43432789794823) (lf 43432789794823)) (lf 91882494649641645356941328) (lf 132506252353741) (lf 2007157)) (node (node (lf 118208171532435) (lf 1835104) (lf 118208171532435) (lf 118208171532435)) (lf 828762948696850582) (lf 118761685827734) (lf 3440927)) (node (lf 1288081172555022350) (lf 1441222253865271344) (lf 123709890928797) (lf 3408207))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 7181131819) (lf 14832738507) (lf 129207851638955)) (node (node (lf 9731956873) (lf 131953610063926) (lf 9731956873) (lf 9731956873)) (lf 11289668611578937106450) (lf 63227757748243) (lf 13872528070710125068344)) (node (lf 12416393365) (lf 94300641436780481642561560) (lf 123709622509781) (lf 3359023)) (node (lf 12953313425) (lf 12027664488512367419398) (lf 6375989279) (lf 3391835))) (node (node (node (lf 2885804043) (lf 86871619387416) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 12322848423588720590862) (lf 131957301805228)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 1089990970954113170) (lf 8657969249)) (node (lf 85231410240267290920763402) (lf 1414163272303001642) (lf 8265118743802991411352) (lf 3522871)) (node (lf 1008911880251703440) (lf 5436416071) (lf 194621209395299) (lf 3342691))) (node (node (node (lf 9887797121271134789642) (lf 102265050841116) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 166029074677774) (lf 62128917192781) (lf 1990771)) (node (node (lf 30238247673863) (lf 123159664394326) (lf 30238247673863) (lf 30238247673863)) (lf 31339772796951) (lf 9003002018649834406036) (lf 3383707)) (node (lf 8043618172539877081226) (lf 106115557187765) (lf 990912328639266970) (lf 3506497)) (node (lf 10847144912192706764806) (lf 8560262142083443769480) (lf 127008761233574) (lf 3244397)))) (node (node (node (node (lf 1543626759) (lf 3506553) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 1053962173398221003) (lf 1080992019110232232)) (node (node (lf 113809185431687) (lf 131951999451166) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 123709085524113) (lf 1675405039931916340)) (node (node (lf 118209782145159) (lf 1884262) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136309) (lf 53332287348809) (lf 3178789)) (node (lf 1302683) (lf 178126521466952) (lf 1008927827197264028) (lf 3539279))) (node (node (node (lf 1122313) (lf 102264245534736) (lf 1122313) (lf 1122313)) (lf 102815948431499) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 7674638247921714299016) (lf 113262180548666) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213615283) (lf 120410953392339) (lf 136905641107641)) (node (lf 1269787) (lf 136902151184565) (lf 136904298930391) (lf 3506479)) (node (lf 12953297049) (lf 127007486189767) (lf 12986944728738600517712) (lf 3539291))) (node (node (node (lf 5033517067) (lf 113259898847256) (lf 5033517067) (lf 5033517067)) (lf 12685025453) (lf 113813078204559) (lf 62129454063665)) (node (node (lf 14161436819) (lf 136352327729216) (lf 14161436819) (lf 14161436819)) (lf 7852236853) (lf 7852433491) (lf 3187075)) (node (lf 102814874558611) (lf 12550824107) (lf 51133398278219) (lf 3391803)) (node (lf 1417385) (lf 7047094345) (lf 16242262243) (lf 3457383))) (node (node (node (lf 774704907479523466) (lf 119857237147676) (lf 774704907479523466) (lf 774704907479523466)) (lf 7583703085) (lf 62127843385361) (lf 1666395641519816754)) (node (node (lf 47832446984211) (lf 1753174) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828630) (lf 48934106488855) (lf 3326221)) (node (lf 10537361557) (lf 1581239) (lf 1810525) (lf 3195205)) (node (lf 127005875298439) (lf 50033081278475) (lf 62129454243881) (lf 3457393)))) (node (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 12416524425) (lf 1679437) (lf 59930564976683)) (node (node (lf 711647915559436422) (lf 102266795671606) (lf 711647915559436422) (lf 711647915559436422)) (lf 32439284441139) (lf 8855378520966094717072) (lf 136905641074869)) (node (node (lf 7896026205551489900678) (lf 133057014022256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772715033) (lf 66526426882073) (lf 3309861)) (node (lf 10671579287) (lf 14228750536) (lf 6510338135) (lf 3342675))) (node (node (node (lf 110511187370119) (lf 119856431841296) (lf 110511187370119) (lf 110511187370119)) (lf 102266125508746) (lf 8707854109071898132620) (lf 62129722712109)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 837769598330101906) (lf 133604958691475) (lf 136905573990584)) (node (lf 50031738724379) (lf 136901614182553) (lf 136903762043033) (lf 3277107)) (node (lf 15101075613) (lf 127008023109831) (lf 15101305049) (lf 3375457))) (node (node (node (lf 10403045515) (lf 126454038577176) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 114363102445710) (lf 13577380161132188794928)) (node (node (lf 954862087519248530) (lf 123159127523406) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 14832804051) (lf 3285391)) (node (lf 120409073885339) (lf 1548349) (lf 12765570287955625001034) (lf 3277117)) (node (lf 1368103) (lf 14564270279) (lf 1612345848116297766) (lf 3211625))) (node (node (node (lf 17043571204107) (lf 131951865233436) (lf 17043571204107) (lf 17043571204107)) (lf 4362477585) (lf 132505178595533) (lf 134706483716275)) (node (node (lf 47832446984199) (lf 131956025983066) (lf 47832446984199) (lf 47832446984199)) (lf 101717107957927) (lf 12617996332616565440534) (lf 3211543)) (node (lf 14832607389) (lf 1499295) (lf 53332555767837) (lf 3162439)) (node (lf 126456052375686) (lf 12175328513094859710474) (lf 66528037642281) (lf 3359091))))) (node (node (node (node (node (lf 1138823) (lf 3228021) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 43432789794827) (lf 105563719991326) (lf 43432789794827) (lf 43432789794827)) (lf 35737416572945) (lf 132506252353743) (lf 134156727763122)) (node (node (lf 100615582834823) (lf 131956428636256) (lf 100615582834823) (lf 100615582834823)) (lf 12282388631) (lf 118761685926086) (lf 3522845)) (node (lf 10551960965571011592206) (lf 11806492703664571351088) (lf 123709890977949) (lf 3293515))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (lf 7181017131) (lf 7315529805) (lf 1630361895557480490)) (node (node (lf 44533509398543) (lf 123157516910646) (lf 44533509398543) (lf 44533509398543)) (lf 63225878470707) (lf 63227623530515) (lf 66527500640313)) (node (lf 10330573028832560988180) (lf 35737953443865) (lf 53332287234073) (lf 3162411)) (node (lf 10671562897) (lf 47834057990151) (lf 6376087583) (lf 3490135))) (node (node (node (lf 1138699) (lf 136349106503696) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 43435743043599) (lf 130307900154029)) (node (node (lf 5570453523) (lf 113262583201856) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 981902380739747986) (lf 8658034801)) (node (lf 50031738740763) (lf 33539064487963) (lf 123709622395033) (lf 3424567)) (node (lf 864778000343957648) (lf 963883583378350214) (lf 63229100089443) (lf 3539297))) (node (node (node (lf 13624500363) (lf 1245208) (lf 13624500363) (lf 13624500363)) (lf 166029477363750) (lf 62128917192783) (lf 132506990739632)) (node (node (lf 17044108140551) (lf 136353267253326) (lf 17044108140551) (lf 17044108140551)) (lf 9002857885867424759956) (lf 16443482325) (lf 3482023)) (node (lf 120409073868939) (lf 35738221977629) (lf 121510733439131) (lf 3408193)) (node (lf 6912663591) (lf 14027399305) (lf 127558852821190) (lf 3457387)))) (node (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 120410416439435) (lf 136905372803273)) (node (node (lf 5301723143) (lf 123155906297886) (lf 5301723143) (lf 5301723143)) (lf 132504104607917) (lf 123709085556881) (lf 66528306159701)) (node (node (lf 118209782145171) (lf 128658296356966) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 118211594469526) (lf 3473695)) (node (lf 10551960965571011592206) (lf 12953526449) (lf 123709890863261) (lf 3440975))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 7181000715) (lf 15906480331) (lf 129758144512202)) (node (node (lf 11879456911) (lf 136351656640566) (lf 11879456911) (lf 11879456911)) (lf 11289920813158069854226) (lf 63228026183699) (lf 13872528070709319761976)) (node (lf 12416393353) (lf 136901614297269) (lf 136903762043093) (lf 3408175)) (node (lf 15100797073) (lf 12027736546106405347334) (lf 1843297) (lf 3440987))) (node (node (node (lf 5033287691) (lf 100065759117336) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 12322848423038629232654) (lf 1974385)) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 1744981) (lf 8657969217)) (node (lf 85232590957988797898440714) (lf 1414163272303001626) (lf 9150562459341049888920) (lf 3178809)) (node (lf 368681) (lf 5973286983) (lf 133606435250403) (lf 3359079))) (node (node (node (lf 86321394720907) (lf 105563585773596) (lf 86321394720907) (lf 86321394720907)) (lf 1450033) (lf 62127843418129) (lf 64329148424243)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 1761367) (lf 3424519)) (node (lf 1286173) (lf 106115557138589) (lf 120960977617050) (lf 3522881)) (node (lf 100616656707719) (lf 1663051) (lf 1908841) (lf 3342701)))) (node (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 981897982156300426) (lf 1117020816129196200)) (node (node (lf 113810124972175) (lf 133051511095326) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607889) (lf 132505178546321) (lf 136905641320661)) (node (node (lf 6715326495144419672198) (lf 131957099724906) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558569) (lf 66526963769431) (lf 3195173)) (node (lf 10671546511) (lf 1679561) (lf 995415378645057692) (lf 3211601))) (node (node (node (lf 13745036271623) (lf 105562780467216) (lf 13745036271623) (lf 13745036271623)) (lf 129205167038635) (lf 15906611405) (lf 129207784521898)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 133602810945683) (lf 133605092925651) (lf 136904835801273)) (node (lf 32437673631771) (lf 136901614280857) (lf 123709622509721) (lf 3522863)) (node (lf 15100780697) (lf 113812943986823) (lf 12987084341976450695256) (lf 3244381))) (node (node (node (lf 80396297311661228071944203) (lf 117657945423896) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 11879686285) (lf 114363102478534) (lf 13577380161132188991568)) (node (node (lf 29139004497941) (lf 1572928) (lf 29139004497941) (lf 29139004497941)) (lf 93091568025198314593337364) (lf 6241853525) (lf 3195139)) (node (lf 120407060603027) (lf 12550824091) (lf 51133398278171) (lf 3506491)) (node (lf 1482921) (lf 7047159881) (lf 1892455) (lf 3506535))) (node (node (node (lf 918828892453707914) (lf 123155772080156) (lf 918828892453707914) (lf 918828892453707914)) (lf 4362477609) (lf 62128917192721) (lf 1666395641519685682)) (node (node (lf 30238650327047) (lf 123159932829786) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501730326) (lf 12617996333166656897094) (lf 3457297)) (node (lf 10537361549) (lf 1581215) (lf 53332555817045) (lf 3227973)) (node (lf 100066833784966) (lf 58829174300683) (lf 66527500755017) (lf 3482023)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3359103) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637881001) (lf 5436448843) (lf 58830516477995)) (node (node (lf 927828394321764490) (lf 105565330604086) (lf 927828394321764490) (lf 927828394321764490)) (lf 63225610018867) (lf 8855446076609772716176) (lf 134706416484532)) (node (node (lf 7896026205551422750854) (lf 136355548954736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136297) (lf 66526963769429) (lf 3326245)) (node (lf 10671595673) (lf 1630279) (lf 6510338127) (lf 3359063))) (node (node (node (lf 756688309946753158) (lf 123154966773776) (lf 756688309946753158) (lf 756688309946753158)) (lf 128655344107691) (lf 1695823) (lf 1639370194860736556)) (node (node (lf 3422740499) (lf 128655343566906) (lf 3422740499) (lf 3422740499)) (lf 1089973376620331187) (lf 133605361377491) (lf 1121530463204868280)) (node (lf 32437673615379) (lf 7084382990303170461848) (lf 136904298930389) (lf 3309875)) (node (lf 12953264273) (lf 118211393151111) (lf 15101305041) (lf 3440993))) (node (node (node (lf 11476787339) (lf 128653061865496) (lf 11476787339) (lf 11476787339)) (lf 3288686631) (lf 113813011087502) (lf 13577380161131920359472)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 16443416787) (lf 3293443)) (node (lf 120407194820755) (lf 35738222026805) (lf 12765570287955625000986) (lf 3309885)) (node (lf 3691323431) (lf 15638012103) (lf 1612345848116068390) (lf 3309929))) (node (node (node (lf 2080514063) (lf 136349911810076) (lf 2080514063) (lf 2080514063)) (lf 7583834161) (lf 114912858316945) (lf 134706483585203)) (node (node (lf 84023517546404981246148614) (lf 136354072559706) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717107957911) (lf 119311441748167) (lf 3424537)) (node (lf 121508719730837) (lf 105565600006302) (lf 53332555702301) (lf 3211591)) (node (lf 1384489) (lf 12175328519691929477130) (lf 13282160193960348811304) (lf 3391859))))) (node (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (lf 3288670217) (lf 120410282221707) (lf 132506789404841)) (node (node (lf 5301723147) (lf 113260301500446) (lf 5301723147) (lf 5301723147)) (lf 62126769446953) (lf 123709085573265) (lf 1099011914909499570)) (node (node (lf 118207768879239) (lf 133055940280416) (lf 118207768879239) (lf 118207768879239)) (lf 100617327796375) (lf 118761685926038) (lf 3359007)) (node (lf 1288081172555055126) (lf 1441222253865304120) (lf 121510733455517) (lf 3342667))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (lf 58827831877675) (lf 7315628109) (lf 130307900334283)) (node (node (lf 10035389090457605750796) (lf 126456051843126) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225610002451) (lf 63228026216531) (lf 13872528070710125199448)) (node (lf 10330573028832560988168) (lf 66524816023593) (lf 66526963769369) (lf 3244331)) (node (lf 12953313433) (lf 56630151012359) (lf 6376054863) (lf 3539287))) (node (node (node (lf 1812045835) (lf 1179664) (lf 1812045835) (lf 1812045835)) (lf 7315234859) (lf 12322848423588720623686) (lf 132507057627309)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 1089988771796639890) (lf 8658034785)) (node (lf 50031738707987) (lf 33539064422427) (lf 136904298930329) (lf 3473719)) (node (lf 1008911880251736216) (lf 1035941177416278150) (lf 194620672491619) (lf 3162467))) (node (node (node (lf 7453250302387237781643) (lf 86871887822876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 166029477363726) (lf 53331750412305) (lf 132506990543024)) (node (node (lf 30238650343447) (lf 1687630) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 14832803989) (lf 3514795)) (node (lf 6862900449933387776138) (lf 11658617006051033448476) (lf 120410684874907) (lf 3440961)) (node (lf 6912532487) (lf 15638143177) (lf 127558852821158) (lf 3539307)))) (node (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (lf 12416524455) (lf 129206509461643) (lf 136905372803241)) (node (node (lf 5301854223) (lf 126454441230366) (lf 5301854223) (lf 5301854223)) (lf 132503030833297) (lf 132505178579089) (lf 66528306159669)) (node (node (lf 118208171532423) (lf 131956831289446) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558581) (lf 1777753) (lf 3490079)) (node (lf 10671579287) (lf 1581241) (lf 1008927827197329612) (lf 3457359))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 58827831861259) (lf 13758980237) (lf 129758144512170)) (node (node (lf 11879456909) (lf 1490998) (lf 11879456909) (lf 11879456909)) (lf 11289920815357093109778) (lf 12470404365078758055954) (lf 136905641238745)) (node (lf 14564139161) (lf 136901614297257) (lf 119311441764505) (lf 3440943)) (node (lf 15101075615) (lf 12027736550504451858438) (lf 53332555800657) (lf 3473755))) (node (node (node (lf 2885902347) (lf 102264782405656) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 114912858300615) (lf 62129722695761)) (node (node (lf 12013756563) (lf 128655746220096) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 5973385299) (lf 8657838145)) (node (lf 87421711769739) (lf 1414163272302936090) (lf 9150593986187708924056) (lf 3309881)) (node (lf 434217) (lf 7047028807) (lf 15705358563) (lf 3408231))) (node (node (node (lf 95117487743115) (lf 113260167282716) (lf 95117487743115) (lf 95117487743115)) (lf 4362477613) (lf 62128917192777) (lf 63228563054643)) (node (node (lf 30238650327059) (lf 133055269191766) (lf 30238650327059) (lf 30238650327059)) (lf 30239992635415) (lf 48934106587207) (lf 3211529)) (node (lf 51129237069837) (lf 864795044787683500) (lf 120960977551514) (lf 3547567)) (node (lf 127005875314855) (lf 50033081294923) (lf 66528037642343) (lf 3285391)))) (node (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 1053955576194228362) (lf 1117024664621220008)) (node (node (lf 113810124955787) (lf 136350046027806) (lf 113810124955787) (lf 113810124955787)) (lf 864788446778294416) (lf 132506252353681) (lf 136905641320629)) (node (node (lf 7895918115861830975622) (lf 136355146301546) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558553) (lf 53332287348761) (lf 3227941)) (node (lf 1302679) (lf 1745097) (lf 1008927826794610844) (lf 3342673))) (node (node (node (lf 9740205152083657170950) (lf 113259361976336) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204227498123) (lf 14832738445) (lf 1941613)) (node (node (lf 1812111379) (lf 119859250413626) (lf 1812111379) (lf 1812111379)) (lf 133602945163411) (lf 118211795902611) (lf 136905574121688)) (node (lf 50029859676187) (lf 136902151184553) (lf 136903762043081) (lf 3178801)) (node (lf 12953297041) (lf 127008023060679) (lf 12987084341976450695248) (lf 3342685))) (node (node (node (lf 10403029131) (lf 119856968712216) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 936862535504150670) (lf 13577380161132188991536)) (node (node (lf 99516339658901) (lf 117661569302606) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 7852499029) (lf 3227907)) (node (lf 102814874558603) (lf 12550758555) (lf 51133398212635) (lf 3522875)) (node (lf 1482925) (lf 5973286921) (lf 57731273252903) (lf 3539303))) (node (node (node (lf 918828892453732493) (lf 126454307012636) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288670225) (lf 101553901283135817486237712) (lf 1666395090623021106)) (node (node (lf 47830836371463) (lf 126458467762266) (lf 47830836371463) (lf 47830836371463)) (lf 1396146124410372118) (lf 12617996333166656897046) (lf 3490065)) (node (lf 14832345243) (lf 1532087) (lf 53332555817037) (lf 3293509)) (node (lf 126456052383911) (lf 58829979607051) (lf 66527500754985) (lf 3506545)))) (node (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 15637749897) (lf 6241755211) (lf 1630362445917470794)) (node (node (lf 927828394321764486) (lf 113261912113206) (lf 927828394321764486) (lf 927828394321764486)) (lf 63225878454323) (lf 1728595) (lf 136355885252788)) (node (node (lf 1253401) (lf 1966192) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 53332287332377) (lf 3162407)) (node (lf 10671595665) (lf 56630151028807) (lf 6510338079) (lf 3408215))) (node (node (node (lf 900812294115631238) (lf 126453501706256) (lf 900812294115631238) (lf 900812294115631238)) (lf 128654404575370) (lf 44535523139655) (lf 1639371844329504812)) (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (lf 1089971177462849682) (lf 120410953375891) (lf 136904768684216)) (node (lf 50029859659795) (lf 9150449853405299277976) (lf 123709622493337) (lf 3391797)) (node (lf 15100747921) (lf 127007486173319) (lf 15101272273) (lf 3473761))) (node (node (node (lf 13624270987) (lf 131951596797976) (lf 13624270987) (lf 13624270987)) (lf 3288686607) (lf 1712209) (lf 132507057856721)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 12685058197) (lf 14295916693) (lf 3326211)) (node (lf 120407194820747) (lf 35738222026797) (lf 12765570287955624935450) (lf 3326269)) (node (lf 6912548903) (lf 13490512009) (lf 1612345298024710182) (lf 3342697))) (node (node (node (lf 43432789811215) (lf 1277980) (lf 43432789811215) (lf 43432789811215)) (lf 7583703057) (lf 123709085573321) (lf 133605898215603)) (node (node (lf 100615582834835) (lf 1785946) (lf 100615582834835) (lf 100615582834835)) (lf 12416639143) (lf 119311441748119) (lf 3490073)) (node (lf 8117414155484147122316) (lf 1581121) (lf 12839352759550854397980) (lf 3293511)) (node (lf 3288670247) (lf 120410416455883) (lf 13282196222757367775272) (lf 3424627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20f2492c4bd0a09 0x9f441a492784fe 0x1674223492984fe 0xf841cd492b88ca) (w 0x24be22f8458925b 0x24c622e83d908b1 0x99a499c39d0bb1 0x207c3e6493580fa)) (q (w 0x1c1e40f87068f9b 0x204439749378ec6 0x24ee40f87629273 0x217a49ec9370711) (w 0x24fe48e89050a4e 0x26a4a0c145030d 0x11f422c494380ba 0x251e374876c928b))) (q (q (w 0x25263e888110e15 0x1c3c1c586e70ed5 0x203e408880e9297 0xa241c5494d8ece) (w 0x25460a288b8929f 0xe6a4a9c5cd0bc9 0x207c39549558a72 0x25662cf85b892af)) (q (w 0x22ea4adc5ef0d4d 0x1eea4aec8f7028a 0x25860c5895f8e0e 0x1b9c4b1c8270d85) (w 0x62c4b3c70f12cb 0x1bac40e86c292d3 0x20324b6c80d12d7 0x257c4ac496f903e)))) (q (q (q (w 0x1eec40f881c92e3 0x25d62dc89738d86 0x20ba4bbc81f0ea1 0x1c6a4bcc89308ea) (w 0xe4c0e887770f72 0x25f64b686aa92f7 0x177c4bfc6e50fa5 0x25c64b881869303)) (q (w 0x1caa4adc96d12b5 0x25bc3a0472b9276 0x25be20585689277 0x15a24c1c2130c2d) (w 0x9422d4985897a 0x2626214892c930f 0x207c3f8498b88b6 0x1b0c32e881d131b))) (q (q (w 0x120c1cd481d8bde 0x100c1cd448388fa 0x1c463748710931f 0x1b0c41481450312) (w 0x1c5c40587ea9323 0x1bda4c9c1d10c7a 0x26563fb86f78f86 0x18b24cbc1e504c9)) (q (w 0x255c3f849998cf2 0x267613e838a9337 0x267e39887f50e19 0x21ea4d0c39d08b9) (w 0xe7422d49a386c2 0xe1c1b08872934b 0x26a623a85b8934f 0x6224d5c1070a15))))) (q (q (q (q (w 0x262c22e49ad828a 0x26be11582669317 0x1a9432e49b19106 0x1fc41c585b91367) (w 0x2a4dac7630f76 0x121c22d49b78572 0x1c4c40b87389373 0xbc239cc1d1055a)) (q (w 0xb7434f49bb8632 0xf641f0850a937b 0xf1c23d839a937f 0x267c0c449c187b2) (w 0x271616b82ba9387 0x9a24e3c9770ec5 0x1c344e4c6e50e62 0x13644c449cb8316))) (q (q (w 0x273e29d86be939b 0x1dac4e8c7c30f81 0x274e3fa878e8ed7 0x1ccc3c8c7c30f21) (w 0x1b8e371874493ab 0x222a4ebc95f0b6d 0x56400549d98b42 0x207c3d449db82aa)) (q (w 0x1d524eec7bb0f53 0x206c3a949df8dce 0x1ec24f1c70913c3 0x1b3c48549df93be) (w 0x54c0ab800a93cb 0x23fc2d088f282af 0x27a623f839a93cf 0x27a24f5c3bb08a9)))) (q (q (q (w 0x208c36149e98b06 0x255629789549047 0x27b62d185a711d1 0x1da24f7c6e50e61) (w 0xc3417a49c99392 0x27ce23c839a93e3 0x27d644c85a911e5 0x27de44385a911ad)) (q (w 0x27dc2d585a71111 0x242c2cc88fe93ef 0x1d0640f874093f3 0x27f617a89fb8ec6) (w 0x1d224ffc2990699 0x1c3c17a8a018dce 0x1e8640887a09407 0x281e27c8a058e16))) (q (q (w 0x1c2a3cec81f0f39 0x1ba43fc4a098dc6 0xbda3b6c76d0cba 0x1d8a500c70f1402) (w 0x28361c48a0b92d6 0x1b0c39887f51049 0x1cd2507c2690e63 0x1e9c13487358dd2)) (q (w 0x228428a88ac9423 0x1e743dd4a13914a 0x1b9e373870e8f3b 0xd32387c53b0d75) (w 0x1bae3b186eb0ea2 0x229446583191211 0xabc36d873a8ea3 0x1dc41c946db8e32)))))) (q (q (q (q (q (w 0x744370871c942b 0x1c76206856e8dc3 0x16da50bc0cd0ad9 0x255c3dd4a1992e6) (w 0x12fc2834a1b84d2 0x287e04b800a943b 0x18ba510c0cf0015 0x27241c44a238b9a)) (q (w 0x289e40f8788944b 0x206c3d54a298f76 0x1574516c79f1457 0x28c6301891e945f) (w 0xec422d4a339226 0x28de242891e946b 0x112c51cc9d30e19 0x1b1436589089477))) (q (q (w 0x28fe4bf87a2947b 0x36a3a2c9390e89 0x5f616f84e702fa 0x116c22a805f0135) (w 0x24e6503818a85bf 0x2222520c8110f19 0x169447449d993b2 0x15a24ecc9d90b52)) (q (w 0xd8443f4a43881a 0x225c2d288fc948b 0x29262f785dc948f 0x22424a5c94b0315) (w 0x17144814a4b8b8a 0x21d409b88f4949b 0x29464e08668949f 0x141a529c6470cc5)))) (q (q (q (w 0x84c3344a55896e 0xf8c30a4a57841a 0x21da52cc6670cca 0x21de45d888f026a) (w 0x2472413c7c3104d 0x28f651e89050d8e 0x296e1f083e70cd1 0x11741f084290939)) (q (w 0x1b943f94a5d88b6 0x297e219864a8fe7 0xe2a530c3bf08b5 0x27241c54a6384f6) (w 0x1ffa4e4c6c104f6 0x207c3fd47ff9022 0x207e31b86648ff7 0x7da532c215052d))) (q (q (w 0x79447b4a67841e 0x7944e44a699146 0x1ff440d87429393 0x29ae22f845a8e87) (w 0xbc2375c6eb070d 0x9aa536c26b0e8a 0x8ac53647458e8a 0x205c3684a6d854a)) (q (w 0x744001871314df 0x29ce112822d14e3 0x1ff253ac68d0d55 0x8ac1354a779036) (w 0x29ee18f885894f3 0xe2253ec3ed0c3d 0xa395c2670e56 0xf22368c6d30da2))))) (q (q (q (q (w 0xb422d46d387b2 0x1174369845894ff 0x1cb640d872c8da7 0x2a0618b831910c5) (w 0x2302541c9c7069d 0x16744854a858456 0x56c11d4a8791ce 0x12041cd4a8980ba)) (q (w 0x2a36064800a9517 0x1d5a547c2a506a1 0x7942ef46e98dd2 0x1b9637287468eaf) (w 0x2a4603080630c69 0x18d2549c40b08b9 0xe2a54ac05d00be 0x9fc32e4a978632))) (q (q (w 0x17bc3564a9988ea 0x1e264c687889537 0x1bae36083610dd5 0xc64442498d854a) (w 0x58c25f8570953b 0xe1c4fd82f2953f 0x1cb639687fc9543 0x1f923fec1630ad9)) (q (w 0x1b943e94aa38fea 0x1f4e152834c8dcb 0x131a3f0c81b0fc1 0x17143124aa589ba) (w 0x2aa6374834a954f 0xbc24cdc99b04cd 0x205c3cc4aab83ca 0x1e0e40b87828f33)))) (q (q (q (w 0x17024f4c58113d1 0x102c2b84aad890a 0x253e360894e955f 0x2ac613e827b1085) (w 0x234a54dc6c11535 0x14ac1cd4ab3863e 0x2ad628685070762 0x14c455bc3b10a15)) (q (w 0x1704227850a9573 0x2ad41cd84d909b6 0x12f42b84abb9572 0x2afe40887d0957b) (w 0x15ba560c3bb08b9 0x16c22c4ac38b06 0x2b1e2c1839a958b 0xe6a564c5830ad1))) (q (q (w 0x26fc2838acb89c2 0xec422a4acd8862 0x2b462c085c0959f 0x15b2569c3db0a0d) (w 0x27342854ad58856 0x199c10c8614939b 0x14c41cd4ad78cc6 0xef42864ad98a56)) (q (w 0xe6c270856c95b7 0x2b7e242866695bb 0xcfa570c5430735 0x8ac458433f83a6) (w 0x2b9626d839a95c7 0x1adc35f82dd0d39 0x2ba62c08ac695cf 0x2b32575c19908b1))))))) (q (q (q (q (q (q (w 0xec42b7843115ca 0x23342e288ce95db 0x2bc6227850495df 0x1b962ee86e505e9) (w 0x2bce18685ed0d7d 0x184a57ac2d70679 0x2bde35b86bb043a 0x196a4f9c47f13e5)) (q (w 0x27bc133499b9336 0x2bee242845495f3 0xe4c0018a6f0ee1 0xa6c1518a708ee3) (w 0x2bf6248839a94df 0x2bfe45185a3113d 0x2c0642985a310ad 0x27b446c85a111ad))) (q (q (w 0x27b626c856891af 0x164a581c6cf11a9 0x1fda2c8c5910732 0x12f428345938f86) (w 0x2c1e4aa89aa960b 0x15b4584c4e50d01 0x102c22a4b0b8972 0x1adc10e86ba961b)) (q (w 0x2b4e569850c961f 0x2c4617989fb0715 0x742589c07d1061 0x10dc05946db8db6) (w 0x257c2da4b158862 0x2b542b84b17830e 0x16a4074818695ab 0x2c6e40d87089633)))) (q (q (q (w 0x208258ec9730b69 0x1b0c2ad8b1f9456 0xfbc1f987709643 0xf8c1ec85e89647) (w 0x2c9e2e68680964b 0x141a594c9e3069d 0x18c20b4b2b8a66 0x62a20bc56d0ad2)) (q (w 0x1922596c2f31412 0xa443324b2f886a 0x8c1ef80409663 0x180c3344b338436) (w 0x13e43ce85b8966b 0x1eae58d87aa966f 0x128625484a10ee1 0x1fd4412c8250d85))) (q (q (w 0x151429f839a9637 0x15162f686688a7f 0xca41c586ad04da 0x2b8629e8ae09673) (w 0x157a57ec48b15f9 0x2cba59dc3f1026e 0x2cf6334866304ae 0x1eba4b2c9650f61)) (q (w 0x18942ad87e50fea 0x4d40c347e587e2 0x2d061dd850c967f 0x2d0e22d802705bd) (w 0x1e1a562c0631589 0xc1fd86df0ec2 0x164e2c987c0968b 0x61a3e0c2990d09))))) (q (q (q (q (w 0x1fc4b4496792ce 0x282650482f2968f 0x62a5a4c64303b1 0x61a5a5c4f7140a) (w 0x2d3607c8a07940e 0x7bc5a7c6070bcd 0x2d4e23185b896a3 0x7e25aac5731639)) (q (w 0x5144b34b57841a 0x1b0c41387a496b3 0x2084361482789f2 0x1de63bc83929043) (w 0x76432581f1169d 0x2d6e094833c969f 0x11725aec45f0b81 0x197c35b4b5f812e))) (q (q (w 0x2d8e07c818a96c3 0x209a3d2c7c30f49 0x2411d482781f2 0x20a25b3c2bb16cb) (w 0x2da636183510dd2 0x20825b5c40f0015 0x1dbc3a54b6d9036 0x1b0c17988290e97)) (q (w 0x2dc6076831f16df 0x141a5b9c1bf0135 0x11525bac505005a 0x16c25bbc4590052) (w 0xcc435d45b192e6 0xef4012845c92e7 0xb5c35d4b7995b6 0x2df62428b7696f7)))) (q (q (q (w 0x119449587890ca9 0x1e263a582f68cab 0x2dfe5ba83c70a09 0xf225c0c4650b6d) (w 0x196a5c1c45516ee 0x14cc57b4b8588ca 0x2e2629985c0970f 0x61a5c5c9dd0b6d)) (q (w 0x10cc2e04b8d81f2 0x1ee44034b8f886a 0x2e461c986910eee 0x13da5c9c5ef0bb1) (w 0x18d23dec7bd0f42 0x83c35f4b9587da 0x1a0a5cbc60b0bce 0x7bc2f34b9985f2))) (q (q (w 0xac43414b9b8c16 0x1dd41c94b9d8d2e 0x16c623285b08eeb 0x2e7e2f3802f0789) (w 0xefc2f54ba18bca 0x17944c185ea9747 0x1d4e5b687529307 0x180c35b4b6d869e)) (q (w 0x2e9e013845a974b 0x14225d4c14506a1 0x143c58e4bab873a 0x2ebe2008b82975b) (w 0x2b225d8c39b13e6 0x84c3094ac9880a 0x1a5c15886849767 0x2ede0a2855e976b)))))) (q (q (q (q (q (w 0x15a23bbc7770725 0xb6434f4bb9880a 0x1ab25ddc6810d12 0x6a42a6496d92da) (w 0x2efe2998b7e977b 0x1a125e0c47b15ad 0x150435d4b7b96f6 0x1ec63e187b09787)) (q (w 0x1aea5e2c1650ae1 0x2c6c3c74bc7871e 0x2c6e07c82f28f1f 0xd325e4c19b0ad9) (w 0x75c15d47538ea6 0x2f362958b7e9797 0x18bc31680650829 0x1f4652087d0979f))) (q (q (w 0x1572520c5731431 0x4ec58fc6c3163e 0x2f4e2c0896e97a3 0x198a5eac3bb0a09) (w 0x1fc0c44bd78c06 0x2f6e18b838a97b3 0x28ee03f8a3b0311 0x25024acc6cf12b1)) (q (w 0x1b2c4d449418b4a 0x195636586549353 0x25c259bc59b166d 0x16ac51d49718b3e) (w 0x26d636489b49477 0xa36ec6dd0005 0x1b5400146df8dbe 0x1b5e36b80028dab)))) (q (q (q (w 0x72001c6d90005 0x1bc402a401d8dda 0x1b6638981d080ab 0x742376c71503a1) (w 0x1c640e846f18e2e 0x74638d81d08e27 0xe4a16ac73f05a9 0x20a436143938ee6)) (q (w 0x15640d80548d87 0x1bf216ac81b05a9 0x204400e46fd9022 0x1bd63fa86f4803b) (w 0x1be237fc7c30dfd 0x1dbc38046f98ede 0x1c163b787048e03 0x1dea38ac8170f8d))) (q (q (w 0x205c38f4717902e 0x1c6e40b87248e33 0x1bb236ac8190da9 0x20641c946ed9032) (w 0x1c7e40588048727 0x1bc236bc80b0dad 0x202c3ba46f19016 0xe3f780028e4b)) (q (w 0x1dfa389c7ef0e25 0x1ee43c2473f8f72 0x1b763dc86dc8edf 0x1bca3b9c7b90eed) (w 0x1d843af46f38ec2 0x1b7e3b086de8ebf 0x209a3b0c5a91719 0x28fc2ec47758b52))))) (q (q (q (q (w 0x1dee21585c08eef 0x17ac0eb81f30575 0xd4c26283c10476 0x1e2a3bfc0d30016) (w 0x185433447859456 0x1ee6324825703a6 0xbf44e247c395ae 0x1fbe1b083868f8f)) (q (w 0x1a0a3fac3f11641 0x199a402c4c501a6 0x17dc4bd480b886a 0x1b7439e48118bea) (w 0x20661ff8b82902f 0xbca40dcbbd0b81 0x4dc3b048278e96 0x28fe26d8b089053))) (q (q (w 0x2c2634184dd0d11 0x2c862268a390311 0x10625c6ca2d0ac1 0x116c22a8bbd80be) (w 0x19a412b864897bb 0x64c2b64bdf8cc6 0x3dc07886de97c3 0x2e925f2c18b17c7)) (q (w 0x282c1c54be78d2a 0x2fae4b28b3a97d3 0x1a125f6c0cd0989 0x1b7c3e54bef8d3e) (w 0xe2c4a686ac97e3 0x198c13685ed17e7 0x76c2f44bf58cce 0x2fe61938a7097ef)))) (q (q (q (w 0x15a25fdc6031679 0x2e2425e8bfd8852 0x13042864bff8b06 0x300e1e0850c9803) (w 0x1f52602c53d17cd 0xe8c2ec855b0f62 0x282c1c34c0787e2 0x302e4e9844c9813)) (q (w 0x17c00283c908b5 0x303e128864a981b 0x304e3168c118c6a 0x13da60ac0dd0a15) (w 0x9c0054c1781da 0x170c34586709833 0x1bb43ed85fc9837 0x187c55187a28fb7))) (q (q (w 0xfc41d185c509ea 0x17c0054c1d894e 0x30860cb850a983f 0xeb2611c1070015) (w 0x15b2612c6df0f02 0x102c6094c278266 0x1db63b6838a9853 0xeba615c0290a19)) (q (w 0x10ac3164c2d8efa 0x30c60818506985f 0x1fb2619c49f0ab5 0x127c2824c358dc2) (w 0x30de495855b073a 0x142c28280cd0991 0xedc30285e49873 0x30f60cb85069877)))))))) (q (q (q (q (q (q (q (w 0x286261fc3b70bc9 0x173461d4c4188ca 0xf741ec86629887 0x199c1f18664988b) (w 0x26ae1e089aa988f 0x1132624c5cd1775 0x312e1d284f90026 0x1a42626c5cd0c59)) (q (w 0x1a4635386ad059e 0x111a353c1090a15 0x1792627c423083e 0x1ed42bf4c51873a) (w 0x11944ba47b58e4a 0x1904202862c98a7 0x111c02683fc98ab 0x11942dc4c578896))) (q (q (w 0x300e0898c0298b3 0x1f7a62dc39d0a15 0xedc2824c5d8dc2 0x31863b585b498bf) (w 0x181456983090bd1 0x56455e4c63876e 0x17ac1ee85e698cb 0x1ef63de85b498cf)) (q (w 0x2f3a634c2e10d3d 0x31ae2e68c4d0856 0xe6a636c3c10a15 0x275c0c34c6f8772) (w 0x31c63b1838a93af 0x31ce08381010015 0x31d62b780d1098d 0xe642c184051592)))) (q (q (q (w 0x1a1409989fe9593 0xfb461949ff8ada 0x31de1d184f49867 0x172263cc49f09e9) (w 0xedc61c4c7b8e2a 0x18145ef4c7d872e 0x127c33a4c7f872a 0x320e1f6856e9903)) (q (w 0x32162c485870735 0x18b431a8435181d 0x321e087850a981f 0x315c644c7831429) (w 0x322e1dc850a98af 0x7d2646c2a90ce9 0x323e2f385e5005e 0x142a648c1290d75))) (q (q (w 0x2b9a649c3b70a6e 0x32563018ba509ba 0x2e5c35f82ff191d 0x10141cd4c978bce) (w 0x190424786629933 0x12ac07884fa9937 0x327e320862c993b 0x2b9c650c60d0735)) (q (w 0x14dc296839a9947 0x1914030823a994b 0x1792653c62d0c6a 0x182461f4ca98c12) (w 0x32ae0898c6c987f 0x32b62f283db1741 0x32be2a485410735 0x2b9a658c0e912e1))))) (q (q (q (q (w 0x180c5d28cb389ca 0x1384218892c996b 0xe5c3068ae6925b 0x32e65728b7e996f) (w 0x1aea65dc6410cc5 0x8540ec4cbd8d3a 0x31d663a8568997f 0x62a660c3390d7d)) (q (w 0x15b2091c0a90246 0x180c64b4cc382aa 0x71e08481c6998b 0x2b9a663c2990615) (w 0xcf2664c39707c6 0x1ffc3384ccb841e 0x17b42ee4ccd9046 0x1aea668c6b7199f))) (q (q (w 0xcbc35f4cd3865a 0x335e127829699ab 0x3366214842b1711 0x336e30981d50d39) (w 0x32ea63bc4a718ed 0x1a5c6694cbb95fa 0x33765cb8c8e99a7 0x31fa66fc4c30d11)) (q (w 0x1ea461b4ce187c2 0xd5415d4c37944e 0x338e16b80cf05f2 0x39c0c34ce58d0a) (w 0x10d4216856899cf 0x33ae218839a99d3 0x33b634b82b30d09 0x1a02677c4290cc5)))) (q (q (q (w 0x170c3194805900a 0x33ce2e68c3e99e3 0x1b6264bc5cd192d 0x19041cd4cf58e2a) (w 0x33e61dd85e499ef 0x33ee22a83db1705 0x31d267ec4d912dd 0x10041cd4cff87fe)) (q (w 0x340e128823a9a03 0x142a682c69b0d75 0x11724c3c3bd130e 0x13741cd4d078122) (w 0x24c048800a9a13 0x28543c183fa9a17 0x139426e896e9a1b 0x305e28b8c169a1f))) (q (q (w 0x33fa4d0c0791341 0x307c22d4d118732 0x307e1dd89eb130e 0xf2401680230261) (w 0x3456642856e9a27 0x13dc27a801b0759 0x307c066850a9a2f 0x30e260fcbd50776)) (q (w 0x116268cc3970762 0x103c31a8d1b80ba 0x33f62708cfc9a3b 0x327a68fc3b308a9) (w 0xe4c3be4c9f8802 0xa0c14386e09a43 0x17dc0f085da9a47 0x17de163873883c3)))))) (q (q (q (q (q (w 0x7d2692c3ed08b1 0x10ac5654d27804e 0x34ae2f685e89a53 0x1162696c3dd08a9) (w 0x4342834d2f881e 0x1a543404d318982 0x15c269ac4b51a67 0x251269bc4c302c6)) (q (w 0x10b433149458802 0x11ec30189eb1a73 0x34f620084549a77 0x2f7a545c47b1515) (w 0xe6c2408d3f8c1a 0x350e2408ace9a83 0x325a6a2c4c10a0d 0xe545d74d478c06))) (q (q (w 0x352625c8680975f 0x28fa6a5c2150cd1 0x2ef422d4d4d8b9e 0x25025dec3bb13d6) (w 0x10b43dc4d4f81f2 0x34e669c8bde8f73 0x2cc23dcc7b915ad 0x10ac5724b318c0e)) (q (w 0xaae39d82aa9aa3 0x2f7a39dc773100d 0xe741ff85d90bda 0x15aa6a9c45b08b2) (w 0x2a82229c50d08a6 0x8bc3124d55854a 0x2e8e0f98ba2845f 0x330a6abc1f30bd1)))) (q (q (q (w 0xefc2f44cc38986 0x13642644d5983e6 0x142c0668bd49ab7 0x8342f44d5d8776) (w 0x17941f389829abf 0x182c19d86be9ac3 0x32a61d98ca89ac7 0xe6a6b2c20d03e9)) (q (w 0xcbc35c4d678866 0x194c1c54d698c16 0x203c3b185b90d5a 0x258c411896b13a2) (w 0x35ae2c9865c8ca7 0x116a6b6c4751352 0x129c27b4d6f876a 0x35ce25384f49ae3))) (q (q (w 0x2d2a6bac5ef0cb9 0x13ea5a5c0e9094e 0xd3a6bbc55b145a 0x160c67f49df93be) (w 0x14cc2c18c7499ff 0xec42824d7995c2 0x13941cd4d7b897a 0x35fe1c786be9afb)) (q (w 0x198a6c0c0e71659 0x105a6c1c39b086a 0x361e1cd8d8589b2 0x35fa6c4c47915c1) (w 0x180c6bf4d8b8c1a 0x363e19b86be9b1b 0x1ae46c8c4e30d39 0x35ae6b585b89b27))))) (q (q (q (q (w 0x15726cac5c30bb5 0x17344c14d978276 0x366e066800a9b33 0xef42854d9d8056) (w 0x1b6438d82309b3f 0x368e29a850a9b43 0x22b26d2c3611419 0xd841c44da78652)) (q (w 0x36ae2e686349b53 0xef428584d91315 0x50436f4dad95b6 0x9d436c4daf827a) (w 0x50c36e4db184de 0x162c1cd4db3827e 0x36de2e08db58b1a 0xc861ae8321070d))) (q (q (w 0x36e6137827503a1 0x1a026b2c0271ac9 0x17346ddc4e309b2 0x36fe26c84c49b7b) (w 0x28ba6e0c4330c61 0x2562517cd73094e 0x1345a24dc38f3a 0x2b1e2708ac69b8b)) (q (w 0x371e2b780d10ad1 0x2b8249cc0e91271 0x2fb26e4c53d1976 0x10a420c4bed89b2) (w 0x129c5c68c769b97 0x158451684f4971b 0x1cee39d8690945b 0x2fca63bc6cf12c5)))) (q (q (q (w 0x30425f9c27d0bde 0xe6a608cc4d0b9a 0x36f46568dcd87ce 0x1a5c3414dcf8b9a) (w 0x16940c44dd18566 0xecc1cd4dd3826e 0x1d4429d88589bab 0x26c22c4dd7862e)) (q (w 0xef4049845a9bb3 0x434089800a9bb7 0x377e55f85da9bbb 0x1174496805b0ad5) (w 0x1ada6f0c40d08aa 0xa943394cb39966 0x2b9c66d8af69bc7 0x3796240845499b7))) (q (q (w 0xbd26f3c68b0d79 0x1a2c18686710e86 0x142a3a1c6b70d7e 0x242a6f4c5051b3a) (w 0x2a6f5c8990b3e 0x2b5456e4ded804a 0x2a0e541838895bb 0xd8436083171541)) (q (w 0x2c4618b8b109543 0x2a4fec9fd0715 0x136c6754def8196 0xf64675c5710ade) (w 0x37ce16c82ba9be3 0x116a6fac6890d02 0x273422d4dcb9b96 0x141c1ed83c6939b))))))) (q (q (q (q (q (q (w 0x12f43444df78a1a 0x1a0416c86889bf3 0x9145384dfb897a 0x37ec15d86889bfb) (w 0x1b045884dff897a 0x17ac10981f49623 0x2fc42e54e018bca 0x4c05e82a517e3)) (q (w 0xbc42ef822b0452 0x1f34132826905ea 0xe2c3b189570e82 0x2292701c1e50d82) (w 0x13642854dd79bae 0x380a702c3bd15b6 0x20f2701c31704f6 0x9ec4828e078912))) (q (q (w 0x170c3124e0984fa 0x18d4681862c9c17 0x38361f385e89a07 0x383e2838ad315b9) (w 0x177a708c3bb0bd5 0x37c422c4e13873a 0xedc1cd4df188ba 0x385e0ed8b249c2b)) (q (w 0x29c270cc3bb1c01 0x20ca0f3c1e703be 0xa9433a4e1b84fe 0x387e0c98dea9c3b) (w 0x1172710c1971bd5 0x2c206845915da 0x2bb670784bf1b5a 0xeaa711c71b0db1)))) (q (q (q (w 0x10340054d219a42 0x2bb67108aec9c4b 0x992710ca770ce9 0xa941784e278e6a) (w 0x2f6e13e8bda9c53 0xeec56089cd1681 0x136427e898a939b 0x38b61dd85e89c57)) (q (w 0x27e255bcab70735 0x142a4fcce1f15da 0x2a1a576c3e707ba 0x101c00549f993f2) (w 0x387e3f087ce950f 0x27e262dc50f18b5 0x17aa4fccdeb0332 0x142a014c0270052))) (q (q (w 0xdd446a4deb876e 0x166c4fc88f29c5f 0x131c26d856e93f3 0x27e44854e31978a) (w 0x38ce26d84c693f3 0x116a71ac1e51201 0x38de2408bdf07ba 0x151271cc6030bcd)) (q (w 0x264530454588be 0x38361d98e0c9c77 0x33da71ec5a111fd 0xa945504e3f94b6) (w 0x39061ee83c89543 0x2a6a721c3db0791 0xca428d838b129a 0x18343314e458d82))))) (q (q (q (q (w 0x27146e686b89c8f 0x854334864a9b9b 0xf9c35c833d03a6 0x18d4657839b1312) (w 0xd4c6e883710c5e 0x1a0c34080d31b9a 0x10b431a4dcd9b76 0x13f41e24e498c5e)) (q (w 0x8ec0028d1d1c02 0xe5421986410c26 0xd4c15d81d703aa 0x8ea725c0d31c92) (w 0x1ae4725862d0812 0xd4c15d89c503ae 0x1a040698dcd1c92 0x23c4174dcd8d06))) (q (q (w 0x1f441b4e4b8102 0x25a2725ce4b110e 0xe8c2254e4d81ce 0x3946234865c9c9f) (w 0x25a2729c73104d5 0x7945074e55811e 0x38d671a88a4941f 0x2b0a72bc0f909ed)) (q (w 0x1b2c62c4e59880a 0x221c09a886e98b3 0x4d443d4e5b9166 0x21d272ec8bf1126) (w 0x39c4a54e5f826a 0x398e321862e9cc3 0x1b9c732c7611131 0x22bc47982f10e92)))) (q (q (q (w 0x2c1df85eb03b6 0x3802733c299081e 0x39a620a8005078a 0x1964735c27d11a9) (w 0x22bc17887470fe6 0x224c09b887a8cb3 0xa64733865911f6 0xa422d845f0bda)) (q (w 0x2c1df85eb03b6 0xd540bf8e69081e 0x12e426f837906e2 0x2bdc1cd8d35147e) (w 0x18d47248e63061a 0x18bc12d82590c6e 0xb5c0ec89c5046a 0x373435b8b0f0d76))) (q (q (w 0x1966341868101a6 0x223432ac3a30ca9 0x2224449888f110e 0x3744f2894a9ccf) (w 0x392c04e8ab10062 0x23b24f2c9f7061a 0x1fcc32b88ab16c6 0xe2c3b187690e0e)) (q (w 0x39b607c8b2c9cd3 0x39a413e88ab11da 0x2cc03c890b1606 0x299c4fb830d13ca) (w 0x231c32a88ca93cb 0x279446888cd118a 0xdc42e0800b1cce 0x30a42b1841106f2)))))) (q (q (q (q (q (w 0x34c4e28299100a 0x18dc1f686830d02 0x2796366891e8cab 0x19541b88b5b15d9) (w 0x18241ee83e907c6 0x96c12b8659072e 0x17b472486350c5e 0x7644e282351cc6)) (q (w 0x1adc58786bb05ae 0x1a0c34080d31b9a 0x17040bb859485af 0x1956232844887d3) (w 0x1b0a32cc27d1189 0x23c44249f79552 0x2c244de4a67918a 0x10cc3244aa98d06))) (q (q (w 0x399e33286691b9b 0x231a734c5cd0bd5 0x179a737c8cd0746 0x136c2624e718b9a) (w 0x119c23a88e09ce7 0x39de2bc887e9ceb 0x212252cc64314b1 0x215a73cc87d0a4e)) (q (w 0x19a273dc8fd0a4e 0x289c2244e7d95fa 0x3a063e585c89cff 0x37da741c3f1088d) (w 0x302c3d74e858982 0xe6a605c55b073a 0x39dc47f44b7896e 0x1a3c40889129cef)))) (q (q (q (w 0x3a262e288a69d0f 0x3a2e1ca83970b29 0x45273bce771215 0xe6a746c50716ea) (w 0xda246c48d0926 0x1262008c3d70022 0x28fc2e040378732 0x17bc32b44939b76)) (q (w 0x17941ec8a569d1f 0x762748c6110bce 0x1742749c28f0526 0x2bf463f4e958cf6) (w 0x180c3324c7f872e 0x3a6603181669d2f 0x17026a5c60f1a95 0xcdc35c4e9b95fa))) (q (q (w 0x3a7e39a87a69d3b 0xe6a750c3f10abd 0x1f442ec4495892a 0x30e400383c69d47) (w 0x2e6416b4ea58992 0xf9c30b4b998b9a 0x1882753c6b5043a 0xf6c4a94ea98456)) (q (w 0x1c2624eab87ce 0x13040054ead878a 0x3ac6208800a9d5f 0x3ace34182b105ad) (w 0x3ad632086050735 0x142a75bc6090735 0x102c22c4eb98612 0x3af635f88969d77))))) (q (q (q (q (w 0x3afe48586c71245 0x2fa2581cb031215 0x2092760c6cf062e 0x35da4c0c5c51302) (w 0x146c4274d77894e 0xf8c30b4ec39182 0x145428d88589d8b 0x218c28b89089d8f)) (q (w 0x149c42a4ec79d8e 0x34c1604ec991d6 0x23c2765c2d90cfa 0x2462478cec71d92) (w 0xf745bf4ec787e2 0x4244444ec98a0a 0x3b3e14681d89d9b 0x3b4624284971c95))) (q (q (w 0x1a0406583051be5 0x2c246dd84b50a0e 0x1ae42718e3e9be7 0x38da71fc6bf1cce) (w 0x183c7334e37872a 0x14141ee86be9da7 0x143c35f88f09dab 0xddc1bd88829daf)) (q (w 0x3b6e047889e9db3 0x152a76ec531158d 0x27e276fc3950732 0x13fc5f64ee1835e) (w 0x46101801097db 0x391a101c5a5176d 0x16a472b4bb78902 0x35c62d08d709caf)))) (q (q (q (w 0x2f6259dc5a31675 0x16944d64bd98b56 0x32762d48c9c935b 0x375a5b1c5a916c5) (w 0x167c63b4dd786fe 0x2e063658b8098ef 0x3b52771c6cf070d 0x74c52c4ed58a6e)) (q (w 0x3b4e0e98ed294b3 0x1f924adc6c512b5 0x169c62547e58b46 0x20661ca88189897) (w 0x2e322d8c6cb0b61 0x16845164b8d8b46 0x2d2e2d28b4a945b 0x3a1a49cc5a91271))) (q (q (w 0x16a45f24e878d1a 0x35e629e8d7897cb 0x2fd2603c5a7180d 0x167462c4bf58d92) (w 0x2ce63648b3898b3 0x27604e8005013d 0x27e08c80070235 0x35ca08cc59b182d)) (q (w 0x14dc68c411b8b42 0x19562ce86548b37 0x2f6a5c0c59d1701 0x16742d84bdb8d9a) (w 0x1fd62d187f48b63 0x35da517c5a1145d 0x169c60e45a18b42 0x2fce3668bf2982f))))))))) (q (q (q (q (q (q (q (q (w 0x6ae0d581bd013d 0x3076584869f0d05 0x59a615c0251855 0x1b6268cc005000e) (w 0x15cc2b64d73864a 0x254c2e68b9e9aef 0x3b962e285da973f 0x25ea773c40b1be1)) (q (w 0x211a774c63b0c72 0x1772775c8e708ce 0xe8c4894eed8746 0x142a778c8e71ddf) (w 0x319c30b4ef3878e 0x17bc4914ef58bce 0x19411d4ef79226 0x8ea77cc62f0c5a))) (q (q (w 0x288c6268065049e 0x317662e85fe9df7 0x31ee36c8c7b0c41 0x236a77ec3a10941) (w 0x192a77fc83d08d2 0x1b4a780c62f1c92 0x37c2781c005081e 0x19fc2b84f05881a)) (q (w 0x35c44754f078ba6 0x1892475c90711ea 0x1a2c3434f0987e2 0x3c3606481149e17) (w 0x212a03ac43900e9 0x163456c4ecd9d9a 0x3c462f78e509e1f 0x2a2690c5211a41)))) (q (q (q (w 0x137434e4995932a 0x1c4e389875a9e27 0x1d6e1ff8ae10b81 0x184e30983e31a59) (w 0x2dd2696c4bd0d01 0x39436f4f15897a 0x3c662088bc49e2f 0x2b2a691cd230ef1)) (q (w 0x2b2e283850d07b6 0x3c6e1f183e10d7d 0x20ba78ec6470ccd 0x127c6bb4f1f84fe) (w 0x2b7e1488ade9aef 0x2e0a790c3a3110d 0x364435f4f238816 0x3c9e15282f29e4b))) (q (q (w 0x1ae474e833303b1 0xcb419781d89d3b 0x1840328abc9e53 0x3cb60cc845a9e57) (w 0x158c22a4f2f8766 0x1b044fe4f318a0a 0x116c0ca850a93fb 0x16f44fc41958a62)) (q (w 0x264603f89909e67 0x3cd646e81e5113d 0x26b479bc13510e5 0x180c6474f398312) (w 0x19cc39682649e77 0x3cf651485b28e5b 0x2dd279bc1451e6d 0x39c42a4ae595ca))))) (q (q (q (q (w 0x7943724f3f81f2 0x226c11588a88dcb 0x3d0e3638a189e83 0x219a7a2c6c712e9) (w 0x221a7a3c13b028a 0x21aa7a4c5a30b4a 0x3a445a4f4b826e 0x22827a6c84f1106)) (q (w 0x3cfe79f884d01d2 0x3d3e0f280e710b5 0x3d46133899f1359 0x389c3614f5380fa) (w 0x22b40f289109c4f 0x3d5e03e89ac9eab 0x19a27a9c22b1ea5 0x12f47074f598912))) (q (q (w 0xf741f389249eb7 0xf641f089249ebb 0x2c2068ec89ebf 0x249434285e10196) (w 0x34a42728a3f1e2a 0x3d6c55e8f5d0736 0x3d7625e856d15aa 0x25865c0808f12c1)) (q (w 0xbd2590c5ab1641 0x12c6fe4f6181f2 0x339a7b1c26904ca 0x37bc2834f65826a) (w 0x3da61948bf29ecf 0xe227b5c22104c9 0xc5c1c34f6d84fa 0x3dc615182f69edf)))) (q (q (q (w 0x363a21cc4390c95 0xcb408a4f738c16 0x3dd60048005066a 0x272a7bbc08f11b5) (w 0x23c0c54f79811e 0x9ec03e894a9ef7 0x38762538e1c9efb 0x3dfe558892911a1)) (q (w 0x26bc45481e51219 0xc645f44f8184d2 0x3e1606585069f07 0xcfa7c3c4e30a99) (w 0x277c2af433f83ae 0x51403e818893bf 0x3e2e03e88889f13 0x3b8a7c6c27d1c4d))) (q (q (w 0x12c1184ee38652 0x3e461208f009f1f 0x3e3e1328f8f04d1 0x7aa5a9c52316a5) (w 0x3e4e1328267002a 0x3e4a7cac0791d75 0x116a7c9c6d90e32 0x130c3fe4f9780f2)) (q (w 0x3e660498a608ffb 0x1882692c0791a49 0x102c6e34f9b9546 0x3e7e22f8b769f3b) (w 0x2dda7d0c40d1b39 0x103422c4fa38816 0x5043684fa58122 0x3ea62058b7c9f4f)))))) (q (q (q (q (q (w 0x1aea7d5c6030d71 0x178422d4fad8a8e 0x199a7d7c4850cd2 0x167c6044fb1892e) (w 0x207e2f6881e9f67 0x3ed632084010c61 0x3ede32084050c61 0x35027dcc50f17cd)) (q (w 0xa247284fbb8b02 0x1a2458484c49ca3 0x3efe0d489f89f7b 0x2e027e0cc0515f9) (w 0x11e440c4fc38f76 0x33fe1cc8cfe9f8b 0x3f1e1a789e30319 0x3f2634b83330d75))) (q (q (w 0x348a7e5c0f50da1 0x1eac59d4fcd88d6 0x17027e8cbd91f9f 0x15e46cb4fd393e6) (w 0x1a4e26986929fab 0x39f2640c68b1901 0xa943a94fd78c1a 0x3f6e2bc8a189fb3)) (q (w 0x333a7eec45f17ad 0xf3c3004fdf873a 0xe6a300c5db0bbe 0x199c52d8fe1886a) (w 0x3f9614a8f589fc7 0xc7618e81dd05e1 0x3f9e135818305ed 0x1b647d3c13d1f4d)))) (q (q (q (w 0x3f2e0778fca9fd3 0x29ba7f5c5cb0c01 0x88c11481e303ba 0x27de11589f69fdb) (w 0x1a4e33986930ced 0x1b8438a88090b8e 0x1a3c3394fef8db2 0x3fc63e481d10b8e)) (q (w 0x3fce04480830db9 0x17fa7fac22304c9 0x93432d865707a6 0x6b41be4ff78492) (w 0x222679f88889ff3 0x19a27f1c4e11fc5 0x267c1334ffb890a 0x3ece3678fb29ffb))) (q (q (w 0x18d454a80611be1 0x352634a8d489fff 0x400612782570c61 0x199c33486471941) (w 0x12562478494a007 0x8ac1a55005a006 0x3fe07f800a8697 0x1122505ca0b1339)) (q (w 0x30d431f50078102 0x4026210863e986b 0x115a805c27d1419 0xf6c2f4500d87da) (w 0x20843f08624a01f 0x1f7c30050118b8a 0x276280ac6e12027 0x14fc2e049d986f6))))) (q (q (q (q (w 0x406604789aca02f 0x2b461cd8ae115a1 0xe6a80dcff31b71 0xadc66f46118c22) (w 0x3496692862299bf 0x99a71fce3f0cc9 0xc64434501d8102 0xabe40b82aea03f)) (q (w 0x53240bc27b152d 0x9aa0a6c6d70e06 0xaba810c18b133e 0xa141c542af8182) (w 0x3e45048760a047 0xd9e3898366a04b 0x18c2389c05902fd 0x19e435d46458c8a))) (q (q (w 0x40a61d18756a04f 0x532815c30f0db1 0xb5a0a6c0850116 0x3a5a33ec67d0cfe) (w 0x1912816c25904a6 0x299c4b44645846a 0x1f4416502f910a 0x20dc2328842a063)) (q (w 0x4dc58b4e759cea 0x40ce0448db2962f 0x40d64b5876314c5 0x122430782930cd1) (w 0x3b6e76d8880a06f 0x369e5408da71099 0x2ace5408ab310a1 0x13b479f80ed1095)))) (q (q (q (w 0x40ee11a8e62a073 0x157281ec0e91ef5 0x18b2278c7b109e2 0x28146b8503f9a02) (w 0x410e20f8b44a083 0x2c744b184f112cd 0x2c5e2bc8b1689e3 0x259c3d2855509ed)) (q (w 0x20c22aac963163a 0x9ec822c8450632 0x2e12823c389070e 0x20441a4b8584fa) (w 0x1b443f45049918a 0x15f42bd8778a097 0x13c60a284f08af7 0x15f672a8e5b12cd))) (q (q (w 0xc8c193835f03a1 0xd1c133504d8ee6 0x414630186bea09f 0x23a647480f91145) (w 0xeb2829c9fb1ec1 0x414c1c543ad879a 0x10742af50538d9e 0x15dc4108a191456)) (q (w 0x415e16c81d8a0ab 0x5ae002800702d5 0x3d4a82cc1451135 0x5540054f5384f6) (w 0x2a165428916a0b7 0x20b207ec6fb01f9 0x9f47c146fb86c2 0x3c44b3505d8d92))))))) (q (q (q (q (q (q (w 0x417e0448ff31b66 0x1c666d8871903d5 0x402a3a2c74505ed 0x88c133500b8d9a) (w 0x1b5c381814aa0c3 0xcd434b86ba8297 0x3bb60f28eec8e07 0x1b72831c7151b61)) (q (w 0x407c43e50658096 0x227c18c88e4a03f 0xa942538676a0cf 0x36963678da4a0d3) (w 0x1b72835ce490735 0x1ae20a3c1470292 0x128c3b8506d8d2e 0x1b7c82a8778a0df))) (q (q (w 0x41c604180890306 0x3bf627b8efd09f1 0x1de4348c5f50d21 0x417c36f8575100e) (w 0x20c77e80f1163a 0x25ac40685150112 0x2c7277ec8230f42 0x3bf628a8efd0aee)) (q (w 0x21b25d4c22b1751 0x93c0ec505f8af2 0x79477250738432 0x41de0d98874a0eb) (w 0x374a83cc1350311 0x3e24420507b811e 0x3bd283ec8bd1122 0x3c7c449507f83ea)))) (q (q (q (w 0x4206365891e9e3f 0x420e45f822b1229 0x421646189ad1131 0x220a284c50f0a11) (w 0x22fa843c8b3011e 0x4d45ec4e1b9c36 0x88431b899aa113 0x41f683e88f89337)) (q (w 0x155628b80e90aa9 0x2392845c3a3121d 0x2302846c8530a4e 0x2302847c8fd028a) (w 0x1be409150918a4e 0x94462641238e22 0x1f441950939b56 0x21942938922a12b))) (q (q (w 0x4246848884ea12f 0x2c6284cc1b71075 0x211a84dc8531cb6 0x23ca7c4c8c31f12) (w 0x239a84ec8650a2e 0x24fa83dc87f20f6 0x16d42db908d08ca 0x1eac750493f8b5a)) (q (w 0x6dc725509f8312 0x428e2058d02a143 0x108c40784d70e75 0x208c2f7895b08de) (w 0x2eea852cf45163a 0x421447f50a79b76 0x178e2f1850ca10b 0x42a6461814511fd))))) (q (q (q (q (w 0x39e68488b3f1cf1 0x211a855c42d0ccd 0x358428550ad80fa 0x42c6099817ea15f) (w 0x2ca859c4310b1d 0x514419406f80de 0x62c0c3807d1076 0x42de1cc854ea16b)) (q (w 0x239a85cc1590ad5 0xeec85750bb88ca 0x230c1158918a15f 0x341e2078d06a17b) (w 0x2f5463e8fa113d5 0x33e46b089831d8a 0x39fa63ecef50776 0x142a73fc7bb08ce))) (q (q (w 0x8e431a4fa18776 0x421c0a288d8a17f 0x43060c58187011e 0x141c28683db0a9d) (w 0x430e1dd898a8a9f 0x2a862c2d90581 0x181c73350c79956 0x2f72864c1d30522)) (q (w 0xeec4f58667085a 0x43365a18e10a197 0x433e4358137116d 0x7e254cc5ef1531) (w 0x6f441950d1805e 0x35b613f8d6ca1a7 0x435659f894110e5 0x435e0f782190bcd)))) (q (q (q (w 0x23b24e1c9c304cd 0x22d2476c85f0a2e 0x239286cc84f0a2e 0x1d286dc8450102) (w 0x96c21c407584b6 0x40e617390388873 0x3a0a727c5a71c9d 0x1b347284e838b46)) (q (w 0x3f562cc8fd49ca3 0x26727bcc5ab1ef1 0x16745a9499d8d9a 0x3a3e3628e8e96a7) (w 0x39b254cc6c51531 0xe5c7eb4e6d8b52 0x40f62d3903c9faf 0x275a2d4c5a91699))) (q (q (w 0x16744b0459f8b3e 0x7360e68ff68b3b 0x39522ccc599162d 0x3aec6a949618b56) (w 0x2c5e3638b5293af 0x33225a6c5a31d41 0x1b345c24b5387c2 0x205e3648816970b)) (q (w 0x4012664c6c91f05 0x168c4c84d53851e 0xde1cb80369323 0x223a72ac25103b1) (w 0x146c4154ea19e42 0x9fc4204f21908a 0x21fa7c1c22b2106 0x3bdc4b64ff78276)))))) (q (q (q (q (q (w 0x437603e8dd2a00b 0x226442388ff10fe 0x438612c8f00a1bf 0x22d645a85151171) (w 0x24e2001c0030555 0x21944738ef100fe 0xaae4798899108e 0x23ca802d005123d)) (q (w 0x244a871c90b0a2a 0xe7460a50e5a14a 0x439e3c083aa982b 0x3844857821318f9) (w 0x317c1cd4c7d99f2 0x21fc83c889898bf 0x121486650799186 0x40f550cd8776))) (q (q (w 0x637687390e42 0x9ac12482c903fe 0x8ac4d78ba9069e 0x1c2438689e113de) (w 0x26c444846ed828a 0x26c684d88868e73 0xb5245ac8b51181 0x138c2a740d581aa)) (q (w 0x34c415b810d0d0a 0x43450e42d58982 0x84610881f88a9f 0x2876206815f0add) (w 0x1dca84dc4e50d09 0xd7c0e8895b0d1a 0x244c490846b08de 0xc8c48f8f452016)))) (q (q (q (w 0x230c46a9005064e 0x25ea4adc37706e6 0x26d432b846b049a 0x402c35283270646) (w 0x25ac3f88763133a 0x235413e85230a3a 0xdcc4ad891f0d4b 0x256c33590e492b7)) (q (w 0x40160ac8d1492b7 0xdcc352895b123d 0x2d6447b46a5923e 0x23624adc8bb111e) (w 0x1ef2872c8b316b2 0x15c42b7849f0ae6 0x43a60488d2e8f7b 0x143c28a850711e5))) (q (q (w 0x2d5c10880b2a1d7 0x42473c884a8423 0x250473d4b5781ba 0x374084884b2122) (w 0x3744b38ecc9cf3 0x417e82f88c89d9b 0xc844b6835f1021 0x25ac3b183291dc6)) (q (w 0x2834826838a9023 0x25ac3b180a508e2 0x11c630e85d8814b 0x419230ec1b110bd) (w 0x248a771c1d10026 0xb1c69146a58d4a 0x41543a9846f099e 0x3f6c7ea8387163a))))) (q (q (q (q (w 0xd842bc8da50276 0x258c3d8896b0ec6 0x3f561af86e09a47 0x3bca3c2c7851d05) (w 0x3bce264839709b2 0x3dc07883a10ee1 0x346a826cd710236 0x9241c34d1b80ca)) (q (w 0x15dc4908e870716 0x2c744b6897d0ec6 0x419646a8e8792d6 0x3bc41f68b5f1131) (w 0x46c808904d073a 0x42f449089191226 0x15d44b187a5008a 0x23cc28a8b1d0aee))) (q (q (w 0x155c5b64b5f86ee 0x3aa43128c35049a 0x244c19183270b8a 0x2484832891911aa) (w 0x20843f088c3217a 0x2212826cb1d0aee 0x212a832c8b116b2 0x2ce4766884f028a)) (q (w 0x374088810920ca 0x25ac3b18823101e 0x3b367a2845f09da 0x256e06e811112b5) (w 0x1a9432683732099 0x39e60888e78a1db 0x211c44c807d2109 0x43c63e190ef8912)))) (q (q (q (w 0xdec1cb8399078e 0x39e4875850b0992 0x2d7c876850f0a4e 0x1a9400489630dce) (w 0x3bc408d4b5f86ee 0x1e9422f8d1d1242 0x14542e889631e8a 0x3bcc6fb50f391e6)) (q (w 0x117c68e8ecd1de7 0x3b362e880091e8a 0x3bcc1bd90ef1a39 0x1b9c76685271cf2) (w 0x24352837312c6 0xddc5af90f30ba2 0x220c408884a96bf 0x2d6459c884e9d9b))) (q (q (w 0x4244ad90651d9a 0x1d8c411880f01ba 0x2c742bb857512d6 0x408a4adcf4508be) (w 0x15dc0524ecd864e 0x230c42390850aea 0x2c747a286e711aa 0x9ec4d740a592c6)) (q (w 0x11dc46688bb121a 0x128462583a9002e 0xf2c2a983930f2a 0xe4e47984f909ee) (w 0x67444c8efd2109 0x230c73b881110ca 0x15d428a85ad11aa 0x1a4450a44a18aee)))))))) (q (q (q (q (q (q (q (w 0x3dc07886d11006 0x2ea444c45539db2 0x1ba42a986919232 0x15d4411880f0d86) (w 0xdec28a8b1d0aee 0x24345d4888e8aa7 0x3ef414c85531176 0x15d42bb839306f6)) (q (w 0x1cd43748b1d1e8a 0x1b0c28a87910f4a 0x2432688f312c6 0xdcc2e7866b008a) (w 0x2aa4108830a8727 0x421414c806d00f2 0x173c348887f014a 0x1b0c37489630dce))) (q (q (w 0x3d1422f8b1d0af2 0xdcc352895b1186 0x2d6405e90708423 0x1b9c3488899210a) (w 0x154e36186e912c6 0x147429186919186 0x2d7c1c9837b0422 0x2192108c6a506ee)) (q (w 0x406447343938362 0x1b9c052889921d2 0x6747a2845f12c6 0x15dc73b881110ca) (w 0x23542d68b1d0aea 0x3e2487488e68f2b 0x27041bd88992032 0x39e4875850b096a)))) (q (q (q (w 0x1e54287852721c6 0x16b448989630dce 0x84446183730d4a 0x43b2108c37716be) (w 0xdec2a9479586ee 0x230c3ca851d0a46 0x1284489455386ee 0x1b9c33588f30943)) (q (w 0x25ac4b187bb0b6a 0x1e561b983770aa6 0x37cc00584c11775 0x154c2e782110f2a) (w 0x34c4005479586ee 0x1e54287851511e6 0x41822a9c5530422 0x1dcc6dc86e100f2))) (q (q (w 0xc8c193845b0ef2 0x3a1c1ce83cb1de2 0x248446188d50236 0x1cd42ba857708be) (w 0x1b0c58e89750f4a 0x2923cac51512c6 0x16b473b819d0362 0x15dc461881110ca)) (q (w 0x23544898b1d0aea 0x230c0a288989007 0xdec68183ed0ac2 0x1ec473c90eb093e) (w 0x1e5447989630dce 0x200c29383730ba2 0x154c1b983770422 0x2c7437384a08f2b))))) (q (q (q (q (w 0x23cc335851512c6 0x12863ca837706e6 0x255429c86411781 0x34c408682d51bee) (w 0x1e5400584a10982 0x84435285ad0aa6 0xe542168ad68423 0x23fa16acbdd08aa)) (q (w 0x6c441d42118422 0x42f480889188943 0x15bc1f689131242 0x8441bb8b1d0ae6) (w 0x102c77884f48a73 0x15cc2b6856f093e 0x23cc4b18b1d0f4a 0x15bc25f8eb08aa7))) (q (q (w 0x14e42a98b550ada 0x1a8c49945398422 0x17140848ccd0a16 0x244c490891910ca) (w 0x2afc2878571093e 0x2a9c48c45539046 0xfb44898921217a 0x149c41087e10aa6)) (q (w 0x15c22a9c51511e6 0x1454479854f1d62 0x6c477547958a1e 0x165c6f88a1910ca) (w 0x340c2b78a950ae6 0x104462a85270b5a 0x154c3ca84b30016 0x143c28a88f30a9e)))) (q (q (q (w 0x8441bb85d10a72 0x295c0fc45398d4a 0xf6c1ef81308aa7 0x256e77788f29007) (w 0x1e9427a8e251de1 0x2706479851512c6 0x2702553ce6f1189 0x15bc24f84c3097a)) (q (w 0x270610885390ada 0x2d5c2e785871775 0x12f428387950222 0x145429386e711e6) (w 0xddc58e89630a1e 0x27042b982110a72 0x1e5654584548a73 0x149c8758e7911e5))) (q (q (w 0x413447f49c18a2a 0x3bcc1bd90f096af 0x132473c83970732 0x149c4e088f301a2) (w 0x258c3738b570a2a 0x1a94326837306ee 0x59400545278a72 0x42f45b6416382c6)) (q (w 0x270646188d5148a 0x27025abc13302b2 0x4cc5ab800b02aa 0x14e41b9852702c6) (w 0x22647f9907882c7 0x90c163832703a2 0x2db45068753070e 0x1d8c37388d5148a)))))) (q (q (q (q (q (w 0x5544b589631186 0x4cc00580b502ba 0xddc10885d11522 0x58e29c837302c6) (w 0xc34293c5530615 0x18c02d86d296bf 0x33c06886889783 0x20441c980a49c4b)) (q (w 0x230c4898575029e 0x2c58e89c111aa 0xddc47f813320aa 0x1a42052c3730a72) (w 0x14741bb88ff06f6 0x14e471280a50a46 0x2a052c5cf02c6 0x15cc2b4414f96ae))) (q (q (w 0x2941bb814e8727 0x173c71283730a72 0x2d7a052c53902c6 0x53e4ba897d08be) (w 0x239c2b4895b18f1 0x208c58e87a10ae6 0x1a4678188f30a2a 0x2b2c27283050d09)) (q (w 0x1a4425e85690b2e 0x1840ac86310c82 0x16b4005806300b6 0x58c05286a50a72) (w 0x1a2c0a740638422 0x324068868521d6 0x14e43528063019e 0x1224874406382c6)))) (q (q (q (w 0x53e51f858e814b 0x3dea0b1c4ab20dd 0x18c491421181ba 0x1a462448fa48a73) (w 0x1a964fc85331955 0x1a94408c37b13e9 0x21bc37588b28d4b 0x3a6c66d46eb8b4e)) (q (w 0x12cc1dc895b93f2 0x141c78a850b0aca 0x27e440881130a66 0x68c0b546a58d4a) (w 0x1c00289f902d2 0x2b820b4c6a506ee 0x1d6c2b746a587fe 0x33ac586475b93f2))) (q (q (w 0x336456149c18816 0x142c25983b90736 0x204408985330a0e 0x27640b4c16913f2) (w 0x222c2d588d88773 0x2d5e1bd8ac39e92 0x44c299850b077a 0x5a64fc81690772)) (q (w 0xee646a86eb11e5 0x1bae4918e4510c9 0x2a4c68183bf0ba1 0x2dda5afc0050816) (w 0x2b644fc4c7987fe 0x336c23c8c7899b7 0x44c1de850b13f2 0x3da44254c799022))))) (q (q (q (q (w 0x16ac4734e459126 0xdec63c85ab9132 0x39be040884698f3 0x1d8c4ab88e704d2) (w 0x39e655886c10716 0x203c2ec8d210d59 0x11cc3b187670f9a 0xa243b6894f08da)) (q (w 0x11b619486c10bde 0x31ba239cc7913b1 0x2b645ba850b096a 0x169444749d993f2) (w 0x169444c4c6f91ee 0x3da442b4d2191fe 0x235472285a511f6 0x31bc0b48a4706e6))) (q (q (w 0x142c28789f91b46 0x44c63c8ac3077a 0x168c46e45a588e6 0x132456d4a4791ee) (w 0x1692637c0071c0a 0x31bc5ab45a586f6 0x39161de82d49c0b 0x2d5a743c5a31075)) (q (w 0x44c4ec848b1c8a 0x11cc63c816913f2 0x44c63c8e050b4a 0x34f456c49d988e6) (w 0x2b0c1de8485130e 0x27e42398c7906f6 0xc2a2d2c5a513b2 0x384433f85e91d4e)))) (q (q (q (w 0x7cc0898b5713b3 0x32ac29584c90782 0x300c0038c7913f2 0x432a5abc4730b4a) (w 0x27e457e8f9914ca 0xdec19f8ac30b9a 0x17ac33f83730616 0x14d429584c916ae)) (q (w 0x7cc6018cab0782 0x31e423981130b4a 0x5a64fc800702d2 0x116a19fca450695) (w 0x2e245dd447380be 0xca43b645a593e6 0x2e1a561c6c10bde 0x13f422a4b578d2a))) (q (q (w 0x27cc25a8ab498f3 0x13043444e0588f2 0x1bec4194e45856e 0x38c237dc387129e) (w 0x2ad2718c00902ca 0x15a225bcab9096e 0x5a40054ab595e2 0x12de1ff84b69573)) (q (w 0x12dc6e3858319b5 0x43425f854f1bee 0x27d40b489f91572 0x27cc56244b79a42) (w 0x290c2b784b313f2 0x2ae625b840d13ea 0x27e44f98acf0735 0x160c25b840d13ea))))))) (q (q (q (q (q (q (w 0x12de4fc8ab90b02 0x16aa55cc4070ad1 0x2a442b744b7896e 0x12de25b8d2095e3) (w 0x31d26fbc5bb13f1 0x126a758c399085a 0x1b0437d4eef96a6 0x177462d8a9a8df7)) (q (w 0x203c3b187cd0bde 0xdec25b4ef38ece 0x2b5c21a87c2896f 0xb7a77ec2d50762) (w 0x2b44a14f498372 0x250e7da84590cce 0x2440ec828f00dd 0x23cc2d388e680df))) (q (q (w 0x23fc2d188e69ed3 0x1034562856e8b47 0x3e9613e82689f13 0x2a697c0971a5d) (w 0x37746004d5d9aba 0x4332600c5d30016 0x260c86580ad06f6 0x2b641ff8d3d1802)) (q (w 0x17c6ae85330a62 0x27e44f583bb08b6 0x5a640884b702d2 0x12f427e85d31305) (w 0x5a60b485aa9023 0x5a24c1cab9082d 0x3a1c41b416986f6 0x300675c85e89573)))) (q (q (q (w 0x3a1e20b84110ad1 0x2f52811c4b313e5 0x11e44f98ad90966 0x348425b89f902d2) (w 0x2f520b4c9f50b56 0x12de4f98ad9096a 0x35520b4c37b02d1 0x2ff420b4d558d82)) (q (w 0xf0401585ea97fb 0x884318504d98da 0x41961ff8ad8a0c3 0x27f618c81e513f9) (w 0x15a2837d06513f1 0x17042d5906f18f2 0x2ad263cc9f513f2 0x27e463c847919b6))) (q (q (w 0x27e463c90230b56 0x10347184c798b56 0x31e663c89f499b7 0x199a718c2890ed9) (w 0x430c5de842d1aca 0x2b62811c9eb1c22 0x31e4690506f8802 0x174c8118c7c98f3)) (q (w 0x2fd41c888d4a047 0x40e444450718cce 0x2e2455a8bfc9113 0x2ad64fc84bd0a66) (w 0x41c64f5842d20e1 0x173c16a84fd0b49 0x14ac2878b8920e2 0x357216ac9f915b2))))) (q (q (q (q (w 0x16964f58bbd0806 0xbcc35482991e15 0x103c6ae4f0b8d82 0x7d26aec98713d6) (w 0x17a41f58a570042 0xec479850718c0a 0x37dc63c4f318736 0x16042c18f309bef)) (q (w 0x27e463c85ab1bee 0x2b646bd839a8b57 0x27e42de85aa9af7 0x86c19e45ab98f2) (w 0x1afc35b82dd025a 0xecc3048d7f07d6 0x16ac4fa421b82d2 0x27ac2158bbc8b57))) (q (q (w 0x16ac69049f59dfa 0x10d44f58ad68b57 0x35446074c798856 0x37de51f8bbb1a43) (w 0xe6c21584350c59 0x10d44a14efd89ca 0x6d474549438856 0x2c0ae8e0e9e63)) (q (w 0x140427e8569080e 0x174c2d581691c02 0x16aa83cc9f915b2 0xca45fa50cd8326) (w 0x43ae0b488ad109a 0x6b449090db14d9 0x230448b89f90b56 0x10b48758ab317ea)))) (q (q (q (w 0x76c866856f06f2 0x143c83c83c10bd6 0x16ac0d788d50a6a 0x29b64fc8ad90ba6) (w 0x15ba5fac169115d 0x29b43dc9079a19a 0x436e0c7856a94db 0x204640890cd1c1d)) (q (w 0x23540d681e51cf1 0x244c4fc85ab035e 0x16ac0d78bf51566 0x27e429a881113f2) (w 0x63c543856a9023 0x2044085810f09fe 0x20464fc8ad90b56 0x2a1e14484691585))) (q (q (w 0x2b72408ca6d1021 0x204640884bd219a 0x1ca536c98d1165 0x20442d1405780ae) (w 0x20460f289ba80e7 0x16ac0c98e5915b1 0x16ec2d1807313f2 0x3b842d5407393f2)) (q (w 0x27e40d48da69587 0x2b0c46a85ab02d2 0x196c3478ee895bb 0x17ec2fc86ab14ea) (w 0x1da43b6880f0fe6 0xa244a784690ece 0x248448c884711ce 0x16ac0d686c1123e)))))) (q (q (q (q (q (w 0x17044fc45f993f2 0x1ce4fc8ae900e6 0x29d62d58bc90a0d 0x105a039c0730b45) (w 0x16aa5e4c3990972 0x1cc46b8ae91036 0x1f041dc481b93f2 0x15b46d3813302c2)) (q (w 0x6bc25c84e311aa 0x170440d81a30352 0x27e457485ab02d2 0x36121dcc07311ae) (w 0x2ba42e0881b0732 0x1f064fc807311ae 0x238c44f8a6d10dd 0x5846d388f30b4e))) (q (q (w 0x6bc2b688d50266 0x170429f84d90346 0x235c2d5816913f2 0xee43e08ac90736) (w 0x27e403988d715d2 0x5866a6859480e7 0x7944fe80dd1de5 0xc644a789eb1226)) (q (w 0x211c1448169115e 0xee64fc85ab035a 0x35442158bd502c1 0x27e46da85bb0772) (w 0x58603989f5123e 0x5841dcc1af11a9 0x58649185ab13f2 0x14ac2d581992185)))) (q (q (q (w 0x204448747c193f2 0xb542e0481b9156 0x1f0477b42d593f2 0x253c3b3880f0d5a) (w 0x1b0442382d5123e 0x369c0d6850f00e6 0x14d42d581af11aa 0x5a44fc81610b82)) (q (w 0x7a42ed41619246 0x17143b1846d0f9a 0x247c489894f1dee 0x24844578919108e) (w 0x10f44fa886518fa 0x369c0d685d309da 0x16ac0d481af11aa 0x2baa0f4c16913f2))) (q (q (w 0xb562d580730f72 0x20544a3894f108d 0x244c16a891f1536 0x1704287852b2046) (w 0x6bc46a8da703d2 0x5a44fc81a9035a 0x248c0b080730b56 0x7a60858d4482c3)) (q (w 0x261c00582d58b56 0x11b62d580731a5e 0x27e4236906f15d5 0x16aa236c5ab00e6) (w 0xe6c26d87c1987a 0x27e42e0807318f2 0x170469087c08f9b 0x1f346ae85d113f2))))) (q (q (q (q (w 0x11b6039816108da 0x1cc8378aeb0b55 0x5860b0846d13f2 0x27e4236cae90b81) (w 0x64422b47cd82c2 0x16ac2b4856f09fa 0x1cc4fc9065158e 0x279c039c7cd02c2)) (q (w 0x27e42e08ae902c3 0x13645f081608323 0x27e42d581a90a9a 0x584574819100e6) (w 0x43342b6407393f2 0x16ac1db8c2082c3 0x22ca0c8c9f90a62 0x27241ce80811c06))) (q (q (w 0x2bfc1bc81970a16 0x6b455c88d702d2 0x64452389f90b56 0x2b742d581a91602) (w 0x235c2988ac311aa 0x3cb2298c9f900e6 0x1cc2d585310762 0x2bb2298ce3d11e6)) (q (w 0x2044e447cd832e 0x5a442388af11ce 0x244c4fc85ab035a 0x23542d581a91b4e) (w 0x27e40c881691586 0x2a1c48f481580e6 0x20547b448d791ce 0xfac10b803c902b)))) (q (q (q (w 0x169c43742178cd2 0x169c471487190e2 0x6542d548e391de 0x1cc40a83b113f2) (w 0x1cc79785aa832b 0x3b447949c9902a 0x6bc46a82991622 0x1baa4fac9f90b56)) (q (w 0x1bae489891f0512 0x1cc2d581991c6d 0x66475d4073902a 0x211c37588f293fb) (w 0x6a40d788d5035a 0x27f403989f90b56 0x65440a85311392 0x3d6c7b440738b56))) (q (q (w 0x168c2d58193032e 0x14c670a8924832b 0x5a445085a7113d 0x214c2d388548dd7) (w 0x1aec4e28686902b 0x1162343c695096a 0x1a1c2ca8cd9143e 0xb542d581a302d2)) (q (w 0x6544c385a50b9e 0x16964fc85bb00e6 0x2a343c3790b55 0x1a1c2d288559a5e) (w 0xb540ca85ab130e 0x321a16ac9f90b76 0x22862d585a5877a 0xb5671e82d511e5)))))))))) (q (q (q (q (q (q (w 0x38f416a8b8911e5 0x35ea16ac07313f2 0x27264fc85810b06 0x158c34489f5115d) (w 0x86c4988ab10b9e 0x5a45748d410332 0x27f40d788d5035a 0x6a443285810b06)) (q (w 0x1cc4fc85bb0b56 0x86e0ca82d51392 0xb5410d81930eb5 0x86e03985ab032a) (w 0x168c65987cd15d1 0xb564fc85ab0b76 0x227c4188e511155 0x1cc16a8f688eb7))) (q (q (w 0x180c65642d58436 0x3b455088b28f9b 0x169e37588f30b4e 0x21c440a88e306f2) (w 0x68c03982d51712 0x16ac0d788d50352 0x2baa16ac21b13f2 0xb542cd87c11aa2)) (q (w 0x16ec10d80730b56 0x1bae71e88f313f2 0x18bc331821919ad 0xf7479649c98cce) (w 0x16ec10d8cb315d2 0xb544fc86eb0b56 0x2e244f346eb80e6 0x27d64fc80730dd6)))) (q (q (q (w 0x180c2f3820d1da5 0x1a9463a49fd9e76 0x170429e8b8905aa 0x86c4fc80730dd6) (w 0x86e799807393ea 0x2efa16acfbf0b55 0x1bae2998be7096a 0x180c34d833d0d7d)) (q (w 0x168a4facba5172e 0x287e03989f9146e 0x28de1448ef70ed9 0x1b046d38a1f108e) (w 0x168c243845f02d2 0x287e08f807313f2 0x27e40398479096d 0x117c3608a36896f))) (q (q (w 0x5a408f8da700e6 0x20fc2f78f0a946f 0x203c51b8831108a 0x1bec3b187670e82) (w 0x16ac0d18687123e 0x27e42d18487090a 0x47c6d385cf00e6 0x3740d788d502d2)) (q (w 0x16ac4f98e05096a 0x168c25b89f900e6 0x369c2f78e308df7 0x218c42d882b10be) (w 0x5a43608e050206 0x121c242845f0b56 0xee425b807313f2 0x168c4fc85ab0df6))))) (q (q (q (q (w 0x174c63e8a1e8df7 0x27e42d184850df6 0x6a443246fb80e6 0x1bec4fc85ab143f) (w 0x1bee4f38ac311aa 0x5a425b85d31c31 0x27e429985a31142 0x13743e044b78df6)) (q (w 0x121423f84b715ee 0x1bec4fc853313e6 0x38f447980730b46 0x12f45748bfc896f) (w 0x12dc03989f91ebe 0x2b642598a748df7 0x12442458afd15d2 0x12dc03989f9123e))) (q (q (w 0x22861ec85048f83 0x1b8414e836501a9 0x196c31d86390ef2 0x1db43f985fb0d46) (w 0xa2429087650ed2 0x211c2fc894f0a52 0x6a40d6887f10ca 0x16ac4fc86c10346)) (q (w 0x2464326807308be 0x5a445783191242 0x38bc49186fb0f82 0x27a44fc40d58b56) (w 0x113c86d452180e6 0x2b6425985070a0a 0x11fc23c85ab0736 0x1486290807313f2)))) (q (q (q (w 0x2d4a06ac0d5096e 0x27e40398ae91ebe 0x126c4fa839a8a53 0x141c0c7856b19b2) (w 0x14840398169177e 0x14a40d68ac305aa 0x63e4fc85ab0a66 0x12cc1cd842920f1)) (q (w 0x174c0398b53031e 0x35425b8529156a 0x2a820c7cf6901ab 0x230c490887f01da) (w 0x16ac0d188af10ca 0x3560b480d511e6 0x58216acae91791 0x12dc2de89f30972))) (q (q (w 0x27e20b0c07313f2 0xee40c7816101aa 0x16ac1bc89f90b56 0x3562d589f90352) (w 0x58643885a711c5 0x6448668e590735 0x63e25980d513f2 0x19dc57e88d70b8d)) (q (w 0x1fec24f84b30f96 0x4e43b1856d0dbe 0xe1c07080eb0266 0xd841528d55131a) (w 0x211c43f88c31242 0x68c0d68923115e 0x1cc2d589f90d82 0x86c2d180d50c32)))))) (q (q (q (q (q (w 0x5a46d381951ed2 0x21942d589f90772 0x12f42998a7481c3 0x168c10d8f6913f2) (w 0x12cc4ad40eb81c2 0x14cc5a98a75031e 0x58209cc9f900e6 0x4e456188d50346)) (q (w 0x4e440a89f90b56 0x86c2d180e101d6 0x3812070c5ab06f2 0x1cc2d589f9032e) (w 0x12e45e940eb81c2 0x38f42058c111762 0x11e406a80eb11e6 0x27e4070847f090a))) (q (q (w 0x8dc52f40eb80e6 0x174468186350c5a 0x65c28583bb089e 0x16fc24280d50b56) (w 0x3ac07089f900e6 0x2a4a09cce3d11e6 0x371c0058099077e 0x30a42e88ae9143a)) (q (w 0x16ac07581390816 0x11fc242847901aa 0x1a1c03989f901c2 0x1ce2d589f90352) (w 0x22a206ac4330c59 0x1e145a640e19992 0x3ae45b88b3117a 0x247a09ccab31139)))) (q (q (q (w 0x2d3447f41618d8a 0x23fa0b4c91911ce 0x10ac209418f9fee 0x26bc07089228323) (w 0x29141c1876312ae 0x332446040e180e6 0x9ec03980e11136 0x1fc41640e19b4e)) (q (w 0x21ac09b80ea832b 0x20ea075c883116e 0x1cc5ac896900fe 0x221c3fa88908437) (w 0x86c87243b99116 0x5142ae421b80e6 0x1fc423441380e6 0x1eac209449b8892))) (q (q (w 0x141406e849f1282 0xf74576889911fe 0x15cc57e8b3d1b6a 0xdc85944b78b16) (w 0x14a658185b68a43 0x242a2b5c0730342 0x258a294c0730a52 0x23c50745a380e6)) (q (w 0x2244454890d0b4f 0x3d1c4ef45ab80e6 0x2c722fcc07307e2 0x127c5e845fb80e6) (w 0x28fc2ca468796fe 0x1a8e63585cd086a 0x42f41f88a4513bd 0x246447f88d5031e))))) (q (q (q (w 0x1cc1a088e70ae6 0x335a360c1af0346 0x2b5c31886670c1e 0x6b45c7842b1976) (w 0x2dfc26d85950b7a 0x1bee1ba8e8b0d46 0x17e2360c6c10346 0x15cc48c8a450456)) (q (w 0x1d960e190de8bf3 0x1ecc38885f911aa 0x246447f818f169a 0x17e6360857311ce) (w 0x1aec0ec832d06f9 0x183c33c824f0722 0x2b5c31686310cce 0x16f45c7842b1976))) (q (q (w 0x1a8c5bf84db0b2a 0x1b041a08e8b0bf2 0x75466a8bee8bf3 0x190c1be8297060a) (w 0x2dd47648c4514a2 0x104c24f8ad30a0a 0x5145ec87091456 0x239c47f8899108e)) (w 0x162c62183410ae6 0x1b0425b8db50372 0x12de2fc81bb0bf2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(8,1188999232510689289),(14,127242025229758921382625287),(20,127008760782983),(27,1008923428546789520),(42,126033247002113479417102347),(43,774704908217745549),(49,614087779472288341232139903070),(55,596749970715936040035852312712),(57,95),(58,130302598029450),(78,113260302041231),(79,963870386419859607),(82,1085496716705276043),(106,1058470171273437386),(112,5030616993865765752675767125417998),(117,38884340952089902412651269946035716154),(126,118477903405421912725274630),(127,824242854582894726),(140,12618009843415447429145),(141,12618090910408166268998),(145,8782516118010110126727959729545230),(156,9150449851754151936057),(163,1824007880823758854),(165,17530531315172179787726854),(166,222853085496267777941774155791),(167,8966135556498762973388),(171,102814874558598),(176,16107184249),(177,34759827421229969580310534),(180,12766200861180407021594),(181,981886983952621703),(190,121508719665298),(199,119857236893723),(200,1053963823470985419),(202,5756032712776511356943),(213,963876435344416913),(227,67707778863162673264296087),(230,911232676960712175905661231149),(232,222104838832168),(240,13208413748962376736809),(243,3800263490556664102922),(244,1094493471136538771),(257,12765561280205473407007),(264,1288112512864739359),(267,4888635183947949998675866315522182),(269,539804123670973337397513936918),(279,13355924648406880313355),(341,69521130762133120092340312),(343,34456525915544701768908806),(362,73450877631245545411035336),(363,9187577560622870315190),(367,7674777888648294695046),(398,1396182408629731369),(400,11806492703664504217625),(415,11585257898659702857778),(421,1414189110893436978),(435,2250764014361208225820),(457,120410617757789),(470,12027736552154121953286),(476,579421832443497163427190292510),(500,68010121106633110146613403),(521,12765561280206010277919),(523,8634067138824709456076),(540,16108069005),(553,544759813907237043329574289551),(566,1013430327178821832),(568,108202808927172076109348907),(569,936862535571259531),(577,116562259992721),(582,123709286916241),(585,1094498969366208720),(586,132505379938449),(589,100950619023497115178975263),(592,981871040697942032),(603,4929222288796523262418634592075835),(632,316941969976585272188394233887),(644,968389381894357081),(656,8265136760400322871440),(659,596756619844855431290793672838),(660,1585390227022381136),(664,73450766923757856256327884),(668,74961887142613322904117342),(671,123709622419609),(674,132502963167313),(679,986407080079843475),(681,1085493967993495686),(682,38689205319406831834226713),(693,106393736983591048178270288),(701,1837521980522823709),(702,510087517066062512724203790358),(712,123160135155868),(713,3023201),(716,38689205305894379926560790),(717,9187568539678377894089),(718,4169401060405050335254),(719,38689205310393581507395606),(720,34760011924705551143452694),(721,3506304),(722,972895730904850567),(723,38689426680329117131735071),(724,3247018808627060531226),(725,579425458335512291777595433008),(728,508960090381549647),(753,8523418197380820164758),(763,34456489031063754745643026),(765,70375254491224),(768,891425031574052344718489354278),(776,1085495617529675945),(777,8855486620551492485288),(782,1080950231963402264),(802,1058458625931436205),(809,316949224232501754411876884536),(810,12322934001327489499150),(812,927847083938529329),(830,9187573052623585460403),(835,313095671084377735647181530053048785133597),(840,1085487920612253835),(841,112443752355270242096021554),(849,73450914551756390441533596),(850,9187491979034602627275),(851,972895730301067417),(865,28992077918),(872,213856219643910),(873,8486466158039661658246),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,3449143),(882,3837386676579871416342),(883,3514655),(884,3547451),(885,616567590700005037278085365960),(886,5821333838919515698717910599196686),(888,218256548134952),(889,3350797),(890,3481873),(891,3514641),(892,3547409),(893,330794508407448603754087603382808409792668),(894,3449113),(895,3514649),(896,3547417),(897,1121529912375025817),(898,3547421),(899,3383583),(903,1121530462063755417),(904,3547423),(905,66497856824778177679360139),(906,3187043),(907,3187015),(908,252559415051268887885484711942),(909,3186987),(910,990912328437547147),(911,3252597),(914,218258695880776),(917,4722659249833994698766),(918,35063091961341453757923366),(920,20335034462),(922,3547439),(924,91282533294887394091450382),(925,7626502960197297506168624367894600),(927,3318087),(928,3383607),(929,5050894460773731803735194545209366),(930,2029367051181713702926),(933,3547447),(936,9150593972441799458873),(937,4722789854223926706202),(939,1612345298024710199),(941,911196412064095052748571549750),(943,3350845),(944,1288077325875011610),(946,10552551039937742618780),(949,2892097),(950,38689795660247138023440432),(951,3318091),(952,3099395317538511470598),(953,222656742391880),(954,4722762847470307696671),(955,1544791853705740358),(956,224306009833544),(957,1013428677374484683),(959,571996610502389208820623958154),(961,3187019),(964,1950088878576943126),(967,22482518110),(968,3514703),(970,1085484072322023622),(972,3187027),(974,2892119),(976,3449175),(978,3514711),(980,3383643),(981,2842911),(984,3514715),(986,3431499767861029175324),(988,74962293200719307437859016),(990,4442347877523953975022446956961814),(993,74962293200719307437867208),(995,837771247530205330),(998,75264524642109967430238414),(1000,2941263),(1001,11585073225236054728730),(1005,33853797224871843798024232),(1008,3416427),(1010,32342381650910976496230442),(1015,11806492703664504242205),(1017,3481969),(1018,4722848418613416312911),(1022,1094495670428459155),(1023,3449203),(1025,7416487435122425118868),(1026,9003105606939157643476),(1029,1085489020191482032),(1031,3449209),(1032,11437526317884045189170),(1035,1441218405574565905),(1036,8486488679886492393677),(1037,767595368392434643754484768818),(1038,38690090848697360352673840),(1039,132502963200105),(1040,27918336094),(1041,28186771550),(1042,28455207006),(1043,1950089428668399638),(1044,10551947485560401289245),(1066,8670906577176107303046),(1083,8486340030308973068315),(1092,7896026205551489114135),(1104,972895731106586825),(1114,9150593984536695742522),(1140,8043744286519219970071),(1141,846824135148410040490903928854),(1142,8855401009271242760281),(1144,1117015867252736089),(1170,1094495120471548102),(1171,1008885488952279089),(1172,105562780868657),(1173,12322934001327489499206),(1174,14832836817),(1175,113813010628689),(1176,113813011112078),(1177,1612398074985767010),(1178,1360113478563782673),(1179,2629919),(1180,3247018808625449869326),(1181,3088695),(1182,1292603466162077744),(1183,7140022271288023457899419850752092),(1184,1288079525166702614),(1185,596758131481853395080718827654),(1186,1058459725644046478),(1187,3547457),(1188,2941215),(1189,316941062212147251711515475982),(1190,3088705),(1192,8264979067335235330075),(1193,1094503917638443206),(1194,119311441690777),(1195,3383599),(1196,12986944725439260139551),(1198,8486484160886587252763),(1199,2892063),(1200,70374046031894),(1201,28723642462),(1202,23287824478),(1203,576512431430516758),(1204,576512431430483982),(1205,27717009502),(1206,4722911475605470642232),(1207,1058466873409683663),(1208,38689205292379182997913622),(1209,1121530462130856089),(1210,576514084926324816),(1211,3383611),(1212,8855148803293056737310),(1213,3099395317540793450536),(1214,4722911482202540408888),(1215,3481959),(1216,38689869460746878073749542),(1217,8634067138824709456011),(1218,1094495670428688586),(1219,972895730972352647),(1220,119311240405195),(1221,977397681265098894),(1223,954876934080757899),(1224,4722776353870404902929),(1225,4021867631414115401768),(1226,13614057440757258764296),(1227,1360143716006101034),(1228,9039999100585275711690),(1229,71635164175162867347488782),(1230,175929444278328),(1231,2482463),(1232,113813010046991),(1233,8855139778499468304443),(1234,114363101986887),(1235,792347517355773034457530327096),(1236,12987016787982040104977),(1237,1040450275608043655),(1238,1288079525166702606),(1239,1360145915297792014),(1240,708163969013848120577982390350),(1241,911162559004888571988586995760),(1242,1020099166546597750554042572848),(1243,1094477525801844870),(1244,1013423728900579470),(1245,11437526296992653131814),(1246,136355885252793),(1247,118211527385238),(1248,8670956116774760267930),(1249,3468204081731334258702),(1250,837771247731761298),(1251,2629947),(1252,72846488553454369890631824),(1253,3468204079532310970382),(1254,1040449725315334286),(1255,1121523864993988761),(1256,3514721),(1257,3481935),(1258,2744623),(1259,886437913989574825051809439842),(1260,330794342172799683370721218246018749218966),(1261,120407060603014),(1262,2892123),(1264,3416379),(1265,2580767),(1266,16107184193),(1268,1013431426891784399),(1269,1040449725382910154),(1270,990912329109119178),(1271,3481903),(1272,1396217593001721878),(1273,123709286916303),(1275,4722848419710847377458),(1277,2629943),(1278,9187564044875917443254),(1279,777500098112323837167787278395),(1280,1292563332980850710),(1281,1292563883072208918),(1282,2810143),(1283,28413003779752411055472662),(1284,1292563883072307222),(1285,576522881019158584),(1286,576512433712496688),(1287,4722830405312002261006),(1288,188569465700366),(1289,9150593984536427307062),(1290,213310893555784),(1291,990912324880752787),(1292,576514084926357584),(1293,194067023839246),(1295,15100796952),(1296,98416693690502),(1297,1094504467595583658),(1298,4722659249833994665998),(1299,3383631),(1300,2892111),(1301,3416411),(1302,27506309415048039130251290),(1303,34760011924706101771681818),(1304,136904835915888),(1305,136904834941030),(1306,968388282987126926),(1308,2744607),(1309,2951834874649078087697),(1310,136355549806721),(1311,133605831188693),(1312,995365892903387216),(1313,990912328639307915),(1314,85766269542459),(1316,13208413754460270542886),(1317,8633787858466026315806),(1318,8634085096041432768608),(1319,8265123215508995563547),(1320,72846340956976084891861126),(1321,1085495067505434797),(1322,972895731307430035),(1323,132505111175335),(1324,9150670557278186635437),(1325,132505715417264),(1326,72543814295617704243101838),(1327,131957301846188),(1328,1040445877024571527),(1329,1441222253865271313),(1330,864792845160382608),(1331,927847086958313487),(1332,1035947773277192231),(1333,113812742193233),(1335,17833685210871661313736710),(1336,1918659564040838266886),(1337,3947837442596651810822),(1339,3416435),(1340,1360145915297710094),(1341,8264825958692135837751),(1342,1630414672786972770),(1343,936862532081139847),(1344,1116976274834137143),(1345,38688024574646132289126426),(1346,1117021362931564587),(1348,8080448617439472869519),(1349,132505379938511),(1350,85222285721734),(1351,11585073224686030372890),(1352,129207784136843),(1353,1058466322848465038),(1354,129207784038539),(1355,11806492734451232464944),(1356,13577348635934461796369),(1358,7084261359569871495198),(1359,986406529451647123),(1361,3481963),(1362,1103514963975757970),(1363,8486466157489234174016),(1364,1117026313418776754),(1365,1396172513092231218),(1366,1085491220020134095),(1367,1058466323049865370),(1368,131951059542065),(1371,7969961830324536705174),(1373,8302003220902328230038),(1374,1094495120404332698),(1375,3449191),(1376,1040449725315760270),(1378,114363102093451),(1379,1013431426891849928),(1380,8929282601297611768013),(1381,995413729243398294),(1382,995413729243439254),(1383,968388282987135177),(1384,9187491979033998622920),(1385,118211594494102),(1386,120410617782426),(1387,9150670557827942711496),(1388,123709622509772),(1389,968389382498336903),(1391,8892393616749014556841),(1392,136904298930380),(1393,864793390217691179),(1394,8154433776310325674119),(1395,1121529363693240532),(1396,123709890977992),(1399,8634112159971199967296),(1400,8670987649120252543115),(1401,136903694032953),(1402,7084382990303103352984),(1403,9187577558973267247304),(1404,233649442471950),(1405,1085491219147604166),(1406,132506252378321),(1409,15033958529),(1410,1094495120471548054),(1411,968386083359498375),(1412,133605831123122),(1413,1094498968963555482),(1414,1058466322915647686),(1415,136905573990569),(1417,819734300642762767),(1418,8154384215269987958920),(1419,1585333595798102089),(1420,1288077324264357913),(1421,11437373169657520209951),(1422,576514084926357592),(1423,4722789871818260496410),(1424,2914918868503522131982),(1425,27506161805062804009533446),(1426,127007620407462),(1427,1099011915513651410),(1428,1292566082363932698),(1429,1121520016703504534),(1430,28411823044005510452002830),(1431,130307833176236),(1432,1085497268072095913),(1433,109413823348873),(1434,1121528813870252208),(1435,38689205292383034577305622),(1436,931027632500442595834974445593),(1437,104576031414278396255133725),(1438,1085496168627806416),(1439,10551960980964509982742),(1440,1040449725517127830),(1441,7674777888648898789520),(1442,32039412254177976394006534),(1443,4722789864667407892497),(1444,1085497818096238760),(1445,34759975017706601956188174),(1447,71637378225854510466957447),(1448,1085494518957400233),(1449,136905439715529),(1450,995365892903387224),(1451,616567590663134072626495529160),(1452,4722789871266356781078),(1453,7084382990303170461847),(1454,123709823844433),(1455,73148683042801838890008711),(1456,9187577559523492823249),(1457,1288077325875011598),(1458,102266125508755),(1459,6863008549520195027115),(1460,4722789853673566847002),(1461,1058459725509836934),(1462,4722789854223926640666),(1463,4722789852024635015190),(1464,38690090763120168722120729),(1465,8301746486032659988614),(1466,118761685926023),(1467,114363102478471),(1468,968389382498762887),(1469,9187577560621595115701),(1470,1085491219147604103),(1471,8486475169637500305608),(1472,1585329197751697487),(1473,8486466158589753508040),(1474,13577312604388260962369),(1475,75264635363109005894017224),(1476,1121520017039089872),(1477,12802616901239355179088),(1478,284757342233196325944452268058),(1479,130307229155533),(1480,4317051569790144544820),(1481,13208413754460270772294),(1482,129207784259659),(1483,1121523315976634537),(1484,9187577560622870356153),(1485,1121523315976364201),(1486,1121529913046130869),(1487,73450914556265487358607560),(1488,8560329705974331457736),(1489,1040455772629557383),(1490,1121530463808970968),(1491,936862535235461255),(1492,11585037213481465954335),(1493,972895731106103367),(1494,977351494393905244),(1495,8671005660219488985293),(1496,71032878418060948539039944),(1497,1080992019110232231),(1498,1121529911972389045),(1499,1121528814205788361),(1500,1058466873409683661),(1501,1117026313418997970),(1502,70730683825120790760251596),(1503,75264118786712700272099528),(1504,8486466158036507517062),(1505,1121530461929537689),(1506,986403780672577675),(1507,136905573990593),(1508,8966171583096624423118),(1509,837769598262943890),(1510,69521536631065378811396296),(1511,8707921672962785788108),(1513,8670983144970466771151),(1514,1040450275608510671),(1515,1121528814205984976),(1516,1288072926217846801),(1517,1441214007528054809),(1518,8634058125577939419334),(1519,1085496168627699916),(1521,1842020078430904330),(1522,15090724729618677481482),(1523,9187573055923462799573),(1524,576512433712463920),(1525,316944992291134308760793899037),(1526,119861331779735),(1528,4206335084793312657414),(1529,4464621029226359300152),(1531,127558852591655),(1532,299601136654793800023653040134),(1533,9187564044875917402320),(1535,9187573047126564462797),(1536,8560329700476840362167),(1537,1040449725516931207),(1538,9187573055923462873301),(1539,2170475350252355925755882562535503),(1540,576512433712496696),(1541,492728548786953075409384194062),(1542,69521130771167260804972683),(1543,1080993118353596618),(1544,8966198612941531087050),(1545,1080993118353457354),(1546,118761684787223),(1547,284758853980834210783664201807),(1548,91819019985034),(1549,1666466567536140370),(1550,1117026313418735794),(1551,1040450275608494287),(1553,968358042658816138),(1554,30830486416546749686562822),(1555,120960977616923),(1556,8855495625552529318092),(1557,118211594018951),(1558,14462706768234112671750),(1559,1062978719844114637),(1560,972895731106177177),(1561,12766097270135124099163),(1562,4132561606655254822952),(1563,68625776815219043325679982822327705674),(1564,8929206035155875692742),(1565,1085494518957662409),(1566,118761685926047),(1567,1121523315976626377),(1568,4722875442960161013839),(1569,8966203116541158547657),(1571,132506990485680),(1572,9150679564477508780242),(1573,103375480398456633684475911),(1574,1094504467595583690),(1575,12322848430735546228806),(1576,127558852821063),(1577,4722875442960160981071),(1578,1085496717980950733),(1579,55497418992198156086805039802011418694),(1580,1585329197751664719),(1581,118207567044679),(1582,36271648864101102147436584),(1583,8523368657785053659340),(1584,11843386209406458495064),(1585,8892371093253520957623),(1586,8966104026352293486731),(1587,127008761258150),(1588,136355885252797),(1589,73450951463264434129682638),(1590,1040450275608019079),(1591,8929206034605582499975),(1592,1855553419583356976),(1593,118207768879242),(1594,8929215044004330766538),(1595,235301998436383),(1597,7342514559495806952394095774220328),(1598,74962330121229603585056975),(1599,1085496168560730313),(1600,1666466566462398514),(1601,120960977158219),(1602,121510733349021),(1604,181974812164168),(1605,972895730502123655),(1606,13651113095329265180691),(1607,1044962122311057576),(1608,1121530462130610327),(1609,1121523315238314134),(1610,9187568552323835429075),(1611,9187573052624995147992),(1612,1058466323184050376),(1613,1085496718383489169),(1614,12618090908207934595091),(1615,1085496717980852429),(1616,1121528814004502732),(1617,9187568552322828763340),(1618,136903762043084),(1619,8670987640872774353051),(1620,1121523315976560841),(1621,1040450275608289415),(1622,8560329705974532849870),(1623,136903761952921),(1624,316941969755201819254670442521),(1625,1121529363693281496),(1626,9187568552323835470040),(1627,1121529364297220297),(1628,69521389061617488005529800),(1629,8892389116998885998797),(1630,9187568538578664751284),(1631,101716906614956),(1632,1121523865061171353),(1633,1094495670428213395),(1634,1121528813870399704),(1635,828762947891413043),(1636,544987236320862256),(1637,7084382990303170453656),(1638,4722888963654916227154),(1639,1612416766616059942),(1640,108208048433055081739894822),(1641,1121529912375042229),(1642,1121523865061089449),(1643,864788446711185552),(1644,1121520016703463627),(1645,8929210537655454359691),(1646,9187523510829668040886),(1647,1094498968963309715),(1648,1085496168560664777),(1649,12416606363),(1650,1099011913835552923),(1651,10551960978765486702617),(1652,130306826453197),(1653,986403230916870298),(1654,1121529911972421813),(1655,1085497268139303115),(1656,1062978718233084003),(1657,9187573052624927908041),(1658,195166803951656),(1659,1085497818096500936),(1660,1044962122311327951),(1661,8486479672687237652682),(1662,1058466323519676623),(1663,8929237562002467578061),(1664,1058462474557808840),(1665,1058470170803519626),(1666,1121515068766748853),(1667,1058459725174284427),(1668,134704336044232),(1669,113809252556943),(1670,32039633624114613744893962),(1671,1103511116020621519),(1672,8929215044004330725581),(1673,569517707961641409315949715604),(1674,986399382491603098),(1675,6937391252185562137352696987500616),(1676,837756402579759239),(1677,114363102224523),(1678,1058470171206344843),(1679,1040445877025063113),(1681,316946805790553202345128714269),(1682,109415461452963107158966287),(1683,100066833784975),(1684,121510599155912),(1685,127006881923177),(1686,1099011914909573335),(1688,1094493471136735379),(1689,1121529913046376658),(1690,1121529913046393045),(1691,1094495119531794579),(1692,1085496168627699915),(1693,9187564043225576104141),(1694,1058460275534569670),(1695,9187564044874373759177),(1696,9187564044874642219212),(1697,1085485721589465289),(1699,9187573055923731357912),(1700,1121529913046425813),(1701,1121528812326559913),(1703,10551947485560669921311),(1704,121510196502728),(1705,1121528812594897041),(1707,1044962120432017543),(1708,1044962121035997319),(1709,1089990971155439762),(1711,1044962120431968425),(1712,9150666051479267909830),(1713,1121523315305160857),(1714,100067437764751),(1715,130306356682952),(1716,1121530463137489065),(1717,316946806048821131826755665968),(1718,38689795660256485818695697),(1719,936862535436583047),(1720,12618090910408166268950),(1721,14314966166513962549273),(1722,111225898316026437949849648),(1723,120406858768467),(1724,9187568543526937108682),(1726,134705007132872),(1727,136904768684225),(1728,28411823044005510452027406),(1729,8892375600151817486536),(1731,70730278001255868154872008),(1732,1121520016837714127),(1733,1121528812863561921),(1734,1121528813870317761),(1735,1121523865061171369),(1736,134706416525492),(1737,9187568547375093317812),(1738,1612413468148555814),(1739,104575551798932480008347677),(1740,74962367014719950362837190),(1741,116008611299462),(1742,116009685147786),(1743,972895730904776839),(1744,32038674276311596202786826),(1745,1013428126947156118),(1746,3579091724402713559069),(1747,1116992773347090489),(1748,11806492703664504176669),(1749,1094503917571096746),(1750,968387729405624455),(1751,1842004685268148230),(1752,213309618290737),(1753,1824007878944710662),(1754,123709890822301),(1755,1013428677374443677),(1756,222105711312945),(1757,133605831155925),(1758,1094503917571219669),(1759,981904030141407378),(1760,1058460825156141226),(1761,12654903332112488210463),(1762,32039412254177976394047494),(1763,120960977551507),(1764,9187564045425740357849),(1765,70730204160228680669446282),(1766,130307833077932),(1767,73450914551754191149842636),(1768,1121529913046163637),(1769,1288079523287638030),(1770,1040448076048335047),(1771,67707852753721205614714937),(1772,62871780481821228651331718),(1773,968388282986668167),(1774,118209782145162),(1775,1896072624640639014),(1776,8080651300866537078923),(1777,13651113095330338922551),(1778,1085481323207401670),(1779,1121523865061097589),(1780,972895730300936330),(1781,1040450275608436886),(1782,83022926962826),(1783,98416425255046),(1784,986402131404865678),(1785,1094498968695120058),(1786,8966135548799832473746),(1787,74962367014719950027464904),(1788,1094498968963571890),(1789,1094498968963571893),(1790,18438037404183536125165574),(1791,73450582456316567458594962),(1792,1040455772025569414),(1794,8966131047950527881366),(1795,8892339564757392293904),(1796,8265082711149896015921),(1797,1630427866859126826),(1798,1040450824827379878),(1800,1040455773166624934),(1801,1612398074918617126),(1802,1040449725651321031),(1803,127007620407335),(1804,8523413693780991590534),(1805,1080966174814453809),(1806,111829918476942290041921591),(1807,2974055),(1808,1878064824006098994),(1809,164380478373928),(1810,133605830647955),(1811,576512432571498534),(1812,11437499272096421175334),(1813,977399330801049742),(1814,1044962121573064870),(1817,1089992620221554834),(1818,1035951071812124711),(1819,1085496166949920910),(1820,1121528813870399654),(1821,1040445877024710791),(1823,9187564043773251289260),(1824,1049465171377447046),(1825,1035947225669755014),(1826,1094498968694874259),(1827,1121528814205796553),(1828,129207784546474),(1829,113260302041103),(1830,4722789851473268383758),(1831,12322888959833724805134),(1833,576512432168812558),(1834,130304208887976),(1835,12617969311018801094687),(1837,7600896314770914394139),(1838,8855274911783164182555),(1839,8264843959344266731547),(1840,2596381181641910317555278623744014),(1841,1085496717980573866),(1842,1288116360685477914),(1843,1085496168627437740),(1844,1094503917571063974),(1845,12885827633),(1846,3209985700644520189966),(1847,9664323599),(1848,1094503917638443174),(1849,995415378779332754),(1850,1080977169931051089),(1851,123159933321309),(1853,9150566928848098377817),(1854,1085495068646342832),(1855,106691282672723124969152526),(1856,224308023312483),(1857,12322906976431257542726),(1858,73450730012249808406995078),(1859,8117553796213143863435),(1860,8486321992267675230262),(1861,121510666248348),(1862,65289927304997658451706002),(1863,13577348635934797389872),(1864,1085494518957547689),(1865,132503232192657),(1866,134705611301043),(1867,1121528814205984944),(1868,7490215850328657715346),(1869,1085491220020134100),(1870,1121530463204679852),(1871,2810159),(1872,8486430102296889712670),(1873,1508763056686776390),(1874,4908912642396202648349303235002568),(1875,131957033476281),(1876,1630362445917470779),(1877,1094503917571219657),(1878,65894353330339971014918343),(1879,1094492921112117382),(1880,8929291605748087439565),(1881,9187577560622870315189),(1882,8892398125847945208020),(1883,1121524415823773900),(1884,972895730301067431),(1885,1058466322915647630),(1886,8560262128886417915934),(1887,16644833409),(1888,3579091724402445123609),(1889,9150422813659485626426),(1890,1117024664621293736),(1891,128648968003659),(1892,8597218685024632193230),(1893,134704335896755),(1894,11806492734451232350225),(1895,1085473625149415592),(1896,1085491219281461263),(1897,1121528814071316649),(1898,1121514518809747640),(1899,8560298174177856389209),(1900,12281397278),(1901,927841589400092687),(1902,1013431426891849943),(1903,1008925627905581208),(1905,15717659162145441464860687),(1906,13208386729564038815782),(1907,1058466322848104590),(1909,113259362132049),(1910,13208337187767973437495),(1911,75264561576121164908560528),(1912,126457662332999),(1914,9150666051479267508390),(1915,136354877808745),(1916,1062978719843827884),(1917,8966180598543021457585),(1918,1103511116490449096),(1919,8265069165717538734161),(1920,1080993118353195178),(1921,8671005660219421343883),(1922,986402128183541899),(1923,8634098664021563957402),(1924,13355924648408021327914),(1926,6715326496793754263686),(1927,1013431426757615773),(1928,911162559004888579685101207569),(1929,134706416476340),(1930,1094495120471548039),(1931,15089576277628300705802),(1932,1058466323049701515),(1933,136903225057464),(1934,1085481873164337325),(1935,1080950781651591198),(1936,9150269686874108518416),(1937,71032878391039350506381512),(1938,9187582063672540201140),(1939,11437499272096421175318),(1940,136901614297260),(1941,1094495120404078731),(1944,1013431426824609945),(1946,1035941176207327271),(1947,981870484633411611),(1948,86446239585475346231975950),(1949,9187564043226314096808),(1950,12359755430232475762768),(1951,963870386016215063),(1952,1053944579600334891),(1953,544988887534764112),(1954,544988887534731344),(1955,711654509138894875),(1956,68009752131211539372023942),(1957,6862891406993494630427),(1958,7896044219949998620695),(1959,8486186851288941322263),(1960,3357573160184251146254),(1961,3948013095078022340625),(1962,1117019163639873575),(1963,1288079525166702609),(1964,1085495067438088337),(1965,1094495120403939478),(1966,1094502817254269082),(1968,11437373169657520111647),(1969,747734221765796387574675292166),(1970,86441664356074460052430873),(1971,7969961829223145488518),(1973,166037731803174),(1974,1441222257086570556),(1975,11806492703664571342873),(1976,11437247068317056942099),(1977,1121523315305357481),(1978,9187311814154826997899),(1979,1008919572671356943),(1980,355810761391726614),(1981,1288081175776321558),(1982,38689094508318755171516433),(1983,131954281414705),(1984,91282533493058972573630478),(1985,72544183090852946040463403),(1986,972895731106341011),(1987,9150688561780017922200),(1988,990912328505090187),(1989,963857187447382031),(1990,4722875441308947005478),(1991,91284894117785883143143462),(1992,1080993118353178669),(1993,747746613329252432615513079848),(1994,1058466322915647503),(1995,114363102445583),(1996,1040445877024596103),(1997,1914089222441812010),(1998,1058466873409659027),(1999,113813010571345),(2000,1040450275608486038),(2001,1058466322915647623),(2002,1360149214235246606),(2003,1751932692720738310),(2004,8892389113150192607367),(2005,1121530463808970936),(2006,1121530462734844057),(2007,72846304049984285953097870),(2008,1085497267669303441),(2009,436884902009831455),(2010,1085496716705767594),(2011,1085496717511073962),(2012,9187573055923462774873),(2013,616566985978840816230501834956),(2014,8966135553199758000274),(2016,9187573055923462873297),(2017,1855545175393927247),(2018,8486515704233438339277),(2019,232750863449850680044907839502),(2020,1121529912375124149),(2021,1751930493697449994),(2022,279803768429039432424491483185),(2023,86744375574962615928217629),(2024,264946977058585738129508089873),(2025,1013430876934668495),(2026,15089729419809256800296),(2027,1121528813467541680),(2028,38689869402176441069002778),(2029,4722803383716654219293),(2030,1121528814205984849),(2031,1612416773058781222),(2032,130306960687304),(2033,1085489020795486384),(2034,1085495067438227601),(2035,767614100285683726121861111835),(2036,17833574498879822037737478),(2037,59822521789457141373682874577469112358),(2038,265742618007527463),(2039,7504788693721075031186426613301288),(2040,8195009592078595304595239553302568),(2041,222653185146895),(2042,1360119526280503334),(2044,1013415481758367889),(2045,1085495068646301872),(2046,157783140155406),(2047,8670987648569691422859),(2048,129206173704365),(2049,9187564032779745624237),(2050,986399382491603083),(2051,12322848423588720623633),(2052,1639371844329496620),(2053,62128715735100),(2054,936862535235256395),(2055,1044962121707233446),(2056,38689869460746878073782314),(2057,1010267275345448851108805279782),(2058,7261399777570449922909246547361830),(2059,1013430876397731993),(2060,1288079526509109279),(2061,2398310943702980378639),(2062,1360130521396756497),(2063,9150404801458388541468),(2064,3468177057934546747406),(2066,3209985700644520189978),(2067,9187573048225874731192),(2068,13208332681419566997559),(2069,14314966166514163875880),(2070,1121528813870096557),(2071,62266763971516823142662166),(2072,702640708787601423),(2073,1824007878944710671),(2074,576512433712463889),(2075,1121528812259319953),(2076,711652309847171095),(2077,1085496717980688557),(2078,1288077327485624345),(2079,8707921672962383143112),(2080,10588949062300115591190),(2081,32039965665507386935296006),(2082,9150404794861318774800),(2083,96723215973965199523192892),(2084,927847086018789391),(2085,200662080110598),(2086,1040455773233799303),(2087,11142108172536653242382),(2088,1121528813870317752),(2089,240186664156269352916145717279),(2090,4722803383716654194714),(2091,134702188298408),(2092,6863008500583537827867),(2093,986374640459923590),(2094,544997683627565111),(2095,8043645193034236928064),(2096,129758144315435),(2097,195167676432433),(2098,8302021240799134081227),(2099,9150512902143969075257),(2100,111829881506892948957519927),(2101,1058470171474722986),(2102,1121529913448792245),(2103,8670983143871089336523),(2104,72846304000435343800713398),(2105,128105185681579),(2106,13208386729564038815799),(2107,1008912429671514140),(2109,1288142753595351071),(2110,708172432675303145588157923422),(2111,74962256293718160368271494),(2112,16107184225),(2113,1080992565912535083),(2114,1288149352678932494),(2115,927843788423381007),(2116,10551893426970099425297),(2117,8855473044873370263623),(2118,9150512885652569923662),(2119,9150566947541339070491),(2120,9150422813660022513722),(2121,1094503917571096749),(2122,837748699420680207),(2123,136349643186265),(2124,981890832175677456),(2125,1094496219781808306),(2126,117657945514073),(2127,264947581558443103175456276494),(2128,927847636714889231),(2129,8670987648569691291786),(2130,316949224269467305101740458072),(2131,1117026313419038930),(2132,119859249930267),(2133,1085481873164558512),(2134,9663930383),(2135,74962256293718162583183510),(2136,8117414155483744403483),(2138,86446239720610825192595478),(2139,9150593986187239162008),(2140,8117553796212875042955),(2141,113257281757265),(2142,15704997931),(2143,1058470170803527819),(2144,708167596529302829299073802262),(2145,8523373161384681005198),(2146,1103514962096447634),(2147,8523368657783106977930),(2148,1085496168560468137),(2149,596757829619378413292138127536),(2151,8043618171433854951451),(2152,126457193234599),(2153,869296992932020240),(2154,86446239585475346231975958),(2155,1040455771018895529),(2156,7896044216647773003834),(2158,1288079523287638033),(2159,1288149350799868048),(2160,8855504637700055998634),(2161,123159664599129),(2163,15052930516600733884422),(2164,1058460275534078091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e61ca83970b1d 0x119c0408e7f0b6d 0x1a5c5d246c180e6 0x1e1624f87f48ed3) (w 0x14a23e0c8e716fe 0x27440cf890b1dd6 0x16442b98b0312c6 0x211a294c073096e)) (q (w 0x1cc4738eeb200e 0x16440d085288ff7 0x7947294529896e 0x10d40a7481580e6) (w 0x80a0a7cc6b0b9a 0x10c440548718882 0x10c421a8ad69017 0x238e4b2816891af))) (q (q (w 0x1c4451588712109 0xd0436188211432 0x21c6039889911fe 0x21c24a7c60f19a9) (w 0x12dc48585731606 0x21c24adc52911ce 0x239c48585731d7e 0x126a438c4b70a52)) (q (w 0x1ebc4e981b71dd6 0x15cc48c816907e2 0x23fc473890b0b22 0x974300449b80e6) (w 0xda403581cf014e 0x172c1a8834d048a 0x1d7c38a87dd018a 0x28543b98b230de6)))) (q (q (q (w 0xfcc1f784cf0ef2 0x1eec10184130b66 0x27845158abf0dea 0x1c24385870d0e0e) (w 0x1fc5ec83a7073e 0x239c77588471476 0x244c0db8073028a 0x1a8424d8619029e)) (q (w 0x5144ad837f10e2 0x14a448588ff1132 0x193425b859102da 0x3042062c66b0ae6) (w 0x9760398c491866 0xe7e039893f11b5 0x162c2c68eb70d6d 0xedc33c85e487df))) (q (q (w 0x32c3e3449b8c12 0x14a60d88852896f 0x3f0a2d9c9d11701 0x1a02209c4130f52) (w 0x167237ac6b70bc2 0x1cc520459d81ce 0x1bd4282475f88ca 0x21c60398a188f8f)) (q (w 0x15cc351818f11c5 0x1cc062891f0d9a 0x28ac12e891891c7 0x97603988210fea) (w 0x127c12e849b07dd 0x162c2c68db518be 0x23fc473857311c6 0x126e062891f0d9a))))) (q (q (q (q (w 0x238e0398b8b0405 0xdec1c58317115d 0x211c3e28289128e 0x6740cf856b10ca) (w 0x24641f888e31132 0x1b3448588e708ca 0x1cc61b456b91fe 0x16440a7856a91c7)) (q (w 0x247c46a85730936 0x1a1c43f449b818a 0x1b3447f85731d16 0x126c062891f11aa) (w 0x6e4423449b80e6 0x1a1e0d1849a8ad7 0x1b340dc8991108d 0x239c24d86871132))) (q (q (w 0x31448f88d511fe 0x126c3af890a8937 0x247c46a86cd11ce 0x3104485449b818a) (w 0x1c440d787648d0f 0x1a8c0c781690f66 0x5a624d81bb0ae6 0x24641f888e31f85)) (q (w 0x15cc0b4890b029e 0x239c062891f11fe 0x22645ec884682d3 0x1ecc0d781c30e22) (w 0x63c5bf849f1b2e 0x239c2b98e8b10fe 0x248a3afc07311fe 0x6ec3af416182c2)))) (q (q (q (w 0x22623afc1690936 0x2dfc24f81a10826 0x1d7c2c885f91216 0x247c47f857302d2) (w 0x31624d88e7018a 0x119447d41698b76 0x4064446441391b2 0x1e145dd449b91ea)) (q (w 0x2d523afc9190b9e 0x2c0c062890b0a1e 0x1fea3b2c07302d2 0x15cc0db8eeb1e7a) (w 0x239c47f891907e2 0x17ea3c2c50f00e6 0x238e485850f0ae6 0x2041108f511131))) (q (q (w 0x211c318837504da 0x238c84081b71fc6 0x10d4694890b125a 0x163c3b2878511ce) (w 0x5a42c885f91216 0x31606284e111fe 0x2c720b4c07312d5 0x1d9603988f51cf6)) (q (w 0x141c6fa80cb0d11 0x1cc50181868f0b 0x221c232889291c7 0x259619186d892b7) (w 0xd424c6c1131915 0xac700499193c6 0x17341db8c670a16 0x224c5c9888e93bf)))))) (q (q (q (q (q (w 0x6cc42b49e3912e 0x27d61158e0a93cf 0x2eb24d1c9a311a1 0x369c1c549f980e6) (w 0x28de03985b4943b 0x221444e80e7205d 0x1cc5064a4180e6 0x248c36488d4941b)) (q (w 0x29065208850948f 0x21f448b8b3b112d 0x1d8c66487a911ca 0x15cc6d3838b115e) (w 0x9b45208a6d80e6 0x230c1bc83771016 0x29d62ca8a47018a 0x220c41981371fa1))) (q (q (w 0x2a1e45988bd10d6 0x233c4368beb1109 0x248a54dc073118a 0x9b454d88af1992) (w 0x291c2b983771016 0x6a40df8a8700e6 0x3142b9859514ea 0x2040704a758b22)) (q (w 0xde445988b11066 0x95433240e1822a 0x274033807704b6 0x30c4075835506a6) (w 0xc1422f849701c2 0x32c1ce85e117be 0x2b2c2828b7f1bde 0x139451f8ae50d0a)))) (q (q (q (w 0x15cc53a839909b6 0x16440c88e8b018a 0x302203bc5910b76 0x9f453640e180e6) (w 0xddc1bc8a9b123e 0x248a075ca470ae6 0x1cc48f88af20ba 0x22647e7907a84b7)) (q (w 0x29b6473887f1232 0x1dc06280eb1185 0x15cc12d8a9a81d7 0x3ac0d48377148e) (w 0x164403b80c51186 0x235c56c8cb880ef 0x29d606288c281d7 0x2332543c4db1799))) (q (q (w 0x234c46888351e22 0x251c3f88a1d118a 0xddc03986c312d6 0x2a6e0d481ad1efe) (w 0x96e523825b1481 0x392c7bf906104cd 0x1b0c39a825b037e 0x1cc21a842b148e)) (q (w 0x16545238a9b06ee 0x2a1c53a80eb0b22 0x3a2c2c880770d46 0x1cc805407791fe) (w 0x246459d889881d7 0x29d212dc8e710fe 0x1de03b8a4186e2 0x225c456813719cd))))) (q (q (q (q (w 0x2a6e039886310fa 0x11323e0c7c11231 0x233c41a83f10102 0x29b2550c073118a) (w 0x15cc46188ff06f2 0xde44614a6d818a 0x23c09b89c29567 0x1cc473887f1132)) (q (w 0x88413688ff156b 0x354437d86311016 0x2a1c2ca8435177e 0x14cc7458a6d0d46) (w 0x20c237dc59100ee 0x227255cc83f03ca 0x2b0e53388cd102a 0x10d437d899915ed))) (q (q (w 0x2efc5438d510b2a 0x1dc2998a6d0d46 0xe6a03bce8b0b22 0x16462c5858d18fe) (w 0x20cc45c83f10d81 0x1a8e1bc88b3117a 0x14843518bfb0ec9 0x3142b9819d033e)) (q (w 0x148603b85911606 0x426a351cf851d19 0x1cc39846fb89b6 0x219407389608e63) (w 0x22bc36088470362 0x2264485837707e2 0x239c47f88c31232 0x15cc2c88b030a42)))) (q (q (q (w 0x427a290c077018a 0x127c5d5459180e6 0x1cc1f887f5089a 0x142c24f8c0a8d83) (w 0x22f23b2c0730a0e 0x240a4ccc8b30fea 0x1d7c4734a6d8fea 0x173c51f8573148e)) (q (w 0x2bf469f475f8a42 0x2aaa543c58d1b6a 0x1a243718dd70532 0x29b424f882316fe) (w 0x173c4658901114a 0x143c3e04add80e6 0x8423e0c073163a 0x2b72108c7650e22))) (q (q (w 0x1d9658188e70f82 0x231444f8ec110a5 0x2232572c07311b6 0x1cc48088a50b4e) (w 0x17e42b987648b4f 0x28fc03b875f150e 0x29d41bb85210b9e 0x3934429452191fe)) (q (w 0x1d7e0398887113e 0x317a290ca410a41 0x1d962c5858d1e1e 0x2394470905d113d) (w 0xd62543c073118a 0x99c099835b0442 0x27bc373818d070a 0x23c18c827d0ec6))))))) (q (q (q (q (q (q (w 0x24544b5882512c6 0x245c46788911152 0x15cc1bc8a870fea 0x1cc33f849f148e) (w 0xedc28580dd06ee 0x6367878db50eca 0x291c2b9825d150d 0x6345dd849f0b1a)) (q (w 0x22620c6c3770b16 0x1b0448a425d92c2 0x37404789d308ca 0x97444c88251432) (w 0x15cc1bc88e71216 0x1484461818d148e 0x97603980c500ee 0x9742878b1d1215))) (q (q (w 0x230c0c68a470ae6 0x1cc06280770a42 0x9762328914831b 0x317c33c8c3f1b69) (w 0x162c2c6853307de 0x1a245ba89b6870b 0x54c11f835887df 0x7646b18e8d0012)) (q (w 0x54c0e98b5a82a7 0xde43e386bf0cf6 0x141c28283770bc2 0x31403b88c319da) (w 0x31845ed4153831a 0x2314470889f10a6 0x972360c07311b6 0x1cc226844b07e2)))) (q (q (q (w 0x974047889884bb 0x242c2da87bb144e 0x1b0408a850d073a 0x1d960398b030a1e) (w 0x242c12e89d504cd 0x2c541ce8f7f1c96 0x74c0fa80410bd2 0x1abc110823f049e)) (q (w 0xae4050868506b2 0xde40ab87650012 0x2c0c2b983770d82 0x329429d850f070a) (w 0x1c447bd88988083 0x1b0448585b50f8a 0xddc28680dd021e 0x143c29d80410782))) (q (q (w 0x230c58185f902a6 0x148403b818d070a 0x1060398573018a 0x17840ec8f750a15) (w 0x28635b8b0f0d76 0x22a448a859d10b9 0x43e3f289031122 0x284287853b0d82)) (q (w 0xd641bc82210466 0x170c1bb81570016 0x1aec0eb833c8143 0x5dc1ac823f161e) (w 0x54e0028c6d020e 0x1ea43dd85b51215 0x1cc58181330aba 0xde4110810e847f))))) (q (q (q (q (w 0x14ec360823f06b2 0x2841bb81530a1e 0x127c260867f0cf2 0x170c4618b030082) (w 0x148403b818d070a 0x1dc0bd8573018a 0x28675783ee8083 0x19c03c878f04b9)) (q (w 0x55c05081d90466 0x242c7008b97073a 0x239c6e884371606 0x413403983851186) (w 0x3982050c8c306ee 0x223442c827d011e 0x232c45289051bae 0x39c7bd410f80e6))) (q (q (w 0x1cc455889310be 0x43e2fd810e82a7 0x14ec1bb850f0d82 0xe142b98b0306f2) (w 0x28fc2c788c30142 0x3140c683850082 0x23fc290819100ee 0x15cc4cc40419482)) (q (w 0x9f448a40a182c2 0x1fd40abc8d50b56 0x5842b9837711ce 0x2eec24f80a10346) (w 0x148402085cf147e 0x1dc0dd8077018a 0x239c3e08a6c8143 0x2eec24f81610ae6)))) (q (q (q (w 0x148402085cf147e 0x28647f80a10bf2 0x156c04782110f65 0x1a8a0c6c0730772) (w 0x63424f8689036a 0x173c1bc815707e2 0x314461853311ce 0x1dc29080410142)) (q (w 0x279446a40a18ae6 0x230c1bb80a1031b 0x1dc0dd8521018a 0x634343891e8143) (w 0x27e45bf419180e6 0xde40ab87f5093e 0x15cc473818d15ba 0x2842fc80c51186))) (q (q (w 0x230c1bb85210082 0x3144618371018a 0x13845bf404191fe 0x2e542ad40a189b6) (w 0xd64351849f0cfe 0x3d3c4b0415780e6 0x369c81a882f1062 0x55c1108ac304d6)) (q (w 0x20943af8a2b13de 0x6e40398e4b1042 0xfa4523817b036a 0x2bf41b8837913be) (w 0x15cc1bb8f0f1b6a 0x16342c58a750082 0x3c3c4ef415780ee 0x3dfa108c5cd1bee)))))) (q (q (q (q (q (w 0xbd450780e70c3a 0x224c18c81e5011e 0x8ce039890f1156 0x229c0d885ef0eb5) (w 0x1fc43b1905d143a 0x8cc039827d12d6 0x58441186e311ce 0x23c7d2423380e6)) (q (w 0x239444b891d1eaa 0x58441289ef0466 0x52a119c1a300e6 0xbdc1f98db30182) (w 0x127c06e855b0aba 0x172c282850b0f92 0x29242ed839d074e 0x234c44e85ef03ca))) (q (q (w 0x8cc46288d1119a 0x208c51586e3157e 0x5b433585731042 0x1cc78781610c32) (w 0x1040ab8211018a 0xddc03b81bb00ee 0x235c2c7414b94ea 0x52c0a785f90142)) (q (w 0x194c48741578082 0xbc45558f551202 0x2472108c0730a1e 0x2e0445242338b62) (w 0xe7a11fc89f1156 0x3afc4b189d10322 0x6445a2425d80e6 0x1cc505419180a2)))) (q (q (q (w 0x278c09f8190874f 0x974639850b073a 0x156c2ae800b001a 0x18645bf849f0982) (w 0x208c55f88211456 0xaba0c8c0731d7e 0x15740058051001a 0x1a1424f84c10ab6)) (q (w 0x1cc335868b0596 0x2394119890884bb 0x25f412e82108467 0x64428782330632) (w 0x18c42e1823906a6 0xde42b9823f1bee 0x258c4e888211456 0x1cc75f88230dc6))) (q (q (w 0x88467885da8323 0x227456185ef03ca 0x64446888cd11a6 0xde475f8823157e) (w 0x106c21a842b00e6 0x29d406280a10b1e 0x55c020814f0bf2 0x249c2d341918296)) (q (w 0xe7c0db8153127e 0x1cc4b189d10dce 0x68475f85730366 0x1040a5814f02ae) (w 0x29d41bb80770322 0x6e43218a648297 0x18347238fd70d7e 0x409c76a415395fa))))) (q (q (q (q (w 0x303c3b1838b061a 0x2b0c133841512ae 0x3dfc72582210472 0x5ec0bb81b906b2) (w 0xe140c685330b1a 0x14cc6da81530346 0x1dc0208a750b16 0x19f479886a282a7)) (q (w 0x14cc6da81a302a6 0x6ec03b80410296 0xddc53a407780ee 0x2e0445f407780ee) (w 0x18c41368f6a82a7 0x55e21584351016 0x22cc2b981e502a6 0x1cd43dd88bb1172))) (q (q (w 0x31444d86c312d6 0x1040a780a10b1e 0x1cc03b8b030bf2 0x2b0c1868be882a7) (w 0x169a0bdc0731606 0x143c29d8ae5163a 0x1cc581817b0d76 0x183c11081d90d2e)) (q (w 0x1914318826d06f2 0x10c42b9880b0cc6 0x5ee2c7842b086a 0x1cc4708f351f19) (w 0x243c0f288aa8323 0x2dfc33c8af68343 0x143c29d810e8423 0x88456181910422)))) (q (q (q (w 0x15cc1bc862d0c62 0x16cc399410f9606 0x52c0bd810e8323 0x163c0a9842b086a) (w 0x1dc2fc814f0142 0x4204485410f8082 0x43e520810e82a7 0x163c65284e515ed)) (q (w 0x2fb4293417b8bf2 0xac45da8cd3000a 0x183c79481d90476 0x202c33186312002) (w 0x163c21884350856 0x53c2fc814b0142 0x8ce020810f00ee 0x421c110819104cd))) (q (q (w 0x15cc108837b0c66 0x64645f827d1166 0x15cc0c8850f0b61 0x10ac45988bf1162) (w 0x22e4119817b086a 0x53c2fc814b018a 0xddc03b810f0082 0x1060878373021e)) (q (w 0x1cbc2e185ed1bbd 0x10c40ab862d0cc6 0x23fa03bc42b086a 0x1fc41940c58082) (w 0x52e0398f42821f 0x3dea0a7c0731045 0x33220abc0731406 0x39c0ab417b80e6)))))))) (q (q (q (q (q (q (q (w 0x242482e89048323 0x1cc58f421180e6 0x8fe30786628467 0x3145bf80a11d49) (w 0x61e03981868143 0x13d20c5c0730315 0x1cc2dc425d80e6 0x6260398188870b)) (q (w 0x26a20c2c0730309 0x1cc2af439f80e6 0xfa6039855a8773 0x13e21f7c0730b6d) (w 0x1cc27d43f380e6 0x13d603984f6886f 0x26d227bc0730ac1 0x1cc22444f980e6))) (q (q (w 0x112e039844a8893 0x1132223c073088d 0x1cc4b4444d80e6 0x148603989ca89f7) (w 0x2cb2293c0731295 0x1cc59f455b80e6 0x157e0398b6e8abb 0x25f22b0c07316e1)) (q (w 0x1cc361458b80e6 0x163e03988208b1b 0x2da22cec0731049 0x1cc4b345a780e6) (w 0x16c60398c4e8b57 0x345a2d9c07318ad 0x1cc4ba45b580e6 0x16e60398d968b6f)))) (q (q (q (w 0x33322fcc0731301 0x1cc760463380e6 0x1b060398ce68d0f 0x1d4a361c0731e71) (w 0x1cc7b2475380e6 0x1d960398f448ebf 0x3f1a3c7c07313ed 0x1cc7ed47a980e6)) (q (w 0x1f1e03990108f83 0x13c23e4c0731c4d 0x1cc50744f180e6 0x1fd6039902e8fcb) (w 0x2db2410c07320a9 0x1cc7be482380e6 0x24fe0398b46904b 0x48a4a5c0731b49))) (q (q (w 0x1cc2aa412380e6 0x258e039905c8aab 0x3f624b3c0731b01 0x1cc852496980e6) (w 0x25d6039907c92d7 0x35b24bec0731385 0x1cc810498180e6 0x26a603990d49333)) (q (w 0x25b24dac0732169 0x1cc2be496d80e6 0x270e03990c08afb 0x18a4e5c0731ad5) (w 0x1cc81a406380e6 0x277e0398c5293ab 0x2072329c0730ca5 0x1cc503481d80e6))))) (q (q (q (q (w 0x27960398b5893c7 0x1ef24fbc0731ef5 0x1cc69147bd80e6 0x1ce039853893f3) (w 0x14e67d586031e49 0x61a501c1e50a41 0xee406e87b30e22 0x281e1f68cd91576)) (q (w 0x363a505cae90141 0xccc6824a0f8c1e 0xcdc6c98a0e9433 0x2bd2513c1d50c1e) (w 0x19a474e8f29042a 0x19042e786031f56 0x1e243eb4a418c8e 0x23342ec81e501da))) (q (q (w 0x2a9c42888c7113a 0x3b418b86e49493 0x219477888af1226 0xaaa524ca4911e6) (w 0x143c7498a4906f6 0x170c14c85470a66 0x29d63d283f294db 0x14cc53682b11491)) (q (w 0x29262e182990a8e 0x102421d80590c61 0x27404f80310016 0xac415a81f706ea) (w 0xa54146804303b2 0x183c5d883c31492 0x2f5c33185cf0bda 0x2bf45708a410cce)))) (q (q (q (w 0x150c29986850d02 0x22244404a418a8e 0x1ddc12e48899e7e 0x23cc3bbcef11226) (w 0x173c6e48bb10bda 0x170c2a185330a1e 0x64c58c88989493 0xfc447f856f0266)) (q (w 0x1e8c3888aa30c3e 0x239c07684f50f4e 0x29b648c8865115e 0x29b422c80ad14c9) (w 0x19a474e8f2911e6 0x173431b8647085a 0x29245eb86031f56 0x143c2e18afd15c2))) (q (q (w 0x290424f85470a66 0x3e241df800a9493 0x180c3e685e5090a 0x1a9467d4a6d8a66) (w 0x7da543c533090a 0xacc7fc41f78606 0x2aae1c881d9052e 0x3640bf83790389)) (q (w 0x75c129828f0576 0xc2555c3911556 0xc14749809d0086 0x7dc55582b106f6) (w 0x101c333860f0016 0x10b42178d390ace 0x2a1c1e180d30a8e 0x10e57085430a66)))))) (q (q (q (q (q (w 0x2bc12a817500ad 0x271202bc6670876 0x61c44c409d85f2 0x13d43d3871102eb) (w 0x76415888f31112 0x191c04e86b90c1e 0x4cc1aa819300ae 0x2b8462a80430ade)) (q (w 0x29b424f85470a1e 0x2014520868301a6 0x10e57e85331492 0x22ba02bc1e50e89) (w 0xfcc06e80ed0616 0xe7431087e30f42 0x17a411585c30cf6 0x230c0ec820d0bce))) (q (q (w 0x143c479891910ca 0x1acc34b85470a66 0x2bf433186371cce 0x29ca04ec0430d5e) (w 0x188416480350172 0xe0c093812505e6 0x251c380874b1546 0xc5c1f987a70f46)) (q (w 0x170c1ce88af01da 0x179c2f48377108e 0x7640fe820d0526 0x9b4479891910ca) (w 0xa4446a40b99cce 0x18dc04e80b903b2 0x14cc2878afd0cc6 0x1abc73386970a8e)))) (q (q (q (w 0x2bf45708a530086 0xfca04ec0430d5e 0x2e607681e51422 0xaac0fbc37b115d) (w 0xa4c42380810172 0x21940ec88e71de2 0x33ec13688f31226 0x39f469c86630c8e)) (q (w 0x14cc2878afd15c2 0x39bc47340b98a8e 0x1a5c04e80b88707 0x1abc6e480430d5e) (w 0xa3480140438086 0x201434b81d8813b 0x10e0218e9a8173 0x1adc35f8697197d))) (q (q (w 0x3f5c723860d04ae 0xe8c751844c8787 0x190c8008666880f 0x22bc19888648acf) (w 0x1702323c0f901d2 0x2f1a380c0430a7a 0x10c29e87458d2a 0x62c4148194938b)) (q (w 0x127c21b87a70e22 0x4ae0e2812b09d6 0x2c6c042808b055d 0x1d2c0c58941030e) (w 0x127c21b87a70e22 0xcf416282db09d6 0xc34457812b036a 0x43a095c8990746))))) (q (q (q (q (w 0x2c8a087c18b1282 0x111c2548519002a 0x10dc1f985dd1c9e 0x1c343d08abf13a6) (w 0xddc432810f0e16 0x2264323812b0662 0x17b435d8b0f099a 0x14f41d186950d6e)) (q (w 0x22bc07686e4821f 0x43c0d4886506f6 0x117c35d830d0bda 0x244c1d186b7092e) (w 0x271447988e7180a 0x2ab437586950e02 0x2484021853d072e 0x12e4672856c821f))) (q (q (w 0x1a5435d810f11fe 0x10e49080430a7a 0x1ecc6a9871121bd 0x23fc2e7825b0172) (w 0x198c34a8fe0821f 0x209c457412b8d6e 0x191c14c82f90fae 0x1aec34285d9061a)) (q (w 0x28fc34a84db0b86 0x18c41108ab4832b 0x10ac405826d021e 0xe8c0ca839b171e) (w 0x23cc47f857311ce 0x244c49080431b6a 0x1e4736410f9132 0xa6417c845b115e)))) (q (q (q (w 0x1aec342839d061a 0x35442ca8695032a 0x22640878b830856 0x183c2f68db511e6) (w 0x10c09586031226 0x2bd4342410f9242 0x65634a84db0d76 0x1f5418b87911541)) (q (w 0x239c1d18eed0dca 0xe6c21580771706 0x22bc07681e5032a 0x6b40d4837b10ca) (w 0x183c3018913021e 0x10c490812b0bda 0x24841e188f311fe 0x215203bc0430b76))) (q (q (w 0x2dec0ec410f83d2 0x281c34a84db0ace 0x22644a181370b2a 0x183c4c38573021e) (w 0x14cc0b68e8b0256 0x10c47f80770082 0x11c41dc410f9242 0x4dc5158abf12fa)) (q (w 0x437c44c87090e16 0x2b41ce80790332 0x202c22a845904da 0x2464249839b19b2) (w 0x17b42b9810f0b9e 0x3a2c0958a330c06 0x1dc020853302da 0x1934490804311fe))))))) (q (q (q (q (q (q (w 0x18341d88216821f 0x14cc6da81b9036a 0x2bec6a885048257 0x4ac087887e832b) (w 0x24840208533130e 0x16f4021807711fe 0x281421b40418086 0x85412b81d880ef)) (q (w 0x1a5c2488fd71c8e 0x150c30686b70d7e 0x10c490804115d2 0x173a087cd8b0083) (w 0x199c3018a3f0c86 0x6ec2de8d7f0b2a 0x283c0ec828d1016 0x248402180411f92))) (q (q (w 0x16ec087804315d2 0x3ac41cd40438086 0xe442df85bb0cce 0x43e29e85330a86) (w 0x1c3479a89d30891 0x3bb2095c18b1332 0x221c4408e4f0fa2 0xfb4110812b111e)) (q (w 0x15a431788f31112 0x117c32f8417177e 0x17041cc84dd1c96 0x70c5748e9b155a) (w 0x1aec35f85ed0382 0xdcc1ba810f196e 0x4ae021866b0ba2 0xe3c095810f20a1)))) (q (q (q (w 0x2f3a087c0430cd6 0x23fa095c48b0cbe 0x25047a54215821e 0x306c2f24217830e) (w 0x10dc287839d174a 0x1c2c53b87a11ae2 0xdcc44482170e12 0x70444c84ed0c06)) (q (w 0x10c25381af0376 0x15cc1f683e884b7 0xe747788aad15f6 0x1e846b884370a1e) (w 0x85c384870b1456 0x10c44c84a704b6 0x222212dc1af0376 0x13b410a825b06e6))) (q (q (w 0x23cc10ac1c1035e 0x2846a88dd884b7 0x2bf474d80070012 0x1aec30184dd0992) (w 0x32dc0e181af0d7e 0x202c2ca40a18a66 0xe3c05042db9d36 0x43c12d85330a0e)) (q (w 0x2f1a050c0430cd6 0x2fb406684c909ba 0x284021866b021e 0x32dc6c683c684b7) (w 0x10c3358b750a0a 0x23ca1e1c21511e6 0x8541e183c78a66 0x3bf45e343c384b6))))) (q (q (q (q (w 0x26c22c8cd90832 0x2dd41b981150012 0x2840e181c1035e 0x43c0dd8e8b04b6) (w 0x12145568cb50ba2 0x23cc021866b0786 0x10e10a83c7042a 0x10a050cf8b1071)) (q (w 0x1fc0c5404386e2 0x85603e818a821f 0x112a12dc3ff13d5 0x14943bc43c3982a) (w 0x24dc0c443c78a3e 0x116a238c1351b52 0x43452a44a98122 0xfbc213865a89d7))) (q (q (w 0x146623587bb0fe2 0x342228fc1131b3d 0x149635f86bb0c1a 0x3b2a2ddc08f0895) (w 0x1bae35d830b06ee 0x1c06230857707dd 0x112a3e8c53b0395 0x4d40c448399472)) (q (w 0x250e7fe818a90ab 0x2408b49c580fa 0x1eec1c24a07800a 0x27dc2328a118e0e) (w 0x134406187709483 0x292610082648187 0x13c00c82011bf9 0x62413482670176)))) (q (q (q (w 0xb3438887350316 0x295625f8b4094a7 0x2cd2536ca2907dd 0x3a5a12bcbd704ae) (w 0x8ac31e4aa18c86 0x2ad61058c5c9557 0x1bc256eca491f25 0x294c1c44ae5864a)) (q (w 0x61a529c9470716 0x2dc0c34aeb8dce 0x1baa05bc0df024a 0x141c35f83dd1766) (w 0x2bb629d83310a16 0x61457ac7110b19 0x2c067f6826895ff 0x185a587c9470b19))) (q (q (w 0x8ac2d34b1183aa 0xe14514844a962b 0x1b2c4fc4a2988ca 0x1c2c3718f6093f3) (w 0xf841ed8b0c963b 0x2c8e3658554963f 0x117249ac27f1269 0x121412b4b2d9b96)) (q (w 0x8ce25382329677 0x2cfe15281352049 0x46a5a2c1b91069 0x129c27b4b478f4a) (w 0x218c0df8844969b 0x2d562e2891690c7 0x301a3d5c7ab09ed 0x37245d24b598b8a)))))) (q (q (q (q (q (w 0x6d44324b5b8c06 0x3a48208b1896d3 0x2db6287854710ca 0x180c6e485d31959) (w 0x14cc28782ab16df 0x1e449c42ab8a8e 0x24e657d8459073a 0x1e8c4c5897f1265)) (q (w 0x2d2c6b885c500f2 0x34e447f85ed1466 0x24e420086a51232 0x68c44c80e90556) (w 0x104335864d0372 0x14cc479853d0a1e 0x2b84245854710ca 0xaae581818d148e))) (q (q (w 0x1a9447f813716d9 0x23cc28780411272 0x634570848b0a66 0x151c43282ab10fe) (w 0x2aca49ccb03148e 0x24e444c82ab031e 0x2ace5818a470d4a 0x77c07182cb14e5)) (q (w 0x18946b886710cee 0x2a8c3d087ff0bb6 0x1ebc3d683a912fe 0x171455984f7145a) (w 0x23fc2f68a33094e 0x100435289191a72 0x143c326804107da 0x151c432853311e6)))) (q (q (q (w 0x2c0c5238ae10916 0x7546c840e3831a 0x2cd453282970d72 0x38c5c186031676) (w 0x14cc020866b035a 0x291c570848b0a86 0x24e444c818d1606 0x1714316891881c7)) (q (w 0x244c2e885ed0eee 0x23fc5eb8663094e 0x1043358ac7086a 0x14cc47985430a1e) (w 0x6345238ae10916 0xa5a0efc0e31606 0x10ec3078255015e 0x2b8424586630cce))) (q (q (w 0x2be581818d148e 0x246460b8d7911fd 0x244c05786370c82 0x23cc28780410cd6) (w 0x77c07188e70a66 0x2c0c0c68a4715c2 0x634020866b16de 0x38c5818a470a66)) (q (w 0x12c825863e815f 0x312c30f8625048e 0x1f3c3c887a50fc2 0x176420384ab0faa) (w 0x171433185ed0eee 0x143c32680411232 0x244c1f688e70836 0x2bc2168bd71de2))))) (q (q (q (q (w 0x23cc0c68ae10916 0x38c5818a470a66 0x22640d689c883bf 0x2b2447f8b8d026e) (w 0x2f5c48985d103be 0x239c05783ed085a 0x19ac155887f01c6 0x14cc479850f0082)) (q (w 0x6345238ae10916 0x32cc55640af9606 0x634020866b015e 0x1682071cb03148e) (w 0x116c432839d01d2 0x6b405681bf1132 0x23fc2b984850082 0x291c071860d15d2))) (q (q (w 0x2bc0c68b03155a 0x7143238d1283bf 0xe6c2738db71132 0x23fc1ce85a10856) (w 0x2e0c1f6857315d2 0x121447980e30c1a 0x1043358aad196a 0x63452380af1606)) (q (w 0x219407681f684ab 0xe742d082550352 0x2ba41f688ff0ae6 0x19ac5568cb51706) (w 0x2c0c24280af0082 0x291c47980e30c1a 0x335c73141f7831a 0x2ab465a85d1052e)))) (q (q (q (w 0x634020866b015e 0x21aa12acb03148e 0x1b0c6e988af06ee 0x77c12a42ab96c6) (w 0x10ac60684190c1e 0x32d42428b8307da 0x183457480410cd6 0x2ab452388f301c6)) (q (w 0x77e057818d1606 0x226212ac2ab11fd 0x36dc03c82550332 0x38c3068ae9090a) (w 0x6345818aad148e 0x8c0594255815e 0x95422d8e4103ee 0x1c440ef866700ea))) (q (q (w 0x303425383e90f66 0x2ba45c188ff07da 0x32d4071860d1b6e 0x19ac2428aad0ae6) (w 0x2c0c523818d0082 0x1052011c8f3015e 0x6a444c40758856 0x2c0c07680f910ca)) (q (w 0x17445c7862c81c7 0x19ac05785c1196a 0x2c0c523818d0082 0x22bc4b9886483bf) (w 0x5c43e984370242 0x1eb438286e90f42 0x63c2dc8a2f0f66 0x2bc46a8a4510fe))))))))) (q (q (q (q (q (q (q (q (w 0x63402088ff094e 0x10da090cb03148e 0x3b413d82671d3e 0x21944238383115e) (w 0x22640d481ad06f6 0x32d448983a320f6 0x239c057866b0b82 0x10447984a70046)) (q (w 0x5c65818a47031a 0x6b439a904904d5 0x20a421b88990f4e 0x244c1d181e501c6) (w 0x2bc33585c1196a 0x23cc253802311ce 0x2c0c523818d0082 0x1e9c388817110da))) (q (q (w 0xddc45780e3086e 0x48446186350442 0x1d40ef839b09ca 0x244c1d185d10ae6) (w 0x8c473866b196a 0x129c05785c11d16 0x63402088f311fe 0x387203acb03148e)) (q (w 0x42fc46181210d16 0x10dc1f6879f14ee 0x23fc25380e30b42 0x2c0c523818d0082) (w 0xe6c5c78c2e82e3 0xddc461812109ca 0x3a2c03a8171115e 0x244c1d185d10ae6)))) (q (q (q (w 0x10433585c1196a 0x291c0c680af1606 0x1d6479802311ce 0x170403a8cb715d1) (w 0x2bc58180410cd6 0x36d203aca47031a 0x19ac2e08075196e 0x6340578b030082)) (q (w 0x2d6448c4075948e 0x183457488ff094e 0x239c4798b3d0bda 0x32d448985730046) (w 0x2c0c020866b0b82 0x1d4523818d015e 0x4862de8b0280eb 0x5c63c987110311))) (q (q (w 0x27da090c12100e9 0x226407185bb1472 0x23cc1bb8379115e 0x1d422f802311ce) (w 0x4cc0c98174831f 0x127c25388ff0ada 0x291c0c68041086e 0x1e843c987111606)) (q (w 0x149461341758f1a 0x26b4323818911fe 0x22bc1bd88990706 0x1e4c388817501c6) (w 0x125c01188f3148e 0x2bc0c680750916 0x112c0c788c31606 0x1d422f802311ce))))) (q (q (q (q (w 0x2c7445740e38242 0x191c0ed82ff021e 0x180c82885e9061a 0xe7405788f3148e) (w 0x125c423807f01c6 0x239c581818d00ea 0x38c1d189130046 0x8c47388f300fe)) (q (w 0x63403a8497108e 0x1a6c66541219606 0x180c5d290510bd2 0x291c1ce83a31226) (w 0x8c47388f3015e 0x2c0c0c6807515fa 0x5d41c180e282eb 0x48444c81a906f6))) (q (q (w 0x63403a84970046 0x125c1c140239606 0x1d60c68b03090a 0x91c06082cb03cd) (w 0x19c433b85db009e 0x2afc27b8f090c3e 0x1e3451587e114ee 0x3061f885c50f16)) (q (w 0xfc406080750891 0x127c48988e708be 0x1adc2f684b311fe 0x19ac65b8bbf09ba) (w 0x63457e84850082 0x2bc52380231606 0x1d45e7891880eb 0x2efc25984dd16c2)))) (q (q (q (w 0x1043358cb70ba2 0x122c52380af0046 0x2c0c0c68afd090a 0x1fc41c810e80eb) (w 0x3040cb88988183 0x141c28280dd073a 0x1043358075192a 0x117c52380af0046)) (q (w 0x12144738497108e 0x30f203acb03031a 0x2c0c03a85c109b6 0x2a071c0af0046) (w 0x170465a8a0b130e 0x634020866b196e 0x8c52380af1606 0x13ac196806f00ea))) (q (q (w 0x6545998cb30c1e 0x38c0e28cb51416 0x1aec26d85070252 0x1d46db85c109ca) (w 0x1043358023196e 0x2c0c0c68a47015e 0x1bc37288ae80df 0x141c35d80dd061a)) (q (w 0x17b448984db09ca 0x282c0ca839d1966 0x19ac0118cb7196a 0x17040c68a470082) (w 0x1be0578b0300ea 0x38e05681d714c9 0x38c19e81a90135 0x75c14b40e3815a)))))) (q (q (q (q (q (w 0x48605686bb0d3a 0x38c198837b0389 0x336422c80ad0242 0x2ba403782db0736) (w 0x32d450589871b6e 0x1d42e08cb30c1e 0x1043358023196e 0x63452380af1606)) (q (w 0x75c0948cbc81c7 0x13240e282970a0e 0x2b40718009012e 0xe6c16d8cd908b2) (w 0x32cc505860f00de 0x17046db8cb515d2 0x2bc0118cb700ea 0x63452380410cd6))) (q (q (w 0xcd40ec40239606 0xe6c5eb8bae8083 0x22fa037cbb71516 0xfb45a64075854a) (w 0x38e6a586be815f 0xdf2090ca0509e9 0xa9439641758616 0x369c09c418d83ca)) (q (w 0x63e0df88348273 0x6320c9c2a505ed 0x5c4224418d8b8a 0x6563018ba082e3) (w 0x6220efc60d0cd1 0xa944b341f78266 0x5143d589ac84ab 0x170422f84488557)))) (q (q (q (w 0x1644386857313a6 0x31c217fc3f10312 0x1f40c4438382d2 0x22ec3f2889a880f) (w 0x10ac5bb443b9f02 0x22e43f7887489cf 0x22da2c8c0231196 0x2f3a10bc9a9042e)) (q (w 0xfba2d0c62d0852 0xf642f2461f8ae6 0x1fcc2ce46479742 0x1a6e83388c48ce3) (w 0x1c1628d80e909e9 0x26ca396c2890cb5 0x1dde2ce83830fe6 0x10da3c5caeb0e91))) (q (q (w 0x70c011478d8f4a 0x168c37381888f3f 0x38842c747ad811e 0x1ece0118a0c8f5f) (w 0x199a3e7c9d30b39 0x181c33448398912 0x25ce068800a9273 0x41b24d4c5e10d6d)) (q (w 0x2a8c2ce49b38666 0x28b613082f49393 0x28be2ed897f0b39 0x3752523c1af0045) (w 0x120c22c845b07fe 0x2b1e23a83ee9567 0x1b6a1d3c6cd074d 0xbc417a82c9017a))))) (q (q (q (q (w 0xa0c4a3874b070e 0x2bae1c1858d050e 0xee2581c2c90db5 0x8243ed4b338af2) (w 0x2d2e18f858a8fb7 0x22225acc3710045 0x11225b6c1c1035e 0x1d6c44e4b6f87da)) (q (w 0x2dc61f884f68eb7 0x2204418908910d1 0x2dee0d781c30376 0x1f1439a8e1704d1) (w 0x2294365827f07de 0x120423f85731156 0x16c4188ceb0ade 0x1e422a845f0122))) (q (q (w 0x130c60c4b8b88ba 0x2e366758571164a 0x26c34284e50905 0x1594005815d019e) (w 0x57622a845d171a 0x346427283550d09 0x9c5928c850736 0x2e342b2815d0132)) (q (w 0x57622a843108ba 0x40e451285211109 0x5f41b881311efe 0x386a2b2c35906b6) (w 0x2e36134826b1f06 0x1af451e85650e62 0x2c940ed81f5041e 0x47424083e507c6)))) (q (q (q (w 0x15c4783867911e6 0x27a46d58abd19d6 0x16c5c58e01125a 0x2402e80970122) (w 0x1e422a815d000a 0x269c464415d88ba 0x1343b843e58046 0x16e410180bf099e)) (q (w 0x62400987b11042 0x4d42d585a30dce 0x80e43885fb07a2 0x29c21e8c41d07f1) (w 0xd3c0258013044e 0x168c37385ab0312 0x1de2113c58f13c2 0x2ce220ec5110a26))) (q (q (w 0xafa2b2c763101a 0x28a22dcc4bf097a 0x4ec59947318d96 0x4ec1b088228ee3) (w 0xdfc1b087b28277 0x269e53a85a28f67 0xb445384a298746 0x494103800f0492)) (q (w 0x62c093838b016e 0x2de2488ae8801f 0xe1c140828512c9 0x3a642b641258712) (w 0x14cc50542078ad2 0x4b401e42819712 0x116c10780ab003e 0xecc35f83eb0bd2))))))) (q (q (q (q (q (q (w 0x30d200fc5430c12 0x3c1c3403d8842 0x2ae011858e801f 0x222a096c9c90c49) (w 0x83e08d83f311d2 0xa1646083191161 0xb4601183831109 0x22fa1f2c3e5116d)) (q (w 0x16321f5c8fb028a 0xa942d345438f12 0x222e13e82648f13 0x12c21f0c3e10939) (w 0x12c61f98437099e 0x742037c64100dd 0x2bd44d649c986ba 0xd7c7f481889417))) (q (q (w 0x1c4407a830f062a 0x163427d8383141a 0x1b6251ec37f0046 0x60c7e5834d06ba) (w 0x157c7d3902a94eb 0x1ba45378a750b56 0x29d61bf80230b1a 0x29d2599c4b3082d)) (q (w 0xc545c5c0850116 0xe241c58a3d06be 0xdfc01181690ec6 0x15bc21490aa947b) (w 0xbc41a18386972b 0xdfc01181ff040a 0x2eb62058ffe9757 0x4c250bc0c9142d)))) (q (q (q (w 0x39c293403b8076 0x1f44be4baf862e 0x3fe08280fe9763 0x11325d9c45f14c1) (w 0x1f42904bc7811e 0x3e403b8b62979b 0x2936526890080ef 0x1e842fd8d7709e9)) (q (w 0x10a46e04bd1829e 0x19c6338865c97c3 0x2fa66528caf022d 0x24125f5c0230b45) (w 0x2ac450648ed91da 0x132626e84c897db 0x23825f7ce6b123d 0x132435d46598cb2))) (q (q (w 0x3ac4494bf59ab6 0x27dc51c8bc697fb 0x39d477f8904980f 0x2b0420785d29813) (w 0x16ac4464c0b9c22 0x30561368382981b 0x216a60bc20b14e1 0x215444c4c19837a)) (q (w 0x62260dc8c310fe 0xcf2376c1450dda 0x1a545f38fab0a82 0x30860e981d71aa6) (w 0x112a617cfc104ad 0xf4c55a4c3188d2 0xcb434b8faa9867 0xcc42a386be986f))))) (q (q (q (q (w 0x296c57e854a987b 0x3eac8288b3509c6 0x310607683f2987f 0x116a5e0c0051781) (w 0x224a622c45d0852 0x241445f855d035e 0x1484446455d90f6 0x2e9a493c905124e)) (q (w 0x2820fcc1f921a2 0x2ec2050c07d1e42 0x127c12e4ba7826a 0x312e24388349763) (w 0xee1988caf0075 0x3a6a308c6111cf9 0x28da52dc39b14b6 0x32944c64c4f8a2a))) (q (q (w 0x178c2e7498d8736 0xb7a2f1cdf9097a 0x28141f94c538952 0x315e1cc8cba940b) (w 0x7a021c0430045 0x1b347b6401f88fe 0x2b1e3658ac698bb 0x3ac2031c6c700c5)) (q (w 0x290c4c14c5f886a 0x290e5218e869307 0x3b3228cc6cb0a31 0x1b2c4c046c98d92) (w 0x270e0c089c29303 0x2d5a4e5c6cb1395 0xe5446b4b57872e 0x2860c080a091af)))) (q (q (q (w 0x1db2629c00518a5 0x1b1440e46cd8d9a 0x1db63658a408d8b 0x194a107c4ed041d) (w 0x27645a046538d9e 0x20761238aaa8d9f 0xdfc4ecc0230711 0x18e35080629483)) (q (w 0x277a29cc1d70a71 0x121409546cb8d96 0xee082803a8257 0x1b3a3fac0230fe9) (w 0x8c56146cf8776 0x2aae0848aec93bf 0x622561c5351e29 0x24f603e827b127a))) (q (q (w 0x211a576c53b1e29 0x10a42e04c618362 0x2cd46108dcc98e3 0x274462c4c219d2e) (w 0x36e0b980da98f3 0x376a0b9ca9d1101 0x359c22c4a9d8906 0x19e42824c879262)) (q (w 0x215409a8b289917 0x32ee11089989973 0x22e265ec0dd0315 0x29345174cbf8b6e) (w 0x33aa483c901120e 0x23aa517c05b00be 0x23ae3d289d1070a 0xe1225bc4b70d09)))))) (q (q (q (q (q (w 0x1bd2526c4ed213a 0x192c5e746f58d2a 0x199c83986629993 0x332e72486410b42) (w 0x333642b80e71145 0x242418f80e70abd 0x3356452888d10b2 0x339642783291181)) (q (w 0xfe09881bd007d 0x22ca673c0e713ed 0x33b644388d9028a 0x6225b8c14516e1) (w 0x2662361c6c3219e 0xae43444cf181ce 0xfc41554d058982 0x226447f88c31232))) (q (q (w 0x3b1c47f4d0991ce 0x16aa68bc8e71a27 0x3486452885901ce 0xbd4163c2c7055d) (w 0x5cc44b4d2385ee 0xa16142889a82e7 0x22ac46883191239 0x80e2bc82029a53)) (q (w 0x25f2697c6cb1239 0x20ba69fce4b1efe 0x22146a2c8930512 0x284650881889a97) (w 0x23826a6cf771119 0x230a6aac893011e 0x159448f4a45948a 0xe8c12e4d5d90ca)))) (q (q (q (w 0x35ae04881c89acf 0x35b62b78e330ae1 0x35de3168e550c69 0x17026bcc40d2009) (w 0x2d6c6e4801f1afa 0x2d6e301848518ae 0x330262bd08b11c1 0x24b46c14d7b995e)) (q (w 0x11944624d7d89c2 0x10446324d8191a2 0x360e57086be98cb 0x35da3cec79d04b9) (w 0x8fa6c2c5cd172e 0x1a5c759423f8c82 0x141c546856c9b17 0x261425e8b750822))) (q (q (w 0x36e06d803a951b 0x16ce223841f0b65 0x350a6c6cd8b1aed 0x11ce1d88a8b08e6) (w 0x143c28a8f1511e5 0x11b6543846c9b1f 0x36463018d7d1969 0x3eb26c9c53317a9)) (q (w 0x2a5c48b4d978662 0x234a54bc8cf1152 0x8c46888cd1aea 0x4dc7a3886a9aeb) (w 0x367e79b88b710d7 0x369643783611189 0x1eca6d4c54720a1 0x146c2b24dc184f6))))) (q (q (q (q (w 0x373611588229b97 0x8a6e9cc570b51 0xc5c4644dd98376 0x41644514ddf90ae) (w 0x8c7bf8a529bef 0x40f44284dfd91a2 0x31746944e03918a 0x1cb2705c023070e)) (q (w 0x9f432d472d88d2 0x239469789089c1f 0x2564289857a9a5f 0x2af4062457b87de) (w 0x386e0038e849c2f 0x1b6265bc66b196d 0xc3c18a8db11fea 0x8a404388149c3b))) (q (q (w 0x3ce0798f709c43 0x389e10582010bb5 0x38be74b84331669 0x77a037c39900dd) (w 0x1aea0efc39b1516 0x12e467e868519c6 0x12045458ceb0d2a 0x265432e4ce38816)) (q (w 0x38921ebc3d507ae 0x14bc28349958b9a 0x37a46334e31896a 0x37a62e683b71d56) (w 0x12d45848dbb1ecd 0x332e62a8cca9c67 0x22ea71ed0c91d9d 0x22a2723c8bd0b8a)))) (q (q (q (w 0x8ac4cb4e4d9d12 0x33f458f839a9ca3 0x394e011858c963f 0x8c272ac0230f9d) (w 0x12f46154e598e52 0x399e03c80769cc3 0x3dfa735c0771139 0x18d2736c487090a)) (q (w 0xe6a31ac62d1336 0x1d924cdcdbd1d56 0x6c482f4e6f8a2a 0x39e607489e49ceb) (w 0x13da499c5ed1265 0x235273fc4a7028a 0x1f45294e8586e6 0x2c644304e8784f6))) (q (q (w 0x224a430c89511de 0x168a44ac84300fa 0x2ac41c148eb91d6 0x22640a285a691df) (w 0x230c744d0bd11fe 0x2ddc1ff84011d17 0xa641bd83730046 0x414198830b06ee)) (q (w 0x3a2e0118e8a9d1b 0x169a749c37706e6 0x4cc65f8e99a17a 0xa640118e9319d6) (w 0x117c082830b06ee 0x32fe1b9833106f6 0x8ec35c81d30c25 0x340c3188c4d1d2a)))))))) (q (q (q (q (q (q (w 0x10a45458433197e 0xddc002850f1d1a 0xe5419881050616 0x100468146138732) (w 0x3a2e14c8e8a997f 0x3a2a746ce870b19 0x19c445f4e8b87fe 0x11f45458ab11d12)) (q (w 0x3a2c5bb856908be 0x1bac2f6867b197e 0x8c30986bf0d76 0x141bd8e8506e6) (w 0xcc4082830b0532 0x2dda23ec39906ee 0x8ec749840117c2 0x11f41608d1103ae))) (q (q (w 0xa64002837b000e 0xddc19881050616 0x2fac373908488fb 0x36c22d856d00f2) (w 0x1a541cd83b507c6 0x1aec37582d90582 0xdcc23e8caf0d7e 0x414185837b000e)) (q (w 0x139a06dc3770662 0x5e401d43b58862 0x1aec272839b0b2e 0xcc406d83b5195e) (w 0x1aec274839a8077 0x32bc06dc1311e36 0xcc408281f9188a 0xbc0f681f3004e)))) (q (q (q (w 0x220a01dc03b0042 0x3a64098cf4d0b56 0x5460998a4502a2 0x224c0bccfa71631) (w 0x268c190819f1b62 0x251c13e885f117e 0x23bc07083830dce 0xdcc0118beb0b1a)) (q (w 0x3a476c43e3801a 0x11f622d839d07e6 0xe7c22f88330126 0x213c45c90d90b6e) (w 0xec4798023117e 0xdcc5f589d10f4a 0x2c6442f44e786ee 0x2c62309c89307d6))) (q (q (w 0x9d413783211fd2 0x3ac506885f1126 0x35ca744c58d128e 0x22644328b191f4e) (w 0xdec744835f059a 0x3a1400684e707c6 0x2fac373803b11e6 0xf8e1bb83730046)) (q (w 0x36c2273c6031ab1 0xd7444c886502f2 0x13ec041800e82f3 0x22e486c8f4d1106) (w 0x5e42c68947109e 0x3418680e10706 0x1bfc01d88f31d0a 0xdcc0118beb0dce))))) (q (q (q (q (w 0x1e9423e417986ee 0x8c2db8c7708be 0x220c0c5807906e6 0x213c45c90d91e9a) (w 0xec1bb88f31d0a 0x17b45d989ca88fb 0x2ece742827d1ab2 0xe6c25c86950d09)) (q (w 0xefc0128305188a 0x217a182cd590c12 0x32c644989051962 0x4cc6588bb31215) (w 0x2b842a0892d0ada 0x1a1417c86bb0a1e 0x117c1cd84b90d2a 0x27345308c4511e6))) (q (q (w 0xdec30483730046 0xc1427383bf1ab2 0x247c4c088468a83 0x143c570890b1303) (w 0x1a5434282f90d76 0x32c217cc39b0972 0xc2c18686cd11da 0x11e4099867f0076)) (q (w 0x2ddc2b7856908be 0x23cc17c83b507fe 0x24c7308f7f1d0a 0xdcc01183050a82) (w 0x17b427386091746 0xbe66ac837b03e6 0x217c18680e90a4d 0x19c435d8d971126)))) (q (q (q (w 0x34445528b1f093a 0x8c0038e8511e6 0x2c3422f80790bda 0xdcc04984e71efe) (w 0x270468c8c8512de 0xddc1df8a930132 0xbe42e98d590c12 0x14cc3e843059746)) (q (w 0x264012830518da 0xbe42e98a930126 0xbe65d183bf06e6 0x377463686cf18dd) (w 0x1172182c1f3000a 0x10645ee849d0126 0x1401d854b0732 0xc146ac8609077e))) (q (q (w 0x2fb224ec4e705f2 0xac406c817f06b6 0x5ac74280230616 0xed429e82f906ee) (w 0x3a9c1bd8373038a 0x1abc6cb800709ce 0x36245bb842f1f32 0x7cc734849d15c2)) (q (w 0x29840128d59077e 0x7cc734849d1b12 0x293448540d9877e 0x9f432e87f713a2) (w 0x3a146ac85ed0046 0xc1401d837311e6 0x32c20b5c4e705f2 0x10be44988ed07d6)))))) (q (q (q (q (q (w 0xdcc011837b02d6 0xc1401d837711e6 0x16da0b5c4e705f2 0xdcc011890511da) (w 0x139c17c83050076 0x9433d830a893b 0x2e8c0f98a610d76 0xcc018453d81b2)) (q (w 0x3a428b82fd024e 0x219448588990d0a 0x115c20c8399098a 0xefc0f98e6911e6) (w 0x1bf46ac86b11c76 0x14f4186899d0ece 0x1c742816b08be 0xbe4182803b000a))) (q (q (w 0x8ac7a6403389ce 0x99c39c818b12ea 0x255c01980790126 0xc344ce87630e0e) (w 0x5ac22f8e3b0a7a 0x39a4742837704fa 0xc1401d83bf03e6 0x224a019c4e705f2)) (q (w 0x12742aa845f1c76 0xcc482885f11f6 0x23cc1b980230076 0xce27382f9060a) (w 0x49e2e083b517b9 0x1aec0b5c30d11dd 0x49c24389f30d2a 0x8c73480d90066)))) (q (q (q (w 0x3a141df81f306e6 0x28ca019c4e705f2 0x121c2f68ab10ce2 0x35642ea83730046) (w 0x36622f84e71d0a 0x19c2093c42f11e5 0xec093c12704fa 0xdcc011845f01b2)) (q (w 0xdec7428d590bda 0x139c17c830506ee 0x1a4c06e8cc681b3 0x42a43508861030e) (w 0xbf4572884a85fb 0x109431e87eb0e3e 0x29dc23e865706be 0x5e416686e70fe2))) (q (q (w 0x2fac0b4858f0706 0x18642e1827d01d6 0xec0938ba30ba6 0x3a140f9803306f6) (w 0x17b417c830506ee 0xdcc01184e71ab2 0x129c0748120824f 0x23ec449885f0c26)) (q (w 0xec09388ed1236 0xddc479803306f6 0x48627382f9060a 0x36dc2728d970389) (w 0x3e641cd8ae10b82 0xdec06c81211a7a 0x2e8c30480330ba6 0xce1b983bf1ab2))))) (q (w 0x840fc8c4501b5 0xc2c01381ed005e 0xcc42a381050066 0x6d421585948043) (w 0x34cc4f98b770b82 0x8474a8ecb218a 0x1c1988fad0a8e 0x218066))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(7,435608955239042172246866945140720194994186),(8,1188999232510689289),(14,127242025229758921382625287),(15,1121523315909451977),(16,616562149685185463317934841991),(17,1572993),(20,127008760782983),(25,1121523314701295751),(27,1008923428546789520),(29,75263897376239819997520007),(30,4132561606105499009064),(31,4381495708741934918596408827347078),(32,1121498023584923801),(33,136905372737665),(42,126033247002113479417102347),(43,3800277004654282457102),(49,1035928528602734689),(55,9187564045424532250829),(57,9150620989088540393569),(58,8855274888140710928435),(59,3210102802481504575502),(78,9187564032779745763501),(79,963870386419859607),(80,74961296707196870690332687),(82,1085496716705276043),(85,3408064),(87,12766061192959392145434),(91,1085491220087267537),(92,616567590146571189319584022696),(96,2951834874649078054929),(97,28110587807869520008265734),(98,1094496220117393614),(106,1058470171273437386),(112,70373106745400),(113,9187564043775399035049),(117,7583834172),(121,11437373171306787553299),(126,118477903405421912725274630),(127,100615582834826),(135,1288072926217814033),(140,12618009843415447429145),(141,12618090910408166268998),(145,1072082975572320985181528924174),(146,117277610995353481179004945),(149,72846451650959024357851345),(150,576519582752784426),(152,64684394249830393398640666),(156,1116998272919207993),(157,4722776346173823598621),(163,1824007880823758854),(165,66526963794000),(166,222853085496267777941774155791),(167,3440768),(168,38884361254306546582189319241108791346),(169,16107962497),(171,2914837795464362057750),(174,601708682713224841146840694966),(176,16644964481),(177,34759827421229969580310534),(180,3383424),(181,1080965625059213377),(184,2951834876848101343246),(185,9150449851754554531870),(186,58035302359057819451506838),(189,66524816007216),(190,121508719665298),(194,1288046537603203086),(195,157232243359766),(196,157232243359758),(197,157232243326990),(198,287236849679589279340117229610),(199,1013415479542808592),(200,2914837795464362057753),(201,11437499272096353927190),(202,75264524642109967228846280),(208,1080990366620844071),(213,963876435344416913),(227,67707778863162673264296087),(230,911232676960712175905661231149),(232,222104838832168),(239,9187564032779678744752),(240,13208413748962376736809),(243,3800263490556664102922),(244,1094493471136538771),(251,157240564899854),(257,4722803382065238892573),(259,66499000698567076326113426),(263,846816880043695580120248672326),(264,9150666047622251814967),(266,157232243326993),(267,10552519497145680912406),(269,539804123670973337397513936918),(275,2596413366571885129873384861286418),(279,13355924648406880313355),(281,4722884447410435317786),(287,9187564045424129581225),(298,34758794281953104282984462),(299,1121528813870252205),(301,8523382168583667310797),(302,1540279456911474758),(320,75264118786712700137881800),(322,9150449853955188408377),(341,3357676757270472679438),(343,34456525915544701768908806),(355,34456525938062699905761286),(360,864777993632219166),(362,73450877631245545411035336),(363,9187577560622870315190),(365,72846082648518057325363356),(367,7674777888648294695046),(383,557138303620693416452764680206),(398,1396182408629731369),(400,11806492703664504217625),(415,11585257898659702857778),(421,1414189110893436978),(435,2250764014361208225820),(449,70373106712624),(450,1585337444088873040),(457,120410617757789),(463,1585329197751664657),(467,7583834168),(470,12027736552154121953286),(476,1558296054712582170),(481,100953275899579284265820174),(483,1837521980254421017),(488,12175256457150223441930),(491,316946805495342236874246856718),(496,8855446081008154804368),(497,75264487717090024878432391),(498,96722109214379864847237176),(500,1558296054712647754),(501,8855419042361449373723),(503,1585337444088905808),(505,1540279456911376406),(515,157232243359761),(521,8855419053355559501905),(523,8634067138824709456076),(526,1837521980254511180),(539,1540278906820018198),(540,16108069005),(541,747786514375157185347024453646),(547,1504246261309063238),(548,1504246261309063182),(549,1504246261309030414),(550,1504245711217672206),(553,544759813907237043329574289551),(566,616566985831266862540575596744),(568,38688024570136484206845966),(569,8892299034010014261387),(577,116562259992721),(582,123709286916241),(585,1094498969366208720),(586,132505379938449),(589,86446461225662594499076155),(592,981871040697942032),(596,936862535235281035),(600,846853145309220564801958363154),(603,9003105598140916899991),(612,1103514964244193426),(629,972895731307700371),(632,38689205310399632579715103),(634,1540279456911474710),(635,1558295504352788506),(636,124523824041332732282282032),(637,70370824732686),(644,968389381894357081),(652,1855545175393804336),(655,972895730905047175),(656,216193674915266574),(658,9187564034978970435768),(659,38688024556625685324677134),(660,927827844632526872),(664,73450766923757856256327884),(668,9187568552323835166893),(671,123709622419609),(673,576490992228941846),(674,132502963167313),(679,986407080079843475),(681,1085493967993495686),(682,4722803382067117940761),(685,2066283061724846407694),(686,708174245141695362744783208470),(687,576491542320398358),(688,4722911466257004249113),(690,124528251687765581851271193),(691,1085496716772851885),(693,15100780560),(701,8276094666766743728559593160433693),(702,62266542610603334072262678),(709,576527280542253112),(710,3539072),(711,3408000),(712,96722330575308749361905720),(713,3023201),(716,38689205305894379926560790),(717,9187568539678377894089),(718,3473536),(719,38689205310393581507395606),(720,8707921672962785812686),(721,3506304),(722,972895730904850567),(723,576493191252230170),(724,3247018808627060531226),(725,70370824765462),(728,1504253408134668358),(729,6774587279018832520536411041497158),(730,846849518089030855946956030024),(731,70375254458448),(732,8080642294215360282803),(733,1504246261309030431),(753,73450877604221746274427030),(763,34456489031063754745643026),(764,4722884455657577693222),(765,70375254491224),(768,891425031574052344718489354278),(776,8892344070006086434985),(782,1080950231963402264),(783,1585388573460013136),(793,576524531696156754),(794,581900130225998084409697632270),(802,1058458625931436205),(803,8560329705974331482318),(809,4464621025927824416824),(810,12322934001327489499150),(812,1080977173152120881),(824,576522881690370096),(830,9187573052623585460403),(835,436884901674221593),(840,1085487920612253835),(841,112443752355270242096021554),(845,9150512907648506642489),(849,65289927304997659861041304),(850,9187491979034602627275),(851,972895730301067417),(864,1288059732078313497),(865,10552519497145680912398),(866,544997684231667760),(868,1441218405574451217),(869,62128917250127),(872,213856219643910),(873,8486466158039661658246),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,3449143),(882,3837386676579871416342),(883,3514655),(884,3547451),(885,75263602214811197378969750),(886,282282671486287045049480110094),(888,218256548134952),(889,3350797),(890,75264598429080764441837767),(891,3514641),(892,3547409),(893,133605495578802),(895,3514649),(896,12987084341976249262157),(897,1121529912375025817),(898,12618117929806504124441),(899,3383583),(903,1121530462063755417),(904,3547423),(905,66497856824778177679360139),(906,3187043),(907,3187015),(908,252559415051268887885484711942),(909,3186987),(910,990912328437547147),(914,218258695880776),(917,4722659249833994698766),(918,111225898279994890541080593),(920,4169401058206027399182),(922,3547439),(924,91282533294887394091450382),(925,7626502960197297506168624367894600),(927,3318087),(928,3383607),(929,5050894460773731803735194545209366),(930,1121529912375288001),(933,3547447),(936,9150593972441799458873),(937,576493741612089370),(939,1612345298024710199),(941,911196412064140109638250856502),(943,10551803352778528759833),(944,1288077325875011610),(946,66526963761232),(948,9187573055923462799541),(949,2892097),(950,4169401058206027079702),(951,3318091),(952,12765583798203610259485),(953,222656742391880),(954,4722762847470307696671),(955,38690090848689662831632432),(956,224306009833544),(957,1013428677374484683),(959,571996610502389208820623958154),(961,3187019),(962,73450582442805770187129014),(964,4722884429266077171738),(965,170976138706966),(966,1932092074401251350),(967,576519580202524722),(968,3514703),(970,1085484072322023622),(972,3187027),(974,1589819052812550214),(975,15100682369),(976,3449175),(978,3514711),(980,18136064199188363872485390),(981,1292583126337929242),(982,70374046031898),(983,576524531696025650),(984,3514715),(985,35738087718941),(986,3431499767861029175324),(988,74962293200719307437859016),(990,542278793643060787966204633110),(992,576514084724932637),(993,74962293200719307437867208),(995,4722884455657577725994),(996,70371965747238),(998,75264524642109967430238414),(999,2744448),(1001,11585073225236054728730),(1005,33853797224871843798065196),(1008,3416427),(1010,576517380843634702),(1015,11806492703664504242205),(1017,3481969),(1018,927847086958313494),(1021,1504315534903877706),(1022,1094495670428459155),(1023,3449203),(1025,7416487435122425118868),(1026,9003105606939157643476),(1029,132505983885488),(1031,3449209),(1032,11437526317884045189170),(1034,576517380843585550),(1035,1441218405574565905),(1036,8486488679886492393677),(1037,767595368392434643754484768818),(1038,1639370192847331371),(1039,132502963200105),(1040,576514084724908058),(1041,576493741612023834),(1042,4722659247633830428689),(1043,1950089428668399638),(1044,10551947485560401289245),(1052,1085497266461343889),(1066,1288061931101593614),(1073,1117016410699268112),(1077,6862900449929091866651),(1080,70375254491216),(1083,8486340030308973068315),(1092,963870386419859479),(1093,1360149214235279398),(1098,1080950781652107279),(1104,972895731106586825),(1114,9150593984536695742522),(1131,1117025214175879373),(1137,2066283055127776673814),(1140,8043744286519219970071),(1141,599230686903766729117231874070),(1143,1080943083996586040),(1144,1117015867252736089),(1155,599233709661082659456545456166),(1170,1094495120471548102),(1171,594278924532700649603031285774),(1172,105562780868657),(1173,12322934001327489499206),(1174,14832836817),(1175,113813010628689),(1176,113813011112078),(1177,1612416773058781282),(1178,1360149212691685393),(1179,2629919),(1180,1085494517749383337),(1181,3088695),(1182,4722659249832853717009),(1183,576504185093275665),(1184,1288079525166702614),(1185,216195873938522126),(1186,1058459725644046478),(1187,3547457),(1188,2941215),(1189,436884901942657053),(1190,3088705),(1191,1121528812863414441),(1192,8264979067335235330075),(1193,1094503917638443206),(1194,119311441690777),(1195,3383599),(1196,12986944725439260139551),(1197,8855364983771751915550),(1198,8486484160886587252763),(1199,2892063),(1200,70374046031894),(1201,66528037314615),(1202,14315218372491477352488),(1203,2066283061724846432270),(1204,4722884429816101527578),(1205,38690090853206458142302296),(1206,576527279736946744),(1207,1058466873409683663),(1208,38689205292379182997913622),(1209,116008879734918),(1211,3383611),(1212,8855148803293056737310),(1213,3099395317540793450536),(1214,216195873938554894),(1215,3481959),(1216,1080943082386235480),(1217,1053963273782313099),(1218,1094495670428688586),(1219,972895730972352647),(1220,119311240405195),(1221,977397681265098894),(1222,9187446939189165613191),(1223,954876934080757899),(1224,1292565532004139034),(1225,4021867631414115401768),(1226,1094503917570711699),(1227,1360143716006101034),(1228,189172077151043598),(1229,1094503917571219660),(1230,175929444278328),(1231,2482463),(1232,113813010046991),(1233,8855301932278463569979),(1234,114363101986887),(1235,576509136654090262),(1236,9187577554025263595719),(1237,1040450275608043655),(1238,1288079525166702606),(1239,1360145915297792014),(1240,708163969013848120577982390350),(1241,1121529913448865973),(1242,10552519497144875606038),(1243,1094477525801844870),(1244,1013423728900579470),(1245,11437526296992653131814),(1246,136355885252793),(1247,118211527385238),(1248,8670956116774760267930),(1249,10552519508142810456086),(1250,216195873938522129),(1251,2629947),(1252,14905261979072161218600),(1253,4169432588351825379376),(1254,1040449725315334286),(1255,1121523864993988761),(1256,3514721),(1257,3481935),(1258,70373106712593),(1259,886437913989574825051809439842),(1260,1441257438237392944),(1261,120407060603014),(1262,2892123),(1263,69520835551190740497858602),(1264,3416379),(1265,3247018808625449877526),(1266,576510784042164246),(1267,981890832175677464),(1268,1013431426891784399),(1269,1040449725382910154),(1270,990912329109119178),(1271,3481903),(1272,1396217593001721878),(1273,123709286916303),(1274,1630427866859126843),(1275,157235464626198),(1276,4169401059854355226653),(1277,2629943),(1278,9187564044875917443254),(1279,777500098112323837167787278395),(1280,1292563332980850710),(1281,3800277003554032631822),(1282,1292581477405999126),(1283,963857191877664907),(1284,1292563883072307222),(1285,576510784042164238),(1286,70373106745392),(1287,1121528812863496361),(1288,38689205292379182997913614),(1289,9150593984536427307062),(1290,213310893555784),(1291,120960977133715),(1292,1121515068766822581),(1293,194067023839246),(1294,96723215973969597569703984),(1295,15100796952),(1296,98416693690502),(1297,1094504467595583658),(1298,4722659249833994665998),(1299,1121529364297031849),(1300,4722830402015615115286),(1301,3416411),(1302,11437233557518913028111),(1303,986403230782185611),(1304,136904835915888),(1305,136904834941030),(1306,968388282987126926),(1307,1585337444088905816),(1308,2744607),(1309,2951834874649078087697),(1310,2914878330061172637727),(1311,133605831188693),(1312,175926223011888),(1313,990912328639283339),(1314,102265050898493),(1315,15100797057),(1316,1360118426768850985),(1317,8633787858466026315806),(1319,8265123215508995563547),(1320,72846340956976084891861126),(1321,15975456864322124505102),(1322,8523382168583599734931),(1323,132505111175335),(1324,9150670557278186635437),(1325,8892344074404670046384),(1326,72543814295617704243101838),(1327,131957301846188),(1328,1040445877024571527),(1329,1441222253865271313),(1330,864792845160382608),(1331,927847086958313487),(1332,1035947773277192231),(1333,113812742193233),(1334,1508776250423607376),(1335,17833685210871661313736710),(1336,1918659564040838266886),(1337,3947837442596651810822),(1338,1318502717786347765769675554766854),(1339,3416435),(1340,1360145915297710094),(1341,8264825958692135837751),(1342,1630414672786972770),(1343,936862532081139847),(1344,1116976274834137143),(1345,38688024574646132289126426),(1346,1117021362931564587),(1347,75264524637605818181296335),(1348,8080448617439472869519),(1349,132505379938511),(1350,8966176086696251818199),(1351,11585073224686030372890),(1352,129207784136843),(1353,1058466322848465038),(1354,129207784038539),(1355,792356587177400500632945508400),(1356,13577348635934461796369),(1357,708176662587380121594640662619),(1358,968390482009923719),(1359,986406529451647123),(1360,9187564045425672847533),(1361,3481963),(1362,1103514963975757970),(1363,8486466157489234174016),(1364,1117026313418776754),(1365,9187559539076192723097),(1366,1085491220020134095),(1367,1058466323049865370),(1368,131951059542065),(1369,8523382166934332252302),(1370,36271648864101102483046444),(1371,7969961830324536705174),(1372,1035927979517337616),(1373,8302003220902328230038),(1374,1094495120404332698),(1375,3449191),(1376,1040449725315760270),(1377,8966131050149953347719),(1378,114363102093451),(1379,1585329197751697425),(1380,8929282601297611768013),(1381,995413729243398294),(1382,995413729243439254),(1383,968388282987135177),(1384,9187491979033998622920),(1385,118211594494102),(1386,120410617782426),(1387,9150670557827942711496),(1388,123709622509772),(1389,968389382498336903),(1390,747746613439941906456316837930),(1391,8892393616749014556841),(1392,136904298930380),(1393,864793390217691179),(1395,1121529363693240532),(1396,123709890977992),(1397,316947108612173293829388427302),(1398,9187573043827760636039),(1399,8634112159971199967296),(1400,8670987649120252543115),(1401,136903694032953),(1402,2351232),(1403,9187577558973267247304),(1404,233649442471950),(1405,1085491219147604166),(1406,132506252378321),(1407,576477796478664718),(1408,91276076344431220690870286),(1409,34456636623030742931537938),(1410,1094495120471548054),(1411,968386083359498375),(1412,133605831123122),(1413,1094498968963555482),(1414,1058466322915647686),(1415,2629760),(1416,1117024664621220021),(1417,819734300642762767),(1418,576519580135342106),(1419,1585333595798102089),(1420,1288077324264357913),(1421,11437373169657520209951),(1422,10588822942266880737311),(1423,1058466323519627468),(1424,2914918868503522131982),(1425,4169401059855831392281),(1426,127007620407462),(1427,1099011915513651410),(1428,1292566082363932698),(1429,1121520016703504534),(1430,8634058125027579117706),(1431,130307833176236),(1432,1085497268072095913),(1433,70730278001254769113022668),(1434,1121528813870252208),(1435,38689205292383034577305622),(1436,931027632500442595834974445593),(1437,9187564043226247192749),(1438,1085496168627806416),(1439,34759827313132582266462237),(1440,1040449725517127830),(1441,7674777888648898789520),(1442,1013415479811244048),(1443,15827824379233628250182),(1444,1085497818096238760),(1445,4722911482202137485337),(1446,12765664862997775466522),(1447,71637378225854510466957447),(1448,1085494518957400233),(1449,136905439715529),(1450,9150638968851158327395),(1451,75264598469620858474914005),(1452,1532033),(1453,9187564045425673248975),(1454,123709823844433),(1455,73148683042801838890008711),(1456,9187577559523492823249),(1457,1288077325875011598),(1458,102266125508755),(1459,6863008549520195027115),(1460,15100780568),(1461,1058459725509836934),(1462,1013427576856035351),(1463,1504313881341321230),(1464,104576031409769848825667615),(1465,8301746486032659988614),(1466,118761685926023),(1467,114363102478471),(1468,968389382498762887),(1469,86446498006573944232435766),(1470,1085491219147604103),(1471,8486475169637500305608),(1472,1585329197751697487),(1473,8486466158589753508040),(1474,13577312604388260962369),(1475,75264635363109005894017224),(1476,1121520017039089872),(1477,195614173428622344027323490319),(1478,91282754872004460325158926),(1479,130307229155533),(1480,4317051569790144544820),(1481,13208413754460270772294),(1482,8892321555856307388570),(1483,1121523315976634537),(1484,9187577560622870356153),(1485,1121523315976364201),(1486,1121529913046130869),(1487,73450914556265487358607560),(1488,8560329705974331457736),(1489,1040455772629557383),(1490,1121530463808970968),(1491,2176931996571665670161),(1492,11585037213481465954335),(1493,792375319292005981896594251817),(1494,1058470171944542347),(1495,38688024552122085697331214),(1496,1540347076943732806),(1498,1121529911972389045),(1499,1121528814205788361),(1500,1058466873409683661),(1501,1117026313418997970),(1502,70730683825120790760251596),(1503,75264118786712700272099528),(1504,1035945575932190859),(1505,1121530461929537689),(1506,986403780672577675),(1507,1504245711217672223),(1508,8966171583096624423118),(1509,837769598262943890),(1510,216193674915266577),(1511,8707921672962785788108),(1512,66194370797589734380724246),(1513,8670983144970466771151),(1514,1040450275608510671),(1515,1121528814205984976),(1516,1288072926217846801),(1517,1441214007528054809),(1519,1085496168627699916),(1520,129206643695786),(1521,1842020078430904330),(1522,15090724729618677481482),(1523,9187573055923462799573),(1524,75263639076759851607670918),(1525,3506368),(1527,16107700273),(1528,4206335084793312657414),(1529,4464621029226359300152),(1530,9187568539678109270162),(1531,127558852591655),(1532,299601136654793800023653040134),(1533,9187564044875917402320),(1534,1080950776350081054),(1535,9187573047126564462797),(1536,8560329700476840362167),(1537,1040449725516931207),(1538,9187573055923462873301),(1539,355825057190371350),(1540,1080987069696835665),(1541,73148535450834849361936523),(1542,8264852984138190503958),(1543,1080993118353596618),(1544,8966198612941531087050),(1545,1080993118353457354),(1546,97315369525304),(1547,31736405927919789812039686),(1548,1035934026898915352),(1549,1288131758613823502),(1550,1117026313418735794),(1551,1040450275608494287),(1552,5050921703014773378821449644900497),(1553,968358042658816138),(1554,30830486416546749686562822),(1555,120960977616923),(1556,8855495625552529318092),(1557,118211594018951),(1558,14462706768234112671750),(1559,9187573055923462873261),(1560,12322933991431280402446),(1561,36271648864106050285371436),(1562,4132561606655254822952),(1563,9187573055923462529205),(1564,8929206035155875692742),(1565,1085494518957662409),(1566,1121523865665069209),(1567,75264524642103368145567896),(1568,12617969311017995788313),(1569,8966203116541158547657),(1570,113813212414094),(1571,132506990485680),(1572,9150679564477508780242),(1573,8301976199303757561872),(1574,1094504467595583690),(1575,12987084355170791555159),(1576,127558852821063),(1577,936862535235387531),(1578,1085496717980950733),(1579,8855473096552094556231),(1580,1585329197751664719),(1581,118207567044679),(1582,175929444278332),(1583,1090001416650145997),(1584,10537345040),(1585,8892371093253520957623),(1586,8966176086146227085451),(1587,127008761258150),(1588,136355885252797),(1589,73450951463264434129682638),(1590,1040450275608019079),(1591,8929206034605582499975),(1592,1013430876934611147),(1593,118207768879242),(1594,8929215044004330766538),(1595,235301998436383),(1596,1932106369059192911),(1597,7342514559495806952394095774220328),(1598,74962330121229603585056975),(1599,1085496168560730313),(1600,1666466566462398514),(1601,120960977158219),(1602,121510733349021),(1603,1067469673812541582),(1604,181974812164168),(1605,9039999095636198351046),(1606,13651113095329265180691),(1607,1044962122311057576),(1608,1121530462130610327),(1609,1121523315238314134),(1610,9187568552323835429075),(1611,9187573052624995147992),(1612,1058466323184050376),(1613,1085496718383489169),(1614,12618090908207934595091),(1615,1085496717980852429),(1616,1121528814004502732),(1617,9187568552322828763340),(1618,136903762043084),(1619,8670987640872774353051),(1620,1121523315976560841),(1621,1040450275608289415),(1622,8560329705974532849870),(1623,136903761952921),(1625,1121529363693281496),(1626,9187568552323835470040),(1627,1121528812863561843),(1628,2213875024314985848846),(1629,770136429081837582),(1630,157240296464398),(1631,8670987641972487307402),(1632,1121523865061171353),(1633,1094495670428213395),(1634,1121528813870399704),(1636,72544220164525770350887084),(1637,8892389113699075989684),(1638,8043600154838469697559),(1639,1612416766616059942),(1640,108208048433055081739894822),(1641,1121529912375042229),(1642,614085966046773530726624919602),(1643,864788446711185552),(1644,1121520016703463627),(1645,8929210537655454359691),(1646,9187523510829668040886),(1647,1094498968963309715),(1648,1085496168560664777),(1649,75264598474127206478651599),(1650,9150422813657874776121),(1651,1288072927828500505),(1652,130306826453197),(1653,986403230916870298),(1654,8043708259925788049435),(1655,1085497268139303115),(1656,2029331020185201745934),(1657,9187573052624927908041),(1658,195166803951656),(1659,1085497818096500936),(1660,1044962122311327951),(1661,8486479672687237652682),(1662,1058466323519676623),(1663,8929237562002467578061),(1664,1058462474557808840),(1665,1058470170803519626),(1666,1094498968694907027),(1667,1058459725174284427),(1668,70730204155715732508393486),(1669,113809252556943),(1670,32039633624114613744893962),(1671,1103511116020621519),(1673,128657490829387),(1674,986399382491603098),(1675,128657491869771),(1677,114363102224523),(1678,1058470171206344843),(1679,1040445877025063113),(1680,67706561197879582607532058),(1681,6287829244992428595538186706436102),(1682,109415461452963107158966287),(1683,100066833784975),(1684,9150666030035837517881),(1685,127006881923177),(1686,1099011914909573335),(1687,9150666047629634240600),(1688,1094493471136735379),(1689,1121529913046376658),(1690,1121529913046393045),(1691,1094495119531794579),(1692,1085496168627699915),(1693,9187564043225576104141),(1694,1058460275534569670),(1695,594273485620954057567325380634),(1696,9187564044874642219212),(1697,1085485721589465289),(1698,8855148803290908991518),(1699,9187573055923731357912),(1700,1121529913046425813),(1701,8855301933380122583070),(1702,1008919576832638991),(1703,10551947485560669921311),(1704,121510196502728),(1705,1121528812594897041),(1706,1080977170870697999),(1707,1044962120432017543),(1708,1044962121035997319),(1709,1089990971155439762),(1710,124527033950455139498917953),(1711,1044962120431968425),(1712,9150666051479267909830),(1713,1121523315305160857),(1714,100067437764751),(1715,12618036865563303231567),(1716,1121530463137489065),(1717,67707483715243749881798795),(1718,8929210537655118545042),(1719,936862535436583047),(1720,12618090910408166268950),(1722,911198831170329078187952701488),(1723,1058470170803470504),(1724,986402131270672523),(1725,1121523864255864985),(1726,1085495068377948360),(1727,136904768684225),(1728,8855365002463449587776),(1729,1121523865665241272),(1730,75264598447103409489789108),(1731,70730278001255868154872008),(1733,1121529913650462901),(1734,9187573052624592257192),(1735,8966103982366392066137),(1736,9187568552323835470024),(1737,9187519003930767540431),(1738,1612413468148555814),(1740,74962367014719950362837190),(1741,116008611299462),(1742,116009685147786),(1743,8043618172539943247899),(1744,32038674276311596202786826),(1745,1013428126947156118),(1746,7600923335263932358715),(1747,1116992773347090489),(1748,9187564043226247004313),(1749,1094503917571096746),(1750,968387729405624455),(1751,1842004685268148230),(1752,213309618290737),(1753,1824007878944710662),(1754,123709890822301),(1756,222105711312945),(1757,133605831155925),(1758,1094503917571219669),(1759,981904030141407378),(1760,35738087563281),(1761,12654903332112488210463),(1762,32039412254177976394047494),(1763,120960977551507),(1764,9187564045425740357849),(1765,124528251687765581784162329),(1766,576519580202524698),(1767,73450914551754191149842636),(1768,1121529913046163637),(1769,4868347819558284353864306998370330),(1770,1040448076048335047),(1771,67707852753721205614714937),(1772,15100780673),(1773,968388282986668167),(1774,118209782145162),(1775,8043645190834743615543),(1776,8080651300866537078923),(1777,13651113095330338922551),(1778,1085481323207401670),(1779,1121523865061097589),(1780,8966176092743297212554),(1781,1040450275608436886),(1782,83022926962826),(1783,98416425255046),(1784,986402131404865678),(1785,1094498968695120058),(1786,8966135548799832473746),(1787,8043618185727237677083),(1788,1094498968963571890),(1789,1094498968963571893),(1790,130875075275209289555501070),(1791,73450582456316567458594962),(1792,1040455772025569414),(1793,86445797025779051504599071),(1794,8966131047950527881366),(1795,8892339564757392293904),(1796,8265082711149896015921),(1797,96723216235200369813626940),(1798,1040450824827379878),(1799,13577380161132188794945),(1800,1040455773166624934),(1801,1612398074918617126),(1802,1040449725651321031),(1803,8966113033551817031834),(1804,8523413693780991590534),(1805,8966153565948462940307),(1806,117276946628805965713432614),(1807,2974055),(1808,4722830397065933545483),(1809,164380478373928),(1810,133605830647955),(1811,1612345298024603689),(1812,11437499272096421175334),(1813,977399330801049742),(1814,1044962121573064870),(1815,1121528813870227632),(1816,1094492921246458006),(1817,8966135551550423122054),(1818,1035951071812124711),(1819,1085496166949920910),(1820,1121528813870399654),(1822,8892384612847355068593),(1823,9187564043773251289260),(1824,1049465171377447046),(1825,1035947225669755014),(1826,1094498968694874259),(1827,8634112156672665083962),(1828,129207784546474),(1829,113260302041103),(1830,8634112154473641828406),(1831,12322888959833724805134),(1832,11142315362309506523184),(1833,3539136),(1834,2744512),(1835,12617969311018801094687),(1836,14905446625006609326090),(1837,7600896314770914394139),(1838,8855274911783164182555),(1839,8264843959344266731547),(1841,1085496717980573866),(1842,1288116360685477914),(1843,5276160663333187805215),(1844,1094503917571063974),(1845,475423984420481293670821388302),(1846,1013424829016571953),(1847,66526963753040),(1848,1094503917638443174),(1849,995415378779332754),(1850,65893541407852058580328512),(1851,123159933321309),(1852,4722776358268451414041),(1853,9150566928848098377817),(1854,1085495068646342832),(1855,104576326557677776622018591),(1856,224308023312483),(1857,12322906976431257542726),(1858,1499200),(1859,1950129011757932561),(1862,70373106507793),(1863,13577348635934797389872),(1864,1085494518957547689),(1867,1121528814205984944),(1869,1085491220020134100),(1872,8486430102296889712670),(1876,1630362445917470779),(1878,65894353330339971014918343),(1882,8892398125847945208020),(1883,1121524415823773900),(1884,972895730301067431),(1885,1058466322915647630),(1886,8560262128886417915934),(1887,16644833409),(1889,9150422813659485626426),(1890,1117024664621293736),(1892,8597218685024632193230),(1893,134704335896755),(1896,1085491219281461263),(1897,1121528814071316649),(1898,1121514518809747640),(1899,8560298174177856389209),(1900,12281397278),(1901,927841589400092687),(1902,1013431426891849943),(1903,1008925627905581208),(1905,15717659162145441464860687),(1906,13208386729564038815782),(1907,1058466322848104590),(1909,113259362132049),(1910,13208337187767973437495),(1911,75264561576121164908560528),(1912,126457662332999),(1914,9150666051479267508390),(1915,136354877808745),(1916,1062978719843827884),(1917,8966180598543021457585),(1920,1080993118353195178),(1921,8671005660219421343883),(1922,986402128183541899),(1926,6715326496793754263686),(1929,134706416476340),(1930,1094495120471548039),(1931,15089576277628300705802),(1932,1058466323049701515),(1933,136903225057464),(1934,1085481873164337325),(1935,1080950781651591198),(1937,71032878391039350506381512),(1939,11437499272096421175318),(1940,136901614297260),(1941,1094495120404078731),(1946,1035941176207327271),(1949,9187564043226314096808),(1952,1053944579600334891),(1956,68009752131211539372023942),(1958,7896044219949998620695),(1959,8486186851288941322263),(1961,3948013095078022340625),(1962,1117019163639873575),(1963,1288079525166702609),(1964,1085495067438088337),(1965,1094495120403939478),(1966,1094502817254269082),(1968,11437373169657520111647),(1969,747734221765796387574675292166),(1975,11806492703664571342873),(1977,1121523315305357481),(1980,355810761391726614),(1983,131954281414705),(1987,9150688561780017922200),(1991,91284894117785883143143462),(1992,1080993118353178669),(1993,747746613329252432615513079848),(1994,1058466322915647503),(1995,114363102445583),(1996,1040445877024596103),(1997,1914089222441812010),(1998,1058466873409659027),(1999,113813010571345),(2000,1040450275608486038),(2001,1058466322915647623),(2003,1751932692720738310),(2004,8892389113150192607367),(2005,1121530463808970936),(2007,72846304049984285953097870),(2008,1085497267669303441),(2009,436884902009831455),(2010,1085496716705767594),(2011,1085496717511073962),(2012,9187573055923462774873),(2013,616566985978840816230501834956),(2014,8966135553199758000274),(2018,8486515704233438339277),(2020,1121529912375124149),(2021,1751930493697449994),(2022,279803768429039432424491483185),(2025,1013430876934668495),(2026,15089729419809256800296),(2030,1121528814205984849),(2031,1612416773058781222),(2034,1085495067438227601),(2035,767614100285683726121861111835),(2036,17833574498879822037737478),(2037,59822521789457141373682874577469112358),(2039,7504788693721075031186426613301288),(2040,8195009592078595304595239553302568),(2041,222653185146895),(2045,1085495068646301872),(2052,1639371844329496620),(2054,936862535235256395),(2055,1044962121707233446),(2057,1010267275345448851108805279782),(2058,7261399777570449922909246547361830),(2059,1013430876397731993),(2060,1288079526509109279),(2061,2398310943702980378639),(2062,1360130521396756497),(2063,9150404801458388541468),(2066,3209985700644520189978),(2068,13208332681419566997559),(2070,1121528813870096557),(2072,702640708787601423),(2073,1824007878944710671),(2075,1121528812259319953),(2077,1085496717980688557),(2078,1288077327485624345),(2079,8707921672962383143112),(2081,32039965665507386935296006),(2082,9150404794861318774800),(2083,96723215973965199523192892),(2087,11142108172536653242382),(2088,1121528813870317752),(2089,240186664156269352916145717279),(2091,134702188298408),(2093,986374640459923590),(2097,195167676432433),(2098,8302021240799134081227),(2100,111829881506892948957519927),(2101,1058470171474722986),(2103,8670983143871089336523),(2104,72846304000435343800713398),(2106,13208386729564038815799),(2107,1008912429671514140),(2111,74962256293718160368271494),(2113,1080992565912535083),(2114,1288149352678932494),(2115,927843788423381007),(2118,9150512885652569923662),(2119,9150566947541339070491),(2120,9150422813660022513722),(2121,1094503917571096749),(2122,837748699420680207),(2123,136349643186265),(2124,981890832175677456),(2126,117657945514073),(2128,927847636714889231),(2129,8670987648569691291786),(2131,1117026313419038930),(2132,119859249930267),(2134,9663930383),(2135,74962256293718162583183510),(2136,8117414155483744403483),(2139,9150593986187239162008),(2140,8117553796212875042955),(2141,113257281757265),(2142,15704997931),(2143,1058470170803527819),(2145,8523373161384681005198),(2147,8523368657783106977930),(2148,1085496168560468137),(2149,596757829619378413292138127536),(2152,126457193234599),(2153,869296992932020240),(2155,1040455771018895529),(2156,7896044216647773003834),(2158,1288079523287638033),(2159,1288149350799868048),(2160,8855504637700055998634),(2161,123159664599129),(2163,15052930516600733884422),(2164,1058460275534078091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219444c90a91631 0xdcc5f586e701b3 0x147a010c02111e6 0xdec01040db8a66) (w 0x29144ec402181b6 0x1a945bb41218372 0x49e1bb80210b82 0x5e62c28a450711)) (q (w 0x39b40498d6f15a1 0x2c3c09041ed9562 0xcc7e281ed0046 0x36c74283770042) (w 0x251c0bc412186e6 0x7b4011858d024e 0xddc01080331f8a 0x49e1b980db1d0a))) (q (q (w 0x99c0bcd0ad1131 0x163409883430e6a 0xe240da813302a2 0x137468782070ada) (w 0x2ba4570839b15ee 0x3f140f6837b0046 0x3a141bb80210066 0x4841b9800701b6)) (q (w 0x8c587812708fe 0x3f147dd412186e6 0x4847d48a87155a 0xcc06d83770042) (w 0x36e40c8d408043 0x4860198b770816 0x248485e87c71231 0x9453f41279226)))) (q (q (q (w 0xdcc01181268263 0x2ddc20583ed06ee 0x4842e78d490066 0xce0198b770816) (w 0x23fc44c8e7910c9 0x220c2aa88b68243 0xdcc011884f1172 0xcc1bd81210042)) (q (w 0x8c1bb88f30076 0x72a019c02106e6 0x36b46ed853b0132 0xdcc019851f0226) (w 0x329428f40338042 0x242a093c03308f6 0x16dc4854151a13a 0x117c093803b02a2))) (q (q (w 0x841b980230066 0x1ae42f689808067 0xee287830b1d96 0x1cd40ed90ad04d1) (w 0xdec4bc858d0076 0x2ac41b9802306ee 0xf8c28f811315b6 0x8c2db80330042)) (q (w 0xf8c28f850f06e6 0x8c0b580330042 0x36b201dc03306e6 0x5ae04981278226) (w 0xcc010803b07c6 0xef40198a5c8077 0x72e0b580210a3e 0x3a1c0f6c3731ca5))))) (q (q (q (q (w 0x20f40e58099111a 0xec1b9802302d6 0xcc01083e30042 0xe7c46840219d0a) (w 0x272a019c8cb106a 0x44c56d403b84fa 0x103c68d863082d7 0x7e6868850a8397)) (q (w 0xbe613e87770ec9 0x2dd217ec39d1ccd 0x14543294305a14e 0xed624481308713) (w 0x41aa1f1d0e10c5d 0x10be0ed822118ce 0xe6c1ec8c8b1875 0x2e941cd8cf317be))) (q (q (w 0x180c7178ca517ce 0x349c0158dac88fb 0xe6a24ece111c32 0x12dc35d44e7988a) (w 0x12de25a86950a0e 0x3ed420085670475 0x183c071453d88f6 0x14b425a8b7e81c7)) (q (w 0x22845bf4541872e 0x13040858b408c27 0x430c04c80970016 0x42e1dd84e68133) (w 0x42a273c9dd07d1 0x141231ecbd5096a 0x1bd428246b19352 0x1e12366cca50736)))) (q (q (q (w 0x1432367c5050bc2 0x1a0434285e10196 0x1b3c2f08d048dfb 0x1b3e37e86af0a0a) (w 0x3fa237ec2b11f79 0xc7c504471f8642 0x2b1a360c0e70d82 0x2f323b3c27f1436)) (q (w 0x1b54377477781ce 0x27bc5808ba68ddf 0x428a3c2c8550e1a 0x2a8c69247d1975a) (w 0x1de23fbc59d09f6 0x17ec2db857508c6 0x168c4e88701078e 0x9d4192838290c3))) (q (q (w 0x16ac05f84f6864b 0x13de2d187b1027e 0x1122450c2211285 0x15b41f6857314da) (w 0x187c2b448ed8ae2 0x5c438383ed0f76 0x187e47681330312 0xbca212c4251325)) (q (w 0x1d2c07385ab068a 0xc7c17a48ed8b1a 0x25d628d8c409237 0x11944c0c4f30895) (w 0xf4c3ed49a98d96 0x27661d98de49397 0x34f210cc2191abd 0xd142af447988f2)))))) (q (q (q (q (q (w 0xdfc01185ab01c2 0xdbe816836e93bb 0x1c9415084a50ced 0x30d43f487eb0da2) (w 0x92c10486510c7e 0x1f241e7804d002e 0x163439a8ee504d6 0x163c53b859d12fe)) (q (w 0x92e2e2812d0842 0xa8613d81b91055 0x170474d84b50c25 0xe5c23944a5955a) (w 0x19462428c1e8c27 0x43a392c7cf1d05 0x373a1e1c07f0786 0x24823f5c5cd18aa))) (q (q (w 0x15dc50a4a099cd2 0x12dc1cd4a1b8aea 0x37e44904a4d994a 0x29b64cd8a8c94bb) (w 0x29fe418807f113d 0xe12172c33305c9 0x1f449346c78d8e 0x229471a883d01f2)) (q (w 0x13ec09a909495a3 0x2b6e27d90310b56 0x7747b0820504d1 0x1c344f7870b0dc6) (w 0x2c061b988ae95cb 0x39c4324b0f8046 0x244c13f8a029767 0x42f2501c07d123e)))) (q (q (q (w 0x7044324bdd96b2 0x21925f3c0231d7e 0x3e40768899034e 0x392a0d3cb0f0046) (w 0x22ba5f6c07908b6 0x226442389c501ce 0xdcc0d7804317ce 0x2ecc17949c58046)) (q (w 0x1f4133872f0dc6 0x30ee1c88022983f 0xdc46cf89910d85 0x217a4c8c02306ea) (w 0x307c03e827f12ce 0x1f44b388ae983f 0xdcc44c884717ce 0x310601181c3035e))) (q (q (w 0x2c3c44c8c1f108d 0x6bc0e18c410086 0x403260fc0230382 0x244c3728623073a) (w 0x2a8c59a85ed0c6e 0x1d1c2448fe51072 0x1f417988e7108e 0x259c0738079011e)) (q (w 0x2c3c75f81530046 0x2f74186833910ca 0x226475f89190532 0x1b9661d802306ea) (w 0x27f47d5867b0ba5 0x1c3c765850692cf 0x3e443288f30a76 0x244c02b80dd01ce))))) (q (q (q (q (w 0x2f741b986e512ce 0x3afc0a983710532 0x8c1ba8899161e 0x177470f86228dcb) (w 0x244c1ce83ed03ca 0x116c22c86370bda 0x122441c8fe5166a 0x23c03e88e7108e)) (q (w 0x2c3c44c86e500f2 0x2f740a989191d7e 0x188e01183751876 0x226403e81c3108d) (w 0x124c15e46e58046 0x10b4324839b03ae 0x259e63f8faf08b2 0xb0c00481c30135))) (q (q (w 0x7042a64aa386e6 0x2a8c249839b171e 0xdc41b9849d0052 0x2f2a551c02306ea) (w 0x10b416f8649000e 0x2a8c2f08afb0386 0xdd41b8837312ce 0x8c86486690cce)) (q (w 0x36d44c8464998fe 0xb0a551cae912cf 0x10b42a680d3130a 0x26446c3839919d2) (w 0x2a8c2e081c10376 0xa641b98c7f0c92 0xdc446183751132 0xaea324c6670046)))) (q (q (q (w 0x1ee44c881d51b8e 0x17041f381bb0c2a 0xdd444c829906e6 0x185601183711186) (w 0xaf415d80d31775 0x2cbc55181d7072e 0x19a432485cf0c2a 0x226414c83730cce)) (q (w 0x8c1b888c306ea 0x226405b8966857b 0x8c1b888c306ea 0x34c16140b78922) (w 0x37644c884171792 0x122c2428afd016e 0xdcc44c88c3057a 0x8c1ba83710532))) (q (q (w 0x9fc48f40b78086 0x2ecc15ec94301a7 0x8c0e081c3108e 0x2dc161c899161e) (w 0x30ec1ba86230dca 0x211a05bcbdd0046 0x4dc47142bd857a 0x20e412c81d8882f)) (q (w 0x239c4238295206e 0x3afc44c808f00fa 0xdd401142598046 0x27f44d985d28923) (w 0xfca30ac3730c06 0x2c941ce839b1f72 0xd42311c1db0bd2 0x1cd43a586e91fce))))))) (q (q (q (q (q (q (w 0x3b9440f86208c93 0xa9432487d70fce 0x24842e283711186 0x226448c8bdd0046) (w 0x192658781e50922 0x11244798df91a2d 0x2a2c03e88e71c9e 0x354c04e884708be)) (q (w 0x2c24769869703b2 0x3afc05b80230d06 0x17542e784911132 0x9ac6a990ac8f73) (w 0x1e4c34b873503b2 0x1ee43418b091da6 0x226475f80b717ba 0x173c58781e50922))) (q (q (w 0x1482324c6490baa 0x24823dcc86501ce 0xb943458697031a 0x2e9c43f87b901ae) (w 0x76403e8b591186 0xa4414a828d108e 0x8c0f2864904da 0x3afc48c80b717ba)) (q (w 0x2de2488899161e 0x1d2c3d086231ec1 0x30fc3f387e3061a 0x35ec31088f31112) (w 0x174c717863708fa 0x38f433286690b86 0xdcc30189fd0c2a 0x9644cc40d78046)))) (q (q (q (w 0x35c48980b703ca 0x39c5ee89191d7e 0x124444c8b0f10ca 0x4d4594875e831b) (w 0xdac1b688c310fe 0x6341ad8b0f0046 0x35c48980b710ca 0x3afc58784911132)) (q (w 0x211a0c6cbdd1232 0x1ea403e82e5837a 0x21fc479813501f2 0xb841b688c30e1e) (w 0x63419c835b06d6 0x35c48980b70046 0x226448c8ebf161e 0x230a170cbdd0922))) (q (q (w 0x101c43f813516b2 0x1b9c0de81b3108e 0xb8412c826b0e66 0x244c0f280b7031a) (w 0x2c3c248889901ae 0x2f7401189191d7e 0x79403e8cf0816f 0x6bc58788471132)) (q (w 0x35e011804317ce 0x1f409a80e70f51 0x2f9c0d7887f1132 0x63658780230376) (w 0x246212cc07d1971 0x2f7446182a518f6 0xf402a42e1961e 0xd14164806905c2))))) (q (q (q (q (w 0x63443f8c1f14de 0x1c243f08923063e 0x39c4cc818b03c6 0x230c44c827104ee) (w 0x271442380d7161e 0x6ec0e1804317ce 0x1b941b8864d17ba 0xf60118375016e)) (q (w 0x248202ac48508b1 0x17b47f240698d12 0x35e16a8920816f 0x127c2e1866f00d1) (w 0x5e45ee82c2831b 0xf40a981c3035e 0xc6c17a403d8046 0x378c49042c383ba))) (q (q (w 0x33643168c4d0b86 0x3bba16ac533171e 0x139426e8b891b26 0x1a2c16a8a4d0736) (w 0x35fc46186bb0c12 0x8c0e18371071e 0x3fba16ac5330086 0x2cfc3e9831106c6)) (q (w 0xbda170c135054a 0xaf601e82bd085e 0x1a5415e80d30f09 0xb8449085cd05ae) (w 0xdc416a88c311e6 0x278453b86e30586 0x39c0c587090e16 0x211c0bc887f1132)))) (q (q (q (w 0xf430c83730baa 0x6bc0dd81c30d42 0x34e43280430046 0x211c44c80e71405) (w 0x8c0d781c301a6 0x10e58788650086 0x393c776826d0a89 0x1cd44e9897f04d2)) (q (w 0x34e0f287a70f46 0x9b414a8777108d 0x5e658781610046 0xe946d584a511e5) (w 0x8c41528a6f1242 0x30422483ed00a6 0x12142df85bd11ce 0x2c3c0b0861908be))) (q (q (w 0x274c11081c3108e 0x6bc44c818b0e1a 0xe7473442bd8046 0x176c0fa801d1226) (w 0x24842e5800d006a 0x230c11482a514de 0xaf433485ed16b2 0x1bc437087270f96)) (q (w 0x1c2c3718abf05ee 0x62c13b82711332 0x1ddc03e80e702f2 0x70c0d788471132) (w 0xdcc0b08b0f10ca 0x10c01e86190046 0x95444c401d858a 0x8c1b883751186)))))) (q (q (q (q (q (w 0x31ac4904035961e 0x2c3c18f803482f3 0x95649081af90ca 0x9de13182611389) (w 0xaf61b885cd1df1 0x2c3c0f2891304aa 0x956011803d03ae 0xb0e01182951f61)) (q (w 0x956161827704a9 0x98401181c31389 0x2c2475a427784c6 0xd44908e710b9a) (w 0x76c01e8c410532 0x9dc58781e51226 0x2c3c432831f04aa 0x10c4918043003a))) (q (q (w 0xd61b88ef8803b 0x76021801d02c1 0x424c49081af1245 0x1c344e9844907da) (w 0x2c3c523889919ce 0x20422f8a5910ca 0xa34333848511ce 0x190c16188470046)) (q (w 0x58401e801d03b2 0x2dbc318401d8086 0x2664386822113a6 0x211c22f81e5021e) (w 0x199c4738e4b1226 0xf456f8b310586 0x7401181610522 0x2194587889901ce)))) (q (q (q (w 0xa946d041af8086 0xbdc188827100a6 0x18640c887771332 0x62c38586e3007a) (w 0x24841ce8bf701ce 0x239c5cf80c10892 0x24e4303845f090a 0x1904308839703fa)) (q (w 0x62c38689d3035e 0x226403e8b0f01ce 0xa443cf8847148e 0x10c432801d02c2) (w 0x248a029c023007a 0x244c0f282f5063e 0x62c38586e300a6 0x226403e8b0f01ce))) (q (q (w 0x1e7c4238865148e 0xa947f540538086 0x1b8446187150fbe 0xc4418f83710db2) (w 0x1ddc17a82f704e2 0xf430c802303ca 0x2afc37181610c9a 0x2c3c073818b0e16)) (q (w 0x7c408a419180fa 0x142c28285e9019a 0x117c47380c1073a 0x244c49c86070ca2) (w 0x1844029852b0322 0x22640d780e70c82 0xa443cf8847148e 0xdcc0b08b0f10ca))))) (q (q (q (q (w 0x7f401e80430046 0x7601181c1003a 0x75c7e485d10069 0x76450c839a8087) (w 0xe8c06983f280a7 0x38bc77889e28183 0x69c657813500de 0xdd444c88c310fe)) (q (w 0x6cc1c8803d06e2 0x8c29d88f30a1e 0x54a069c01d02a6 0x398c0294161803a) (w 0x9ac2e182211c92 0x1c3455f89ef0bb6 0x1f442a81e50e16 0x230c423887f1226))) (q (q (w 0x41443068899161e 0x33042f68161141e 0xce40de81b301a6 0xf4011837106ea) (w 0x3f2450c8ca280a7 0x211c24488e681a7 0x398a0c8c07d011e 0x1d1c110897f1b2a)) (q (w 0x79401e82f700ae 0xa943a2892080af 0x244c2f6819100ae 0x3a5c33386650736) (w 0x7641468643188e 0x230c507803d01a6 0xdd444c80e706e2 0x14c4328023161e)))) (q (q (q (w 0x64465d8630834f 0x10c0ec809d0852 0x39c50785d503ca 0x8c58783751132) (w 0x19041cc805310ca 0x2b9a021c03d034e 0x10c4898d470c06 0x54c01e81a70732)) (q (w 0x3c8c47f4043803a 0x1e947768d7111ce 0xbdc3a3874912fe 0x17b41f3865f03ca) (w 0xccc7d586b91226 0x248451382a503b2 0x226407388c30a1e 0x14c4328b0f06ea))) (q (q (w 0x190465288f30c86 0xf41b881610086 0xcdc0ec409d8046 0x54e01189b30d72) (w 0x33ec473808f0181 0x244c31381530cbe 0x23cc04e899b05ae 0xdcc3218641194a)) (q (w 0x39c01e80430a1e 0x58458783751132 0x27602988650046 0x26d44e182951071) (w 0x13642a584bd0046 0x1d2c17b82990d0a 0xf9c2ed87d70e22 0x39c1b880430bda)))))))) (q (q (q (q (q (q (q (w 0x14c43283751132 0x244c0f285c3013a 0xf41b982d70b9a 0x740118161161e) (w 0x1ae41c686648183 0x64433341538046 0xd4152824f00ae 0x244c2e889210c5e)) (q (w 0x54c2f686030182 0xdc4461803d013a 0x2c3c1ba889901ce 0x14c432802302c2) (w 0x6444508630806b 0x1994331826d1312 0xdd444c80e7007a 0x15e4328b0f0046))) (q (q (w 0x76c0f285e91225 0x19841ed8bed0a42 0x38fc1cd826d052a 0x1abc02b86430c82) (w 0x39c01a86b309c6 0x10c0b08899161e 0x8c1ba805310ca 0x18248074023807a)) (q (w 0x740118ebe806b 0x1632011caf5003b 0x6e443e403d803a 0x14e70d89208087) (w 0x3e402bc01d09f5 0x22146a282d0813b 0x268c50640c182e6 0x54e00e88bf11a2)))) (q (q (q (w 0x58612b876903b1 0x239c0c8c01d0f59 0x6be00e8670834f 0x7c62e6812b173d) (w 0x7f66248699164d 0x9562068c852171 0x1e2415282630a85 0x288c4904271803a)) (q (w 0xa462e68d8a84ef 0x2482161cccf0d7d 0x19ac16042d1897a 0xac615889208583) (w 0x2482159c2b31241 0x1a0c49042b5856a 0xb86340892085ab 0x248218dc6851241))) (q (q (w 0x19ac34e43338b9a 0xd8e4db8920866f 0x24821b5c66b0ba5 0x19fc490436d8cf6) (w 0xe9633c8920871b 0xafa1c5c01d0715 0x741c242bf8cd6 0xf6e00e8a36870b)) (q (w 0x1ab21f3c01d0d55 0x7435443f3803a 0x124625a8920885f 0x248225ac4b91241) (w 0x19ac26344b98976 0x12f633584ca8977 0x2482261c4c31241 0x7432d44c18982))))) (q (q (q (q (w 0x132e00e8656898f 0x24821f7c01d07dd 0xae449044e38d2a 0xade15b89208573) (w 0x19721c3c01d070d 0x7429344fb803a 0x150e55e89208a4f 0x17422a2c66b1549)) (q (w 0x7459b458d8cd6 0x17363358ae68b7b 0x24822e8c01d0bf5 0x2eec49045d39616) (w 0x157e00e855e8bf7 0x25c22b0c01d0ac1 0x2ed44904611803a 0x18b600e87748c47))) (q (q (w 0x2482324cbff1241 0x19ac61c46579892 0x197660289208cb7 0x248232fcc431241) (w 0x740b4466192a6 0x162e00e858a82d3 0x163a0a7c01d029d 0x742d1458f803a)) (q (w 0x167600e859c8b47 0x24822d3c01d0b4d 0x2c244904663947e 0x16ae00e85aa8ccb) (w 0x32d2338cd351241 0x33cc49046798cd6 0x19fe6a389208cf7 0x2482340cc4d1241)))) (q (q (q (w 0x27fc4904683924a 0x1a263358c748d0b 0x2d4a34acc971241 0x201449046978cd6) (w 0x1a7669889208d33 0x2482354ccd31241 0x19ac56446ab9a6e 0x1ace6cc89208d5b)) (q (w 0x166a35ccdbb1241 0x36f4490459b8cd6 0xc8600e83208dcb 0x1caa378ccc31241) (w 0x37fc490472b803a 0x1d266fd89208e8b 0x16da16bc2d71241 0x304449045b7803a))) (q (q (w 0x1dd66e889208ed3 0x32ca39dc01d0e75 0x373c49047778cd6 0x17e600e85f88f0b) (w 0x18ca3cfcb991241 0x124c4904633803a 0x1e8e55489208927 0x24823d4cc1d1241)) (q (w 0x3c5449047ad973e 0x1f8e69689208f73 0x167a3f3c01d10e1 0x37cc490459f803a) (w 0x207e6fa8920900b 0x1d4a438cf2b1241 0x747b74753803a 0x24967ae89209143)))))) (q (q (q (q (q (w 0x1e3a4a1cf5b1241 0x74506478f803a 0x259e77d892092a7 0x24824b8cb9d1241) (w 0x19ac67f49899f7a 0x1f0600e87c09323 0x24820e6c01d0399 0x1ff449049b39b56)) (q (w 0x1f1e00e87c68ffb 0x13c23e4c01d0f91 0x742cc44f1803a 0x26de00e8a628b33) (w 0x25823f2c01d0fc9 0x744104961803a 0x208e00e88229043 0x24fa412c01d1049))) (q (q (w 0x74512493f803a 0x155600e85549387 0x25a24e2d0931241 0x744b54969803a) (w 0x278e3358c7c92d7 0x15f24b6c01d12d9 0x744ea457d803a 0x27fe5ab892093ab)) (q (w 0x2482506ce451241 0x744f24a0f99be 0x1ef600e87bc93cb 0x31ba50cc66b18bd) (w 0x38144904a238cd6 0x289e3358b5e944b 0x336a039c01d00e5 0x38944904a378cd6)))) (q (q (q (w 0x3160628920947f 0x287240ac01d1029 0x2f244904a1d803a 0x26164c28920948f) (w 0x2482298c5311241 0x7410d41e983d2 0x19f633e89208437 0x14e252cc66b1929)) (q (w 0x7438045398cd6 0x294e00e8a528e03 0xe0a119c01d0465 0x7421d4383803a) (w 0x2e605c89208877 0x1fba531c66b1e25 0x7423847ef803a 0x1e2600e878888e3))) (q (q (w 0x2baa113c01d044d 0x745d74aa3803a 0x2aa600e9046954b 0x2482007c01d001d) (w 0x740924abd9ce2 0x28a600e8a28824b 0x2482096c01d0259 0x74101415d82ba)) (q (w 0x2b2600e8c4e8407 0x2bfa56fc01d17a1 0x746064ae7803a 0x269e00e89a695d7) (w 0x248257acc371241 0x19ac5fa4aff9842 0x2c2e61789209613 0x241a587c66b1ab5))))) (q (q (q (q (w 0x2482483c01d0cd6 0x2bb449045e38bc6 0x1ebe00e87ae95db 0x24f2593c66b1815) (w 0x19ac264493d803a 0x1bd637a89208993 0x35b2594cd331241 0x745084b2f8cd6)) (q (w 0x2a3654689209423 0x2482598ce171241 0x362c4904b379b0a 0x4ee00e813a967f) (w 0x1cb2070c01d01c1 0x7458a472d803a 0x2d2e00e8b4a962b 0x282a5a9c01d19a9))) (q (q (w 0x363c4904a0b803a 0x15ee00e857a96af 0x34825accc651241 0x338c4904b5f803a) (w 0x2e3e682892096df 0x2a5a1ebc01d07ad 0x36344904a97803a 0x2e7600e8e209733)) (q (w 0x4825cfc01d1829 0x741924121803a 0x2e9e00e8e8c864b 0x36425d7cde91241) (w 0x1bf44904bb58cd6 0x2eee00e8dcc8dfb 0x24824cac9951241 0x264490499b9336)))) (q (q (q (w 0x23be00e88ee8133 0xbe2366c6cd1241 0x7443042f9803a 0x2b0e561892090c3) (w 0x248231ec63d1241 0x38cc49044b7896e 0x2c1658289209793 0x18d25e5ce311241)) (q (w 0x747434635803a 0x2f7600e8e0e97a3 0x248238fc01d0e3d 0xc14490447d88fa) (w 0x15062a08920860b 0x19ae00e866b11d5 0x1fda367c6cf1241 0x7447647f7803a))) (q (q (w 0x187e00e861e91d7 0x2a0a27bc01d09ed 0x7412548ed803a 0x129625289208497) (w 0x1c9237dc6fb1241 0x1fac4904725803a 0x1f3e00e87ce8fd7 0x2482526ca4d1241)) (q (w 0x7456d4a6d94da 0xaf615e8920803b 0x24820b0c1611241 0x7c449047038e06) (w 0x7f60fe892083e3 0x9a2148c2911241 0x411441a49219252 0x17fc12389969253))))))) (q (q (q (q (q (q (w 0xf543b987dd03a2 0x27bc5ee84fb084e 0x22fa123c27d0fe6 0x425c48544279346) (w 0x268e18b80e08bff 0xe0a541c31912d9 0xa942af4adb9b4e 0x1c4e030871297bb)) (q (w 0x2f9e2ce85c51f35 0x2fb647a851511f9 0x224c4468979098d 0xd2c16987ae97eb) (w 0xd2e01e86e9053e 0x2eca0c2ca010309 0x17bc7724a018382 0x131c61984ca97ef))) (q (q (w 0x29ae03c8a6a8997 0x22f445d90751135 0x30162378fcc97ff 0x22ca605c5730ba1) (w 0x303645f88b90d96 0x302a608c2a51629 0xe5485b4c158a1e 0x307e36588aa983b)) (q (w 0x1eea4f6c9ed0d11 0x1e840a74c2182d2 0x1345a64c2f9ae2 0x1b440a181891867) (w 0x1d942e883cb1436 0x1b9c61780f101ee 0xc6a3b2c5a30f62 0x151c3814c37819e)))) (q (q (q (w 0x30ee14c831a9873 0x275261fc07900ad 0x10144c24c418272 0x311e2c280c49887) (w 0xe1a624c97f0b39 0x1a2c2174c4d8632 0x317e0e98f3a989f 0xe1a632c07d0fc9)) (q (w 0x253618c842f129a 0xfba635c26d12a5 0x4dc0c84c6f8f76 0x9c61388ae698eb) (w 0x30c42eb85e91199 0x1cd43c885ed1242 0x3dfc01e85a3035e 0x175e41a84690c9a))) (q (q (w 0x297451f80cb1285 0x117c30840cb8e8a 0x28fe3458c3a8e8b 0x20c21e3c6df078d) (w 0x117c2db4ae7837e 0x16d625385b49877 0x30c263dc3d30f69 0x13dc3684c31873a)) (q (w 0x5260a4878898fb 0x307e44f8c1f1149 0x3b5a645c35f1fdd 0xca44ea4c95861a) (w 0x4662538118992f 0x22b23c6c78d0b45 0x203c371842f05ea 0x228c6ef82f4885f))))) (q (q (q (q (w 0x6543e68cb69947 0x1f3652288d4832b 0xe2a097c12f0679 0xc641c4433d8ed6) (w 0x1dae60287e68713 0xfba632c27f18c9 0x263c3ca44e789ce 0x120c254498f8c26)) (q (w 0x24424184569963 0x32d661f845c9967 0x1e444c80dd00ad 0x32ee03e80569973) (w 0x1eaa65cccb908b9 0x20cc4da87ab828a 0x10341bb8cc39076 0x127c65d83ed0016))) (q (q (w 0x2c9c592863c998f 0x147c6638cb88c7b 0x374066889909fe 0x1eae3d58940998f) (w 0x334e45f83a71161 0x2c2431e80731215 0x121c24184910612 0x13fc28f80cd08b6)) (q (w 0x103466380910602 0x367c2d540739972 0xc267cb80568603 0x13fc28f80730015) (w 0x121c4784073819a 0x53c3d084f50142 0x8409888f300ae 0x33424f80dd022e)))) (q (q (q (w 0x3fe07f80731132 0xdac59284b50735 0x17ac5498131188a 0x1eac45c4117804a) (w 0x8c4da463d91ea 0x3741bb83010362 0x226403980ff140e 0x1cc2068cb880e7)) (q (w 0x127c3c6407381fe 0x140c06e88f3073a 0x2ac4520407380e6 0x35d4494838281ff) (w 0x121c22f8e6d00fa 0x62c0b487f1090a 0x704180c5a30dce 0x47404f80dd0262))) (q (q (w 0x405a3d5c073019a 0x115e22b856307fe 0x7044498d4b0d89 0x4c422f8487090a) (w 0x27c3d58897111e 0x45c03980cd023a 0x33408e802d0056 0x1374648411780e6)) (q (w 0x45c2a3845713e6 0x474012802d013e 0x210208bc073019a 0x115e418883f20ea) (w 0x27c6578c91013d 0xb40128c450a8a 0x151603980cd023a 0x211a3d5d0ad0315)))))) (q (q (q (q (q (w 0x8c3d548f19406 0x27c0948f1a8f57 0x31142a284b50736 0x474012802d0262) (w 0x248a2a2c073019a 0x1e9427a8a03a1c6 0x127c06e88f30b46 0x232c73788d29923)) (q (w 0x45c2a28c90998f 0x151647888ae822f 0x139a478c0dd0f55 0x4c422e845f07da) (w 0x2262273c025005a 0x370c27a48f191e2 0x23f447a88c90a2a 0x16640d8887e9923))) (q (q (w 0x6ac64845999406 0x242c47980dd0b32 0x1064504889915ee 0x127c098845d08be) (w 0x94016802b000a 0x13741cc8397097a 0x36fc0df83b5098a 0x47404f811711e2)) (q (w 0x2a016c073019a 0x3342418a9d0952 0x27e01684910a06 0x45e13484c70341) (w 0x1cd408b80571e3d 0x18dc0b4803d0fe2 0x17422a845f0c62 0x1244005840f131e)))) (q (q (q (w 0xccc700411780f2 0x33406e81168263 0x140c0838131013e 0x117208bc073005a) (w 0x334083811716d6 0x226208bc02d0a06 0x282404f80dd0a8a 0x12442818a8b0056)) (q (w 0x1cc08b8115130e 0x27e01684ff019a 0x230a08bd0a90b55 0xc3458441ab8556) (w 0x228c45b8e7b1e4e 0x1b8c3dd83850356 0x330c385870700fa 0x117c06e89b50c7a))) (q (q (w 0x11741f684ff130e 0x45444c8503004a 0x127c01680cd00e6 0x9ec18b85268357) (w 0x22bc42388d500fa 0x22640d5837110ca 0x6ae04f807301ba 0x2264005840f1969)) (q (w 0x33406e81ab020e 0x308a0d5c02d0a06 0x367a1dac02d019a 0x16ac099835902fe) (w 0xf8c21c81d7057e 0x5fe2c6862f1e02 0x328a1f1c0dd022d 0xf43a58a6906e2))))) (q (q (q (q (w 0x15dc1e388648873 0xa740e843c78b6e 0x36cc7f3827904e6 0x22944828e35132e) (w 0x10e427b83e9078e 0x1ec439a874b0092 0x168c01e80570b56 0x244c00680dd07c6)) (q (w 0x137c06e817f0442 0x117c27f865b09b6 0xfb40d58ddb0912 0x2264281802508ba) (w 0x33403983b5022a 0x27e24f802d013e 0x16ac27b8049078d 0x37400684e700ae))) (q (q (w 0x38241b888ca82ff 0x5fc482863d035e 0x17b447f845f01ba 0x127c44c809f0bd2) (w 0x6ac6ed84891b3a 0x454012845d07da 0x140c0668073076a 0x140c0d58d07005a)) (q (w 0x3c7c5fa409f805a 0x1efc38887f30316 0x76c49383ef0f8a 0x18c459285730c6e) (w 0x174517858d0ade 0x1e42058bad00b6 0x2c586845f1526 0x2c3401287950906)))) (q (q (q (w 0xb442598a930816 0x140c06680dd013e 0x3346f64025805a 0xb4281845d013f) (w 0x225c2f6874282ff 0x2a640d785c503ca 0x224c4bc8f1f111e 0x2204448882f111a)) (q (w 0x18cc6f388448357 0x115c2e28bf70bda 0x53c55f8c651082 0x22540c543b583ca) (w 0x7944f883b4878f 0x20fa1f1c03d0e96 0x2c4c02b44399976 0xf1e1e3843907c6))) (q (q (w 0x168c3f886e70356 0x146598e1902d2 0x127c06e879502fe 0x12cc28184ff00e6) (w 0x9401682d106d6 0x127c06e83c682ff 0x38442d186e709fe 0xdac0bf840d1b3a)) (q (w 0xb41688073004a 0x6ac54583088357 0xb4259850301ba 0x120c04f845a8357) (w 0x103425985030356 0x5fe44c802d02fe 0x1e46858f1f0fc9 0xc2618c89dc8357))))))))) (q (q (q (q (q (q (q (q (w 0x1cc0158e1903f5 0x7ee016802506d6 0x196c1cc84191971 0x5fc01684ff0a06) (w 0xfa447f43c7804a 0xfb42d187b11cee 0xf8e02b807908ba 0xbd42f686bd1251)) (q (w 0x2ae422b81290366 0x1f41f181b11626 0x53c3a58abf00ae 0xf1c0028115007a) (w 0x13241b581fb1c22 0x1cc066849f01ba 0xb40bf850309fe 0x1eaa0fdc899004a))) (q (q (w 0x45444c80dd0362 0xf1e0668073000a 0xf1c65883710391 0xb428181fb0922) (w 0x247c85e89348393 0x3740e4811683f7 0x2cb208bc89902fe 0x140c06e805700f2)) (q (w 0x45c44c802502fe 0x1b1444b4025805a 0x209446841179e3e 0x5fe0d788931086) (w 0x117c186838f1cda 0x5fa0e4c485090e 0x121c22f8e6d0272 0x7478f417f890a)))) (q (q (q (w 0x6ec1b8891f035e 0x117c0e486bb02fe 0x17a42f68485090e 0x39b450e8d7482ff) (w 0x223a0e4c48508be 0xdc400e855d022e 0x1fc437381c90376 0x2e1c0b485a30ec6)) (q (w 0x13746cd810702fe 0x11fc24389f3090a 0x367404f845b08be 0x140c27f807301ba) (w 0x27e01285ad005a 0xdac0608e190601 0xe9a060c485090e 0x45e449888502e6))) (q (q (w 0x103c22e807900ae 0x27cc24284910182 0x140c06e8c53000a 0x27c00281150382) (w 0xb401280cd00e6 0x27c2818c528183 0x4a4584417f805a 0x5fc4f984b30922)) (q (w 0x454012802d0182 0x334039809f000a 0x67c4234025832e 0x1ce2b18e72805b) (w 0x22e4482827f1ca1 0x2294481883d1202 0x27e01e87e70e6a 0x262a060c4750341))))) (q (q (q (q (w 0x273a066c5010a5e 0x280c1f941158c1e 0x65e64f8cca82ff 0x2cf20e4c28d1e39) (w 0x3b448d428d8862 0x21d409a8b5e8603 0xe3e1b981b7037a 0x1aa1e3c4fd1c85)) (q (w 0x1b9c053818902de 0x1de437985a30dee 0x1354263863b0c72 0x42035c27f07ae) (w 0x2a400c80bb0dde 0x48c134818b0312 0x1fe439a87110df2 0x9fc1cf83ef00d6))) (q (q (w 0x1bdc05340119842 0x25f449a80470e66 0x1e4008827f045a 0x1ae1768382808f) (w 0x29e74b86151c79 0x3e82054c22b0259 0x329405dcbd5004a 0x1e320b7cd3b0247)) (q (w 0x327c4cd439f81f2 0x33f43ca43d78666 0xe6c2728a6c87c7 0xccc32f8c550fc6) (w 0x2ec1dd83e287d3 0x1f3c22643e38816 0x2b3406e859e8833 0x115e2f68c4e8873)))) (q (q (q (w 0x2ea254c2451b41 0x11e456c44bd8a66 0x13267868ad488f3 0x10e226ec41115e1) (w 0x76221cc57308be 0x159c26fc94f0d52 0x14061eb87ea89cf 0x24b44f545458cfe)) (q (w 0x14ac4c5455d8176 0x2ab2295c3bb0176 0x41bc4f5456395d2 0x167e07485268b33) (w 0x29844f984e31d89 0x9dc7248643082a 0xb641a981d91aee 0x84c1708069103e))) (q (q (w 0xa400380050cc2 0xb6650481f30666 0x124c33e812b0d65 0x198419983970cca) (w 0xf9c54d8ccc8257 0x1ccc407842f0dce 0x1a2c44c82650e5e 0xb5409c83790372)) (q (w 0x9b41c88967052e 0x199c110877f049e 0x143c724848b1d6a 0x2ebc636839b0d66) (w 0xb6409584c51b46 0x198410985ed03b6 0x14003802b0666 0x1dea095ca0903e6)))))) (q (q (q (q (q (w 0x138c357839b0852 0x4ac16b86091732 0x7cc33082130666 0x4c6098812b9412) (w 0x1a2132c4b91651 0xb6650483330606 0x282419983030cc9 0x3ae426244298262)) (q (w 0x39244cd82d90852 0x240988a090666 0x185c1ca876885b3 0xac44b886651d6a) (w 0xb6403286811aee 0x282433082130666 0x75c3d442d98262 0xddc005823b056e))) (q (q (w 0xb64098812b0666 0x1abc6a88c708853 0xc0c16a80690736 0x84c19986091732) (w 0x4c43308a090852 0x199415b800a8607 0xdec7a485948853 0x10544cd89f31fa6)) (q (w 0x10a418189b31c92 0xccc095813105b2 0xbec6c186568257 0xccc724839b18ce) (w 0x4c466e86568263 0x10540048989098a 0xe6c1d983dd076e 0xccc724899b1366)))) (q (q (q (w 0x1e7c35d41318256 0x4c4724899b09c6 0x103c3d642d98666 0x3bd430b802f0016) (w 0xbee199864b03a6 0x2ab420a80050789 0x9dc25c849105f6 0x4ac724899b1366)) (q (w 0xccc0988663072e 0x156c44f430385b2 0x1c344e98bc70d36 0x37444c8ed10316) (w 0x141c1b883790b82 0x2d3c5a883c5103e 0xe747318aad20ae 0x266c4d983ed04ee))) (q (q (w 0x198c1cb812b1c92 0xb8409886650532 0xb6418181fd0666 0x185c1838c8e878b) (w 0xbec0e985071dea 0x26cc13b83c50c96 0xe5c0958e491336 0xb6419981310cca)) (q (w 0x113c24942778606 0x26cc13b8009082a 0xccc098812b1c92 0x9de4f985a08263) (w 0x340216cc4fd1d59 0x1abc3d643038766 0xb6417086571712 0xb662e0812b0666))))) (q (q (q (q (w 0xc0c5e78179072a 0x1a04095833304ee 0x2f3c22785c082f3 0x5e41cc86b90cc6) (w 0x5e609583330d02 0x201213bc3330925 0x2ab413b81f106a6 0x1ae433286630ed2)) (q (w 0x18a419983970732 0x323a0f8c13102f2 0x9de19981d50562 0x9dc6bb81ef0575) (w 0xb6213bc333157a 0x5e41cd84350866 0xddc5b242d983e2 0x83482b8c8f1312))) (q (q (w 0xedc3b48e7d0d32 0xccc1ca8c6707ba 0x5e412886290256 0x2662106c1f10262) (w 0x151c0cc88991112 0x7d40ea869f172e 0x8840ed8cbf06ee 0xe6c2198d1d077e)) (q (w 0x1e419983bb0d32 0x4ac10682d9190e 0x7c409881790c52 0x754305869e8333) (w 0xf1405c8ef4878b 0xeec0cc86990bce 0x8341cd82d9193e 0x4c40bc825103e2)))) (q (q (q (w 0x62205cc3330256 0x3c5a095c0850286 0x2bbc096413181be 0x12345c441798c32) (w 0x7c624a86668333 0x8360c38937070d 0x9460c489370715 0xfcc1f3868f0fb5)) (q (w 0xf160df890a85b3 0x3547d14415908e 0xe6a06acc290816 0x371c0b344298966) (w 0x329435f41678ade 0x20dc0de8852885f 0x12362448dda889f 0x13d2214c4291595))) (q (q (w 0x12416340c38186 0x1d845b182f71ec2 0x152a163c7110e96 0x67c43f449389c6) (w 0xcf619e8ac6898b 0x1daa2a5c17b115d 0xa0c14383670af2 0x15dc2ba8b908ab7)) (q (w 0xeec31688f28af3 0x43452a4595873a 0x115e22b82d48bcf 0x183e1cd899b1bd5) (w 0x248c4578a8311a9 0x19040e482bc8c2b 0x1acc32085a10c2a 0x72633085ed0666))))))) (q (q (q (q (q (q (w 0xb440e486af05ad 0x1984504850d03e6 0x143c372899b2186 0x31b41e08029175e) (w 0x195a0e4c333000a 0xccc00484c11792 0xaec5888276857b 0x1ea40ea907e8b43)) (q (w 0x183c1ca842d0b42 0xaf4199881f0922 0x124428345a18392 0x183e4cd860f0c2b) (w 0x2c21690bf0b41 0xaf430783330c82 0x18d41f545a18392 0x30247bf8d3f1c96))) (q (q (w 0x9dc86b821f0166 0x2a5405c87a903b2 0x87e44c83730666 0x23c135899f0d85) (w 0x31a4171871311ce 0xac477a82d503b6 0xdec44c821f03aa 0x16459886410b42)) (q (w 0x8e434084331a3a 0x2c0308065046e 0x8841cc81c9057a 0x166199860f1c92) (w 0xccc5cd897103b1 0x13f459f8b3680cb 0x8e40328e01103e 0x7240048409046e)))) (q (q (q (w 0x164199860f1c92 0x7d40e98b6680cb 0x1b3c0348abd056a 0x2c2608b8f141a) (w 0x39240e4805900ca 0x297202cc3330c1e 0x16443889431442 0xccc0e4860f1c92)) (q (w 0x5a43b18e0a80b3 0x238434d83a680cb 0x1d6c0df8e34843f 0x229c36285ef08ca) (w 0x1fcc1348f5502f6 0x87c13e859d13de 0x8de1bf83a70272 0x1b1423281bf1149))) (q (q (w 0x4e413e88ad114e 0x6fc09c423986fe 0x1354123427786fe 0x1d4469784651702) (w 0x8e44b1831504ee 0xb3411b8081208a 0x168c4e8859d074e 0x8de1bf821f00ca)) (q (w 0x21e04680870da1 0x8e60c8804f1f95 0x22fc11c83791125 0x36c4043826b0686) (w 0xbc40bd80bd0592 0x68448e8d2905ea 0x1b8c10f82371156 0x1942ce89ef029e))))) (q (q (q (q (w 0xde4213423786fe 0x19469488ef033e 0x13c0c4423986fe 0x45c7e58ff304d6) (w 0xb246d88db90472 0x1b9c40d82f5017a 0x1940bd86e313de 0x6840a7859d0b46)) (q (w 0xdfc694891d1156 0x34f41b584c08473 0x24404984830016 0x27341dd84d912aa) (w 0x2d04857885f1f42 0x2d8c06e80e711e6 0x168c37388ab00ae 0x3f2c16486d8848f))) (q (q (w 0x98404182f505e2 0x9bc5588275048e 0x53c032817b0dc6 0xdfc694891d1156) (w 0x3744e642398472 0x1b8213bc8f3048f 0xb1a15ac861064a 0xf41c1808904c2)) (q (w 0x61a15ec0f900ae 0x309216ac18b2066 0x144c024813f002e 0x30bc02b85ab0f1a) (w 0x138c18d42e3894e 0x168628a86c6864b 0x164646583290b21 0x4ac307cfcb1435)))) (q (q (q (w 0x16dc2e886e708c6 0xf3439246298b46 0x30b22d7c5af1436 0x112422686d508c6) (w 0x168c02b879101ea 0x18b63c582f2889b 0x2822317c48321d1 0x2b641f046338782)) (q (w 0x117422a85050122 0x724015863287c3 0x726695896c8057 0x16ea319c3bb1ac1) (w 0x109c070463d9caa 0x97c42a465b91a2 0x168c0a988230dce 0x109c43d88bf1126))) (q (q (w 0x81477188548cbf 0x54c373829f0486 0x16ac3a988230cb6 0x21ec45f88930b46) (w 0x10c475d4153884e 0x14c2e78b1f12de 0x33c0648a5d160a 0x3e42d540c981a2)) (q (w 0x269c22185b6819f 0x54e72e8152884f 0xbf677382fd1619 0x27bc53c901b0f91) (w 0x40456544438b3a 0x19f62e289148cb7 0x18b215ac3210569 0x1a0645f83eb054a)))))) (q (q (q (q (q (w 0xf6c16583d30af1 0x203c3dd83e707e6 0x1844316870b0e0e 0x40428343d3830e) (w 0x162c51f855e8af3 0x1ae60c08d9e8d33 0x2db235ec18110d5 0xdcc5bd46c586e6)) (q (w 0x15f60c0857c8d8f 0xe2a10dc3410435 0x2c3c5a046cf861a 0xb0418546e58176) (w 0x75676281d5043a 0x15c409981590cbd 0xdec1bb8373081a 0x4cc1b9865e843b))) (q (q (w 0x232c03e80108583 0x4641a88cf110a 0x27cc0088a4501d5 0x26cc22c8ab308be) (w 0x16c030840d008a 0x12d40ac83730582 0x3aa160c37706f6 0xb045e046ef8f9a)) (q (w 0x2a2c22c42c185a2 0x12d4206805b0582 0x248c28a883c8583 0x254c3d0827b04ba) (w 0x962379c8f3029e 0x2214458886d0456 0x1f343798835119e 0x2fec1d98d7915d2)))) (q (q (q (w 0xdec1bb83731366 0x1a4424f85430ade 0x1e541ce8a8b1a36 0x9662068571096a) (w 0x21b4379c02310a9 0x1be644286f79162 0x20ca389cba71059 0x1c4c3798725974e)) (q (w 0x220c6e088668de7 0x1bce37c86f3105e 0x2112397d04f1481 0x9ec0ef883d00c6) (w 0x622399c00504da 0x1b9c4a387350e5e 0xdcc3a1cbeb007a 0xddc44c87330e4a))) (q (q (w 0x2064379858511aa 0x2a2c6f8807904b2 0xdec1bb83730d22 0x15bc2b884b50a86) (w 0x93c11e4259881a 0x1b41ef80670166 0x244241862f1966 0x11d44194067881a)) (q (w 0x22643f38dfd0e86 0x242c1bb8373007a 0x19c78280791562 0x3a1412c857306ee) (w 0x10342b78571096a 0x35ac782406786f6 0x19e1b9837b00ce 0x24455890bd0e55))))) (q (q (q (q (w 0x10d40e58df100f2 0x33ac6bc839b0f9a 0x3a1412c837700ce 0x10342b78571096a) (w 0xecc629406786e6 0x1e404886f280db 0x15bc03385851e0a 0xdec1bb8373081a)) (q (w 0x16c206893080cf 0x10c456240b380ce 0xb041bd8009040e 0x8f6033815906ee) (w 0x173c78181c71595 0xdcc11e839b0cc6 0x81c0598ae900b6 0x19c160800902b2))) (q (q (w 0x232a0e3c37b06ee 0x27443b183ef18ba 0x230c1a6875512ee 0x2ba42b98133043a) (w 0xa6422f83730f9a 0x10c41cd84e50636 0x2cc206805b08b2 0xddc0048159040e)) (q (w 0x87603382c106f6 0x2244420893d119d 0x2c5473788b8847b 0x1a445d28923047a) (w 0x139418d8299043a 0x117c49684310736 0x26cc560845911e6 0x2cc57487cd038e)))) (q (q (q (w 0x56402d82c1040e 0xdec033813300c2 0xdcc206800906ee 0x22c45d38ed880cf) (w 0x2ce348883306e6 0x280c1ce8bb104a9 0x319c71c805511e6 0x76c03c8b270bd6)) (q (w 0x1ecc3e489af10fe 0x1e9439a88d504f6 0xdcc11585a3007a 0xdac48c840d00ce) (w 0x1a4442380b300ce 0x263c26c8de08167 0x2ca0e3c3bb0176 0x2ce03381c7146e))) (q (q (w 0x242768bc1165d 0x1ce210ec067081a 0x8f6442882f04f6 0x9b42ec895315dd) (w 0x10a459e880b0bda 0x35e42b787cd10ee 0x8f40c5818901ba 0x53c3738735157e)) (q (w 0x25c22885a3007a 0x19c1b9807900b6 0x8744798d430d22 0x8f61ce840d0166) (w 0xe14484859110b1 0x93e2878ca50a5e 0x22345758e5f1171 0xb061c987e684b3)))))))) (q (q (q (q (q (q (w 0x374160811104b1 0x27444a3824f0a0e 0xdcc25985a3007a 0x44623d84b304aa) (w 0x15422c845f1516 0x2cc10e88f31a86 0x117c088424f881a 0x8f457d84550f2a)) (q (w 0x8744798d43049e 0x2ce1bb840d0166 0x2354423893d1131 0x2cbc09981590f9a) (w 0xdec2c681c7146e 0x2434880b3175a 0x2ce0338373081a 0x197a088cbfd1109))) (q (q (w 0x57c09980b301d6 0xdcc46a83730f9a 0x4463e68110838f 0x8761b980eb0ded) (w 0x234445f847110f5 0x25c7bf8111043a 0x1f3405980790122 0x4d4411411186e6)) (q (w 0x71c0888f04843b 0xe541d883e08223 0x11520e3c40d04aa 0x946bc83b1137e) (w 0x24597840d038e 0x19e0ac8067081a 0x71e03c80911719 0x19e05980670221)))) (q (q (q (w 0x20d400884751195 0x2ce5d388928023 0x22ba033c37700cd 0x2e9c418411181f2) (w 0x20c2127c89d047b 0x95645588a5158e 0x24041868dd70769 0x4456388ef111a)) (q (w 0x462d189d104aa 0x4600880b311a1 0x225a059cad11119 0x1adc509851501f2) (w 0xe74720825d086e 0x27a4036425991e6 0x3e4127406d95d2 0x93e47980570d8a))) (q (q (w 0x93c44081ab111d 0x19c206800915f6 0x1c74036809100f2 0x223a0d5cf05012e) (w 0x93c4408f1f0fca 0x1e404b806d0122 0x1b638e80671e0a 0x29941ac817d1005)) (q (w 0xe341c881c506fa 0x2f7c7fd8bad0ace 0x12ec0d583dd00da 0x161402e8091081a) (w 0x160c2c089e915d2 0x14004811d0e3a 0x15c4782809700ce 0x2ba44f48acf081a))))) (q (q (q (q (w 0x28ba036c40d0e3a 0x10340128455137e 0x2ae4490411d9e0a 0xf439a8011123e) (w 0x242c06088468023 0x441b8809f038e 0x25c0488079008a 0xf439a806d1e0a)) (q (w 0x10342a1858d175a 0x9b4405401180ce 0x27e01e87350876 0x75c12985b906b1) (w 0x2b5c40580e3052e 0x10d4008809f06e2 0x11441d883c70736 0x15742c68bad023a))) (q (q (w 0x19c002856f0ae6 0x3c1402e809100f2 0x12cc24f840d0a86 0x11a008c40d0ae2) (w 0x20c445588a908ea 0x223c0f28766808f 0x27e4408893105e 0x11e02380790139)) (q (w 0x350403b8a130ba1 0x2a2c3ca8819073a 0x3c140488079008e 0x127c00888f300da) (w 0x15c42b784db0ae6 0x2292023c067081a 0x3c1403c8047013a 0x19c00888f300da)))) (q (q (q (w 0x1de03b88ae808f 0x1e4023815d073a 0x2cbc03388f31e0a 0x15bc24f80110012) (w 0x25c44c840d0ae2 0x1e9412c40479e0a 0x1e541ce85df0faa 0x2234447809f03ca)) (q (w 0x1e74564409f9102 0x390435b88ad1426 0x2a2c3ca82fd073a 0x10d458f809f11e6) (w 0x26cc5d685c3074a 0x136c023805d0c62 0x15c424f856f0ae6 0x1b40088009165e))) (q (q (w 0x3c1403c8091012e 0x306002840d00ce 0x2d8c22f870718dd 0x164c263411d85fa) (w 0x22ac12a847504fe 0x23cc060811d1062 0x10d458f809f0c6e 0x26cc5d685c3074a)) (q (w 0x136c023805d0c62 0x15c424f856f0ae6 0x1b40088009165e 0x3c1403c8091012e) (w 0x306002840d00ce 0x22940598a8b05f9 0x10d458f809f0182 0x18c44d985c3074a)))))) (q (q (q (q (q (w 0x15cc26d8047175a 0x15c42b78b2f093e 0x25c036801111e6 0x3c1403c809100ba) (w 0x19c2068009000a 0x38d403e81848023 0x2232023c439107a 0x2d8449180470296)) (q (w 0x3740eb8a5f0d22 0x15cc56582990576 0x33f46878bd30df6 0x10cc457898505a2) (w 0x3c0c2c68c8708be 0x245d686311d76 0x1840998067081a 0x440af816500b6))) (q (q (w 0x2ae42fc883e808f 0x1b9c44c84071082 0x1b4c1ce80cb0b46 0x1034002869108ba) (w 0x59402d813300ce 0x11c2e7801102be 0x2104608883280bb 0x1b9c0c484071626)) (q (w 0x2c4c0c440618b46 0x168c00e86e701f2 0x19c03080cb11e6 0x440b281590266) (w 0x2f02030c0470b9e 0x59402385cf0196 0xfe2036c0670022 0x3aa409687870c72)))) (q (q (q (w 0x22ac7a0889b0dbe 0x3e40788e4d1152 0x22ba048c58f0fc2 0x439c2fc409780ce) (w 0x2ffc0f286df0be2 0x27e60888bf1176 0x25a41b081bd119d 0x27c45e887910ba)) (q (w 0x24404b80ef01ce 0x1b9c55f81890026 0x1b42d1814f0b56 0x1142a8843d00c2) (w 0x11c02e81590266 0x186033801102ca 0x1e641d480130961 0x9e447986d914de))) (q (q (w 0xb2415182490f4a 0x168c40a87c90196 0x79460885a71776 0x223c44188930456) (w 0x173c2a888811122 0x24615382f680db 0x11c02e806100d9 0x5940998067008a)) (q (w 0x2262023c01102be 0x22ba02ec01102be 0x1740998061819e 0x10340238ac111e6) (w 0x46033801100b6 0x11e0088f9d0015 0x16c428985110f69 0x16744e987e712b2))))) (q (q (q (q (w 0x131a02dc1690f76 0x9243ed405d8c6e 0x3ecc1c1846305a6 0x19e737858b12da) (w 0x1b6457831911e6 0x32a04bc2d10ad9 0x13f4375409f971e 0x2f443e289588183)) (q (w 0x3422067c8471dd6 0x2c820acc49f05a2 0x355a0aecd132152 0x244c519817d8782) (w 0x33a46778568830b 0x2264047815902ba 0x239c1bb828d06f6 0x6142ea8541131a))) (q (q (w 0x5761ce80210c9a 0x56428386af05c1 0x239c1bd8899011e 0xddc0ae81130042) (w 0x19340c285d50b9e 0x2dc41bd889882b3 0x127c16887b111fe 0x24640ac850d0b46)) (q (w 0x230c01088e70226 0xb44854415986ee 0x84473850d0322 0x44c1bd889906ee) (w 0x6ae6a9884682bb 0xc3412881d904f6 0x30485486a9129e 0xdcc46a82d109fa)))) (q (q (w 0x8fc0ec40c186ee 0x242c067848f1aa6 0x141c59586230a1e 0x23c0ae802f0182) (w 0xdcc46a837b1132 0x15044c688e70226 0x8432681850baa 0x9ec80e40c182b2)) (q (w 0x56609d84c4819f 0x14f20aecc491dc9 0x61623d86410396 0xbca0e3ca530079) (w 0x93e18c83e70cda 0x94e47f8a0b1131 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(7,53174921293816300060066955315917275146),(8,14698537099),(14,837755302261809174),(15,1121523315909451977),(16,136903090692231),(17,287),(18,14161666199),(20,127008760782983),(21,1058472920454586482),(22,10671595536),(25,106394327572154627270574144),(26,1121523315372531878),(27,1008923428546789520),(29,4169432588351825379393),(30,432),(31,4381495708741934918596408827347078),(32,1121498023584923801),(33,1117016412377776156),(35,1058466873409659014),(41,8486470661086043594866),(42,1085491219147604110),(43,2080555022),(44,1058472920454709362),(45,1967616587058371811065201126793244),(46,1657454962584191024),(48,100061396852762),(49,1035928528602734689),(50,9150666030035837132860),(51,20106845318691549277119608291326361631),(52,124258908258418),(53,292764215570391063),(54,35560540585409707397777921989130330143),(55,9187564045424532250829),(57,995413179554685074),(58,8855274888140710928435),(59,6715006701082532634638),(67,213860313350159),(72,11437499269896189689875),(75,990912328974418034),(76,69823472938063306794721394),(78,47832447049742),(79,8338914727844826472562),(80,74961296707196870690332687),(82,1085496716705276043),(83,9187564045975630438593),(84,58830449360955),(85,3408064),(87,12766061192959392145434),(89,594280740356571460154268844119),(91,1085481322602963049),(92,1058472921126355058),(93,127008090284239),(96,9187564034427335008370),(97,56826383301802037027020098710056026118),(98,995415378846400626),(100,69521315270104604231188594),(101,8338914727845095194738),(102,8006855315719552426126),(103,1360130522537607185),(105,9187564034978500583605),(106,8855495625552529318023),(107,70730462468694406227099762),(108,10552519497145816121431),(109,5050916749138848424991060429242575),(112,4362567736),(113,1121528812863619241),(117,7583834172),(121,11437373171306787553299),(126,118477903405421912725274630),(127,1441283831818100796),(133,8523364152535823220878),(135,1288072926217814033),(136,100061396852759),(138,9187564034427402395801),(139,9150666030035837894686),(140,103367400765086945107173401),(141,12618090910408166268998),(142,319901816720906870535434266008458533003278),(144,981871590386622523),(145,1121523315238363340),(146,14316114619604186660881),(147,968387731620216967),(149,1288079526508879883),(150,58830449360938),(151,8006751720835441393832),(152,1841989291702673418),(156,1116998272919207993),(157,409863304178384925),(163,1824007880823758854),(164,4243160996958571937803),(165,66526963794000),(166,222853085496267777941774155791),(167,420),(168,123159664853081),(169,594269254159224484082668666898),(171,2914837795464362057750),(172,5866717687417747759146),(174,517972787999858726),(176,75264524642104469267742834),(177,34759827421229969580310534),(179,66499000662538279307149450),(180,413),(181,968389382498607239),(183,1121528813870309583),(184,2951834876848101343246),(185,9150449851754554531870),(186,58035302359057819451506838),(188,69520318695538267999698986),(189,66524816007216),(190,1044962121572868231),(191,113648177637759674756169784),(194,1085496716705767610),(195,157232243359766),(196,157232243359758),(197,157232243326990),(198,97863179329587),(199,1013415479542808592),(200,5301854234),(201,11437499272096353927190),(202,75264524642109967228846195),(203,1085496717980836020),(204,9187491979584224264337),(208,1080990366620844071),(211,13824679962),(213,1121528812594896912),(215,62129386946608),(227,35737349382158),(228,8523287566047618203704),(229,1062978718636040331),(230,111234457600773039487164461),(232,222104838832168),(234,41210936224580500004994884107664244851),(239,9187564032779678744752),(240,13208413748962376736809),(243,3800263490556664102922),(244,972895727683526770),(246,3539127),(248,1085497266796888209),(251,157240564899854),(252,8486475169634681413782),(253,11142914413086481047569),(254,9150643533480057020530),(257,436899195593678877),(259,66499000698567076326113426),(262,2398346976348290105366),(263,846816880043695580120248672326),(264,9150666047622251814967),(266,157232243326993),(267,10552519497145680912406),(268,127006882013353),(269,8043708236829399703574),(270,270248416054075421),(271,74962256181109477985599553),(275,264937304471315608136696676370),(279,13355924648406880313355),(281,517964540790104090),(283,9150666050928169631809),(284,74962256185607575357104159),(286,819734301381148703),(287,9187564045424129581225),(291,1040449725315268631),(293,34760639186070447197601830),(295,7626953570371634206016490975977494),(296,2398328957551734112270),(297,119857371111438),(299,1121528813870252205),(301,8523382168583667310797),(302,1540279456911474758),(306,1121520566324584562),(312,4243016879569862082582),(315,1040445322906222615),(320,75264118786712700137881800),(322,9150449853955188408377),(328,1121525515335147634),(336,8301741981878041583640),(341,3357676757270472679438),(343,34456525915544701768908806),(344,100617462112370),(345,102816485367922),(346,792310944951432272216714477593),(347,100617327632498),(348,102816350888050),(350,34457595885251622315941919),(351,819754100241612915),(353,108208048306936699987476518),(355,8782565635006407006921443971874822),(360,120410953375858),(362,1824115085354983446),(363,9187577556224219463794),(364,62476170258213150600719049684406378540),(365,72846082648518057325363356),(367,7674777888648294695046),(369,284757040223115861970487861270),(370,12953264144),(380,544997683829014593),(381,2765619115073187683853327991137435515696070770),(383,557138303620693416452764680206),(384,11437526309087280939033),(385,8671010162719537586375),(386,9150602992287317287026),(388,4464404832252774834198),(397,134154512908402),(398,1396182408629731369),(400,1441187618846318617),(402,1121513419297931378),(409,129208120270962),(411,134704402956403),(414,34155733486830477442940945),(415,11585257898659702857778),(421,517972786523103285),(433,842271545871089778),(435,2250764014361208225820),(437,15705333875),(438,134705409581170),(439,75264524642091273853288628),(449,4362534960),(451,175926223011896),(452,4464621025927757307959),(453,175926222979120),(455,8265010619470997577759),(463,391858252256043039),(466,134705409843314),(467,7583834168),(470,12027736552154121953286),(476,1558296054712582170),(481,827030392408698227366784393233),(482,10268844128),(488,12175256457150223441930),(489,20106885871129542798737606708205666326),(491,8892389116448593272946),(493,193520556802136),(497,8892389116448727556303),(498,96722109214379864847237176),(500,8892389116448727556210),(501,8855419042361449373723),(503,193520556802128),(505,1693419987324829752),(515,157232243359761),(521,8855419053355559501905),(522,10268442640),(523,27505128679287941501263894),(524,43435675926542),(526,1837521980254511180),(530,4021867634162894471208),(531,3579064714900919205903),(535,1121523864994152632),(539,1540278906820018198),(545,264938815628590127523146489874),(547,1504246261309063238),(548,1504246261309063182),(549,1504246261309030414),(550,16949624552938797363943297042956271626),(551,927847631345090576),(553,544759813907237043329574289551),(555,113647624244424871515144248),(566,616566985831266862540575596744),(568,2398342468350616248334),(569,8892299034010014261387),(572,8670983143871089336518),(574,9187564043225575850098),(577,116562259992721),(582,1085485721588998279),(584,118211795902578),(585,616568194535689516738900328562),(586,132505379938449),(589,86446461225662594499076155),(590,8523413693780991590568),(592,981871040697942032),(594,72846267147486191104483442),(596,32038784983802034270830602),(602,120410819158130),(603,9187451444438664429682),(604,117112149532786),(606,1121523315909517519),(608,118211661160562),(609,120410684416114),(611,1657386792527724592),(612,542281213376511140662206455942),(613,7464223873909382567510261274902572),(622,1058470172011749515),(623,9187564034977091125362),(625,136905641074802),(627,616566986015693764833307975794),(629,972895731307700371),(632,3579082731498989117471),(634,1540279456911474710),(635,50032745373715),(636,124523824041332732282282032),(637,1657386792259289136),(640,72846451641947976275509362),(644,968389381894357081),(652,1855545175393804336),(655,972895730905047175),(656,216193674915266574),(658,9187564034978970435768),(659,2398328957551734079502),(660,927827844632526872),(661,1040455223410811022),(664,69823546729544850863652978),(668,9187564043223495450739),(671,123709622419609),(672,9187514494833447780466),(674,75264524660127114853007474),(677,100063678832688),(679,986407080079843475),(681,1085493967993495686),(682,436899197472727065),(685,2292152473086421863684081531125809),(686,1040453024387555530),(687,30790016974870),(688,544983387359035417),(689,8892344073855182692552),(690,124528251687765581851271193),(693,15100780560),(700,972895731106128019),(701,1010265461108056599137121198109),(702,927843788288942102),(709,66528238829624),(710,15436898419),(711,416),(714,8523328116583991533599),(716,71032915311550745426919631),(717,9187460451637516640371),(718,424),(719,26296534905575736283963406),(720,1585333595798167632),(721,428),(722,972895730904850567),(723,32438948806682),(724,3247018808627060531226),(725,2080587798),(727,117269752542751101043810383),(728,1504253408134668358),(729,6774587279018832520536411041497158),(730,6937391256114866212516770131591240),(731,6510280784),(733,1504246261309030431),(734,3579064714900986707990),(742,1121523865061326963),(744,6510313560),(745,1017933926604423282),(747,490282290121319704006060670990),(753,70730241089731879131857010),(755,8523382168583600005267),(763,34456489031063754745643026),(764,517972787932479526),(765,1117016966630621298),(767,136354475475033),(768,891425031574052344718489354278),(775,240188478504301524285701414922),(776,3579064711049407315990),(777,1085485721589457035),(778,972895731307430002),(782,1080950231963402264),(783,66196436693305054948745230),(785,1121511768218574962),(788,29319808829436374234161175),(790,2066283061724846440470),(793,74962256293718162717466831),(794,71032730740470033236230158),(798,864735114222419999),(802,1058458625931436205),(803,8560329705974331482318),(804,9187491979034468393074),(808,8892371098751481864399),(809,4464621025927824416824),(810,12322934001327489499150),(811,9150643533480191475826),(812,1080977173152120881),(813,8154429269961918849171),(814,9187564043226247241842),(815,72542633564358457529597978),(816,1058473471284658290),(817,124259646742642),(818,124259109585010),(821,67707889642668919230169110),(824,1121520566459342962),(828,9187564043225978830963),(829,9187537021627811831922),(830,8855491060922825105507),(831,9187564045425673175154),(832,4868318102952823195198354429829142),(833,986407080079966322),(834,777500097263769101223275757627),(835,436884901674221593),(836,8117553798412569755763),(841,112443752355270242096021554),(842,9187537022178641510514),(843,136903225057395),(844,63473070155292609173970966),(845,9150512907648506642489),(846,972895729294139506),(849,65289927304997659861041304),(850,9187491979034602627275),(851,972895730301067417),(852,1121515066753458290),(853,986399381619105906),(854,8670983144970533838963),(856,75264635322574959376261330),(857,74962256311735308865028210),(860,981886983817388059),(862,837755298705039387),(864,4464359791307088150553),(865,10552519497145680912398),(867,10552551026186196049974),(868,1441218405574451217),(869,62128917250127),(870,75264155635162102235725938),(871,175934276116528),(872,213856219643910),(873,8486466158039661658246),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,3449143),(882,69823509831548701609443443),(883,3514655),(884,3547451),(885,75263602214811197378969750),(886,282282671486287045049480110094),(887,864793393506426945),(888,990912325082046578),(890,75264155639667351533183090),(892,7084387480707046834190),(894,68312352552513623454531698),(895,3514649),(896,1585320401255915597),(897,1121515066619011186),(898,12618117929806504124441),(899,3383583),(903,1121530462063755417),(904,3547423),(905,702640711069327388),(906,3187043),(907,3187015),(908,252559415051268887885484711942),(909,3186987),(911,6490532023206920968054153402327046),(914,837748699890663455),(918,13577312604387052888081),(919,96725207695357269139218446),(920,4169401058206027399182),(922,3547439),(925,930967483754975380807849967688),(927,3318087),(928,3383607),(929,7083842490719061401614),(930,7711175920355039723542),(932,1017933926738862194),(933,3547447),(936,9150593972441799458873),(937,32989308665882),(939,1612345298024710199),(943,10551803352778528759833),(944,1288077325875011610),(946,299616249703454173364455268383),(950,4169401058206027079702),(951,3318091),(952,12765583798203610259485),(953,222656742391880),(954,1121520564580032626),(955,1121523865396904051),(956,224306009833544),(961,3187019),(962,71032915275520298536501362),(964,517946396431958042),(966,47834259308566),(967,58827899101234),(968,3514703),(976,3449175),(977,1117016964818419826),(978,3514711),(982,71032952232058840738758770),(983,63779392602162),(984,3514715),(985,35738087718941),(986,3431499767861029175324),(988,986407080079450226),(990,66196141802114400809312278),(992,53332421509149),(993,74962293200719307437867208),(995,517972787932512298),(996,3221569574),(998,105565599793213),(1000,1058470171944542394),(1001,11585073225236054728730),(1005,33853797224871843798065196),(1008,3416427),(1009,1099002568590942322),(1010,56628540211214),(1011,6510313552),(1015,1441187618846343197),(1017,3481969),(1018,927847086958313494),(1019,62871780058454819286016022),(1021,1504315534903877706),(1022,990912327095312498),(1023,3449203),(1026,1017931727581429874),(1029,132505983885488),(1031,3449209),(1032,11437526317884045189170),(1034,56628540162062),(1035,1441218405574565905),(1038,1639370192847331371),(1039,8338874179505261527154),(1040,53332421484570),(1042,292764764185214993),(1043,1950089428668399638),(1044,10551947485560401289245),(1052,1085497266461343889),(1066,1288061931101593614),(1072,1837521980388663321),(1073,1117016410699268112),(1092,963870386419859479),(1093,1360149214235279398),(1098,1080950781652107279),(1104,1441187618913443865),(1114,9150593984536695742522),(1131,1117025214175879373),(1137,2066283055127776673814),(1140,8043744286519219970071),(1141,2250768520160596975641),(1142,2398346977998698528794),(1155,70730646958599258543751206),(1170,1049459124130234482),(1172,9150449851753615007760),(1173,12322934001327489499206),(1174,14832836817),(1175,113813010628689),(1177,1612416773058781282),(1178,1360149212691685393),(1180,1085494517749383337),(1181,3088695),(1183,43432789852177),(1184,1288079525166702614),(1185,986406526230118514),(1186,1058459725644046478),(1187,3547457),(1188,2941215),(1189,436884901942657053),(1190,4464634540573453680695),(1191,1121528812863414441),(1192,8264979067335235330075),(1193,4362567728),(1194,119311441690777),(1195,3383599),(1196,12986944725439260139551),(1197,8855364983771751915550),(1198,8486484160886587252763),(1199,2892063),(1200,5301854230),(1201,66528037314615),(1202,14315218372491477352488),(1204,517946946456313882),(1205,4464625538324551704664),(1206,66527433523256),(1207,1058466873409683663),(1208,1121520564311597170),(1209,116008879734918),(1210,12618117929805699014681),(1211,3383611),(1213,3099395317540793450536),(1215,3481959),(1216,100948589850123809736286222),(1217,1053963273782313099),(1218,990912328974811250),(1219,972895730972352647),(1220,8338910223695174844530),(1223,8892299034010014236811),(1224,8302021239149329752179),(1225,4021867631414115401768),(1226,1058472916428152946),(1227,1360143716006101034),(1228,189172077151043598),(1229,1058472920589369458),(1230,175929444278328),(1232,113813010046991),(1233,35738154885145),(1234,114363101986887),(1235,48384350666774),(1236,100949475338879192359165966),(1237,1040450275608043655),(1238,1288079525166702606),(1239,1360145915297792014),(1240,708163969013848120577982390350),(1242,10552519497144875606038),(1243,175926222979089),(1244,1013423728900579470),(1245,11437526296992653131814),(1246,136355885252793),(1248,8670956116774760267930),(1249,292766964349452302),(1250,1058472919582482546),(1251,2629947),(1252,14905261979072161218600),(1253,33853797224876791600390188),(1254,1040449725315334286),(1255,1121523864993988761),(1256,3514721),(1257,3481935),(1258,4362534929),(1259,886437913989574825051809439842),(1260,1085494517682487497),(1261,120407060603014),(1262,2398342472750273388566),(1263,69520835551190740497858602),(1264,3416379),(1265,74962256293718162583183475),(1266,50031738740758),(1267,981890832175677464),(1268,1013431426891784399),(1269,1040449725382910154),(1270,8117553800061971415155),(1271,3481903),(1273,123709286916303),(1274,1630427866859126843),(1275,157235464626198),(1276,4169401059854355226653),(1277,2629943),(1278,9187564044875917443254),(1279,75264487744117670493724786),(1280,1013416022721683479),(1281,136354475982937),(1282,1292581477405999126),(1283,963857191877664907),(1284,1058472919313989746),(1285,50031738740750),(1287,1017933924591100018),(1288,3579064711049407315982),(1289,9150593984536427307062),(1290,213310893555784),(1291,120960977133715),(1292,1067473522573025395),(1293,1747449987975569480),(1295,15100796952),(1297,8043748803866770071667),(1298,8302003222002040750194),(1299,71032472508611135775236211),(1300,463919145969901590),(1301,3416411),(1302,11437233557518913028111),(1304,136904835915888),(1306,968388282987126926),(1308,2744607),(1309,2951834874649078087697),(1310,2914878330061172637727),(1312,175926223011888),(1313,990912328639283339),(1315,8634067138824910782578),(1316,1360118426768850985),(1317,8633787858466026315806),(1318,9187446934790850691186),(1319,8265123215508995563547),(1320,72846340956976084891861126),(1321,1950094376000806926),(1322,8523382168583599734931),(1323,132505111175335),(1324,9187564043225643245683),(1325,8892344074404670046384),(1326,1017933926738837618),(1327,131957301846188),(1329,134704335847539),(1330,864792845160382608),(1331,927847086958313487),(1332,1035947773277192231),(1333,113812741693455),(1335,17833685210871661313736710),(1336,1918659564040838266886),(1337,3947837442596651810822),(1338,1318502717786347765769675554766854),(1339,3416435),(1340,1360145915297710094),(1341,8264825958692135837751),(1342,1630414672786972770),(1343,7600878292668978028559),(1344,1116976274834137143),(1346,1117021362931564587),(1347,75264524637605818181296335),(1348,8080448617439472869519),(1349,132505379938511),(1350,8670960626972531286130),(1351,11585073224686030372890),(1352,129207784136843),(1353,1058466322848465038),(1355,96723216208178772049739824),(1359,986406529451647123),(1360,9187564045425672847533),(1361,34458555115943455212625958),(1362,2398324453952106733582),(1363,8486466157489234174016),(1364,11807033199946923253820),(1365,9187559539076192723097),(1366,1085491220020134095),(1367,1058466323049865370),(1368,131951059542065),(1369,8523382166934332252302),(1370,36271648864101102483046444),(1371,7969961830324536705174),(1372,1035927979517337616),(1373,8302003220902328230038),(1374,1058473471284396146),(1375,3449191),(1377,8302021239695461113970),(1380,1585333595798208599),(1385,118211594494102),(1386,120410617782426),(1388,123709622509772),(1389,1116992773347090480),(1390,747746613439941906456316837930),(1391,8080367511959618904086),(1392,136904298930380),(1393,864793390217691179),(1394,10588822941716185341966),(1395,1013409981984587792),(1396,123709890977992),(1398,9187464955233519591538),(1399,8634112159971199967296),(1401,136903694032953),(1402,9187564043223428407410),(1403,9187577558973267247304),(1404,233649442471950),(1406,132506252378321),(1407,5050916749138885196864423306862706),(1408,1581110),(1409,34456636623030742931537938),(1410,986407080079573106),(1411,968386083359498375),(1412,9187460449436949430387),(1413,9187564043226246914162),(1414,1058466322915647686),(1417,819734300642762767),(1418,58827831918618),(1419,1585333595798102089),(1420,1288077324264357913),(1421,11437373169657520209951),(1422,10588822942266880737311),(1423,1058466323519627468),(1425,4169401059855831392281),(1428,1121520566325100658),(1429,1121520016703504534),(1431,8080637785666051260531),(1433,70730278001254769113022668),(1434,1121528813870252208),(1436,931027632500442595834974445593),(1437,9187564043226247192749),(1438,1085496168627806416),(1439,1121525514999603314),(1440,1040449725517127830),(1441,7674777888648898789520),(1442,1013415479811244048),(1443,15827824379233628250182),(1444,1085497818096238760),(1445,544999332492271641),(1446,12765664862997775466522),(1448,1085494518957400233),(1449,74961665777194034512265266),(1450,9150638968851158327395),(1451,8080281956762583310425),(1452,8670956121169920614514),(1453,9187564045425673248975),(1454,123709823844433),(1457,1288077325875011598),(1460,15100780568),(1461,1058459725509836934),(1463,75264524660120517112094834),(1464,104576031409769848825667615),(1465,8301746486032659988614),(1466,118761685926023),(1467,114363102478471),(1468,968389382498762887),(1470,1085491219147604103),(1471,8486475169637500305608),(1472,1585329197751697487),(1473,8486466158589753508040),(1474,13577312604388260962369),(1476,1121520017039089872),(1477,195614173428622344027323490319),(1479,1017931725836279922),(1481,13208413754460270772294),(1482,8892321555856307388570),(1483,1121523315976634537),(1484,9187537018878160076914),(1485,1121523315976364201),(1486,463914196288331787),(1487,11878801464),(1488,8560329705974331457736),(1489,1040455772629557383),(1490,1121530463808970968),(1491,4362330129),(1492,11585037213481465954335),(1493,792375319292005981896594251817),(1497,83566574952471),(1498,9187564043225978699891),(1499,1121528814205788361),(1500,1058466873409683661),(1501,58827899101210),(1502,70730683825120790760251596),(1503,75264118786712700272099528),(1505,1121530461929537689),(1506,986403780672577675),(1507,1504245711217672223),(1509,968391028141899890),(1510,216193674915266577),(1511,8707921672962785788108),(1512,238048629743633),(1513,8670983144970466771151),(1515,1121528814205984976),(1516,1288072926217846801),(1517,1441214007528054809),(1518,517946396499173398),(1520,129206643695786),(1521,1842020078430904330),(1522,15090724729618677481482),(1523,517973337956999210),(1524,75263639076759851607670918),(1525,3506368),(1526,9150593986729276547159),(1527,16107700273),(1528,4206335084793312657414),(1529,4464621029226359300152),(1531,108203325485551235583762470),(1532,299601136654793800023653040134),(1536,8560329700476840362167),(1537,1040449725516931207),(1538,34155733450810477121011761),(1539,355825057190371350),(1541,14831853656),(1542,8855446074959296397370),(1543,1080993118353596618),(1544,517972784979566618),(1545,1080993118353457354),(1546,14832836705),(1547,31736405927919789812039686),(1548,1035934026898915352),(1549,1288131758613823502),(1550,1117015867454496920),(1551,8855446074959027961910),(1554,30830486416546749686562822),(1555,120960977616923),(1557,118211594018951),(1559,517963990832963606),(1560,12323321319691535917070),(1561,104576326557677773400432651),(1562,4132561606655254822952),(1563,1098993768202395762),(1564,1121520014421336178),(1565,14026547288),(1566,1121523865665069209),(1567,9596821526),(1568,9150449851754151944209),(1569,8670960626972464095346),(1570,113813212414094),(1571,8302030246898272804978),(1573,8301976199303757561872),(1574,1441218405574606903),(1576,127558852821063),(1578,1085496717980950733),(1579,8855473096552094556231),(1580,1585329197751664719),(1581,118207567044679),(1582,175929444278332),(1583,9187564043226314096813),(1584,10537345040),(1585,8892371093253520957623),(1586,508963386432938001),(1587,127008761258150),(1589,11878801468),(1590,1040450275608019079),(1593,118207768879242),(1594,50033080918045),(1595,235301998436383),(1596,1932106369059192911),(1597,31737734264651877200789532),(1598,14351976757596132556806),(1599,1085496168560730313),(1600,1666466566462398514),(1601,120960977158219),(1602,121510733349021),(1603,1067469673812541582),(1604,181974812164168),(1605,503637843795665278202165327131776219758632),(1606,13651113095329265180691),(1607,1044962122311057576),(1609,1121523315238314134),(1610,8560298174175708389433),(1611,66524815761425),(1612,1058466323184050376),(1613,1085496718383489169),(1614,12618090908207934595091),(1615,1085496717980852429),(1616,1121528814004502732),(1618,136903762043084),(1619,8670987640872774353051),(1620,1121523315976560841),(1621,1040450275608289415),(1622,8560329705974532849870),(1623,136903761952921),(1627,1121528812863561843),(1629,2080555025),(1630,157240296464398),(1631,8670987641972487307402),(1632,1121523865061171353),(1634,1121528813870399704),(1635,9150593972435423985728),(1636,72544220164525770350887084),(1638,8043600154838469697559),(1639,1612416766616059942),(1640,108208048433055081739894822),(1641,1080969476167909432),(1643,864788446711185552),(1648,1085496168560664777),(1650,9150422813657874776121),(1652,130306826453197),(1653,986403230916870298),(1654,8043708259925788049435),(1658,195166803951656),(1659,1085497818096500936),(1660,1044962122311327951),(1664,1058462474557808840),(1665,1058470170803519626),(1670,32039633624114613744893962),(1673,128657490829387),(1674,986399382491603098),(1679,1040445877025063113),(1681,6287829244992428595538186706436102),(1684,9150666030035837517881),(1692,1085496168627699915),(1694,1058460275534569670),(1696,9187564044874642219212),(1702,1008919576832638991),(1703,10551947485560669921311),(1705,1121528812594897041),(1706,1080977170870697999),(1708,1044962121035997319),(1710,124527033950455139498917953),(1713,1121523315305160857),(1714,100067437764751),(1715,12618036865563303231567),(1716,1121530463137489065),(1723,1058470170803470504),(1726,1085495068377948360),(1728,8855365002463449587776),(1746,7600923335263932358715),(1747,1116992773347090489),(1748,9187564043226247004313),(1750,968387729405624455),(1751,1842004685268148230),(1752,213309618290737),(1753,1824007878944710662),(1756,222105711312945),(1762,32039412254177976394047494),(1764,9187564045425740357849),(1765,124528251687765581784162329),(1769,4868347819558284353864306998370330),(1770,1040448076048335047),(1773,968388282986668167),(1774,118209782145162),(1779,1121523865061097589),(1783,98416425255046),(1784,986402131404865678),(1787,8043618185727237677083),(1790,130875075275209289555501070),(1792,1040455772025569414),(1793,86445797025779051504599071),(1795,8892339564757392293904),(1798,1040450824827379878),(1800,1040455773166624934),(1801,1612398074918617126),(1802,1040449725651321031),(1804,8523413693780991590534),(1806,117276946628805965713432614),(1809,164380478373928),(1811,1612345298024603689),(1812,11437499272096421175334),(1813,977399330801049742),(1814,1044962121573064870),(1815,1121528813870227632),(1818,1035951071812124711),(1819,1085496166949920910),(1820,1121528813870399654),(1823,9187564043773251289260),(1824,1049465171377447046),(1825,1035947225669755014),(1827,8634112156672665083962),(1828,129207784546474),(1829,113260302041103),(1830,8634112154473641828406),(1831,12322888959833724805134),(1832,11142315362309506523184),(1835,12617969311018801094687),(1836,14905446625006609326090),(1837,7600896314770914394139),(1838,8855274911783164182555),(1842,1288116360685477914),(1845,475423984420481293670821388302),(1847,66526963753040),(1850,65893541407852058580328512),(1851,123159933321309),(1853,9150566928848098377817),(1854,1085495068646342832),(1855,104576326557677776622018591),(1856,224308023312483),(1858,1499200),(1863,13577348635934797389872),(1864,1085494518957547689),(1867,1121528814205984944),(1869,1085491220020134100),(1872,8486430102296889712670),(1876,1630362445917470779),(1883,1121524415823773900),(1885,1058466322915647630),(1886,8560262128886417915934),(1889,9150422813659485626426),(1892,8597218685024632193230),(1896,1085491219281461263),(1898,1121514518809747640),(1901,927841589400092687),(1902,1013431426891849943),(1903,1008925627905581208),(1907,1058466322848104590),(1909,113259362132049),(1914,9150666051479267508390),(1915,136354877808745),(1916,1062978719843827884),(1920,1080993118353195178),(1932,1058466323049701515),(1939,11437499272096421175318),(1940,136901614297260),(1946,1035941176207327271),(1958,7896044219949998620695),(1959,8486186851288941322263),(1961,3948013095078022340625),(1962,1117019163639873575),(1963,1288079525166702609),(1964,1085495067438088337),(1968,11437373169657520111647),(1969,747734221765796387574675292166),(1977,1121523315305357481),(1980,355810761391726614),(1983,131954281414705),(1987,9150688561780017922200),(1991,91284894117785883143143462),(1992,1080993118353178669),(1993,747746613329252432615513079848),(1994,1058466322915647503),(1996,1040445877024596103),(1998,1058466873409659027),(1999,113813010571345),(2001,1058466322915647623),(2003,1751932692720738310),(2005,1121530463808970936),(2009,436884902009831455),(2010,1085496716705767594),(2011,1085496717511073962),(2021,1751930493697449994),(2025,1013430876934668495),(2026,15089729419809256800296),(2030,1121528814205984849),(2031,1612416773058781222),(2035,767614100285683726121861111835),(2036,17833574498879822037737478),(2039,7504788693721075031186426613301288),(2040,8195009592078595304595239553302568),(2041,222653185146895),(2052,1639371844329496620),(2057,1010267275345448851108805279782),(2058,7261399777570449922909246547361830),(2060,1288079526509109279),(2063,9150404801458388541468),(2066,3209985700644520189978),(2068,13208332681419566997559),(2075,1121528812259319953),(2077,1085496717980688557),(2078,1288077327485624345),(2079,8707921672962383143112),(2081,32039965665507386935296006),(2088,1121528813870317752),(2089,240186664156269352916145717279),(2093,986374640459923590),(2097,195167676432433),(2098,8302021240799134081227),(2100,111829881506892948957519927),(2104,72846304000435343800713398),(2106,13208386729564038815799),(2107,1008912429671514140),(2113,1080992565912535083),(2114,1288149352678932494),(2115,927843788423381007),(2118,9150512885652569923662),(2119,9150566947541339070491),(2120,9150422813660022513722),(2124,981890832175677456),(2128,927847636714889231),(2132,119859249930267),(2134,9663930383),(2136,8117414155483744403483),(2141,113257281757265),(2142,15704997931),(2143,1058470170803527819),(2147,8523368657783106977930),(2149,596757829619378413292138127536),(2153,869296992932020240),(2155,1040455771018895529),(2156,7896044216647773003834),(2158,1288079523287638033),(2159,1288149350799868048),(2164,1058460275534078091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fc461807d1415 0x95644c88af06ee 0xddc47f8a0b1185 0x90c2fb42599132) (w 0x13dc09d8753040a 0x21fc3e6895301c2 0x1e402a83ed0372 0x23fc46182e704b2)) (q (w 0x235444c83772152 0x23c129413b86e6 0xddc44c82539186 0x954423813b11ce) (w 0x392a09dc37b05ce 0x40f442742558372 0x197a12cc8b31106 0xfd4117427f9cba))) (q (q (w 0x1d4c17585aa845f 0xa8e4e688f2851b 0xa94340902504ed 0x233a15dc3eb117e) (w 0xc7c42942c195c6 0x3e8c02342d391ca 0xbae199881e85c3 0x2f9a17ec4650c3d)) (q (w 0xe8c20c434d8496 0x1d603a88aa870b 0xc3428785ed1d79 0xe0c36581af09f2) (w 0xf5455a438d82d2 0x29041c58c59059a 0x2e921c8c7630f76 0x38fa1c9ce2f194a)))) (q (q (q (w 0x41421d4c6030a72 0xe4a1dace2f194a 0x1b021dac3b505ba 0x271c62643c1854a) (w 0x2c5c30743c78fa6 0xf5637389d10256 0x1b7a1eec46f1435 0x15c2d5808b027e)) (q (w 0x1b9c09588610262 0x107c3f341318b46 0x168c3c884610892 0xa4e149893887bf) (w 0x13ec263824d0721 0x23240a288b087c3 0xf343688a1a87cf 0x155c2238449002e))) (q (q (w 0x3f21fac12b027e 0x14742e840fd8daa 0x147450a43f9942a 0x1b9c0958fcb0c52) (w 0x39c4b0440d8b46 0x10a629684b68833 0x10e6111822914e1 0x323a21dcff303a1)) (q (w 0x1b543be44478666 0x273406680ba88a3 0x123e6428c42819b 0x2ea258c4c1186d) (w 0x2b4c1cd44b78a1e 0x131651c85ba8977 0xc92263c2870db1 0x9428244db8922))))) (q (q (q (q (w 0x40608080528a73 0xad215fc2bf06b1 0x71a15ac1690ec6 0x38ac286453d84fa) (w 0x127c3d745438a16 0xfd420685aa8aaf 0x52c37387910aee 0x1b2c23285a30a46)) (q (w 0x27920a5c91511be 0x1b7c20e456781f2 0x16460998ade8aef 0xb0a2c9c0dd1609) (w 0xbd4282830d073a 0x14c2161c0dd004a 0x16e665286cd072e 0x10fe3e0843f0ee1))) (q (q (w 0x17e209fc13f0b55 0x2e922ecc015002e 0x292216ed05105ba 0xa640c645df840a) (w 0x6360f2902905ee 0x2b72213c42700ad 0xd7c52045f786be 0x3a844ad85bc8c5f)) (q (w 0x1e8412784f48b7b 0xf6a127c80f0dc6 0x1d945a344f592be 0x108c061463998ee) (w 0x1e941e580170092 0x269c2d580570ba2 0x30bc33588f50b46 0x30e25a8b28802f)))) (q (q (q (w 0xf2c2da87171435 0x17442db87a50236 0x9b459a411b8b46 0x1441c245b588be) (w 0x359c0b180850312 0x1e844e985b108c6 0x17442db80f70e22 0x28a401e814f0b3a)) (q (w 0xc345cf40518746 0x197e36e872282c7 0x622335c95111e9 0x1b9c4108b4d1b8a) (w 0x38a2336c5a30f62 0x1a062f683f31276 0x18e20c9c0f90325 0x2f8c20e46398a2a))) (q (q (w 0x46e08d82e31042 0x294c41a8c310bad 0x76c2d187911bfa 0xf439a8f7f04d2) (w 0x22bc6a788c28baf 0x30cc505469191fe 0x229444d8df70236 0x19aa357c5a30f62)) (q (w 0x1abc07c876105c6 0x1abe47985a30dce 0x25aa35bca13183d 0xc641e946c18a2a) (w 0x24fc41a43d381f2 0x1bce58e8b628d8b 0x1bde1648345055d 0x226c43482031145)))))) (q (q (q (q (q (w 0x1f9c22083b88df7 0x110619487ee8773 0x103237dc6fb1149 0x230444d840d962e) (w 0x1c5e2d189d10e02 0x245c3148fcb0b5d 0x168c373812b115a 0x248c1ea88ae8b5f)) (q (w 0x1b9c0c485ab0772 0x143c1e143b98b46 0xd744a681ea8787 0x36c439085fd0d1a) (w 0x1b4436a87df0ef2 0xf5613a80190dbe 0x1b741fe801b178d 0x9ac1a48ff10ede))) (q (q (w 0x17f638b88b88037 0x22a450a83f118f9 0xfc62d186e70256 0x20ca129c18104a5) (w 0x5140c84717837e 0x3e402c88f28e3b 0x1e4123472181ba 0x3c48218b4c848f)) (q (w 0x2244e688f30466 0x1ec406e80790106 0x5142d189e51416 0x46c70384588e57) (w 0x27344798b4d07da 0x37403c808300fa 0x2ac4f28a0b1456 0x213a399c1450baa)))) (q (q (q (w 0x2b45a147398e2e 0x14ac70883bb2196 0xfb402a4753890a 0x69a3aac079169a) (w 0x1d6e129818119da 0x1d6c12987331185 0x12142cc86508ecb 0x2e9c38287388b33)) (q (w 0x168c3d288b11182 0x23cc253872b0ca3 0x94c30c87650b32 0x12dc47942538eb6) (w 0x5143aa8a0a896f 0x129c0558a2b0ca2 0xdac3b2875311e6 0x94e0c0875b04a6))) (q (q (w 0x91e4f282471415 0x494364835f1391 0x2842092c6d10dba 0x166622f8489215a) (w 0x14bc4aa8a8b1a79 0x3fcc39e465190ca 0x1b2616482ad855a 0x103c37e89c503b1)) (q (w 0x198237ec3330012 0x19941cd83b30c0a 0x2ec37e800b056e 0x2d445d18c9f1336) (w 0x1b245dd46fd8666 0xfb40a28b1509ee 0x3d4c423848908b2 0x175417386ed00f2))))) (q (q (q (q (w 0x1bf4461891911aa 0x2d02364c2530eb6 0x1e4155849f18e6 0x116c60e840307da) (w 0xeec05d8bbd13d6 0x374308890a8557 0x117c54584911682 0x2ec1eb850f0556)) (q (w 0x9b412842ab828a 0x14d486580790272 0xf5c15584850a56 0x230c46a81450176) (w 0xaae364875b04a6 0x100e35c87cd0419 0x280c48583d3115d 0x23541e9c1451246))) (q (q (w 0x372c5b484028dfb 0x22bc383831901f2 0x1bf446a89230d22 0xaac46186c911e6) (w 0x1454308440384a6 0x227446988cb01f2 0x100c22f848507a6 0xaac47988c3028a)) (q (w 0x94e364875b04a6 0x116c0ed807914f1 0x94c47f42ab8bd6 0x143c0ed868084a7) (w 0xf4e05d8e1119f2 0x22fc201c46505f1 0x22cc46085eb9172 0x8ac1fd84f68c23)))) (q (q (q (w 0x2b7407e878307f7 0xd7c39a811b0db2 0x2241948323064e 0x279401e88210106) (w 0x9f429e83a701d6 0x175438e88e111ca 0x236a340c14505ce 0x1a060a286810322)) (q (w 0x23f447d840311e9 0x94c308868111b2 0x157c14e855a8c23 0x14740bd85fd01c2) (w 0x226c14288b9117e 0x1a0660688b31182 0xee2348cfcb0db1 0xee60a285a30f62))) (q (q (w 0x94419e807b0c1d 0x148c0d888370512 0x194c31688531b4a 0x1a6c15283c1078e) (w 0xee447088e5113e 0x94c3088681028a 0x2141438a74867b 0xd7c07a8a0b02f6)) (q (w 0x241415283c70c5a 0x236c45287511212 0x94c3408145067a 0x12841f2433d8c22) (w 0xc644a382891cf6 0x228c01e817b0d96 0x236447e88fb11ea 0xcf61298611067a))))))) (q (q (q (q (q (q (w 0x25841dcc1830a79 0x22cc45f83c18322 0x36921f2c253078f 0x282c4a38c5d04aa) (w 0x1c744708181007a 0xcf41f2c25307ca 0x12865d988ae867b 0x13e219ec33d11fd)) (q (w 0x3a23ac28908ea 0x3344278ce52122 0x15c171807911e6 0x1b9c37f843d0baa) (w 0xee401e89470b46 0x46c479400f8286 0x37403c8083139a 0x3c2d581890237))) (q (q (w 0x10f42ea85a30dce 0x143c05d88b4801f 0x22fc00788b88287 0xe9c0df8ce4801f) (w 0x3c45f82e38e4a 0x3e19e8253116e 0x1754505811b13c9 0x242408dc145087a)) (q (w 0x13e608d89048773 0xd7c307c22b15b9 0x317413e872b0646 0xf44a38735133a) (w 0x1846173843d0baa 0x13e2340c0bb11e5 0xcf412983b90c22 0x133418143b9801e)))) (q (q (q (w 0x11644bd88f90607 0x117c237822b08b6 0x1e41938add0a32 0x14f41d3827d05f2) (w 0x1cd462e835f06ba 0x175401e8169128e 0x23f400782e7067a 0xee447a825311f6)) (q (w 0x9fc0dc88948773 0x211227cc1811416 0x317403e83610086 0x184401e8a0b128e) (w 0xcf400783b909f2 0x325c41d404384a6 0x21cc0da81b910ae 0xf44a38c5d06c2))) (q (q (w 0x10c308c8fb11fa 0x3e129800f0772 0x34a415d80791415 0xcf412988ab117e) (w 0x194c45c4043801e 0x91c15dc8c1050a 0x175435780bb0a1e 0x10c007833d087a)) (q (w 0xaee0a182ba848f 0xe2418c84b70ca5 0x23f447d88f51146 0x3c19e8253048e) (w 0x21f40da8ada848f 0xa2646082890f66 0x6fc09c8bb30c59 0x5141528289108a))))) (q (q (q (q (w 0x11e2144c8c1115a 0x226a1dcc0bb0776 0x91c021828912c6 0x353c4574043801e) (w 0x1c4403c852b11e6 0x23ca144c03d1416 0x1e42958459015e 0x5142d18a0b0f62)) (q (w 0xcf41448042815f 0x228a021c247001e 0x91e47e88fb12c6 0x3e129800f0086) (w 0x10e1f381911189 0xcf650580790199 0x22c4464811b1195 0x1f462544798086))) (q (q (w 0x2be4588a0b015e 0x3c464804308f2 0xfac0c888e0801f 0xe4427d447984a6) (w 0x1c74460439188ca 0x1e441fa44b791ca 0x168c36587e70e22 0x22e42328191007a)) (q (w 0xfec7f943f58e3a 0xd7c0e88f930ede 0x9f40418323064e 0x208439a83a701d6) (w 0x33b446d8a0b007a 0x60425b83f51166 0x23f21fac2e70baa 0xfd447a841305f2)))) (q (q (q (w 0x1474164855a87eb 0x17f40bd80e10abe 0x22e444d88c10d96 0x1c842d743fb850a) (w 0x2dc40a544b7915a 0x164283849f07e2 0x12dc58b8e6f11e6 0x20845c0850f09aa)) (q (w 0x22c0a284650d96 0x1eec4f280dd1416 0x52e2d187b102d2 0x3f2c1af835d098d) (w 0x1d4445280e10706 0x282c4f280850296 0x3c23c83f507f6 0x11e41fa821f04a6))) (q (q (w 0xe742d8414b84a6 0x3741b0850b0f6a 0x143c291851d11e6 0x1f9c4ee80e10f22) (w 0x22dc2d186cb0712 0x23d445184130632 0xfd40a588d911fa 0x1f320a5c47904a6)) (q (w 0xf940a543f18ad6 0x6fc41b414b91fe 0xfd631980ba87cb 0x21f40dc8f531089) (w 0x2a141a743fb86c2 0xfec62e876312ee 0x31f21fdc145122e 0x11bc2ba8a1b1a1a)))))) (q (q (q (q (q (w 0x1744044808308d6 0x22e40a1853d05f2 0x104e30c843d1182 0x1b4441087e91039) (w 0x9f448484cb15ba 0x3ac1af83a7059a 0x5a43f8803d0e6a 0x16447980f117f2)) (q (w 0xd7c044808301ba 0x3ac50589e5059a 0x17542098145074e 0x914310441385ce) (w 0x1c54370864f0b92 0x28543bc873b18ba 0x15d44a3880d0fc2 0xc8c193846b08de))) (q (q (w 0x174401e81690156 0x50c45e86530b6e 0x11e62ea88c11172 0x177c1af835d0001) (w 0x26745d4827d0f92 0x1cd43748a8518ba 0x175448b803d128e 0x3c4538400185ce)) (q (w 0x1e406e89cd11e6 0x2794191832706be 0x9f43a180890106 0x11e400083a701d6) (w 0x3c129891f0826 0x13e445f40018296 0x94c00082e30827 0x23cc078843a85c7)))) (q (q (q (w 0xc9c1af80790a56 0x9f43a189e50646 0xb8c1fd83a701d6 0x94c00080b90826) (w 0x25ea000c14b001e 0x11bc22d84590606 0xd7c03c845f08d6 0x1d0c17c8323064e)) (q (w 0x23f41d380eb04fa 0x9f430742e391f6 0x31741af835d074e 0x23e401e89470e6a) (w 0x52c17385d505c6 0x94c00088fb116e 0xb8c30888f485c7 0x61298001116e))) (q (q (w 0x94c15dc2bb117d 0x3c05c80010296 0xc0e129891e85c7 0x4456872113c9) (w 0x24a21fdc2e3001e 0x5a437d84750362 0x2e43a88da70632 0x3c1fd83030002)) (q (w 0x229450986528827 0x2af440784568877 0x40940ed870b0532 0x10ec39088e31a9e) (w 0x104c47981450666 0xb8c18183fb07ea 0x3c12980b90666 0x22fa171c0010296))))) (q (q (q (q (w 0x94c460889b12c6 0x94c11c43038002 0xa8a1fdc0010296 0x279403c80dd01f2) (w 0x104e45682a39416 0xcf61d3833d1b4d 0x3c43bc8fd5044d 0x2794410857508de)) (q (w 0xc9c45484f11cde 0x51418c87510646 0x89c2b3843a844f 0xfec209833d11e6) (w 0xc0c17180010296 0x40a583030512 0x61298001048e 0x3743a240438086))) (q (q (w 0x14ac4e6845b1196 0xccc46786ed00f2 0x2ec1dd83f50a1e 0x13c20a5c2e70baa) (w 0x6fc4658cc707ba 0x3c441a88510da2 0x1f4044808301d2 0x52c4798a0b13ca)) (q (w 0x22c41f388c9001e 0x10c129800111a2 0x3c151889c801f 0x446488b10086) (w 0x60472588548003 0x6a007c03d0e22 0x1e440a0813d07aa 0xf439a80570b46)))) (q (q (q (w 0xf7c0c8826f04ea 0x5a43dd88e7162e 0xf439a89470e5e 0x10e04788e68037) (w 0x6e021801b1215 0x29dc4618923034e 0x42a885d50156 0xf0a0a5c64d0c32)) (q (w 0x168c2db87110f22 0x29dc00d4227807a 0xe4200dc1910156 0x1a3464642478fe2) (w 0x1b443bc85ab017e 0x29dc36c86e11f4e 0x11bc044808306be 0x2ac191832708d6))) (q (q (w 0xe9c17c853d01d6 0x248c201891e84a7 0x2412144c8e70296 0x52c14488db0782) (w 0xfb43c986548297 0xa2613e863514a6 0x9bc0338fa712c9 0x6443a180f704ea)) (q (w 0x19e28a808f084e 0x193446185d51246 0x52c00083e911e6 0x247423282888547) (w 0x1b2c0334289811e 0xb8e47980678a2a 0xccc16888050cad 0x42ea828905c6)))))))) (q (q (q (q (q (q (q (w 0xa8c461814b0666 0xa0c1438b8a8297 0x91a144ca3d00ae 0x242a123c7630c5e) (w 0x2a44492414b8296 0x29741838def157a 0xa8e19980590056 0x16620a5c14b11cd)) (q (w 0x321468a82e10266 0x302c0b342e38816 0xf8c479851505c6 0x102c4ec80110302) (w 0x52c00089231216 0x37c4513905a85c7 0x14f44a5807910fa 0x2304008840b04fa))) (q (q (w 0x52c0008909123a 0x1e4497430385c6 0xc1e45f853d05f2 0xbe43a1845f1f29) (w 0x102c183891f04fa 0x40a582e30606 0x289c82d88748607 0x3ac03c83611be2)) (q (w 0xc0c45c89050a7a 0x52c008840b05c6 0x3e412742e38002 0xb8c19987d0849f) (w 0x52e46a80010296 0x104456c854f218d 0xca410642e3880a 0x142c09a886501ba)))) (q (q (q (w 0xedc43f87cd0d4e 0x457485851dba 0xc0e09981a6841b 0x230c10683078ade) (w 0xb8c000814b1246 0x39f2106c0010296 0x161430287cd18d6 0xc1c171cae90b02)) (q (w 0x2e9c38b8f4c860f 0xcf6459818112c2 0x2d721c8c14b041a 0x15b452d844909b2) (w 0x168c099826d0f22 0xede04781910e86 0x6d442983290b3d 0x20dc13d847110de))) (q (q (w 0xf0e0c08ed1092e 0xe4417183b711cd 0x834356830707da 0x21ea183c14b0002) (w 0x3a413e8ab10c3a 0x6444b08743026a 0xc1c10688f3011e 0x6e46d2420d8722)) (q (w 0x23845d380eb106e 0x52c1838391041a 0xc1e0c0837c841b 0xa9c0a6420d841a) (w 0xc2607c8308829b 0x39f40ed826d1385 0x16143028c670f9a 0x5c21c8cae90b02))))) (q (q (q (q (w 0x117c099856907da 0x3a6c2e085d3096a 0x22cc84381718722 0x5c21c8c1810666) (w 0x17020b8c333011e 0x5c447283c305c6 0xa8c47985010722 0x5c6000814b041a)) (q (w 0x160460780730cad 0x74c77c40738666 0x28246338ef505f6 0x340c005840503e6) (w 0x13741998a0f0546 0xa8c507817100e6 0x83419980010296 0x12d44ca82ea80e7))) (q (q (w 0xdf20b8c3330ba6 0x158a039c18100e6 0x27a468f420d93b2 0x8340ea42a395d2) (w 0x3e741dc8991163e 0x35644b7802505c2 0x102c151804703e6 0xa1407c8270804b)) (q (w 0x1e40128251115e 0x1214558845d0d66 0x11fc24383bf0266 0xa8c17080470ade) (w 0x1cc20583b911e6 0x2142012c0010296 0x9446a4073831e 0x239c0478c1a804b)))) (q (q (q (w 0x52e0c085a30dce 0x7fc00c865f03d5 0x29e40a0813d135e 0x644047801992c2) (w 0x1cd417385d50036 0x154449188e7007a 0x6e00088c30c9a 0xf520c7c467044d)) (q (w 0x6441ef8141027a 0x2c5c047896114f2 0xf439a81690f76 0x248c461890b0a96) (w 0x19342ea88e71232 0x99a00dc0250036 0x23c13e824712ae 0x2304484891d150a))) (q (q (w 0x17ac45941d591ca 0x24541ea8a78841b 0xf7c0a0813d04fa 0x6444b08b170e86) (w 0xf439a85d5011e 0x2382113c1690f76 0x14f2113c22704a6 0x89c48282519a9a)) (q (w 0x17540c081d5041a 0x2f7200dc01b004a 0x620eac75101f2 0x604173819114ce) (w 0xf439a88c50baa 0x6e00d88d48033 0x3d8c0f5c72303d5 0x2a106c0891fe6)))))) (q (q (q (q (q (w 0x89e5d180110bce 0x8363a1820d12a5 0xc8c10687190885 0x5fa106c22b064e) (w 0x83421187ef18f6 0x269c12e80f70946 0x2464155839d193a 0x14547378ac908be)) (q (w 0x1cd44a385510baa 0x5a440687bb007a 0x230c17385a30f4a 0x6c11388f31246) (w 0x242c000802506d6 0x92434789ca84a7 0x5ec626858b12da 0x50c44d82850b6e))) (q (q (w 0xf4a0a1c5d51172 0x22ba138c8af0632 0x23cc0a78515049e 0x2292155c36b04e2) (w 0x9c447982ab03aa 0xf44a382530286 0x941b5864d1246 0x128c12e41438036)) (q (w 0x11bc22d87b5073a 0x2b2428a851908be 0x1e940b487bb1cde 0x1334602894b0b46) (w 0x75673785511566 0x20c40ea80790a79 0x22ac21d84750646 0x5a40a78515049e)))) (q (q (q (w 0x1d441528b1a83ab 0xaec49181d5114a 0x23cc0a786e304a6 0xdac000814313c6) (w 0x6e46a801b004a 0x441688ddd1681 0xd8414687ee8287 0x7560b48763026a)) (q (w 0x16ac2b98133012d 0x2d0406e824f8ba2 0x94e05d82d10a1e 0x1bc4138c9830015) (w 0x143c27a89f6851b 0x1624569853101ba 0xa342b98c850b0e 0x2122155c2d11806))) (q (q (w 0x4d419489430212 0x1f340c880e10266 0x230c491801b0002 0x396c6d28bba8577) (w 0x940c082bb11be 0x42341ed42bb9186 0x25c3dd81090ae6 0xaac4ed81691286)) (q (w 0xb4460180250576 0xaae485801b0002 0x230c2ea806711cd 0x242c49182ab11e6) (w 0xaae232891e80cf 0x23b215dc08f0c3e 0x27dc47342e384fa 0x9460c0825085d7))))) (q (q (q (q (w 0x2c5c28787db12d9 0xd744e88b0511ce 0x3ecc63b824901ba 0x22bc18c854b13ba) (w 0xe4607a818a85f7 0xede32685d505f5 0x19c2ea806d11cd 0x1b649188f30a2a)) (q (w 0x6c00088c3076e 0xede32680671246 0x242a1dcc94311e5 0x143c2c943b7876e) (w 0xbec18c865313ba 0xe2435b42fb915e 0x230c17d88f300da 0x248c00d80010baa))) (q (q (w 0x8ba036c3b700ce 0x74406586dd0b86 0x3bc47987e106ba 0x384141828701ea) (w 0x28f414483090156 0x236c4528751120a 0xedc03689031172 0x248c00d80250002)) (q (w 0x16442d5406780ce 0x1754106891880db 0x83601e873505ce 0x25b43f784d718f5) (w 0x3c407b820d0b16 0x17443b1842300da 0x14542a881691cde 0x50c47980251186)))) (q (q (q (w 0x248c033890b0002 0x37434c420d8036 0xb4428783191682 0x1b2117c0bb115e) (w 0x8bc47985150222 0x19c49180010036 0x12048384283841a 0x12d434242898766)) (q (w 0x8bc18488f285f7 0x19c14188b9114a 0x400d8923041a 0x19e28a806c8037) (w 0x6c46a420d81f2 0x83610688f28037 0x16140a5422f84a6 0x2bf20a5c0010036))) (q (q (w 0x4242e085070966 0x122c59941098a6a 0x2ce2141c5c11d36 0x2194141850f0b7e) (w 0x5a440687630212 0x1fc4c0893e8213 0x168c3c888b31066 0x13cc22583c280ff)) (q (w 0x125c03f8ed100ae 0x60428785c108be 0x21fa03fc5a30f22 0x21940c881b5026a) (w 0x25b419488e71186 0x23cc5d085ed00fe 0x248c63f814b0212 0x4012801b06d6))))))) (q (q (q (q (q (q (w 0x62c12a857c80ff 0x4262d186e70302 0x6243978fa71b61 0x168c37382ea8297) (w 0x6245f7872e8507 0x1cd403f83c70086 0x168c01e87630dce 0x64467407f82d2)) (q (w 0x66012807f1162 0x16042c18edd0a61 0x178c4de830a80ff 0x81c6ee82b70962) (w 0x291c04b8983051a 0x81e1688c0300fe 0x6d40df800f0e25 0x2ba419e8e9b0a9a))) (q (q (w 0x6041038c7f01ae 0x10c5f78742801f 0x6c012800f078e 0x7aa007c0010032) (w 0x29e413386dd03fe 0x1cd40a0813d01ee 0x23cc01e819112c2 0x23141158a67040e)) (q (w 0x6400788b1119e 0x9400085d50302 0x3572007c2e70036 0x66287864d0a7e) (w 0xffc2a68b7300a9 0x248a06bc0110732 0x121406b81690032 0x31fc1138ae9155a)))) (q (q (q (w 0x3c012836b1746 0x23540c080010036 0x1cd40fd88468033 0x3ac3e681b9007a) (w 0x35e012891f0036 0x339200cc8d50032 0x14fc1cd8f8705f6 0x1f340b380e107fe)) (q (w 0xf43748ae90022 0x2c64203882a83d7 0x153425a856d0266 0x1b9c0f581b50372) (w 0x2ab40a188f30b46 0x640128c7f15d2 0x3c00d81810002 0x3e74280d71d0a))) (q (q (w 0x21540df81d514fd 0x1b9c1428da7203e 0x3c00d85a301c2 0x53445940198f9a) (w 0x2f742af80570b56 0x6d409c8bb302da 0x42a88019115e 0x2c1200cc00f0036)) (q (w 0x23cc06e8bb30a6a 0x248c18c830913ba 0x400c88c3115e 0x1ca00cc00f0036) (w 0x1ce09a875f17b2 0x6d40dc8bb30d89 0x22c400d807310da 0x168c373889d118a))))) (q (q (q (q (w 0x261200cc019001e 0x27ec1c34073a0ca 0x35e09c8bb305e6 0x21fc1ce81350b51) (w 0x14d41ff88f308aa 0x12143e680d70a7e 0x22bc46182a50a1e 0x9463f8ae9155a)) (q (w 0x3c00d80190002 0x248c2b2886481af 0x4e45d982f30e82 0x230c15280d7036a) (w 0x2ba4556850f115e 0x94000848518fe 0x35e00780190036 0x248a007c00f115d))) (q (q (w 0x230c4ee81438632 0x278c479800f01f2 0x9400c836b01ae 0x2ec03f807281af) (w 0x50c4ee82bc80e7 0x3c03988f301f2 0x6400d800101ae 0xd8410e400191aa)) (q (w 0x1ba41528ba8801f 0x49c0314019807a 0x3c420f8dc48037 0x35e00982331cfe) (w 0x243207ec32101f9 0xe1407e41278c1e 0xfb40a0813d0296 0x340c1418191011e)))) (q (q (q (w 0x1cd42d186e70b1a 0x34489800505ce 0x5a43b1803d00c6 0x2042002c92311ce) (w 0x248c48988af054a 0x53c37188c3000a 0x1a42002c90b0002 0xd741af804b1756)) (q (w 0x152c4578c4d151e 0x18e403c88f30036 0x23fc854908513ca 0x1b9c0b487630302) (w 0x1ba40a786e30b46 0x248c46187d1007a 0x1448580010b1a 0x1fa4137863e800b))) (q (q (w 0x6440478fa70e86 0x239c2448b7681fb 0x211c21083ed01fa 0x42f45d38ea9025a) (w 0x17143268063001a 0x2ac3f089131232 0x643cd84ae801b 0xd7c07784d30dc2)) (q (w 0x2c6c33b867306ba 0xc6462681e10abe 0x1ffc00688af054a 0x53c4a3874b157e) (w 0x248c48c803d0b8a 0x400288c31226 0x280c35385fe801b 0x41401840198a1e)))))) (q (q (q (q (q (w 0x239c43280930072 0x641f986cb0652 0x6677b892300c6 0x5fc06e849f0a11) (w 0xc642af86770ca6 0xe7400c88af054a 0x2fdc5c9884703b6 0x247c2e28ef708ea)) (q (w 0x203448989231232 0x53c3ff8abf02d2 0x1400088c3001a 0x402409640059216) (w 0x202434983430c42 0xd741af86e10fda 0x572006c14f0ffe 0xe0c006820903fe))) (q (q (w 0x1b72006c5c501c2 0x6240968013009a 0xaa41a283430b56 0x1b840e888090d26) (w 0x168c373835d06be 0x15aa00cc14f0ffe 0x3a018c7cd174e 0x6d443f8c1b04be)) (q (w 0x3844a9832910ca 0x6042d186e70062 0x100455d400f9186 0x1400789228063) (w 0x13ec1268424800b 0xc8c19383811d1e 0x1614023400f8bde 0x1600288d48073)))) (q (q (q (w 0x116a026c51f00c5 0x6fc38940639516 0x196c5ac800a8127 0x17ec2ff8b570b9e) (w 0x2b542b985870ba2 0x3f62d682d1012e 0x9741d08ba708ed 0x2f9424f87971ace)) (q (w 0x15cc21181830ada 0x280c7378ac915be 0x4cc2d680fd11e6 0x1e9437381690f76) (w 0x3f6489864d0b46 0x25c24f870511e5 0x6d42c288650ada 0x21fc07e81059216))) (q (q (w 0x168c3d28141026a 0x42a409988c31246 0x17fa07ec001000a 0x16b44b5847518c2) (w 0x21fc082891f1226 0x5a42d187a501fa 0x42a446181351246 0x3f609980050002)) (q (w 0x41606e80f90771 0x1364b5850f0099 0x52e2418a350735 0x52a03dc07b0249) (w 0x39c4a2885b1796 0x49606e88a7107e 0x318200dc01b034d 0x23cc06c80f100f6))))) (q (q (q (q (w 0x242c101887f0036 0x4c03c81810276 0x5a43b188ff1416 0x6e2d585a30dce) (w 0x3aa0a6c1b90f99 0x1345d3890b07e2 0x6c48f8913034e 0x1407e88c31246)) (q (w 0x1ec20a404d8002 0x36407886c102bb 0x6c48f804d11e6 0x282c00980050302) (w 0x5a43b188c311fe 0x244c2d585a30dce 0x6e07e89230002 0x21fc03d8c6110c9))) (q (q (w 0x22bc0ea80ef01ce 0x16ac00987630036 0x248c47f8a0b02d2 0x2a00dc8c301fa) (w 0x283c00882d102d6 0xbc3d1830a809b 0x283c58a800b0532 0x3aec22d85cf1232)) (q (w 0x239c42380110912 0x62403c808f080e 0x5ac064800a80f7 0x32600882d11286) (w 0x3c4360815d10c9 0x10c06488f301d2 0x1e4009807b123e 0x1d8c37380dd0312)))) (q (q (q (w 0x248c0b485a30b56 0x1400088c31226 0x255203dc01b01fa 0x2c1456985cf091e) (w 0x23cc43282d10196 0x75407c80e710fe 0x16ac06e88c3115e 0x3f4002800100f6)) (q (w 0xbf448440018036 0x15cc5464005923a 0x6e62c8b810a1e 0x16842b9845f05c1) (w 0xc422c407b9592 0x3402018ca2500f2 0x255455b40c98762 0x61c09987bc81fb))) (q (q (w 0x600088d482bb 0x19046528a6520a1 0x5ae12b8b3517ae 0x19040ec8ca505b9) (w 0x5fe12b8bd70526 0x2d220f5c4a711fd 0x65c4cd8bcf172e 0x5820fdc2910666)) (q (w 0xdb40ba416181c6 0xc54143838a82eb 0x81e045839083ff 0x188c15884ff0615) (w 0x8fc64d81d90d6a 0x3042a984df194a 0x150422f8eeb1aa6 0x14e08680528183))))))))) (q (q (q (q (q (q (q (q (w 0x19e2086c6eb0a0d 0x3292113cbb50a6e 0x15b42b78a59080a 0x117c69c4233844e) (w 0x13f411fc61f0ad2 0x141a126c603198a 0x38bc1c98ca514c6 0x1794113824c84bb)) (q (w 0x2e92126c60306d6 0x191c496861f074a 0x97e3018b3d08be 0x5841d2845f0c3d) (w 0x143c6004285974a 0x1f142dd8959073a 0x5fc0b542878f26 0x624388828708be))) (q (q (w 0x180c1198133011e 0x5ac047824c82d7 0xea45508f2882d7 0xdac047874304da) (w 0x230c3ad816b032a 0x15ba0b5c8e70002 0x294c3fc417f981e 0x1194047827d09f6)) (q (w 0x42f68a31049b 0xff426a8c88850f 0x25641f783cd083e 0x1f1402285bb0892) (w 0x12fc529800b0f26 0x247c047827d05fa 0x1544143817d0556 0x5f63ad861902d6)))) (q (q (q (w 0x1e4c28387111979 0x1194398844b0a1e 0x9340b5891e850f 0x31442dd424d8bda) (w 0x119413e8a530f26 0x9341b5808f123e 0x9fa0bec16b02fa 0x26a47bf885f0362)) (q (w 0x23c4b0872f207a 0x1b9c0b487630302 0xf439a85a30f22 0x6440b588c311e6) (w 0x187a0b5c8e702fa 0x29340478ce91fba 0x14c20bec2d118c6 0x9361ca83970a6e))) (q (q (w 0xaea146c08f05f9 0x5f600082d102fa 0x319c1cd84b50de9 0x266c00581f31412) (w 0x25c46bb84050822 0x7ce1998b9b141e 0xe9476f83311f55 0x291c5d0839b050a)) (q (w 0x180c047825f047e 0xa14662423f83e6 0x7cc047823f19c2 0x23c29e891e83e7) (w 0x5ac0be800103e6 0x2dfa0b5c8e70eb6 0x32da0bec4b30a5a 0x202c5ca41f38a6e))))) (q (q (q (q (w 0x6443a1813304da 0x7cc0be839b011e 0x1d6c0b588c30002 0x97e20e85d0847f) (w 0xe12028c41d00a1 0x97c48985731906 0x4cc0a08be504bf 0x1b9c047819107be)) (q (w 0x230c11f88f30b46 0x243a11fc16b0eb6 0x39438f42858782 0x9f413a826f10be) (w 0x23c0c889610e86 0x40b487631556 0x3960b5823f078e 0x168c3c889a900ad))) (q (q (w 0x3dc6d780508527 0x1b9c1ef80570312 0x118402d42ab8b46 0x6040a9805102da) (w 0x168c3d283a3193a 0x11942bd805a80a3 0xe8c0b487bb00a2 0xaac04580850dbe)) (q (w 0x168c3d283a3193a 0xf1c07288f3050a 0x5ac3ad8551047e 0x3a42948e5a80a3) (w 0x1b9c0c080570312 0x16e5d388370b46 0x239a042c0430a79 0xe74341405180a2)))) (q (q (q (w 0x3740898be9180e 0x15c44a18ad507da 0xd42045c2d10302 0x173c0348299217a) (w 0x278415d82d10182 0x22c09981890e12 0x23c16880530c3e 0x36bc12f40539186)) (q (w 0x25841ef813301ee 0x230c02988f30322 0x1440b58001011e 0x14648588e70eb6) (w 0x14e35f85251d91 0x254a045c051060d 0x3060b487f107c2 0x139450b8a430015))) (q (q (w 0x12cc358850716ea 0x39475b85cc81cb 0x3a60dd86b881cb 0x1b1a07bca010211) (w 0x227c44d85a30dce 0x16e207bc37301ee 0x85a089c2d10c92 0x86c05189412132)) (q (w 0xb920a9c5a30dce 0x23d40b5cccd031e 0xdcc283849f16e2 0x5b606e85a30f62) (w 0x239a10dc53b10c9 0x39c48c821b02da 0x3dc46181530e42 0x4fc380857682db)))))) (q (q (q (q (q (w 0x1b9c45b8427040e 0x19ac67680490f76 0x16ac0b485a302a6 0x5b447980f900ae) (w 0x23620b6c0f70302 0x22ca11fc9e512c2 0x1b0a11fc23f12c2 0x63c04790192132)) (q (w 0x168c37381810936 0x22ca12fc0f711ce 0x8fc12f88b70bfa 0x97e0b680f706e6) (w 0x23d45f6842711b1 0x109c459428593ca 0x3e414288b51172 0x3dc0b6825f11e6))) (q (q (w 0x21340de8a7e82db 0x227c44d81311416 0x5b4098c8a51146 0x21920b6c0f706e6) (w 0x19d434586bb0672 0x1ffc10d8507093e 0xa9407380dd029e 0x97e07c88f30437)) (q (w 0x213a0a9c16d02a6 0x1b7c4198861037a 0x1b9c095813f021e 0x31c584410f8b46) (w 0x3dcc2838c6d007e 0x213c2878c930672 0x3e4073862911e6 0x22cc103810f01ba)))) (q (q (q (w 0x3dc0a988b9116e 0xfe0b685a30dce 0xda40e78c111fe1 0x1c7447288db0406) (w 0x12c7e586dd0eb2 0x282c3c48969048a 0x1ffc2ea837f028a 0x3d407782a5029e)) (q (w 0x23d40b588d8818f 0x8fc07c88f3018e 0xfc0b680f706e6 0x1b4450d83f8818f) (w 0x81c09585fd027e 0x22dc4598b170e02 0xfc06388c11172 0x5a42d187bb0dce))) (q (q (w 0x4c201fc0f706e6 0xfe07b803f06e6 0x15fa063c0f71215 0xa2c3658b8109aa) (w 0x29e44d781dd0492 0x1cdc22683fd0f1e 0x3e9c0a087870f6e 0x6441ef88551b5e)) (q (w 0x1eec3738735011e 0x5a42d1803d031e 0x15442ea837f054a 0x230c07a80ef01f2) (w 0xfc06380f911e6 0x142c2598e14818f 0x31c4b0410f8a0e 0x88c7f98ff0818f))))) (q (q (q (q (w 0x1b9c3c481891822 0x1b8c18e87ff0b46 0x396a098c2a5029e 0x39c42981310366) (w 0x23942ea818101de 0xb4a098c0c71166 0x16ac2af8e5b0366 0x31c45982a50262)) (q (w 0x4cc0c841318302 0x23cc098803f1286 0x54e47380dd01f2 0x161c298416b92c2) (w 0x93c04b8ad50a1e 0x396c03388f305a2 0x236c0c085ab0266 0x4c40a9816b11ca))) (q (q (w 0x141a098c03f01ee 0xce429d870f1902 0x22e442c82a502a7 0x23cc0a9885282d7) (w 0xa9406e80f901ce 0x428472d41539166 0x31c0a980570b56 0x4c40c0814f0ffe)) (q (w 0x2164143885e818f 0x33a429d839d014e 0x9343668b050a1a 0x3e407388f305a2) (w 0x23c07b80dd0e42 0x15c0638131007e 0x14ec58240a7811e 0x3e407388f310a6)))) (q (q (q (w 0x42842be40f781ba 0x29c07b805702db 0xfc0c08131018e 0x6dc04d403f9602) (w 0x168c00486e70d86 0x1e40c086e51446 0x37407c88f3139a 0x74c54440a7807e)) (q (w 0x27042ae816717c2 0x102c5868b1f0c2e 0xdac7168e0d07c6 0x29540058029004e) (w 0xeec4e680a70022 0x37407c88f30176 0x19aa013c03f0302 0x14ac287845b1876))) (q (q (w 0x5a053c0bb0776 0x23cc2d5866b0a2a 0x1e484780a701d2 0x9c01f80570b56) (w 0xdac24489e2818f 0x2a4c295845b107a 0x15c1dd807900fa 0x15c53585b681d3)) (q (w 0xeec28780e901ef 0x3da074c03f0176 0x257c0ae41318b2a 0x4d483b8b5282bb) (w 0x6041b988b9054a 0x70c0e080a0826b 0x16544dc88468143 0x1f409a80a18142))))))) (q (q (q (q (q (q (w 0xfc02b85ab00f2 0x4d601380c701d2 0x3fcc166874f0655 0x4f4115878f0bbe) (w 0x145428b82a51e4e 0x4c42d688f3116a 0x1e40998ee71232 0x15c2d586e30e6a)) (q (w 0xfc1bf814f007a 0x4d401380c701d2 0x33344d6884e804f 0x2ec4e6853b00f2) (w 0x37407c80e711e6 0x98428c841c818f 0x548288daf11f6 0x143c7938193061a))) (q (q (w 0x1abc00b866b116e 0x1e405388f30376 0x31c02b85ab042e 0xfc21e85d506e6) (w 0x1b8c2d186e702d2 0x96a074c027029e 0x14cc652816b1876 0x39c47980bb0a1e)) (q (w 0x1ffc01f80dd01f2 0x4d60748027029e 0x42e05d852d0215 0x6ec0b5c1c30039) (w 0x1d3419541c1826a 0x1e3c10082cd0da2 0xa94793813d0326 0x64c86990d88327)))) (q (q (q (w 0x4c428b808900fa 0x23cc0e089191216 0x3b9c1b58ca90216 0x16ac03c80490266) (w 0x1b8c074813500ae 0xdfc01386a1029e 0x2f0a013cb01007e 0x174c55940e989c6)) (q (w 0x8bc09688450b86 0x3b9c1f689190456 0x1e403e81331be2 0x2c0401f8b630ec2) (w 0x4d601188f3004e 0x3e409a80671181 0x2a209acb0111e6 0xfb43e589030b92))) (q (q (w 0x4cc6f88daf1dce 0x2d8c3b080790112 0x2c0401f85d50046 0x2a609a88f3004e) (w 0x2d8c03c807d0141 0x8c4798b01007e 0x8c05488b88047 0x29ec34c4023826a)) (q (w 0x2c04129890918e6 0x2ec28780730022 0x9c1688b4101ba 0x4c2011c023007e) (w 0x3e401f80738a2a 0x722054cb010143 0xc7c2ca813583b6 0x6d442b851b0602))))) (q (q (q (q (w 0x53c2d586e30d72 0x279447e80a911ea 0x23cc07c8023007e 0x28447940a99602) (w 0x28605488c11602 0xc041658015055d 0x213c76185611696 0x1b8c02486bd036a)) (q (w 0x22e40a780570b56 0x2a446088b70142 0x2c0401388f301f2 0x27d401440158046) (w 0x13041f6805f0016 0x27345a0891913d6 0x1f8406e872108be 0x9c2c781310b6e))) (q (q (w 0x5405d850f1602 0x282c47a405f807e 0x273443280790a6a 0x28605d80dd01ce) (w 0x15c2d58079014d 0x54580805f0142 0x56461803f0046 0x8ac09686df1d01)) (q (w 0x8e1f6813d1232 0x4b425a85c31651 0x20cc45e82631566 0x3b9c1f68023058e) (w 0x22403e81331be2 0x16ac01e80790092 0xfc2ea80f900ae 0x8e01380151602)))) (q (q (q (w 0x42c5a08c2b0991 0x93409182d10a76 0xdcc01188f30176 0x54013803f0302) (w 0x5140d990d88047 0x19ac098851713ce 0x3e42d586b90376 0x8c580803f11e6)) (q (w 0x15c37380c6804f 0x48c62280790b46 0xdcc58080230776 0x5601f8015004e) (w 0x102c03d851502b9 0x181474884468047 0xfe4aa810e804f 0x2ed458f8a5912dd))) (q (q (w 0x102c1f189d900de 0x28629d8cc080bf 0x244a013c333004d 0xa946088fe703ca) (w 0x1b8c11588af014f 0x2a601e8735029e 0x2a2063c6dd0eb9 0x2a648c801506e6)) (q (w 0x9e41398a6f05ed 0x5044898e5103ca 0x43e28b832a8217 0x1b8c48c810b123d) (w 0x3e401e8735029e 0x1b9c5b180890ec2 0x9cc537410b8b46 0x42c580415d84f2)))))) (q (q (q (q (q (w 0x173c05480cb11e6 0x1f22054c01506e6 0x20c48f822b02ba 0x2c540c480f505de) (w 0x168c37390a90b56 0x2a605489191602 0x19dc33984d3095d 0x217c29d850a8217)) (q (w 0xff45e38655073a 0x54c1ef8daf0f0e 0x3740c180f501ce 0x53c3ff85a30f22) (w 0x3cd417b41538282 0x155c002419392c2 0x29c418982cf11ca 0x1f947148223040a))) (q (q (w 0x42c2e381e5102a 0x36bc0a987cb0f36 0x18640a0813d0306 0x23cc07a85510ffe) (w 0x16343e8819301f2 0x53c37182a50152 0x113a002c373002a 0x39c0028191080e)) (q (w 0x2a41b987d10326 0x53c37185a30dce 0x1615280150b1a 0xbdc41d81bd1999) (w 0x25741f58a6918ca 0x53c3718373028a 0x1b620a9c2a5002a 0xda20d9c8e5063a)))) (q (q (q (w 0x70647e81bd8406 0x86c0e0831d0871 0x1b447148759059a 0x20c479822304c6) (w 0x25a43c480ef01ea 0x54c2d581890ec2 0x1b9c1bf82a5000a 0x160a786e30b46)) (q (w 0x54e1a4815d132d 0x3b9c0c988dd11c2 0x15c4b080790112 0x1b8c0998141020a) (w 0x57601e8735029e 0x25bc5dc895510a5 0xb4428785d10ae6 0x37407388f3160a))) (q (q (w 0x5740c885ab0ec2 0x2820aec5a30dce 0xc4c2ed908f0bda 0x1f2c1788fe90b96) (w 0x36bc1a4822304f2 0x23a466688150fca 0x2afc371818301ea 0x54534895d029e)) (q (w 0x54a050c14506e6 0x28402b82f70112 0x5044ae83eb14d2 0x53c3718373028a) (w 0x28600a803d0e6a 0x54e2a181e51c25 0x23cc5f881a7024a 0x3bc07a80790106))))) (q (q (q (q (w 0x16ac0c4876101ba 0x140ae80a1080e 0x1b9c054861906e6 0x540a78abf0b46) (w 0x31941c7883c800b 0x1400a8901120a 0x63c67640059602 0x3e408288f31076)) (q (w 0x29a050c1330302 0x1cd40a786e30456 0x15a053c015007a 0x2860c08e4b0142) (w 0x60c082881511ed 0xc3429240a98266 0xbd4422850f0ada 0x1b40338c8507fe))) (q (q (w 0x38dc6f88ab911e6 0x26d403c807d0196 0x284054801d00ae 0x173c1b98133028a) (w 0x1b8c2d186e70456 0x760538015029e 0x2f2c1ce8ccf14a1 0x20ac2a18dad04da)) (q (w 0x39c47980790f92 0xbbc41f883701ba 0x101c2d587610312 0x8ac00e8b150322) (w 0x53c55f85a30dce 0x43a00ec0a7002a 0x23cc03680670e9a 0xa6c17a8fa7040a)))) (q (q (q (w 0x64c79a8e510196 0xdcc1bf88dd19da 0x1cd40a786e30302 0x168c37389f7007a) (w 0x51405480570112 0x28600a822b014e 0x122441c86370fed 0x8ac0a280a90142)) (q (w 0x28614a80a7002a 0x23642ee839d0a85 0xa2c10481bd11ee 0x32c39b87590492) (w 0x1e40418fcb0f92 0xa6c17780dd11e6 0x2eec2d587610312 0x28c0508b150322))) (q (q (w 0x1b9c55f80a7003a 0xdcc1bf85a3029e 0x8ac00a85cf0c9a 0xab40c4401d9602) (w 0x16ac37380bd0592 0x2862d18b151776 0x76002801d1231 0x133c051c4d10ba1)) (q (w 0x74416787af095e 0x1f947148223040a 0x42c2e381e5102a 0x36bc36e87cb0f36) (w 0x51415280f50306 0x1ffc371813d0282 0x1f4453440a7829e 0x29a085c19305ee)))))))) (q (q (q (q (q (w 0x53c371810b01f2 0xa942c68619028a 0xe7460b85dc814f 0xb340d985431226) (w 0x3f2c03c82631c52 0x2afc11482230312 0x1e244b486e70dc6 0x64415285a3029e)) (q (w 0x23cc07a80ef01ba 0x74053825f01f2 0x29c2d58373002a 0x29e00a801d06e6) (w 0x389c0e883130c01 0x53c3718abf05e2 0x2fc41a482230fb2 0x23dc0548fcb0dba))) (q (q (w 0x5140a0810514d2 0x2a607a80ef0266 0x644489815311cd 0x62403c814f157e) (w 0x23cc06e85a30dce 0x6240418bf101f2 0x3d400a85a30dce 0xdcc054861901de)) (q (w 0x2a630c864d002a 0x29a441d80b70bb5 0x5b205bc95d19da 0x15c03c81811dce) (w 0x22403e8bf1016e 0xdcc0a78057157e 0x258430c80150302 0x15cc08e40158266)))) (q (q (q (w 0x4f400a40b7893e 0x29c05481450282 0x2a42d58005003a 0x22bc00e8005014e) (w 0x33da002c90b06e6 0x11441d540158c1a 0x7607c80f501de 0x224153829d14e5)) (q (w 0x53c371805705ee 0x1600288c2814f 0x1240f280891a45 0x90c36e8e588153) (w 0x60c40a87e5009e 0x3f2027c0ef01ea 0xe6c1d889550a72 0x61c054818a81fb))) (q (q (w 0x12054c7110e96 0xdcc44d810b9402 0x4760dd8004821f 0x47608e816b0009) (w 0x42c4348b1310a9 0x70c0dd811d021e 0x141b985a30dce 0x42e272831a800b)) (q (w 0x2612087c24b0ead 0x47612d83ff0862 0xa7c1a5855906a1 0x16ca092c03d0dd2) (w 0x14442328b810746 0x104459741458a26 0x15e20a9c00902be 0x285c283415d897e))))) (q (q (q (w 0x43c754415f897e 0x3ec0c6878c821f 0x40a45ce80f317e2 0x1d2c30c81e50746) (w 0x5ae0a78abf007a 0x161ba80051131 0x466432811911fd 0x5b6205801102cd)) (q (w 0x59e00886a502cd 0x11b42e0860d1679 0x5b20c0c485150e 0xa220b6c40b0546) (w 0x41a4199418f99c2 0x145c34041a78b86 0xe7409a41b38a1e 0xfcc63c8812826b))) (q (q (w 0x444c41bb8bde 0x5144794001800a 0x1446a401b8036 0x6f65e580fc828b) (w 0xb43e641c18802 0x400289d501c2 0x70e49181450632 0x72607081a30f99)) (w 0xbdc07980fb1ec5 0x7761a181cf83ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522142),(1,17531416866987303042629638),(2,1581242),(6,7342529416892083051269769807749176),(7,911160443089524823706361634873),(8,14698537099),(10,9187564046525453377748),(11,554663031952743786334015184918),(12,2434173910989617617634189291880479),(13,3925385811234110552867061989478300982734168143),(14,23576710133417695275835402),(15,1121523315909451977),(16,136903090692231),(17,581898014790249665552722419734),(18,9150643533478849101855),(19,8892389116447519326322),(20,127008760782983),(21,1058472920454586482),(22,10671595536),(24,71032693905580362717609999),(25,106394327572154627270574144),(26,1121523315372531878),(27,1008923428546789520),(28,8670983144970063683718),(29,4169432588351825379393),(30,432),(31,8523382168583398432918),(32,1121498023584923801),(33,13824679951),(35,1058466873409659014),(38,8338914727846504489074),(39,32040334510305874335195159),(40,67707446821770997436784671),(41,616566985831226327944771764408),(42,1085491219147604110),(43,2080555022),(44,1058472920454709362),(45,62266542290804875347615758),(46,1657454962584191024),(47,75264524660127114852950131),(48,100061396852762),(49,1085484072321990798),(50,9150666030035837132860),(51,8080218893171848110102),(52,124258908258418),(53,292764215570391063),(54,8080110801832988893206),(55,9187564045424532250829),(57,571990864525559706897199915030),(58,8855274924974552252467),(59,6715006701082532634638),(61,106394143082204136831983703),(63,8523409193480704680050),(66,113257281495071),(67,213860313350159),(69,8265069192110716493855),(72,11437499269896189689875),(73,8301737478828169879580),(75,990912328974418034),(76,69823472938063306794721394),(78,47832447049742),(79,8338914727844826472562),(80,4206339566405123563546),(81,53332220223571),(82,1085496716705276043),(83,284758549830647679442032517142),(84,130870426294835065087320086),(85,3408064),(87,4685793754030209841569642628775967),(89,594280740356571460154268844119),(91,319902149271435890420448551105116460277774),(92,1058472921126355058),(93,127008090284239),(96,297139765346468063436345974832),(97,1121520566727778418),(98,995415378846400626),(99,174273801043974),(100,8670938105125499658439),(101,8338914727845095194738),(102,1040449725315358862),(103,1360130522537607185),(105,9187564034978500583605),(106,8855495625552529318023),(107,470969905621178990970224987483604441554959),(108,10552519497145816121431),(109,5050916749138848424991060429242575),(112,4362567736),(113,1121528812863619241),(114,616563963406010338278819594355),(116,1121513417552896114),(117,7583834172),(121,11437373171306787553299),(123,7637843812574193508374),(126,968390482010407065),(127,1441283831818100796),(128,8486470661086244921458),(130,8080367521303252688919),(132,1013423178338525206),(133,995412629731557490),(134,75263602232825595888451734),(135,60154828196664102148691861537802240038),(136,100061396852759),(137,9187519003931036016754),(138,9187564034427402395801),(139,9150666030035837894686),(140,103371201042077303591067703),(141,69823103552758640162594847),(142,8523382168583600185458),(144,981871590386622523),(145,1121523315238363340),(146,34760565327021164353462314),(147,50183103494211076549645555246727299116),(149,1288079526508879883),(150,58830449360938),(151,8006751720835441393832),(152,69823103471688896651452438),(154,8522940745992001486887),(156,1116998272919207993),(157,1085491219885645938),(159,50029859618835),(161,136343804387383),(162,1523776),(163,1824007880823758854),(164,4243160996958571937803),(165,7933054828629254611086),(166,1013415481758064701),(167,420),(168,123159664853081),(169,8670956120620299018355),(171,2914837795464362057750),(172,5866717687417747759146),(174,986407080079597715),(175,990912329042026643),(176,9187564043225643221106),(177,12416589889),(179,5050877130825945086790390644981916),(180,413),(181,71028598223926865468809271),(182,581901642232232709337057050780),(183,1121528813870309583),(184,71032915284526946693070962),(185,9150449851754554531870),(186,4969752435707797175563102612275314),(188,69520318695538267999698986),(189,66524816007216),(190,75264118759691102709203144),(191,8855495625552529277082),(192,75264524655622965872517327),(194,1085496716705767610),(195,157232243359766),(196,157232243359758),(197,157232243326990),(198,886458763679773548575596142614),(199,8892384612848294764726),(200,5301854234),(201,767592345192441855355444781078),(202,75264524642109967228846195),(203,1085496717980836020),(204,9187491979584224264337),(208,1080990366620844071),(211,916146661986501892092209881143),(213,1121528812594896912),(215,62129386946608),(217,1040445319886348313),(221,36574175471427284732862520),(222,7933032308978427805810),(224,71032324934667892685979762),(225,16644522039),(227,35737349382158),(228,8301899626563005587512),(229,1062978718636040331),(230,111234457600773039487164461),(231,422000315428108184450040054416680300183592),(232,222104838832168),(234,292766415063343133),(238,422000315428108184450040054416680165924904),(239,9187564032779678744752),(240,13208413748962376736809),(243,3800263490556664102922),(244,972895727683526770),(245,119854485659731),(246,3539127),(248,1085497266796888209),(249,1121528812796452979),(251,157240564899854),(252,8486475169634681413782),(253,75264524660127114785833074),(254,9150643533480057020530),(255,1441214007528054825),(257,436899195593678877),(262,8080637741132004384799),(263,846816880043695580120248672326),(264,9150666047622251814967),(266,157232243326993),(268,127006882013353),(270,270248416054075421),(271,74962256181109477985599553),(275,9187564043225978822771),(281,616566986015761324875904663667),(283,9150666050928169631809),(284,74962256185607575357104159),(286,819734301381148703),(291,8356649896469834682729153180426288),(294,9187519000632232583282),(296,8265069148673967398943),(297,69823546725036846612226079),(298,1013423176460509199),(299,1121528813870252205),(300,86445796998760756637524026),(301,8523382168583667310797),(302,616566985868115293249096302707),(306,1121520566324584562),(312,8634067138824708964486),(315,1040445322906222615),(319,8855301948774225772656),(320,75264118786712700137881800),(321,13824679958),(326,8080619722335448588319),(328,1121525515335147634),(329,4169401057656271265806),(336,8301741981878041583640),(337,8523409193480704614602),(345,102816485367922),(346,29319808788896281274974233),(347,100617327632498),(348,102816350888050),(350,34457595885251622315941919),(351,465521978768795551508016021619),(352,1053947878403735595),(353,59489240974911546821687636308655530022),(360,120410953375858),(362,1824115085354983446),(363,9187577556224219463794),(364,62476170258213150600719049684406378540),(365,72846082648518057325363356),(367,7674777888648294695046),(369,4169256927623446347802),(373,157243987451926),(380,544997683829014593),(382,66196436765371994835509262),(383,557138303620693416452764680206),(384,11437526309087280939033),(385,13825695775),(386,9150602992287317287026),(397,134154512908402),(402,1121513419297931378),(409,129208120270962),(411,134704402956403),(415,11585257898659702857778),(422,4243233078742939418662),(433,842271545871089778),(435,2250764014361208225820),(437,15705333875),(439,75264524642091273853288628),(449,4362534960),(450,463918595677175822),(451,175926223011896),(454,391223208147612961847223123998),(463,391858252256043039),(467,7583834168),(470,12027736552154121953286),(474,9187564043225575891120),(480,62127709102111),(482,10268844128),(488,12175256457150223441930),(491,8892389116448593272946),(493,193520556802136),(495,53331616178190),(498,1013423176124317712),(499,8043645209524696244251),(500,8892389116448727556210),(501,8855419042361449373723),(504,1013415481757376528),(515,157232243359761),(518,7139707791294703840158286361124887),(523,27505128679287941501263894),(524,43434400538649),(526,1837521980254511180),(532,1121514519010951282),(535,1121523864994152632),(539,1540278906820018198),(543,104575662474886724830322717),(544,11806461178467112427545),(547,8671014676762847412338),(548,1504246261309063182),(552,179771359182854),(553,544759813907237043329574289551),(566,616566985831266862540575596744),(569,8892299034010014261387),(574,9187564043225575850098),(577,116562259992721),(582,1085485721588998279),(584,118211795902578),(585,616568194535689516738900328562),(586,132505379938449),(590,8523413693780991590568),(592,100065758928919),(594,72846267147486191104483442),(596,32038784983802034270830602),(602,120410819158130),(604,117112149532786),(605,968390482211733654),(606,1121523315909517519),(608,118211661160562),(609,120410684416114),(610,1292577078822617119),(613,7464223873909382567510261274902572),(621,1121514519010885746),(625,136905641074802),(627,616566986015693764833307975794),(629,972895731307700371),(635,50032745373715),(637,1657386792259289136),(652,1855545175393804336),(656,216193674915266574),(659,2398328957551734079502),(664,69823546729544850863652978),(670,62126769299470),(672,9187514494833447780466),(674,75264524660127114853007474),(679,986407080079843475),(682,436899197472727065),(687,30790016974870),(700,972895731106128019),(710,15436898419),(711,416),(717,9187460451637516640371),(718,424),(721,428),(722,972895730904850567),(723,32438948806682),(724,3247018808627060531226),(725,2080587798),(730,1121528813869211697),(731,6510280784),(734,4868347819559981494852036826742806),(742,1121523865061326963),(744,6510313560),(745,1017933926604423282),(747,8855301925679178965006),(748,517972787932028935),(751,166030081343529),(763,50180425807610790075323053543805812778),(764,517972787932479526),(768,891425031574052344718489354278),(777,1085485721589457035),(778,972895731307430002),(798,864735114222419999),(802,1058458625931436205),(804,9187491979034468393074),(808,72846451578895381797847064),(812,1080977173152120881),(814,9187564043226247241842),(816,1058473471284658290),(817,124259646742642),(818,124259109585010),(822,19109802615014026643901937684893024262),(824,1121520566459342962),(828,9187564043225978830963),(829,9187537021627811831922),(830,8855491060922825105507),(831,9187564045425673175154),(833,986407080079966322),(835,436884901674221593),(836,8117553798412569755763),(840,16624648679265192862998538),(841,112443752355270242096021554),(842,9187537022178641510514),(843,136903225057395),(845,9150512907648506642489),(846,972895729294139506),(849,65289927304997659861041304),(852,1121515066753458290),(853,986399381619105906),(865,10552519497145680912398),(869,62128917250127),(870,75264155635162102235725938),(871,175934276116528),(872,213856219643910),(873,8486466158039661658246),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,34456525915544702910005266),(879,224851335921670),(880,224853617901608),(881,3449143),(883,3514655),(884,3547451),(887,864793393506426945),(888,990912325082046578),(889,3209985700643714883598),(891,4206132396422405898246),(892,7084387480707046834190),(897,1121515066619011186),(899,3383583),(904,3547423),(906,3187043),(907,1013412181007876112),(909,3186987),(918,13577312604387052888081),(921,40047679164298740802178228015220613151),(922,3547439),(927,3318087),(929,7083842490719061401614),(932,1017933926738862194),(933,3547447),(936,9150593972441799458873),(939,1612345298024710199),(941,119860593377311),(944,1288077325875011610),(950,4169401058206027079702),(951,3318091),(953,222656742391880),(954,1121520564580032626),(955,1121523865396904051),(956,224306009833544),(962,71032915275520298536501362),(964,517946396431958042),(966,47834259308566),(967,58827899101234),(968,3514703),(976,3449175),(978,3514711),(982,71032952232058840738758770),(983,63779392602162),(984,3514715),(988,986407080079450226),(990,66196141802114400809312278),(993,74962293200719307437867208),(995,517972787932512298),(996,3221569574),(998,105565599793213),(1000,1058470171944542394),(1008,3416427),(1009,1099002568590942322),(1010,56628540211214),(1011,6510313552),(1017,3481969),(1018,927847086958313494),(1021,1504315534903877706),(1022,990912327095312498),(1023,3449203),(1034,56628540162062),(1035,1441218405574565905),(1042,292764764185214993),(1043,1950089428668399638),(1044,10551947485560401289245),(1052,1085497266461343889),(1066,1288061931101593614),(1073,1117016410699268112),(1092,963870386419859479),(1093,1360149214235279398),(1104,1441187618913443865),(1131,1117025214175879373),(1137,2066283055127776673814),(1140,8043744286519219970071),(1141,2250768520160596975641),(1142,2398346977998698528794),(1155,70730646958599258543751206),(1172,9150449851753615007760),(1173,12322934001327489499206),(1174,14832836817),(1177,1612416773058781282),(1178,1360149212691685393),(1184,1288079525166702614),(1185,986406526230118514),(1186,1058459725644046478),(1187,3547457),(1188,2941215),(1191,1121528812863414441),(1193,4362567728),(1194,119311441690777),(1200,5301854230),(1201,66528037314615),(1208,1121520564311597170),(1209,116008879734918),(1210,12618117929805699014681),(1215,3481959),(1217,1053963273782313099),(1219,972895730972352647),(1220,8338910223695174844530),(1223,8892299034010014236811),(1224,8302021239149329752179),(1225,4021867631414115401768),(1227,1360143716006101034),(1228,189172077151043598),(1229,1058472920589369458),(1230,175929444278328),(1232,113813010046991),(1233,35738154885145),(1234,114363101986887),(1237,1040450275608043655),(1239,1360145915297792014),(1240,708163969013848120577982390350),(1243,175926222979089),(1244,1013423728900579470),(1245,11437526296992653131814),(1254,1040449725315334286),(1255,1121523864993988761),(1256,3514721),(1257,3481935),(1258,4362534929),(1259,886437913989574825051809439842),(1263,69520835551190740497858602),(1264,3416379),(1265,74962256293718162583183475),(1266,50031738740758),(1270,8117553800061971415155),(1271,3481903),(1273,123709286916303),(1275,157235464626198),(1276,4169401059854355226653),(1278,9187564044875917443254),(1279,75264487744117670493724786),(1281,136354475982937),(1282,1292581477405999126),(1283,963857191877664907),(1284,1058472919313989746),(1285,50031738740750),(1287,1017933924591100018),(1289,9150593984536427307062),(1290,213310893555784),(1292,1067473522573025395),(1295,15100796952),(1297,8043748803866770071667),(1301,3416411),(1302,11437233557518913028111),(1309,2951834874649078087697),(1312,175926223011888),(1317,8633787858466026315806),(1318,9187446934790850691186),(1319,8265123215508995563547),(1321,1950094376000806926),(1323,132505111175335),(1324,9187564043225643245683),(1326,1017933926738837618),(1327,131957301846188),(1329,134704335847539),(1331,927847086958313487),(1335,17833685210871661313736710),(1336,1918659564040838266886),(1337,3947837442596651810822),(1339,3416435),(1340,1360145915297710094),(1342,1630414672786972770),(1344,1116976274834137143),(1347,75264524637605818181296335),(1349,132505379938511),(1350,8670960626972531286130),(1352,129207784136843),(1355,96723216208178772049739824),(1359,986406529451647123),(1360,9187564045425672847533),(1361,34458555115943455212625958),(1362,2398324453952106733582),(1363,8486466157489234174016),(1364,11807033199946923253820),(1365,9187559539076192723097),(1366,1085491220020134095),(1367,1058466323049865370),(1369,8523382166934332252302),(1372,1035927979517337616),(1374,1058473471284396146),(1375,3449191),(1377,8302021239695461113970),(1386,120410617782426),(1388,123709622509772),(1389,1116992773347090480),(1392,136904298930380),(1394,10588822941716185341966),(1395,1013409981984587792),(1396,123709890977992),(1398,9187464955233519591538),(1399,8634112159971199967296),(1401,136903694032953),(1402,9187564043223428407410),(1403,9187577558973267247304),(1404,233649442471950),(1406,132506252378321),(1407,5050916749138885196864423306862706),(1409,34456636623030742931537938),(1410,986407080079573106),(1411,968386083359498375),(1412,9187460449436949430387),(1413,9187564043226246914162),(1414,1058466322915647686),(1417,819734300642762767),(1418,58827831918618),(1419,1585333595798102089),(1423,1058466323519627468),(1425,4169401059855831392281),(1429,1121520016703504534),(1431,8080637785666051260531),(1434,1121528813870252208),(1437,9187564043226247192749),(1439,1121525514999603314),(1440,1040449725517127830),(1442,1013415479811244048),(1446,12765664862997775466522),(1448,1085494518957400233),(1450,9150638968851158327395),(1453,9187564045425673248975),(1457,1288077325875011598),(1461,1058459725509836934),(1463,75264524660120517112094834),(1467,114363102478471),(1468,968389382498762887),(1470,1085491219147604103),(1473,8486466158589753508040),(1474,13577312604388260962369),(1476,1121520017039089872),(1479,1017931725836279922),(1483,1121523315976634537),(1484,9187537018878160076914),(1485,1121523315976364201),(1486,463914196288331787),(1490,1121530463808970968),(1491,4362330129),(1497,83566574952471),(1498,9187564043225978699891),(1499,1121528814205788361),(1500,1058466873409683661),(1501,58827899101210),(1503,75264118786712700272099528),(1506,986403780672577675),(1507,1504245711217672223),(1509,968391028141899890),(1510,216193674915266577),(1511,8707921672962785788108),(1512,238048629743633),(1513,8670983144970466771151),(1515,1121528814205984976),(1517,1441214007528054809),(1522,15090724729618677481482),(1523,517973337956999210),(1525,3506368),(1526,9150593986729276547159),(1527,16107700273),(1529,4464621029226359300152),(1543,1080993118353596618),(1545,1080993118353457354),(1546,14832836705),(1548,1035934026898915352),(1554,30830486416546749686562822),(1555,120960977616923),(1562,4132561606655254822952),(1564,1121520014421336178),(1566,1121523865665069209),(1567,9596821526),(1568,9150449851754151944209),(1570,113813212414094),(1571,8302030246898272804978),(1574,1441218405574606903),(1578,1085496717980950733),(1579,8855473096552094556231),(1580,1585329197751664719),(1581,118207567044679),(1582,175929444278332),(1583,9187564043226314096813),(1586,508963386432938001),(1593,118207768879242),(1594,50033080918045),(1599,1085496168560730313),(1603,1067469673812541582),(1605,503637843795665278202165327131776219758632),(1610,8560298174175708389433),(1612,1058466323184050376),(1613,1085496718383489169),(1614,12618090908207934595091),(1615,1085496717980852429),(1616,1121528814004502732),(1618,136903762043084),(1619,8670987640872774353051),(1620,1121523315976560841),(1621,1040450275608289415),(1622,8560329705974532849870),(1623,136903761952921),(1627,1121528812863561843),(1629,2080555025),(1631,8670987641972487307402),(1636,72544220164525770350887084),(1639,1612416766616059942),(1640,108208048433055081739894822),(1641,1080969476167909432),(1643,864788446711185552),(1648,1085496168560664777),(1652,130306826453197),(1653,986403230916870298),(1658,195166803951656),(1660,1044962122311327951),(1665,1058470170803519626),(1673,128657490829387),(1684,9150666030035837517881),(1692,1085496168627699915),(1696,9187564044874642219212),(1702,1008919576832638991),(1705,1121528812594897041),(1706,1080977170870697999),(1713,1121523315305160857),(1714,100067437764751),(1715,12618036865563303231567),(1716,1121530463137489065),(1723,1058470170803470504),(1726,1085495068377948360),(1728,8855365002463449587776),(1748,9187564043226247004313),(1750,968387729405624455),(1752,213309618290737),(1753,1824007878944710662),(1756,222105711312945),(1764,9187564045425740357849),(1769,4868347819558284353864306998370330),(1770,1040448076048335047),(1773,968388282986668167),(1779,1121523865061097589),(1790,130875075275209289555501070),(1792,1040455772025569414),(1793,86445797025779051504599071),(1795,8892339564757392293904),(1800,1040455773166624934),(1804,8523413693780991590534),(1806,117276946628805965713432614),(1809,164380478373928),(1812,11437499272096421175334),(1815,1121528813870227632),(1818,1035951071812124711),(1819,1085496166949920910),(1820,1121528813870399654),(1824,1049465171377447046),(1825,1035947225669755014),(1827,8634112156672665083962),(1828,129207784546474),(1829,113260302041103),(1830,8634112154473641828406),(1831,12322888959833724805134),(1832,11142315362309506523184),(1835,12617969311018801094687),(1842,1288116360685477914),(1845,475423984420481293670821388302),(1850,65893541407852058580328512),(1851,123159933321309),(1867,1121528814205984944),(1869,1085491220020134100),(1876,1630362445917470779),(1883,1121524415823773900),(1885,1058466322915647630),(1896,1085491219281461263),(1898,1121514518809747640),(1901,927841589400092687),(1907,1058466322848104590),(1916,1062978719843827884),(1920,1080993118353195178),(1932,1058466323049701515),(1946,1035941176207327271),(1959,8486186851288941322263),(1961,3948013095078022340625),(1962,1117019163639873575),(1963,1288079525166702609),(1964,1085495067438088337),(1968,11437373169657520111647),(1969,747734221765796387574675292166),(1980,355810761391726614),(1983,131954281414705),(1991,91284894117785883143143462),(1992,1080993118353178669),(1996,1040445877024596103),(1999,113813010571345),(2001,1058466322915647623),(2005,1121530463808970936),(2010,1085496716705767594),(2011,1085496717511073962),(2021,1751930493697449994),(2025,1013430876934668495),(2031,1612416773058781222),(2035,767614100285683726121861111835),(2039,7504788693721075031186426613301288),(2040,8195009592078595304595239553302568),(2041,222653185146895),(2057,1010267275345448851108805279782),(2058,7261399777570449922909246547361830),(2075,1121528812259319953),(2077,1085496717980688557),(2078,1288077327485624345),(2079,8707921672962383143112),(2088,1121528813870317752),(2089,240186664156269352916145717279),(2097,195167676432433),(2106,13208386729564038815799),(2113,1080992565912535083),(2114,1288149352678932494),(2132,119859249930267),(2136,8117414155483744403483),(2141,113257281757265),(2142,15704997931),(2143,1058470170803527819),(2155,1040455771018895529),(2158,1288079523287638033),(2159,1288149350799868048),(2164,1058460275534078091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568379 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c100c00506f9 0x265c02584a8840b 0x3fba103c8bb0fca 0x81c152835f039e) (w 0x3ac0ff83a7059a 0x1cd40b4876304fa 0x53c3ff803d0e96 0x7fc1878206842f)) (q (w 0x22fc669827d01d6 0x5a43b180051162 0x379a103c03d0e6a 0x127c2ee87af0bda) (w 0x3742858507073a 0x2afc01e874b05ee 0x14ec428421b829e 0x303c02342238436))) (q (q (w 0x86a06ac40b01aa 0x794479822f8a76 0xc34489821710ca 0x1d8c35083a717b6) (w 0x235448f82a502d2 0x85e30c8207000a 0x6a43e689a310c9 0x70a0d4c0050346)) (q (w 0x6c3654217842e 0x242c489891f11ce 0x1e440b487bb0c32 0x2da00dc5510b46) (w 0x3b9c557856f00f2 0x26843f240b78816 0x2afc4898bef0eae 0x102c2e1823f829e)))) (q (q (q (w 0x85c00d80050fa2 0x3740e0823e8037 0x73c17b85cb11e6 0xc3c43283430e2a) (w 0x2f6c07581ff1c3a 0x2fbc0f2888b074e 0x1d8c30c8913123e 0xf43a5873502d2)) (q (w 0x20401641c191aa 0x23fc4fc87e510fe 0x244c48f8bef11ce 0x81c00d81c111aa) (w 0x85c30c80051216 0x3fc46a401b840a 0x1f340b48763035a 0x1400d82050346))) (q (q (w 0x244c0b588e68037 0x1d8409980b681ff 0x1b44114814882d7 0x8bc47980f301f6) (w 0x3874186831710ca 0x23fc0f28e2905ee 0xf43a587351226 0x230c3e880fb854a)) (q (w 0x5260e1858d028a 0x16940f484730015 0x68e2148ca5149a 0x265c166831503b9) (w 0x1d2c39a89530706 0x189c22c41ad807a 0x122404a883905ae 0x9ec0ef884709c6))))) (q (q (q (q (w 0x68c47981ad04da 0xb9c00288d51226 0x8140e1801b030a 0x2c1a04ac1491186) (w 0x3b44134149877a 0x46443287a7062e 0x3a465086be81db 0x3ec46a4119995e)) (q (w 0x5f41cd40fb9186 0x21920becca5196e 0x23ac45041a38d0e 0x1d8c44c8865062e) (w 0x21c70e41ad82d2 0x7941c28e2901e6 0x1d2c39a88e71226 0x340c1f688c3007a))) (q (q (w 0x31540be88f302a6 0x6c2c680950386 0x3ea0bec145040a 0x3ee0e1817d000a) (w 0x1434652819b15a9 0x170c3ab839d0d06 0x53c55f80cb05a2 0x5f6173800506fa)) (q (w 0x1254423419b9226 0xc340ec89d501c6 0x32945e780530c86 0x14e2a08b3f032e) (w 0x211c222827b0fc9 0x10fc43f819f0ff6 0x23fc02985c30eae 0x1ec43c888e71226)))) (q (q (q (w 0x230c0a78abf0b46 0xb9c0cd800506fa 0x25407d801b028a 0x230a029c90b0386) (w 0x23cc07d809501fe 0x54334405380a6 0x211a00ac49503e2 0x5f406240e393aa)) (q (w 0x5f64898533094a 0x230c0be80ff11e5 0x25400d81c301f6 0xa8c023401b80a6) (w 0x1f34016889880a7 0x5a43b18c4d102e 0x248c002801b004a 0x264c2654025828a))) (q (q (w 0x32b45cb402d86be 0x192c77c40958c16 0x57c548800a81f7 0xbc1138ca50466) (w 0x38e402f85e5032a 0x6c01280fb0c06 0x1014653817e805f 0x15c2017c02f18aa)) (q (w 0x1e2433b8133093e 0x3ee0a787ff054a 0x3ea07fc27d0181 0x3ee2e182210c56) (w 0x44205823b0c61 0x24ac2778c5882bf 0x1eec48588e7123e 0x19dc2d1879102d2)))))) (q (q (q (q (q (w 0x5f60a787ff054a 0x230a072cca501c9 0x8ec31883ed02fa 0x141be815f02a6) (w 0x394479864b0b86 0xb9c00d8025005e 0x296433c856882a7 0x1a5c058849882bf)) (q (w 0x54c02f8bd71d2e 0x2cba058c01b004a 0x165c0fa8177000e 0x24b4270803514ae) (w 0x189c0af89ed1afa 0x54c30180e50162 0xbc00d802505ce 0x18c407d88c2806b))) (q (q (w 0x2c601a8405005e 0xa944588b851165 0x1fc43ff867700ea 0x127c4858169029e) (w 0x286452f8ce904b6 0xb9c00280b10c6e 0xd401785c30036 0x1a2427e8218805f)) (q (w 0x2ed40af8cd71772 0x180c7db8e2f1936 0xe541cc8405005e 0x6c0128005006a) (w 0xd6076890a805f 0x3ac0ff830f1915 0x2354152891f074e 0x5a40a787630ffe)))) (q (q (q (w 0x230c35085d50c32 0x1d6012801b000a 0x32bc8288d630081 0x10401a88d48083) (w 0x1bc46188f3054a 0x1d4017800502de 0x141a020c01b004a 0x14ec08180b194b2)) (q (w 0x68c13782b481cb 0x69c0ca40ed90ca 0x226407680e511e6 0x23fc0a7875b0ffe) (w 0x230c46a890b11ce 0xbc012801b000a 0x1b3a017c04100ea 0x32bc4009051128e))) (q (q (w 0xa9447f8035034e 0x9b447988c3028a 0x2a840b7806f18be 0x94173807500be) (w 0x3fa01ac02f0036 0x235448f88e708ca 0x9401a85d50d42 0x10648580050036)) (q (w 0x173419b812f1f55 0x95c550828f006e 0x1401a80410c06 0x75c00d802505ce) (w 0x812017c02f03a6 0x414418681450392 0x1403a86031b92 0xbe012802f0036))))) (q (q (q (q (w 0x7fc28c835d0059 0x247c5f780eb074e 0x23540b487f10ec6 0x1864002890b1186) (w 0x6c01286a10baa 0xe6c3048694805b 0x2545cc84050f0a 0x2e40b8811301aa)) (q (w 0x6c0128333005a 0xe6a016c02f05ce 0x260048265197e 0x266c1cd83d902c1) (w 0xb5c330819709c6 0xccc01686030522 0xb9c00d8025005e 0x9629d815c8037))) (q (q (w 0x38a2016c67d121d 0x1e3c0f28e510702 0x22a017c913054a 0x9f454b4035800a) (w 0x6740d14037922a 0x1ba419f82051216 0x246400282a517de 0x6c01e88c3028a)) (q (w 0x51448f8bdb143e 0x1060b48763040a 0x1d61dd8c450245 0x262045c0ef1ec5) (w 0x26609180bb0732 0x204234861b0891 0x2ea040c0cf0e5a 0x50c1d340cf8a76)))) (q (q (q (w 0x1448f80e591aa 0x2464728891281db 0xf439a891f04fa 0x3ee00d81451186) (w 0x1240a383d10b6d 0x17242d3841d0c4a 0x1c540f182e911e6 0x1b8444580cf0ede)) (q (w 0x26bc47381d10db2 0xd7c18a8919217a 0x1cd43f0824706ba 0x3ac1d381a30a32) (w 0x1040b4803d0b1e 0x6c07686a11186 0x51413e80fb0baa 0x311403c8aa48083))) (q (q (w 0x48c1dd88651132 0x247a024c0cf0132 0x25d2020c90b0082 0x6d443f4099826a) (w 0x51402088c303aa 0x230c0a28899035a 0x5140d4804081db 0x9bc4cb404181da)) (q (w 0x16d41c140ed844a 0x79408740fb8b6e 0x233c4668aef0456 0x53c2c787e1157e) (w 0x3fc017891881ff 0x1d2c39a80051186 0x34e2017c01b007a 0x18c22c839d199e))))))) (q (q (q (q (q (q (w 0x387417840639516 0x2e74046808714de 0x23cc03180f311ce 0x173c17380cb0186) (w 0x53c55f874b005e 0x9d407681e50082 0x1cd446189191ca2 0x205403c8145007a)) (q (w 0xbe00d90bd1226 0x211c017815911fd 0x42f44898e5104f6 0x6c01e87351232) (w 0x70c0a282051186 0x30c54580da805f 0xc7c04c8300810f 0x168c3d2803d0e96))) (q (q (w 0xc342879050811b 0x9b457f88468133 0x27f41b58383136e 0x3aa2065c1690ec6) (w 0x254c48c835f186a 0xe6c20d8e2f04da 0x41447d58ce109c6 0x32c186830f062a)) (q (w 0x142c787e11186 0xdac2e181450c9a 0xb9c017804113fa 0x116200dc01b0386) (w 0x180c59a8d391aca 0x153c60a8452805f 0x6c4574041897e 0x3294275839a8197)))) (q (q (q (w 0x215442440db83e6 0x3fe25c832481e7 0xe9c0b487f1001d 0x14160400f80ca) (w 0x67462088308207 0x6c002889d033e 0x2aa40d2884c821f 0x43c43483610882)) (q (w 0x22b444d8005113a 0x40b487630036 0x17da087c00106f6 0x3ac1d3873506ba) (w 0x2c22091c27d007a 0x32940a5850709d6 0x37406b894511e6 0xe9c2d58847061a))) (q (q (w 0x42a447f807900fa 0x28ac3739085123e 0x10f400280ab0b46 0x1f4430c810f0402) (w 0x230c0a288990b1a 0x88417188d4825f 0x1f342cb8ce90c62 0x3fc557813302aa)) (q (w 0x247c00582b70986 0x14008840b008e 0x52a09ac10f0042 0x3620a1cca50c2a) (w 0x25140a188f30362 0x1e442380dd0f9a 0x23fc7ab894118ba 0x1b9c3b19085123e))))) (q (q (q (q (w 0x1444c85a302d2 0x4d40a280d9821e 0x4d64618201025e 0x117c58685e10eed) (w 0x242c2e887e70a1e 0x843e880470ae6 0x11e09a810f0402 0x4d4485811b11fd)) (q (w 0x11e44c88c3008e 0x25c40048b6b1aed 0x11c1998b9b1952 0x43c1008021026a) (w 0x11e0a688328013 0x9f40f68bd112a6 0x1445888bf1106 0x1bbc48f411b8402))) (q (q (w 0x8400288d50072 0x4d6004810f0402 0x145d3804701d5 0x51e4418047917e) (w 0x51406c81450012 0x232206cc12f026a 0x2be0028885015e 0x84057803902d9)) (q (w 0x364004810f0402 0x8420580528073 0x35a029c10f0402 0x14f42d580ab1456) (w 0x226448f90a911fe 0x10f40028039028e 0x43c25e88f30c32 0x2e400480d900a6)))) (q (q (q (w 0x2600480d900a6 0x3fcc00188070d25 0x1f22001c0890106 0x2d404190bd03ce) (w 0x2c3a1835f024e 0xe9c39a82cd1186 0x6c002803d01d6 0x240a2889904fa)) (q (w 0x8040878021123e 0x22406340398022 0xfdc31d82a906d2 0x2c5409282031416) (w 0x23240968be71776 0x40c4658aef07ce 0x23444668885119e 0xe400480051162))) (q (q (w 0x12b405e867680a7 0x29dc1668003027e 0x22dc05580eb0a7a 0x22fc4418e4719a6) (w 0x43c350801b000a 0xf2c1d540038012 0x17740d788f90cda 0x17cc1158347120e)) (q (w 0x2afc0f381d10f92 0x3fcc36a877d029e 0x2172057c0830112 0x3c406f88f31556) (w 0xaa409e8b150b56 0x2bc09340c7821e 0xe9c3a182cd06be 0x6c002827d01d6)))))) (q (q (q (q (q (w 0x2be01e8735087a 0x342ef8019069d 0x420c48a802d07d6 0x1cd406380af121e) (w 0x2ac01e89e10fc2 0x80408786a1000a 0xe402980030012 0x283c00540039132)) (q (w 0x173c08780210022 0x42a405089188073 0x6c01c88c300a7 0x226400180090402) (w 0x2be85e81228007 0x230c2ea801b123e 0xe0048003028a 0x8ac2e285df0031))) (q (q (w 0x244c00cc03d0e6a 0x51407583a71232 0x46c004810f0d42 0x21b2063c003123e) (w 0x20d40dc87cd043a 0x144588103126a 0x51a06cc03d0e6a 0x31c2ea80d9015e)) (q (w 0xc004801b123e 0x2bc01c8200815f 0x36446840398012 0x31e0048003000a) (w 0x11a050d0a90141 0xc057801b00a6 0xe606380390012 0xc6c0b384e31fa5)))) (q (q (q (w 0x80415b84c30de2 0x44574800b021e 0x43c00f82010042 0x23b47a983f0808f) (w 0x42a447f90bd1232 0xe40238009000a 0x9f44618003015e 0xe44c891f018e)) (q (w 0x251447980db0015 0x211c03c80d7014a 0x2ac5d38a0b1456 0x235485488ff13ca) (w 0x804010843d000a 0x163400187d10c32 0x2eea004c8c3021e 0x2e0a006c00d0032))) (q (q (w 0x104306863714fa 0x9b40998f591072 0x15c529818901ba 0x20cc24489d700f2) (w 0x22e4723800b174e 0x8445e88b11176 0xf400880030402 0x1b9c00280ab0fc2)) (q (w 0x43c0a78abf0b46 0x36c36940198012 0x84244847b0136 0x1e413682668073) (w 0x18dc01c89d70cce 0x5e40058be707da 0x4401088cd15de 0x53c55f803d0e6a))))) (q (q (q (q (w 0xfb43e389128083 0x8ac010800b0072 0x199c13687428073 0x2f9c4eb863700f2) (w 0x8ac0a78abf0b8a 0x8ac02080391226 0x80400280191232 0x44004810f0006)) (q (w 0x42a400689128033 0x3648c810f0d42 0x1405587e11186 0x640a280030c9a) (w 0x1e452940198012 0x3d6469c826d08b2 0xf45d388330912 0x20d201cc0051162))) (q (q (w 0x1f2403e826d1eb2 0x14467810314f2 0x3d62020c03d0e6a 0x2e9c3e4884704da) (w 0x38e40ed8041217a 0x43c301803906d6 0x43c001801900be 0x10f439988fe8083)) (q (w 0x6400280411186 0x102c27340198006 0x8040878b6f163e 0xcc435f40418006) (w 0x23cc7208e430242 0x374244814308b6 0x2f442d58079108e 0x80401090a9210a)))) (q (q (q (w 0x168c373803d0006 0x184c0054047821e 0x846528a4d0d3a 0x14e08780030402) (w 0x10446180470289 0x10600c8003030a 0x11e2e7804d010d 0x13648c801b0141)) (q (w 0xc00c8041008e 0x106461810f0402 0x2f5a023c3d70cfd 0x138c6a08a8b19d2) (w 0x2c15b84c30636 0xe202fc0210022 0x80402f8603009a 0x43c0018041008e))) (q (q (w 0x34e422c40198032 0x6600c88988073 0x12145438cb708d9 0x15405682968083) (w 0x2cd469c836b21ae 0x1363018b3b16b6 0x2352020c4850082 0x2ac3f08005001a)) (q (w 0xc00c80410c9a 0x24002810f0402 0x804002804d1186 0xc00c8485021e) (w 0xf2414782de8013 0x7643218bb70cce 0x2b84029894f0d52 0x43c1008021030a)))))))) (q (q (q (q (q (q (q (w 0x4ea006c003090a 0x43c100800d0302 0x3600480030032 0x35a404d8a0702e9) (w 0x2b45a8832f03de 0x2b842168c8703b2 0x2cd432e8af5187a 0x5bc59d816117ae)) (q (w 0x14004800d0c06 0x121408782010042 0xe44c80030032 0xc004c37b0195) (w 0x41442498faa8007 0xe7428588f2801b 0x18f414980dd0a1e 0x231444287f50d96))) (q (q (w 0x3604001800514ce 0xc00288d11196 0x119413e838c8033 0x144449888d110e) (w 0xc00280cb0032 0xe9c57981ae8033 0xbe4060402184fa 0x62020c46504fa)) (q (w 0x3140cc40198012 0x2154436404d93fe 0x14458888514ce 0x6e42eb40518006) (w 0x22144628a6700a2 0x145f586e70032 0x21444c40518006 0x32c1bd800300a2)))) (q (q (q (w 0x9fc0dc8dfc80a3 0xf400288931aaa 0x32c028837b0006 0x23c07940198032) (w 0xc01a4051a07a 0x14e06284a4806b 0x14ec08a81f90219 0x28c6b340558662)) (q (w 0x2f94231841d0ef2 0x50402a88f31c9e 0x37438889d30f4a 0x16742d1819107be) (w 0x233400c8961007a 0x231444e88cb14ce 0x6c00280351162 0x299c37c401b8006))) (q (q (w 0xf9202ac003000a 0x2154049405f8006 0x9ec38b805f011e 0x1f3401e89530e22) (w 0x400d81b500aa 0xc473401b800a 0x17e306877680ab 0xc5c48281188e)) (q (w 0x512043c5330032 0x17c1404035806a 0xc2598afd1d36 0x21a02fc5330032) (w 0x23c31e86c308be 0x145f586e700aa 0x42406e850b073a 0x401a85330006))))) (q (q (q (q (w 0x15402f82d080ab 0x408480dd1656 0x380a02ac0350006 0x16a02fc003000a) (w 0x17c00189b104aa 0x16e0028beb0dce 0x14481e82a10e85 0x16c5f586e7011e)) (q (w 0x2fac373805f04b2 0xc00d8051800a 0x6e02a88f3006a 0x146479800300a1) (w 0x28ea00dc01b1131 0xdbc1ce80712162 0x141441a81c50016 0x13ac274832d03b2))) (q (q (w 0x253c52c845f092e 0x2e2474d9051174a 0x30f411385331956 0x6401a80cb0c06) (w 0x6c0028003118a 0x32c61e80510002 0x6400d8603006a 0x131441b40058002)) (q (w 0x3741ce88250316 0x3b441868b2b0a0a 0x414452c845f092e 0xc11385331712) (w 0x64000801b006a 0x32c61e8051000a 0x6400d80010c06 0x151c0284003806a)))) (q (q (q (w 0x197457e81610a66 0x6c00080350006 0x600488990032 0x2001c6410ccd) (w 0xdc400040058682 0x6615980008013 0x200dc2350001 0x594000403586c6)) (q (w 0x1560ad800080a3 0x8c202dc3590001 0xddc000405f800a 0x21e1bc800080e3) (w 0x2049c3530001 0xd5c00040a186aa 0x2ae15c80008147 0x2056c6ab0001))) (q (q (w 0x1dd400040af978a 0x31e78c80008183 0x2065c0051f1d 0x141b340d78ffa) (w 0x36e322800081b3 0x2a8a06fd0bf0001 0x1436d40f1800a 0x40e81d800081e7)) (q (w 0x2084cb8f0001 0x1415e410d953e 0x615f8000821f 0x2c0a027c005009d) (w 0x14054411b800a 0x2fc7268676800b 0x2a054c0ef017a 0x27e168809f060a)))))) (q (q (q (q (q (w 0x225c0b985150375 0x2f64498887111e 0x27c34f86631305 0x4863a487e305a2) (w 0x22ba091cb551221 0x49601e87111cca 0x16ac3d88b4d11d1 0x116a093c8f30b46)) (q (w 0x4b62e280391266 0x1b9c4798b63115d 0x3b545df412f8b46 0x4a4351413585a2) (w 0xb444a18a5d026a 0x138c57b41298a66 0x62400985aa826b 0x2a009c5a30dce))) (q (q (w 0x129c1cf413b80a2 0x23cc1078bed1426 0x232209ec5a30f4a 0x1bca0a0c89d1052) (w 0x13ec48f41438632 0x376a0a2c70d0fe6 0x39ac4424147890e 0x5364798a67154e)) (q (w 0x3d5418c800f114d 0x16744f7888b074e 0x8dc4ef400f91aa 0x3c11c88d082a7) (w 0x3e30c811702a6 0x13e02b804f0311 0x32e1228e230195 0x49a08bcf6312a5)))) (q (q (q (w 0x3f9c18683110446 0x9cc0e8829d05e2 0x16744f787c904f2 0x49e0f2814f0dc6) (w 0x49c1108f9100bd 0xfb427b8ff30e52 0x3544a288c91826 0x20d403c8a670106)) (q (w 0x16344668c65009e 0x49e5f586e70c32 0x27bc13e89971225 0x1c6c02f41538b3a) (w 0x88405a800082ab 0x244c0f289971ec6 0x294c1ad830f0112 0x9f407583a703fe))) (q (q (w 0x5a43b1803d11aa 0x2264457859d13de 0xa7418782f08003 0x24000891e816b) (w 0x3d413a8a728003 0x15c3f2804f0152 0x2d43ff85a30dce 0x116a0acc14f0dc6)) (q (w 0xcec08a415b8912 0x57e42d88f3022b 0xbd40418fcb1b61 0xc640bd804f016a) (w 0x168c373892311aa 0x5960f2814f0dc6 0x13e2d186e7009d 0x5ec6d88fcb05e9))))) (q (q (q (q (w 0x1b8c533869b016a 0x59e041808f029e 0x240b6c61902c9 0x5c645788991226) (w 0x5d614e831305e1 0x8b41128691014d 0x17142fc81e1069a 0x5d42ce897f1232)) (q (w 0x5d60a786e303ca 0x82411686df2025 0x1f9440a80a901ea 0x176c0a787ff00ae) (w 0x2a62ce897f03ca 0x23920bbc4891349 0xe7403c808f02b6 0x2e9c3ab80a9108a))) (q (q (w 0x5d44698123122e 0x48e2ce897f0c9a 0x56e44c80091226 0x5c60008171115e) (w 0x3e44798ca50435 0x79417882f7061a 0x3d820bac14f0dc6 0x18041e783ab0416)) (q (w 0x5e60f287570bb6 0x142c531839d19a1 0x3e44798ca50a0e 0x211a0bec1e501ba) (w 0x10bc479417f8912 0x25fc2ee878d0bda 0x5fc22d41818b3a 0x36c408b418580f2)))) (q (q (q (w 0xe740c28a67062a 0x1e040bc866f0302 0x3fcc36f86d10fba 0x224350864d0012) (w 0x23c03e89ef0106 0xa741538619009e 0x5f417a830d02ea 0x53c371859d12fe)) (q (w 0x39c0af411783ca 0x168c373805716c6 0x237481b883e82bf 0x57c0cac08f00fa) (w 0x65c081811703b2 0x22642c6800102e2 0x13c2e280a8822f 0x21040bb81808153))) (q (q (w 0x1e040bc85c50cde 0xc347f986df0fba 0x5f40ba82f5054e 0x1a8432680630732) (w 0x53c371859d12fe 0x23c044807903ca 0x23c473807d0106 0x57e350864d0152)) (q (w 0x5c408b88991226 0x122409640018002 0x600088ae822f 0x3a096c1d71e01) (w 0x1634000812d0442 0x247c0a98126801f 0x16340968221001e 0x1b62007c0090002))))))) (q (q (q (q (q (q (w 0x32c445412782aa 0x9f4075899d062a 0x224c44281e50197 0xb14004800f111e) (w 0x27bc0b487630002 0x3e45786190b3a 0x29a096c3cf0039 0x23542f983c1003a)) (q (w 0x25fc83a83cf045a 0x29e0f285f90b3a 0x9140538083024d 0x267418a888b02b2) (w 0x5a43b188d501d6 0x29e0f2859d13de 0x2448982c5123e 0xbdc05f8676824f))) (q (q (w 0x1f942ec8a73054e 0x24442827d1116 0x292c0f290750be6 0x49c44788931122) (w 0x16744bf89ef058a 0x22bc0a787ff0dc6 0x1f22007c001001e 0x2be42ce40bf83ca)) (q (w 0xd6c52088d4824f 0x39240ba829900b6 0x1d8c2c680bf0442 0x3f7c0c2405b82d2) (w 0x54e53388351eb2 0x327c0ba82a714e1 0x22400082c50b1a 0x54c13782750106)))) (q (q (q (w 0x1864027807d04da 0x16c0f2859d12fe 0x55600780091226 0x3fcc7e582a70325) (w 0x54c0aa8db91b62 0x4162805b04da 0x25fc0f28009001e 0x20c0a786e30b3a)) (q (w 0x1864489804f00fa 0x16e489800902da 0x2262048c0ef0121 0x233a02dc8af00b6) (w 0x17c00482451482 0x1e043ef81790b8a 0x23c36b86df0e4e 0x79432680910112))) (q (q (w 0x2264025c04b0d42 0x5a43b180bf0fca 0x53c371859d12fe 0x3c02d815b1226) (w 0x233c08b883480bf 0x29c208bc07914ce 0x1f408b827504de 0x24405480890106)) (q (w 0x16744bf864d058a 0x2460f2814f0dc6 0x221413a826f2029 0x17c00480911496) (w 0x4162815b0d42 0x16744bf800f0c9a 0x22bc48981e500b6 0x39c60c883e8003))))) (q (q (q (q (w 0x141a007c187080e 0x5946528dad12e6 0x13c03c8a91193e 0x4cc2d580dd0c32) (w 0x23cc099819111ce 0x4cc48985ab01f2 0x16e2c680090002 0x226202fc18d086d)) (q (w 0x40fa02dc8af00b6 0x32942968401190e 0x288c00580d10a0e 0x59454880d50b36) (w 0x1e42d580dd0c32 0x1b9c3b088f30312 0x3d8a054c13317d6 0x2d462e827d03fe))) (q (q (w 0x7940548a671aaa 0x4c0c480ef1226 0x4099858d0b56 0x1d8c0048beb0dce) (w 0x1b8c2ce89ef02d2 0x22bc44c805b029e 0xc3c1768f628027 0x1b9c007405b83fe)) (q (w 0x72007c1330b46 0x41d42fc88450bea 0x7943e189190912 0x329406940a99c6e) (w 0x18c1cc80a902be 0x18e0f2859d12fe 0x41d42fc85f10039 0x1d5c09685da803b)))) (q (q (q (w 0x7942ce897f005a 0x79400e8918805b 0x16744bf8063005a 0x1e42d584070322) (w 0x1d8447981890106 0x3c09985a30dce 0x17e200ec0010026 0x7446f9075025a)) (q (w 0x16744bf800f03ca 0x62404185ab0322 0x4cc00985a30dce 0x12c05f400f8002) (w 0x48c350815f0122 0x16744bf81690ec6 0x3c48981890dc6 0x53c09985a30dce))) (q (q (w 0x29a00ec0010026 0x7401688d5016a 0x20c007891303ca 0x4cc0c885ab0312) (w 0x1b8c2d186e70002 0x22bc44c8013029e 0x267402d80ea8003 0x273446288e10cb2)) (q (w 0x1d8406e80ef11e6 0x23c04480790b56 0x1cd438881690ec6 0x1d44f1400f807a) (w 0x1f740e681d08027 0x9da016cdb3003b 0xf438885ab0ec2 0x59c130817a8097)))))) (q (q (q (q (q (w 0x16e04788c511ca 0x4e00980291c31 0x3fba014c06b04d1 0x1ffc12280cb05d2) (w 0xc5418787630e6a 0xf4075814f024e 0x9f40bd838302d2 0x1ae04e88f280c7)) (q (w 0x12ac64e83ad1cad 0x1fc400e873f1fe6 0x5a418a830f0f4a 0x2241d380eb0b46) (w 0x1d2c516409192c6 0x2a0401e8adb013b 0x2a600488d4814f 0x1cd4014827d123d))) (q (q (w 0x2264054803d00ae 0x23cc29d80b0816b 0x15c42880dd01f2 0x972058c8c50832) (w 0x374014826d076a 0x1ac01e80570e6a 0x19da058c0090162 0x88424f826b05de)) (q (w 0x31547db8ad50b86 0x53c3ff803d0e6a 0x2fc01f8864817f 0xa747f840bf81ba) (w 0x31d46d98c4d01b2 0x2fc47388ff1246 0xa4099826f04ea 0x251c39a87ff0312)))) (q (q (q (w 0x53c07380f50dce 0x175402b85a3007a 0x2a4058806b0c32 0x10c44c80b50002) (w 0x16e004805a80d7 0x2a2035c06b1131 0x2c6021891f0a7a 0x285400580451f95)) (q (w 0xb64287851d1356 0x39c43285d5162e 0x106c56a84bf078a 0x219406e864d007e) (w 0x11441d7403f81ce 0x2f1c224812b0796 0x211a022cd1311fe 0x5ec40b826f007e))) (q (q (w 0x251c2d189d10632 0x2a40b4880d007a 0x1e442ea8923008a 0x15c07a80ef16c6) (w 0x168c37381890266 0x1b9c5b188f313fa 0x16c473836b0b46 0xdac00080b113fa)) (q (w 0x2a201fc89900d6 0x186448f85d500c6 0x73418780d880b7 0x258c0ff8c5d074e) (w 0x5a43f8803d128e 0x18c0db88d480c7 0x4dc16a887f0fba 0x4cc0c18ee711fe))))) (q (q (q (q (w 0x1e403e804b108e 0x168c37385d500b6 0x24446a405b923e 0x247c2d186e716c6) (w 0xdac00988f30012 0x4e21e85d500b6 0x1d406680a711a9 0x16e03c8001007e)) (q (w 0x4e0008013007d 0x2fb41e6813f1849 0x5e4798017027a 0x23cc1dd86510175) (w 0x4c02b80e701f2 0x10da031c001007e 0x16c1ce88f303d6 0x4cc0c181851dce))) (q (q (w 0x4c2d1804b0f4a 0x1f403c8001007e 0x6fc053404b80c6 0x3e6202dc8d5108e) (w 0x18e422800b0912 0x12a035c0231245 0x84c24e404b8012 0x242a03ace1119f2)) (q (w 0x23cc07c8a030262 0xdac4fe80750123 0x136461385a8814f 0xe6c1ce8aad0a1e) (w 0x31fc4c8845b15d2 0x15c03c80a7090a 0xdac03a88f301f2 0x3e421e8016814f)))) (q (q (q (w 0x16c044808311e6 0x175402b807d014e 0x23cc07c801313fa 0xfc025836b00ea) (w 0x22bc44c80090002 0x4e12888ca8003 0x1b2c31e80dd18b5 0x231a00bc46512c2)) (q (w 0x231453388cb0526 0xd941c3403f91a2 0x5fc01c404b8646 0x29e20780de80b7) (w 0x604380710001 0x87c1d380410ea1 0x17a020c2370baa 0x102c086405f8746))) (q (q (w 0x24a40408d288153 0x3dfc01b821f0706 0x1cd44a38beb0f22 0xde0b487f1007a) (w 0x111c5cc86091931 0x258410f4081812a 0x20c2058c8990fea 0x56136827b002a)) (q (w 0x39c05ac0050079 0x12ec0518fb6817f 0x2582066c2d11286 0x1c444c88e70942) (w 0x182c3d640d1810e 0x6c66481d9072a 0xe9a069c3330182 0x1fc04b40d9862e))))))))) (q (q (q (q (q (q (q (q (w 0x14cc029407f8002 0x32422d40538002 0x39c07b409788b2 0x2214428889d1196) (w 0x2ec28783bb00e2 0x227405f88cc8193 0x4038888510a2 0x32606480d0817f)) (q (w 0x1c445780010091 0x34448f88d504fa 0x35619980d48093 0x232c07bc1b300d9) (w 0x2224479888510a2 0x45e18b810e821b 0x1b442c41238002 0x49e47981510246))) (q (q (w 0x1aec35f84e31d6d 0x49c457412b8002 0x364449412780e2 0x49c096c84b1102) (w 0x1c40248889021a 0x26e441a412781a2 0xefc02b807900fa 0x219209ec8850016)) (q (w 0x4b403888af0246 0x2ba406b813d0247 0x23cc0088127003e 0x34403880491112) (w 0x2d14465401f8002 0x504591807d10da 0x214446888c900ae 0xf43888071110a)))) (q (q (q (w 0x23cc444801f0246 0xe200fc0710092 0x43402b848500f2 0x3440388889110a) (w 0x5bc08b88f28093 0x3254087410d8002 0x180c08688590262 0x436000816f11e6)) (q (w 0x43442680f71149 0x3de038816f11e6 0x34e406b8b7d0015 0x63c301848515d2) (w 0x440008071008e 0x22340d980fa821b 0x3407b830d1096 0x22243018049021a))) (q (q (w 0x7c023818f02de 0x12600080d100e2 0x232c03c8ed10071 0x2144464855500ae) (w 0x3d6458940f7910a 0xe0c02b810f04da 0x34186800100e2 0x40b788f30c06)) (q (w 0xe74502818a801b 0xe42f4850f00f2 0x34242802f02c2 0x63c0b788f30c06) (w 0x36000804700e2 0xe0c417826d15fd 0x212c440831713aa 0x222402480f7001a))))) (q (q (q (q (w 0x11c0b7860311e6 0x40688071003e 0x7e1688b78801b 0x2b4017cfa30015) (w 0x4008840b16de 0x12600680be8073 0x36407bc0b510b5 0x136a07dc8af0002)) (q (w 0x32940a584910d46 0x1c403c8b13128a 0x364440410d8002 0xc547b140d99096) (w 0x22bc1668f4f01de 0x3ac0e387350112 0x1c407d803d074e 0x12448f80d904fa))) (q (q (w 0x1bda06cc00d00e2 0x16ac2af80890106 0x418b89a300ae 0x20e5d9800101ee) (w 0x20fc07dcd5303b1 0x15c0028215032a 0x48e01e87110002 0x4060867101f5)) (q (w 0xd407f8014824f 0x4340528a530016 0x123481b81270b9e 0x20c01e8ba71062) (w 0x12406c800100e2 0x5644c80d1001a 0x23cc08b800101ed 0x1c444488990002)))) (q (q (q (w 0x340248015115e 0x30fc622400d80e2 0x2ec1dd80c915b2 0x2144038889d01ce) (w 0x23200ac0d1110a 0x234c00a88f30a36 0x2144038889d001a 0x19946ea4015817e)) (q (w 0x403880351c02 0x6410981d88093 0xefc4c486611412 0x2a003c049000e) (w 0x4420580a9003e 0x27402b40198002 0x22bc00fc03d0706 0x1c400680150272))) (q (q (w 0x21c44c80710942 0x23741468900801b 0x240064015911e 0x258400288dc801b) (w 0x1032002c001007a 0x8c71a404987be 0x405a40839eaa 0xb4456a86cc811b)) (q (w 0x303a04ec001049a 0x2a341f485310856 0xccc061800d0a76 0x35404040a58002) (w 0x1c406180a50a8a 0xd2040c0010666 0xb4452e802b018e 0x1992052c0010666)))))) (q (q (q (q (q (w 0x2c2050c5d30142 0x444c80d50222 0xe6a054c0a511e6 0xccc0508c55004e) (w 0x20405480278002 0x31c63940a180e2 0x3429d82d1160a 0xe5c09a40a98002)) (q (w 0x2fe07c8898816b 0x3534482827d0a41 0x32644688cb1c6a 0x414c293808f1e69) (w 0x2d8c4a48756811f 0x224c6aa8c57121e 0x3663b688e681a3 0xbac13e90bb0289))) (q (q (w 0x23c18686bf0bda 0x39e44c88d504fa 0x14842e5830f20c5 0x35540d080d10de6) (w 0x324073889311a2 0x3646e940e78002 0x10143de81330b7a 0x324073850f195e)) (q (w 0x23cc30c800d017e 0x14f205fc0a10152 0x220444e88ab1db6 0x127c17e40bf817e) (w 0x36653388c5029a 0x172c121830f19e9 0x2b944cc8f7902ae 0x68406880f916c6)))) (q (q (q (w 0x224c4688d5511c2 0x1fcc02e40d18002 0x5ac051870d0c62 0x221202ec40b016e) (w 0x3dfc059805d0042 0x2a447980b50906 0x2c5bb845f0142 0x102c00080ad0022)) (q (w 0x28c318405d817e 0x32bc2a4843319d6 0x3e45e640a3801a 0x17444981a11086) (w 0x120c7bf80a911e6 0x2ddc05080a3016a 0x405680110016 0x227202ec0bf0816))) (q (q (w 0x1744188881174e 0x2ddc05180b50906 0x102c00880ad0016 0x1760508001017e) (w 0x244a051c0c70015 0x1b8c3d08abf00be 0x239c07c89f70e16 0x2a4479803900bf)) (q (w 0x284038805d1132 0x2c1202ec071115e 0xb44063800d18e6 0xf6c6a640b38002) (w 0x1c444e888990312 0xe743ab87d70faa 0x2c2e181070a1a 0x2b542b98133013e))))) (q (q (q (q (w 0x2cc28789551772 0x247c08080c7002a 0x174006800105a2 0x3d547bc40158142) (w 0x9f4047869b0632 0x23cc07c80c901b2 0x23c05e888c811f 0x186400a88f301a2)) (q (w 0x56457805d0142 0x27bc3b1830f0195 0x1c3438388e3011f 0x5ac469891d0266) (w 0x3e430c8023016e 0x1d4407889048047 0x3e404180231196 0x8e00c88f30002))) (q (q (w 0x224c44b851517e5 0x22140b9888d111e 0x17bc7cf803a8107 0x284c45588a70016) (w 0x8c44e88a5115a 0x2b400c88f30106 0x400a840b0022 0x33200ac05d0142)) (q (w 0x2c3dc81070a5e 0x41688101018e 0x17c4794023801a 0x28400a80230077) (w 0x1aa011c8af1132 0x381c5bb405f81f2 0x232c3a8800b104a 0x2b400880f900be)))) (q (q (q (w 0x6447980010816 0x17400a80231132 0x1ae5e8883080bf 0x1ec5bb87c50912) (w 0x227445288ad0016 0x64479805f1102 0x8c2058011015a 0x1c402e8001002a)) (q (w 0x2c2048b98802b 0xac0848d630736 0xccc006853b0cf6 0x3adc22340198002) (w 0x6406980951c92 0x419982d709c6 0x1a424f80768047 0x11540498079073a))) (q (q (w 0x10b42198e49190e 0x8c654903f0736 0xb5c271801911e6 0x400a88990666) (w 0x247c00b88e68033 0x4e44c891f0026 0x2264009803b115d 0x1e404b40138032)) (q (w 0x9f40d781c708be 0x273c2f6891f11aa 0x1c0c06d81d90676 0x14ec05a80fd0802) (w 0x6400680130002 0x3e404640139132 0x3172011c89d119a 0x243c0448db3003a))))))) (q (q (q (q (q (q (w 0x1fc418a830f11ee 0x23402b85ab0ec6 0x407c8169021e 0x8c45788f30d42) (w 0x794047405d91e6 0x224c0b4859d074e 0x1744428881111e 0x5430c80190026)) (q (w 0x14443b9801c8027 0xc3c3f885190a26 0x3ac0b48131062a 0x3e42ea827d074e) (w 0x76874800a8033 0x22ba02ec0f90161 0x1c4009891f01ca 0x17e533804e8027))) (q (q (w 0x11e000804703f5 0x17e44e805f1199 0x1de30c804f1225 0x1c0c03b80fb1c95) (w 0x3429d81150a82 0x5400980470002 0x5400980470076 0xa3c41c4077915e)) (q (w 0x2e9c321883f00f7 0x2f2c04b408383b2 0xb0c03c807d02fe 0x2afc04181e5009e) (w 0x11c30c814f0dc6 0x3429d8703022a 0x20e00a80130002 0x3f4207803509b5)))) (q (q (q (w 0x190c7da86310292 0x23441f401b8036 0x20940ec864300f6 0x464186833b066a) (w 0x20c479806f01f2 0x11c46a8077001a 0x22bc00a80010026 0x400d800c808f)) (q (w 0x11e02388988037 0x1d1c4e98bc711cd 0x181c55e81db05ee 0x1a41f681d90532) (w 0xe7428180df03fa 0x42406e8e010016 0xccc08180590056 0x3e4141402b8002))) (q (q (w 0x11c009802b11e6 0x29c003402b915e 0x40c0158075193e 0x4c00a80010666) (w 0x79408d89ba800f 0x9bc13a8913002b 0x5ec07086e301de 0x248c18c814f000a)) (q (w 0x186402f88af0002 0xa002c047000e 0x9b406e81bd08f6 0x248c18c817b003e) (w 0x23544578001001a 0xe00280470026 0x3e4002c08d1225 0xc47988af0027))))) (q (q (q (q (w 0xe0388899000e 0x1e00080810171 0x1e472589f31d75 0x405a8f7f0a42) (w 0x340df80070a8e 0x3edc08c401f8006 0x1bcc4cc830d0442 0x79400f80391c96)) (q (w 0x1c00080f91226 0x22bc001800d037e 0xc200fc0a911e6 0x23402788f301ba) (w 0x2274466802300be 0x1c000802b8c32 0x392c0e340318006 0x448f827d009a))) (q (q (w 0x6fc0e5809a8073 0x3f404b8987086a 0x2d401c89f31fa6 0x342a380070002) (w 0x14c00d81d88073 0x461c8039022a 0x23ca00dc00d000e 0x1c00d80398026)) (q (w 0x22bc0188003003e 0x354457805d000f 0x405288f3004e 0x7e25a8bd28037) (w 0x14d4168815d0145 0x9e00680011586 0x50c290827b10c5 0x6fc725891303ca)))) (q (q (q (w 0x22bc006811f01f2 0x7c4f9802e8063 0xc42058011015a 0x6c46a802711e6) (w 0x6e00380030002 0x400d80b90055 0x129411b401f8006 0x340008535018a)) (q (w 0x400d80b90076 0x22bc00f80070006 0x148418c8f54804f 0x105c416402b8a4e) (w 0xbe41d8ab91252 0xbc03e827b0055 0x3426085788057 0x51c00e40318002))) (q (q (w 0x3429a8031090e 0xee4b18844803b 0x7401d807d038d 0x1200ec91f04fa) (w 0x2ab446b81bd01ba 0x2e40068535003a 0x6c00f80270002 0x3200ec003000e)) (q (w 0x6fc0154027837e 0x7447980f9036a 0x6c05c8007001a 0x22bc00f80030002) (w 0x272001c0711132 0x3457680250276 0xa3447340078002 0x406782d1123e)))))) (q (q (q (q (q (w 0x64473401b801a 0x23cc07c8961123e 0x242c350801b003b 0x43c04c806c8037) (w 0x1c47980f90002 0x165a003c01b1216 0xd413880af0856 0x2bb4168802514ba)) (q (w 0xe400080c3001a 0x1200dc0070b9e 0x400d8055020a 0x1600188d5000e) (w 0x22ba003c1b10019 0x21448f4005800a 0x1a8400e800d019e 0x273a00dc8d51216))) (q (q (w 0x4006847d02c6 0x2642e8401d8c06 0x49200fc001021e 0x23cc73b801f149e) (w 0x1400d88d5003a 0x1f402d8e4a800b 0x14003805700f2 0x235400e88f301f2)) (q (w 0x16001801b0c06 0x244c0f2808b0119 0xc5418789ef0112 0xe9c075859d038e) (w 0x1446a891f04fa 0x7645d381aa800f 0x19c400681150182 0x1c46a85cf0002)))) (q (q (q (w 0x48a00dc0050006 0x8c087830d01d2 0x1c00d88f301f2 0x3400285cf0182) (w 0x226445780010006 0x94c00b88c4800b 0x234c468820d0002 0x94c02040079196)) (q (w 0x87a00dc001123e 0x19c4b08d290032 0x6c47980f9021e 0x1e00382110002) (w 0x143c2e88e750065 0x3400b88c50176 0x5a43dd88d11196 0xfc07c8072802f))) (q (q (w 0x232c469801711e6 0xb40074017800a 0x7fc47e830f0112 0x17544b183a70a7a) (w 0x5a43f8876300ca 0x140038017123e 0x1243fa4007915e 0x5a43dd8a67118a)) (q (w 0x1a6c516817a801f 0x1b8c4b0805711ca 0x7dc0824017829e 0x1b9c00087f514ce) (w 0xc0c082401997d6 0x140008019002e 0x2ec08e89548037 0x6e00680010036))))) (q (q (q (q (w 0x234a00cc0170031 0x35a00ec8cb00ce 0x2acc05584c30216 0x44000884500c6) (w 0x4418c810e8023 0x1e403e8019003a 0x6c47980f900ae 0x22bc00380050002)) (q (w 0x234c00788c88023 0x274c022400f9196 0x239c2ce80f501de 0x3c00b84ed0086) (w 0x17540028beb0dce 0x211a007c0030022 0x5a43b18923102e 0x1304005848d11aa))) (q (q (w 0x14bc4c78c731682 0x3400780bb0776 0x1e0038001000a 0x3e404880170fe9) (w 0x22bc002800711e6 0x2e5168056800f 0x244c37180010029 0x9bc13a800b01de)) (q (w 0x248c18c817b189a 0x1b8c0b4876311aa 0x22bc0028007029e 0x32002c0711132) (w 0x1440944007836a 0x20d407c8cba8017 0x2312007c8f3113a 0x14d405d813705fe)))) (q (q (q (w 0x21b400788c900fa 0x6fc00188cf106a 0x1e0028007001a 0x3e408782151251) (w 0x1ac5f586e70002 0x4601e88f3001e 0x20d443690dd1191 0x26ec13a80f2802b)) (q (w 0x5ec02580ed01de 0xbc55c8841105a 0x1d8c0008845107e 0x27bc0a786e302d2) (w 0x2fac37380150b3a 0x9ec0148214802f 0x16744f7801700fa 0x565f586e7002a))) (q (q (w 0x3a409585831fa5 0x43c02b830d1c96 0x340df85470002 0x23cc00788af01f2) (w 0x340008113037e 0x9c0024017800a 0xc346d4891e8033 0x342a380e30042)) (q (w 0x33c0628b8908be 0x64002800d0002 0x74200dc01711aa 0xc54187883b05aa) (w 0x184373807d0306 0x2fac09788af0706 0x7641208b0b1efe 0x235400c801b11e6)))))))) (q (q (q (q (w 0x151c61c8d63002e 0x5e0008005001a 0x26ac018813b00fd 0x4200dc00d0a6a) (w 0x1400d80118032 0x1e003801b802e 0xdc06e8bcb1d35 0xc003801700ae)) (q (w 0x392c000801b018a 0x3429a80bb0032 0x1e00b8011000a 0x9b458281b505b5) (w 0x27bc13480dd11a2 0x234632867100fa 0x3c41a859d03ca 0x1c2e7889d119a))) (q (q (w 0x3400285470006 0xd2007c0190002 0x2bb452e80fd0016 0x4061800d0c92) (w 0x23cc009823c8017 0x1c2e780050016 0x2e00780190006 0x1b9c00681b521bd)) (q (w 0x2c00c800517d6 0x409080108017 0x1c00580030b9e 0x6d40df80148003) (w 0x2c0018001001a 0x2b9a000c005000e 0x23540068001174e 0x21c0388899000a)))) (w 0x12 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h62 h80 h95 h97 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z972 18),Z1881,(R Z2673 u50 50)⟩,⟨⟨(R u23 Z310 23),Z3964,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1196,Z2043,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,(R u95 Z1373 95),Z2205,Z3439⟩,⟨Z724,Z1617,Z2356,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u34 Z1911 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z352 u87 87),Z4039,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1245,Z2065,Z3071⟩,⟨⟨Z569,(R (R Z4166 u62 62) u126 126),Z569,Z569⟩,Z1406,Z2239,Z3500⟩,⟨(R u80 Z806 80),Z1754,(R u63 Z2394 63),Z3719⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3913,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,Z1962,Z2782⟩,⟨⟨(R u1 Z423 1),Z4063,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1286 u81 81),Z2106,(R u63 Z3235 63)⟩,⟨Z632,Z1447,Z2265,Z3572⟩,⟨(R u80 Z822 80),Z1792,(R (R Z2482 u111 111) u128 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3937,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1135 23),Z2013,Z2901⟩,⟨⟨Z515,Z4110,Z515,Z515⟩,(R u82 Z1332 82),(R u98 Z2154 98),Z3328⟩,⟨Z660,Z1503,(R Z2302 u61 61),Z3613⟩,⟨Z926,(R u98 Z1836 98),Z2623,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),Z1888,Z2681⟩,⟨⟨(R u23 Z317 23),Z3970,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1202,Z2047,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z548,Z4139,Z548,Z548⟩,(R u95 Z1384 95),(R Z2220 u123 123),Z3462⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z1630 u16 16) u31 31),Z2364,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z1037 23),(R u98 Z1932 98),Z2736⟩,⟨⟨(R Z378 u16 16),Z4045,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1254,Z2077,(R Z3093 u59 59)⟩,⟨(R u80 Z597 80),Z1413,Z2243,Z3524⟩,⟨(R u80 Z810 80),Z1766,(R u63 Z2401 63),Z3733⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3918,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),(R Z1982 u55 55),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),(R Z2115 u97 97),(R u63 Z3271 63)⟩,⟨Z638,Z1464,Z2269,Z3578⟩,⟨(R u80 Z827 80),(R Z1796 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3773⟩⟩,⟨⟨⟨Z249,Z3944,Z249,Z249⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2021,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,Z1343,(R u98 Z2163 98),Z3339⟩,⟨Z669,(R Z1526 u62 62),(R (R Z2323 u111 111) u125 125),Z3617⟩,⟨Z937,(R u98 Z1841 98),(R (R Z2645 u119 119) u123 123),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z999 82),Z1898,Z2692⟩,⟨⟨Z330,Z3976,Z330,Z330⟩,Z1226,Z2054,(R (R Z2990 u50 50) u62 62)⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,Z1397,Z2224,Z3467⟩,⟨(R u80 Z752 80),(R u95 (R u80 Z1640 80) 95),(R Z2378 u126 126),Z3686⟩⟩,⟨⟨⟨Z139,Z3901,Z139,Z139⟩,(R Z1048 u17 17),(R u98 Z1942 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u80 Z399 80),Z4050,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1265,(R Z2089 u33 33),Z3112⟩,⟨Z615,Z1430,Z2254,Z3540⟩,⟨(R u80 Z814 80),Z1777,Z2456,Z3739⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3925,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),Z1991,Z2872⟩,⟨⟨(R u65 Z450 65),Z4075,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1305 18),(R u34 Z2122 34),Z3317⟩,⟨Z648,(R (R Z1473 u31 31) u61 61),Z2276,Z3589⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1810 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3787⟩⟩,⟨⟨⟨Z281,Z3950,Z281,Z281⟩,(R u23 Z1185 23),Z2029,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,(R (R Z1363 u31 31) u59 59),Z2174,Z3363⟩,⟨(R Z694 u16 16),(R u127 (R u95 Z1583 95) 127),(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨Z953,Z1866,Z2653,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),(R Z1903 u97 97),Z2700⟩,⟨⟨Z344,(R (R Z3980 u62 62) u126 126),Z344,Z344⟩,Z1235,Z2059,Z3001⟩,⟨⟨Z561,(R (R Z4161 u62 62) u126 126),Z561,Z561⟩,Z1401,Z2232,Z3493⟩,⟨(R u95 (R u80 Z758 80) 95),(R u98 Z1739 98),(R u63 Z2385 63),Z3697⟩⟩,⟨⟨⟨Z172,Z3907,Z172,Z172⟩,Z1069,(R u98 Z1950 98),Z2756⟩,⟨⟨(R u1 Z414 1),Z4056,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1280,Z2096,(R (R Z3119 u123 123) u128 128)⟩,⟨Z626,Z1439,Z2258,Z3553⟩,⟨(R u80 Z818 80),Z1781,(R Z2460 u16 16),Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3931,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),(R Z2882 u55 55)⟩,⟨⟨(R Z509 u66 66),Z4104,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1323 82),(R u98 Z2145 98),Z3323⟩,⟨Z653,(R Z1498 u125 125),Z2294,Z3598⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),(R (R Z2615 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨Z300,Z3956,Z300,Z300⟩,(R u23 Z1189 23),Z2039,Z2946⟩,⟨⟨Z531,Z4128,Z531,Z531⟩,(R u95 Z1368 95),(R Z2195 u59 59),Z3399⟩,⟨(R u80 Z710 80),(R u127 (R u95 Z1595 95) 127),Z2333,Z3641⟩,⟨(R (R Z966 u81 81) u87 87),(R Z1874 u33 33),Z2664,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3842,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z973 18),Z1882,Z2678⟩,⟨⟨(R u23 Z314 23),Z3965,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1197,Z2044,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z545,Z4136,Z545,Z545⟩,(R u95 Z1378 95),Z2211,Z3445⟩,⟨Z735,(R (R Z1627 u16 16) u31 31),Z2357,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1025 23),(R u34 Z1916 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z353,Z4040,Z353,Z353⟩,Z1247,Z2067,Z3085⟩,⟨⟨Z574,(R (R Z4167 u62 62) u126 126),Z574,Z574⟩,Z1407,Z2240,Z3505⟩,⟨(R u80 Z807 80),Z1763,(R u63 Z2396 63),Z3721⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3914,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1077 18),Z1965,Z2783⟩,⟨⟨(R u1 Z424 1),(R (R Z4064 u62 62) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1287 u81 81),Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z633,Z1452,Z2266,Z3574⟩,⟨(R u80 Z823 80),(R Z1793 u97 97),Z2488,Z3763⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3938,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u23 Z1141 23),Z2016,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z516,Z4111,Z516,Z516⟩,(R u82 Z1334 82),(R u98 Z2157 98),Z3333⟩,⟨Z663,Z1508,Z2307,Z3614⟩,⟨(R u23 Z934 23),(R u98 Z1837 98),Z2636,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3854,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z985 18),Z1892,Z2682⟩,⟨⟨Z318,Z3971,Z318,Z318⟩,Z1208,Z2051,Z2965⟩,⟨⟨Z551,(R (R Z4140 u62 62) u126 126),Z551,Z551⟩,(R Z1391 u123 123),(R (R Z2221 u111 111) u123 123),Z3463⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z1631 u16 16) u31 31),Z2368,Z3682⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u23 Z1038 23),(R u98 Z1936 98),Z2745⟩,⟨⟨(R u80 Z384 80),Z4046,(R u80 Z384 80),(R u80 Z384 80)⟩,(R Z1256 u17 17),Z2080,(R Z3094 u59 59)⟩,⟨(R u80 Z603 80),Z1420,Z2250,Z3536⟩,⟨(R u80 Z811 80),(R Z1768 u33 33),(R u63 Z2402 63),Z3735⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3919,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),(R Z1983 u55 55),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),(R Z2116 u97 97),(R u63 Z3272 63)⟩,⟨Z639,(R (R Z1469 u31 31) u61 61),Z2271,Z3579⟩,⟨(R u80 Z828 80),(R u34 Z1800 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3774⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3945,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2025,Z2912⟩,⟨⟨Z520,Z4115,Z520,Z520⟩,Z1344,Z2166,Z3341⟩,⟨Z670,Z1527,(R Z2324 u111 111),Z3618⟩,⟨(R Z941 u17 17),Z1850,(R (R Z2646 u119 119) u123 123),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3863,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),(R Z1899 u97 97),(R Z2696 u114 114)⟩,⟨⟨Z333,Z3977,Z333,Z333⟩,Z1227,Z2055,(R (R Z2991 u50 50) u62 62)⟩,⟨⟨Z558,(R (R Z4157 u62 62) u126 126),Z558,Z558⟩,Z1398,Z2228,Z3488⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2379 u126 126),Z3688⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,Z1057,(R u98 Z1943 98),(R Z2751 u125 125)⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,Z1268,Z2091,Z3113⟩,⟨Z618,Z1433,Z2255,Z3542⟩,⟨(R u80 Z815 80),Z1778,(R Z2457 u16 16),Z3741⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3928,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1113 82),Z1997,Z2878⟩,⟨⟨(R u65 Z452 65),Z4077,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1306 18),(R u34 Z2125 34),Z3318⟩,⟨Z650,(R u95 Z1484 95),Z2281,Z3591⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3789⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3951,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u23 Z1186 23),Z2030,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z528,(R (R Z4123 u62 62) u126 126),Z528,Z528⟩,(R (R Z1364 u31 31) u59 59),Z2179,Z3380⟩,⟨(R u80 Z698 80),(R u127 (R u95 Z1586 95) 127),Z2329,Z3633⟩,⟨Z963,Z1867,Z2654,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1010 82),Z1905,Z2710⟩,⟨⟨(R Z347 u87 87),Z4034,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1236,Z2060,Z3007⟩,⟨⟨Z563,Z4162,Z563,Z563⟩,Z1402,Z2233,Z3495⟩,⟨(R u95 Z762 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2388 63),Z3706⟩⟩,⟨⟨⟨Z176,Z3908,Z176,Z176⟩,(R (R Z1070 u81 81) u87 87),Z1955,Z2757⟩,⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1282 u81 81),Z2100,(R (R Z3120 u123 123) u128 128)⟩,⟨Z628,Z1440,Z2259,Z3559⟩,⟨(R u80 Z819 80),Z1789,(R u80 Z2474 80),Z3758⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3934,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),(R (R Z2009 u111 111) u119 119),(R Z2883 u55 55)⟩,⟨⟨(R Z510 u66 66),Z4105,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),(R u98 Z2148 98),Z3324⟩,⟨Z654,Z1500,(R Z2297 u61 61),Z3602⟩,⟨Z917,(R u98 Z1827 98),(R (R Z2616 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨Z302,Z3957,Z302,Z302⟩,(R u23 Z1190 23),Z2040,Z2947⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,Z1369,(R Z2196 u59 59),Z3424⟩,⟨(R u80 Z713 80),(R u127 (R u95 Z1598 95) 127),Z2342,Z3642⟩,⟨(R (R Z969 u81 81) u87 87),(R Z1875 u33 33),Z2665,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3845,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),Z1886,Z2679⟩,⟨⟨Z315,Z3966,Z315,Z315⟩,Z1199,Z2045,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z546,Z4137,Z546,Z546⟩,(R u95 Z1379 95),(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨(R Z746 u16 16),(R Z1628 u31 31),Z2359,Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1027 23),(R u34 Z1917 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z363,Z4041,Z363,Z363⟩,Z1248,Z2074,Z3091⟩,⟨(R Z588 u16 16),Z1411,Z2241,Z3517⟩,⟨(R u80 Z808 80),Z1764,(R u63 Z2398 63),Z3722⟩⟩,⟨⟨⟨Z194,Z3916,Z194,Z194⟩,(R u18 Z1081 18),Z1971,Z2789⟩,⟨⟨(R u1 Z426 1),Z4067,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R Z2112 u97 97),(R u63 Z3269 63)⟩,⟨Z634,Z1453,Z2267,Z3575⟩,⟨(R u80 Z824 80),(R Z1794 u97 97),Z2499,Z3764⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3939 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2019,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z517,Z4112,Z517,Z517⟩,Z1337,(R u98 Z2160 98),Z3335⟩,⟨Z664,Z1512,Z2309,Z3615⟩,⟨(R u23 Z935 23),(R u98 Z1838 98),(R (R Z2641 u119 119) u123 123),Z3806⟩⟩⟩,⟨⟨⟨⟨Z88,Z3858,Z88,Z88⟩,(R u82 Z997 82),Z1893,Z2690⟩,⟨⟨(R u23 Z319 23),Z3972,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1223,Z2052,Z2968⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,Z1394,(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨(R Z750 u31 31),(R u95 Z1637 95),Z2370,Z3683⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u23 Z1039 23),(R u98 Z1937 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u80 Z387 80),Z4048,(R u80 Z387 80),(R u80 Z387 80)⟩,(R Z1259 u17 17),Z2083,(R Z3096 u59 59)⟩,⟨(R u80 Z608 80),Z1424,Z2252,Z3538⟩,⟨(R u80 Z812 80),(R Z1769 u33 33),Z2435,Z3737⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3923,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),(R Z1984 u55 55),Z2859⟩,⟨⟨(R u65 Z447 65),Z4073,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),Z2117,(R u63 Z3273 63)⟩,⟨Z643,(R (R Z1470 u31 31) u61 61),Z2273,Z3581⟩,⟨(R u18 Z890 18),(R u34 Z1801 34),Z2525,Z3784⟩⟩,⟨⟨⟨Z275,Z3946,Z275,Z275⟩,Z1182,Z2027,Z2922⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,Z1349,Z2170,Z3343⟩,⟨Z671,Z1538,(R (R Z2325 u111 111) u125 125),Z3619⟩,⟨Z951,Z1852,Z2647,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),(R Z1900 u97 97),(R Z2697 u114 114)⟩,⟨⟨Z335,Z3978,Z335,Z335⟩,Z1228,Z2056,Z2994⟩,⟨⟨Z559,Z4158,Z559,Z559⟩,Z1399,Z2229,Z3489⟩,⟨(R u80 Z755 80),(R u98 Z1735 98),(R Z2380 u126 126),Z3690⟩⟩,⟨⟨⟨Z146,Z3903,Z146,Z146⟩,Z1058,(R u98 Z1948 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,Z1271,Z2093,Z3117⟩,⟨Z621,Z1436,Z2256,Z3543⟩,⟨(R u80 Z816 80),Z1779,(R Z2458 u16 16),Z3745⟩⟩,⟨⟨⟨Z218,Z3929,Z218,Z218⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),(R Z2880 u55 55)⟩,⟨⟨Z471,(R (R Z4078 u62 62) u126 126),Z471,Z471⟩,Z1311,(R u34 Z2128 34),Z3319⟩,⟨Z651,(R u95 Z1485 95),Z2283,Z3595⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2594,Z3791⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3952,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u23 Z1187 23),Z2031,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,(R (R Z1366 u31 31) u59 59),(R Z2191 u59 59),Z3395⟩,⟨(R u80 Z699 80),(R u127 (R u95 Z1589 95) 127),Z2330,Z3635⟩,⟨(R (R Z964 u81 81) u87 87),Z1868,Z2655,Z3830⟩⟩⟩,⟨⟨⟨⟨Z113,Z3880,Z113,Z113⟩,(R u82 Z1011 82),(R u34 Z1906 34),Z2719⟩,⟨⟨(R Z350 u87 87),Z4035,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1239,Z2063,(R (R Z3016 u114 114) u126 126)⟩,⟨⟨Z564,Z4163,Z564,Z564⟩,Z1403,Z2235,Z3496⟩,⟨(R u80 Z804 80),Z1746,(R u63 Z2390 63),Z3716⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3909,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1071 u81 81) u87 87),Z1958,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R u1 Z420 1),Z4060,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1283 u81 81),Z2102,(R Z3121 u123 123)⟩,⟨Z630,Z1441,Z2261,Z3560⟩,⟨(R u80 Z820 80),Z1790,(R u80 Z2476 80),Z3760⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3935,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u23 Z1130 23),(R (R Z2010 u111 111) u119 119),(R Z2884 u55 55)⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,(R u82 Z1329 82),(R u98 Z2151 98),Z3325⟩,⟨Z657,Z1501,(R Z2299 u61 61),Z3603⟩,⟨(R u23 Z922 23),(R u98 Z1828 98),(R (R Z2619 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u23 Z308 23),Z3959,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u23 Z1191 23),Z2041,Z2948⟩,⟨⟨Z536,Z4131,Z536,Z536⟩,Z1370,Z2198,Z3434⟩,⟨Z716,(R u95 (R Z1600 u87 87) 95),Z2344,Z3644⟩,⟨Z970,(R Z1877 u33 33),(R Z2670 u50 50),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z982 18),Z1887,Z2680⟩,⟨⟨(R u23 Z316 23),Z3969,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1200,Z2046,(R Z2962 u123 123)⟩,⟨⟨Z547,Z4138,Z547,Z547⟩,Z1381,(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z1629 u16 16) u31 31),Z2362,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,(R u34 Z1922 34),Z2732⟩,⟨⟨(R Z377 u16 16),Z4044,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1251,Z2076,(R Z3092 u59 59)⟩,⟨(R Z590 u16 16),Z1412,Z2242,Z3521⟩,⟨(R u80 Z809 80),Z1765,(R u63 Z2399 63),Z3724⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z3917 u62 62) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1083 18),(R Z1979 u55 55),Z2795⟩,⟨⟨(R u65 Z441 65),Z4068,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),(R Z2114 u97 97),(R u63 Z3270 63)⟩,⟨Z637,Z1455,Z2268,Z3577⟩,⟨(R u80 Z826 80),(R Z1795 u97 97),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3765⟩⟩,⟨⟨⟨Z244,Z3940,Z244,Z244⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2020,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z518,(R (R Z4113 u62 62) u126 126),Z518,Z518⟩,Z1341,(R u98 Z2161 98),Z3337⟩,⟨Z665,(R Z1525 u62 62),Z2320,Z3616⟩,⟨(R u23 Z936 23),(R u98 Z1839 98),(R (R Z2642 u119 119) u123 123),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z998 82),Z1894,Z2691⟩,⟨⟨(R u23 Z320 23),Z3975,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1224,Z2053,Z2969⟩,⟨⟨Z556,Z4154,Z556,Z556⟩,Z1395,Z2223,Z3465⟩,⟨(R u80 Z751 80),(R u95 (R u80 Z1638 80) 95),(R Z2376 u126 126),Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1043,(R u98 Z1938 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u80 Z393 80),(R (R Z4049 u62 62) u126 126),(R u80 Z393 80),(R u80 Z393 80)⟩,(R Z1260 u17 17),(R Z2086 u33 33),Z3111⟩,⟨(R u80 Z610 80),Z1429,Z2253,Z3539⟩,⟨(R u80 Z813 80),(R Z1770 u33 33),Z2446,Z3738⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3924,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),Z1985,Z2871⟩,⟨⟨(R u65 Z449 65),Z4074,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R u34 Z2119 34),(R u63 Z3274 63)⟩,⟨Z646,(R (R Z1471 u31 31) u61 61),Z2275,Z3586⟩,⟨(R u18 Z891 18),(R u34 Z1802 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3786⟩⟩,⟨⟨⟨Z276,Z3949,Z276,Z276⟩,(R u23 Z1184 23),Z2028,Z2932⟩,⟨⟨Z524,Z4121,Z524,Z524⟩,Z1355,Z2172,Z3352⟩,⟨Z680,(R Z1548 u126 126),(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨Z952,Z1854,Z2652,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),(R Z1901 u97 97),(R Z2699 u114 114)⟩,⟨⟨Z341,Z3979,Z341,Z341⟩,(R Z1229 u87 87),Z2057,Z2995⟩,⟨⟨Z560,Z4160,Z560,Z560⟩,Z1400,Z2230,Z3491⟩,⟨(R u95 (R u80 Z756 80) 95),(R u98 Z1736 98),(R Z2381 u126 126),Z3696⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3906,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1059,(R u98 Z1949 98),Z2753⟩,⟨⟨(R u1 Z411 1),Z4055,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1277,Z2094,(R (R Z3118 u123 123) u128 128)⟩,⟨Z622,Z1438,Z2257,Z3545⟩,⟨(R u80 Z817 80),Z1780,(R Z2459 u16 16),Z3749⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3930,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),(R Z2006 u111 111),(R Z2881 u55 55)⟩,⟨⟨Z497,Z4103,Z497,Z497⟩,(R u82 Z1316 82),(R u34 Z2134 34),Z3321⟩,⟨Z652,(R u95 Z1487 95),Z2285,Z3596⟩,⟨(R u82 Z910 82),(R u34 Z1814 34),Z2604,Z3792⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3955,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u23 Z1188 23),Z2034,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z530,Z4127,Z530,Z530⟩,(R (R Z1367 u31 31) u59 59),(R Z2193 u59 59),Z3397⟩,⟨(R u80 Z701 80),(R u127 (R u95 Z1592 95) 127),Z2331,Z3639⟩,⟨(R (R Z965 u81 81) u87 87),Z1872,Z2656,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1012 82),(R u34 Z1910 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z351 u87 87),Z4038,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1242,Z2064,(R (R Z3017 u114 114) u126 126)⟩,⟨⟨Z565,(R (R Z4164 u62 62) u126 126),Z565,Z565⟩,Z1404,Z2236,Z3498⟩,⟨(R u80 Z805 80),Z1752,(R u63 Z2392 63),Z3718⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3912,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1072 u81 81) u87 87),Z1959,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1285 u81 81),Z2103,(R (R Z3122 u123 123) u128 128)⟩,⟨Z631,Z1446,Z2262,Z3564⟩,⟨(R u80 Z821 80),Z1791,(R u80 Z2479 80),Z3761⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3936,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u23 Z1132 23),Z2011,Z2897⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,(R u82 Z1331 82),(R u98 Z2152 98),Z3327⟩,⟨Z659,Z1502,(R Z2300 u61 61),Z3604⟩,⟨(R u23 Z924 23),(R u98 Z1829 98),(R (R Z2620 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨Z309,(R (R Z3960 u62 62) u126 126),Z309,Z309⟩,(R u23 Z1192 23),Z2042,Z2958⟩,⟨⟨Z541,(R (R Z4132 u62 62) u126 126),Z541,Z541⟩,(R u95 Z1372 95),Z2200,Z3437⟩,⟨Z722,Z1606,(R Z2354 u62 62),Z3649⟩,⟨(R u18 Z971 18),Z1880,(R Z2671 u50 50),Z3837⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
