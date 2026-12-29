import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2568496 : Store4 := (node (node (node (node (node (lf 90119) (lf 15906250925) (lf 118761685926086) (lf 3375457)) (node (lf 95667109314694) (lf 12282388631) (lf 958565) (lf 100066027552796)) (node (lf 32437673615379) (lf 581699) (lf 7852679219) (lf 131953073193006)) (node (lf 1466531) (lf 7315628109) (lf 3178789) (lf 14362312790))) (node (node (lf 9597689991) (lf 62126769446959) (lf 14564384921) (lf 3457387)) (node (lf 12013707411) (lf 1581209) (lf 127008828350631) (lf 12885426206)) (node (lf 981886983818403978) (lf 1630279) (lf 16443662517) (lf 105565599039546)) (node (lf 56628003266567) (lf 1504245711217672206) (lf 3506479) (lf 1876092))) (node (node (lf 900812294652502150) (lf 32439284441139) (lf 120410617757850) (lf 3309943)) (node (lf 1237015) (lf 103366643761306) (lf 1630361895557480490) (lf 12482723875)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 1711436585662906428) (lf 12885729344)) (node (lf 11342766217) (lf 133605092925651) (lf 3178821) (lf 11342766217))) (node (node (lf 13624500363) (lf 7852171315) (lf 6241853521) (lf 95667712540696)) (node (lf 118209782145171) (lf 106115557187765) (lf 1974503) (lf 16107462768)) (node (lf 2214846489) (lf 58829979607051) (lf 3162391) (lf 14362001486)) (node (lf 129205167038635) (lf 14832804051) (lf 3539279) (lf 129205167038635)))) (node (node (node (lf 1138823) (lf 1433647) (lf 118211594469526) (lf 3514795)) (node (lf 936845489046913160) (lf 12282405017) (lf 2007269) (lf 10469621788)) (node (lf 50031738740763) (lf 598083) (lf 134706483716275) (lf 105565330604086)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 3309861) (lf 128657491050586))) (node (node (lf 10134610055) (lf 11879702701) (lf 1794139) (lf 3285391)) (node (lf 14161207443) (lf 33539064422427) (lf 13282128667113555558440) (lf 14630469662)) (node (lf 51131384569877) (lf 47834057990151) (lf 942135) (lf 119859250413626)) (node (lf 100617059360903) (lf 7583965263) (lf 3359035) (lf 15436054630))) (node (node (lf 2885804043) (lf 133602945179827) (lf 8389369947) (lf 3219847)) (node (lf 47830836387863) (lf 35738222026805) (lf 1941613) (lf 1335363)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 3195139) (lf 131954281152576)) (node (lf 1384585) (lf 120410953375891) (lf 3293509) (lf 1384585))) (node (node (lf 11610988683) (lf 1482931) (lf 193519952724000) (lf 10201096216)) (node (lf 1253401) (lf 103916399599773) (lf 1892527) (lf 1335420)) (node (lf 4362346525) (lf 129207314784459) (lf 3424537) (lf 15435874382)) (node (lf 8633859947400709554314) (lf 16443482325) (lf 3293523) (lf 8633859947400709554314)))) (node (node (node (lf 1335435) (lf 1360113478899384334) (lf 5973401625) (lf 3309923)) (node (lf 1204243) (lf 12282306713) (lf 7047274535) (lf 131951865233436)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 134156727894194) (lf 119858981978166)) (node (lf 1482925) (lf 15906611405) (lf 3326247) (lf 15435874405))) (node (node (lf 13355901063) (lf 12953460909) (lf 1558296054712582170) (lf 3482023)) (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 16175145161) (lf 15704342558)) (node (lf 103914654638235) (lf 118210990497927) (lf 1684408939645157430) (lf 128655343566906)) (node (lf 8486322024707362447522) (lf 16174948557) (lf 3277117) (lf 133057014022256))) (node (node (lf 10403029131) (lf 133603213631667) (lf 8389369933) (lf 3473789)) (node (lf 47830836371463) (lf 68723570860077) (lf 110016382146554406048989228) (lf 14362632278)) (node (lf 1288047087694594062) (lf 15638077641) (lf 3326211) (lf 14362001475)) (node (lf 58827026571307) (lf 981902380739747986) (lf 3162443) (lf 58827026571307))) (node (node (lf 1171471) (lf 1548469) (lf 133606435250403) (lf 15369175064)) (node (lf 84122774184073) (lf 864795044384964764) (lf 1657386792527921200) (lf 11677491246)) (node (lf 12953329817) (lf 119860459298954) (lf 3391773) (lf 1015886)) (node (lf 4094042157) (lf 5973401683) (lf 3211609) (lf 4094042157)))) (node (node (node (lf 1543626759) (lf 35737416622125) (lf 14564384981) (lf 3309929)) (node (lf 3422773267) (lf 1581237) (lf 128108608643271) (lf 1335326)) (node (lf 120409073868939) (lf 1745101) (lf 68727329415253) (lf 128655075131446)) (node (lf 1368103) (lf 44535523139599) (lf 3326251) (lf 16108003440))) (node (node (lf 1188989886728839174) (lf 16174686377) (lf 120960977617098) (lf 3309941)) (node (lf 99516339658901) (lf 102816351084699) (lf 59930564976683) (lf 11677319203)) (node (lf 103914654638221) (lf 5436416071) (lf 1908953) (lf 12885450816)) (node (lf 3288670247) (lf 63228026200147) (lf 3473729) (lf 3288670247))) (node (node (lf 11476787339) (lf 8929043885775664726162) (lf 121510666338508) (lf 85772107743256)) (node (lf 118207768879251) (lf 68723839311901) (lf 132507057627309) (lf 15435874339)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 3547567) (lf 15704342595)) (node (lf 90068884532266470469812234) (lf 6241853525) (lf 3359055) (lf 90068884532266470469812234))) (node (node (lf 43432789794823) (lf 3691405351) (lf 1876069) (lf 133051108442136)) (node (lf 17044376608779) (lf 175926223011872) (lf 1085497268139327664) (lf 11677769774)) (node (lf 417827) (lf 6241755211) (lf 3440927) (lf 126458199326806)) (node (lf 11879686315) (lf 5839151127) (lf 3473755) (lf 11879686315))))) (node (node (node (node (lf 155655) (lf 12684992653) (lf 118761685926038) (lf 3408225)) (node (lf 14026907785) (lf 12282290327) (lf 1876195) (lf 102265050841116)) (node (lf 50029859659795) (lf 614467) (lf 64329148424243) (lf 133052584837166)) (node (lf 1859747) (lf 7315496973) (lf 3195173) (lf 14630559834))) (node (node (lf 10134560903) (lf 62126769446957) (lf 14564368537) (lf 3506539)) (node (lf 14161191059) (lf 1384601) (lf 1044962122311188646) (lf 548894)) (node (lf 981886983751221386) (lf 47834058006599) (lf 1103514964915290292) (lf 12482797626)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 3522863) (lf 128658296356966))) (node (node (lf 1138699) (lf 63225878470707) (lf 1810525) (lf 3342711)) (node (lf 17044108140563) (lf 846779546229620890) (lf 15906726115) (lf 12483584058)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 1711436585126035516) (lf 15369502784)) (node (lf 1450153) (lf 118211795902611) (lf 3195205) (lf 1450153))) (node (node (lf 7453250302387237781643) (lf 4094074901) (lf 193520221225040) (lf 100065759117336)) (node (lf 118209782145159) (lf 106115557187757) (lf 1974447) (lf 16241279011)) (node (lf 4362346527) (lf 99739700883462732043010058) (lf 3211543) (lf 14630469710)) (node (lf 129204227498123) (lf 16443416787) (lf 3211601) (lf 129204227498123)))) (node (node (node (lf 1204359) (lf 26941189349391) (lf 1777753) (lf 3539297)) (node (lf 936845490254889100) (lf 1499317) (lf 1892455) (lf 117658213859356)) (node (lf 85232590957988797898440714) (lf 630851) (lf 134706483585203) (lf 12214362166)) (node (lf 1417379) (lf 13758980237) (lf 3326245) (lf 131956025983066))) (node (node (lf 11208351879) (lf 106114751783081) (lf 51133398278171) (lf 3375473)) (node (lf 12013756563) (lf 1414163272303001642) (lf 16175145191) (lf 827422)) (node (lf 85837127663781805736280084) (lf 56630151012359) (lf 843863) (lf 12483076154)) (node (lf 127005875364007) (lf 7583965261) (lf 3391803) (lf 131957099724906))) (node (node (lf 5033287691) (lf 102816485367955) (lf 6241869853) (lf 3375485)) (node (lf 47832447000599) (lf 35738222026781) (lf 68727060930667) (lf 639011)) (node (lf 18144022454287) (lf 15638012103) (lf 3227907) (lf 133053792796736)) (node (lf 1908905) (lf 133605092909203) (lf 3342661) (lf 1908905))) (node (node (lf 95118293049483) (lf 12685058227) (lf 1585317652275527712) (lf 10201186328)) (node (lf 10330573015638421454868) (lf 106115557138589) (lf 131957100691630) (lf 100067235512366)) (node (lf 4362346521) (lf 120410282221707) (lf 3522841) (lf 15704342606)) (node (lf 1417261) (lf 14832803989) (lf 3359063) (lf 1417261)))) (node (node (node (lf 1335443) (lf 1360112928808026126) (lf 5973385241) (lf 3342691)) (node (lf 1543675923) (lf 1499305) (lf 6913024071) (lf 133051376877596)) (node (lf 120407060603019) (lf 1679561) (lf 134156727763122) (lf 12214640694)) (node (lf 1876141) (lf 14832738445) (lf 3195179) (lf 15436914790))) (node (node (lf 13356032135) (lf 132504104607917) (lf 1558295504352788506) (lf 3506545)) (node (lf 29139004497941) (lf 103916399648939) (lf 16175145129) (lf 16107044894)) (node (lf 121506840682651) (lf 127008023044231) (lf 16443580633) (lf 131953878499386)) (node (lf 8486285992611741450374) (lf 16174948553) (lf 3350935) (lf 16107143280))) (node (node (lf 11476770955) (lf 133602945163411) (lf 8389369885) (lf 3506557)) (node (lf 47832447049751) (lf 68723570860061) (lf 132507057873101) (lf 14630469667)) (node (lf 1288047087694561294) (lf 15638143177) (lf 3350935) (lf 14630469699)) (node (lf 58827831894059) (lf 1089990970819895442) (lf 3195211) (lf 58827831894059))) (node (node (lf 25840603750411) (lf 2007221) (lf 1053968771944571042) (lf 126454038577176)) (node (lf 14563942553) (lf 1581121) (lf 1657386792527724592) (lf 11677581358)) (node (lf 105563922071704) (lf 128656552321162) (lf 3490077) (lf 119861129461846)) (node (lf 7315267629) (lf 5973401671) (lf 3277145) (lf 7315267629)))) (node (node (node (lf 4764852231) (lf 62125695688749) (lf 119311441764505) (lf 3342697)) (node (lf 5570256915) (lf 1482905) (lf 128108608413863) (lf 11677319198)) (node (lf 837755303000948874) (lf 1876173) (lf 68727329415221) (lf 131953610063926)) (node (lf 30239724216359) (lf 1504246261309063238) (lf 3359023) (lf 16241279077))) (node (node (lf 10268778631) (lf 16174817457) (lf 990912328639266970) (lf 3342709)) (node (lf 117108525703317) (lf 846779546229620890) (lf 1630362445917470794) (lf 11678277678)) (node (lf 121508719763613) (lf 5973286983) (lf 16376463576) (lf 12885540928)) (node (lf 7046766631) (lf 63228026183699) (lf 3506497) (lf 7046766631))) (node (node (lf 13624270987) (lf 8929061900174174208146) (lf 121510666338460) (lf 10200793112)) (node (lf 100615582834823) (lf 68723570810909) (lf 1080994218402152620) (lf 15436374118)) (node (lf 35736342749213) (lf 1663051) (lf 3383707) (lf 16107044931)) (node (lf 102816082665643) (lf 7852466261) (lf 3408207) (lf 102816082665643))) (node (node (lf 43433863667727) (lf 3691405335) (lf 827491) (lf 10201563160)) (node (lf 32437673631771) (lf 1441187618913386528) (lf 1990771) (lf 15369355310)) (node (lf 811043) (lf 6241787981) (lf 3473695) (lf 128657222615126)) (node (lf 12684992683) (lf 5839052823) (lf 3490139) (lf 12684992683))))) (node (node (node (node (lf 548871) (lf 15906349229) (lf 972895731106496662) (lf 3473761)) (node (lf 792721504878035080) (lf 100617260679318) (lf 1908965) (lf 105563585773596)) (node (lf 32437673615371) (lf 680003) (lf 7718330451) (lf 11677958190)) (node (lf 368681) (lf 14027432139) (lf 3227941) (lf 15369715802))) (node (node (lf 11208302727) (lf 62126769446953) (lf 14564270233) (lf 3539307)) (node (lf 10403111059) (lf 864791196094234776) (lf 1908841) (lf 639006)) (node (lf 1286173) (lf 56630151028807) (lf 942183) (lf 12482887738)) (node (lf 100617059377319) (lf 5436465229) (lf 3162419) (lf 131956831289446))) (node (node (lf 1006739467) (lf 92487031301390908245950482) (lf 6241869909) (lf 3449251)) (node (lf 17044108140551) (lf 102816283967642) (lf 15772442795) (lf 12885426211)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 3162371) (lf 126456722931776)) (node (lf 11879653513) (lf 133605361361107) (lf 3227973) (lf 11879653513))) (node (node (lf 1207006484530044938) (lf 7852236853) (lf 193520221224992) (lf 102264782405656)) (node (lf 819738705199775878) (lf 106115557187741) (lf 1925351) (lf 16241680498)) (node (lf 35736342732825) (lf 99740291179273090748661770) (lf 3277079) (lf 827470)) (node (lf 102816082649227) (lf 14832836821) (lf 3162451) (lf 102816082649227)))) (node (node (node (lf 1335431) (lf 1360113478899417126) (lf 5973401685) (lf 3162467)) (node (lf 936845490254889096) (lf 12953510057) (lf 7047274595) (lf 119857237147676)) (node (lf 102814874558611) (lf 696387) (lf 133605898215603) (lf 12214452278)) (node (lf 1417385) (lf 14832771277) (lf 3162407) (lf 133055537627226))) (node (node (lf 13355835527) (lf 11879702697) (lf 1558296054712647754) (lf 3408241)) (node (lf 14161240211) (lf 1414163272303001626) (lf 15638257865) (lf 1875998)) (node (lf 85837127663781805736280076) (lf 98531217821732469624815622) (lf 843831) (lf 15369453626)) (node (lf 127005875298439) (lf 7583965257) (lf 3506491) (lf 133056611369066))) (node (node (lf 2885902347) (lf 133603213615283) (lf 68725718605853) (lf 3391869)) (node (lf 47830836371475) (lf 68723839311931) (lf 68726792478797) (lf 1335374)) (node (lf 17044242358287) (lf 13490512009) (lf 3260675) (lf 12885917760)) (node (lf 15637749897) (lf 133605361344659) (lf 3211591) (lf 15637749897))) (node (node (lf 11611119757) (lf 12148170901) (lf 1859683) (lf 117657945423896)) (node (lf 10330573015638421454856) (lf 106115557073053) (lf 1974385) (lf 102266258800686)) (node (lf 10805813401) (lf 129207314768011) (lf 3293467) (lf 16107044942)) (node (lf 4094009387) (lf 9003002018649834406036) (lf 3539287) (lf 4094009387)))) (node (node (node (lf 89070240874630) (lf 792729753094504590) (lf 5973286937) (lf 3178857)) (node (lf 1812127763) (lf 1499289) (lf 6912794663) (lf 10469998620)) (node (lf 120409073885339) (lf 1745097) (lf 133605831098546) (lf 15369420854)) (node (lf 1876149) (lf 15906480269) (lf 3244331) (lf 15705350250))) (node (node (lf 7305658333200028598407) (lf 16174686381) (lf 121510733439179) (lf 3539313)) (node (lf 86321931657363) (lf 103916399648923) (lf 8855486620552901755048) (lf 16241279006)) (node (lf 103914386186381) (lf 126457260597382) (lf 2007273) (lf 133053390143546)) (node (lf 8486322021408760414342) (lf 131955422757064) (lf 3375425) (lf 16241361010))) (node (node (lf 13624254603) (lf 133603213598867) (lf 121510733455517) (lf 3539325)) (node (lf 84023517546404981246148614) (lf 68723839311925) (lf 132507057873069) (lf 14631067738)) (node (lf 1288046537603203086) (lf 14564270217) (lf 3482023) (lf 1876035)) (node (lf 58827026554891) (lf 5973385299) (lf 3244363) (lf 58827026554891))) (node (node (lf 43432789794827) (lf 16443220149) (lf 1089997568963535010) (lf 128653061865496)) (node (lf 7969714099905612644488) (lf 35738221944865) (lf 1657386792259289136) (lf 117659421818926)) (node (lf 319523) (lf 1679437) (lf 3359007) (lf 14362124374)) (node (lf 7315365933) (lf 5973401623) (lf 3359067) (lf 7315365933)))) (node (node (node (lf 2617434119) (lf 35737416622121) (lf 14564384969) (lf 3359083)) (node (lf 5570453523) (lf 12953395353) (lf 15504007367) (lf 12214255646)) (node (lf 981870491076804746) (lf 1876181) (lf 13724904574675183108148) (lf 133053121708086)) (node (lf 56628003282983) (lf 1504246261309063182) (lf 3408175) (lf 16242221170))) (node (node (lf 11342651529) (lf 8855301943827497320616) (lf 120960977617050) (lf 3211639)) (node (lf 954862087250813074) (lf 103366643826858) (lf 1630362445917470762) (lf 12214255651)) (node (lf 121508719730829) (lf 7047028807) (lf 1711436585663037532) (lf 117660629778496)) (node (lf 7046832169) (lf 102158438002440724053245970) (lf 3522881) (lf 7046832169))) (node (node (lf 11476885643) (lf 1482805) (lf 121510666272924) (lf 10200834072)) (node (lf 118207768879239) (lf 68723570745373) (lf 1080994217999302828) (lf 15704809578)) (node (lf 2214846493) (lf 58829979639883) (lf 3178761) (lf 16241279043)) (node (lf 96218878664843) (lf 7852433429) (lf 3457359) (lf 96218878664843))) (node (node (lf 11745222795) (lf 3691307031) (lf 860261) (lf 10469228572)) (node (lf 50029859676187) (lf 175926222913568) (lf 7852679267) (lf 126455514972206)) (node (lf 1368227) (lf 7315529805) (lf 3490079) (lf 131955757547606)) (node (lf 15906218155) (lf 12617969311018801217558) (lf 3539291) (lf 15906218155))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 118761685827734) (lf 3490145)) (node (lf 936836692953890952) (lf 12953510069) (lf 1941733) (lf 10469531676)) (node (lf 50029859659787) (lf 811075) (lf 134706483716307) (lf 102266795671606)) (node (lf 434221) (lf 14832738507) (lf 3260709) (lf 126458467762266))) (node (node (lf 13355786375) (lf 106114751783085) (lf 977398781112287384) (lf 3309933)) (node (lf 12013723795) (lf 1531963) (lf 62129454243913) (lf 14362001438)) (node (lf 51131384569883) (lf 56630687948871) (lf 942167) (lf 117660227125306)) (node (lf 100616656707719) (lf 5436465225) (lf 3326259) (lf 133056342933606))) (node (node (lf 1812062219) (lf 102816619602099) (lf 6241869901) (lf 3187075)) (node (lf 30238650343447) (lf 1548349) (lf 1062978719843958954) (lf 12886237248)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 3187075) (lf 128655746220096)) (node (lf 15637815465) (lf 133605361377491) (lf 3260741) (lf 15637815465))) (node (node (lf 10537246859) (lf 7852171285) (lf 193520221159456) (lf 105563317338136)) (node (lf 963853893275631750) (lf 103916399665309) (lf 1925295) (lf 1015843)) (node (lf 2214830105) (lf 99740291233316286277107722) (lf 3375385) (lf 1876046)) (node (lf 129205167022219) (lf 16443449557) (lf 3277139) (lf 129205167022219)))) (node (node (node (lf 1204363) (lf 1360113478899417102) (lf 5973401673) (lf 3195235)) (node (lf 936845490254872712) (lf 1581239) (lf 7047274567) (lf 126454307012636)) (node (lf 120407060603027) (lf 696393) (lf 134156727894226) (lf 117659958689846)) (node (lf 1876137) (lf 15906513101) (lf 3211559) (lf 14630748250))) (node (node (lf 11208417415) (lf 12953460911) (lf 1558296054712647706) (lf 3457393)) (node (lf 14161436819) (lf 1414163272302936090) (lf 15638257833) (lf 15435874334)) (node (lf 85837127663781805736230924) (lf 127008023060679) (lf 712759) (lf 126456320278586)) (node (lf 6715398561535624495238) (lf 12396716465226540220488) (lf 3522875) (lf 15704490090))) (node (node (lf 5033385995) (lf 102816619585683) (lf 8389369941) (lf 3416479)) (node (lf 30238650327047) (lf 68723570860085) (lf 68727060930637) (lf 14362001443)) (node (lf 1288047087694594070) (lf 14564335817) (lf 3293443) (lf 639043)) (node (lf 1400875) (lf 1089990970954121427) (lf 3342663) (lf 1400875))) (node (node (lf 13758603405) (lf 16443154611) (lf 106994141352965631956762658) (lf 119856968712216)) (node (lf 10330573015638421438472) (lf 864795044787683500) (lf 1657386792527921232) (lf 105564793733166)) (node (lf 12953329821) (lf 128657491853515) (lf 3375389) (lf 16241279054)) (node (lf 7315234859) (lf 1761367) (lf 3178841) (lf 7315234859)))) (node (node (node (lf 1105927) (lf 1450033) (lf 12691760790363645214744) (lf 3211625)) (node (lf 3422740499) (lf 12953493657) (lf 15638257891) (lf 286750)) (node (lf 120409073868947) (lf 1876169) (lf 2007157) (lf 126456051843126)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 3309867) (lf 16107044965))) (node (node (lf 40134926082057) (lf 12953460905) (lf 120410684874907) (lf 3277173)) (node (lf 117108257235091) (lf 103916399583387) (lf 1925227) (lf 1015838)) (node (lf 121508719730843) (lf 1646665) (lf 2007257) (lf 12483264570)) (node (lf 1384489) (lf 1728595) (lf 3408193) (lf 1384489))) (node (node (lf 10403045515) (lf 6863008549520194945170) (lf 121510733389981) (lf 3383707)) (node (lf 100615582834835) (lf 68723839311917) (lf 130307900154029) (lf 1335397)) (node (lf 1318945) (lf 15638012041) (lf 3514795) (lf 15435874371)) (node (lf 90067113590792198824411146) (lf 7852433491) (lf 3342667) (lf 90067113590792198824411146))) (node (node (lf 25840603750407) (lf 1499191) (lf 1089999767986790562) (lf 131951596797976)) (node (lf 1269787) (lf 175926223011888) (lf 16175177961) (lf 119858445107246)) (node (lf 352291) (lf 5436448843) (lf 3408159) (lf 15369683030)) (node (lf 7315234829) (lf 5839151175) (lf 3391835) (lf 7315234829)))) (node (node (node (lf 4764917767) (lf 62125695688745) (lf 119311441666201) (lf 3391851)) (node (lf 10403094675) (lf 1581225) (lf 15504007335) (lf 12482723870)) (node (lf 981886983818403986) (lf 125358554317000) (lf 16443662549) (lf 12214829110)) (node (lf 30239724199943) (lf 1504246261309030414) (lf 3457327) (lf 1015909))) (node (node (lf 13490135177) (lf 1466419) (lf 120960977551514) (lf 3252619)) (node (lf 954862087519248530) (lf 103366643826842) (lf 1630362445917274154) (lf 12215148598)) (node (lf 6936696433977169445004) (lf 4899528713) (lf 1711436585663037500) (lf 119859653066816)) (node (lf 1384615) (lf 120410953392339) (lf 3547567) (lf 1384615))) (node (node (lf 13624369291) (lf 4094074931) (lf 121510263619740) (lf 10939990040)) (node (lf 118209782161559) (lf 95509714816837451367415836) (lf 1974507) (lf 16107044899)) (node (lf 35736342749209) (lf 58829174300683) (lf 3326221) (lf 1015875)) (node (lf 102815948431499) (lf 14564368595) (lf 3490127) (lf 102815948431499))) (node (node (lf 11745222791) (lf 12282388647) (lf 893029) (lf 95667980976156)) (node (lf 50031738724379) (lf 106115489988768) (lf 7852679251) (lf 128654538260526)) (node (lf 1400995) (lf 5436448781) (lf 3522847) (lf 133055269191766)) (node (lf 12685025453) (lf 119311441748167) (lf 3318163) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7a3dbc3a90735 0x195c2ba47b9869e 0x53c3ddc5b50aeb 0x1efe32b85b48f7b) (w 0x16f23e0c109029d 0x155c2dd45bd8ab2 0xafa3e1c57d05fa 0x107c18f47c581ee)) (q (w 0x1f2632b859a8f8f 0x18023e5c16308d1 0x1f3e0a987cd8aea 0x166a2d4c6570b51) (w 0xe143dc47d18f7e 0x1f5632b862a8fa7 0x15fa3ebc397063d 0x73c16047d98ab2))) (q (q (w 0x1f763e4862a8fb7 0x15ea3efc22105f9 0x1a423f0c59f0c62 0x66414247e38596) (w 0x1f9e08481508fcb 0x74c10747e982c6 0x60412a80148fd7 0x160432385a48fdb)) (q (w 0x1f122d2c189048a 0xbe40a887ef858e 0x156c2aa85b50af6 0x54a3f8c59b0b3e) (w 0x95a3f9c161018e 0x16a42da47f584d2 0xb3417c82ab0fef 0x1eec0a947f982c6)))) (q (q (q (w 0x193c30147fb85f6 0x1ffe23387fd8c9a 0x192a400c6d10029 0x182430348038ab6) (w 0x119c403c5bb100b 0x177631885dc9013 0x16842efc6090bbd 0x119a406c39f1017)) (q (w 0x193c2db480f8f9a 0x44c00a48118c9a 0x195c2fa4813821e 0x16b240bc601102b) (w 0x193c2d548198aae 0x17ea40dc5770b57 0x204c39448199032 0x1b5400a48138d86))) (q (q (w 0x45408681110dab 0x205432548139026 0x207e3748014903b 0x52363c6c70029) (w 0x106c3e346c38d86 0x20861e384008f8f 0x8442cfc5550b3d 0x166c10848238b72)) (q (w 0x3c08f459b8ab6 0x8fc156411f8242 0x17ae32b85ea8243 0x209639e852f0e11) (w 0x209e34e852f0d4d 0x168a35fc6bf0029 0x89c17f45a38ab2 0x20ae297871e9053))))) (q (q (q (q (w 0x1802416c1ab0509 0x193c32645eb8bd6 0x155e2ab857c905f 0x15f63bb86d1032d) (w 0x65a368c5c10621 0x162a374c7a10dd2 0x14422a9c1890aa6 0x1e86241858b8912)) (q (w 0x20c615f805d0579 0x100a419c7c90c01 0x60414248358792 0x200c2ec483782fa) (w 0x20e641182fa9007 0x180441dc6570bb1 0x17da41fc39f107b 0x17742bd48418c9e))) (q (q (w 0xbfa422c39f1087 0x21140a942338466 0xb341658694908b 0x19fc16c8704908f) (w 0x212e3e181529093 0x52426c6bb0029 0x1b3400a4837906e 0x2fe13680be8d9b)) (q (w 0x9b624184890a1d 0x213e10887e102a5 0x214620d83c30805 0x1dfa429c17d0365) (w 0x1a3a42ac52b0a4a 0x215e39786af01f6 0x187242cc5550c5d 0x74c157461d8cae)))) (q (q (q (w 0x164042465785a6 0x6fc0d8485b80a6 0x217640882f88363 0x217e1348271057d) (w 0x218617c87f70559 0x1604431c6470a89 0x754432c189000e 0x74c10941d183a2)) (q (w 0x83c3e882fa90cf 0x151c2a2800690d3 0x151e417862c8a8b 0x16ba435c7f7055d) (w 0x120c23a45598ab2 0x16a432544758306 0x17663ea85d88b5f 0x155631785550b71))) (q (q (w 0x1882317c1170879 0x74c25f47d58c62 0x187e327861e90db 0x17923eec7dd041d) (w 0x17422f2c5c10c8e 0xc441b185c10c8e 0x21be26585428ba3 0x13ca438c3c70881)) (q (w 0xb4c34248738996 0xbc019840890eb 0x21e61f2831e90ef 0x21ee29d82730a45) (w 0x21f625285170a75 0x12d243fc2690549 0x214a440c53b0396 0x22161428883837e)))))) (q (q (q (q (q (w 0xbfa32fc65f0029 0x192c2a1488784e2 0x218c2e0455b8ab6 0x11ca431c311000e) (w 0x21ea444c4e909ce 0xa12445c53b0912 0x944162488d84a2 0x22462728778911f)) (q (w 0x1172239c48308e5 0x18ca22dc45b0632 0xf1c201445d8c12 0x224e1f4850e8c67) (w 0x14ea44ac3c5087a 0xd2420141cb8396 0xe4c04448978812 0x38c00a4899871a))) (q (q (w 0x1f34232489b81c2 0xe1c21e489d829e 0x3240a7489f8882 0x228e12885149143) (w 0x143a452c64f0aed 0x206c15748a788e2 0x10e402f83729153 0xb6417c48ab887a)) (q (w 0x10b42ad85f4915b 0x22be26584ba8ab7 0x22c6013834d0081 0xfd423248b38392) (w 0x17de45285f6916b 0x229608484310f82 0x22de1ae80fd0861 0x188631086310bf1)))) (q (q (q (w 0x18c61ae84c1085a 0x54445cc7cd08d1 0x22f607d814e9177 0x23c04580210081) (w 0x22fe22484308043 0x10bc460c81708c9 0x117622e86069187 0x13ba462c2510a21)) (q (w 0x1bda253c4a7075a 0x20f41cd48c7878e 0x65a465c4691193 0x72c440826909aa) (w 0x233645c814e89ab 0x147c20c84d50a25 0x233e1d484ee89ab 0x1baa468c1610d35))) (q (q (w 0x229c26a48d38a5a 0x79c44744d58a3e 0x1aec37d84d4914f 0x235629586f489ab) (w 0x1bf226ac6fd09aa 0x58433048d791aa 0x236e301846491b3 0x143a202c3350809)) (q (w 0x172c18848dd8a3e 0x135423888dc8b97 0xbe4408854289ab 0xe6a46fc2cd02d6) (w 0xcd420048e18746 0x23963e6814e91c7 0x239e30585bd1159 0x23a620080310805))))) (q (q (q (q (w 0x1192475c2cd0ddd 0x117423148e791ce 0x19342a148ed89de 0xaf437648ef8c9e) (w 0x1edc2ec84ee91e3 0x238a47ac3a911e7 0x234c37e48e391d2 0x58408488cc91ef)) (q (w 0x108406086610d36 0x1bb420084090816 0x23ee1d484f291f3 0x1aec47ec293032d) (w 0x135c47b82490df6 0x23fe37d84d5063e 0x14840cb81c9011d 0x119c2798157042e))) (q (q (w 0x180c31686f30752 0x145c29e864d0c9e 0x1aec22488ff0a26 0xe5426b838f0992) (w 0xc7c38284d30e02 0x1bda1c7c6fb09aa 0xe441c4838f0872 0x139437d84d5063e)) (q (w 0xe5612488fc871f 0xe54288852111f9 0xe5637d86bb0986 0x10bc261c81708cd) (w 0x23c2269c10902c6 0x198226ac2c7059a 0xe5447b462d852a 0xf0446a439589ae)))) (q (q (q (w 0xe3c37d8395063e 0x191c2e0438f8dfa 0x14421cac3110c1a 0xe3a2e0c5210492) (w 0x55c047438f89ca 0x17162e283108c9b 0x23c627785470a79 0x1bba47bc4ab0a75)) (q (w 0x1bb416688ff851e 0x1504469890184a2 0x1bf430386090ca6 0x1c1422485170a2a) (w 0x238c20584630a1e 0x112438086f30752 0x42434d49038e0a 0x2344466869a920b))) (q (q (w 0x102445380c101ee 0x1aec19a801511f2 0x238c21086610816 0x234637e852d0dd6) (w 0x18242dd890105f1 0x102c22484630c0e 0x238c210866102d6 0xa1414786ef0e0a)) (q (w 0x1bac468887701c6 0x1bcc1d486fd0a5a 0x42437648d18e02 0x1a6c1628161119a) (w 0x102406080a7014a 0x1984468800b066a 0x238c1d4840b0842 0x240c38084c50de6))))))) (q (q (q (q (q (q (w 0x236646c869a91a3 0x23e635d801501b2 0x1bac14788ad0ddd 0x19840b386fd0a5a) (w 0x18242dd88e30842 0xea420584630c0e 0x19fc38286f311c6 0xda421c844308ae)) (q (w 0x1bec18f88d10dee 0x42415846078e02 0x18b60b0862c91a3 0x57434d490188ce) (w 0x181e30388d69207 0x241e29082490a25 0xc42484c1090861 0x15fc0a945c98b92))) (q (q (w 0x181a2bfc5bf0182 0x1794188460789be 0x20fe41f84688bcb 0x17ea485c41911c5) (w 0x242c46b45fb8c12 0x46422046078c0e 0xbe43df85f491af 0xfb605d83ec8beb)) (q (w 0x1eda3dfc2e5057d 0x1394303490d864e 0xa140df81b28c0f 0x6ce20382850066) (w 0x6cc44d81e311f9 0x1aec29686eb0a42 0x1f920d9c6fd0df6 0x17c1b841e38182)))) (q (q (q (w 0x28605080be8d77 0x96a05fc18308e5 0x5f40d7425b8302 0x11ce2448522835f) (w 0x96223bc18308ed 0x5fc0f442598302 0x6d60be81b483d3 0x12d212bc18104ad)) (q (w 0x121c26e44b5890a 0x121e24384da89bb 0x6c226dc1810fe9 0x60c44441b182fa) (w 0xcb6180832c8a47 0xd921b3c30306cd 0xc0c1b143658606 0x7660bb81d886c7))) (q (q (w 0x1472254c47d0951 0x5e4122451d8902 0x134623f84d0848b 0x75a1dec3050779) (w 0x5d40d141d782ee 0x5ee0bd846e8347 0x1692237c0d910a1 0x5dc0e845a582f2)) (q (w 0x153e2a7800683a3 0x1a2a8c551000d 0x152c00345498a92 0x1e2a680068a97) (w 0x6222a6c5810311 0x16140c445818b06 0x16162c381888b07 0xc420c4c5890311))))) (q (q (q (q (w 0x171c18845878b86 0x162631e85308623 0x14c22e1c6410a61 0x193c2b845318c86) (w 0x15a632285688ae3 0x15aa2b9c6090ae5 0x191c306456b8b7e 0x158632385608b7f)) (q (w 0x183a2c6c6470b19 0x19242c945c78c92 0x174e32485d28b27 0x16022a4c6490a91) (w 0x19242c345818c92 0x152e31f854a8b0f 0x17122c1c63f0b05 0x18a400345c58c7e))) (q (q (w 0x16163148584800f 0x15b2188c6290621 0x17fc2f4456d8bfe 0x153e2ff854e8bd3) (w 0x157a2e4c5ff0b91 0x16cc2c8455f8b66 0x16662d985988b23 0x15422d3c5b30b4d)) (q (w 0x5f400a45518b66 0x60e0c1801482fb 0x520bfc17f0029 0x62c00a41818302) (w 0x16ce36480148317 0x522ffc6d70029 0x1b6c00a46098d32 0x183e37280148c1b)))) (q (q (q (w 0x52314c6e10029 0x340cb40158dba 0x460088196801b 0x5ea009c013032d) (w 0x11da0bdc47b060e 0x120c29141978906 0x148e42085da88ef 0x14fa31ec28109b5)) (q (w 0x94429463f8b5e 0x19060158284804b 0x190e008800d0301 0x7a2322c2cb05f1) (w 0x2a4442464780ba 0x7ec0f446498016 0x2b4327c2c5057e 0x1fbc2174699801e))) (q (q (w 0xaa425f46c98a82 0x1b6e2aa84f28daf 0x224a36ec5f702a1 0xf8c28a46e187c2) (w 0x210c0a846e58a22 0x154a3f7c3a10fcb 0xc8c43147f585ae 0xbb417f43238652)) (q (w 0xb342aa82fa90a3 0x224e22688b69113 0x145244dc0af07a1 0x154430948fd88da) (w 0x1b6c17d490f82f6 0x4c006884c8db7 0xedc28949118022 0x8fc1db88fc9227)))))) (q (q (q (q (q (w 0x384071884c91fb 0xb3408a86ec922b 0x245e45682f90cfe 0xe6a48cc3330811) (w 0x16f417c491b8642 0x14f4401839a923b 0x156a401c4cb06ba 0x10ba2adc4cb06ba)) (q (w 0x17741d0491f8bee 0x248e3dd82f89243 0x101a48dc91b0801 0x172431349258182) (w 0x17c426492789a2 0x23a421c843d014a 0x24ae1df89298806 0x13ba496c82f0a7d))) (q (q (w 0x3dc0a7492f8996 0x24ce07b843e9263 0xd6c21c493586b6 0x24e61db8402926f) (w 0x13d2478c51711e1 0x10ba49dc2fd0aaa 0x192249ec0fd089a 0xb42044649815e)) (q (w 0x244637d8910927f 0x10b22f2c5e50779 0x6c196494186ba 0x251640284629287) (w 0x17824a3c14b0d35 0xbe24a4c2f90b7a 0x20bc29e494b82d6 0x253e265853c929b)))) (q (q (q (w 0x10b419083b70801 0x2a41e949518f6e 0x10ba4a9c4070802 0x8ec17f4955876e) (w 0xef42f4861092af 0x10b425d809b02f6 0x192c40a861d117e 0x250c1cd45e98a7a)) (q (w 0x26c4874943873a 0x10b425d80470036 0x18741cd839d0862 0x118c300883b102a) (w 0x2414376490f86ba 0xef41878942920b 0x1c2a485e70b9a 0x10b4023801b0136))) (q (q (w 0x20541cd839d0862 0x26e23186011076 0x21321dec0df080d 0x10e421f83c90226) (w 0xe6c02583668bcf 0xe2c043404b873e 0x23e406e88d89287 0x23e6071891891b3)) (q (w 0xcb248cc3c91099 0xc8420349598002 0x24a61e3892892b7 0x19fa4aec5530c35) (w 0x44c22f49039206 0x1ff4232495f90e2 0x11924b1c54112c3 0x24743054965900e))))) (q (q (q (q (w 0x257a4b4c2cd12cf 0x181c1b68313062a 0x44c438495f878e 0x4641b6843e92d7) (w 0x25be199840692db 0xb024b8c80f029d 0x25d60f389738222 0xb0234cc0af0d31)) (q (w 0x53a4bbc2e303c2 0xc5443d491f923e 0x115c22a831e92f3 0x25f61a5887a92f7) (w 0x150a4bfc331080d 0x114c16984670ffa 0xa14134825a9303 0x261627087009307))) (q (q (w 0x25ec33f49878752 0x12a40eb83371302 0x12f430d859506be 0x13f42a98583115e) (w 0x150c0de81f10a36 0x132c27784f30a7a 0x187435c86f90df6 0x20bc30288590c02)) (q (w 0x160e22184670c06 0x186e197841d080d 0x262620e8419063d 0xbf24c5c0e312dd) (w 0x108c18f498d8b7a 0x149c37a4423884a 0x263e29286fc884b 0x1ee24c8c70309ca)))) (q (q (q (w 0x21ea3dcc3e5071a 0x21ea4c9c3150962 0x19fc22a897b095a 0xbe24cac6fb02ba) (w 0x10d448d4997859a 0x2464200491b86b6 0x23d418f832106d6 0x21ec1ad84a5095a)) (q (w 0x19fc37d892b0bce 0x1bac4c5846708a6 0xea429386f50a52 0x21ea47ac7030e0a) (w 0x216427784a51256 0x1bac31688f50c0a 0xea429386f50a52 0x1c0c37d84e10e02))) (q (q (w 0xf24087843c8c5b 0x179e2f3836b109a 0x138438084cb0c59 0xb3417d462d8e0a) (w 0xffc49b88ca909b 0x23fa1ffc40b0642 0x19fc22985431092 0xffc25181ad0bce)) (q (w 0x1bac2778989094a 0x14a442c882f0dea 0x11a430286030a4e 0xea420587050df6) (w 0x198421084248bcf 0x1c0426585e702c2 0x65c381862d09c2 0x1c0c4c787050dfe)))))))) (q (q (q (q (q (q (q (w 0x10964c8869b0dee 0xbc0df8283035d 0x1c020d7c4070946 0x261c27089950b06) (w 0x1c1437f87030916 0x26122f3c703131e 0x108433081610b06 0x122c4c385270dea)) (q (w 0x179c4c787050dfe 0x1bdc4c884250e06 0x2ac12c44258d36 0x11d212cc2bd0582) (w 0xd4443d458389ca 0xc843db45e7862a 0x21f4277462d8802 0x20bc30288590a7a))) (q (q (w 0x222427a48498c06 0x132c424846690fb 0x138438083a91113 0xa3c33086ef02d6) (w 0x14a437e86eb052a 0x112437f87030a4a 0x23d64c88705084a 0x30434d814b01d9)) (q (w 0x151420486d1067e 0x11c1db83b90776 0x22fc21683210036 0x20ec40a839b073a) (w 0x118c30586010ad6 0x112435c86f10df2 0x102c38185270dea 0xd7427286fe8037)))) (q (q (q (w 0xdd433089870036 0x149c37a89890842 0x23d438184250df6 0x52e40b84308037) (w 0x1c0c4c7801b0e09 0xee629b85108037 0x1bb414788eb0555 0x73c1dc823f04a2)) (q (w 0xe3e20e838f098e 0xe3c262888f1209 0x10b4217835b01ee 0x182c3008559102a) (w 0x137c38083a908c6 0xedc29686eb0816 0x14ac37a841d0c0e 0x112400d84e50dfa))) (q (q (w 0x1bd420e8607118e 0x6c27286fd0a56 0x21043018900871f 0x181c1a584008777) (w 0xeee1dd869a884b 0x7840d981cb1221 0x1bac1458251111e 0x3dc48286fd0a5a)) (q (w 0x10941db83bb085e 0xe3c26f87010752 0x14b437587050892 0x235400d84e50dfa) (w 0x15020d9c4e50dfa 0x78415e43bb90ba 0xb34376842584a2 0x19840b583bb058e))))) (q (q (q (q (w 0xa4c14a86ef1222 0x139437e4607851e 0x181c375852d118f 0x6cc29d85170a42) (w 0x1c141c7801b0892 0x1bd429588c68367 0x1bf448a88d28c0f 0xf1c4af84e50806)) (q (w 0xf3428a48c79252 0x1bdc463860691a7 0x6c382838f0366 0xea426588ec8367) (w 0x11944c6860a871f 0x1bf44c3809a8c0f 0x6c27d86b90de2 0x231e16685f48137))) (q (q (w 0x1bbc21686ed02d6 0xa3c1db825111ab 0x112400d850f0a22 0x23d611a84f891d7) (w 0x14dc47544d989b2 0x198404d852d0dd6 0x102c22483ef0842 0x26c24580bf06ba)) (q (w 0x102c37f835d07de 0x132c487409b8892 0x102c4c284490752 0x1bc435c84fb0dfe) (w 0x1bd429586fd0036 0x26e0d987050136 0x23ae17c880708d1 0x20543db83f70859)))) (q (q (q (w 0xea423186011076 0x94446a866087ef 0x144414a828f076e 0x2356224801b0a1e) (w 0x20541ce89470861 0x13bc233862b1076 0xd741d484cb1092 0x14d446a48ff8892)) (q (w 0x1bf405f852d0dd6 0xd7447f87010956 0x10b246ac4a50dfe 0x17a440a890187aa) (w 0x14f424784630c96 0x132c47f88031092 0xfbc224835d0752 0x1c0427086fc8bd3))) (q (q (w 0x235429d85170bd2 0x6c27d86ff0e0a 0x177424988e09007 0x7e42fc863109f2) (w 0x135421681cf03fa 0x1bb44518251076e 0x1bbc0b583bb059a 0xa5414789110cc2)) (q (w 0x14b405f86eb0526 0x17a438088030916 0x13ec29d85170a42 0x112437f835d0036) (w 0x254226ac70511aa 0x23ca2f4c83b102a 0xea426583f707e6 0xd7425284ab0e02)))))) (q (q (q (q (q (w 0xfde29586fd0892 0x1bb421882510f89 0x180416382cd102a 0x10440b584650776) (w 0xa5414786610dde 0x112400d853b0a2e 0x1bd429786eb07ee 0x1bfc1ae870509aa)) (q (w 0x2fa04dc1b30136 0xe3c28787010956 0x102c37f84a50a66 0x147418784a887ef) (w 0x2fc31b86170916 0x7c428785850b02 0x150c0de851704ca 0x216441784f30a7a))) (q (q (w 0xe3c23186050c06 0x135627d83a90996 0x143c3e2c4e1017d 0x2356063814e9007) (w 0x19fc20481131229 0xab41cd82d30642 0x182c30085591076 0x3dc00d83c708c6)) (q (w 0xe441c484388cff 0x8e426c89108713 0x14f2470c3a309f2 0x156441782b10972) (w 0x118c33f860b0c06 0x8fc12886ed11c2 0x2fc29685150dd6 0x145c29084e10dfa)))) (q (q (q (w 0xfdc26a87011006 0x102c37f86b90df2 0x26241c4889f01ee 0x1c1400d83c70df6) (w 0x109c19b84a887ef 0x9942c082950c2e 0x14f42a181bd03e2 0x180c42c882f09e6)) (q (w 0x135423183df0c0a 0x102c1d484cb071e 0x6c35c86f9130a 0x1bf4382852f0dd6) (w 0x1bdc1fb86f50a56 0xe3e0d986ff0136 0x1c0406083a91199 0x2fc24c84ab0812))) (q (q (w 0x58420585330a1e 0x10221fbc4210cc2 0xffc46684d58182 0xffe21e80f70816) (w 0x1c04401852111c1 0x5841fb83ff0752 0xe2433080f70d36 0xf1c4c48421087a)) (q (w 0xe540bd43898df6 0x5ac16688ea872b 0x94433086ef0dda 0x6c2898295051e) (w 0x14bc375840b0a6e 0xe3c22183890dea 0x6c0d9809b0dee 0xd7c0eb43f78752))))) (q (q (q (q (w 0xbe445784bd059a 0x18040bd85bd0c3a 0x11a42cc86110c16 0x5ac0f585cb0b92) (w 0x109c3778911066e 0xa5414782930cc2 0x13ec37886f90516 0x14ac228844f0816)) (q (w 0xe2437a852f0dd6 0x26c37b838f0886 0x1bfc26583a90036 0xd7e1fb83df0366) (w 0x11a21fbc8050c45 0xd7c4c243ff82d6 0xe2437a852b0dfa 0x1bdc1c784430e0a))) (q (q (w 0xd7e00d81b30136 0x1c0428784cb11e1 0x238c4c384ab0932 0x1c1437f84a50696) (w 0x240a1c4c4010886 0x20ec48d88710226 0x119c29e88d90c96 0x110c29d88490a2e)) (q (w 0xea41e384031252 0x1baa1c7c7050996 0x2fc29685150502 0xe3c38084e10dfa) (w 0x24a41e384030712 0x10441ff43898dfe 0xa5414786610dde 0xffe12882be871f)))) (q (q (q (w 0x245c16382cd0dda 0x182c0b585bd05f2 0xa3c1c786610dde 0x1bac1d4801b052a) (w 0x6c1c486f50a5e 0x14ac37e89850e0a 0xd7c00d83890dea 0x6e0d9809b0dee)) (q (w 0x144a04dc3a9125d 0x14420d9c521049a 0x3921afc50f1136 0x25ec21f43898012) (w 0x19860848154871f 0x154a05bc0b70161 0x54a111c223044a 0x18e428e467f81a6))) (q (q (w 0xe1c43c46398b92 0x9941ed86388d37 0x1ae608c88a684cb 0x1bb61e580e10805) (w 0x9962a182650a79 0x1be61e681170881 0x1bee277845d08d1 0xafa1b1c3630975)) (q (w 0x206415746ff8fda 0x6e00d86f28e03 0xbfa382c3e708e5 0x2a40be48038462) (w 0x114c473402f805e 0x1124404884c9033 0x226e03d870c9013 0x83a0f9c1f30a85))))))) (q (q (q (q (q (q (w 0x4142a847d18fa2 0xb5417c48d98202 0x86410e854c91c3 0x40c083854e91cf) (w 0xb2616482f891d7 0x23c610c821d0311 0x23ce160826b0589 0x1c5400980110d7d)) (q (w 0xf7c28748ff801a 0x52c23143e787ce 0x2b421c414b8212 0x205c2164903887e) (w 0xe72487c465120b 0x1c5447f4911907a 0x2146118885091ff 0x22c248ac255057d))) (q (q (w 0x22c6043808b038a 0x245e17682eb11fd 0x27e0a2809f0291 0x23c0e683570041) (w 0x24661d4870c839b 0x246e35f87ed11a5 0x24a612685210a21 0xb8617182e111fd)) (q (w 0x542495c60108c9 0x16bc437493781fa 0x101a4a3c2d30cae 0x1f72017c401005e) (w 0x10f23eec87303a6 0xbea4a8c31f07ca 0x29c0c0486b90d6 0x143c137825692bf)))) (q (q (q (w 0xd2419a49858a2a 0x263e2048403130f 0xf1c28a49918792 0x143c1378514932b) (w 0x95c28a426f878e 0x25424ccc3c704de 0x5ac3374951913e 0x13761c884dc9337)) (q (w 0x260a4cec32f063d 0x674432499f9106 0x1174235419d8342 0x102c29d446b90e6) (w 0xd4c1a5840690cb 0x100c016898686a7 0xac4c149878812 0xcbc4a849a1933e))) (q (q (w 0xaaa4a8c4090806 0x1e92120c241059e 0x26963be89a38a56 0x1d144d3c52d0e11) (w 0x1c3429687689353 0x1c6c29687a49357 0x1bee1d486fa935b 0x24461d4891108d1)) (q (w 0x26be295852d0e1d 0x26c63bc852f0e2d 0x26c24d9c52d0e19 0x58435349af935e) (w 0x143c1e389ae936b 0x19bc0b086a8936f 0x19ec0b086b69373 0x118c23489b90892))))) (q (q (q (q (w 0xa7c32149b98752 0xbf24bbc26912ee 0x1c244ddc22102d6 0x205421780f712ee) (w 0x26e430586010b7a 0x1bac331871f0892 0x1c5438687110e36 0x26ec3a249bd89b6)) (q (w 0x205421780f712ee 0x26e430586010b7a 0x1e943d486730892 0x1da43c386fd0f26) (w 0x108427389bd0a5a 0xedc26d89b706be 0x102c288850f015e 0x3ec34446fd87ce))) (q (q (w 0x1a424dbc7250d4a 0x26e639986b301f6 0x1bf24ddc45308c9 0x1dca37ec4df09ca) (w 0xb024dec7110a5e 0x19fc3be46bb8d76 0x15d442c84f10e36 0x19fe17e85b50b72)) (q (w 0x26fe0c580570111 0x26fc4e0c0290111 0x26fe26d82050582 0x131c1b8805b0111) (w 0xd441ab8313137e 0x13944408353078e 0x190c26d81e109be 0x143c05781cb04d2)))) (q (q (q (w 0x1bf429d84850a22 0x7fc35d84c6937f 0xdc235dc1e10402 0x26fc10384c700aa) (w 0x220418983c70d76 0x136c0f084df09ca 0x2bc0e582690c86 0x14ec24285110a1e)) (q (w 0x10dc16043718dfa 0x7841038203098e 0x1a844a4890c840f 0x1a9c35986af0d4a) (w 0x1c24069873c8d77 0x16f43ec82f902a6 0x25261d4839c921b 0x25243b0852b0ed1))) (q (q (w 0xe824dfc90d0bc2 0x1df43b687a5064e 0x1aec48685e1137e 0xd407a807102ae) (w 0xba40ff80a11382 0xb040c082a5058e 0xd6c21b836d12ee 0x1214134864303c2)) (q (w 0xd60d880af09b6 0xea4050c2210e75 0x19f20d8c4ef09e2 0x54435b86a1115a) (w 0x6c431a85bd0fb2 0x88433f41b19346 0x6c43be873d0d4e 0xc9c35341b18c9a)))))) (q (q (q (q (q (w 0x1f6441d8151073e 0xea446786350c56 0x26c40ab89b3134a 0x6c600d81b105fe) (w 0x4540d880710111 0x81410082c101ee 0x81c01a84c70992 0xd5c1a8837106be)) (q (w 0x139444083150696 0x190c0f084df09ce 0x136c13484a5090a 0x2bc37e81cb0a76) (w 0x1a8201ac5110a1e 0x165a0d8c73b00f6 0x183a103c1d70a9e 0xa963ce8011001a))) (q (q (w 0x89e11582270019 0x1cb4008800d0d85 0x85427481b48457 0xc9e3568010836b) (w 0x18221a5c6ad0019 0x8aa193c34b064e 0x4c193422b8026 0x4c36343278d5a)) (q (w 0x76c0f2800d0697 0x441a543518e86 0xa121a5c743001a 0xaf21abc1a901b6) (w 0x852134c26904e2 0x1a521b8c1c3037e 0x14422cbc4490896 0x131c275464d88ee)))) (q (q (q (w 0x100c29b850e8cff 0x1bf622586828d77 0xe721cdc35d0735 0xf2c4c7490d86ba) (w 0x6d61b881b492ef 0xdc6220889f06e5 0x10b419089210bf1 0x268e0d482849243)) (q (w 0xa644d8c29f0019 0x1a34229878e9367 0x137c3e245978b2e 0x244e28b8912937f) (w 0x1ac24e0c46d0979 0x23a407249c38996 0x1fc10a49c58806 0x2726089843e938f))) (q (q (w 0x3d24e5c3a908cd 0x17c08d49cd807e 0x27461ae86a8939f 0xc7a4e9c35d0861) (w 0x12ac35749d58766 0x275e08a843c8957 0xf4c4a9800b0669 0x83c02382ae93b3)) (q (w 0x11e0e987c90b52 0x1a9a4edc1d30979 0x112435449dd8a56 0x278602f812293bf) (w 0x1eba3ffc7ff0a81 0x104433c49e386ba 0x1a7429684aa93cb 0xa7c14c83268957))))) (q (q (q (q (w 0x27a627286ae93cf 0x5246ac15911a9 0x1e544d980110026 0x14ea4f5c29f0532) (w 0x122418e8485084e 0x140d14427862e 0x185430b858d0b0e 0x1623e81bb0952)) (q (w 0x23fa30bc9190e35 0x11a248cc231046e 0x27be38d89ed8752 0x1362488c07b1221) (w 0x4c32144d98762 0x268e07189a28c87 0x17924c9c3171325 0x120431c45e5860a))) (q (q (w 0x81e0bb82068903 0x1a520cec1750339 0x1cb4115463982ba 0x1a56014893e8457) (w 0x46a49fc1a91305 0x263a4f8c0090016 0xcd420349f3876e 0x180c417886e93eb)) (q (w 0x27e626584bc93ef 0x10ca4aec95d0951 0xd7426049fb86ba 0x24f440e854093fb) (w 0x280605282be93ff 0x1302323c647057d 0x9fc15e46218c42 0x4c0c1427f842a)))) (q (q (q (w 0x280e241800d0022 0x5f2123c2470c85 0xf8c2394a058026 0x16c62c285b0940f) (w 0x23a2504c3c70a1d 0x27dc4e54a0b878e 0x1542506c45313ef 0x45421f4a0f818a)) (q (w 0x284e42c84f49423 0x21ca50ac36d11ad 0x91a2a3c86f0a8e 0x285e16282c105d2) (w 0xbfa2c1c583098d 0x1940974a1982de 0xaf2032c0b30abe 0x43415d40b384a2))) (q (q (w 0x10241a48878825f 0x244c2a042bb8806 0x14b4357455f885e 0x1ac2489c69d10f3) (w 0xa645014a1b89ca 0xa4c5014a1d853e 0xf8c4744a1f8516 0x21c21f1c70508e6)) (q (w 0xbda239c05d00c2 0x4c32f47059046 0x19c400686710022 0x288e1fd81529443) (w 0x4c008800d0029 0x340bf4a258f2a 0x343664a278026 0x28a63b380130022))))))))) (q (q (q (q (q (q (q (q (w 0x1e9a515c35d1149 0x31c3364a2d8a5a 0x3f43414a2f81a6 0x198c064870e9463) (w 0x24343864a2f945e 0x1f843f34a338e32 0x343064a35841e 0x28de3c980110026)) (q (w 0xe72152c0130549 0x10f2405c20f1016 0x28e61e3889f0576 0x28ee1a3834f1041) (w 0x28f64e5807b0f9d 0xbea51fc07b0741 0x57c17c4a418442 0x12440dd84a89487))) (q (q (w 0xa6c14580e48377 0x213a14dc00f0012 0x1ec3304a4580f6 0x14742d3863a8cc3) (w 0x1dfa122c261048a 0x14ea2d3c5290a5e 0x8f2523c489090a 0x132c4ed4a498386)) (q (w 0x21c0e2823c9497 0x11344ff41c58116 0x944289423d85b2 0x2936053840293ff) (w 0x293e23b84c503d1 0x1a9a528c7010861 0x1722529c73d02c6 0xb543fa4a55889e)))) (q (q (q (w 0x295e02481d88feb 0x2966228844f0b95 0x295e1068a570421 0xe5252ac45114a9) (w 0x114422784fd075a 0x2164437853f10e6 0xbec2db85b9105e 0x13bc1a28468872b)) (q (w 0x132c1ca4a5b875a 0xd6c4a48760872b 0x113c1d485d094bb 0x21cc52d844908a2) (w 0x20bc42c880510de 0xbec2db85b90b76 0x1ec3b045d18996 0x298608682be94bf))) (q (q (w 0x1de2531c0c1029d 0x299629685a708e2 0x173e2a885cf0659 0x187415789350981) (w 0x4142a249358b52 0x14b4274877894cf 0x18ec28e4a698e1e 0x145437283d08c77)) (q (w 0x20bc420855e87a3 0x29ae176857c8abf 0x2862536c6011395 0xbac535422f845e) (w 0x29be40d815494d7 0x24c00c834110c5 0x15041bf804507ba 0x5440a7846508ce))))) (q (q (q (q (w 0x2014325812d0256 0x16b42d485730aae 0xb4c07d8453055a 0x42422489708033) (w 0x24e2fb88b6808b 0x1dca1a0c57502a1 0xdfe07b8109087e 0x292a2b9c95906cd)) (q (w 0xe5611082cd072a 0x1de4431c4e10ef9 0xe54272877a92b3 0x16d43bc861d12b2) (w 0x1dd43a882f90a5a 0x58c16686f50e1e 0x1c9c3c0873d0d4e 0xa84336439594d2))) (q (q (w 0x16843f9c5570fe6 0xaac3f985ac92b3 0x297c4ac821304f2 0xe543938a690dea) (w 0x40453347f38e1e 0x292c53782b09497 0x9f413c819b0a9a 0x25641094a67833e)) (q (w 0x1b3c3ba875114ce 0xb3c168870f0dea 0x29a437a87f314be 0xe561ca87270f02) (w 0x74c3bd852d1121 0x1bd43878727072a 0x15021cac6a714d2 0x85c10746cf8892)))) (q (q (q (w 0x95e05782568eeb 0x13cc27883430951 0x1a9a1a1c1f103ea 0x65c25147f3945e) (w 0x1f84107489189ca 0x1124084855e92b3 0x242252fc1090242 0x12944324a6786ba)) (q (w 0x14fc46784690a2e 0x16ec4178859100a 0xbe41d485b70b72 0x139c3be877b0996) (w 0x1c9c3c082cd09c6 0x105a432c76102c6 0x1a9a2f8c5870be2 0x174425f486590ca))) (q (q (w 0x18740e984cb008e 0xb3411082fb0b6a 0xec61d889d4808f 0x1f240a981e30425) (w 0x1fe42da823f0aea 0x78e0b182cd05f2 0x78a2e8c8a902a1 0x1ec26f877b03a6)) (q (w 0x1a9c43286f50ec2 0x78e39383950f02 0x29744e5844306fd 0x15d441d880502a2) (w 0x88417d85b50b76 0x1d8403d81e30efa 0x1a9c0b188650dea 0x78e3938781059a)))))) (q (q (q (q (q (w 0x1cf21bfc1d30555 0x5b40a241e383c6 0x1c9e03d87e68deb 0x15f2432c35d10d9) (w 0xa1c1468a6b1006 0x11a2143c39503c6 0x76c123428d8f9e 0x21b60f289728f9f)) (q (w 0xbc24b9c111142d 0x275615f82c503f6 0x84a498c0c11261 0x1dc23f0c1530fc2) (w 0x29a60a88a5d80f6 0x230c23283f911c9 0xfc41fa891e94d7 0x288c1cf4a6b94d6))) (q (q (w 0x182c30087d91076 0xfd41f9884494df 0xb7a422ca6f08d2 0xb6434442df8b62) (w 0x1ecc27087a88b63 0x227607e889c94df 0x196a44dc89b0d39 0x32e1f78a2f0196)) (q (w 0x324538c07b02a5 0x289e0088a2694e7 0x29d611a82390c85 0x1e7244ec44b1139) (w 0x191c15e426d84da 0xa963ce82a48c8f 0x272a53bc22111f5 0x233a53cca7708ba)))) (q (q (q (w 0x6c253dc9cb08ba 0xd7445f4a7d8442 0x277e4ef86b694ff 0x2a0634882d90f65) (w 0x2a0e34880fd0f15 0x2a164e588070fbd 0x24da049c093126d 0x3dc1a04a878fb2)) (q (w 0x42453543418b6a 0xbec10582ae94d7 0xbe217dc5bb0b5a 0xb2c4914a898b6a) (w 0x2a362da82fc9517 0xb02547c1cf0425 0x1b40a24a9183be 0xbe43ef8a809527))) (q (q (w 0x46408b86cc952b 0x2a662298692952f 0x50254dc1090e0d 0x27c4f04a9d80de) (w 0x2ec0a0409f872e 0x14ac39749e188aa 0x29ae2248a6a953f 0x166a1b2c04f06c9)) (q (w 0x166e42585b504fa 0x11243b84aa185fa 0x158e2b180d49547 0x512552c067010d) (w 0xe4c043409f813e 0x12ac04d86b2954f 0x14b44f444ab894a 0x1dac265876c9553))))) (q (q (q (q (w 0x20ae41587809557 0x21543bc85270f4d 0x3400986288ef3 0x70401247a78022) (w 0x1ebc2248788804b 0xbbc10181408383 0x144405784da90ab 0x14b43a24aad8a1e)) (q (w 0x2ac60ae8684955f 0x22da468c1d311a1 0x188448448b78896 0x207429e462183a6) (w 0x2ad60fc8a269567 0x4400985290c1d 0x1a7255bc8ff001a 0x1c5a55cc6b50a52))) (q (q (w 0x1c7255dc5290a4a 0x542516cabb145a 0x2a1c2fe4abd81f6 0x22de45b815d150f) (w 0x4c1e84abf80f6 0x203c49b4ac18c86 0x190c1e8444b8896 0x9d613a8510926f)) (q (w 0x1eaa31cc6390d6d 0x1ada561c73303a6 0x200a255c6b10956 0x2a1c449480385c6) (w 0x1c9403d869e950f 0x2b1e29287a2958b 0x1a72564c15d1179 0x5ac3a44aa99552)))) (q (q (q (w 0x5843334acb8cee 0x1c9c3834acd82c6 0x196a567c70d0e22 0x19ca568c16302d6) (w 0x24da569c6630a5a 0x1b5249bc0131406 0x2b560098011001a 0x2b5e0b082311441)) (q (w 0x2b660b0815d0cb1 0x2b6432d81670cf9 0x1e9e3cc87a695b3 0x1dc256ac78515a9) (w 0x1a4256dc68908a6 0x1e9a56ec7b308a6 0x1e1a56fc2310476 0x1ea23b9c7730a56))) (q (q (w 0x1dc2570c7810a56 0x2aac2a14ae39556 0x1c9c39d4ae58ee2 0x2ba607b88a095cf) (w 0x2bae0a885f713a5 0x4fc0a283eb0179 0xbb41758ad487d7 0x255e0b7895685d7)) (q (w 0xa1a576c0291119 0x1284204428782de 0x104c20a85e48943 0x23442178465013a) (w 0xddc2d588410c02 0x229402285770aea 0x42422481610f82 0x1cdc084878e914b))))))) (q (q (q (q (q (q (w 0x21460b7885095df 0x1044598355080d 0x384071818286ab 0x2bce07b88cc95e3) (w 0x2bd639b81d30f5d 0x19244c18033133d 0xa32324c403080e 0x1e92146c07b0752)) (q (w 0x2bde3d8899f8a4a 0x2be63b485250edd 0x2bee321800d1109 0x2816008800d1409) (w 0x1ec56281090ec5 0x1ca257ec153029e 0x149435746fd8dfa 0x214e019885295ff))) (q (q (w 0x1a32580c4530f01 0x1df2346c8bd0f82 0x1e2a581c6770822 0x14ac3454b0590de) (w 0xbb41194b078d1e 0x29962978a648467 0x2b7a065c2770195 0xa1c0f14adf846e)) (q (w 0x28060538a00850f 0x179a56bcad71599 0x11f44ae45e7862e 0x249e23f892692bb) (w 0xd0a00cc15d0031 0xd3c2f34185830a 0xd3e0ae889c8687 0x112a2f3c1691031)))) (q (q (q (w 0x7f4513444b82ba 0x22760fc81e89033 0x1192584c24f0301 0xbb44144b0b8892) (w 0x20a6190892485db 0x10e2492c3c70879 0x3ec1564b0d878e 0x24e2588c2d3161f)) (q (w 0xc0d14b138816 0x5e42c085a50b1e 0x11ec23f89da8007 0x7c412f81b90006) (w 0x1fac46882af0426 0x16ac30f859f03a6 0xe08485770af6 0x5e635788bd0d1d))) (q (q (w 0xe03d80030e4d 0x1a820dcc0e11069 0x5ca12fcacd15a2 0x11ee046808900ce) (w 0x4e604681390111 0x16061068a7d0425 0x163e390816b0cc9 0x22122d2c8831119)) (q (w 0x27b241ac24f01c2 0x19c37a48d1900a 0x11244b086ce8deb 0x29f6224886e93b7) (w 0x1a8258ac5550fbd 0x58c33e4ab19562 0x1a92558cab102d2 0x1aba58bc73b02c6))))) (q (q (q (q (w 0x182258cc74502c6 0x263a58dc6c702c6 0x1804060881512aa 0x2c761d489cb12e2) (w 0xe6a469c25311a5 0xf7c4fa45238a46 0x22a1e9c3d3062a 0x3044f943df82da)) (q (w 0xf4e1e9898e93e7 0x1a124fac1090d6d 0x145258fc74d08a6 0x238a590c0ab015a) (w 0x274c3524b2387ca 0x58c3a14b258d62 0x30453846ad8d5a 0x16ac1668a5e964f))) (q (q (w 0x2cae0708a389653 0xdfa596c5bb05f1 0xcc2034b2f847e 0x78426b85829663) (w 0x2cce0f282c489af 0x94e12983cb0a29 0x264259ac36b0871 0x46421f499181c2)) (q (w 0x15641574b3786d6 0x1f7c11088229673 0x18be1e4862e9047 0x13c259acb351155) (w 0x32c3f94b3b8442 0x1fce265894c8197 0x253618c83c51155 0x14424cec99d1041)))) (q (q (q (w 0x100243fc1cb10fe 0x28c05e4b3d868e 0x2cfe0f3817e8147 0x1c6a291c52313a5) (w 0x1c7c38c8681128e 0x1dc44e9878e928f 0xe1c1b74b418f5e 0x2c1658287889687)) (q (w 0x20bc4208b41085e 0xb40148406968b 0x2d1e084842e8053 0x14b43d14b498bee) (w 0x14b43c34b4b8e32 0x1d1a5a7c711169b 0x58c39f4b5182c6 0x148e084852296a7))) (q (q (w 0x1cec166885d15c9 0x2d4e5a986a890bb 0x1a825aacb510d61 0x566342866702b2) (w 0x29425abc15f0cb1 0x3fe1ae80ff05a6 0x2d66569816b1351 0x1b5a4cdc99b0e7d)) (q (w 0x265c3a4886f0996 0x182c2de89d306ba 0x20bc300861d102a 0x2c125adc4650c06) (w 0x194a5aec73f059a 0x2d741d48945928a 0x299c3504b5f8f16 0x2054426873f0e8e)))))) (q (q (q (q (q (w 0x119430586010b7a 0x1dc458b885c96c3 0x2d6c4cb874690bb 0x2d8e232860b0b7a) (w 0x1acc1d4894510dd 0x52a4a2c2cd02c6 0x25143a486a10752 0x2d7c5b18b5506ba)) (q (w 0x1e2c53386b28297 0xd7436b89d2928b 0x1ef236bc61d102a 0x157a521ca43018e) (w 0xc5422c41218242 0x23f42164a678626 0xd740e9837f0982 0x23f630e88150b52))) (q (q (w 0x1f9a5afc52d0f51 0x17f42fd87d905f6 0x265a5b1c109168e 0x1a9435888fd0b6a) (w 0x238c00d83b716c6 0x299c22184e109c6 0x9843fc48fd859a 0x15041d383db0902)) (q (w 0x182c32a846708ca 0x16f44cb4b63859a 0x6c0e98b6316cb 0x1b8422c837509c6) (w 0x1e243b184e1017e 0x110c47e87530d52 0x138c00d48fd89f6 0x17f43ec872716c7)))) (q (q (q (w 0x1d1c08489d316cf 0x23f439f873b0d42 0xa5412f48fd8886 0x29425b5c91316d3) (w 0x2d44084835d03a6 0x1384271801b16d6 0x23f458b8443059a 0x188424983a096a3)) (q (w 0x138c3a2801b0362 0x274c2fc85dd09c2 0x1a843a3810906ba 0x23f458b844316a2) (w 0x482310c8fd16a6 0x4862da85b70b52 0x265a47ec96908cd 0xa5438447f78fee))) (q (q (w 0x188626f862096a3 0x2d1a5b5c07b0035 0x244a380c1090e02 0x18842708b6d851e) (w 0x2dc648b895696df 0x14b45b9c28f0e19 0x2d243934b758ed2 0x138c471801b076e)) (q (w 0x2d26533844316ea 0x14845bbc52d146d 0xa3c5b884db0a22 0x238c14f82330796) (w 0x138405f8b4902ae 0x299c22d82a716de 0x8ec4434b498c42 0xa3c5b8852d146e))))) (q (q (q (q (w 0x5bc119c29f0466 0x2d24272862108b6 0x2c0538404910f 0x2d262968710880b) (w 0x5bc27c82a10399 0xe4c1c8838d0476 0x1b845b7c4590477 0x2dc622d84e1017e)) (q (w 0x13943c3828f1691 0x1886310888716e2 0x1d340b18b671681 0x1dc435b878f0212) (w 0xa4c37448878886 0x188426f888696cf 0xa3c20284da8c43 0x10161f083e90a26))) (q (q (w 0x18845b884e516de 0x136e153845b14ce 0x188639d82cd15c9 0x20ec443c3210735) (w 0x21bc1db864b0802 0x272a5b7c3a90ab6 0xd144ae4b798c06 0x2df61d385e496f7)) (q (w 0x2054402842d08ce 0xf6c4cb85b50b76 0x1504266835d16b6 0xe945be44cd8a86) (w 0x10b42338b7d87aa 0x192c3298815100a 0x13361ae8b5b099a 0x118c04d81bd16f5)))) (q (q (q (w 0xea4300862b10e6 0x1d243a384cb0dae 0xb3c16886c50e76 0x25c15641bd859a) (w 0x15dc3e084cd0ab2 0x42459481630bfa 0x13ec3cb86b3128a 0xfbc5b78749099b)) (q (w 0x48609082f896b7 0x1d1c358810902c6 0x6f442e8b5b16df 0x136c221848b09ca) (w 0x18f6053863c837b 0x21762658ab313a5 0x2c5c16681090241 0x486221873b0d4a))) (q (q (w 0xe6c25d84931631 0x212441d861d1396 0x21bc26583a90c96 0xfbc5b7835d099a) (w 0x88424884f48977 0x73c1d4801b0b02 0x131c35786b309ce 0x110c1db8507168e)) (q (w 0x2d6e5b489ca899b 0x205442c84cd11c5 0x19441c883870b46 0x150422c86550c96) (w 0x12ec533851707d2 0x110c26d81bd0242 0x133652388808977 0x136c53381bd0976)))))))) (q (q (q (q (q (q (q (w 0x21bc40e89d28977 0x194c4028b5a8ca3 0x133422185170a82 0x1d243a2852d0e12) (w 0x48453381bd0976 0x2b344e544bb89b6 0x2d1c40a8601052a 0x299c4718443076e)) (q (w 0x14b438484db0e92 0x12ec16686a10e8a 0x1952090c1bd0242 0x16ac52f41bd9672) (w 0x143a40ec5770977 0x229224cc53b0932 0xa840104881818e 0x28f2193c3270462))) (q (q (w 0x280a452c161018e 0xa3c14c8aad10a2 0x28a252fc29f054e 0x270c3594acd90a2) (w 0x289442e87a69387 0x5bc193810910a2 0x11641c68393159a 0x297c28b83e90a42)) (q (w 0xa7c22d8a6709ca 0xc9e09084db0886 0x1a945558ab3168d 0x2d2c42e89ac944b) (w 0x28945b68109051e 0x28961478aa890bb 0xb1c2d1877505fd 0x2d1c380807b0bfa)))) (q (q (q (w 0x6c5ba816f144a 0x217426381cf09ce 0x145c47183b70a0e 0xc7c1c88387099a) (w 0xc9c22d8a67080a 0x291c26d82a70886 0x2d4c4e541218242 0x13945ae8653100a)) (q (w 0x136c3c587630886 0x145c3ff43278242 0x299c1d484cd16a6 0x110c39f82cd064e) (w 0x136c090878b0ec6 0xa641508ad6864f 0x272c0ab82ff0d52 0xbac3c484cb1092))) (q (q (w 0xc9c221829f09ca 0x1e2c3b183a908b6 0x6a175c4db0242 0xbb43378711114a) (w 0xa7c56a82a1051e 0x133429086a902de 0xc9c22d8a6705d6 0x110c09087630f16)) (q (w 0x130c484412189b6 0xd7435b82eb82c6 0x110c27283a90f5e 0x1ecc3a6878f0ee2) (w 0x1ada193c4db0242 0x238c1d483b709a6 0x1dc43c7844314ce 0x136c09087b30e9a))))) (q (q (q (q (w 0x13a400d4327864e 0xa7414b86e8880b 0x6c33d82ed09a7 0x272c03d815702c2) (w 0x20542ee8601073a 0x1ebc5a0835d0bf2 0xbb63b883a90f1e 0x214414f828b0dd1)) (q (w 0x134a329c52d0e3e 0x194c3d444d390a2 0x1adc08482ed09ca 0x1e3c3d9832708b6) (w 0x48622184db0242 0x1b3a176c15b16ad 0x5ac4b043278c96 0x136e39d866b0c42))) (q (q (w 0x136a310c16b1011 0x139421084e10296 0x136e090840b0886 0x1a9458b8b2911b5) (w 0x156459746538e76 0x1d8a3bac01b0a22 0x250435846538ca6 0x6c2878727076e)) (q (w 0x205427c84e30a66 0x182c30082170fb2 0x194c12f846516c2 0x1dd23ffc4430816) (w 0x258c305851709c6 0x1e245a982cd08ca 0x194c0a587ff0e7e 0xe342058443017e)))) (q (q (q (w 0x136c1f284590722 0x11920a5c1210842 0x139c00d44db92d2 0x110c20584da8eeb) (w 0x1ffe393877489b7 0x1f6426d873f0d42 0x194c12f84650c16 0x102c22184210296)) (q (w 0x132c432414b8242 0x53c0638b7289b7 0x424232860b0fb2 0x110c33586a502c2) (w 0x1b5c47746538816 0x132c23186010c06 0x1b5e5a589ad0752 0x1acc3cb88810e35))) (q (q (w 0x1ac2424c6770f56 0x136c33a8719114a 0xea423186010c3a 0x1b5c274801b1092) (w 0x194c11d828f09f6 0x116c205844307de 0x136e21083e508b2 0x6c296828f159d)) (q (w 0x194e27084e30f0e 0xb1c235821705fd 0x1e2c58283a902de 0x180c3ec882f0ca6) (w 0x1aa40b084650c16 0x136c3b1866f0f12 0x102c15384430842 0x136e0a5812108b6)))))) (q (q (q (q (q (w 0x194e3b183a90f15 0x1b5e33b81610d65 0x1a5406088b10811 0x230c58e8045076e) (w 0x4240b783a902c2 0x8ec55489ad15a6 0x10844d58393071a 0xa3c5a784430816)) (q (w 0xf9422d845909ca 0x52e0a584db0242 0x22ba11dc9450f55 0x27d45a043e586ba) (w 0x119430088150f1e 0x102c210867b02d6 0x1ffc35b44db8886 0x119430587d90f1e))) (q (q (w 0x108433d877102d6 0x1d3426d840b0886 0x230226dc14b0242 0x110c35b890902c2) (w 0x1dc43c787af06ba 0x1ffe210867b0816 0x1ea4147852d0e3d 0x52c26d87ff09ca)) (q (w 0x29c28a41218242 0x3d20a5c403130a 0x1aca26dc0b501b2 0x25fa3ffc6a50752) (w 0x2054536484981c6 0x1f8e3f1874890bb 0x19f2432c3a91595 0x564176865b02ca)))) (q (q (q (w 0x5962d8877082b3 0xbb64468b310b49 0x29022d8cb5f0e3d 0x76c32148119022) (w 0x29344e24881849a 0x1bfe43686fe9163 0x239a460c0dd12dd 0x58c34f48db91c2)) (q (w 0xb0444082be91df 0x8d411c822a9103 0x25163f6864e9213 0x10b41ce8b7d08c9) (w 0x15d442085dd0c02 0x24824b0c5770af6 0x24862018407076e 0x25fe0d680e31119))) (q (q (w 0xffc02e810d02fd 0x72404249f58166 0x23be4778720949b 0x102c52fc3b7121d) (w 0x29c406089210d76 0x58c575810312c2 0x6c1ae869f158a 0x1c94398872b0e42)) (q (w 0x48427d844307de 0x258627184e1017e 0x102c49087d9164d 0x10b4487807b0bfa) (w 0x29d427c4a6d9226 0x238c28a850f0a66 0x2d2c1ae8a6d076e 0x110c00d89ab017e))))) (q (q (q (q (w 0xe3418d8a671252 0x1b844b084590722 0x14ce27184e1017e 0x2c644898163134d) (w 0x14ce2708533134f 0x4dc17480110c9d 0xa4c17680e313ea 0xc6c29982510772)) (q (w 0x138c4b0892908b2 0x138405f86e108b6 0xaf40fc84f88a67 0xa4c56a82e90a6a) (w 0x14b43888251118a 0x24a422c838d0722 0x1b8429987290f0e 0x116c09084e1017e))) (q (q (w 0x4340c1453396e2 0x29b61d487aa92c3 0x18ac4e582f510e5 0xea4311861d100a) (w 0x1dac55584bc85eb 0x5fc15e4ab38ee2 0x1bfc566c7ed021a 0xbd42a346ff90da)) (q (w 0x6c1f282210752 0x1cc439b87210e66 0x4443f6486d8e4a 0x2712567c2bd0582) (w 0x6cc5018a010546 0x29840bf4ad58806 0x2b3c56a81df0fda 0x11b443688e913ea)))) (q (q (q (w 0x484299845b09d2 0x25943ef4a618886 0x1cec3b6866b02d6 0x2586088896092cb) (w 0xe841cf835d14d9 0x1acc4e18a7894db 0x29b403d81b10d6e 0xc8423286011076)) (q (w 0x3941f5840902ae 0x2262567c40b12ca 0x7a40fc818d0082 0x3c12a80810586) (w 0x27d400d8961159e 0xe4c21081b30886 0x21a020c4831312 0xf9435941f98266))) (q (q (w 0x187453886b70d62 0x119430586010fb2 0x25940fc83eb02ae 0x102406080230036) (w 0x10400583330d2a 0x10844c487b90726 0x299c0d98a610816 0x13a4236886d0906)) (q (w 0x110c090853308b6 0x1eac45286748083 0x18c435881b38e32 0x20c641881829133) (w 0xa401181f9057d 0x97c2324a6192de 0x3dc21788150c02 0xb0c0e78898959f))))))) (q (q (q (q (q (q (w 0x102c2108965159e 0x20c44bf801b14c2 0x143422c838d0726 0x1041db83cb07c2) (w 0x116c274846d10da 0x10622181210a66 0x2c92161c38d154d 0x29020d9c9d30366)) (q (w 0x2b9432a85bd162e 0x1bce39d876d0de6 0xb12418c0590389 0x29240e4864f10b6) (w 0x11b443681cb0a12 0x1eba0e4c4430242 0x73c28b89fd12c6 0x180430e82c50a26))) (q (q (w 0xc8453641cb88ca 0x394031840900e2 0x72c12a87ed0566 0x1194300883b058e) (w 0x1d1c52087aa8397 0x72c1db890f06ba 0x97c232860b0b7a 0x1eca0e5c2c708da)) (q (w 0x2592159c74d1482 0x72420584210396 0x4ec09e81371686 0xb9c5018a1f0036) (w 0x11b4436804105d2 0x110c090853308b6 0x1ee40e241c989d2 0x193c28688e90d2a)))) (q (q (q (w 0xba409d81c90012 0x21b40208137027a 0x484221846d0906 0x106274845b0a66) (w 0x18ac2c784210bd1 0xea4265887314f2 0x1ccc00d835d0442 0x1c9439887370e42)) (q (w 0x44408686cc827b 0x726408886e838b 0x2b320e5c97f13e9 0x142c43f45098222) (w 0x204615189c50bd3 0xb043f681df144e 0xc6c2848915057e 0x21b6221813d1252))) (q (q (w 0x8c0fc85e9057d 0x23a44b7802901ba 0x4f41c9838d10da 0x110c09e81cb0886) (w 0x3c40882c48047 0x24a44a280111062 0xa4c00841f985d2 0xba449481f9128a)) (q (w 0xbc25784a283f3 0x7e40048333001a 0x8c09b82e90276 0x24a41c9838d0636) (w 0x2512011c443027a 0x31c538413b8a12 0x1c6c359867703f3 0x128c44387468bd3))))) (q (q (q (q (w 0xea42c08199150a 0x168c3ec883b0bd2 0x12bc232860b0c02 0x73c0ef8157144e) (w 0x142400782c107d6 0x6c4b289290276 0x12be21089f50816 0x97c23288170365)) (q (w 0x2046205896501ee 0x1ec51e827d1465 0xea40cc84a30956 0x128c3ed85808947) (w 0x1f6441d88590bd2 0x182c30086050b46 0x20441f5815708ca 0xccc4bf801b12ca))) (q (q (w 0xc6c22184af0016 0x108420589290726 0x290443787468947 0x1f6441782b30bd2) (w 0x119430586030b7a 0x1084205801b04be 0x9441dc42b38de6 0x128c16382b30773)) (q (w 0x1b8422c813d0046 0x48422184e90082 0x29e2011c53308b6 0x13a437b804196a6) (w 0x1cfc3c4878b0996 0x110c01187630f1e 0xa8433240238a66 0x1c1c392869f114a)))) (q (q (q (w 0x1ccc274801b051e 0x9340b783ea827b 0xb0448a82bf00a6 0xa8417285090276) (w 0x5bc40189b280a7 0x21cc374413b8ece 0x2b7c40183a913d6 0x85c0d985f910b2)) (q (w 0xb020d9c2990386 0xbfc0d980f7113a 0x14c004813b02de 0x6c15082e50886) (w 0xb9427481cb00a7 0x1aa209dc443027a 0x19bc37b8711114a 0xb9415084e90396))) (q (q (w 0x4ec3b187290f16 0x116c09084430046 0x124c1f240238a66 0x180441d861d0f6e) (w 0x1c8434f81631396 0x1c94398835d0886 0x1c1a09dc7370e66 0x4ec147813d8a5a)) (q (w 0x7940bf413b8e5e 0x238c28584cc8367 0x119c2478b188397 0x1774300839b09de) (w 0x205426583a910b2 0xd7421689ad0bf2 0x26b43f986028567 0x238c28b840b08ca)))))) (q (q (q (q (q (w 0x2d2c15983b70a1e 0x26ac05f89a70b62 0x14cc0118a670886 0x4dc0d982c48567) (w 0x6ce12889a313ea 0xacc05f825309d6 0x48422d85330276 0x4cc17f42b38046)) (q (w 0x1bfc14f82271102 0xa3c029413385ca 0x116418d82b30266 0x116c090813b1252) (w 0x8c05f86e10a66 0x2d2412981b280a7 0x14c394878708b6 0x8e01180bf0242))) (q (q (w 0x1d8c22180410e7d 0x1c42020c78f0996 0x1aa4337828f114a 0x8c37b80410542) (w 0x14c3b187890f16 0x272a011c4430a66 0xf84591404182c6 0x1c6c020869c80a7)) (q (w 0xc7422c40418e1a 0xfa44ff41338636 0x4f4397413b87c2 0x8c2728121027b) (w 0x210441786c88367 0x14b458c8a84844f 0x89c3018041135a 0x145c4d489ab0b62)))) (q (q (q (w 0x238c26681cb076e 0x229454287088083 0x97c4d68aa915a6 0x104205842112ca) (w 0x1332020c01b0886 0x102113c8e30a0e 0x13940d984e709be 0x26c2020c02314ce)) (q (w 0x148415e817f03c2 0x238c26681cb0796 0x72e172897509be 0x3dc24a8a8f0581) (w 0x1f6441d8151073e 0x182c30087170b46 0x118c03d88a502c2 0x26b41d48aa915a6))) (q (q (w 0x72c20582e51356 0x6cc15084df0036 0x116c221804109ce 0x4cc01184e514ce) (w 0x26241f484cc8083 0x4ce0998a6708b2 0x272a0d9c4df0045 0x73c0b1820f1066)) (q (w 0x89c263869f158a 0x6c11087250886 0x2a120e5c73309ce 0x6c0e584210b1e) (w 0x1ccc390844309ce 0x2b1410741cb8e4a 0xe1c0e542b38442 0x4840d981330722))))) (q (q (w 0x48601184e514ce 0x1bb40718b3f098d 0x223a099c2ed044e 0xee426280b3026e) (w 0xe44533845b0266 0x116426f84e7070e 0x8c27280410276 0x106020828f0242)) (q (w 0x1c4401184e51699 0x137c3c541218082 0x1cfc14a899b150a 0x139c37b87630886) (w 0xa3c02080230242 0x238242 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,18943669410329915909079727572120764447),(2,31738066279019207557824551),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(12,309515235402071392051897032733),(13,1425454),(16,62871522110316105037971596),(17,133605495619799),(18,126455515504777),(20,118761685377159),(23,972895730300936330),(26,1099011915513610422),(34,37782289530698984778358806),(35,2535581007247792619714919440703520),(37,827043686533867342118183862342),(41,1035949424760234184),(50,556749141742675559297336846981173101142026),(73,264946977058585738679398146062),(77,13577366650333239771215),(79,39216688545572550453213186462837874828),(80,864753256096997423),(81,954879131560116373),(89,1094478076094898346),(91,64383048328715367900954771),(95,15705358563),(101,963870386016411671),(127,309517351981630540618521722909),(143,119859250954395),(151,6936818042713054355603),(156,7674696811760306995336),(158,126456320933946),(165,73450582442805770187129014),(172,105563586494497),(178,85767141990461),(188,86446682307337513307734038),(189,194621209362531),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,13578424996245335941165),(196,14905419600110310195234),(197,95117554827398),(203,16242262243),(206,2089335797133173826439968242941962),(209,10847144912192706764806),(215,70126220951342823417364654),(216,105557411618831),(218,6715407572583371096198),(220,986407080079843475),(221,197919140020263),(222,1715904447336759322),(224,128657491050589),(226,842259452384034894),(228,309519165923766780676683456544),(230,8597119583838906024076),(232,2170465435547780508135207559380998),(235,10994520702001000833034),(236,10994736881380184383498),(241,117660630597718),(244,1053937981860438154),(249,14020088496554242351149),(252,86441110935733452277014553),(259,163425616307353245215308726278),(273,123616834470152191827386402),(277,837768498281513018),(279,106115489980573),(281,1085493966986805405),(285,856727051368718100774339076155),(286,37783211917454912755327005),(288,11585118260682304167978),(290,4317051569788667977746),(291,8412557571359201657000),(297,1094498968694874259),(299,950361788171845811),(300,8929070911221921120426),(301,1089973376486105234),(303,12886147105),(306,63140865383266934065693321275441217602),(308,12550840490),(310,15369650290),(311,1094498968963571893),(314,1094498966950027442),(319,56826413428426639160983694),(323,117660227706966),(326,34155401386880458299793430),(333,12147941515),(338,1089970077414260850),(345,91280762078642418556985386),(349,8412710711340798935190),(353,995408228329308296),(356,1441187618846318624),(367,2515266397298923014271456770277404),(368,7121294495598012334134),(373,27808651518886542639063071),(378,898782251622495133139798073405),(381,1059696320886729280101571313679),(392,14794739153262386675778),(401,16617114724944771795730637837180223498),(403,1855551773738754108),(406,12027736550504451858438),(416,1445740694684819470),(417,16242057417),(421,864790096045736000),(423,409875946682949654),(424,58035339234529919429312576),(425,128107534688406),(426,7932856640005456601222),(427,824256600088977543),(431,9003105606939157643476),(433,7343049349592778218679346689310730),(434,12175328513094859710491),(435,12175328519691929477130),(440,1053962723422060682),(447,11585037196439035723823),(452,819738705199775883),(455,8412701696994047139994),(458,117660227911766),(461,12322906976431257542726),(472,132506453704913),(477,4612208486566060326944),(478,972895730301067417),(488,8966135553199758000274),(489,73148498570861897797746822),(495,7674638254519522279564),(497,1103514964042612871),(498,109412398870107956041179215),(499,133605831155925),(502,73752592536779443454320793),(507,2974049),(511,1094478076094898330),(514,1892398),(529,125358889861273),(530,8966176069101918019757),(531,15369683096),(549,409871548636438542),(558,3023201),(565,309519165923766793322409361440),(567,118211795427475),(569,1094495120404078731),(570,16242229475),(571,1859759),(573,62871226962402128384057480),(576,35365286459720864111280180),(579,131957302050988),(588,9003105609687802462407),(592,8523418197380820164758),(595,1657386792527913033),(596,1621353597059530792),(602,1080992019110232232),(605,126039482375444899532595231),(609,190771442090016),(614,1099010265910542536),(616,13429734148749316948012),(617,106113409425532),(618,118211594469399),(619,8929282590301354418349),(620,132506722082989),(621,65289927079803932852248712),(622,131957301944492),(654,1675403390463148084),(657,264946977058590268120166260767),(664,1837531326975754294),(674,14351864145614343323654),(675,37783101309053563100954672),(676,14499438098204019736582),(677,14647012050793696149510),(678,14315123789751604543522),(679,14942159955973048975366),(680,15089733908562725388294),(681,15089887040847405711394),(682,3023169),(683,3514655),(684,3547451),(685,309519165923766794971811274812),(687,1032515441575152628765896966170),(688,3186967),(689,118477903405421912725274630),(692,3449113),(693,3547417),(694,3318043),(696,3416349),(697,54837267154132689459542323985201561671),(698,3383583),(702,963869287847886934),(703,1950141653927059470),(705,1090000867967975594),(706,14794739135668052885538),(707,14499591248083033849922),(708,1765473732937826358),(709,133606032556210),(710,3186983),(712,3350823),(713,3219755),(715,14631010397),(716,3350827),(717,794777152295140920940162179086),(719,3481903),(721,3547439),(722,73450729886136376067539078),(723,16242098231),(724,3383611),(725,3416379),(727,3121467),(728,15436529788),(729,80273610948675),(734,3547457),(735,3187043),(736,133605830877365),(737,1819516928466272310),(738,14647165200672710262850),(739,3219811),(740,14942313105852063088706),(741,15052993570294320398402),(743,2069018727022511956627962493747206),(744,18136064199188913963876366),(745,3219787),(748,3023183),(750,3481935),(751,3514703),(754,282280555275775397087943393298),(755,68725382848541),(756,708174244735713846544371671072),(757,2892119),(760,247614909629780805311978291224),(762,190769629986848),(763,2842911),(765,3514715),(767,80273610948709),(771,414379548592177184),(772,80273610948638),(774,1035908187906162790),(775,1089951383434608754),(779,131953609809974),(781,127008023060630),(782,3383659),(783,3416427),(784,37782289530702285125320729),(788,1080944184179867760),(790,100953275899650754803785802),(791,990912328974688403),(792,32342381650910976496230442),(793,1094495120471548054),(796,10469998625),(797,1837532977048485940),(798,12483715223),(799,1418702609883955260),(800,824256598411174023),(801,1026919683100868776),(802,1441187618846146589),(803,8633923006042299809964),(804,599232500218713710257996415126),(806,134156727500975),(807,8633918497494601515146),(808,309519165923766794971609792538),(809,131956025802833),(811,94905289007684416478355482),(815,684627416971264024),(816,86441553765684210439544854),(831,72544257076032714057302186),(838,86446239585456102966550550),(842,118211594018951),(844,1053958323832209555),(845,1026942225639629000),(854,15369502753),(860,8966176086144348250251),(861,1094498968695095446),(863,819735405792378934),(865,837749804301860922),(867,864771402066083904),(870,80273610948686),(871,1711436585662898236),(872,14315123807345938333762),(874,981864992377716826),(875,131951596797985),(877,34156139261156903793066016),(878,1562766664964194318),(880,133605831188693),(882,133605831123122),(884,98967590600828),(886,1094493471136735379),(890,8117414155484147163275),(892,1094495119531794579),(893,4169450606598625550368),(894,981886983817895994),(895,8965964399368870273158),(896,27808651527886044909617183),(898,2398346971951317434382),(915,86441553765684210439553055),(953,126458468679770),(954,1925166),(956,16242229462),(976,16309330098),(979,1080962878159519856),(987,1504264403250921542),(988,125359158403281),(989,2629919),(990,1445673074652561430),(991,869297544366366874),(992,10551947470165694996502),(993,157784281055264),(994,16175153379),(995,1026940026482163865),(996,3383599),(997,1585315452715278367),(998,2892063),(999,68915671624574580175495336),(1000,1445681871819456526),(1001,1026940026280878283),(1002,3481963),(1003,584376615431939793531317059724),(1004,3547423),(1006,309519165923712734181814820878),(1007,1441214007527989280),(1008,14206428078128464511811598),(1009,8855301932278463569979),(1010,1508723469435748366),(1011,10551947470165694996494),(1012,10551947473466041819150),(1013,11142315338119512449038),(1014,1094477525801844870),(1015,23879015370781403396653070),(1016,91583030719768197303885838),(1018,123617277192009961460531234),(1019,1418702606461001760),(1020,4611978784842115792927),(1021,19647258394216945615552526),(1022,3121505),(1023,16106790942),(1024,963850593868234838),(1025,106115422855328),(1026,3514721),(1027,2892097),(1028,37782289530702285125320736),(1029,24181431311148993462222862),(1030,1364634672860545038),(1031,157786093256736),(1033,707150362641645626),(1034,3383643),(1035,2892123),(1036,1067478468093370536),(1037,2580767),(1038,86749393237969451354644511),(1039,80273610948732),(1040,1094495120471548102),(1041,4169256920475211399182),(1042,117660630564928),(1043,14362787870),(1044,118761684787223),(1045,14362787964),(1046,1040432131183337622),(1047,3416445),(1050,69521167570066619963170950),(1051,824241204979908742),(1052,19647258394225192422604814),(1053,3383631),(1054,2892111),(1055,3246987288378477903886),(1056,3416411),(1057,2744607),(1058,3210093800228508655630),(1059,85766269542459),(1060,972895730502393991),(1061,2398292919958622093326),(1062,11806479192865622065184),(1063,14508844000472858901004302),(1064,12953428125),(1065,1035937327380496551),(1066,4462605538907061055616509398958228),(1067,1035930179346415643),(1068,3481969),(1069,792727553399939208),(1070,1562811199279194144),(1071,12550840474),(1072,2398346977998832664602),(1073,127007955222614),(1074,8855301930077360087073),(1075,11142315338119445266446),(1076,19647258394225192691040270),(1077,19647258443765338347929626),(1079,14020088508102268911676),(1080,1094495120404332698),(1081,13577366650333239574576),(1082,7084252354570109820987),(1083,118211594215559),(1084,15435489310),(1085,1089998668475072724),(1086,309519165813032273038830600224),(1088,73450656103665879947215002),(1089,126455515504774),(1090,8486326530506415587462),(1092,65286606454173990761660448),(1093,133056477987028),(1094,1094477526070509718),(1095,1094477526070542490),(1096,1089998668676251814),(1097,104576695564619044209549341),(1098,1094498968963555482),(1099,118211594494102),(1101,100059182391311),(1103,120410617782426),(1104,10551929440923711389721),(1105,1094498968359362743),(1106,34155548960837447029350425),(1107,8966176068551893532811),(1108,1292566082363932698),(1109,1053963273782313164),(1110,1441220604597633053),(1111,13356005721448725102666),(1112,7969961829223347151000),(1113,13355909257),(1114,1585317652208025623),(1115,3948013102772724670478),(1116,157785824821280),(1117,3246987262537337356302),(1118,10551803340134145040406),(1119,1558314196654440474),(1120,1040450275608043655),(1121,3394610785512663023642),(1122,1099011914909311159),(1123,1562817794536857632),(1124,1589814654229102662),(1125,3246987288378746650656),(1126,3246987262537337356310),(1127,1657386792527921231),(1128,1932106368455139360),(1129,1094498968963309715),(1130,10551785325185745502233),(1131,986403780672577675),(1132,123615100291544634567647238),(1133,7870367245624612272400289526726688),(1134,133605831123154),(1135,4612172457769041354777),(1136,1441220604597805088),(1137,1035946675981140168),(1138,1589788262728417302),(1139,117269494144196338226946082),(1140,118761685926023),(1141,122407096840658888262115334),(1142,4169450606598894059600),(1143,105565598990369),(1144,122105197422654854925770786),(1145,102816485294234),(1146,1085497268139327661),(1147,134156593717464),(1148,1040449725516931207),(1149,1657386792527716400),(1150,4612100393577933660192),(1151,819754099772031030),(1152,12765561280206480253002),(1153,120960977551507),(1154,1589821252104241226),(1155,133604757135541),(1156,1085469776858718266),(1157,1035946126091108552),(1158,12322906976431257542670),(1159,3394610785512663367712),(1160,34155401386895302713409567),(1161,15436529694),(1163,7121294492848293650486),(1164,869294795721678902),(1165,601707171482019217629267410998),(1166,238048629981216),(1167,27808651527870649867649046),(1168,534855082268526168386226962446),(1169,157784281153568),(1170,1094495670428688538),(1171,277331515939597768003812868140),(1172,133605830910133),(1173,226505570058272),(1174,1878069771875745852),(1175,13577366650333239771216),(1176,1288114715712815135),(1177,120960977551387),(1178,1022604971449958754996294475818),(1179,73450656238788712510881960),(1180,118761685434451),(1181,4169432579004432777248),(1182,12765709898993713274909),(1183,73146875099735434166681735),(1184,12765628834750780817487),(1185,7674768884197953224840),(1187,4868357715826667050696222863384602),(1188,1504264403250921486),(1189,175926223011865),(1190,1094503367077224661),(1191,14020088509751939129436),(1192,69823878784448976383066262),(1193,8929206035155875692742),(1194,1558361475721682970),(1195,132504104698013),(1196,1292559484488859662),(1197,118761685434439),(1198,31738066224962816010682402),(1199,98416425255046),(1200,1022419930287661190),(1201,4612208486567603830816),(1203,194068164870176),(1204,1589839392301080608),(1205,8966104026352293486731),(1206,1058466873409495179),(1207,1040450275608019079),(1208,3394561215127013769238),(1209,68915671624569631903293579),(1211,8966153565944704819334),(1212,1089998668475072713),(1213,1026942225773822109),(1214,8929251071151947980999),(1215,8966158069546815512711),(1216,4612172451171568713757),(1217,8929061901822569136274),(1218,8966135548799832473746),(1219,1035946125889290383),(1220,125358889951436),(1221,1040450275608289415),(1222,238048629882912),(1223,1035946125889290374),(1224,8486488680434569994374),(1225,133057081966793),(1226,1094498968963571890),(1227,1441220604597854240),(1228,73450582456316567458594962),(1230,601708682971479263127449272524),(1231,131956831314032),(1232,599232499111764944048062873743),(1233,968374537145409671),(1234,131956832125040),(1236,126456723587136),(1237,15436529742),(1238,131956831862896),(1239,15436791990),(1242,117653515804697),(1243,102265051004955),(1244,1080966175620202523),(1245,1585335794216992797),(1246,119861130215514),(1247,1974499),(1248,1630427866926506026),(1249,1080992561818869790),(1250,7969961829223346929810),(1251,792729753094504583),(1252,990912328102027403),(1253,1585329197416046624),(1254,7969898751338826875028),(1255,914332989407846546),(1256,981843547941068830),(1257,12765628834750780792858),(1258,7084391996402779259034),(1259,990912328639144093),(1260,599232500292505206097327055048),(1261,4612208486017848016928),(1262,14362140702),(1263,14630494238),(1264,66196547657538609962229900),(1265,1053910488633172043),(1266,1089954680358510679),(1267,12953419806),(1268,15771418654),(1270,1585329197147611168),(1271,106394327382946263954014240),(1272,102265051635847),(1273,1035946120788467735),(1274,8965964399369407144070),(1275,37783101309053563033845792),(1276,13356005721448725102634),(1277,12765628834200420999194),(1278,13355924648408021327914),(1280,103366643605651),(1281,124806650757288),(1282,1026919682631073959),(1283,134706416476340),(1284,1099011914909573335),(1285,1094495120471548039),(1286,37783101309046414932967453),(1287,1012654900665982928595003260938),(1288,990912328102273181),(1289,1914091971019407408),(1290,1058466323049701515),(1291,68915671624569631903293594),(1292,106115489988765),(1293,15503015966),(1294,15235293356),(1295,15235211436),(1296,810742502202212376),(1297,10551929462364255281166),(1298,15772164126),(1299,1026919682631098536),(1300,98967590600782),(1301,264946977058585753522872246294),(1302,16242229430),(1303,963870386016215063),(1304,6862891406993494630427),(1306,225322920576877649162462814222),(1307,1035926881885814886),(1308,8966144560948835467414),(1309,1094495120404390089),(1310,34155548960833047976206358),(1311,12322780866295170981919),(1312,11806425149670160719904),(1313,19647258425742143007178777),(1314,23878056036510077672480790),(1315,1876184),(1317,117570471193471488694116358),(1318,792726453888336012),(1319,124806113878154),(1320,27808651491857247890653210),(1321,117660629778465),(1322,14942425704639981224002),(1323,747805852612901954708832616486),(1324,15053106169082238533698),(1325,13578388967448719728672),(1326,68172875292687),(1327,7784940380304834117664),(1329,1288112508703596570),(1330,129207851728951),(1332,10552096082356328456218),(1333,4612095893826194112543),(1334,100954161428869262558674958),(1335,8322416742),(1336,10551893420373096783894),(1337,86441406191725022686732313),(1338,1085492866602918065),(1339,13577312604387052888111),(1340,34156139315207796238442528),(1341,4169450606598893985824),(1342,14020088508102268903484),(1343,12765709907790410670106),(1344,1080949679992610877),(1345,8855419025868774957083),(1346,4169378535259148509216),(1347,309517351944682983435171766286),(1348,226503757889568),(1349,1292568831142920221),(1350,226503757791264),(1352,846779545893945483),(1353,8117414164280642871450),(1354,11806997156850951381024),(1355,986391133134307406),(1356,1089956880120168541),(1357,6863008500583537827867),(1358,8117490718327281238164),(1359,126456320155706),(1360,19647073926784454924427278),(1361,6241869902),(1362,7674566196924746129544),(1365,1080992561818869838),(1366,1099011914909302966),(1367,126456722620471),(1368,12886179873),(1369,13356523701925722046506),(1370,1026919682966642856),(1371,8929251052458102587560),(1372,16241836062),(1373,15436529779),(1374,10551803340134145040398),(1375,3948013102773798428701),(1376,601707776203323071159241900200),(1377,8855491099955487432747),(1378,102258474082319),(1379,128658296430698),(1380,1288061931101593622),(1381,1080969473886650401),(1384,10201079841),(1385,126456052252696),(1388,10470228001),(1389,10469744718),(1390,131951865233501),(1391,106114953126000),(1392,15436791932),(1393,131957099700302),(1394,14020606488578863251516),(1395,708159734268174703672722456607),(1396,10552235715935009497113),(1397,264946977058585738679398121486),(1398,8965959893569615552647),(1399,981886981669904411),(1400,1022435325195247754),(1401,5718887023599782453270),(1402,1053944575707963435),(1403,133057014972528),(1404,16242229326),(1405,569521333595312034896233693334),(1406,86446239720557494717898774),(1407,15435980830),(1408,117653986000925),(1409,1080981568514555993),(1411,126458199769116),(1412,842273747645841542),(1413,1585335794418778144),(1414,1094495670428688586),(1415,11584825526706189361181),(1416,11585118260681968443421),(1417,118207567044691),(1418,1661890389269143584),(1419,12885540897),(1420,126456722931745),(1421,864771402066083873),(1423,105563586011200),(1424,133605830647955),(1429,73450656243292862095245459),(1430,235299850911776),(1433,842270998598467723),(1434,1053963273782313099),(1435,990912328303599755),(1437,13577312604388730609711),(1438,972895731106586825),(1442,1032514536947242088814227193882),(1443,12765561280206010277919),(1445,128658296979562),(1447,126458468417626),(1448,105563384447030),(1449,119859653066785),(1450,128655746220065),(1452,1035933479626539041),(1454,7707909931336695836263705259753531),(1457,1974318),(1458,1950127362490720288),(1459,100617394946172),(1460,12886401057),(1461,95662813470735),(1462,15436619806),(1467,1035926881885814839),(1468,1873559573567758368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568496,get4 s2568496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1892020c1690d21 0x274435841218fb2 0xffc02e80b28267 0x238c02989d8826f) (w 0x8fc43040538046 0x2b9209dc1ab050a 0x32c34e4169905e 0x148456040cb945e)) (q (w 0xb4c39741b386be 0x24c34141cb8d1e 0x24e39487250e62 0x89e0a787c11461) (w 0x19e43b788a50809 0x9dc51681711572 0x8842cd87de85db 0x1dbc03d81630637))) (q (q (w 0x13a438184e10f62 0x1d2c13b8a2d06bf 0xc6a1c8c6b50542 0xb642a0431b80f6) (w 0xf86414839e8773 0xfa647b8273140d 0x1e321f5c0670281 0xd7c55c44598892)) (q (w 0x172a1afc277145a 0x1ed222dc413082a 0x28b2251c45b0fea 0xed2255c27709c2) (w 0xc661a1887b0632 0x15ca1dac4ab0769 0x17142c385d50b9a 0x11a42278449082a)))) (q (q (q (w 0x26c1cf839d1396 0x15d442c85dd0c02 0x12be0b081530af6 0xbb60b78a9905d9) (w 0x12bc263c07b0809 0xc6425283b506ea 0x1e6c3ce83a30686 0x1dbc297852d0eba)) (q (w 0x1ec41c88679018e 0x9dc5168ab90956 0x7344bc43198f6a 0x114c45240218042) (w 0x2ada0e6c06d0d26 0x840e683438532 0xe4433c876f0f3a 0x9dc14f84ab0f62))) (q (q (w 0x8c41a140218f6a 0x9dc14f879d0042 0x1d2c13b8a2d080a 0x1ec43da831905da) (w 0x2ae41af874b0956 0x29c4202402184ee 0xea4234860b0fb2 0x28b4010840b02c2)) (q (w 0xe4433c80c70ede 0x9dc55c84ab0f62 0x7363dd89968043 0x20ec118c3e102a5) (w 0x1ec3b742ed8aea 0xa3c110874a8633 0x1f3a1a1c0210e3a 0x268c4c182150526))))) (q (q (q (q (w 0xd7e00580e30352 0x854044828306a9 0xa5415281dd00d2 0x8438e835f0516) (w 0x1b40b940698f3a 0xa544f243558112 0x13ca1afc0210e3a 0x180431584670702)) (q (w 0x25406a43818756 0x54c1088151003a 0xe042ba87c90632 0x17bc2f985610622) (w 0x1d743cd80e9082e 0xa3c3a5816306be 0xc4635a80210e3a 0x1f7a1c0c3190d69))) (q (q (w 0xa3c3a583918b6a 0x284a1dac0210e3a 0x1b442dc81bb0756 0x1342a282fd0c2a) (w 0x54410780c3018a 0x1f241c081530422 0xc4433c83b50aea 0x58c371875d0f36)) (q (w 0x8438e828f0e96 0xea43b741bb8d6a 0x1ec1d282ec8623 0x58c17e85b50ede) (w 0x8438e828f0e96 0xed603d839e8703 0x101c190883b0ede 0xd7c20586b50efe)))) (q (q (q (w 0xe8425c820e87c3 0x99426883af00f6 0xa2c15281eb0f6a 0x20ec1f0882f08c2) (w 0xbf42da85b70f92 0x17242c386270bc6 0x58c20383210702 0xa4c35a828f0e96)) (q (w 0xd7c3bf81bb0816 0x1e6c3ae80210e3a 0x58c18c884a8377 0x8438e828f0e96) (w 0x6ee35a81bb0182 0xe061d2844708cd 0x8438e828f0e95 0xf86070860e875f))) (q (q (w 0x252220bc44310dd 0x38c1f044ab9086 0x12be274877887c3 0x8438e828507c2) (w 0xd4e1a984b487c3 0xdf422d80650901 0x20bc402854308ce 0xeec2db85bb0ae2)) (q (w 0x114c45684150826 0x1d743cd82d90bce 0x1a2032c3af02d6 0x13a43bc83a30452) (w 0x1c74149828b054a 0x7fc0a340698042 0xa0c1df8215017a 0x77400784070802)))))) (q (q (q (q (q (w 0x25f2035c11300d6 0x1e340358335062a 0x119c20584430892 0xebc0b5879d08d2) (w 0x1de403286930012 0x7ac3da804309d2 0xa2c15282950cf2 0x1a4010871d0526)) (q (w 0x1cd4163827e80cb 0xbf44cb82f9042e 0x5ac032860b0b7a 0x1ed41d782950cf2) (w 0xa4c14582a503ba 0x19603e80210e3a 0x1542034c0c30aa1 0x119c1ce8a59009e))) (q (q (w 0xea427187b080d7 0x1d743cd841500d6 0xa5433c816b0dc6 0x1ed41d780210e3a) (w 0x1e34245899080d7 0xe9c52a84490b86 0x31403587cb08ca 0x1ad41f7815102a6)) (q (w 0x1d743cd84af0ede 0x15d403883af02d6 0x16ec40285b51076 0x1ed403f860f0122) (w 0x8438e82950cf2 0x93c097406b80ca 0x4bc03f860e825f 0x1a4c39a82c703b6)))) (q (q (q (w 0x1ac456899705f2 0x5ac149828b054a 0x8438e82950cf2 0x1ae03287b5075e) (w 0xa940ed822904fd 0x1c7403582930516 0x96c1f0407f8042 0x1c7430781a90516)) (q (w 0x7fc10a412f8042 0x6a409781db00fe 0xa4c14582a50c1e 0x1ac03280210e3a) (w 0x264422c886e80ff 0x1de43d887ad105e 0x13a427184e70b6e 0x19e41d782c71296))) (q (q (w 0x1ed4010871d052a 0x272a097c07f0016 0x1c743b7899108b2 0x5ac3bc800b0042) (w 0x1ed41d782950cf2 0x8438e84e900fe 0x1cd20eec5bb100a 0xbf44cb821704fe)) (q (w 0x5ac27187b103ba 0x8438e82950cf2 0x4bc03587b5075e 0x4244c8878c80d7) (w 0xf840d587790d6a 0x16a415582af047e 0x1cd416689970b6a 0x2c03581cf03b6))))) (q (q (q (q (w 0xa943da806500fe 0x19e40b582930516 0xebc010871d052a 0x1ae08a8a1680cb) (w 0x37c35a825f1095 0xbcc010871d0182 0x58c35a407f875e 0x7764ac8152825f)) (q (w 0x1ad403283190e05 0x9fe09783ae84b7 0x1dba141c4e10ef1 0x9fc35a835f051a) (w 0x1ec403287030182 0x6ea141c77f0506 0x19438184150826 0x3ac13188f08377))) (q (q (w 0x119422787b48633 0x96c0a985750c02 0xdf613f86b50182 0x1e6c03f831905f1) (w 0x19438183af0dc6 0x1c7414180df0cf2 0x16d42bc85690042 0x30412d81530aea)) (q (w 0x1dba03fc6b504fe 0xdf403f85c9074e 0x1e6c234846506f6 0x54c2ba86010eba) (w 0x1ad413f80c104b6 0xc661d2876e80ff 0x119c1bc839d0edd 0x18042bd85dd0632)))) (q (q (q (w 0x30412d81530aea 0xbe425186b504fe 0x16d403f81bb043a 0x19e412d81530aea) (w 0x1d743cd828301be 0xebc010871d0dc6 0x9fc06080650e06 0xbf41d7407f8d6a)) (q (w 0x11a430585bd04b7 0x3bc19f803884ff 0x159406a82f904c6 0x1514003855d11ce) (w 0x254511801f009e 0x29c41da839d02a2 0x9fc10e876f00f6 0x16f43ec856b1076))) (q (q (w 0x1e6c234860b0c02 0xebc01086e30eba 0x1ed2003c0650e06 0xe8201cc3af05aa) (w 0x296424a8465107a 0x13c10982df0346 0x292c2a7804d01f2 0x29c404a85a300f6)) (q (w 0x3562c685530fb2 0x73c15482c10e69 0x239c06a801d0426 0xbe4163803911e2) (w 0x84371875d0f36 0x87400383a700f6 0x168c07b83af0432 0x19438187d914e2))))))) (q (q (q (q (q (q (w 0xb404440398ede 0x1b42038335004e 0x1a4c1458539054a 0x12c425982f9024e) (w 0x1fc1d780210e3a 0xb610b84e10ef2 0x8144c482c10c91 0x1e7440c8afb09b2)) (q (w 0x1c74145877900ca 0x356149807f0042 0x1c74270802d09f2 0x119407b82170042) (w 0x1c1d180390c16 0xe8429c895a805b 0x13e4258838f06b6 0x13843bc807f0f3a))) (q (q (w 0x13dc06a4039842e 0x1124349878d0072 0x1194010871d1376 0x20ec40287b509c2) (w 0x3dc01685b50b76 0x194381807b0746 0xbe2016c0070ede 0x1ed452c80398fea)) (q (w 0x15d42da860108ca 0x1e6c10e802d02a2 0x1ec1d786e30eba 0x1dbc1d380650e06) (w 0x1342a8402d800e 0x8441078095003a 0x15d43e48a7102a2 0x29643da401d80f6)))) (q (q (q (w 0x1e6c12d85b5003a 0x19438186e30eba 0xb4003876f074e 0x1ad41d7802d0c0e) (w 0xb61aa808c800f 0xb401489930669 0xa2c14a82a51166 0xa4c03f82f3080e)) (q (w 0xebc10b80210e3a 0x1c205835f0efe 0x6ec14a86788053 0x1c010871d0052) (w 0x1fc1f484028043 0x841af877f0816 0xbb45464021800e 0xd7c3bf840b075e))) (q (q (w 0x1ad4032870300f6 0x1e3422484668053 0x100c17683bf0c02 0x194381807b00fe) (w 0x841d183b10f6a 0x102c1af877f0ede 0x1e3ce86b5000e 0x9fa010c83d08cd)) (q (w 0x1c0c00387b10686 0x1c3d8831100ca 0xd0c1d48028805b 0x19438180070f62) (w 0xebc097876f005a 0x3d43dc808e800f 0xb61d4883e8053 0x10b2032c2d91481))))) (q (q (q (q (w 0x1904442407f8892 0x93c05282c4811b 0x45c054837081ab 0x3d6163841681df) (w 0xe7207cc8410859 0xfdc1f241278bb2 0x6ee2fb8432825f 0xaba107c26904b1)) (q (w 0xf3a0f7c1f503de 0x1f941ce41f593b2 0x1a341138728849f 0x9662218466844f) (w 0x24ea12dc15f1485 0x4341e842638442 0xa0e0af88a084ff 0xba417c815b0d11))) (q (q (w 0xfe40a742a5858e 0xb7e07e88d48553 0x1a2c14e81670cd9 0x1a9c0ae868a853b) (w 0x26d43364287850e 0xb9414e4297852e 0xa5c2be823705fe 0x294c0ab82871006)) (q (w 0x24e37e8092846f 0xa1e3bd852f0e31 0x2a8214bc4cb0f01 0x8dc3b0829d80f6) (w 0x26bc20286a70e1e 0xc4627489ae85db 0x23ea18cc29f0e79 0x1d84538857b10b2)))) (q (q (q (w 0x8dc270877d052e 0x13a400d82a10196 0x1a9c4d782ed0e7a 0x1dec27289ae852f) (w 0x88418c4297852e 0xa5c00d84e10efa 0xbb64d784e9135e 0x32c3b08b011479)) (q (w 0x214415086a70d16 0xa5c11b82210e7a 0x15f443183110036 0x191a14bc2ed135e) (w 0x2994126819104e2 0x169c18882971252 0x1f4214bc70f072a 0xbb611087df00f6))) (q (q (w 0x191a18cc4491395 0x64426f89bf04ea 0x103c2e54275849a 0x70c55a433f881a) (w 0x273c21e434385fe 0xb742a643558872 0x20a41d042dd85b6 0xdee0ad864486bf)) (q (w 0xdf60d282710f4d 0x1e2c57b89951349 0x11dc3b687ab1126 0x22b42da881509ce) (w 0x6ac15a86b302b6 0x1a4417187490f66 0x2bda15ac37d05d2 0xdf40fd82b5111e)))))) (q (q (q (q (q (w 0x6ac57b42b58356 0x44431441ab8166 0x76c0d5437d821a 0xa2c3d341ab856a) (w 0x2bda0d2c1a50356 0x6960d2888d09d2 0x1e9a0d5c2c71245 0xbe215ac28b0526)) (q (w 0x3dc0af83958f7a 0xaf416286b3058e 0x76c0d282810182 0x19dc1478749056a) (w 0x38c31441a5852a 0x149c3be42b581c2 0x836110820c8743 0x29da1d7c3b70865))) (q (q (w 0x49c27943cf8aaa 0xf861c28942824f 0x3c08b869906e1 0xf3e1e78a4087ef) (w 0x4fa20bc16d1399 0x25243b84459821a 0x1abc0b086728947 0x12ce1108872895f)) (q (w 0x1d8225ac527000d 0x149c39e44b98a4e 0x262421180e689a3 0x108e16c81c881cf) (w 0x28fa050c0a10ed9 0xfaa26cca711086 0x13be0ab8ab10222 0x13de08c81110b2d)))) (q (q (q (w 0x26ea213c295084d 0xfcc1cf45098f9a 0x14ce1ae824e87e7 0x15d407e82a91279) (w 0x13944e142a9902a 0x16dc41785430552 0x2a5229cc44d0b6a 0x9c44ea454f89c2)) (q (w 0x89c07b825107fe 0x153c2da85751142 0x1964342867d0192 0xfbc0ac8b070d02) (w 0x56621484b50a5e 0x1abc16c84e10a71 0x14ac2da82a90d42 0x32401b80ec844f))) (q (q (w 0x23dc14a840b0cce 0x13943a384cb0e92 0x147424086370b0a 0xe0c1ee82670a2e) (w 0x4ac2a1854103ee 0x1ce4362844d025a 0x1d2201bc0fd0e82 0x138428b8747129e)) (q (w 0x2b4590851308e2 0x9441ff8137023a 0xdc16382d30e42 0xaa42b3856f0c96) (w 0x22b438486a10e8a 0x14bc092844d044e 0x10a42958527096a 0x132c2708748806f))))) (q (q (q (q (w 0x3b4272874681db 0x1d12076c52b0e8a 0x4ae295812589ca 0x24dc1a882e90165) (w 0x4b63a182930516 0x4340e789c107a1 0x9441f783ff0166 0xb9c1a541f7896a)) (q (w 0x2ba433342278c8e 0x7dc31282950fb2 0xa4c11382e907fe 0x29ac3908251025a) (w 0x1a84076812b0e8e 0x14bc1f786850e12 0x3b601b8429096a 0x1f643ef814f0d65))) (q (q (w 0x27f43b6412b8b7a 0x11b405981cf13f2 0x10a412883ef07a2 0x4b625a83ff021a) (w 0x1eac35887bd0fbd 0x3040958625025a 0x13840c181ad111a 0x4340ed83d10036)) (q (w 0xffc09b80b301ee 0x10a41f782e9084a 0x562095c4b504a2 0x4ac274801b052a) (w 0x9fa095c0ed006e 0xba421283ff017e 0x12d412883ef160e 0x4ae01b84290256)))) (q (q (q (w 0x10bc26585d506c9 0xfc413285c5085a 0x272c1d583ad081a 0x182c32a846708ca) (w 0x1c4c38585270bfa 0x1c32096c4490a5e 0x3dc440801b147a 0x1c6c09687d9029e)) (q (w 0x64c0c684b509c2 0xba41f789af0d3a 0x4ac22480370d02 0x8744c641598a5e) (w 0x2204470854d0036 0x13c07b85bd0a8a 0x22d448788c30c16 0x3341fa80d107f2))) (q (q (w 0x12d4076844902b2 0x1a740f58193031a 0xba438986bd0e16 0xdc297812b0d02) (w 0x4ae1f78310806f 0x4b6110898d0259 0x4b40acc4e10e35 0xfbc4d7812b0036)) (q (w 0xa4c0d9412b8a5e 0x94446286e50912 0x217c513412d943e 0x4b409541b3837e) (w 0x10a425a83ef006e 0x182c18c403781da 0x6c1108725131a 0x1cbc270873309d2)))))))) (q (q (q (q (q (q (q (w 0xde07680370a56 0x1ea42958a6b0d5d 0x1b3a076c52b0ee6 0xab4095cb470a06) (w 0x15dc2d58841105e 0x4b622487e70212 0x7f455a83b109f1 0x14d437287670166)) (q (w 0x63413a89bf0a22 0xeea0c6c4e304a2 0x63416382e915b6 0x1dc414a866b02d6) (w 0x144428b828f0e76 0x28a20c6c251137e 0x9d40c681f78526 0xc4446418d89c6))) (q (q (w 0xac57640318066 0x3540fd8a008057 0x6cc501858a83fb 0x6fc128888f03f6) (w 0x28040bf41b384e2 0x293c45141fb8166 0x3c06a80a903fa 0xa140d983fe81ab)) (q (w 0x127c2d241b384a2 0xa140d98b2108ee 0x356128800b01aa 0x19ac3b080f3005d) (w 0x53c04280c3019a 0x16542a586a502b6 0x1f241068a570092 0x7fc2da86890aea)))) (q (q (q (w 0xbdc0f582e90406 0x8841638a030e0a 0x1db439d80b304d2 0x12dc262874f0d96) (w 0x214c0468009002e 0x6c44180bf004a 0xa9c1478477093e 0xa140df8199031a)) (q (w 0xbe0d980f704a2 0x101c1e884370cfd 0x35415b82050a6e 0x6b401888a30366) (w 0x14441398489001a 0x1261288285037e 0x34024842509d5 0x122414281bf035a))) (q (q (w 0x126128851104e6 0x1a24046c23d0d49 0x4643b1873b0ee2 0xa3c024817d0222) (w 0xa140d980d5031a 0x144428b88a3076e 0x1dc2024c251005e 0x2a5c3448763011a)) (q (w 0x1240d4873b038a 0x228c28883b70a2e 0xa3c14281b3005e 0x16d4152402f84a2) (w 0x1a940ad814f0aea 0x275407b873b0d12 0xa3c0c8825105d2 0x9c40fb40498182))))) (q (q (q (q (w 0x289a024c02f0092 0x19343b382730526 0x124059825103b6 0x57c3e18282811b) (w 0x1a9433587610442 0x23400d876d0e76 0x3dc0fd80db01c6 0xbc02483ff026e)) (q (w 0x2122017c28f031a 0x84a024c31f1312 0x128405f408d8fe2 0x2b0a066c995078e) (w 0x58c3a640f38442 0x5f6005883482b7 0x7ea0fbc00b1321 0x113407f41fb826e))) (q (q (w 0x3be00780ee81ff 0x2cca0fec4211415 0x12ac0a942038232 0x8f62658980844f) (w 0xdba133c9dd0d5d 0x3b454f4269870a 0x9ce31e851281db 0x9d607180e10315)) (q (w 0x10ba13fc51f0931 0x20743f442a58dba 0x31c38842a9859a 0x1440a442b78cde) (w 0x50a028c123023e 0x2174217411f90aa 0xc4608489fa8293 0xd461e582550a29)))) (q (q (q (w 0x48a1acc3590fad 0x278c3c7405780ae 0x1dc43d984a30247 0x55c0a28ab086cb) (w 0x15dc30f89fc86df 0x3dc0b68a928707 0xf760e68152870b 0x136a1f8c0c70089)) (q (w 0x16f43ef43f98f8e 0x1acc03d876c886f 0x2c606c80b0889b 0x211c34182d90e6d) (w 0x146028814285b3 0x2b8a24ccaa30ec5 0x127e27a84f10752 0x78e0f1828f052d))) (q (q (w 0x1286232886508c5 0x128e3a483a90e75 0x1cca255c36d12d5 0x60c28a44b58752) (w 0x100c21e895f014a 0x2c341e388e906da 0x11a41d38a58898b 0xda44c444f988ca)) (q (w 0x265405f84c50a07 0x10f407b82ad047e 0x14461e38793161a 0x29c0c089891415) (w 0x21c451c889f06da 0x2fc11f82ad01ee 0x150428b850f0a26 0x1e4c1e385110886)))))) (q (q (q (q (q (w 0x2ca288c82f0b56 0x11620f4c13703d2 0x6f42a14459816a 0x1a24165873a837b) (w 0x14d602d83968a3b 0x13ca29cca9b0e21 0x102c585454b8442 0x157643880228a9f)) (q (w 0x264a2b0c00b12ed 0x9341a1456589f6 0x2c82126c2bf0582 0xf1c34a434388e2) (w 0x10ce08484328acf 0x1f022b5c1630d65 0x24fa2b7c9970f76 0x3b40f145718016))) (q (q (w 0x2b405481b281db 0x2a612888a307a2 0xf463ef880713d9 0x1aba2b9c0c71199) (w 0x52a2bec52d02ba 0x1e4c4bd841d137e 0xc5422f4581878e 0x16041e388e30626)) (q (w 0x72c28886028b0b 0x102c3d484650397 0x1604347857d0b0a 0x110c270852d054e) (w 0x1c13b852f052e 0x14bc14b80230a52 0x144613b8529000e 0x1d1440a82cd064d)))) (q (q (q (w 0x11241ae829f085a 0x145c2908b4f146e 0x52c55683b7078e 0x1ea426f89bf1696) (w 0x1da41538529000e 0x138413b852f052e 0x8cc5ac414b8a5a 0x3fc487868f02ae)) (q (w 0xf1c5a7844906ba 0x10842058769076e 0xa5c29480070f52 0x6c0e9852d0a5e) (w 0x9dc26f8b4b09c6 0x29c2b040ff89c2 0x3fc119c9850a2a 0x1c2978297137e))) (q (q (w 0x9dc27082a70a52 0xc9e29684ae81ff 0x2c620a5c0ff0295 0x1384290c4af0542) (w 0x9ec0bc457d8a5a 0x1d5c3478019039a 0x14b435786d90f22 0x8d403683de82f3)) (q (w 0x1abc0e6815100e2 0x15f4150874502f2 0x1384296814b0f52 0x4244928b4e8297) (w 0x14b4357814b01ee 0x1c13b852f052e 0x52e28884e10a52 0x3fc11984c5017d))))) (q (q (q (q (w 0x1c2978297078e 0x138413b82a70a52 0x137c5a540ff8a22 0x112435780c71456) (w 0x52c56980ff169e 0x1da413b87a90afa 0x238a07fc52d09c2 0x52e18a84190782)) (q (w 0xec20bccb3d11c5 0x13843c980ff0296 0x9dc29782970a5a 0x118a07fc529000e) (w 0x2c3422184570396 0x102c4c483690f52 0x14b43b483a90f26 0x8cc05f80ff135a))) (q (q (w 0x14a400382a7078e 0x72e13b852f052e 0x15744e5835b1191 0x183406c810f095e) (w 0x110c189845f0956 0x282c26288e30642 0x2fc0e586331042 0xa9c3b482330752)) (q (w 0xa5c1e380ff135a 0x14a400382770a5e 0x14bc14b814b0a5a 0x72e294800704ee) (w 0x205430085211395 0x26b422486af168e 0x1ea43b48b4f01fe 0x8ce13b852d0396)))) (q (q (q (w 0x30435785210089 0x2d3c11983b70806 0x14bc14b81cb0f52 0x9dc07f89ad0752) (w 0x1aba119c52d0ed2 0x2d3c2108ad307e2 0x3fc4d683a90396 0x14bc14b82330ed2)) (q (w 0xc9a0e5c52d04ee 0x9dc29782970842 0x8d40e585b0846b 0x1b1a0e5c2770466) (w 0x17fc2d98015008e 0xd5200ac81f0c52 0x9fc2004233878e 0x255a11ac989063e))) (q (q (w 0x841ce427f85ca 0x110421e835b0886 0x180412c84388043 0x544127857506b6) (w 0x116a010c02101ee 0x13a4377406980d2 0x3843634259851e 0xb02193c28f01c6)) (q (w 0xd6c0e7843f01ea 0x3d626588af097a 0x115c22a89891339 0xf7e4ca800686ab) (w 0xa7c42882991441 0x106625d800687e3 0x246222ac515000d 0x158400344af851e))))))) (q (q (q (q (q (q (w 0xfc40b089e68977 0x1eaa1f8cad910a2 0xb3415644bd86ba 0xb9c50145118212) (w 0x148613c82b08a2b 0x1a1e3c3c7000d 0x143c00342498492 0x144e28980068a1f)) (q (w 0x1a238c471000d 0x13ec0cb45618fda 0x14362868006832f 0x1a283c507000d) (w 0xf1400343c18782 0xf361e68006878b 0x1a1e5c3cb000d 0x944003450b8a16))) (q (q (w 0x147e28f800684a3 0x1a12ac255000d 0x13ec23a457d90e2 0x160627d888a88eb) (w 0x1a2c2c8a3000d 0x229c003458b912a 0x165644680068b1f 0x254a2cdc907000d)) (q (w 0x1b8400345a789f6 0x176641080068b87 0x1a2f1c6ed000d 0xf9c00345e78df2) (w 0x17be4cc800687cf 0x260a137c26f000d 0xd400345f389f6 0x17de4948006806b)))) (q (q (q (w 0x1a2ffc4fb1341 0x1aec00346079236 0x185650580068c1f 0x1a313ca09000d) (w 0x2cc0034637918a 0xf8e27d83e28167 0x1a239c473000d 0x28ec0034425884a)) (q (w 0x191651c80068c83 0x1a2c1c4fb0b05 0x157c00345c18b82 0x191e27d87788abf) (w 0x1a324c4fb15f1 0x94c00345a58b4a 0x1936469800684a7 0x1a1e9c4fb07a5))) (q (q (w 0x13ec26b46599656 0x19b6590800689af 0x1a011c023000d 0x1bfc003467992fe) (w 0x1a0e4a680068cff 0x1a345cb0d000d 0x27d40034137826e 0x1a4e44080068d1b)) (q (w 0xfa234ac99d000d 0x13ec44843e989f6 0x1ad644780068d33 0x7d2107c4fb041d) (w 0xffc00341f589f6 0xbe017800687ff 0x1a0c6c18d000d 0x7ec00341b38366))))) (q (q (q (q (w 0x336066800683f7 0x1a0fec1fd000d 0xac00340d581aa 0x1aee3d080068057) (w 0x1a018c031000d 0x131400346c991ba 0x15762ae8006898b 0x1a126c24d000d)) (q (w 0x12ac00341e983d2 0xd461a880068957 0x1a154c2a9000d 0xd0c00342338466) (w 0x8d611a80068687 0x1a27dc4fb0ae1 0x1ae4003427384e6 0x18ce31980068ae3))) (q (q (w 0x1a0a5c14b000d 0x159c00340a98152 0x1e1aa80068acf 0xdc21aac7e30e65) (w 0x8a40084371878e 0xea4465422d845a 0x27e40e7820e8d73 0x13a455d420f89fa)) (q (w 0x1c64107894e8dbb 0x2aea107cabb09ca 0xa7c170415982b2 0x564032820f0e12) (w 0x180c2de861d105e 0x114c4dd860b0c02 0x108433181670e3e 0x1b7400d86810816)))) (q (q (q (w 0x1404588869c80cb 0x114c30589630ab2 0x59c38f82d31376 0x19438386810816) (w 0x194210866280cb 0x194293829680cb 0x198c150870880cb 0x22e20b3c16102c6)) (q (w 0xbba107ca730822 0x59c34e42e183fe 0x132c1ae812682cf 0xbbe11f8512824f) (w 0x932370c92d0b6d 0x23d2126c16f05ca 0x19121d9c4b10766 0x17bc1ef866d014e))) (q (q (w 0x227c38a8988814f 0x29d404444b1878e 0x17be38a83a90e36 0x59c2f788c908cd) (w 0xd34386805b00aa 0x18542ec86bf0642 0x110c1ad86410962 0x10f42be889f063e)) (q (w 0x95413783c70b16 0x1c5405f80a707be 0x1c7c47289ba80ab 0x10f434080f70d3a) (w 0x1024060816713ae 0x29c2ec840b078e 0x285402a44b18e2a 0x262430a86950d7e)))))) (q (q (q (q (q (w 0xf7c12a83c7113e 0x5ca02ac715014e 0x9c04380891232 0x54406080710812) (w 0x15d434e8167029e 0x7f420584650c02 0x181c1c683930c2a 0x3dc08a811908be)) (q (w 0x9bc1e3816700aa 0x170c2218715014e 0xe2c2f788ca80ab 0xf9c3e9831f0e1a) (w 0x185419880270816 0x46419086070ace 0x1a2c21e84b106b6 0xf7c13780a700aa))) (q (q (w 0x1561e3871502ce 0x10241998503017d 0x1a2c02a83c70e2a 0x1c5428141738c2a) (w 0x27ba12ac6150d16 0x95405f870d09c2 0x1a740a785750c02 0x185420581730182)) (q (w 0x10f407b805502ce 0x127419a4173878e 0x29420486330692 0x10f402f81730d7e) (w 0x17e02a83c70d16 0x258c156851705dd 0x1c7c0b3870705a6 0x1bac27380be82e7)))) (q (q (q (w 0xc84016889b0666 0x25c426a870d02ce 0x179c08c81830d3a 0x1a042ae80f702e6) (w 0x1541e3897b0d36 0x182c2ac83a90886 0x1c3438a805f13da 0x1c6c20e81670816)) (q (w 0x1a720b9c055137e 0x11dc38d86eb147a 0x18cc060870d137e 0x15402f844302e6) (w 0x245c50c405582ce 0x2aea02fc709053e 0x85c02f417389ca 0x1c6442c88730966))) (q (q (w 0xea44f681730c0a 0x59c20581590e1a 0x1b7438f86eb00ca 0xb6443a874c80bf) (w 0x64c2928a3680cb 0x5662748195031e 0x5ce29284e10f25 0x6540c784e116ed)) (q (w 0x18dc38a82558326 0x5ce244848302e6 0x65435d825704d9 0x16d44a5867084af) (w 0x8fc1bf85a9052a 0xd2c16686bb04ae 0x1cb40c98195031e 0x13843ca8a370a4a))))) (q (q (q (q (w 0x5cc271801b09be 0x64c0ca818f0dd2 0xbbe07184fa82e7 0x189c33886210f09) (w 0xea426684270842 0x120c12b84e50ece 0x1ba43968489062e 0x63c1a5801b0442)) (q (w 0x5cc3cc8193032a 0x16ec0b588d084af 0x102c17b86710ece 0x14a438a8581052a) (w 0xc7400d822104ae 0xb340b98799090a 0x6540c7834b0dd2 0x95e273872d0326))) (q (q (w 0x21bc17bcb650ca9 0x1e1422486ad062f 0x28dc29587770c4e 0x5cc3cc84890906) (w 0x63c1a586e9059a 0x1e543968193032a 0xc76274815904ae 0xc7400d86ad008d)) (q (w 0x1cb437482570f2a 0x63c1a5875508f2 0x5cc3cc8193032a 0x1f7c2aa84b284af) (w 0x63c1a586e9063b 0x5cc3cc8193032a 0xea427287950d5a 0x18dc29287930ece)))) (q (q (q (w 0x1e6412b84890906 0x132c53c433182e6 0x1d9c37487950892 0x189c35684e50f0a) (w 0x14bc29687770f26 0x6c19887150a52 0x63c1a584890906 0x5cc3cc8193032a)) (q (w 0x14b4274879282e7 0x5cc0ac86370e2a 0x56612b84890906 0x102c1ae890508c5) (w 0x291c3ca83a90892 0x189c01a87670f0a 0x14bc1368777076e 0x1c5424484830a52))) (q (q (w 0x63c3748159051e 0x9543cc81950326 0xd60ac828f0e2a 0x119a0acc2e505fd) (w 0x4240dd4173920a 0x5b41f5418f8f82 0x19416c87208327 0x1e3c0c7873680cb)) (q (w 0x6560e5813c831f 0x1d24390823d0e99 0xff20ddc6850e8e 0x1c7a12ac4690bd6) (w 0x59c3888707008a 0xa8407242578d3a 0xd44c489c484db 0xc7e01a831e85b3))))))))) (q (q (q (q (q (q (q (q (w 0x4a198c0350f8d 0xd40084013806a 0x3601a800c8023 0x25ea1a4c0351311) (w 0xd4321434b806a 0xe4e01a89508717 0xaea123c035048d 0xd432242bb806a)) (q (w 0xfae01a8a2687cf 0x19621c7c035071d 0xd43494427806a 0x11de01a8a7488c7) (w 0xec223cc0350d29 0xd401443b1806a 0x1ae01a806a8053 0x2812241c03512e5))) (q (q (w 0xd40734485806a 0x12601a804881cf 0x8d21acc03506b1 0xd40034235806a) (w 0x8b601a822c800f 0xfe2126c0350499 0xd405343f9806a 0x29e2978296806b)) (q (w 0xf7a244c3c7052d 0xe42e544b1817e 0x1d7a26ac21d0b6a 0x167430f84fb915e) (w 0x12281c3070606 0x54c278827d0922 0x189430e87d90c56 0x8443af84cb115e)))) (q (q (q (w 0xc2c18383030a06 0x1a8a184c30d0612 0xc0c219430b947e 0xc0c03f430d860a) (w 0xc2c3a7407f860a 0x10ce29687568617 0x139421944f189c2 0x176c30f88af0eb2)) (q (w 0x13c43ad83070606 0x1d7c18183010616 0x17743db430b8de2 0x177c3db874e8867) (w 0x139c3ac88af0c46 0xc1c18183010ebe 0xc2e18584f10eb6 0x176c30f830709f5))) (q (q (w 0x13c618083030f6e 0x1d621e2c3c50d91 0x1d5c3a784f109ca 0x13c63ad87510a56) (w 0x1a8c3918ac90d0d 0x16cc06085710956 0x1c2c0fb83c7131e 0x5ac35c45038616)) (q (w 0x18540fe840b0cd2 0xa3c39c83030602 0x1d6c278830b0e16 0x13ee27d87588aab) (w 0x1f6427883070a06 0x1edc2ed861f0bc2 0x1554180875b0606 0x13c427284fa89e3))))) (q (q (q (q (w 0x1edc2ed861f060e 0x1d3c180875b0606 0x13c627186f0860f 0xc0407b87ef00f6) (w 0x1a8c0b183070606 0xc2c385828f0e72 0x30426c84f089f7 0x1a8c0b184fb07ce)) (q (w 0xa3c39c83030602 0x1d3c183830b0e16 0x14ac270875689e3 0xc1e18384f10ea2) (w 0x5ce182830302e5 0x58c0c689970e45 0x1ce41818301147e 0x16f4185870b051e))) (q (q (w 0x1fc2fc85dd0bfa 0x1bc435183070ea6 0xffa03fc75f09c6 0x5ca0c6c2c701ee) (w 0x1d7c1d48ad10892 0xa3c39c8295005e 0x1fc3ad83070ea6 0x17e20b9c30b0e16)) (q (w 0xc0c180830d0866 0x5cc39183070ea6 0x1a8c03f875b0e9e 0x5ce1658b0e80ff) (w 0x1fe03f85250ead 0x263411084df0eb5 0xc0c1808a3f0bc2 0xa3c39c86a302c6)))) (q (q (q (w 0xb2e3a7830b0e16 0x1a8c0b182210611 0xc2c385828f0e72 0xc04270875a8603) (w 0xb2c3ac874f00f6 0x1bc2165c07f0d46 0x1fe03f82cb09d2 0x542165c45f1155)) (q (w 0x283a180c075020e 0x118a061c07f0186 0x124c4fe43038a2a 0x17e42ee87d5147e) (w 0x22fc3a6430586ba 0x1d143508109060a 0x173a182c35d03a6 0x25400f833d009e))) (q (q (w 0x2444146802d1176 0x13e03f83a900f6 0x2932183c2930019 0x36006802b0386) (w 0x20dc0af80c10729 0x182436382950cbe 0xa3c088810d01ee 0x4d417382e9001a)) (q (w 0x3605982c70262 0x29c2098c229138d 0x1ec2ba883b06be 0x8a61df831e826b) (w 0x46e21f89030235 0x53a05bc3c3016d 0x230a184c1091152 0xdc3d9430b8892)))))) (q (q (q (q (q (w 0x19da179c77d05e6 0xa2c183430d8842 0x17841f98468860f 0xc8e03f832286bf) (w 0x181c1ef864d1001 0x94c0c043c38ac2 0xf0c0f1805507be 0x94e29585250a5a)) (q (w 0x13a400d81610bd1 0x1db433c86b30cee 0x161c4808b0a8787 0x17340b083810892) (w 0x28fc4868339065a 0x1804274801b089a 0x15ec2ba88410bba 0xd743d983c30aee))) (q (q (w 0x37433b86b30eda 0x122c3c583ef0f2e 0x1fc27287ab002e 0x243c21086d68673) (w 0x25bc3d9840b0892 0xccc19c8409076e 0x13943d5878b06ba 0x2c2c3d943398eda)) (q (w 0x17a41e1c5750c02 0x2b2c3b6878b07e7 0x10ce00d84210816 0x22dc348837d0499) (w 0x1eac21986b3089a 0x6c19c878b09ca 0x58c1f944338eda 0x1d2420584210d66)))) (q (q (q (w 0x1d221f9c01b0f16 0xa2c00944f18ad6 0x7840f386290526 0x140e272899e89f7) (w 0xf1c3c5830b0f65 0x102407b840b076e 0xc407181b3080e 0xc2e28184e5135a)) (q (w 0x140e08b81190c51 0x258c28b85010a25 0x110c3d9801905a6 0x102c1a483690236) (w 0x1e5c36f800f0806 0x1ccc05680ab014a 0x43c348815d022e 0xd0a08dc07f0d66))) (q (q (w 0x46c3be89a50a4e 0x140656e84648237 0xdea28ac5750c02 0x182c280437b8b7a) (w 0x1c6c147874906f6 0x57408b8733018e 0xdee359810f0d22 0x102c1bd8515029d)) (q (w 0x2b405280f70806 0x1acc087869102ba 0x1d241aa825a86f7 0x1b7c00c87b28a03) (w 0x90c34886b30f2e 0x1fc08b810f0e66 0x113455e40198e36 0x2b0c15785ad0aae))))) (q (q (q (q (w 0x1ccc35980f70686 0x10408b83550d22 0x10600d810f0e92 0x1df41bd830d0805) (w 0x10405680a50a4e 0x193408d80be8083 0x46e4d687a50a4a 0x576348815d0d65)) (q (w 0x1df41bd830d0c65 0xa3c38d80a50a5e 0x90e147871b0a52 0x1df4186c4210c65) (w 0x1c6c28086770a5e 0x90c020882d0032 0x45c05580a501ee 0x66087811b0d66))) (q (q (w 0xdca020c2950ced 0x227c22080ab88e2 0x6400783cd0c9a 0xf2415a83928237) (w 0x46c29382438efa 0x46e00c800f0e36 0xd42be889f0155 0x14bc294877d079a)) (q (w 0x64007811b04ee 0x26b44cf84268157 0x1c6a08dc019134a 0x90e29485270486) (w 0x90a055c0ab0235 0x90e08d8019001e 0x1df21a1c1a50c9d 0xd0c38d852f06e2)))) (q (q (q (w 0x15841e6845508e2 0x64007800b0486 0x128200cc0ab0236 0x36415d40ab9606) (w 0x2b2440d81728237 0x90e22488fc82e7 0xaee402854f0805 0xb1c166868d0e65)) (q (w 0x2a0414787490016 0xd0e14787490f66 0xf5c2ac82450559 0x2c2c4ed88c30c16) (w 0x1ccc3d983430892 0x643c5809101aa 0xa3c3a4816304ee 0xd0e2f1840b0d66))) (q (q (w 0x1df458183c30505 0x58c14a86770686 0x643c5828f0e92 0x14bc3be42838d66) (w 0x100a1a1c2830e36 0xddc218435581b2 0x25c42bb85e51082 0x1054224814f123e)) (q (w 0x19dc3d981610826 0x102c20180c101b2 0x1acc3c587970122 0x641a183cb07de) (w 0x31c1e1814e8123 0x10841aa437382c2 0xf2c04883730cee 0x1e2c141871b0686))))))) (q (q (q (q (q (q (w 0x2c2048c6b30032 0x1fc0e842838796 0xd0e03f855083a3 0x17221b9c07f0b89) (w 0x1fc368437780fe 0xe4e03f85ca86f7 0x15121e1c07f0b0d 0x1fc2a443cd80fe)) (q (w 0x99603f826487af 0x23aa213c07f0901 0x1fc46c443180fe 0x81e03f82068903) (w 0x249a0cec07f0339 0x1fc52a44a180fe 0x145603f8a588a03 0x292a023c07f008d))) (q (q (w 0x1fc22d454580fe 0x7603f801c88b7 0xcfa2a4c07f0be1 0x1fc27c433f80fe) (w 0x1a603f806889f3 0x1d2203fc07f09a9 0x14bc38d828f05e6 0x2872179c2a70efa)) (q (w 0xb1c17c874905c6 0x14ec283840089ab 0xa3c24e84970866 0xd7409a86b28867) (w 0x1db400d842907e6 0x1d2417c8a810d1a 0x11c43d584d50866 0x1aca09ac4290672)))) (q (q (q (w 0x60c2d2858f1262 0x26b405f817d0616 0x6343674135826a 0x18dc1db8517085e) (w 0x1eaa0c6c4490b0a 0x1d22185c35d09ca 0xb743fa8691049a 0x5ec0db86130b7e)) (q (w 0x73c0ef84c107d6 0x1eac16086df0f2e 0x3dc18584e50c3a 0x145c36782c7117e) (w 0xc2c48783b70a1e 0x14b419c86290eda 0xd440c6871b135a 0x112421481350bee))) (q (q (w 0x205430587d90b7a 0x2c2c301882f0c02 0x26b209ac2f30f66 0x4d40d2818d89d2) (w 0x6de14c8ade826b 0x2482126c28f1359 0x39422687b30892 0x1db41a887ab06ba)) (q (w 0x10cc27283390036 0x4d4581824d09d2 0xb8c17f82a102ae 0x1e9a126c28f0852) (w 0x93614c824d053e 0x4d40ab815902b9 0x5660db824d0816 0x11241dd82c7057d))))) (q (q (q (q (w 0x22c428987b30a2e 0xdf40ac8acb0e92 0x13ec25e41b791d2 0xbc35a801b09b2) (w 0x3041be81b7034a 0x100420188e90642 0x6de35981591596 0x29c41ae80f90aed)) (q (w 0x38c27d86b30f56 0x3e60d2801b0182 0x101c02e8033106d 0xedc07c81b3050a) (w 0xce01782510796 0x157c34885b71159 0x1ad416380f7001a 0x1ecc22480330166))) (q (q (w 0x2b2c205874904a2 0x75a019cb0302b2 0x252c17e81ed00fe 0x20540bd85bd0c62) (w 0x10b42cc86110bfa 0xdd41ae845b06ee 0xcbc272831f0f56 0x102c36f8797080e)) (q (w 0x122c22484150826 0xedc314804301ca 0x1ecc4d683c10796 0x2b2c33b8b030066) (w 0xce415381590e92 0xcc2148b03135a 0x3435a40338eda 0x7ec0d58a70801b)))) (q (q (q (w 0x214a02ec0c101c6 0xa142038885034e 0x1d2400d815f00ba 0x26b414781a504a2) (w 0x6ca03fc6b30eda 0x17602e82f90682 0x6404887bf1505 0x3e63148561014a)) (q (w 0x3e4147800f04d9 0x140c1f340f98d66 0x69c0ac878a834f 0xb0c34540f981f2) (w 0x159c198817107c2 0xf1c20480270c2a 0x5c64dd87b282b3 0x180407c86150816))) (q (q (w 0x56433b88d50aea 0x56607c828f0e36 0x53c2ba860102e1 0x57420581590182) (w 0x24348811d0c2a 0x47607b80f90016 0x4540acc3391359 0x1acc07c828f023a)) (q (w 0xa3c0ac80f8823b 0x57606e82d882b3 0x5641e383e7113e 0xa3c07c800b023a) (w 0x227c071815c8017 0x3e600c83c707ce 0x1804075812908c9 0x23542bc85750ad2)))))) (q (q (q (q (q (w 0x3ae0b180c704b6 0x47612880e30509 0x1a4407581fd0ced 0x1d2407c80f7022a) (w 0x1c6c30a840b0016 0x1acc1e38877023a 0x23cc11681b481d7 0x100419084d90036)) (q (w 0x1acc2b580e50662 0xd6c02d86b50eda 0x110444f80c108e6 0x3ac28181a70c52) (w 0x641e3800b0e92 0x1a44163867e81d7 0xf6c00d83b90a82 0xe6c1d38549089a))) (q (q (w 0x17e440a85dd0c96 0x3a4224842d1242 0x1e5c09a80330f66 0x2c278874907de) (w 0xd7418f83750642 0x1db419a84e50f56 0x101c20183b70782 0x26b207cc0eb0f16)) (q (w 0xcbc03f8677052a 0x26b203fc40701f2 0x101c03f83390062 0x102c09a407f81d6) (w 0x13c4075878b00fe 0x2c1f9407f8016 0x3e60c6876d01d6 0x15241ea830b0859)))) (q (q (q (w 0x18041c08467074e 0x29c42bb85751082 0xfbc3cb80e90d66 0x24208ec4490182) (w 0x1acc07281b71506 0x1db43d9811d0066 0x26b419c84f1026a 0x1fc0c6801b01f2)) (q (w 0xce075878b0016 0x1134163815f00b9 0x7ec00d86770d66 0xcc0d280e301be) (w 0x2c3a4807f0eda 0xce13b81948017 0x83a02ec28f122d 0xd44d7407f82c2))) (q (q (w 0x14ac0f140919576 0x19ec269874c81d7 0x1adc0b081630c72 0x4761e3843c81f3) (w 0x1ea2094c3510069 0x108420141358a4a 0xedc063818e82b3 0x102433d86b701f2)) (q (w 0x16c44b783330842 0x143447c40f98e3e 0xb242a9415d817e 0x24ec1c985bd044a) (w 0x111424783250c16 0xea448786b913da 0x1ecc266840b02d6 0x1ea4373879f09c6))))) (q (q (q (q (w 0xdd40f5878f0246 0xedc1e3850b0626 0x183c024867b0716 0x13a40a582950526) (w 0x268c3a6824902ba 0x5763b88737051e 0x10241e3812301f1 0x1dc40ae85b10666)) (q (w 0x38c27485b081f3 0x1fba07cc4e701f2 0xe7a0aec12315de 0x168c41d8211092a) (w 0x8420afc6350c56 0x13d4248848f101a 0xa3c0ad415f82be 0x139c5b5802e82c3))) (q (q (w 0x16d42ba86b702a2 0x1ad416380f705f2 0xa3c3a681e1084a 0x16d42ba8a6882d7) (w 0x6c147874d05f2 0x64417489d501ee 0x5c6163828f04a2 0x5c60b8827116cd)) (q (w 0x1dc429582ed14dd 0xa3c3a682750f02 0x2cc0e781370036 0x5c414582930dd2) (w 0x66452e808c831b 0x2cc0e7818d0b2a 0x1d34128801b02e2 0x48c1d7408d851e)))) (q (q (q (w 0x6a4066898f0f1e 0x20542ca882d0f02 0xe542da80c10192 0x1ad416380f705f2) (w 0x19ec0ed816b057a 0xa2c14a82930dd2 0x234147874d04a2 0x1ada046c6b70ee2)) (q (w 0x542046c08d02c2 0x13415640cd9246 0x7bc2a1404d8556 0x56c35b416185a2) (w 0x5ae1d4802082b7 0x1f9a0b8c4cb14f5 0x53a0c6c449101e 0x1fea0c8c3010186))) (q (q (w 0x23843fa818903e6 0x15dc41785750b6a 0x194c1cf419582a6 0x42439041a794da) (w 0xf5c2b141ab8e7e 0x6de110801a836b 0x56a0ebc52902cd 0xa540eb41eb8892)) (q (w 0x7ce42889e683df 0xc7a107c2a107e1 0xdac1c74249865e 0x83c210825e849b) (w 0x14b414a816684db 0x25bc142cb1904be 0x1084107825f01ba 0x10ea06ec20f04be)))))))) (q (q (q (q (q (q (w 0x2c6a15fc3c9021e 0x2ac406e82bf1392 0x37c30d42bf841e 0x14942948b1902ce) (w 0x2c6c1a581130aba 0x83c558825f01ba 0xcc420b42c3857e 0xb0c06c80b50696)) (q (w 0x2ac412f82bf08ae 0x2e417042bf841e 0x64e0338193028a 0xd1c0c984350801) (w 0xc7c01f8087010a 0x16c1b589e10662 0x2ac412f815700ce 0xfc1fc42c3841e))) (q (q (w 0x47a16cc4570696 0x2c416c814304d6 0xb0c58d80b50792 0x2ac412f80dd02ae) (w 0x43c58d40b1841e 0x2ac415f80b10226 0xc7a058c0dd041e 0x277c216410f912e)) (q (w 0xd742ed88410622 0x13945aa411f8736 0x2d4c47783a3023e 0xcd41908b170162) (w 0xedc107834701ba 0x83c12f80df02b2 0x37427283348287 0x21bc3594159868e)))) (q (q (q (w 0x20bc53f81090856 0x47c2ed80ff1082 0xb340ac8b550736 0x2d4c47783a302b6) (w 0xc841078b170162 0x59a08fc14302ce 0x83c12f83bd01fe 0x56610a801a8287)) (q (w 0x286a135c29b0459 0x58c35989df0ab6 0x2d4c019815b059a 0xef40b38b170162) (w 0xedc477814304be 0x47c107826d0802 0x5040568402823f 0x105c041831f071a))) (q (q (w 0x2d406c815709b6 0x2d540f585228107 0x97c13680828287 0x50a041c20f1562) (w 0xc841a3833509ca 0x2c5c5a988ef0746 0x37408f86a10162 0x156c5aa4143841e)) (q (w 0x3c402882c709ca 0x6c038826b010a 0x17f43ec866102aa 0x55c0ad8449168e) (w 0x6ac58b8b5311de 0x47c1d887490d42 0x3740418b1b00ce 0x8c107825f1562))))) (q (q (q (q (w 0xedc20380c10162 0x72c0a1826d0802 0x50c1de816711de 0x169c107825f04da) (w 0x20e058826d0286 0x21610785251631 0x47e10781ef04bd 0x8c1e0851f07d9)) (q (w 0x2ac4041841b023e 0x20e058820f04be 0x64a0a1c0d90975 0x556047808700ae) (w 0x58e2038335069a 0x64e1e980df03ad 0x14c189803f07f2 0x108455880dd0046))) (q (q (w 0x14e107815704be 0x7d20c9c0dd0325 0x2d4237898f082e 0x2ac406e819301b2) (w 0x64e107825f0842 0x100c18f80ad1539 0x7ae06c80b508de 0x59a0c9c0b10325)) (q (w 0x19c0b180df0a5a 0x14c0c981431636 0x2c6455880b101ba 0x55c041825f0842) (w 0x19c0aa4053841e 0x20441681d68287 0x4fc13882e10116 0x55c20180ad015e)))) (q (q (q (w 0x3c029808301ba 0x108410780b501b2 0x2c418f806f0046 0x107c20b400f88de) (w 0x3c21081ea815b 0x2d406c8157015a 0x8a007c20f1562 0x50a056c0b103de)) (q (w 0x9c400840af81e2 0x21c045803d03fe 0x55c0a0805100ae 0x2c6c03380b10106) (w 0x83c55880dd001e 0x55c0574051815a 0x3c58d80b10106 0x2ac402880ad01ba))) (q (q (w 0x70c04740af841e 0x14d404540f1807a 0x3c400882e1040a 0x2bc203832f063e) (w 0x19c029808302ae 0x2b406e800f1636 0x2ac402880bb0172 0x80404f4053841e)) (q (w 0xf401f8011063e 0xdbc02b80870116 0x14405c80bb00a6 0x2ac458d8067015a) (w 0x2c406e820f02ae 0x97c210800f0106 0x16c552400f841e 0xd2c58d803f0c82)))))) (q (q (q (q (w 0x4742be889f0236 0x3740ab8115078e 0x3c1078ab104be 0x1460118144807f) (w 0x158408680b50505 0x97c00780dd1636 0x2c62029c20f1562 0x163c0b384e50a5a)) (q (w 0x83c55880530222 0xcbc58c4057801e 0xcc418f852d06b2 0x55c0478397038e) (w 0x13bc05d800d02ce 0xba41738011007a 0x44401f802306de 0x3c558805300ce))) (q (q (w 0x29f2041c20f04be 0xe8c48685db105e 0x2d4c27884870106 0x2c5c038805716aa) (w 0xdbc0ad82e9058e 0x44401f80630046 0x2ac4007805300ce 0x8e40474063841e)) (q (w 0x4401e80630762 0x13bc17482e70176 0x97c0ab802306de 0x19c0078111007e) (w 0x18e1078ab100a6 0x20e05c82e7027d 0xb1c4ef854702b5 0xd74405836f00f6)))) (q (q (q (w 0xe8c2788b170046 0x216c04382170472 0x16400d8011007a 0x2d4c0e781df03ca) (w 0x20c02b8b55007e 0x2ac4029811100ce 0x55c007820f04be 0xf4134808680b3)) (q (w 0x441748050810f 0x164031805b010e 0x44403380570106 0x3c0ab803f00a6) (w 0xfe1078ab104be 0x116458d81111521 0x3740ab806d05d2 0x83c558825f001e))) (q (q (w 0xfc14881d680a3 0x2ac408880830022 0x55c007820f04be 0x70c014401180a2) (w 0x20c0a08013007a 0x2c6c08680d9016a 0x3c06e81570022 0x1441078ab104be)) (w 0x23 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18943669410329915909079727572120764447),(2,31738066279019207557824551),(3,8523391177982414659698),(5,1080982120619196528),(6,842273747042017394),(7,14429929505),(8,14429552673),(9,98967590600851),(10,4868357718848612872058136489746464),(12,131956093378672),(13,1425454),(14,1022662088029581465168818470943),(16,66196436616743308373516302),(17,121510666362994),(18,126455515504777),(21,842273745229897842),(22,4169360520860974448654),(23,102816619053134),(24,896319142465953906),(25,15436562487),(26,8338914727845095194738),(27,7084112724291507142688),(28,1012731670813146649328397598752),(32,131953677172760),(34,37782289530698984778358806),(35,309519165923802809473635311648),(36,968390481808908423),(37,827043686533867342118183862342),(38,1414163272303001611),(39,18777475346036687685605677998520139807),(40,14429823009),(42,986406528108871734),(46,869298643206905910),(47,119309226369078),(50,105565599793213),(52,2028461336663004930983957629059078),(53,8080516178031825715357),(63,3210093800229515288601),(66,15435980833),(70,102816619135090),(72,1035952173807517878),(73,579421831705618354792619565070),(77,13577366650333239771215),(80,1080969468920078383),(81,954879131560116373),(83,14362787895),(84,8338910223695779127410),(85,871582331102155829526009708623),(89,846779546565165170),(91,64987621918987124745617555),(95,15705358563),(97,15089589791725851959306),(101,117659959230487),(102,2398346963154150572046),(106,102816619323506),(110,14429511713),(115,977393279460065414),(117,14362820711),(118,1035947775425462304),(119,1053962721878532243),(121,72544183090809514660061227),(122,7708211984171665776226566818062434),(124,7932937717442126250098),(127,16173719607),(135,968390482211733654),(142,990912328974418034),(143,942113),(144,2973983),(145,1053962167894270027),(146,129205502001216),(147,309519165923762285324668370958),(148,8338914727844826472562),(149,63145347823026137274167280543772074015),(150,309519769796236659144075239438),(151,106692315775975040398090319),(152,788225053955506311),(153,1053962164874338334),(154,15436054643),(155,846779546564911218),(156,7674696811760306995336),(157,4685689757393953241241532473016346),(158,126456320933946),(164,34155549014895488112263194),(165,126458267345010),(172,792727004046802990),(174,4746623645331245065436905028706318),(175,34155954793723862473629710),(176,114859537981668596111482906),(178,85767141990461),(179,12214255649),(180,15385665550033370071100),(181,66196436765362096076742670),(184,37783101309060160976183328),(185,2398342469450127876118),(188,1035946675981140177),(189,194621209362531),(190,8486470650642897944723),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,13578424996245335941165),(196,14905419600110310195234),(197,95117554827398),(198,37782289530698984778358798),(199,539798076754199746246133145622),(200,8296213657101981575848109505986585),(202,4561052310175672571901300630257953891300851726),(203,15705333875),(206,255045873156951779398740230154),(209,10847144912192706764806),(210,1080966727188471920),(211,100954161428939081547038734),(213,8043645209524696244251),(215,70126220951342823417364654),(216,105557411618831),(217,842273745968218226),(218,212942008510136900825406062598),(219,95665095450673),(220,986407080079843475),(221,594281948101817467360734871584),(222,37782916774041237999403034),(224,128657491050589),(226,842259452384034894),(228,309519165923766780676683456544),(229,15435522103),(230,1292601816894627872),(232,264949393471234821048244518918),(236,10994736881380184383498),(238,14508844018487257410486286),(241,14362820694),(244,70729097265501268822294642),(249,12953296926),(251,1035948325248360595),(252,86441110935733452277014553),(253,6936818045460558168178),(254,986406526162886770),(257,986391134678147211),(259,17531121683048928624328710),(262,11142342363015744405542),(263,1581089),(273,123616834470152191827386402),(275,34155069322960886986620942),(276,986406530055766216),(277,837768498281513018),(278,98967926202507),(279,106115489980573),(280,6775032974612055878588697816588302),(281,66499000721085074328666226),(282,8523364151436110266482),(283,14362001441),(285,856727051368718100774339076155),(286,37783101309046964621672477),(288,11585118260682304167978),(289,4612095889978306289696),(290,4317051569788667977746),(291,842273747646120104),(292,1040449725651321031),(294,8080597252170094690443),(295,24181431311140196295327758),(296,102816619585650),(297,1017933921571094631),(298,26599578134329821912891414),(299,8043618185728982695958),(300,127005874454574),(301,2398346975798534291481),(303,12886147105),(305,4169432579004432769056),(306,7707625168855826912316079257256008),(307,15436791838),(311,1017933926738862194),(313,1098993770282803314),(314,968374536809668746),(319,132504104689821),(322,15436611617),(323,128657223237738),(326,34155401386880458299793430),(331,14362787926),(334,23878683261842879380979743),(338,27808651527870649867649038),(340,37783138130469271665631246),(345,91280762078642418556985386),(346,8855405529915917942896),(347,8043600154838469697559),(349,129665227199459067603673120),(356,1441187618846318624),(357,8634062631376791371932),(367,10551947467966604615705),(373,27808651518886542639063071),(375,7932937721842857205875),(378,898782251622495133139798073405),(379,1715940181867454496),(381,1059696320886729280101571313679),(384,10551947481160811274251),(385,562081301574764766021884788850),(386,569510450458629531428922548271),(387,12282331271),(388,27505276271257128777539606),(390,986406526163009650),(392,104576031409769848825667615),(395,309519165923766780676683554848),(396,12987070839973460172832),(397,34155069282441135797829663),(398,37783101309046965024448544),(399,14228750536),(401,2028456387322359838346022978994186),(403,968374535333167168),(406,12027736550504451858438),(408,119311441690777),(415,1837523629521952844),(417,1841990940500246534),(420,14564384972),(421,121510733349021),(423,409875946682949654),(424,1017931725836279922),(425,8855486620552029077654),(426,972895731106128019),(427,824256600088977543),(431,130576975418064995740811278),(433,7343049349592778218679346689310730),(434,12323506033806040596494),(435,12175328519691929477130),(440,8634062633022300176498),(441,1787984033285242952),(443,1824012830304206920),(445,1747451636638908488),(447,11585037196439035723823),(449,10588913037351588585514),(450,8117414164280441511963),(452,819738705199775883),(453,98968060395688),(456,1855545173246074912),(457,1837523629186318408),(458,2398346963154150572054),(464,131955757572208),(472,16174973137),(473,132506990485677),(474,12322785372643577421855),(477,4612208486566060326944),(481,1769969634775760968),(482,124259512524914),(483,120410953375858),(485,118211661160562),(486,1751918947952836614),(487,34156139256653304165687328),(488,4169360520860639027232),(489,69521278376613707965841523),(494,37781330205416716232736782),(495,1017933926738837618),(497,1103500118286458995),(498,109412398870107956041179215),(499,986406526230118514),(500,1085494518286540915),(501,98967590625448),(507,1053962721878720659),(508,64987289796530653948436616),(511,846779546565034098),(514,1892398),(523,7969898749689559433364),(524,126035128894303908177338399),(529,309519165923766780675810918429),(530,8670816494190054449266),(531,4317051569790144544820),(536,14942272545964605792262),(539,1950120765420855328),(549,409871548636438542),(550,131948911910927),(554,124258908258418),(557,1837523629521862681),(558,3023201),(561,6936818041063652671602),(565,309519165923766793322409361440),(568,129208120270962),(570,15436898419),(571,132503232209073),(572,69823546729544850863652978),(573,62871226962402128384057480),(576,15089702383366206349318),(577,6899906535768945041547),(578,98967590600871),(580,986404329085616214),(588,14630494286),(591,13577884630811243511856),(592,33853944816845430664527916),(593,131954280898624),(595,1657386792527913033),(596,1621353597059530792),(597,8670956121169920614514),(599,106114953125942),(600,8634112174821318475890),(601,111225787599529898595065903),(602,1080966170586767418),(604,14362239054),(605,1035946121862733938),(609,190771442090016),(610,8670960626972531286130),(611,126998894862351),(616,117660630016064),(619,8670893063630325391475),(620,23879015370789649801011222),(622,131957301944492),(635,102814740209757),(636,123323420671525002253295648),(640,1824026575273435208),(644,1292601818437910557),(647,134155586912370),(648,94905288935630121780789279),(649,134154512908402),(650,1837537374155546696),(654,864776895597092923),(655,16443416690),(656,11584821020907001929754),(657,264946977058590268120166260767),(664,1837531326975754294),(665,264946674421302465400494309390),(668,8043618185727237677083),(674,14351832620417824284678),(676,30226429398166602210934808),(677,13577312604387119996975),(678,14315123789751604543522),(681,15089887040847405711394),(683,3514655),(688,842271545871089778),(690,132505648308339),(694,3318043),(695,37782289463144990367801366),(697,26599319758289209143803929),(698,3383583),(702,986406529451376754),(703,1950141653927059470),(705,1062978718233084019),(706,1017928977057505394),(708,1765473732937826358),(710,3186983),(712,3350823),(713,3219755),(714,842273746773524594),(715,14631010397),(717,115461003321458),(719,3481903),(721,3547439),(724,3383611),(725,3416379),(727,3121467),(728,15436529788),(734,3547457),(736,124257096343666),(739,3219811),(744,18136064199188913963876366),(745,3219787),(748,986407080079966322),(750,3481935),(751,3514703),(761,6863013045421294633075),(762,190769629986848),(763,124257364779122),(765,3514715),(767,569508639874179046496250486899),(774,1035908187906162790),(775,1017931727379808370),(778,986407080079450226),(779,131953609809974),(782,3383659),(787,1099002568590942322),(788,1080944184179867760),(790,100953275899650754803785802),(791,990912328974688403),(793,986407080079573106),(795,1099002566443196530),(797,1837532977048485940),(798,12483715223),(799,1418702609883955260),(803,15436791923),(804,15435980878),(806,1017933924591100018),(808,309519165923766794971609792538),(809,131956025802833),(811,94905289007684416478355482),(833,1053963273782337650),(837,990912328974811250),(844,1044962120431878259),(858,842273747041992818),(863,819735405792378934),(865,837749804301860922),(867,864771402066083904),(870,80273610948686),(871,1711436585662898236),(874,981864992377716826),(877,34156139261156903793066016),(880,1445724207648178236),(890,8117414155484147163275),(893,4169450606598625550368),(896,27808651527886044909617183),(915,86441553765684210439553055),(953,126458468679770),(954,1925166),(979,1080962878159519856),(992,10551947470165694996502),(993,157784281055264),(994,16175153379),(996,3383599),(997,1585315452715278367),(1004,3547423),(1006,309519165923712734181814820878),(1007,1441214007527989280),(1008,14206428078128464511811598),(1011,10551947470165694996494),(1012,10551947473466041819150),(1013,11142315338119512449038),(1015,23879015370781403396653070),(1018,123617277192009961460531234),(1019,1418702606461001760),(1020,4611978784842115792927),(1021,19647258394216945615552526),(1022,3121505),(1023,16106790942),(1025,106115422855328),(1026,3514721),(1028,37782289530702285125320736),(1033,707150362641645626),(1034,3383643),(1035,2892123),(1041,4169256920475211399182),(1042,117660630564928),(1043,14362787870),(1045,14362787964),(1047,3416445),(1052,19647258394225192422604814),(1053,3383631),(1055,3246987288378477903886),(1056,3416411),(1058,3210093800228508655630),(1061,2398292919958622093326),(1062,11806479192865622065184),(1063,14508844000472858901004302),(1067,1035930179346415643),(1068,3481969),(1075,11142315338119445266446),(1076,19647258394225192691040270),(1077,19647258443765338347929626),(1081,13577366650333239574576),(1084,15435489310),(1086,309519165813032273038830600224),(1092,65286606454173990761660448),(1101,100059182391311),(1103,120410617782426),(1106,34155548960837447029350425),(1110,1441220604597633053),(1111,13356005721448725102666),(1115,3948013102772724670478),(1118,10551803340134145040406),(1119,1558314196654440474),(1120,1040450275608043655),(1123,1562817794536857632),(1126,3246987262537337356310),(1127,1657386792527921231),(1128,1932106368455139360),(1131,986403780672577675),(1133,7870367245624612272400289526726688),(1135,4612172457769041354777),(1136,1441220604597805088),(1137,1035946675981140168),(1139,117269494144196338226946082),(1142,4169450606598894059600),(1143,105565598990369),(1144,122105197422654854925770786),(1148,1040449725516931207),(1151,819754099772031030),(1156,1085469776858718266),(1157,1035946126091108552),(1158,12322906976431257542670),(1159,3394610785512663367712),(1161,15436529694),(1166,238048629981216),(1168,534855082268526168386226962446),(1169,157784281153568),(1173,226505570058272),(1174,1878069771875745852),(1175,13577366650333239771216),(1177,120960977551387),(1178,1022604971449958754996294475818),(1180,118761685434451),(1184,12765628834750780817487),(1187,4868357715826667050696222863384602),(1188,1504264403250921486),(1191,14020088509751939129436),(1194,1558361475721682970),(1198,31738066224962816010682402),(1200,1022419930287661190),(1201,4612208486567603830816),(1203,194068164870176),(1204,1589839392301080608),(1206,1058466873409495179),(1207,1040450275608019079),(1208,3394561215127013769238),(1219,1035946125889290383),(1221,1040450275608289415),(1222,238048629882912),(1223,1035946125889290374),(1227,1441220604597854240),(1231,131956831314032),(1233,968374537145409671),(1234,131956832125040),(1236,126456723587136),(1237,15436529742),(1238,131956831862896),(1239,15436791990),(1243,102265051004955),(1244,1080966175620202523),(1246,119861130215514),(1247,1974499),(1249,1080992561818869790),(1250,7969961829223346929810),(1253,1585329197416046624),(1257,12765628834750780792858),(1259,990912328639144093),(1263,14630494238),(1268,15771418654),(1270,1585329197147611168),(1272,102265051635847),(1273,1035946120788467735),(1275,37783101309053563033845792),(1286,37783101309046414932967453),(1288,990912328102273181),(1290,1058466323049701515),(1292,106115489988765),(1293,15503015966),(1298,15772164126),(1300,98967590600782),(1306,225322920576877649162462814222),(1307,1035926881885814886),(1310,34155548960833047976206358),(1311,12322780866295170981919),(1312,11806425149670160719904),(1314,23878056036510077672480790),(1320,27808651491857247890653210),(1325,13578388967448719728672),(1327,7784940380304834117664),(1329,1288112508703596570),(1333,4612095893826194112543),(1334,100954161428869262558674958),(1336,10551893420373096783894),(1337,86441406191725022686732313),(1339,13577312604387052888111),(1340,34156139315207796238442528),(1343,12765709907790410670106),(1346,4169378535259148509216),(1347,309517351944682983435171766286),(1348,226503757889568),(1349,1292568831142920221),(1350,226503757791264),(1354,11806997156850951381024),(1355,986391133134307406),(1365,1080992561818869838),(1367,126456722620471),(1368,12886179873),(1369,13356523701925722046506),(1373,15436529779),(1374,10551803340134145040398),(1375,3948013102773798428701),(1377,8855491099955487432747),(1378,102258474082319),(1379,128658296430698),(1385,126456052252696),(1389,10469744718),(1390,131951865233501),(1392,15436791932),(1393,131957099700302),(1394,14020606488578863251516),(1395,708159734268174703672722456607),(1397,264946977058585738679398121486),(1400,1022435325195247754),(1401,5718887023599782453270),(1402,1053944575707963435),(1406,86446239720557494717898774),(1407,15435980830),(1409,1080981568514555993),(1411,126458199769116),(1412,842273747645841542),(1413,1585335794418778144),(1417,118207567044691),(1418,1661890389269143584),(1420,126456722931745),(1421,864771402066083873),(1423,105563586011200),(1430,235299850911776),(1434,1053963273782313099),(1435,990912328303599755),(1437,13577312604388730609711),(1442,1032514536947242088814227193882),(1443,12765561280206010277919),(1445,128658296979562),(1447,126458468417626),(1448,105563384447030),(1450,128655746220065),(1454,7707909931336695836263705259753531),(1457,1974318),(1460,12886401057),(1461,95662813470735),(1462,15436619806),(1468,1873559573567758368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c009824b016d 0x36405a8417007a 0x2c6c19883f9021a 0x144008806700de) (w 0x83c0ab825f1562 0xa1a007c00f01ba 0x2d540078011851e 0xa603d80208027)) (q (w 0x2d2a01ec4431669 0x1ac201fc28f09d2 0x27b430587d903f2 0x4c5a584e10f56) (w 0xa8433a828f0e32 0x1463b5803f0036 0x1c6429483c71389 0xfdc028840b051e))) (q (q (w 0x146008803f0542 0x1eac1d480290d61 0x1cc429480ff078e 0x1c64009801100a2) (w 0xfc00d876b051e 0x6c0e088a48023 0x1c64008876b007e 0x461508675051e)) (q (w 0x4e14784e11695 0x4c3d580110d61 0x4e21888f08023 0x2c2a014c1db0035) (w 0x154c27c403f92d2 0x8742da86010592 0x29cc3fd85750432 0x14616680c900f6)))) (q (q (q (w 0x14e18182e908c5 0x1ccc36f879700a1 0x18a2028c0c9051a 0x5d410940578032) (w 0x14ac58c405982ee 0xfd41fd883e80b7 0x19e573873e80c7 0x20e10980f30421)) (q (w 0x1cc2043c13b0035 0x30409d409f94fe 0x2b608482cd0ade 0x9dc24580030809) (w 0xe942288466815f 0x2d622d84f88163 0x2c405bc06909f1 0x30c4cb85bb100a))) (q (q (w 0x93411440b9818a 0x13e205dc113087a 0x11fc46740c9867e 0x30445e40d988fa) (w 0xb3407d813b1516 0xcfc1bb819481bb 0x3c61fa840d08c2 0x6a079c1cd029d)) (q (w 0x2a2c55e40fb886e 0x1ec01083a90d22 0x74c110886a821b 0x1dac4db851d0eda) (w 0x60c1ef4111821a 0x33c0a9411b8302 0x5d410686de819f 0x15143c1854c827f))))) (q (q (q (q (w 0x4ac28841418212 0x16dc2d48815105e 0xbe2095c2cd0b6a 0x1ec0af41438dc2) (w 0x2cd40c041458442 0x110c262415588aa 0x55e4f689cb0816 0x1b0a0adc92d0aed)) (q (w 0x15f40fb80e306da 0x2c4c585416387ce 0x15d44208601085e 0x5420c0c4490aee) (w 0x1ec0ae41939516 0x2dac096415d8ee2 0x1ecc39982cd015a 0x4ac17c41958752))) (q (q (w 0x1c943b88499059a 0x65632981950257 0x3ea0e0c22505f9 0x1124233860b09d2) (w 0x3ee39487370e66 0x70e0c680ad16d5 0x1c9a0e3c78b0f66 0x13a400d82210f86)) (q (w 0x30c03c815283af 0x4ea0edc1050902 0x19bc22d81db14c6 0x4ee3c186d3052a) (w 0xed443e833d0a29 0x4ec00d8221003a 0x20143e584670162 0x16d42dd85751076)))) (q (q (q (w 0x1e0c3c782cd05f2 0x3ec0e381d70da6 0x4ae095876281f7 0x4aa09dc52703c5) (w 0x185a07dc19501f6 0x14a4383412b8a52 0x71e294871e832b 0x1804201881512a9)) (q (w 0x78c23380c100be 0x29ac22480450a52 0x14a438841d78212 0x4ac0ca81c703ae) (w 0x1c9207dc4e101f6 0x1134154412b896a 0x6563d980ad0036 0xbe40e3c4190b6d))) (q (q (w 0x6541d48771059a 0x10120ebc6530256 0xf9416b81d90566 0x1f6430e82f90602) (w 0x18040bd85bd0b46 0x119c2e385930c16 0x1ccc22480370b12 0x9dc24587370e4a)) (q (w 0x2bc0e187ae83b3 0x6dc40440af89ca 0x2bc3b840ad815a 0x2b60ec8195015a) (w 0xcec1a2892f0095 0x53a025c5d30786 0xfd403c837b0a8a 0x12c2c4835f081e)))))) (q (q (q (q (q (w 0x1f2c23380b1089e 0x15d441d8859100a 0x16d42dc85bb0b7a 0x1e3c3c582cd05f2) (w 0x1ca436987830ec6 0x122c13b81d7015a 0x22fa025c4e101f6 0x1fa41cc80ad918e)) (q (w 0x4241d487b3039a 0x139417b8ae4815f 0x2bc24c8771059a 0xbe2057c6530256) (w 0x10c430c8189030a 0x1e4067418591c2 0x614272809e819f 0x205442c81c1019e))) (q (q (w 0x180430285bd0fb2 0x1c1c22484670c16 0x1b0439b87250e66 0x1c6204fc48b0e56) (w 0xb34224865109ca 0x42438f870d0e36 0x1dc418d8404830b 0x27c0c282430f66)) (q (w 0x1ff45ae409f815e 0x12041c9418588ce 0x15d442c80cf14b6 0x25a44cb85b50b72) (w 0x614228844f01e6 0x1b4c27287890996 0x33e394878b0f06 0x1f410a849b0a75)))) (q (q (q (w 0x1fe436a8517039e 0x9ec1e582170286 0x100c20386db0036 0x1084265804712de) (w 0x30427282b70f12 0x1e2c3888783019e 0x1e3c4de8729059a 0x3ec057809f0ec6)) (q (w 0x1cba025c04b09c2 0x1ec5b1407d8a4a 0x4d4166812d0c92 0xa2c115409f80fa) (w 0xf3446d40af8526 0x125419585b5109e 0x33e57e84d90aea 0x261c20480270271))) (q (q (w 0x1bc1db8147131e 0x10841a4890f017a 0x30425d89210816 0x3dc0838103019e) (w 0x6c562809315d6 0x1cc4484835d09c6 0x1cac1d184df0516 0x1124392872f0d82)) (q (w 0x3b40a580230e6e 0x54419580128127 0x1cac56283b5131a 0x2d8c3ec87250d82) (w 0x18042de883b11c2 0x1cbc04984670c16 0xe0a009c7370892 0x2bd40ae87270926))))) (q (q (q (q (w 0x1dc43d784e30036 0x2f626f80938f52 0x3042058939168d 0xbec3e08b0b0bf6) (w 0x106400d85770c06 0xb3408484e70552 0x1ec15440cf8892 0xaea07dc4e30036)) (q (w 0xc242d683b70182 0x6c0e982af0e02 0x42407d876b09c6 0x78c0678449059a) (w 0x27c00980bd14d6 0x14943c340138096 0x2f607084ba813f 0x6840da8481016d))) (q (q (w 0x5444338097020a 0x16d42ba87c915fa 0x182c05889970ff2 0x6c03d81d3123a) (w 0x1e1c13b83ef09c6 0xb343b187830da6 0x137c3c487290f1e 0x12c07680130096)) (q (w 0x152419b83348027 0x272a04bc069080e 0x11244cf80b792ce 0x192403e8135059a) (w 0x1f044f98310819f 0xbaa070c575102a 0x33a076c35d0892 0x12c04f80130096)))) (q (q (q (w 0x182c3ec8230813f 0x57a067c6011076 0x1c9456280fb8442 0x1cbc09587750e66) (w 0xaa41c887b2820f 0x4b6393807b0aea 0x1dc416681c71099 0x6c096876d0442)) (q (w 0x29ac570412d89ce 0x4b4083413583c6 0x41e04f80130096 0x5c4233848d025d) (w 0x4ac39887370892 0x4b639787250e66 0x15ec1db85dd0c59 0x25a097c7c1031e))) (q (q (w 0x27b4205812f0182 0x1e7c1f780e10c02 0x1d403c80f90dce 0xbac1278445088e) (w 0x1ebc09187b30752 0x17d411d40978212 0x25c1668449016e 0xc3d14097825a)) (q (w 0x17740418a6d092a 0x1c9c03d857b0b3e 0x4b413b80970036 0x126416683168007) (w 0xc3b5876d0ee2 0x41c0968135025a 0xe04f80130096 0x1d8c3c581450ee9))))))) (q (q (q (q (q (q (w 0x18d2041c7870ca6 0x15141bd84a7123a 0x31452d8548812f 0x20ec1ee80cf0c56) (w 0xcac0d3802d0816 0x19ba04fc3ef00f2 0x1d44f68069052a 0x248c5968151100a)) (q (w 0x113c04f809701e6 0xb340c284cb08a2 0x1d8c3c587290f1e 0x1e1c36987830ca6) (w 0xc3b980830f12 0x2aea001c04b0026 0x1c7a009c0030096 0x10645bc406994d6))) (q (q (w 0x26b42d882cd0892 0x137c5a7813d1356 0x4e001804b0026 0x26ac049835d0159) (w 0x2d3c09e81091696 0x16c430b80ec8107 0x4f40e58b4b1356 0x12c0098b4f0106)) (q (w 0xc7400d40038006 0x1394398873709d2 0x4e270812b0e66 0x12e4dc81930d21) (w 0xd2c4e5806512cd 0x15fc20140658886 0xb41cf840b0bc2 0xd2c025402d8752)))) (q (q (q (w 0xad40d685f28107 0x2ec049c01900ae 0x1ec25680830096 0x4c27084e90036) (w 0xea413140978006 0x1294274801b012e 0x2e40e68a70812f 0x1ecc04986770086)) (q (w 0x6ba049c6df0f2e 0xed44f683210816 0x8844c685e10c16 0x6c14a80930752) (w 0x139404b819709d2 0x4ec27080130006 0x1dc402384048127 0x1db43b284e50ed6))) (q (q (w 0x24e00984e10126 0x4443d980dd0035 0xf1c00380650d22 0x107423c409789ca) (w 0x5aa04fc313062a 0x25c59a8057098e 0x13941e388f909c2 0x1940414097813e)) (q (w 0x204089824c80cb 0x5b4047808b0076 0xe9c07880510cee 0x2474305835f0746) (w 0x21a410b821d00de 0x1ecc561804b059a 0x6c03d86df0f2e 0x182c1af403b86ea))))) (q (q (q (q (w 0x12e1d48221131a 0x194341831f0076 0x78c274801b00f6 0x24c04b84e109ca) (w 0x119201dc0030026 0x182c1af80b101e2 0xb34434821d123a 0x1b7c3cb87b31586)) (q (w 0x18c51e405180f6 0x14603d80510752 0x18440bd89351511 0x1ecc56182cd0a02) (w 0x14422187970f56 0x13a400d807b0096 0x1394270803b066e 0x24c04b81e30916))) (q (q (w 0xd8a01dc0030026 0x1754130817b009a 0x14041b984270c22 0x14fc52d8451089e) (w 0x20bc42c880515ca 0x16e42dd85a90c3a 0x2aac17c85b50b6e 0x13843b68771059a)) (q (w 0x139401d876b0eca 0x10a424580130126 0x215c0c940138006 0xefc485403b8d1e) (w 0x13620e85648097 0x17fc2f980250111 0xd2c05d860d01c6 0x85c18f806f0762)))) (q (q (q (w 0x74c166803b10d2 0x7dc2928ac70f52 0x1ec026804b09be 0x4c03e84e30036) (w 0x3243d440258006 0x94323403b8f22 0x146c0a140258026 0x2ec19b85150446)) (q (w 0x27dc36d868f0886 0x1ea416684cb047a 0xbbc30684e7158e 0x1e4400181f700fa) (w 0x267c1d485250db2 0xd9a025c0250026 0x175c4e5810506f2 0x182c0a887eb1292))) (q (q (w 0x15d43e4883b003a 0x1ec1108a8d131a 0x267c36c804b0036 0x9403e84290a4a) (w 0x4c32380030026 0x11ea012c0130c92 0x17640bc822d069a 0x37c0738371063e)) (q (w 0xf9c0b1889f01c6 0xf1c2cd814b017a 0x102c30a81548097 0xf1c4b888cd0886) (w 0x134060860e809b 0x3dc028c4e7017e 0x2f40b580710096 0x4ac29581e3078e)))))) (q (q (q (q (q (w 0x12e271872f0e66 0x5ac03c848100a1 0x1b643d285310752 0x2f41f784e304ee) (w 0x18f41ef4051878e 0x18e1f384e7017e 0x5cc02683a90d21 0x263c12980c10226)) (q (w 0xf7c11f80f7078e 0x14dc30a404d817e 0x2fc313804d00cb 0x2f4028806309ce) (w 0x4c012804b09c6 0x18fc156404d8006 0x10f411f851701ee 0x952028c4550a1e))) (q (q (w 0x5342408323067e 0x1d603a80790202 0xe541fa88d11659 0x114402883b700ea) (w 0x132c4fb8443089e 0xb3427380bf0f46 0x1e4436c884515c2 0x78c4d2852b0752)) (q (w 0x138c009804b009a 0xf9a025c003004a 0xecc471404d8c7a 0x14f420584c9015e) (w 0x1940aa407588ca 0x20bc30080750886 0x3dc0a885770aea 0x115428b8737009a)))) (q (q (q (w 0x1ccc26f80bf0c4e 0x3ac1e380bd02d6 0x176203ac07b0e5e 0x38c07384d90642) (w 0xf9c44f835b0182 0x2bd203ec3c70882 0x8fc15682b1059a 0xf1c26f80bf08aa)) (q (w 0x1a2c1ad8a3e8103 0x12420484570642 0x44c02b82b50093 0x16ac2ee8081021a) (w 0x3dc0a885770af6 0x2f40a5816b00fa 0x15e03a807b078e 0x21a44b1821d01e1))) (q (q (w 0x1e8c28781d30a2e 0x1e4422184df137e 0x206166852b0db2 0x3dc3f783fb0729) (w 0x20421c843d06b6 0x1ec42283a7074a 0x3441fe4081859a 0x182c01d84810652)) (q (w 0x874078891d0bda 0x137c3d181d310d2 0xe9c1d286d90f22 0xb34295807b108a) (w 0xb3404083b7019a 0x21141d489a515c2 0x15c0f1807500f6 0x94009804b0036))))) (q (q (q (q (w 0x137c05f403b8006 0x1daa025c04d07be 0x16ac15781d309be 0x12c2026c7250aee) (w 0x1a2c044836908ee 0x27c4013845700de 0x1c44c78409021e 0x1340a781510182)) (q (w 0xb3402580f70762 0x1c94271801b0ee2 0x9e1e3859b0296 0x1b342bb84ab02d1) (w 0x304071844302a6 0x3dc4db83e7023a 0x1c943b882cd019a 0x11c255876a8097))) (q (q (w 0x18c071801b0d9a 0x1d9407b89b707ce 0x1363b880bd0e4a 0x110c2a085af0559) (w 0x11540288517047e 0xf1c05f8aab0c4e 0x14dc28940578ee2 0xab4060823f0806)) (q (w 0x16d42ab85a9029e 0x139c00d8a4105f6 0xb34025804d00ae 0x2f4013876d0ee2) (w 0x1da40758725078e 0xc00980250076 0x9628b81428027 0x1384013c4750121)))) (q (q (q (w 0x1201dc0130006 0x133c4e58345089e 0xf3c067804f1072 0xfbc03d82630442) (w 0x1c6c30b8405059a 0x1c1c35e805f0e3e 0x4c245803b0e1a 0xc013813b0a52)) (q (w 0x110c11940278026 0x3dc40980a512e2 0x9cc28f8479113e 0x10a431986150182) (w 0x31c579403b878e 0xd24332804b913e 0x4ac01d840b0842 0xeea01dc055078e))) (q (q (w 0x2cd413984430a2e 0xf1c31986150306 0x1ecc166801908e2 0x227c07b825a8033) (w 0x10841a48677009b 0xf1c3d982cd0032 0x25c401e81828033 0x11e444f80f7014a)) (q (w 0x18cc06082730a3e 0x19ea01ec471078e 0x102c21083490096 0x12e1e380f9007a) (w 0x27b201ec6150079 0x12c01e840b12d2 0x641d4831b0036 0x18cc01282728033)))))))) (q (q (q (q (q (q (q (w 0x19aa012c2cd078e 0x942108349009a 0x643b882cd1556 0xd423884e10076) (w 0x4c00183c700aa 0x226c2024019804e 0x185c0f1804b908a 0x78c270852f0e1a)) (q (w 0x26ba00cc0130032 0xb440a0404d80aa 0xd94158837f0482 0x5d413c819f0336) (w 0x15ec3f085ab0bba 0x29c403d81d30aee 0x2c2c329405781fe 0x15c202406f88d2))) (q (q (w 0x2aaa02bc4e50022 0x1804232826509ca 0xeb42bb8575105e 0x1f0402284490756) (w 0x1d8c3b287710eda 0x69a022c0ff00ae 0x1ec43385a10bbe 0x3042038321080a)) (q (w 0x205c4f640578022 0x19dc084844913a6 0x102c21082b70cf6 0x15e008828f00ae) (w 0x9f402b82a10cd5 0x3fc02284e5018e 0x4ac4448732808b 0x2bf4202405789c2)))) (q (q (q (w 0x102c585860b0fb2 0x1ca4224801100ae 0x15a038c4e50e6e 0x31c00886650842) (w 0x1cdc224807109ca 0x78a022c0450e52 0x11602280578a5e 0x95c038c4e10c2d)) (q (w 0xa843314075851e 0x14c438f81810322 0x1c34388848b07de 0x20614786bd0a72) (w 0x1c44040806903c5 0x1d4060828f0e0e 0x1a62948045808a 0xfa422481490e35))) (q (q (w 0x100c1db805f0e3e 0xa3c02f870d0e22 0x1c6147807080eb 0x78c03a80c104ae) (w 0x11403485390a4e 0xefc1244045851e 0x19da034c403080e 0x108419084e1005a)) (q (w 0x78c1e386330812 0x1ec06080d3018e 0x14a402284e90036 0x2b0c2908866805b) (w 0x3dc270816b0076 0x8d4238889f0022 0x167c1e38035013e 0x15dc2bd81e30b56))))) (q (q (q (q (w 0x1ec01681530a5e 0x114274801b051e 0xc34335402d8a52 0x30406980c703c6) (w 0x53c0908ab28077 0x4407b84e103a6 0x8d42368471113e 0xa3c1e38035013e)) (q (w 0x15c39284e90036 0x114294802d0076 0x110c4998150805b 0x33c2f084670fb2) (w 0x13a400d889b076a 0xc841e486bf06d6 0x25bc03484070806 0xee038828f0e1a))) (q (q (w 0x17c02280c10276 0x8ba02bc02d051e 0x5c072405d80ba 0xf242e680e9065a) (w 0xde420083c30a92 0xed41ce83210676 0x119c23485dd07b2 0x226c53880cf0af6)) (q (w 0xfbc01d84e90036 0x1c4c38680450916 0xb4147807100be 0x12a00bc13b00ae) (w 0x5c02a81e300e2 0xa3c022802d0e1a 0x14bc11b4017841e 0xee0b3802d801e)))) (q (q (q (w 0x2aea022c3210d31 0x242025c017051e 0x15e00b80bf051e 0x5bc14c84af05fd) (w 0x132c4a381bd058e 0x440e9871f0892 0x15c29c87110036 0x5c019828f0e36)) (q (w 0x1d600789ae80e3 0xb4c14f805d0d01 0x17614780710e3e 0x5c02e89f71355) (w 0x1c7c02b87110892 0x15e147871b0022 0x15a02ec3ab04c9 0x26ba02bc0170066))) (q (q (w 0x5c02b800f051e 0x5c019405789ce 0x226c0c685b080e3 0x26bc02a87110c2e) (w 0x6c14780710096 0x26ba025c01700ae 0x12c02bc00f002e 0x206271804b851e)) (q (w 0x2fc14780910a71 0x672041c071002e 0x22fc433809d06c2 0x16ac420859f0562) (w 0x15dc2bd81f1059e 0x1f9c51a82a50ba2 0x1c4438f84491136 0x1c5c38980830122)))))) (q (q (q (q (q (w 0x20400d81d300e2 0x5c14780bf0022 0x1c426f804a80e3 0x12c14780568097) (w 0xa3c00b813c8097 0x13844e140178096 0x61c250404b8d6e 0x7cc33e4057884e)) (q (w 0x2061e4835480e3 0x1c2041c0171449 0x1acc3ff86b7047a 0x20c00880170d3e) (w 0x5c07f869e80e3 0x2344311407180e2 0xa3c038869c8107 0xc3c31d4071802e))) (q (q (w 0x22e0d4801a8113 0x13aa047c1e50035 0xd5c00d40918412 0x25e4d1801a8127) (w 0x6a04ec20902f9 0x8241fb409f834a 0x2b6101801a814b 0x6a057c20903d1)) (q (w 0x4c400d405380a6 0x6e031801a816f 0x1c2031c00f046d 0x130c4e94071805a) (w 0xa3c038869c8173 0x9c34f4017802e 0x992038c0170e42 0x5c47740bb8942)))) (q (q (q (w 0x3360df84848193 0x1c82022c1990089 0xca068c0170032 0x108404040dd89ca) (w 0x9dc068813c8103 0x62064c0c90d3e 0x15cc33340d1802e 0x474205842101ee)) (q (w 0x9dc01a8007007a 0x112405c403d802e 0x6ec01e873f0356 0x2094350873b0946) (w 0x1d1c29482770066 0xf600b874d01ba 0x9dc01e800f1049 0x6435b403d802e))) (q (q (w 0x34401e40b9802e 0x20c45740d18066 0x11b4012835b0816 0x110c4ef80350d16) (w 0x286c4e186a513ee 0x37405c82cd01a2 0x324019803d0a52 0x9613b852f052e)) (q (w 0xcc01280190d65 0x96016803d002e 0x9400b80ff0e41 0x3fc00c869e806b) (w 0xd40128033002e 0x14943a24025805a 0x1c24013869c805b 0x132019c025002e))))) (q (q (q (q (w 0x1c2434e80030032 0x49200cc025002e 0xe7a01ac0170a4a 0x27a201ec211008a) (w 0xd400980458a4a 0x5aa01ac0170066 0x63439f8083878e 0x6c442281e30e9a)) (q (w 0x1d24350873b0946 0xd43ba80170e42 0x1aa440281568173 0x99c42688090b76) (w 0x13941d482210d6e 0x4c34f86a50d66 0x1dd401a80190172 0x9640164035802e))) (q (q (w 0x14cc39f40b9802e 0x32600b873b0356 0x54c28d82cf02b5 0x2c2068c0c30aa6) (w 0x376205845b019e 0x372027c04f0df5 0x54333804301a2 0x102c0dc82951316)) (q (w 0x1f7410f821b009e 0x1d14064874d0996 0x6c4422852509a2 0x1cec3a384a30172) (w 0x1b143a087490d42 0xd40388033002e 0x149420286ae802b 0xcc00b80150026)))) (q (q (q (w 0x11e02386b68087 0x1aac35986b10086 0xcc03880150026 0x183a00ac035002e) (w 0xf1c00d8113064e 0x6e00b801304b2 0x11240b8848f0a45 0x14ac0f1801b0e7e)) (q (w 0x1d1405f874d0376 0x1cec3a384a304b2 0x5c00987210e92 0x6e00a8019006a) (w 0x3dc5788087017d 0xf1c08e8b3500a2 0x10141334033859a 0x27dc22189df0066))) (q (q (w 0x1ac435b89c3059a 0x1a7c35086a50d66 0x6401a80170036 0x20c0f1401b802a) (w 0x128c0d888450192 0x4c3a4873b0e8e 0x5400c8035002e 0x11c35840158036)) (q (w 0x1a7c35586a10d66 0x5c01a801b002a 0x1c8403386a0802b 0x5c5b44019802e) (w 0x56012801502ce 0x9c026401b96c6 0x9400b80130006 0x9400b8b510007))))))) (q (q (q (q (q (q (w 0x1b1c19380488027 0x1d1a013c3c70226 0x9c342865709be 0x15dc2bd85ab0bba) (w 0x1c8403e80f702a2 0x2f40a581b10e76 0x14943a680250e12 0xc00b80150e8a)) (q (w 0x104c05d40278036 0x11940b083a5074e 0x6342d5882f0c02 0x15dc2ba83050892) (w 0x9c00c81ab0e7e 0x5427685250e9a 0x6c439d87410e42 0xc3a280130cce))) (q (q (w 0x1d1407580170036 0x196a001c0170006 0x137c00a4013852a 0x8fc3fb82aa8033) (w 0x2fc35883df03a6 0x1adc166801b0032 0x1a8434f86af0a4a 0x15a00cc0170006)) (q (w 0xeec20a8413074a 0xb3401f824311be 0x912013c4ed096e 0xb3401f83bb0826) (w 0x74c1bf8a510132 0x1fdc01386b10266 0xb3400c86a913be 0x1a8434f85250d6e)))) (q (q (q (w 0x4c35786a5002e 0xc012869d0036 0xe0018267002a 0x2d2009c4e10029) (w 0x4c00140198162 0x18c270805a8007 0xe00a80170006 0xb9c0014013854e)) (q (w 0x5e0f08002802b 0xa00dc1e70005 0x46400140258ac2 0xce08b8002804f) (w 0xa01ac1150005 0xb94001403f8572 0x11e15e80028087 0xa024c2c10005))) (q (q (w 0x4c0854051858a 0x16e128800280af 0xa014c0290005 0xba40014063811e) (w 0x1c62c2800280cf 0xa03ec5950005 0x235c001408792da 0x2662fb8002811f)) (q (w 0xa05ac013040d 0x91c00140b993ae 0x2f650a80028177 0xa064c6370005) (w 0x109400140b38166 0x37654b800281a3 0xa06fc8030005 0x2cdc001409d813a))))) (q (q (q (q (w 0x39e26b800281c3 0xa074c1c50005 0x4dc00140eb92c2 0x3c6508800281db) (w 0xa079c6b50005 0x1ac00140ef81de 0x27e04f800280d7 0xa07cc3ff0005)) (q (w 0x4c01b40a5814a 0xde24180028027 0xa07fc62f0005 0x2b4001402f805e) (w 0x4060d98002815b 0xa082c1fb0005 0x354001410789ee 0xae015800281ab))) (q (q (w 0xa018c0310005 0xd4400140af815e 0x42e13f80028213 0xa054c0a90005) (w 0x2c2400140f581ea 0x14e0298002821b 0xa006c00d0005 0x2c001408d811a)) (q (w 0xd6c22180f08007 0xf7c01f83708017 0x1dd405f8063135e 0xa8c1c5403f9576) (w 0x2407282cb00ce 0x1241b883e7113e 0x1940124009878e 0x9bc1e28009004e)))) (q (q (q (w 0x2fc09483df0c4e 0x26bc01f8abb0eea 0xa414583ea8013 0xfe00480298526) (w 0x1832031c08b016d 0xcc3238525012e 0x2401f8051015a 0x9c031810c8067)) (q (w 0xb1c50687a880c7 0x2b1c34780630092 0xcc05d85250c92 0xa4c035809f0eea) (w 0x562019c009007e 0x62c0ff808b0056 0x2cc2e080ad05e2 0x1ac019805b0c9a))) (q (q (w 0x1dd405f8293007e 0xa3c1428009051e 0x1d92004cb630012 0x7b405a402b81b2) (w 0x22fc25f80790206 0x205430e8301121a 0x182c30087d91076 0xd74224846713ee)) (q (w 0x16c45a783a90996 0x1dd44d689ab1696 0x2d8c03a80091226 0x2054282842c8067) (w 0x272c17a860107ca 0x1d141ae844913ee 0x192456387870f52 0x24147809f0a4a)))))) (q (q (q (q (q (w 0x2145b180330eea 0x165c5a28b78807f 0x2cc00680f7058e 0x1c41db802901e6) (w 0xbc0048775017e 0xcc01f8b63013e 0x24c07580528053 0x3c12f8ab10152)) (q (w 0xa4c01f805b0052 0x260048033051e 0x1ac00a806707d5 0x56224892a801f) (w 0x26f2004c4050011 0x4e14b882b0026 0xa614f80df1451 0xce0bb813f0d89))) (q (q (w 0x12943e4883b0079 0x8843ef82630b6a 0xdb400d8582807b 0xa614c8028807f) (w 0x2522029c1d10425 0x3c434040638266 0x272c229835b0886 0x19630585e11292)) (q (w 0x1afc233844301c1 0xf244b78069019e 0x29c40608527052e 0x185c0b580650fb2) (w 0x1c6c004870d00be 0x1a6067831880cb 0x1c4429382970c2e 0x1c7c02f871b00ca)))) (q (q (q (w 0x2444d84e10e1a 0x17e294869d1576 0xfc024820509b9 0x9e04380270036) (w 0x39a01fc5250c19 0xd4c29d834906d2 0xa2c18380e307c6 0x274013803f0526)) (q (w 0xf4432440278012 0xf8c1a9853b0816 0x126149828b01c6 0x1440838a3d0c91) (w 0xfc06082810036 0x274013804907a6 0x17c14784e5005a 0x191c272899f0012))) (q (q (w 0xf2013c04509ca 0x1b1a01ec07b0752 0x3fc078806b00c2 0xc642218b1f0e7e) (w 0x102c4c580cf1396 0x1d1c25184cb009e 0x122c147874d0d8a 0xa4c01e83ef00f6)) (q (w 0xfc01e84d0807f 0x113c29e403d851e 0x208c1d580050a32 0x195424f854b14b6) (w 0x164c6860b0c6a 0xfe0d683330d31 0x2b6c21f8061006d 0x3d427e853d0886))))) (q (q (q (q (w 0x1dc405286cd01ba 0x40c21740378ed6 0x116c4a7834309fe 0xdc3b1806f0932) (w 0xeac14a866b007e 0x195424f854b094a 0x17f430586250c6a 0x1403b80730526)) (q (w 0x1dac13b876515c6 0x1dc4147873b0142 0x1cec21b848b0d96 0xf425c8009051e) (w 0xde013800900be 0x14943d484cb0009 0x88413b807b158e 0xa3c01b802d0c92))) (q (q (w 0x16013800900be 0x1e5c27c845b0081 0x51c14a80a2806f 0x2e4007806d077e) (w 0x1e9c2a0844315ba 0xdc2a9825d0a36 0x16d42ba815101ee 0xa4c36f879705f2)) (q (w 0xa3c3a4821d0432 0x182c05886550012 0x2c401b400f8f66 0x146c367878a806f) (w 0xdc3fa8553001e 0x1b7c3cb860b0caa 0x1d2410e82190f66 0x84a007c009051e)))) (q (q (q (w 0x15c0e780010346 0x613b842900d6 0x1e2c0d3801f0861 0x1634300883b0002) (w 0x23c447380370ada 0x54416a87f5012a 0x22b417c8a9502a6 0x3c2de85a30fb2)) (q (w 0x1ecc3b686df0f2e 0x1d2410e82930916 0x2a32000c009051e 0x182c01b800f803a) (w 0x1b7c0048001131a 0xa3c3a487b30eda 0x1422683a1133e 0x6013800900be))) (q (q (w 0x1ac43ff831d0d6d 0x17c14786a1004e 0x600480010d66 0xa3c016400589c2) (w 0xb1c0e78046803f 0x30414087fb03ba 0x6410e8038804f 0xde30082fd005b)) (q (w 0xe62da86010059 0x30c0d181d50425 0x14a01ec0c50b22 0x874473858d0346) (w 0x6430585bd11c2 0x254062821d007a 0xe42ba815114e2 0xf601c87c900f6))))))))) (q (q (q (q (q (q (q (w 0x2634305800f0031 0x1ea414a8673007a 0x2b1c29286d90f22 0x7c32484df04ee) (w 0x402f8009000a 0x20ec20580148003 0x1ec1ae8a3f1242 0x40028afe801f)) (q (w 0x11fc59d87968003 0x47c000400588fa 0x5622984228003 0x54406080f70201) (w 0x4017800914e2 0x4017800900f6 0x199c251807e803f 0x7400c403f8e76))) (q (q (w 0x8844d585b115a6 0x1f7c2dd88050b6a 0x216401980051226 0x1f7c2da85b90f92) (w 0x97c00484e51352 0x1c7a002c0010006 0x663898663005a 0x16c456987910071)) (q (w 0x180402c80190a5a 0x15ec2ba859f0b6a 0x6603d884b14e2 0x13944d784df0009) (w 0x55c18c873e800b 0x14ac26f873d0006 0x1d1400f85750c02 0x4046802f0d42)))) (q (q (q (w 0x7612f800509ca 0x66403e83070209 0x2cc06881cf0426 0x167c2da82f9058e) (w 0x1ec00f857b0aea 0xb60048001005e 0x10441e884df0d65 0xce0048001005e)) (q (w 0x110c4ef840b0989 0x137c0018a8507a2 0xbc00480330d4e 0x74016865b0002) (w 0x1cfa002c00504be 0x2434190840b0bb2 0x400483b508d2 0x7427084a2803b))) (q (q (w 0x6c40028747104a 0x15d4300857b0bba 0x1cec38486a103f2 0x26a412f80090cce) (w 0x185c0938710805b 0xc6c38c871f00aa 0x1ec00080030442 0xe22019c4e10012)) (q (w 0x1061f3837101de 0x10424c826500dd 0x21cc52d80f70756 0x20bc42c8805029e) (w 0x16dc2dc85bb0aea 0x28457187df0b6a 0x97c00080090006 0x1dac3b88765005a))))) (q (q (q (q (w 0x1c3433580c7000a 0x97c002803309c2 0xf44254033805a 0x1c4c44d870d0cc6) (w 0x20ac143852f0d7a 0x122c01982970196 0xb412f8009000a 0x6606380188067)) (q (w 0x15d424a80391489 0x102201eca7109b2 0x2484190840b14be 0xd7401e80c1001e) (w 0x15438b8b4f0892 0x2b4c00c86bd0e26 0x2403d8b4b0b62 0x97c00289ab0002))) (q (q (w 0xcc4d78033005a 0xc58a8a76801f 0x6600080091386 0x14b435786b709c2) (w 0x1a74352825f000a 0x3c413800f005a 0xb63ef8008801f 0xedc39f84491281)) (q (w 0xbc02d807107be 0x1d1c00e84a30f8a 0x2403d808d000a 0x15dc4208001005e) (w 0x15d4300857b0bba 0x76007825f003e 0x5fc13a8031080d 0xb1c05980ed015e)))) (q (q (q (w 0x26fc064853705f2 0x16d4000800901aa 0xb4001801f0aea 0x16d40008005003a) (w 0x3c12f801f0aea 0xfc2708744803b 0x74004873d0a56 0x9c01a81008063)) (q (w 0x2ac037803915ba 0x23433b8b030f2e 0xb400e80590c02 0x167c2ba85b50062) (w 0xbc03d801f0af6 0x24007825f0002 0xb1c01a80f8804f 0x2a445682f9160e))) (q (q (w 0x23401384e1137e 0x7c2ba85b50002 0xc400e800f04be 0x400c802e803b) (w 0x20542de80368033 0x277c099842d0bfa 0x1c41ef83b70d52 0xbc02d8009137e)) (q (w 0x23400c86ab0d2e 0x27b200cc65b0002 0x270c3598a7708ba 0x1a9c133841109c2) (w 0x7432d86a10032 0x14004825f011a 0x16000800f005e 0x3e25f820b10e5)))))) (q (q (q (q (q (w 0x66259845d0f95 0x1da400ec07b02d5 0xc29680090d5e 0x41e384e509be) (w 0x2d3c22488a4803f 0xa3c00489ab0b62 0x1426f800309ca 0xa3c489801f0002)) (q (w 0xa3c56984e5000a 0x286200fc00509ca 0x57c34082170086 0x15438886170896) (w 0x1a7444d870d0e2e 0x24272828f003e 0x400284df0006 0x1394002828f135e))) (q (q (w 0x13840418002803f 0x9e000800900f6 0x13cc30c821f0951 0xea404d8a5b0a02) (w 0x15ec42c88a50056 0x31c53885750c02 0xc01383650996 0x1ec00084e10916)) (q (w 0x24538857b0bba 0x1400f8011018e 0x9e002828f014e 0x53c344840b0a11) (w 0xf1c07b8035138a 0x40048041014a 0x1dc400f8005051e 0x25c4417805c8057)))) (q (q (q (w 0xd3c07e8577082a 0xa40b7868905be 0x31c00087630932 0x29a014c7710eca) (w 0x1414780290056 0x9c571876d018e 0x19ba013c4e1003e 0x102c06783190106)) (q (w 0x197400083ef009e 0x29c1d4800900f6 0x19dc2658005051e 0x9c335867b0cea) (w 0x9e270848b003e 0x25742a98089129d 0x7c416d821f105e 0x23b44fb846b0c06))) (q (q (w 0x19f4205845313da 0x1041e38035138a 0x24002828f014a 0x1ac435586970002) (w 0x1a941d4801f0d6e 0x216400780628053 0x1804302883b0c3a 0xa435481330632)) (q (w 0x7c35b86b10012 0xa3c41386a50752 0x7c02586b3000a 0x1c42007c4e10916) (w 0x13c02a840b00d2 0x241d4807f052e 0x1c6c26586bd0002 0x1c34331871f0e32))))) (q (q (q (q (w 0x138400780271136 0x2400f828f0916 0x14dc4e2400f800a 0x42414783c70c4e) (w 0x2a1c085868e804f 0xa3c2d88b4f0a5a 0x2fc0008091004e 0x44004807b001e)) (q (w 0xa3c4d78005003e 0xa3c4d5800f000a 0x1a02008c00f000a 0x9e1478a870216) (w 0xa3c013804d0e21 0x226c386871f0e32 0x3c048828f0022 0x7c0048001000a))) (q (q (w 0x445b680048023 0x16002820f001e 0x3e39d8b1f1479 0x46a008c2950009) (w 0x7f41e38081017a 0x444d78001000a 0xc6c4d5401f89ca 0x40018009155e)) (q (w 0x1c5c30b80fa804f 0x9c384870d1136 0x244c00480010006 0x44272801f0026) (w 0xf2c1aa401f89be 0x7a013c001000a 0x36c0bf40298076 0x332015c00501ae)))) (q (q (q (w 0x5c015807d0512 0x14000800d0036 0x3600f8ab10052 0x1cec06984890041) (w 0x400784a30362 0x3e27087490012 0xd400080070239 0x3e0078825000f)) (q (w 0x30406983e7052d 0x3e00789a8802f 0x1dc200dc01d0011 0x1dac0b28adb0392) (w 0x41e380030036 0x6e27080a70012 0x1ec51e800b044d 0x6c00380a68017))) (q (q (w 0x23c1c3845e8037 0x2041ef802502aa 0xf1400281fd078e 0x6c05f89af0002) (w 0xd6c26c89aa803b 0x10842ec857d0642 0x26bc0008009000a 0x400e8035002e)) (q (w 0x3e006800f0036 0x54340800b0e19 0x185c00c400b8012 0x1c6c38f800b07ea) (w 0x15414b80090e32 0x26bc38484e10002 0x34000800f00aa 0x1cec06784668017))))))) (q (q (q (q (w 0x1421084a30362 0x1d3422480130012 0x1dc2007c00b0e7e 0x1daa00bc221053a) (w 0x5c14e8689002a 0x2400080030442 0x2c007800d0026 0x72416386f48033)) (q (w 0x1264074876b0d9a 0x8c1108017053a 0x108401380031182 0x4c0048001000a) (w 0x2c0078019001a 0x2afc4d5400389c2 0x2baa007c0090d1e 0x8c4d5807b070a))) (q (q (w 0x112400280010012 0x3c00bc067169e 0x2d3c2d8852d146e 0x26400282a31696) (w 0x3400180bf0002 0xe00580130016 0x11242658a790e19 0x1c44384871b0e3e)) (q (w 0x1384004800d0e32 0x5c45b8680801f 0x1c44004889b0e1a 0x1c7c15188ff135e) (w 0x1c6400780bf0132 0x34002800b0006 0x277c53c40018002 0x209c33e80070d4a)))) (q (w 0x1acc35b89c3002a 0x435886a10012 0x1a7443c84e1001a 0x4401d80110002) (w 0x415080048003 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h48 h59 h72 h79 h92 h95 h97 h103 h112 h119 h124 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568496 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3758⟩,⟨(R (R Z352 u79 79) u103 103),(R u92 Z1370 92),(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),(R u59 Z2916 59),Z4030⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),Z3488,(R Z4123 u126 126)⟩⟩,⟨⟨(R u65 Z115 65),Z1191,(R u124 Z2259 124),Z3806⟩,⟨(R u65 Z440 65),(R u124 (R u92 Z1439 92) 124),Z2636,(R Z3966 u79 79)⟩,⟨(R Z668 u79 79),Z1746,(R u124 Z2995 124),Z4050⟩,⟨Z936,(R (R Z1984 u47 47) u55 55),Z3542,(R Z4152 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),Z1236,(R (R Z2328 u111 111) u125 125),Z3856⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3985⟩,⟨Z719,(R u34 Z1810 34),(R (R Z3200 u61 61) u64 64),Z4071⟩,⟨(R u82 Z999 82),Z2093,Z3632,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1297 18),(R u48 Z2446 48),Z3922⟩,⟨Z554,Z1527,(R u127 (R u119 Z2837 119) 127),Z4010⟩,⟨(R u48 Z784 48),Z1872,Z3422,(R Z4103 u103 103)⟩,⟨Z1058,(R u98 Z2148 98),Z3688,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1129,(R (R Z2222 u111 111) u123 123),Z3763⟩,⟨(R u72 Z402 72),(R u92 Z1423 92),(R u98 (R u82 Z2587 82) 98),(R Z3949 u103 103)⟩,⟨Z634,(R u34 Z1714 34),Z2947,Z4035⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3495,Z4128⟩⟩,⟨⟨(R u65 Z125 65),(R u72 Z1211 72),Z2276,Z3823⟩,⟨(R u65 Z447 65),Z1455,(R Z2671 u60 60),(R Z3971 u79 79)⟩,⟨Z690,Z1764,(R u63 (R u59 Z3031 59) 63),Z4055⟩,⟨Z960,(R u48 Z2019 48),Z3589,(R Z4157 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z1265,(R u48 Z2332 48),Z3868⟩,⟨Z519,Z1501,Z2753,Z3991⟩,⟨Z723,(R u98 Z1827 98),Z3319,Z4075⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2103,Z3639,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u72 Z276 72),(R u92 (R u82 Z1316 82) 92),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3926⟩,⟨Z565,Z1534,(R u127 (R u119 Z2850 119) 127),(R Z4016 u126 126)⟩,⟨(R u48 Z793 48),Z1886,Z3434,(R Z4108 u103 103)⟩,⟨Z1072,(R u98 Z2160 98),Z3704,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1154 u31 31) u55 55),(R u48 Z2230 48),Z3773⟩,⟨Z406,(R u92 Z1428 92),(R u59 Z2603 59),Z3957⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z4040⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3506,Z4141⟩⟩,⟨⟨(R u65 Z129 65),(R u72 Z1222 72),(R (R Z2300 u47 47) u61 61),Z3830⟩,⟨Z455,(R (R Z1473 u31 31) u61 61),(R u124 Z2690 124),(R Z3976 u79 79)⟩,⟨Z700,Z1781,(R (R u59 Z3042 59) u60 60),Z4060⟩,⟨Z965,(R u72 Z2053 72),Z3602,Z4162⟩⟩,⟨⟨(R u65 Z225 65),Z1274,(R u48 Z2343 48),Z3877⟩,⟨Z530,Z1509,Z2776,Z3996⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1837 98),Z3327,Z4081⟩,⟨Z1027,(R Z2112 u97 97),Z3661,Z1027⟩⟩,⟨⟨Z300,(R u92 (R u82 Z1325 82) 92),Z2525,Z3933⟩,⟨Z593,(R Z1552 u126 126),(R (R Z2881 u55 55) u64 64),Z4020⟩,⟨(R u72 Z820 72),(R (R Z1900 u97 97) u103 103),Z3452,(R (R Z4113 u103 103) u126 126)⟩,⟨(R u18 Z1087 18),(R u59 Z2173 59),Z3726,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1184,(R u124 Z2252 124),Z3799⟩,⟨(R u1 Z423 1),(R u124 (R u92 Z1433 92) 124),Z2623,(R Z3962 u79 79)⟩,⟨Z664,(R u98 Z1739 98),Z2971,Z4045⟩,⟨Z917,Z1962,Z3525,Z4146⟩⟩,⟨⟨(R (R Z164 u2 2) u8 8),(R u72 Z1227 72),(R (R Z2323 u111 111) u125 125),Z3848⟩,⟨Z497,Z1490,Z2710,Z3981⟩,⟨Z711,(R u34 Z1800 34),(R u124 (R u92 Z3117 92) 124),Z4065⟩,⟨(R u18 Z971 18),Z2070,Z3617,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1285,(R (R Z2376 u112 112) u126 126),Z3918⟩,⟨Z542,Z1516,Z2795,Z4005⟩,⟨Z778,Z1850,Z3339,Z4093⟩,⟨Z1048,(R u34 Z2128 34),Z3680,Z1048⟩⟩,⟨⟨Z318,(R u59 Z1356 59),Z2541,Z3937⟩,⟨Z620,(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2911 u128 128),Z4026⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z3463,Z4118⟩,⟨(R u82 Z1103 82),(R u59 Z2186 59),Z3738,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z3759⟩,⟨(R u72 Z392 72),(R u92 Z1375 92),(R u98 (R u82 Z2577 82) 98),Z3945⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),Z2922,Z4031⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1924 34),Z3489,Z4125⟩⟩,⟨⟨(R u65 Z116 65),Z1197,(R u124 Z2265 124),Z3808⟩,⟨(R u65 Z441 65),(R u124 (R u92 Z1440 92) 124),(R Z2644 u123 123),(R Z3967 u79 79)⟩,⟨(R Z670 u79 79),Z1751,(R Z3016 u126 126),Z4051⟩,⟨Z941,Z2011,Z3543,Z4153⟩⟩,⟨⟨Z194,Z1248,Z2329,Z3857⟩,⟨Z513,(R Z1498 u125 125),(R u119 Z2727 119),Z3986⟩,⟨Z720,(R u34 Z1811 34),(R (R Z3201 u61 61) u64 64),Z4072⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2094,Z3633,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z244,(R u18 Z1305 18),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3923⟩,⟨Z558,Z1528,(R u127 (R u119 Z2841 119) 127),Z4011⟩,⟨(R u48 Z787 48),Z1874,Z3424,(R Z4104 u103 103)⟩,⟨Z1059,(R u98 Z2151 98),Z3690,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1132,Z2223,Z3764⟩,⟨(R u72 Z403 72),(R u124 (R u92 Z1424 92) 124),Z2594,Z3950⟩,⟨Z643,(R u34 Z1715 34),Z2948,Z4036⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),Z3496,Z4129⟩⟩,⟨⟨(R u65 Z126 65),Z1213,Z2283,Z3826⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),(R u124 Z2678 124),(R Z3973 u79 79)⟩,⟨Z694,Z1765,(R u63 (R u59 Z3035 59) 63),Z4057⟩,⟨Z961,(R u48 Z2025 48),Z3591,Z4158⟩⟩,⟨⟨(R u1 Z207 1),Z1267,(R u48 Z2333 48),Z3873⟩,⟨Z522,Z1503,Z2755,(R Z3993 u103 103)⟩,⟨Z726,(R u98 Z1828 98),Z3321,Z4076⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2106,Z3641,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z281,(R u82 Z1319 82),(R (R u48 Z2461 48) u64 64),(R Z3928 u103 103)⟩,⟨(R Z588 u28 28),Z1538,(R u119 (R Z2855 u103 103) 119),Z4017⟩,⟨(R u48 Z796 48),Z1887,Z3439,(R Z4109 u103 103)⟩,⟨Z1076,(R u98 Z2161 98),Z3716,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1155 u31 31) u55 55),(R u48 Z2236 48),Z3774⟩,⟨(R u1 Z408 1),(R u124 (R u92 Z1429 92) 124),(R u59 Z2608 59),Z3958⟩,⟨Z653,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z4042⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),Z3519,Z4142⟩⟩,⟨⟨(R u65 Z130 65),Z1223,(R (R Z2302 u47 47) u61 61),Z3831⟩,⟨Z471,Z1478,(R u124 Z2691 124),(R Z3977 u79 79)⟩,⟨Z701,Z1792,(R u124 Z3111 124),Z4061⟩,⟨Z966,(R u72 Z2056 72),Z3613,(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z1277,(R u48 Z2345 48),Z3878⟩,⟨Z531,Z1510,Z2782,Z3997⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1839 98),Z3328,Z4083⟩,⟨Z1038,(R Z2115 u97 97),Z3663,Z1038⟩⟩,⟨⟨Z314,(R u92 (R u82 Z1329 82) 92),(R Z2537 u97 97),Z3934⟩,⟨(R u92 Z610 92),Z1606,(R (R Z2883 u55 55) u64 64),(R Z4022 u103 103)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1901 u97 97) u103 103),Z3456,Z4114⟩,⟨(R u18 Z1089 18),(R u59 Z2178 59),Z3729,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1186,Z2253,Z3800⟩,⟨(R u1 Z424 1),(R u124 (R u92 Z1436 92) 124),Z2630,(R Z3963 u79 79)⟩,⟨(R Z665 u79 79),(R u98 Z1740 98),Z2972,Z4046⟩,⟨Z922,(R (R Z1979 u47 47) u55 55),Z3536,Z4147⟩⟩,⟨⟨(R u72 Z172 72),(R u72 Z1228 72),(R Z2324 u111 111),Z3849⟩,⟨Z498,(R Z1494 u95 95),(R (R Z2721 u55 55) u61 61),Z3982⟩,⟨Z713,(R u34 Z1801 34),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z4067 u103 103)⟩,⟨(R u18 Z974 18),Z2083,Z3618,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1286,(R (R Z2378 u112 112) u126 126),(R Z3919 u79 79)⟩,⟨Z546,Z1519,(R Z2801 u126 126),Z4006⟩,⟨Z780,Z1852,Z3341,Z4095⟩,⟨Z1051,(R u34 Z2131 34),Z3682,Z1051⟩⟩,⟨⟨Z320,(R u59 Z1357 59),(R u34 (R u18 Z2551 18) 34),(R Z3939 u126 126)⟩,⟨Z621,(R (R Z1630 u31 31) u64 64),Z2912,Z4027⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),Z3464,Z4119⟩,⟨(R u82 Z1107 82),(R u59 Z2190 59),Z3739,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1120 82),(R Z2220 u123 123),Z3761⟩,⟨(R u72 Z400 72),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3946⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R u59 Z2926 59),(R Z4033 u126 126)⟩,⟨(R u18 Z890 18),(R u98 Z1932 98),Z3491,Z4126⟩⟩,⟨⟨(R u65 Z117 65),Z1200,(R u124 Z2269 124),Z3809⟩,⟨(R u65 Z443 65),(R u92 Z1441 92),Z2647,(R (R Z3969 u79 79) u103 103)⟩,⟨Z671,Z1752,(R u63 (R u59 Z3029 59) 63),(R Z4053 u103 103)⟩,⟨Z948,(R u48 Z2013 48),Z3553,Z4154⟩⟩,⟨⟨(R u1 Z195 1),Z1259,(R u48 Z2330 48),Z3861⟩,⟨Z517,(R (R Z1499 u95 95) u125 125),(R u119 Z2739 119),Z3987⟩,⟨Z721,(R u34 Z1813 34),Z3317,Z4073⟩,⟨(R u82 Z1008 82),Z2096,Z3635,(R u82 Z1008 82)⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),(R u18 Z1306 18),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3924⟩,⟨(R Z559 u79 79),Z1529,(R u127 (R u119 Z2843 119) 127),Z4012⟩,⟨Z789,Z1875,Z3427,(R Z4106 u103 103)⟩,⟨Z1063,(R u98 Z2154 98),Z3697,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1151 u31 31) u55 55),(R u48 Z2224 48),Z3765⟩,⟨(R u72 Z404 72),(R u92 Z1425 92),(R u59 Z2596 59),Z3951⟩,⟨Z650,(R u34 Z1716 34),Z2958,(R Z4038 u103 103)⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3498,Z4130⟩⟩,⟨⟨(R u65 Z127 65),(R u72 Z1214 72),(R (R Z2297 u47 47) u61 61),Z3827⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R u124 Z2681 124),(R Z3974 u79 79)⟩,⟨Z695,Z1770,(R u63 (R u59 Z3036 59) 63),Z4058⟩,⟨Z963,(R u48 Z2028 48),Z3595,Z4159⟩⟩,⟨⟨(R u1 Z211 1),Z1268,Z2339,Z3874⟩,⟨Z525,Z1504,Z2761,(R Z3994 u103 103)⟩,⟨Z735,(R u98 Z1829 98),Z3323,(R Z4078 u126 126)⟩,⟨(R u82 Z1012 82),Z2109,Z3644,(R u82 Z1012 82)⟩⟩,⟨⟨(R u72 Z287 72),(R u82 Z1322 82),Z2488,Z3929⟩,⟨(R Z590 u28 28),Z1540,Z2859,Z4018⟩,⟨(R u72 Z814 72),Z1898,Z3447,(R Z4110 u103 103)⟩,⟨(R u18 Z1081 18),Z2166,Z3724,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1176 u95 95),(R u48 Z2241 48),Z3793⟩,⟨(R u1 Z417 1),(R u124 (R u92 Z1430 92) 124),(R u59 Z2614 59),(R Z3960 u126 126)⟩,⟨Z654,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4043⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),Z3521,Z4144⟩⟩,⟨⟨Z139,(R u72 Z1224 72),Z2307,Z3832⟩,⟨Z486,Z1479,Z2696,(R Z3978 u79 79)⟩,⟨Z705,(R (R Z1795 u97 97) u103 103),(R u124 (R u92 Z3112 92) 124),Z4062⟩,⟨Z967,(R (R Z2058 u103 103) u112 112),Z3614,(R Z4166 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z1280,Z2362,Z3879⟩,⟨Z536,Z1513,Z2783,Z3998⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1840 98),Z3335,Z4088⟩,⟨Z1039,(R u34 Z2119 34),Z3665,Z1039⟩⟩,⟨⟨Z315,(R u82 Z1332 82),(R Z2538 u97 97),Z3935⟩,⟨Z613,Z1620,(R (R Z2884 u55 55) u64 64),Z4023⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z3460,Z4116⟩,⟨(R u18 Z1094 18),(R u59 Z2180 59),Z3733,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1187,(R u124 Z2257 124),Z3801⟩,⟨(R u1 Z426 1),(R u92 Z1437 92),(R u119 Z2632 119),(R Z3964 u79 79)⟩,⟨(R Z666 u79 79),(R u98 Z1742 98),(R Z2989 u60 60),Z4047⟩,⟨Z924,(R (R Z1982 u47 47) u55 55),Z3538,Z4148⟩⟩,⟨⟨(R u72 Z184 72),Z1230,(R (R Z2325 u111 111) u125 125),Z3852⟩,⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3983⟩,⟨Z717,(R u34 Z1802 34),(R (R Z3198 u61 61) u64 64),Z4068⟩,⟨(R u18 Z983 18),Z2088,Z3619,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1288,(R (R Z2379 u112 112) u126 126),Z3920⟩,⟨Z547,Z1520,(R Z2805 u126 126),Z4008⟩,⟨(R u48 Z781 48),Z1866,Z3351,Z4097⟩,⟨Z1052,(R u34 Z2137 34),Z3684,Z1052⟩⟩,⟨⟨(R u72 Z329 72),(R u59 Z1361 59),(R u34 (R u18 Z2557 18) 34),(R Z3940 u79 79)⟩,⟨Z622,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u59 Z2914 59),Z4028⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),Z3465,Z4120⟩,⟨(R u82 Z1109 82),(R Z2192 u47 47),Z3741,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),Z3762⟩,⟨(R u72 Z401 72),(R u92 Z1421 92),(R u98 (R u82 Z2586 82) 98),Z3947⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),Z2946,Z4034⟩,⟨(R u18 Z894 18),(R u98 Z1936 98),Z3493,Z4127⟩⟩,⟨⟨(R u65 Z118 65),Z1210,(R Z2271 u112 112),Z3816⟩,⟨(R u65 Z446 65),Z1447,Z2653,(R Z3970 u79 79)⟩,⟨Z681,Z1763,(R u63 (R u59 Z3030 59) 63),Z4054⟩,⟨Z951,(R u48 Z2016 48),Z3561,Z4155⟩⟩,⟨⟨(R u1 Z205 1),Z1262,(R u48 Z2331 48),Z3866⟩,⟨Z518,Z1500,(R Z2751 u125 125),Z3988⟩,⟨Z722,(R u98 Z1826 98),Z3318,Z4074⟩,⟨(R u82 Z1009 82),Z2102,Z3637,(R u82 Z1009 82)⟩⟩,⟨⟨(R u72 Z275 72),(R u18 Z1308 18),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3925⟩,⟨(R Z560 u79 79),Z1532,(R u127 (R u119 Z2847 119) 127),(R Z4015 u126 126)⟩,⟨(R u48 Z790 48),Z1877,Z3432,(R Z4107 u103 103)⟩,⟨Z1069,(R u98 Z2157 98),Z3703,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1153 u31 31) u55 55),(R u48 Z2228 48),Z3767⟩,⟨(R u72 Z405 72),(R u124 (R u92 Z1427 92) 124),(R u59 Z2602 59),Z3955⟩,⟨Z651,(R u34 Z1720 34),(R (R Z2959 u123 123) u125 125),Z4039⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z3500,(R Z4132 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R u72 Z1216 72),(R (R Z2299 u47 47) u61 61),Z3829⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R u124 Z2682 124),(R Z3975 u79 79)⟩,⟨Z697,Z1780,(R u63 (R u59 Z3037 59) 63),Z4059⟩,⟨Z964,(R Z2034 u8 8),Z3596,(R Z4161 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),Z1273,(R u48 Z2341 48),Z3875⟩,⟨Z529,Z1507,Z2767,Z3995⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1836 98),Z3325,(R Z4079 u103 103)⟩,⟨Z1023,(R Z2111 u97 97),Z3651,Z1023⟩⟩,⟨⟨(R u72 Z288 72),(R u82 Z1323 82),Z2512,Z3930⟩,⟨(R Z591 u28 28),(R Z1548 u126 126),(R (R Z2880 u55 55) u64 64),Z4019⟩,⟨(R u72 Z817 72),(R (R Z1899 u97 97) u103 103),Z3451,(R Z4111 u103 103)⟩,⟨(R u18 Z1083 18),Z2170,Z3725,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z88,Z1182,(R Z2247 u60 60),Z3794⟩,⟨(R u1 Z420 1),(R u92 Z1432 92),(R u119 Z2621 119),(R Z3961 u79 79)⟩,⟨Z663,(R u98 Z1737 98),Z2965,Z4044⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,Z3524,Z4145⟩⟩,⟨⟨Z161,(R u72 Z1225 72),Z2320,Z3847⟩,⟨Z489,Z1481,Z2700,(R (R Z3980 u79 79) u126 126)⟩,⟨Z707,Z1799,(R u124 (R u92 Z3113 92) 124),(R Z4064 u126 126)⟩,⟨Z970,Z2064,Z3615,Z970⟩⟩,⟨⟨(R u65 Z231 65),Z1282,Z2364,Z3881⟩,⟨Z541,Z1515,Z2789,Z4003⟩,⟨Z777,(R u98 Z1841 98),Z3337,Z4091⟩,⟨Z1044,(R u34 Z2125 34),Z3670,Z1044⟩⟩,⟨⟨Z317,Z1341,(R Z2539 u97 97),Z3936⟩,⟨Z618,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u119 Z2886 119),Z4024⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z3462,Z4117⟩,⟨(R u18 Z1095 18),(R u59 Z2184 59),Z3735,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1189,Z2258,Z3803⟩,⟨(R u65 Z437 65),(R u124 (R u92 Z1438 92) 124),(R u119 Z2633 119),(R Z3965 u79 79)⟩,⟨(R Z667 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u124 Z2994 124),(R Z4049 u126 126)⟩,⟨Z934,(R (R Z1983 u47 47) u55 55),Z3540,(R Z4151 u126 126)⟩⟩,⟨⟨(R u72 Z185 72),Z1235,(R (R Z2326 u111 111) u125 125),Z3854⟩,⟨(R Z510 u66 66),(R (R Z1496 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3984⟩,⟨Z718,(R u34 Z1803 34),(R (R Z3199 u61 61) u64 64),Z4069⟩,⟨(R u92 (R u82 Z998 82) 92),Z2091,Z3620,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1293 18),(R (R Z2381 u112 112) u126 126),Z3921⟩,⟨Z548,Z1525,(R u127 (R u119 Z2834 119) 127),Z4009⟩,⟨Z783,Z1868,Z3380,(R Z4101 u126 126)⟩,⟨Z1057,(R u98 Z2145 98),Z3686,Z1057⟩⟩,⟨⟨(R u72 Z332 72),(R u92 Z1369 92),(R u34 (R u18 Z2560 18) 34),Z3943⟩,⟨Z628,(R (R Z1656 u95 95) u128 128),(R u59 Z2915 59),Z4029⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1918 34),Z3467,Z4121⟩,⟨(R u82 Z1113 82),Z2198,Z3756,(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
