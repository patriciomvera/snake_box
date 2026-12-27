import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2546734 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103366643826858) (lf 3359023) (lf 141838208024582)) (node (lf 47832447049751) (lf 15906513101) (lf 138548935098396) (lf 47832447049751)) (node (lf 106113677910161) (lf 68725987057693) (lf 106113677910161) (lf 106113677910161)) (node (lf 63225610018867) (lf 134706483716307) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 110512261177481) (lf 139100906021021) (lf 3547567) (lf 110512261177481)) (node (lf 87421711769747) (lf 16309199059) (lf 1523770) (lf 87421711769747)) (node (lf 12081004712) (lf 1843297) (lf 12081004712) (lf 12081004712)) (node (lf 3825639475) (lf 139104664576181) (lf 3825639475) (lf 3825639475))) (node (node (lf 1171471) (lf 106115557171377) (lf 3359079) (lf 1171471)) (node (lf 6936696433977169445004) (lf 119311441748119) (lf 123159664394326) (lf 6936696433977169445004)) (node (lf 1342104577746755594) (lf 1908841) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1396146124410372118) (lf 136904768684216) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 10403094675) (lf 13423403142) (lf 3187075) (lf 10403094675)) (node (lf 35736342749213) (lf 136904298930377) (lf 35736342749213) (lf 35736342749213)) (node (lf 166029477363750) (lf 8389501005) (lf 166029477363750) (lf 166029477363750)) (node (lf 106115288719529) (lf 3227907) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 9799024774) (lf 102816283967642) (lf 3309875) (lf 9799024774)) (node (lf 100615985488007) (lf 15906480269) (lf 1294366) (lf 100615985488007)) (node (lf 123705863938193) (lf 15101304989) (lf 123705863938193) (lf 123705863938193)) (node (lf 11289920815357093109778) (lf 134156727894194) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 9597722763) (lf 139101174472877) (lf 3424599) (lf 9597722763)) (node (lf 102814874558611) (lf 16309182611) (lf 136351925076026) (lf 102814874558611)) (node (lf 12215189671) (lf 1585320401054597152) (lf 12215189671) (lf 12215189671)) (node (lf 12148170901) (lf 1117027414004367540) (lf 12148170901) (lf 12148170901))) (node (node (lf 87420906365067) (lf 106115490054320) (lf 3285391) (lf 87420906365067)) (node (lf 1302559) (lf 118761685827734) (lf 133055940280416) (lf 1302559)) (node (lf 102266125508746) (lf 1941731) (lf 102266125508746) (lf 102266125508746)) (node (lf 101167352037526) (lf 942139) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 14161207443) (lf 14564335817) (lf 86871082516496) (lf 14161207443)) (node (lf 6509830175) (lf 14832787659) (lf 6509830175) (lf 6509830175)) (node (lf 1450033) (lf 15906480301) (lf 1450033) (lf 1450033)) (node (lf 136902151184553) (lf 3449251) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 11208351879) (lf 106115557187765) (lf 3506487) (lf 11208351879)) (node (lf 819742003734659206) (lf 5436416017) (lf 138549069316126) (lf 819742003734659206)) (node (lf 1008894837821505680) (lf 14832738461) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 133603213615283) (lf 2007157) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 13624270987) (lf 7084401006900703232156) (lf 3375457) (lf 13624270987)) (node (lf 10671579283) (lf 16443416787) (lf 123158187999296) (lf 10671579283)) (node (lf 11342766217) (lf 123709823844512) (lf 11342766217) (lf 11342766217)) (node (lf 16443187381) (lf 1693419988130267224) (lf 16443187381) (lf 16443187381))) (node (node (lf 114908697059469) (lf 178126521466952) (lf 3506545) (lf 114908697059469)) (node (lf 1288046537603203086) (lf 8120901719) (lf 138554706460786) (lf 1288046537603203086)) (node (lf 12684992683) (lf 15906660523) (lf 12684992683) (lf 12684992683)) (node (lf 35737953558569) (lf 139104664527037) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 116558702747794) (lf 8560262142083443769480) (lf 123154966773776) (lf 116558702747794)) (node (lf 6509830173) (lf 14765670602) (lf 6509830173) (lf 6509830173)) (node (lf 401425) (lf 202317388120112) (lf 401425) (lf 401425)) (node (lf 1531963) (lf 3359007) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13356032135) (lf 103916399665309) (lf 3440961) (lf 13356032135)) (node (lf 1269787) (lf 123159329734856) (lf 123157516910646) (lf 1269787)) (node (lf 160532187676712) (lf 139103322218701) (lf 160532187676712) (lf 160532187676712)) (node (lf 133603213598867) (lf 139104933028083) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 86321394720907) (lf 1441187618913452080) (lf 3514795) (lf 86321394720907)) (node (lf 12550627475) (lf 16443482325) (lf 1835104) (lf 12550627475)) (node (lf 12416524425) (lf 23757471843) (lf 12416524425) (lf 12416524425)) (node (lf 1499191) (lf 136904835801273) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252850312) (lf 14228750536) (lf 3375481) (lf 7674638256168252850312)) (node (lf 87971601760398) (lf 123709622509769) (lf 87971601760398) (lf 87971601760398)) (node (lf 15906250925) (lf 1663147) (lf 15906250925) (lf 15906250925)) (node (lf 8120705081) (lf 139104597409980) (lf 8120705081) (lf 8120705081))) (node (node (lf 3691241495) (lf 14027432139) (lf 102265050841116) (lf 3691241495)) (node (lf 6510092321) (lf 120960373571738) (lf 6510092321) (lf 6510092321)) (node (lf 105564995944616) (lf 7852679267) (lf 105564995944616) (lf 105564995944616)) (node (lf 103916399648939) (lf 3522847) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 1138823) (lf 103366643826842) (lf 3440943) (lf 1138823)) (node (lf 100615985488019) (lf 14027432077) (lf 100066161770526) (lf 100615985488019)) (node (lf 123705863954577) (lf 15101305045) (lf 123705863954577) (lf 123705863954577)) (node (lf 32439284424723) (lf 134706483716275) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 109962438189190) (lf 106115557138589) (lf 3293509) (lf 109962438189190)) (node (lf 87421711769739) (lf 16309215443) (lf 117660227125306) (lf 87421711769739)) (node (lf 1368103) (lf 1585320401323098192) (lf 1368103) (lf 1368103)) (node (lf 7852204085) (lf 139104933028053) (lf 7852204085) (lf 7852204085))) (node (node (lf 2080514063) (lf 106115557171361) (lf 3424615) (lf 2080514063)) (node (lf 8117288054694580748428) (lf 118761685926086) (lf 133055269191766) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 991337) (lf 102815948431499) (lf 102815948431499)) (node (lf 101717107957911) (lf 1121530463204868280) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 12013707411) (lf 14027399367) (lf 3277179) (lf 12013707411)) (node (lf 53328528793629) (lf 1008925627905638600) (lf 53328528793629) (lf 53328528793629)) (node (lf 166029477363726) (lf 8389500973) (lf 166029477363726) (lf 166029477363726)) (node (lf 136902151184567) (lf 3293443) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 1105927) (lf 1548349) (lf 3359031) (lf 1105927)) (node (lf 118208171532423) (lf 1712209) (lf 117658348077086) (lf 118208171532423)) (node (lf 123708011454621) (lf 16980353237) (lf 123708011454621) (lf 123708011454621)) (node (lf 102816619602099) (lf 134156727763122) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 10403029131) (lf 139101174472861) (lf 3490135) (lf 10403029131)) (node (lf 102814874558603) (lf 1089988771796639890) (lf 138550948364346) (lf 102814874558603)) (node (lf 11275657350) (lf 123709890961617) (lf 11275657350) (lf 11275657350)) (node (lf 16443154611) (lf 1135041812513849524) (lf 16443154611) (lf 16443154611))) (node (node (lf 87420906365063) (lf 106115490054304) (lf 3375473) (lf 87420906365063)) (node (lf 1288047087694594070) (lf 118211594469526) (lf 136354475212896) (lf 1288047087694594070)) (node (lf 1417261) (lf 1941707) (lf 1417261) (lf 1417261)) (node (lf 100617260679318) (lf 207816020082746) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12013756563) (lf 15638077641) (lf 102264245534736) (lf 12013756563)) (node (lf 53328528793617) (lf 14832787611) (lf 53328528793617) (lf 53328528793617)) (node (lf 401453) (lf 139104127393965) (lf 401453) (lf 401453)) (node (lf 864792845495992488) (lf 3482023) (lf 864792845495992488) (lf 864792845495992488)))) (node (node (node (lf 13355835527) (lf 106115557187757) (lf 3522871) (lf 13355835527)) (node (lf 963857191810515078) (lf 6510223377) (lf 102266795671606) (lf 963857191810515078)) (node (lf 1008911880453079196) (lf 16980353181) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 102816619585683) (lf 68727597867093) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 11476885643) (lf 9298010295745849426076) (lf 3440993) (lf 11476885643)) (node (lf 102815008776331) (lf 14832836821) (lf 136352327729216) (lf 102815008776331)) (node (lf 15637749927) (lf 123709823778976) (lf 15637749927) (lf 15637749927)) (node (lf 12685058197) (lf 1693419988130267192) (lf 12685058197) (lf 12685058197))) (node (node (lf 6493974569610265067656) (lf 1679561) (lf 3539313) (lf 6493974569610265067656)) (node (lf 88521357615255) (lf 8120967257) (lf 138555109113976) (lf 88521357615255)) (node (lf 15906218155) (lf 15906463915) (lf 15906218155) (lf 15906218155)) (node (lf 4362543159) (lf 139104664395965) (lf 4362543159) (lf 4362543159))) (node (node (lf 116560313360530) (lf 1679563) (lf 133050571571216) (lf 116560313360530)) (node (lf 53330676293661) (lf 120960373571738) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362477609) (lf 202317387923504) (lf 4362477609) (lf 4362477609)) (node (lf 3959840811) (lf 3440927) (lf 3959840811) (lf 3959840811)))) (node (node (node (lf 7305658333200028598407) (lf 139100906021045) (lf 3473729) (lf 7305658333200028598407)) (node (lf 32437673631771) (lf 114912656949392) (lf 136351656640566) (lf 32437673631771)) (node (lf 1417385) (lf 123709890863261) (lf 1417385) (lf 1417385)) (node (lf 837769598330101906) (lf 136905641320661) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 95117487743115) (lf 1441187618913452064) (lf 3539297) (lf 95117487743115)) (node (lf 12550627467) (lf 14832803989) (lf 1982578) (lf 12550627467)) (node (lf 15637881001) (lf 1982691) (lf 15637881001) (lf 15637881001)) (node (lf 1396146674501828646) (lf 136905574121688) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 7674638256168252833928) (lf 1630279) (lf 3424633) (lf 7674638256168252833928)) (node (lf 87421510402190) (lf 136904298930391) (lf 87421510402190) (lf 87421510402190)) (node (lf 12684992653) (lf 15235375275) (lf 12684992653) (lf 12684992653)) (node (lf 8120639529) (lf 139104597278908) (lf 8120639529) (lf 8120639529))) (node (node (lf 5838725143) (lf 14832738507) (lf 105563585773596) (lf 5838725143)) (node (lf 88521357631633) (lf 14094516378) (lf 88521357631633) (lf 88521357631633)) (node (lf 97318323159184) (lf 7852679251) (lf 97318323159184) (lf 97318323159184)) (node (lf 103916399648923) (lf 3178789) (lf 103916399648923) (lf 103916399648923))))) (node (node (node (node (lf 1204359) (lf 103366643761306) (lf 3457327) (lf 1204359)) (node (lf 118208171532435) (lf 15906611405) (lf 102265185058846) (lf 118208171532435)) (node (lf 123708011454623) (lf 15101305037) (lf 123708011454623) (lf 123708011454623)) (node (lf 63225878470707) (lf 134706483585203) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1812062219) (lf 139101174472885) (lf 3342661) (lf 1812062219)) (node (lf 102815008792731) (lf 14430134419) (lf 123157785346106) (lf 102815008792731)) (node (lf 450599) (lf 1585320401323098144) (lf 450599) (lf 450599)) (node (lf 12416622771) (lf 139104933028021) (lf 12416622771) (lf 12416622771))) (node (node (lf 2080497675) (lf 106115557105825) (lf 3457383) (lf 2080497675)) (node (lf 8117414157133615939732) (lf 118761685926038) (lf 136353804124246) (lf 8117414157133615939732)) (node (lf 12550774955) (lf 136904835670185) (lf 12550774955) (lf 12550774955)) (node (lf 101167352135846) (lf 1024115) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403111059) (lf 14564270279) (lf 3383707) (lf 10403111059)) (node (lf 2214846481) (lf 1117012018962530504) (lf 2214846481) (lf 2214846481)) (node (lf 166029477330958) (lf 16980484301) (lf 166029477330958) (lf 166029477330958)) (node (lf 136901614297257) (lf 3326211) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 10134560903) (lf 35738222026781) (lf 3424567) (lf 10134560903)) (node (lf 118209782210711) (lf 6510223437) (lf 123155906297886) (lf 118209782210711)) (node (lf 123708011454609) (lf 14832803997) (lf 123708011454609) (lf 123708011454609)) (node (lf 133602945179827) (lf 1099011914909499570) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10403045515) (lf 139100905971869) (lf 3539287) (lf 10403045515)) (node (lf 12550643867) (lf 14564368595) (lf 1572928) (lf 12550643867)) (node (lf 11879653543) (lf 123709890961569) (lf 11879653543) (lf 11879653543)) (node (lf 12685090997) (lf 1135043461982617780) (lf 12685090997) (lf 12685090997))) (node (node (lf 79174434898054) (lf 106115489988768) (lf 3457393) (lf 79174434898054)) (node (lf 1288047087694594062) (lf 1777753) (lf 138553498501216) (lf 1288047087694594062)) (node (lf 4094009387) (lf 1941675) (lf 4094009387) (lf 4094009387)) (node (lf 1515577) (lf 2072701) (lf 1515577) (lf 1515577))) (node (node (lf 14161240211) (lf 15638143177) (lf 105562780467216) (lf 14161240211)) (node (lf 2214830097) (lf 14832722075) (lf 2214830097) (lf 2214830097)) (node (lf 401449) (lf 138554371571884) (lf 401449) (lf 401449)) (node (lf 1116994424628740264) (lf 3514795) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 11208417415) (lf 106115557187741) (lf 3350935) (lf 11208417415)) (node (lf 963870386419851410) (lf 123709085556881) (lf 1490998) (lf 963870386419851410)) (node (lf 8265006124671624773776) (lf 139103322218709) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 133603213631667) (lf 68727597867061) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13624369291) (lf 9298023808193998979228) (lf 3473761) (lf 13624369291)) (node (lf 10671579275) (lf 16443449557) (lf 138551351017536) (lf 10671579275)) (node (lf 12416589993) (lf 123709555343520) (lf 12416589993) (lf 12416589993)) (node (lf 16443220149) (lf 1693419988130136120) (lf 16443220149) (lf 16443220149))) (node (node (lf 7674566190327676371080) (lf 1745097) (lf 3309941) (lf 7674566190327676371080)) (node (lf 87971601793174) (lf 123709622509781) (lf 87971601793174) (lf 87971601793174)) (node (lf 12685025453) (lf 1859787) (lf 12685025453) (lf 12685025453)) (node (lf 66524816023607) (lf 139104127525053) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 1237015) (lf 13758980235) (lf 138548129792016) (lf 1237015)) (node (lf 4362346513) (lf 14765670554) (lf 4362346513) (lf 4362346513)) (node (lf 106114751766673) (lf 202317119488048) (lf 106114751766673) (lf 106114751766673)) (node (lf 3959840795) (lf 3473695) (lf 3959840795) (lf 3959840795)))) (node (node (node (lf 92918464454791) (lf 103916399599773) (lf 3506497) (lf 92918464454791)) (node (lf 32437673615379) (lf 1728595) (lf 138550679928886) (lf 32437673615379)) (node (lf 1482921) (lf 139103322218653) (lf 1482921) (lf 1482921)) (node (lf 1089971177462849682) (lf 136905641320629) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 918828891648401546) (lf 1441187618913386528) (lf 3260771) (lf 918828891648401546)) (node (lf 6862900449933387776138) (lf 1761367) (lf 2031736) (lf 6862900449933387776138)) (node (lf 15637749897) (lf 196819561496614) (lf 15637749897) (lf 15637749897)) (node (lf 1396146674501828630) (lf 136905574121656) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 3422773267) (lf 118210990497927) (lf 3449251) (lf 3422773267)) (node (lf 1318945) (lf 136903762043081) (lf 1318945) (lf 1318945)) (node (lf 15906349229) (lf 129757540335786) (lf 15906349229) (lf 15906349229)) (node (lf 106115288719541) (lf 139104060407996) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 5838921751) (lf 15906480331) (lf 1277980) (lf 5838921751)) (node (lf 106113677910173) (lf 1810525) (lf 106113677910173) (lf 106113677910173)) (node (lf 1466419) (lf 7852679219) (lf 1466419) (lf 1466419)) (node (lf 103916399583387) (lf 3326245) (lf 103916399583387) (lf 103916399583387))))) (node (node (node (node (lf 1204363) (lf 846779546229620890) (lf 3522863) (lf 1204363)) (node (lf 118209782145171) (lf 14832738445) (lf 105563719991326) (lf 118209782145171)) (node (lf 106113677893777) (lf 16980386013) (lf 106113677893777) (lf 106113677893777)) (node (lf 63225610002451) (lf 134156727894226) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 2885804043) (lf 106115557073053) (lf 3359063) (lf 2885804043)) (node (lf 10671595675) (lf 133605092909203) (lf 133053390143546) (lf 10671595675)) (node (lf 100616656707719) (lf 1585320401323032608) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058227) (lf 1135043461982863540) (lf 12685058227) (lf 12685058227))) (node (node (lf 2080497671) (lf 106115288670369) (lf 3539303) (lf 2080497671)) (node (lf 8117414157133615939724) (lf 972895731106496662) (lf 138552827412566) (lf 8117414157133615939724)) (node (lf 12550758539) (lf 15638003880) (lf 12550758539) (lf 12550758539)) (node (lf 101167352135830) (lf 1024059) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 12013723795) (lf 15638012103) (lf 85771570872336) (lf 12013723795)) (node (lf 4362346527) (lf 1117015867454554312) (lf 4362346527) (lf 4362346527)) (node (lf 166029074677774) (lf 16980484269) (lf 166029074677774) (lf 166029074677774)) (node (lf 136902151184565) (lf 3350935) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 10134610055) (lf 68723839311901) (lf 3473719) (lf 10134610055)) (node (lf 118209782145159) (lf 6510223433) (lf 133051511095326) (lf 118209782145159)) (node (lf 864779649745649808) (lf 16980353229) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 102816485367955) (lf 133605831098546) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 11476787339) (lf 139100905906333) (lf 3318163) (lf 11476787339)) (node (lf 102815008776339) (lf 14832804051) (lf 117660629778496) (lf 102815008776339)) (node (lf 12416524455) (lf 123709823844560) (lf 12416524455) (lf 12416524455)) (node (lf 12416622741) (lf 2039929) (lf 12416622741) (lf 12416622741))) (node (node (lf 86871083442314) (lf 106115221553312) (lf 3482023) (lf 86871083442314)) (node (lf 1288047087694561294) (lf 6510288983) (lf 136355683172466) (lf 1288047087694561294)) (node (lf 11879686315) (lf 15906660555) (lf 11879686315) (lf 11879686315)) (node (lf 35737953558581) (lf 139104664527069) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 14161436819) (lf 14564270217) (lf 1179664) (lf 14161436819)) (node (lf 4362346525) (lf 14161633435) (lf 4362346525) (lf 4362346525)) (node (lf 532529) (lf 202317388120144) (lf 532529) (lf 532529)) (node (lf 1116998273120764072) (lf 3547567) (lf 1116998273120764072) (lf 1116998273120764072)))) (node (node (node (lf 13355901063) (lf 139101174472891) (lf 3375425) (lf 13355901063)) (node (lf 963870385950048390) (lf 123709085524113) (lf 117659958689846) (lf 963870385950048390)) (node (lf 1008911880453062800) (lf 123709890928797) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 133602945163411) (lf 13724936101522781667380) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 13624500363) (lf 1581121) (lf 3490145) (lf 13624500363)) (node (lf 12550660251) (lf 14564368533) (lf 1753174) (lf 12550660251)) (node (lf 15637815465) (lf 1859683) (lf 15637815465) (lf 15637815465)) (node (lf 9002857885867424759956) (lf 1693419987324829752) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 7674638247921714299016) (lf 1745101) (lf 3252619) (lf 7674638247921714299016)) (node (lf 87971601793166) (lf 136903762043093) (lf 87971601793166) (lf 87971601793166)) (node (lf 11879686285) (lf 1859755) (lf 11879686285) (lf 11879686285)) (node (lf 8120639543) (lf 139104597410012) (lf 8120639543) (lf 8120639543))) (node (node (lf 2080563219) (lf 1663115) (lf 86871887822876) (lf 2080563219)) (node (lf 6509830161) (lf 14765605018) (lf 6509830161) (lf 6509830161)) (node (lf 106114751733905) (lf 1990771) (lf 106114751733905) (lf 106114751733905)) (node (lf 3959775259) (lf 3490079) (lf 3959775259) (lf 3959775259)))) (node (node (node (lf 110510650499207) (lf 139100906021037) (lf 3522881) (lf 110510650499207)) (node (lf 32437673615371) (lf 14430150867) (lf 105565599039546) (lf 32437673615371)) (node (lf 1482925) (lf 9298167940976408625308) (lf 1482925) (lf 1482925)) (node (lf 1089973376486105234) (lf 139104664576213) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 918828892453707914) (lf 1441187618644951072) (lf 3342691) (lf 918828892453707914)) (node (lf 121506840682651) (lf 1540279456911474710) (lf 2064508) (lf 121506840682651)) (node (lf 1400875) (lf 196819158614054) (lf 1400875) (lf 1400875)) (node (lf 1396146674501730326) (lf 136905573990584) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 10134659219) (lf 14362935495) (lf 3539321) (lf 10134659219)) (node (lf 2214846493) (lf 136904298930389) (lf 2214846493) (lf 2214846493)) (node (lf 15906218125) (lf 1941613) (lf 15906218125) (lf 15906218125)) (node (lf 136901614297269) (lf 3162371) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 30238650327059) (lf 14832771277) (lf 123155772080156) (lf 30238650327059)) (node (lf 123705863954589) (lf 53332555767837) (lf 123705863954589) (lf 123705863954589)) (node (lf 32439284441139) (lf 64329148424243) (lf 32439284441139) (lf 32439284441139)) (node (lf 102816351084699) (lf 3244331) (lf 102816351084699) (lf 102816351084699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11b226ac2a30585 0x96226bc17102de 0x119422044d984d2 0xfc623283f08883) (w 0x117420144db882e 0x137e232841689bb 0x116a20fc3ef083d 0x138e20c84e188ba)) (q (w 0x10ca272c4650801 0xca422dc45b08ba 0x13a61a183b089cf 0x33c275c3f10861) (w 0x13be232845889db 0x1002278c4650861 0x13bc205440189be 0x13be13c84d889bf))) (q (q (w 0x5821fcc3ef07f1 0x5bc11f44f3824a 0x101422783f489eb 0x13de0cc8008889f) (w 0x6ea27cc08d01b5 0x6c41d644fb83aa 0x98c13482c889fb 0x140622780cc89ff)) (q (w 0xf62281c1a50335 0x13ba282c15102a6 0xbd41988333055a 0xe641c5450785ee) (w 0x121c11584908a13 0x143621c84368a17 0xfa4206450f883a 0x1446275832687d3)))) (q (q (q (w 0x1092289c1550465 0xf9e1fe825107ce 0xff618c831504b1 0x8a41ee81590499) (w 0x14561838506884b 0x594202c3eb0809 0x119420545178836 0x146e27183b48a33)) (q (w 0x6fc28ec519082d 0x14861f684108a3f 0xfcc214c45d0851 0x109e23284268a47) (w 0x11961fb85210381 0x9621f7c3ef080d 0xfb41fb4407861e 0x12c40ea84ca87db))) (q (q (w 0xe641df43f78932 0x149e05d82048a4b 0x84c124814f0401 0x14ae10b82028a53) (w 0xb12296c0b701b5 0x145c11e452f854a 0x14ce05880d48a63 0x2c400445358106)) (q (w 0x14e61cc83ba8a6f 0x1212206c4dd0819 0xf141e3848f032a 0x113c06744dd8922) (w 0xfac226453b82ca 0x46c08f81ec889b 0x4a609781288a7b 0x80a119c1ad0465))))) (q (q (q (q (w 0x59a29fc1a5035a 0x11841ef4541881a 0xf7e08c800107f6 0x132a1fdc2d30769) (w 0x100411e446183ae 0x137c1db454382c6 0x2dc17a44df837e 0xde01b82fa8a8b)) (q (w 0xcfa1fdc1d707f5 0xfac207433f824a 0x103e1a183b687d7 0xbc4203c30b080d) (w 0x2e415282fa8a8f 0x152e15a83a88a93 0x8122a6c1ab07b5 0x2e417a454f85d6))) (q (q (w 0xf740da83d68aa3 0xfae1f584448aa7 0x822222c2b10555 0xae41ee4555816e) (w 0x156608280d48aaf 0x9822adc21707b5 0xb2c162855d84ca 0x158615182fa8abf)) (q (w 0x962221c45d0885 0x64165445d860a 0xacc12c4563802a 0xb5416c82588acb) (w 0x15a607f83328acf 0xd722b5c2e104b1 0x6c41d5456d8676 0x11722b7c3bb0782)))) (q (q (q (w 0x4ec1a345718606 0xbea2b9c3bb077e 0x4bc095457584ee 0x72c2bcc1c70aef) (w 0x93c0d6824c8af7 0x47408f817b0afb 0x66c0d3824a8aff 0x60c1ef45818a06)) (q (w 0x6d41d6417f82fe 0x7b22c1c3d30307 0x9341258585826a 0x162602480d68b0f) (w 0x72a2c5c3370711 0x9fc198458d832a 0x94c12b82e5066a 0x16460ca82088b1f))) (q (q (w 0x4740ee812b0389 0x165610982048b27 0x92a08cc3e70231 0xcc21f3c24f02aa) (w 0xf5a2cbc33304d2 0xd141dd4599856a 0x12408180d68b37 0x167e01082588b3b)) (q (w 0x11422d0c2930651 0xa8c16244398872 0xc3c13982f688a3 0xbd415c83868b47) (w 0xb3c19245a58542 0x16a618383da8b4f 0x16ae1dd813b077d 0x16b616582650589)))))) (q (q (q (q (q (w 0x16be13f828700ad 0x16c60658523057d 0x16ce17d827b05e9 0x16d603581fb0179) (w 0xe3a2dbc07b0195 0xa5419945b9832a 0xe141d445bb821a 0x146c11d45bd8356)) (q (w 0xcc4084829a8a37 0x16fe12b8255065e 0x8222e0c0b70405 0xd6e05b82fb06b6) (w 0x8022b5c2df0ad5 0xca22e1c1ab036a 0x26c06545c589d6 0xb4c27383b68b8f))) (q (q (w 0x10e421b44e78686 0x10e605380d6886f 0x6f4215c5210855 0xafc29180ce8a43) (w 0x17162e280ca8a47 0x92a2e4c1470b21 0x13c420545cb8456 0x13c60a384f68817)) (q (w 0xb12209c4210825 0xb0a210c2c3002e 0xf0227bc42104c2 0x5409545cd83ca) (w 0xbc22e7c1c5038e 0x32a13ec28504fa 0x10a415f45d18102 0xe641eb45d38866)))) (q (q (q (w 0x9cc18282f08bab 0x176609983468baf 0xbc2128c42304a1 0x6ac1d6442384e6) (w 0x7222edc387071e 0xacc17845638ac6 0x177e05d82fa8bbb 0xf5a2f0c35505e1)) (q (w 0xcd218ac39f062a 0x80a2f1c3330566 0xff41eb45e5842a 0x17a60e9823e8bcf) (w 0x160a2f5c1e3077d 0xc5c2df45838572 0xf8e1f180008b7f 0x21f2c3e50001))) (q (q (w 0x118c1e5400187c2 0x622b80008797 0xf8a1f0c4490879 0x10bc12843e3885e) (w 0xf9620a83e484a3 0x25a20ac2b10b79 0x1a42bd442f801e 0xf8c204443d800a)) (q (w 0xe24158838e87c7 0x22404180088813 0x115e113824c8893 0x31c02f81b300e5) (w 0xcca02fc0d50186 0x6ce18d82950212 0x8fc231c4e3076d 0x162e0be858a89c7))))) (q (q (q (q (w 0x16f60cb8083038d 0x7122f6c21707b9 0x1ec2d845ef825a 0x17ce15883da8be3) (w 0xdba2fac07d057d 0x394291436f86be 0x362291c2d100f6 0xdfc1da45f78096)) (q (w 0xd8408c45f9837a 0x5540bd411986c6 0xbd21b0c24f0496 0xf5a1b1c5b70132) (w 0x7840bd45fb8746 0x10f6037843c8bfb 0xb2a2ffc1b50751 0x17fc1ee46018026))) (q (q (w 0xacc2cc45ff87ae 0x8ea301c5ff0b33 0x68c1cb460581f2 0xe220d1c3b1076e) (w 0x99417343978742 0x143e28783248c0f 0xbda2bac0bb0ae9 0x13a2304c0bb04ee)) (q (w 0x85c102460b86f6 0x174e2e983248c1b 0x96e12d80750595 0x814307c1a70339) (w 0x32a309c2090c23 0x75c27345118a22 0x51c05582048c2b 0xbdc03682aa8c2f)))) (q (q (q (w 0xc1413985d70c33 0x1ac0e3461b84ae 0x84c0a282048c3b 0x18861b285fe8c3f) (w 0x962311c1950389 0xb22186c311061a 0x78c124462584ba 0x7240d2819e8c4f)) (q (w 0xf5410246298396 0xb7416b82588c57 0x18b6019814885af 0x9fe159827f09b1) (w 0xbc226cc3ab077d 0x77c1de46198c32 0x87c1ee462f874a 0x86c1ed463186ce))) (q (q (w 0x7f41ae4633874a 0x9cc2d1836507ba 0x814035819c8c6b 0xd341e886378402) (w 0x18ee19d86348c73 0xf7231ec1b50755 0xeaa31fc367045e 0xf6a320c347023a)) (q (w 0xc3c2ea464382ba 0xa8c13e82d68c8b 0x191e0ca820284fb 0x9f616b827d0c89) (w 0x922322c0b70409 0x6542e746498426 0x1936183832e8c97 0x15ca327c137068d))))))) (q (q (q (q (q (q (w 0xf62328c2550746 0xb3c2fa465386ce 0x101c2fd82588beb 0x188631082588bf7) (w 0x80222dc45b0649 0xdfc0de4655842e 0x195e04080ce86ff 0x92a32cc1070495)) (q (w 0xa8c1c3465b83c6 0x197e05d85c88cbb 0x66a1cdc39b070d 0x6641044661834e) (w 0x94612884548cc7 0xa4c2d0843706e9 0x115604180d4886f 0xefa310c3fd0c41))) (q (q (w 0xe841ed4665874a 0x19a603782aa8ccf 0xef4335c2b50755 0x126e0ec849a8cdb) (w 0x124a337c1470411 0xc5c12c4671878e 0x2dc17d43178636 0x19ce05682048637)) (q (w 0x19d615a82ad070d 0x117233bc1a707b5 0x3fc06b445d8566 0x19ee0c882008cf3) (w 0x68a33ec2b505c9 0x5d422b41a384a2 0x115e111824a84a3 0x89e11382230241)))) (q (q (q (w 0x138e0b7834309c5 0x802274c4e109d1 0x25a33fc20500d6 0x10c41924681800e) (w 0x3140ad803c8d07 0x101c17a403d8186 0x15bc32085728d0b 0x19060d5819c8adf)) (q (w 0x1a1e033800f0011 0x1a2612c82b305e9 0x2228fc51f047d 0x214299468b80ce) (w 0x1a36152855e8a67 0xe3a347c2a3071d 0x1a4615183870356 0xe3a0a6c14d07bd))) (q (q (w 0xf7e15186910336 0x147a344c5b30d11 0x8440ce451f83a6 0xdb2348c2050412) (w 0x21406a4693850a 0x61410484a08d2b 0x2d406b418582fa 0x4bc0cf81c68d2f)) (q (w 0x1a66314812b023a 0x5822f4c16f0bd1 0x99c16444018802 0x14640dd469b84da) (w 0xd542ee469d882e 0x18f61e9863c8bbb 0xb2c16280130ab9 0xbdc142835c8abb))))) (q (q (q (q (w 0x44314469f84e6 0x5bc2a146a18d32 0x2c403480da8d47 0x29c18982f68d4b) (w 0x1a0600186808d4f 0xdce1af828b06e5 0x177c15582af05ed 0x714044868a8d53)) (q (w 0xabc15546ab8392 0xc2c2f986848d5b 0xdac1ee430b84aa 0xd740fc819a86d7) (w 0xf5c1ec827b034e 0x7e41ae45f386ca 0x1a161eb83d905d2 0xbda2a7c3d50a9d))) (q (q (w 0xd342a783db03f6 0xef428186850696 0x1bc2f9825904da 0x19d41cc8389070e) (w 0xd9c10f83d88a9f 0x16ac28181a50242 0xe1c037854f077e 0x11ba2a7c3990712)) (q (w 0xbda2f9c4890086 0x16be02085f30b5e 0x11fc258820f0d45 0x5bc256420f899a) (w 0x10ec1f781630d0b 0x16c06e820f064a 0xbf41828311050e 0x4dc2d782cd05ee)))) (q (q (q (w 0x9b412c8347027a 0xa4c23742878cea 0x6a357c3750d47 0x6e16d809504be) (w 0x139422586af0972 0xa1c02784d702c6 0x17641a0838900de 0xd1c09e81370b5e)) (q (w 0xe1c33a826d04b2 0xbdc18282e2809f 0x25613682590116 0xbdc1828311041d) (w 0x58c272844b0d5e 0x9b412c834109ae 0x37406d804b0082 0x13c33a809501aa))) (q (q (w 0x13c40fc824904e6 0x153c09f814703fe 0x4dc33a82590772 0x9b41a3811d0336) (w 0x13e1c4838700de 0x96204ac1250931 0x7e633a826d0d3e 0x4940b780810a75)) (q (w 0x122424a84ad096e 0x45608a80570082 0x12ba107c081057d 0x10a420b820f0bd2) (w 0x83e06683f307e2 0x1f40b781250a3d 0x1254107848b090e 0x45400dc01b0082)))))) (q (q (q (q (q (w 0x2b41ae80090512 0xa8c1758609016e 0x66c166829d04e6 0xe241c3806f023a) (w 0xccc17141158132 0x92408a820f85d6 0x1bc08e819b03f6 0x13c0fc83b90712)) (q (w 0xd1c2ec813d026e 0x9b41c3867504b2 0x83a08ac3870546 0x7e408a80dd0546) (w 0xe1c33a826d009e 0x9cc18282f6809f 0x7a409c801a822b 0x241ae83690242))) (q (q (w 0x2640ff80b701ba 0x9cc08a83330c12 0xb84094856b08ba 0x140c0d282cd053a) (w 0xe24037804f077a 0x17d200dc3870546 0x17d2094c07d0a42 0x4a425b41398856)) (q (w 0x6c094c4b9092a 0x73414e817d0546 0xe241c3804f077a 0x187c0f481208037) (w 0x26c23e404f834a 0xb8a09ec4a10912 0x47c0a441f984d2 0xd7401981ff0336)))) (q (q (q (w 0x15ac277828105ee 0x1bc15181f90656 0x6c33a8389070e 0xbbc02781ea8037) (w 0x13e0378503034a 0xbac19781cd0251 0x13c1ae815d040a 0x5142b9826b0cba)) (q (w 0xeec28181a50242 0x5f400d83bf0b56 0xe241c3806f053a 0xf6415c83a88037) (w 0xe2420484fc809f 0x52622d83b48253 0x18c20f5c1ad0401 0x13e10f8367009e))) (q (q (w 0x18da0fcc4410679 0x155c1d4420f843e 0xa1e32183d684bf 0x7aa188c06b0395) (w 0x97c1d341eb834a 0x3dc14984e684bf 0x286050869486d3 0x22057c0af0d29)) (q (w 0x36a1d3c0490096 0x67410143b98026 0x116e02680da8857 0x22c1dc445d8d16) (w 0x10ae29f842a8773 0x2cc06b802f0409 0x35c343820289cf 0x140e1cc83d889e3))))) (q (q (q (q (w 0x14c02c8283007d 0x139e27384f08a43 0x93a278c2110495 0x1084048455783d2) (w 0xa5c12c45af858a 0x9b42ec4295852a 0xf022fac3bd077e 0xeac15a82550bb2)) (q (w 0x88433945d98bea 0x1a1e10b82488c87 0xf6201ac0350179 0x1a1a34ac3a50436) (w 0x2b417a469f83d2 0x8b611683da8d63 0x1242359c0f108ed 0x192235ac485078e))) (q (q (w 0x78c0e246b783c6 0x1aee16884a88d73 0x132a35ec1e30781 0x130235fc2d1059e) (w 0x78412744c185a6 0x20c18884548d83 0x1b0e037819e8623 0xa6a362c1ab070a)) (q (w 0x1312363c25504ae 0x12da260c6bf0982 0x9d417944c5859e 0x99c27b4275860a) (w 0x19c0cf42f38586 0x482364c1c9038a 0xf02365c1e903ce 0x80a366c2c304ce)))) (q (q (q (w 0xbf417a46cf831e 0x5d40bb81208da3 0x1b5618485068da7 0x5ea36bc5670669) (w 0x1ec24b46d9852a 0x18f615c863c892f 0x1b32027c11f009d 0xc3c31a46cd85ba)) (q (w 0xc3e187863a8c6b 0x102620483ad0711 0x2f2300c00f0c01 0x92231dc003000a) (w 0x77412446db8a7a 0x1b7e2b585ea8dbb 0x4aa370c3c7098d 0x722371c19f000a))) (q (q (w 0x187422a46e5801e 0xa6c197461d8106 0xabe12a8257055e 0x115a2e5c0fd0b95) (w 0x6d41de445781fa 0x89e113824a8dcf 0xb12374c343099d 0x19404846eb8562)) (q (w 0xa26144803e8123 0x462376c0650405 0x4b431141198522 0x62c09042918c96) (w 0xac615883aa8ddf 0xeca2b7c2b90add 0xa8c21046f18686 0x1bd605682f68de7)))))))) (q (q (q (q (q (q (q (w 0x1bde0ba81770ddd 0x93237cc1950401 0x540e346fb829e 0x71a37ec1950c46) (w 0x5600a81270dde 0xf6237fc1b10711 0x9942b2470184be 0x13a2b2c2c50596)) (q (w 0x1c0e10981450df2 0x1c161d182b3077d 0xf02008c0110dc9 0xeaa372c26b04d2) (w 0x11a21d5c1950316 0x21c0e3470782e2 0x1b4614e86d08e13 0xf02336c66d0d79))) (q (q (w 0x137a335c3bd0cd6 0x137e0eb82d100fa 0x1c2e0ef81e50241 0x8e2386c21b0405) (w 0x78409045178a2e 0x1c4609284948e1f 0xf62389c3990779 0xc4c0884715842e)) (q (w 0x11c4076847e8e2f 0x125e03c84968e33 0x1c6e07280e908e1 0xbd238ec2250495) (w 0x16ce15185b30aca 0x1c7e133826d09a9 0x1c86131826909a9 0x532391c081037d)))) (q (q (q (w 0x5360b28161004e 0xcf2392c1010499 0x162a1bcc3b306f2 0xecc27d833d0722) (w 0xece27083e90886 0xcf2221c1450df1 0x3c06a43eb87d6 0x162e0b7823c89f7)) (q (w 0x1322393c3c70999 0x5e2394c4cd078a 0x18d43164179826a 0x6541c5462d86ba) (w 0x1cb60ba824c8e57 0x1812397c10501ad 0x139c06a441f883e 0x502302c0a509cf))) (q (q (w 0x5060b08165004e 0x22245c4970915 0x51c29340a98152 0x28e05185888a4f) (w 0x85405280fd09cd 0xaa6154838a8b13 0x1cc61ce81e7077d 0x130a22bc1e708ad)) (q (w 0xe641ed47338792 0xf5c145836e8e6b 0xdbe1668391065e 0x92a39bc2290241) (w 0x14f4119473983ce 0x14f637084a28467 0x1cda370c16f02c1 0x5a40b2473b844a))))) (q (q (q (q (w 0x1cfe1a485d48e7b 0x17623a0c3650ad5 0xf622ecc5f50356 0x193a3a1c1b1035a) (w 0x193e292871304da 0xe941a3826d077d 0x6341cb47458c5e 0x69c0d681c4872f)) (q (w 0xe8c1a586188e8f 0x130e1e284c28e93 0xca20c4c3e30311 0x54411a43e389da) (w 0x59a11ac2030412 0x1740c4444f889e 0x626166868280bb 0x13b6324814f0b29))) (q (q (w 0xeaa0dec40b0379 0x9b4171440b8572 0xace1df83bd0566 0xbe224dc1d30935) (w 0x80c1ee841506a6 0xc4c11080ad07b6 0x2a605580a885f3 0x105609086ef0e19)) (q (w 0x1a0e05d80b90011 0x1c361b3822f0a05 0xefa2a0c5410381 0x64410143ab8756) (w 0x30e13f80c28e97 0xef2079c0f308f9 0xf1c24f439d873a 0x1d3e0a781208e9b)))) (q (q (q (w 0x1c1a3a8c2250241 0xfbc1fc8165019a 0x12a41e384d28e0f 0x47408f817a8ea7) (w 0x1d5e0b8846e8eab 0x1342071c0e30b8d 0x129a2e3c3c9078e 0x129e2e384ab078a)) (q (w 0x119a255c3c7097d 0x129204dc46b0136 0x9dc00445c78e4e 0x1cb6109872c8e4f) (w 0x68a359c0e90d65 0x10c42d382ff0686 0xa3c14683c909c2 0x38c2e283f307e2))) (q (q (w 0x128423e84bd027a 0x1ccc25140e380f6 0xa3616984bc8347 0x12a2147c63f0241) (w 0xd0c21b42ff85a6 0x128e0ba8724886f 0x171607880f708cd 0x1282392c2290945)) (q (w 0x1d6625f8733878e 0xc0623e8301097d 0x155a3adc3c708d5 0x19b23aec177020e) (w 0x47409681370c46 0xa34192462383c2 0x3dc07484688ebf 0x1d8e078847c8ec3)))))) (q (q (q (q (q (w 0x11ba3a3c7470d91 0x12d23b2c4bd06d2 0xaec03944b58e9a 0xf8a039c0c1018e) (w 0x1962063c5f30d46 0xa1c3a843e38456 0xb8a32cc3990e6a 0x1c4c2928675068a)) (q (w 0x1d361ab85b885c7 0x198e21e80650cc6 0x65437e81c70126 0xe6415986588ea3) (w 0x1d9e1e484a08cb3 0x1d6432c87698976 0x1dae0f182bd0642 0x3a406383e301c5))) (q (q (w 0xf343b5807b059e 0xa3c071476d8eb2 0xc4c1e682cf01d2 0x3a43b681dd01c6) (w 0x1d641e6876b059e 0x1dae1098442851f 0xa3c32581dd0242 0x12fc1e284ba8edb)) (q (w 0x1d323b6c76d0edf 0x80c04c85f1053a 0xb3c07481950df2 0xdec274474d842e) (w 0x2642db85f107e6 0x13c25e86ef0406 0x1bdc2e7437b842e 0xdec0f1862709d3)))) (q (q (q (w 0x12ec10b82cf01d2 0xb3c07480c70e9a 0xa3e147876d00f6 0xf5c1c3834f05e1) (w 0x17c41cc829d0566 0x3a4190813d01c6 0xf8c1e682cf057a 0x1ec16780e9018e)) (q (w 0x1da43ac828f03c2 0x78415e875081c7 0xb3e3b780e3051e 0x1ac4101830b0cd1) (w 0x5dc08880ad0626 0x85c3a686870496 0xa3c0f080e3059e 0x1d7a071c321057a))) (q (q (w 0x15c21880230d9a 0x1444065828b07e2 0xec016855f00ea 0x44405e863b02ea) (w 0xbc404c82fd017e 0x158a011c32105f6 0x8c13b8009011e 0x8e151812107ce)) (q (w 0x72416580190abd 0x32c275875e8077 0xbec178809905fa 0x4f609e80ca817b) (w 0xbc2147c6750bb5 0xe2c1aa84fd0572 0x178433a41298252 0x18ec12e82e7061a))))) (q (q (q (q (w 0x16cc16582c50abe 0x4a615181290386 0x6340cb80230a79 0x8e07480e30b9e) (w 0x14f40f183210251 0x14f2011c0e30046 0x62426a412981c6 0x1b34065826107e2)) (q (w 0xbc405e809905fa 0x23c04387270ac2 0x626151803b00ea 0x8c094818d83c2) (w 0xb741a3402381d2 0x4a60f185eb077a 0xef215cc1dd0e1d 0x72401d81330d8a))) (q (q (w 0x41c12842cf838e 0x192c0c6875084a3 0x3a4011876b0572 0x63626184c68047) (w 0x1a62173c3c5097d 0xb2421e86290032 0x133a00cc2cd058a 0x1922185c4d3078a)) (q (w 0x482186c6ef0dee 0x922186c30d0a52 0x10ec10a83ef0e7a 0x1a8c1b083290222) (w 0x1dba1b0c3210be6 0x9b426c40238046 0x62c336834704aa 0xea1bdc1e30b9e)))) (q (q (q (w 0x62425b43e78546 0x1a3c1aa80bc8313 0xd241ee40bd8546 0x2f425b44c38e76) (w 0x78c0e1807501d2 0x2f607180e90312 0x194a0c4c3e7096d 0x38c0c444c78452)) (q (w 0x181c1654189817a 0xe642fa44d3858a 0x18ec203863e89ab 0xb2c2d9812104ca) (w 0x2f4151855f058a 0x12dc01181e103ba 0x67a05ec0e30312 0x4a62e781290356))) (q (q (w 0xbc409982c10d79 0x4a408e87270d92 0xfc4218832505fa 0x21c06383e3027a) (w 0x4a20c4c075011e 0x624167803b087a 0x67c112854c8253 0xb401580568313)) (q (w 0x4b4004872705ee 0x6240e285cf0262 0xc9419482fd0516 0xf8c09e83f10862) (w 0x1d40478087018e 0x12841e486e88263 0xd7c21a844d06e2 0xbf41ec8169064a))))))) (q (q (q (q (q (q (w 0x67c0c482250dba 0x71c01d843d0d8a 0x131a094c1290262 0x4c6114836704be) (w 0x7740f181e10242 0x67a094c1a30252 0x4cc09585cf000a 0x1af41df83a50d92)) (q (w 0xbfc1e484ce827b 0x6240f1813c8313 0x3a409482cd05a6 0x2f605e802301c6) (w 0x4a62a586eb0751 0x10f40f086fd0011 0xd5c1cb85b90242 0x65410180330ed6))) (q (q (w 0x2f40c4c2170df2 0x4b41b0425f8046 0x71c0e486f70246 0x1bdc2c9830c84cb) (w 0x12dc063808f02ee 0x78c313826500ea 0x5dc27442cb842e 0x99403a80c7059f)) (q (w 0xb2c02782b90d0e 0x18c405f861e818f 0x173c37b86ef0222 0x189c32d86bd026e) (w 0x1bba132c21703c6 0x1a1c0e381c9025a 0xb34132828c8597 0x38c0748321018e)))) (q (q (q (w 0x122412f8023017a 0x2f60ac817a8047 0x31e3aa81b50c4d 0xd0c149817106e9) (w 0x173c37186c881c7 0x18243568574836b 0x996280816284bf 0xef217fc08d07cd)) (q (w 0x22063c66d018e 0x12434b430d8022 0xd8604485f68093 0x1bcc26985dd0ce9) (w 0x4ac18843978546 0x14d4004412b800a 0x362188c3610092 0xf9e046812b0d42))) (q (q (w 0xa22218c1750241 0x47c098415f82be 0x28e07d80a28263 0x97a07dc0670dd9) (w 0xab4157425f800e 0xabe0f1866c8513 0x10e2269c2ed0409 0x97c25340fd81fa)) (q (w 0x13661b2862c84bf 0x1aa2274c25f0011 0x172400444eb8062 0x16f406986fd09fb) (w 0x110a280c195038e 0x140628082b90486 0x1404044808309d1 0x132041c0230eb2))))) (q (q (q (q (w 0x20c06d801104be 0x1d6401185010202 0x20e0118759016e 0x2dc101861f0ddd) (w 0x1d64041824303c2 0x13ac00440838046 0x35c06a8455001e 0x1d64041825f816e)) (q (w 0x2cc2e444e98046 0x16f437e85018012 0x14463ac802309d2 0xae410986fb0df1) (w 0x1d64041851109d2 0xdb414282f68107 0xbc018861f0ada 0x2dc27c80110012))) (q (q (w 0xa1604681c70326 0x77409080b70c3d 0x1d64011828503c2 0x1dac15c42858106) (w 0x2341428195038e 0x20e01187590106 0x80c0c5834d0e01 0x2dc04182170c1a)) (q (w 0xdc35542858046 0x4b409b83bd088a 0x80c27681210326 0x2dc34382170c1a) (w 0x20c34382850eaa 0x48201bc0230202 0x1c04322815382a6 0xdc0f081dd03c6)))) (q (q (q (w 0xde04182170046 0x7840ee87030241 0x85c01b824b0cb6 0x5c421b40378106) (w 0x133a142c4a908d6 0xf24226847301c6 0xa143518329086a 0x48409686c8850b)) (q (w 0x8943aa86dc86db 0xde01b8768886f 0x133e364812d0369 0x113425e80e308dd) (w 0x38e3518329086a 0x40406e83210982 0x1cfc17144358046 0x78c1cc86590566))) (q (q (w 0x20c01b8321086a 0x13a60bb86c0886b 0x171227cc1dd0e39 0xed425e45118b96) (w 0xe44191843309c2 0x5ec31f84c705fa 0x7842e2822b049a 0x1a8c0718511039a)) (q (w 0x8c04184350982 0x13a409040e38642 0x13e401180e30e4a 0x93a071c083086a) (w 0x10d407181e30c9e 0xb2a01bc083006e 0xa12071c7030e1e 0x40421b80e301ba)))))) (q (q (q (q (q (w 0x20c01b8023011a 0x40421b80e30032 0x20c01b8023011a 0xa8c1cb855e8033) (w 0x234190801901c7 0xea00cc023006e 0xa1638781c70d86 0x23416580b709d9)) (q (w 0x1c035845c8647 0x71c191819f000a 0x40421b808d03c6 0x640f181c909aa) (w 0x8c01b808d0106 0x5641d385fc8033 0x1c04057824b049a 0x18720cfc4f9042e))) (q (q (w 0x3641f386a103c2 0x23406c819f011a 0xb430e830c833f 0xc3604680d501b2) (w 0xb400482a30c01 0x4ac04680d501b2 0xc340f0819f0257 0xdc00c830d03c6)) (q (w 0x46200cc0230106 0xdd41ca839303b6 0x8e1d883b706e2 0x129201bc00709d5) (w 0x41425c40838792 0x1ca20cfc0190233 0x1ba401141db8032 0xfcc1fa84e1089a)))) (q (q (q (w 0x10c0b8807b019e 0xb9c24784d108e6 0x632011c30b031a 0x8e185802305a2) (w 0x67c06e81db021a 0xc2e05685e483b7 0x12843b582b90ea1 0x67c0ed84bf078e)) (q (w 0xe4e1e4848483b7 0x12e21cac19f0911 0x1b1c19743978032 0xc1c2d4854b0752) (w 0x76c10b8437074f 0x11aa1d4c397021a 0xafa1d8c4730792 0xf2435d84a90c16))) (q (q (w 0xfcc27084290976 0xec4021807b019e 0xe5c08683a90346 0x17c20d1c39501ba) (w 0xd21d4c5230136 0xe3c17a82f1032e 0xea4021809a806b 0xd2021c2d10be2)) (q (w 0xa7418382f106aa 0x26c02184bc8137 0x42c0868189096e 0x3741ca81a3072e) (w 0xcba021c1db033e 0x15ac36f829b0816 0x4cc1a286b90c36 0x4340f180c706f6))))) (q (q (q (q (w 0x26e25383970086 0xc1c2d487490bd9 0x10c1cb809b042e 0xf4430d85fa818f) (w 0x17d4170812d0c4e 0x31c364813d036a 0x434021843703c6 0x1d4204dc09b072e)) (q (w 0x414021875903c6 0xf5a063c09b072e 0x14941cc832d0e82 0x10c0f1809b018e) (w 0x28c0044043872e 0x31e0ee84f08137 0xb92096c04304bd 0x163c14d83350bc6))) (q (q (w 0x4b609684a68267 0x128a09ec2110241 0x39423341978426 0x124406f8480833f) (w 0x6d601183c50347 0x5ec0a78595015a 0x10c125824d03c2 0x8540da41db825a)) (q (w 0x10c20dac12d03b6 0x13a4125824d03ba 0x76c109813c83b7 0x10c0da813d89d2) (w 0x11cc0728022836b 0x10c0da813d091e 0x13bc30c4023825a 0x854339412d8666)))) (q (q (q (w 0x8e01184a6827b 0x4820cfc0df033d 0x6d60aa82110c46 0x76e08e8137055d) (w 0x93c32d81b5094d 0x8e01181e30086 0x640eec0830991 0xc1c2cb813284bf)) (q (w 0x85c274825f0267 0x48401180430496 0x8c27c824b0452 0x1bbc32a425f8086) (w 0x54e380836702a6 0xc1c198854b07b5 0x97c0f0815303ba 0x10c01184f90032))) (q (q (w 0x13e412f81e10e6e 0xdb212fc0430046 0x196c12782170452 0x8c27c825f03c6) (w 0x53c15c40238086 0x93412587590df2 0x1d6212fc0230086 0x8c12f82410522)) (q (w 0x1d6410982b88483 0x97c0218241049e 0x90618384248427 0x6427481330971) (w 0x5ea099c2130086 0xc1c199417b8482 0x16a41cf86d90483 0x93425c817b02ea))))))))) (q (q (q (q (q (q (q (q (w 0x84c01180430032 0x13e409987370266 0x22011c0430426 0x37c23f40438326) (w 0x1c2432f80088267 0x6543b582b90dfa 0x133a0bdc0230ede 0x5ec39942138eaa)) (q (w 0x1c8419a417b897e 0x159c27b425f85b2 0xbc2148c2a30bae 0x185c004429b8546) (w 0xb3c21b83a70222 0xc8c165808f010e 0x8c0988217048e 0x1b7438742b982f6))) (q (q (w 0x4c415c8687059f 0x54a15cc17b042e 0xae4063824b03c2 0x5ec0c4817b042e) (w 0x84c08681dc818f 0x9220a9c019048e 0x31c0988153059e 0x1c3c125415382f6)) (q (w 0x5ec098815309f2 0xcbc229837282a7 0xb0438385ff02e2 0xbdc17880990512) (w 0x17cc1d883070e4e 0x21c09181dd021a 0xa143a3808d011e 0x4c400c80dd0486)))) (q (q (q (w 0x54c11280c70046 0x133c127417182f6 0x54c11281710e1e 0x4c6063817b0262) (w 0x173a01ac3070069 0xa8c01a41538bde 0x42c2d48383006b 0x9240a982ff072e)) (q (w 0x4c4063802302f6 0x5c6263812082a7 0x42c18384c30069 0x54c0f081190972) (w 0x4c406380230032 0x414071411982f6 0x15a071c023011a 0xb401587210042))) (q (q (w 0x2439385610a8e 0xec04780870222 0xd2010c1210546 0xae15183070bc2) (w 0x91412180e30042 0x46411582250452 0x5ec09880c70046 0x8ac01584b88043)) (q (w 0x4c418680190496 0x31c011817b0042 0x11dc0768468805b 0xac0114035833e) (w 0xccc14a80bc8057 0x12e4015831d07ba 0x641268171073e 0xb40f0812b09f2))))) (q (q (q (q (w 0x31c01181310042 0xb40f0873702f6 0x860bd802109f2 0x1682011c3c90951) (w 0x21c297402b81d6 0x31e0ec84e2805b 0x38e07480f9090d 0x582075c0f708d9)) (q (w 0x3e424f40f78d0a 0x6542bc858c8233 0x81410f84148257 0x54e13b86a88263) (w 0x4c609881430829 0x31c0a1c0210959 0x50e0a180f905a6 0x5c609f820b0a85))) (q (q (w 0x11da0bdc2090406 0x8f20c4c0b30156 0xbf42e9419f8802 0x77617d82f7053a) (w 0x12f20f0c34f07b9 0x1c0a941438286 0x6ae0d5867682a7 0x1ae035806d071d)) (q (w 0x1b6143823107b5 0x179a109c399060e 0x173211ec25306ca 0x2ec3544243868a) (w 0x21c3464245800e 0x9861338260848f 0xbc2133c2a50aa1 0xa04301428584ee)))) (q (q (q (w 0x122a140c2db0ace 0x15bc2b942b980fa 0xbfe05b84e6859f 0x175a186c08b0bed) (w 0xb5431085670546 0x3bc07a8466863b 0x1640ab803e8647 0x414198405580aa)) (q (w 0x98e13182c282af 0x8ce12782330499 0xb221b6c15106b9 0x1232009c013001e) (w 0x121a1b9c7610e36 0x11c21bdc47b01be 0xcd21c1c0f901ea 0x39c2464395852e))) (q (q (w 0x1892071c0e30962 0x3ac258439f811e 0x4341ca40eb8706 0xe9e16c83fc872b) (w 0x8fa079c0f30959 0x5dc2ab43a98936 0x6242ce83228763 0x62606480ef0012)) (q (w 0xc8a1dac0ef08ed 0x62404580d90096 0x39c1da4189815e 0x464252437b86f6) (w 0x3e428785e88233 0xed625c84ad092a 0x16121d9c1d50765 0xf9e126824b0afe)))))) (q (q (q (q (q (w 0xff614b81030669 0x12e2079c0f30971 0x4d432744018eca 0x191c01986f8882b) (w 0x10c626d858a8067 0x10d625684890196 0xae624b82b90905 0x6d221bc1250a81)) (q (w 0x2cc337445d842e 0x11ce1ac820888cf 0x11de1f983e90e45 0x120e1c8829d0e55) (w 0x22c245c0850011 0x125e0d683da891f 0x56e0aa815b00b5 0x81224dc1eb0c6d))) (q (q (w 0xa5419944a3843e 0xe0c25844c38206 0xba41ae43838b8a 0x4841b38505050e) (w 0xe1c2a781df0276 0xa1e29285390732 0x122430281890971 0x82c06e80f9096e)) (q (w 0x8e411f807d00f2 0x13941f48417037e 0x1c440b781610806 0x12541e484a1027e) (w 0x122405b818482c3 0x147c28c80790376 0x11f411c80ef082e 0x190c388816f0416)))) (q (q (q (w 0x1a540e681610c6e 0x125425d83c90942 0x4841a285cd0782 0x18d42fd8695095a) (w 0xa1c25d83c90942 0x87c269835c82c3 0x12840b081450c62 0x58614384bb0792)) (q (w 0x166c1df81eb0241 0x6161b383cf080e 0x1904090824304b1 0x6141ed86330746) (w 0xd9c31a82010cfe 0x1e4073851e830b 0xf240c284a08313 0x4820c2c2870976))) (q (q (w 0x6141e8821b0b56 0xa1c25d83c90942 0x5841a6816106ce 0x112c38881f882c3) (w 0xd7c1b383710e16 0x13141924185866e 0x3cc286871f0972 0x87c386841d0426)) (q (w 0x82c17e81210472 0x61428185d50e86 0x73419d84ad02de 0xe642b9813b0682) (w 0x58419d85250a72 0x586086824e8277 0x616168807b057d 0x11f20fcc21f06d5))))) (q (q (q (q (w 0x82c10e823b01c2 0x90e02480088427 0x30a143c2150409 0x6b4373405180a2) (w 0xcee0f3839c8187 0x14520c4c16f0311 0x1bc0ce435f816e 0x564281849a80df)) (q (w 0x170c1ec436b829e 0xbac1c743718436 0x4d43a743878406 0x124a1cec24d0496) (w 0xb6418e43d18792 0x12a40ea849e863b 0x119c0a3861087b3 0x196c0da824e8807))) (q (q (w 0xa401f41b583c6 0xf5a02cc05900b6 0xc4c37a405b8696 0x126e2df82988897) (w 0xe72264c0ff0b2d 0x992267c24b034a 0x5ec1008099027e 0x82c21880cc84cb)) (q (w 0x5bc0bd82650132 0x74e0e981be82f7 0x996223845f06f1 0x57c01f82730ad9) (w 0x95413683aa82bf 0x62c0ca866b068e 0x38c37b824e86f3 0xaca1d5c0dd06e6)))) (q (q (q (w 0xab41df440b8816 0x1aba158c2b10556 0x57c226805309ae 0x44c26e80cb07ea) (w 0x641bc811b026e 0xeac006801100ea 0x1ac433583410112 0xac417a81ff0132)) (q (w 0x102c0ca81930316 0x460e18043011e 0xbd417b844500b5 0x8141ac82fa80b7) (w 0x1c1415983d30556 0xbb42b6405b80b6 0xf6a0afc2b3079e 0x7fc0af83dd0e92))) (q (q (w 0x4402dc05b03f6 0x23c0e18193032a 0x65439440118086 0x70c0c9805b0022) (w 0x46021808f032a 0x16e1ee834b05e1 0x7ec1a2857105e9 0x92409082af0562)) (q (w 0x70c04786b70d0e 0x10c00881930316 0x76c1bc415f832a 0x76e0af81c3032a) (w 0x16a4183844500b5 0x654008819303b6 0x57c22e8043011e 0x57e18c81f880b7))))))) (q (q (q (q (q (q (w 0x194412c86e50c99 0x186a0edc61b0ad6 0x440ca8043011e 0x7ee02d868483f3) (w 0xfe426e83630319 0xa2c0fd837508a6 0x16fc167837b065e 0xd140fc856b04b2)) (q (w 0x19ac15883790682 0x62c0c9819503b6 0x16c0e18011011e 0x24a008c0430112) (w 0x2cc0a9405b85ae 0x24e0088195011a 0x420a9c2c10bbd 0x54c122418b8a4e))) (q (q (w 0x18f41df805b04f6 0x24c0c586090006 0x70c0ca81930022 0x16e35184b88023) (w 0x482049c5f30a75 0x6d20a9c12f0a7e 0x1b7a0c5c65b042e 0x12ec25f8399047a)) (q (w 0x8425083c9078e 0x122200cc0190972 0x12e43ab81050126 0x440e4409381ba) (w 0x64e0f186b9031b 0x12da0dac1e30bb1 0x122403d82eb0aca 0x56427683dd0126)))) (q (q (q (w 0x85c165868702be 0x78c1908011036a 0xe5c0c58105021a 0x6401081930246) (w 0x71c03a809280f7 0x78c190807b0127 0x48c1cb818b021a 0x1ee00c80210326)) (q (w 0x48c03d81950125 0x78c0c5810d0326 0x641cb83210042 0x861c383dc8033) (w 0x1ee2c8815102a5 0x191a049c0fb0011 0x6540e381cb00f6 0x14331812a80f7))) (q (q (w 0x38403b80ca8257 0xffc05b80010912 0x13943708141004e 0x87420b847d07e2) (w 0x48428b82390296 0x1be40f5816f0416 0x15dc0058357095a 0x73409181f10032)) (q (w 0x6540e581c7025e 0xd72000c07b0132 0x1ec0fe815d05de 0xe240d881210b72) (w 0x6540e581c7025e 0x72c09781210886 0x6540e383890362 0x73437e40018002))))) (q (q (q (q (w 0xfc420b82130d06 0x11f424480e10196 0x87411a8099095a 0x6408f821f032a) (w 0x87411a80b700ea 0x65400c811f043e 0x4ac04485008017 0xdec21a40278002)) (q (w 0x82c03a80190156 0x240008099004e 0x1de09584fd0256 0x109c28d84830309) (w 0x8e425e841705a2 0x12dc0b781e501ce 0x6425681210912 0x17c425740ab839a))) (q (q (w 0x2ac37e40e1890e 0x1dc37e808f035a 0x4105800b004e 0x10241a680208017) (w 0x65408e81e506ae 0xd5c37f40218df2 0x110c090402783de 0x1bf4010802703be)) (q (w 0x2c01986f90126 0x600c81950002 0x13d2005c11f041d 0x6340e240218d3a) (w 0x96416b839e804f 0x49c0f280268067 0xad4140812c80ef 0x91a049c3310482)))) (q (q (q (w 0x9cc26c40ab800a 0x49e0aa836a8247 0x100a095c2550935 0xebc0a1412d800e) (w 0x5060ef8744825f 0xc7201bc0bb006d 0x95c095414385b6 0x52e19582808257)) (q (w 0x4940a8c34309bd 0x556085833082a7 0x56605b81050a0d 0x1ca0afc2250ccd) (w 0x1acc09940738052 0xa9c0cc838e8267 0x62e1ec8492830b 0x17520c6c2b50759))) (q (q (w 0x31a0c9c73502ba 0x8b20dac4bd051a 0x66415441c38742 0xbdc35682fa838b) (w 0x72605a8536838f 0x30a0e5c6710939 0x4820edc11d068e 0x4ea0f1c509034a)) (q (w 0xe642d581210e62 0x1f40ee41eb8ed2 0xbac07984b9092a 0xcec31781e305d2) (w 0x78e1838769023a 0x4840f283490a9d 0x9b425b82b303c6 0xd9c0f582cd05ba)))))) (q (q (q (q (q (w 0xc1c20387690732 0x78e18987690a06 0x4840f483130461 0x12e20f5c3d50e86) (w 0x107428681ef864a 0x12b20fcc2e1059a 0x7e60e681f90476 0x7e406e815b0705)) (q (w 0x9bc0f5822f0452 0x101c17e826905c2 0x4ea0adc1e30416 0xe642d581210452) (w 0x56c0f183d50e86 0x9b4292415b8ed2 0x101c0ad871303c7 0x11d20adc7590ed2))) (q (q (w 0x94409041eb8eb6 0xbd4032800883f3 0xa8c2108277058a 0xf1c24041fb8536) (w 0x107c246420f88f2 0xafc2d880e1085a 0x38c15c8099053a 0xd3c35382f705e2)) (q (w 0x7a40f282310a9e 0x1cd41058193039a 0x12dc2b582cd023a 0x17541b285ab05ae) (w 0x1d640ad87690732 0x3841a482e281c3 0xe642d582d70ad6 0x1da43ac85d506ca)))) (q (q (q (w 0x78c0ed40e182b6 0x38409081ad0186 0x56c3ac81930e6a 0x2b436a40c38ed2) (w 0x159c095829481c3 0x162095c1b30dae 0x12b202cc1770b3e 0x161a0adc47d041a)) (q (w 0x6b600c81938456 0x125a0d9c3070c61 0x6441ce41db8362 0x13c20c8c203040a) (w 0xdfc15f41e383ce 0x15a20f4c4270a32 0x8443a5420d862e 0x876108867a8427))) (q (q (w 0x87409084150d3d 0x29c27d8438844b 0xb4423184f48453 0xa3c210422d83b2) (w 0x19842c1838a845f 0x8d613184f68463 0x8e624c84df0995 0x116a084c1090255)) (q (w 0x4ae002800700ce 0x90619885bb0ad5 0x302122c7390739 0xd4c1ee4247835e) (w 0x98e0f880c284ab 0x132039c07301ad 0x1584309426d8026 0x9ee390857084df))))) (q (q (q (q (w 0x2a140c68f0975 0x1b6a146c019028a 0x64282814f0732 0x49c2c3414f842e) (w 0x85c00c824b049a 0x2f436d4127823e 0x85c00c85ed0e6a 0x434183828f8236)) (q (w 0x442153c28d024e 0x5d414780bf0c8a 0x165409382a70d0e 0x49e10b828d029e) (w 0x47c0f68399098d 0x6414681270236 0x153c1a88224824f 0x49c10b80190a06))) (q (q (w 0x5dc1838716829f 0xe7409381210d3e 0x85c0a780190c6e 0xaca112c3a503db) (w 0x1a1c12580bd021a 0x1c540f6811d034a 0x1c20f6c217044a 0x6da030c2bb00c2)) (q (w 0xcb4088407183ce 0x4d409b81770786 0x18403881210d3e 0x80c1008245017e) (w 0x49c10b822503da 0x1c610b85c080c3 0x18dc03783530635 0x2fe10b87150032)))) (q (q (q (w 0x1a1c12581010179 0x1c405f811d034a 0x4aa038c2170e2a 0x4042e0864103fe) (w 0x1c41d28637073a 0x53c10b801900c2 0x17b41a9861880c3 0x6431b855b0746)) (q (w 0x1843198217029e 0x18e41a685c280c3 0x1c600c855b0bda 0x54205ec01907cd) (w 0x125405fc4bd0e22 0x18600c84b700c2 0x132c04a83430471 0x4ae007804c824f))) (q (q (w 0x642ac872f0d02 0x53e2ae80da826f 0xbd20a8c0190b0d 0x6411941b7860e) (w 0x7fe1c784ba83db 0x1992100c1a50491 0x39c234422585ae 0x78c06140f581ea)) (q (w 0x1841b282248467 0x12420f3c1e70d2a 0x79c0614225878a 0x79e25d83c5097e) (w 0x6fc1a1841304c9 0x12f403c81d70e22 0x125400c84bb0912 0x1d540f381010032)))))))) (q (q (q (q (q (q (q (w 0x8e615184ba83cf 0x12ea122c3a10975 0xe3425d42658716 0xa3e1c084ba851b) (w 0x12ea0cec3770339 0xa8425d42a38732 0xa9e1bb82aa8543 0x12ea154c3850975)) (q (w 0x66425d4195832a 0xaae2b084ba8333 0x12ea157c5a50975 0xc5425d42b18bb6) (w 0xad61bb85fe8567 0x186213ec27d0975 0xddc18742bb86ee 0xb2e1bb861a8583))) (q (q (w 0x12ea167c3770c41 0x6c25d42dd87be 0xb8e1bb86908037 0x10aa176c3770c79) (w 0xddc02742ef86ee 0xc3e20484ba809f 0x12ea18ac6f30975 0x16cc25d43178cba)) (q (w 0xcb61bb856c863b 0x4a219dc3770c6d 0xddc253412986ee 0xa4614884ba8683) (w 0xda12fc25f0975 0xddc0a5403786ee 0x1ae03584ba8297 0x183a14dc29b0975)))) (q (q (q (w 0xecc25d434786ee 0x4b61bb812c86a3 0x12ea000c0010975 0xddc309407b80f6) (w 0x24e1bb809286af 0x12ea005c3770015 0xddc0e3435d8736 0x7ee0fd84ba838f)) (q (w 0x12ea0afc15f0975 0x64425d41c38386 0x6160c284ba8323 0x12ea0e2c1c50975) (w 0x87425d42138426 0x8c611884ba843b 0x1ba1b1c4510975 0x8bc25d406f86ee))) (q (q (w 0x9ee13d84ba845f 0x79a038c37700e1 0x119406841e786ee 0x47608e814086d7) (w 0x95c12982db059d 0xbc415682ba8283 0x964141805e84a7 0x1a04028803c80bf)) (q (w 0x17c12b82d5056e 0x1324199867901aa 0xf607f80a70612 0x14607f80a70da9) (w 0x642085c10b0325 0x1232083c107042a 0x64e09981918d66 0x92c09a81af0241))))) (q (q (q (q (w 0xc1c0994135849a 0x3ca099c3130192 0x11e20d7c313060e 0x95e07880610792) (w 0xc34141c5330011 0x64406e804904ae 0x6bc0998313060e 0x6bc030808284af)) (q (w 0xa0a0d7c30704ae 0x6bc12bc30d0092 0xc4c183819101ba 0x171438c41338266) (w 0x4ce18983070266 0xa0403580670639 0x672035c2dd00cf 0x80c06281a900c6))) (q (q (w 0x31626284b880c7 0x14aa0c8c2150499 0x5401341a982fa 0x12c200ac11f03be) (w 0x1b3a013c4cd00c2 0x1dc090411f8432 0xc941be81bc80ef 0x75c03c80e90292)) (q (w 0x6be02580da8293 0x77e05b81bd8116 0x866020852d0ecd 0x4ea126c2e90ac9) (w 0xdc41eb812905ae 0x9341ac834b00e2 0x4a6139876705ce 0x44c0bb81e70241)))) (q (q (q (w 0x1042f9805500ae 0xa7c2a34055807e 0x13c02a405784b2 0x7c138856705ae) (w 0x17cc27f869b04ba 0x112c10c82c100ae 0x2417387670252 0x7e3b381290a92)) (q (w 0xbf404182d30291 0xbd40db83d1090a 0xa940328087010a 0xf2406180230012) (w 0x11cc2a4404f85ce 0x13c00486830d16 0x6a407b404f803e 0xfbc20981250382))) (q (q (w 0x15414583270876 0xbf418381330972 0x5141ac844b05ee 0x1403a8357027e) (w 0x23c0458495001a 0xb9c160801f009e 0x15413f85ae80af 0xf74032c30705d6)) (q (w 0x140a2834d03fa 0x13c006808b011e 0x2b417382c1003e 0x2b4032408780ae) (w 0x5e41e081b480cb 0xa64029826b04d2 0x10425c80550226 0xdec256803f0be6)))))) (q (q (q (q (q (w 0xcbc14f8294807f 0x1c401f81430586 0x2b4043800b00ca 0x1417382c100ae) (w 0x22c2f9800d011e 0x1d9c00f804f002e 0x1824315832c8017 0x9dc3b381470176)) (q (w 0x2e173800b001b 0x3d423680e5090d 0x7e2dd8566802f 0x394266810908e9) (w 0xfe24881a301d2 0x8e40fd85d70acd 0x5600a8076809f 0x157a029c3530569))) (q (q (w 0x15600280070d16 0x15e36b83190665 0x1562032c2d90521 0x1941b140718116) (w 0x1de00c858080cb 0x162043c01905c5 0x1c03940598236 0x23e184803480e7)) (q (w 0xbd2072c1870381 0x61403540f58472 0x44e0ea85f881ef 0xc9208dc289054d) (w 0x109c28682bf0da2 0x12f2094c417083a 0xc1c0af414983ae 0x1d9c056806282f3)))) (q (q (q (w 0xf1401f850b0266 0x1acc074823701ba 0x70c0d6403f8032 0xfc35980dd0626) (w 0x41e056810680c7 0xc841b980630d6a 0xfe074803f0d66 0x8a417d80310011)) (q (w 0x14cc11c80a701fa 0x1714186824280c7 0xfc06e853300c6 0x61612b85c481fb) (w 0x61e2e581db0359 0xfc17380dd0266 0x37401f818501fa 0xdcc12886ca807f))) (q (q (w 0x3f43ae822681fb 0x48207ec3730d66 0xec423c819703c6 0x115c0fc418581ba) (w 0xfc1d880f1030a 0x7c43b340f181ba 0xfc13180f0830b 0x67418580c281e3)) (q (w 0x171422b80a100c6 0xfc00c80dd01e2 0xc8406e803f01fa 0x6c40d28264807f) (w 0xa4123807280c7 0x172c06a80d7091e 0x37405385c70456 0x123c0178287007e))))) (q (q (q (q (w 0x37405380d501ae 0x3b412b84708053 0xfc06e802908fe 0x37418681c88053) (w 0x1cc245855880e7 0x1ce06e830d0052 0x1ca050c0af0011 0xcca039c0dd0092)) (q (w 0xa6a078c6d7060a 0x13bc10780fd8282 0x3c436385670656 0x9ec099820e8283) (w 0x374078814102ae 0x11d2078c0730052 0xcd413d8133078a 0x144a0a0c0dd02ae))) (q (q (w 0x2f605e81ed0eaa 0xe9c02b84ef01f9 0xb5416d8567017a 0x37407880ed0282) (w 0xf202bc0730052 0xc240aa40738032 0x15e014805700e6 0x1ce23a80ed0901)) (q (w 0x1c605b80710011 0xbc01880870555 0x2bc05b80d700e2 0x1ce1e2807280e3) (w 0x374014807100ad 0x15e1ca85708053 0xc4c14d81e100d5 0x7c40c285c70456)))) (q (q (q (w 0x64425240718032 0x42401f80dd00e2 0xe409a80c0810f 0x47c00440398446) (w 0x5dc09080a90072 0xf8c173403982ea 0x1400c80ad05de 0x13cc20681be8153)) (q (w 0x87409f8095015b 0x132c0eb80390152 0x1e40b4801903c6 0x4240908223091a) (w 0x129201cc17502ee 0x21c084803900e2 0xfc00c849501ba 0xb641ca40398052))) (q (q (w 0x15c400f8330807f 0xe40c9803f01ba 0x23c1b9401f8052 0x57a01cc029003e) (w 0xb6c00c810b0296 0xfc173829a807f 0xcc4199856704f2 0x7c01a83730072)) (q (w 0xcc200fc0dd0052 0xb9c09980298286 0x12c00f80eb01ba 0x11b4076847a8073) (w 0xe406c403f8646 0xc3201cc08b01ba 0x194075407181ba 0x7c045803900e2))))))) (q (q (q (q (q (q (w 0xdec08480168073 0x38c01c801f002f 0x38a01cc039003e 0xcc200bc01f002e) (w 0x1ca01ec309007a 0xcd4181827b052a 0x22032c0dd0662 0xe4032856704ea)) (q (w 0x23401e81b70a66 0xe40e480dd01aa 0x19601c81c8807b 0x37429980390011) (w 0x1c4024832280e3 0x124236407181ba 0x1c423d800901da 0x3742998039003e))) (q (q (w 0x132402f820c8093 0xa7c03280490612 0xf600b80dd007a 0xf1c07a8313097d) (w 0x3cc08c80a70ece 0x7e00f8017007a 0x35404680af04dd 0xbc00b80dd003e)) (q (w 0x37405980d70062 0x5a017c01f002e 0xe406e801f0142 0x2141624017805e) (w 0x2ec098401f854a 0x10a408982be805f 0xd7201cc4e107d2 0x11dc32b403d8542)))) (q (q (q (w 0xce41f2843e8093 0x19618e84b680bf 0x1134378836f076d 0x8ec20c841b09c2) (w 0xd0c11640718686 0x1d4040806480e7 0x13e183804e80cb 0x13c040c1b50971)) (q (w 0x12dc03984bc810f 0x1d643b3808700e7 0xa3c0914087895a 0x39c043408f847a) (w 0x23e04785d6810f 0x30c043c0870959 0x7440b9823e812b 0x9f417983ba8143))) (q (q (w 0xcc2054c2390546 0x12f202bc10d00ae 0xb842b840af85a2 0x113a059c0570482) (w 0x2f61b580d103e6 0x13cc0b6816b02fd 0x19604c80648183 0x17c0e0834307d5)) (q (w 0x10dc0238711097a 0x7dc03281f50186 0x17e1e4809f013a 0x11c02281f30181) (w 0xfa438880bd0382 0x32c1fa840507e6 0x11600c805f00f2 0x12e40748019092a))))) (q (q (q (q (w 0x6fc0d0805c80bf 0x9409280470382 0x17602f84a0804b 0x104c0658025019d) (w 0x5e4085402587f2 0x17406180190eb2 0x1961a7828c80bf 0xa8414282f10b6a)) (q (w 0x19f417285a90bce 0xc1c28383310b2e 0x524057840e813b 0x128204fc4e1097a) (w 0x11600c8495008a 0x83a02fc76700bd 0x32402f809d01be 0x11400b80dd00ba))) (q (q (w 0xe4c022c7670186 0x2d413b81c680bb 0x1142444007800e 0x8c4122815080bf) (w 0xd5403b829b04ca 0x6403582390a66 0x12dc38884de80ef 0x12f43ac834300ee)) (q (w 0x30c02f87670032 0x276189818680ef 0x1de00c80770929 0x30c01181d706d1) (w 0x17408083c908d6 0xfea011c08300ee 0x1760a4807d03d2 0xbec2a380d30b59)))) (q (q (q (w 0x1ae035823906aa 0x1304194809f0865 0x16c00c806b096e 0x8c03b805f0202) (w 0x11435a80238186 0x1ae30a875280b7 0x404035829303d5 0x30c011807700b6)) (q (w 0x118408084008047 0x8c0618045091a 0xc1c014402380ee 0x94a014c05f020a) (w 0xcc404983d70696 0x17c0828029060e 0xab403282f080b7 0x66c12c867d0b32))) (q (q (w 0x141c21280b1011e 0xc1c0bc83310b2e 0xa4035c1050032 0x8c02d802980be) (w 0x97c14840778186 0x11602286b48107 0x12dc049c1530ea5 0xd0402281050106)) (q (w 0x116061802300ee 0x1d8a03bc017096d 0x6409380dd013a 0x20e02f802300ee) (w 0x20c011809300ed 0x25c06a40238186 0x35421780d68107 0x125204bc01701ba)))))) (q (q (q (q (q (w 0x1aa011c0190046 0x5c02f802300b6 0x11403b8093008a 0xa401140458186) (w 0x11400c84930792 0x30c00c80450396 0x8c04384888047 0x13d41a884188053)) (q (w 0x8c0dc818b093e 0x11609284a90686 0x8202dc0230959 0x49402284f303e6) (w 0x13d420b84e502de 0x8602d81d50ece 0x12e401080f900b5 0x8c25a4045897a))) (q (q (w 0x6fc12d833e80bf 0x1ae09285190882 0x23c1ee828f06d9 0x8f41b285d704e6) (w 0x69c0324077860e 0xacc1ed806d05e2 0x1dc12c867d055a 0x14428383310b2e)) (q (w 0x5c06e8023060e 0x11401480210ece 0x144077820e80cb 0xa4010806500be) (w 0x8606184bd008a 0x31a022c07d0071 0x254244405f8982 0x6d402d40658046)))) (q (q (q (w 0x734271406d8186 0x8e41b1803b059a 0x126401184b100be 0x1b426587670042) (w 0xec046805e8077 0x8424c80650996 0x30c011806d0962 0x17e08183108077)) (q (w 0x1440ad81d900e1 0x8c25e84ab060e 0xec032805b0942 0xbdc018804c8077) (w 0xc2405384390452 0x30c01d403181fe 0xff42b883308077 0x15c426140658206))) (q (q (w 0x19603282df05c2 0x14d400480a301e5 0xa406e802306c2 0x1b6010803b092a) (w 0x1b401d802301d5 0x8402f84948047 0xc8a010c0290046 0x16c010803b0062)) (q (w 0x8606180290046 0x37407583610135 0xbec21e81c68047 0xc60f880208053) (w 0x8201dc2f90041 0x63c010405b827a 0x1b6108802080bf 0x82038c21b0041))))) (q (q (q (q (w 0x51c0104077828a 0x23605d8020810f 0x82047c0b90041 0x2940104093816e) (w 0x26e10a8020812b 0x8204ec2050041 0x80c010409f840e 0x29611080208147)) (q (w 0x82053c2090041 0x85c01040af832a 0x2d60cc80208163 0x8205bc21f0041) (w 0x182401040b986b6 0x2f601883ca8177 0x82060c6310041 0x1a1c01040c38aa2))) (q (q (w 0x3261778020818f 0x82065c6950041 0x14fc01040cf8c86 0x3662ba802081a7) (w 0x8206fc0fb0041 0x195401040eb8e2a 0x3be341802081db 0x82078c4d30041)) (q (w 0xdc01040f58e5a 0x3ee2c48020806f 0x8207ec33b0041 0x151401040ff88ce) (w 0x42e17f80208213 0x82089c35f0041 0x99c0104119825a 0x48e18d8020823f)))) (q (q (q (w 0x82000c0010041 0x1ec01040118022 0x49e1ab802080f7 0x82096c1590041) (w 0x6cc010413182f6 0x3860708020826b 0x8209ec1c50041 0x87401041418426)) (q (w 0x51e2958020828b 0x820a4c30b0041 0x1554010406180c2 0x54e16080208297) (w 0x82021c0430041 0x540104027804e 0x5560ef8020802b 0x820abc44b0041))) (q (q (w 0xbc01041598946 0x860838020805f 0x952012c0310049 0xc605281570626) (w 0x8e407b822f0011 0x8e01180f2814b 0x36a018c031019d 0x14c17b40f78892)) (q (w 0xa8417a4053860e 0x8040ce41078606 0xa5c01a4157868e 0x38419a83310ae2) (w 0x16ec01a415b81ba 0xb842b5857106f6 0x56e06e80e102b6 0x152070c0e106f5)))))))))) (q (q (q (w 0x51c030819d00de 0xd14344405585ce 0x30c17683bd0b56 0x15602a84ac8187) (w 0x15602a81250311 0x12520afc7110311 0x6ea02ac48900aa 0x3920b5c181039e)) (q (w 0x34c063407f80fe 0x49403c853a818f 0x1840c484ac81a7 0x49417380d30016) (w 0x31c25640d38912 0x154173816f02d2 0x27a063c49501a6 0x1c40d5855306a6))) (q (q (w 0x154173813305ee 0x3d40904055818e 0x55c07640718762 0x5940b38169027e) (w 0x3341fa8405024a 0x23c04c80610016 0x5ac03f814c811f 0x1c442c5816f0142)) (q (w 0x592023c047095a 0x23c03fc1250d0a 0x17441fa840505ce 0x105c02380550132) (w 0xfd41f883e9080a 0x23c04c85d107e6 0x23c05505ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1499250),(3,117658415620211),(5,14429347855),(6,16979681395),(8,136901480046743),(9,118761685377159),(10,136901479989383),(11,1761313),(12,1581239),(13,1121530462801936498),(15,118761685508243),(16,106113409359986),(17,8265006136766319706145),(18,15975393808428709437462),(19,1008923972597448768),(20,963881383213875315),(21,1585320401054195729),(22,118761685704851),(23,139100503212171),(24,2072733),(25,9187446939189165613191),(26,86871888756769),(27,117657341878387),(28,1042382087327481035551121268758),(29,139104865312925),(30,136904366006386),(31,105563586428961),(33,100617327558790),(34,127243907144467899847548983),(35,55011954481554709262106655),(36,26296202859673312393682958),(39,139103322169458),(40,15100797085),(41,76473708689112331105550451),(42,100066162589811),(43,123709555220625),(44,524949448326762066995364200593),(45,12953403549),(46,8377566172175547937197074833662007),(47,12148170899),(48,16980295873),(49,115461137539186),(50,136904298455185),(51,124259243548786),(53,15237978994259272335415),(54,12953559221),(55,950359589014364275),(56,1121502422168240273),(57,136353803673632),(59,1417387),(61,100615649935474),(63,166039141146638),(64,136354474762272),(65,64684246684888853013217414),(67,1400971),(70,1269899),(71,626455997264511788954765492255),(72,819742004003135622),(73,1302683),(74,10671595675),(75,819742553691799585),(77,12953559197),(78,12617859226),(81,12617924762),(82,76171477238713923444752498),(83,11946770586),(84,139104932782194),(85,14429905043),(86,2066283060626073108502),(87,12282388594),(88,16980123837),(89,1121520015226699921),(90,12013690994),(91,16980091053),(92,124808664072351),(93,1802379),(94,26844561522),(95,136351656370231),(96,16980345005),(97,616557615143347160044151136371),(98,15034138713),(100,6936809037711749038195),(101,139104932954293),(103,16979935389),(108,1720459),(111,12617703571),(112,1013415480013340705),(113,123158188507169),(117,139104597409985),(119,1269894),(120,121509659508906),(121,123158188490785),(122,106114483224721),(123,824246153319137418),(125,12953313437),(126,846776797584769139),(127,11946680459),(131,123709353574514),(132,14765670559),(133,12617777311),(137,139103321718943),(138,15101173914),(140,819742553691742323),(141,8301998719497831317619),(142,139104932520117),(143,14765711507),(145,14094516383),(147,819748601005752435),(148,97021979058146242017361942),(149,83022792745098),(150,123709823656095),(151,12281913441),(152,801676469947588622),(154,16980385965),(155,8301998709603099164816),(156,1400672816265314359),(157,139104932790464),(158,16375767154),(160,106115020046450),(161,139103322185943),(162,106115020177522),(163,139101174382746),(164,12953469085),(165,11946770591),(167,968389379277144214),(168,1116998823077904544),(169,16980222067),(170,118208171483271),(172,139099832139930),(173,136904298446881),(175,100059920654367),(176,1013416031379914897),(184,6973639411135840256014),(193,1135043461982617789),(198,1135043461982658740),(201,123155906789409),(206,819754100241612915),(207,2398346971950981890080),(215,716157013214765191),(219,139103322128538),(222,968361341395017863),(227,963881381267652723),(233,1396151622304055318),(238,61056435924611024069853206),(247,1585390220311461920),(255,124258908258418),(274,138549069242398),(281,136902151151776),(282,118761685926097),(284,14430134386),(290,139104664068210),(304,15637995654),(310,972895726676861066),(328,123709488169074),(330,123709286916241),(336,14295916658),(340,134704335839346),(341,118211057238130),(343,124259109388402),(344,9298276030116244635762),(348,117659959279639),(357,123709421101171),(363,136903762043084),(371,2064499),(384,138548934877277),(391,9298276030114096889970),(394,118761685311602),(395,134155586953330),(398,118207835979890),(406,129755929460851),(433,118761685434482),(441,123155906691105),(468,11807033199941621514272),(474,1008911881861824600),(476,968383331963191431),(496,3285347),(502,3514655),(507,9150593972441799458873),(514,3481903),(529,14765670605),(548,100615985488010),(554,824246703410593939),(583,118208171532426),(608,136354475982937),(615,869298094189404320),(619,12886081585),(624,3449209),(626,3383599),(634,175926222979104),(652,3383607),(654,2629943),(656,435806883542358030672054009992),(664,2398346971950713405454),(665,118208238706835),(669,1771058585456223633422),(691,123709622509772),(693,136904298930380),(701,100617260548230),(702,106115020226720),(705,136355885326525),(711,1117016417008984224),(718,1013397337668722827),(721,16980222106),(723,1585320401323089952),(727,7969961829223346978962),(742,1121523865061089449),(756,175926222970912),(761,10604380175),(808,139104932790485),(837,98416425255046),(841,138554371711148),(850,116009148244110),(863,136354474958935),(873,106114953126033),(888,206716307144760),(904,1490983),(938,12148154512),(939,1179697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2546734,get4 s2546734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2546734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x3341fa840500fd 0x23c02384b70016 0x122417380550132 0x21c1964047892a) (w 0x8cc038405584ee 0xee01d80ce80e3 0x15404e815d0d25 0x15605d808d010e)) (q (w 0x1fe02380190959 0x98400485cd005d 0x4432882c90066 0x2c0a9813105ae) (w 0xb9c023807f0156 0x12cc09784b08023 0xce040802f8032 0x562008c0470022))) (q (q (w 0x34004408180ee 0xb9c09a80150156 0xa7c14a810e810f 0xc1c1978331046a) (w 0x21c00c803b0286 0x4617380470022 0xd9c06080f10659 0x30a03bc077016e)) (q (w 0x3bc06f806903ca 0x11c00a80090242 0x1dc00a80430af6 0x12fc023811d001a) (w 0xcc0234077878a 0x15ac09d403380ee 0x4402380190596 0x1fa019c2e70066)))) (q (q (q (w 0x1224019801100e6 0x5c07480268023 0x382013c3c50022 0x4400b80dd00c2) (w 0xf1401384bf0067 0x16c04d84ce804f 0xcc07140478292 0x39c01340338022)) (q (w 0xcc24840278022 0x892019c027078a 0x5c013803300c2 0x7c00440118022) (w 0x4425b815505ae 0x35c09580d4803f 0x168c006801f022e 0x7e00880930062))) (q (q (w 0x4fc013c711033d 0x1a2c06f814b0416 0x5c4051403182de 0x1c4429840338296) (w 0xd640b780fd0416 0x5bc019806f0246 0x36c020803300be 0x24256816f0062)) (q (w 0x9a018c0110232 0x674051820b02de 0x12b409f83530196 0xc40028127038e) (w 0x44049801f057a 0x10c1ac80a6804f 0x52014c00d0052 0x9c04980290102))))) (q (q (q (q (w 0x56008801f057a 0x134004808501b5 0xb9a00fc0110232 0x4640044015802a) (w 0xd6409140278022 0x2434580690296 0x35c0078017006e 0x5400880dd01aa)) (q (w 0xc604a80f28053 0x5600a80110052 0x4404282a5029d 0x1254270805c8053) (w 0xea420b8419097a 0x126202dc16f0d7e 0x16c20c84cb008a 0x12b40b786bf0752))) (q (q (w 0xa425b4045802a 0x45a014c027008a 0x11617380d50076 0x176008808b037a) (w 0xe202dc05b0959 0x10406d80750d7e 0x105c20c84e502c6 0x132c1fb849909ea)) (q (w 0x5bc02e84b700b6 0x49c09f8015095a 0x24c0088029000a 0x5401740298022) (w 0x10c019402f8052 0x44173800b001a 0xcc02080f68017 0x4400580070086)))) (q (q (q (w 0x2e017802902de 0x2c04481af0089 0x24c01480150022 0xbf41da400b8022) (w 0x2403484c10212 0x3c00b8015006e 0x37401880d501ae 0x8a006c0110016)) (q (w 0xc400680dd08aa 0x74a005c00b0022 0x404299400d8e22 0x640138011003e) (w 0x5603082e6801f 0x3e005800f0016 0x32412487550339 0xb9c00c80b1028e))) (q (q (w 0x440078005037a 0x12c06b400f8016 0x2c00780148047 0x22005c0110126) (w 0x14ca007c11f0176 0x44013801f0206 0x15400440158016 0x3c1838015005a)) (q (w 0x3e00581150ace 0x56026810301a9 0xb9a00fc6a500d2 0x2c013801f036e) (w 0x7e008800f000e 0x7c224801501b5 0x2c008800f000e 0x3e2f48494800f)))))) (q (q (q (q (q (w 0xb9a009c2db0025 0x159c163829f00a6 0x1409383b9022a 0x4404580db0026) (w 0x8a009c0070016 0x46c0db40158206 0x540028013003f 0xb9c008800b000e)) (q (w 0x9b408a85668027 0x8e00880db0016 0xc011801f05cd 0x4c0448015000a) (w 0x24c008800b000e 0x600080038022 0x12b4244815f0929 0x36424740018002))) (q (q (w 0x160498239063a 0x2e00080078006 0xc049844900f5 0x46057800101fe) (w 0x1f407c81290bd1 0x24c25c8495018a 0x400584b7095a 0x125403e800c8017)) (q (w 0x12dc00784170a32 0x1940288005007e 0x4001800b095a 0xea428e800c801f) (w 0x3625684d700fa 0x24009c1830279 0x167400a81130216 0x24c083800d0206)))) (q (q (q (w 0x3c0018005096e 0x20a006c0010016 0x25a00ac103002a 0x44c08581070026) (w 0x3406e80030126 0x1254007800b0002 0x92a000c0030022 0x2e058815100c6)) (q (w 0x1840758349062d 0x116437884bc801b 0x1b4c124400f80d6 0xe44122800f039a) (w 0xce40058111001a 0xec11c80bd07c2 0x18405480b1079a 0x6424a80010006))) (q (q (w 0x13c030400b8002 0x2e00580030002 0x244155835500cd 0x641b183150b5e) (w 0x3600182390002 0x1e4012843b03dd 0x108c17e84890006 0x8e400682cd05ae)) (q (w 0x400c84950006 0xcf41a184bc801f 0xc03c8025088e 0x3640528337024a) (w 0x400580190472 0x1254244800f0006 0xc02007c0010032 0xac2d3846f0042))))) (q (q (q (q (w 0x12e406280250876 0x125400084b70006 0x3c15c800b0912 0x32005c0010032) (w 0x2c001829105b2 0x1d5c0e68160801b 0x3e29d804902d2 0x3c2f9810d00e1)) (q (w 0x12dc00580190e22 0x400c800d0572 0x400c84950912 0x2c05f84b68017) (w 0x12540008019001a 0x14005c0010032 0xaa4084400d8006 0xf400d831f0296))) (q (q (w 0x3e1aa827306b2 0x12e403e80c503b9 0x2c07d8093001e 0x6425b80610006) (w 0x702007c00d0002 0xac40be829d0272 0xd5403e82af061e 0x49400180930282)) (q (w 0x24c03e81dd0002 0x425b80610016 0x12e4007800d0982 0x2cc0498136801b) (w 0x40018105000a 0x160c09e8014800b 0x24c096810b026e 0x400181050032)))) (q (q (q (w 0x2c0068005000e 0x160008019092a 0x64c1b980030041 0x12003c001000a) (w 0x482005c00702b6 0x2c2c7829500b2 0x11c01a80f5002e 0x4003800501ba)) (q (w 0xfb40688488801b 0x1040e681bf0822 0x740bb8521049e 0x36404c80090242) (w 0x3409e82a1020e 0x18400582b9031a 0xd407a8057002e 0xc06e8047024a))) (q (q (w 0x640028495000e 0x73405640078002 0x5141258169027e 0x374001806d0afa) (w 0x125409280170572 0x1c0008019000a 0x1a405c81fe800f 0x24c04b80d5016a)) (q (w 0x64002800701ba 0x30002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h61 h76 h95 h97 h109 h111 h117 h123 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u12 := (R (R (R Z3928 u39 39) u76 76) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u23 := (R (R (R Z4022 u39 39) u87 87) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u51 := (R (R (R Z4108 u39 39) u103 103) u115 115)
  have u56 := (R (R (R Z4110 u39 39) u103 103) u120 120)
  have good : Claims4 f s2546734 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1495 u95 95) u125 125),Z3536,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z531,(R u98 Z1943 98),Z3960,Z531⟩,⟨Z811,Z2345,Z811,Z811⟩,⟨Z1239,Z2946,Z1239,Z1239⟩⟩,⟨⟨Z186,Z1536,Z3620,Z186⟩,⟨Z645,(R u109 Z2096 109),(R (R Z4053 u39 39) u103 103),Z645⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2435,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1290 18),Z2998,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z300,Z1643,Z3784,Z300⟩,⟨Z718,Z2200,Z4115,Z718⟩,⟨(R (R Z1048 u17 17) u53 53),Z2647,(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3122 u123 123) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3866,(R u65 Z437 65)⟩,⟨Z780,Z2266,Z780,Z780⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u56 Z2767 56),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨Z1425,Z3321,Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1499 u95 95) u125 125),Z3560,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z555,(R u98 Z1950 98),(R (R Z3969 u39 39) u103 103),Z555⟩,⟨Z818,(R u109 Z2359 109),Z818,Z818⟩,⟨(R Z1260 u17 17),(R (R Z2960 u123 123) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z221 65),Z1541,Z3719,(R u65 Z221 65)⟩,⟨Z650,(R u109 Z2109 109),Z4063,Z650⟩,⟨(R (R (R Z965 u81 81) u87 87) u115 115),(R (R Z2460 u47 47) u64 64),(R (R (R Z965 u81 81) u87 87) u115 115),(R (R (R Z965 u81 81) u87 87) u115 115)⟩,⟨(R u82 Z1322 82),(R Z3015 u114 114),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z328,(R (R Z1654 u95 95) u128 128),Z3823,Z328⟩,⟨Z724,(R (R Z2221 u111 111) u123 123),Z4138,Z724⟩,⟨(R (R Z1070 u81 81) u87 87),(R u119 (R u117 Z2727 117) 119),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u61 Z3137 61) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1836 98),Z3897,(R u65 Z447 65)⟩,⟨(R u12 Z784 12),(R u109 Z2307 109),(R u12 Z784 12),(R u12 Z784 12)⟩,⟨Z1182,(R u117 Z2789 117),Z1182,Z1182⟩,⟨Z1438,Z3333,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1527,Z3578,(R u65 Z126 65)⟩,⟨(R Z559 u76 76),(R u56 Z2030 56),Z3980,(R Z559 u76 76)⟩,⟨(R Z825 u76 76),(R u109 Z2364 109),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1268,Z2965,Z1268,Z1268⟩⟩,⟨⟨(R u65 Z233 65),Z1547,Z3758,(R u65 Z233 65)⟩,⟨(R u109 Z657 109),(R u98 Z2151 98),Z4070,(R u109 Z657 109)⟩,⟨(R u82 Z999 82),(R (R Z2484 u111 111) u128 128),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1329 82),(R (R Z3092 u59 59) u64 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z383,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3831,Z383⟩,⟨(R (R Z750 u31 31) u47 47),(R u12 Z2233 12),Z4166,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1107 82),(R u117 Z2733 117),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1399,Z3221,Z1399,Z1399⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z1850,Z3909,(R (R Z507 u66 66) u76 76)⟩,⟨(R u12 Z790 12),(R (R (R u109 Z2323 109) u111 111) u125 125),(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u56 (R u23 Z1192 23) 56),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u56 (R u23 Z1192 23) 56),(R u56 (R u23 Z1192 23) 56)⟩,⟨Z1447,Z3460,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1532,Z3616,(R u65 Z130 65)⟩,⟨Z618,(R (R Z2058 u103 103) u120 120),Z4041,Z618⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2369,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1280,Z2992,Z1280,Z1280⟩⟩,⟨⟨Z275,(R (R Z1628 u31 31) u64 64),Z3763,Z275⟩,⟨(R u109 Z663 109),(R u98 Z2160 98),(R (R Z4105 u39 39) u103 103),(R u109 Z663 109)⟩,⟨(R u82 Z1010 82),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1341,Z3117,Z1341,Z1341⟩⟩,⟨⟨Z404,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3858,Z404⟩,⟨(R (R Z775 u95 95) u111 111),Z2254,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R u119 (R u117 Z2742 117) 119),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u12 Z1413 12),(R (R Z3225 u125 125) u128 128),(R u12 Z1413 12),(R u12 Z1413 12)⟩⟩,⟨⟨(R u12 Z518 12),(R u98 Z1932 98),Z3945,(R u12 Z518 12)⟩,⟨(R u12 Z796 12),(R (R u109 Z2327 109) u125 125),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R (R Z1230 u87 87) u120 120),(R u61 Z2917 61),(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,⟨Z1478,Z3467,Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1496 u95 95) u125 125),Z3539,(R u65 Z24 65)⟩,⟨Z550,(R u98 Z1944 98),Z3964,Z550⟩,⟨Z812,(R u109 Z2356 109),Z812,Z812⟩,⟨Z1247,Z2947,Z1247,Z1247⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1538,Z3639,(R (R Z191 u66 66) u76 76)⟩,⟨Z646,(R u109 Z2102 109),Z4054,Z646⟩,⟨Z917,(R (R Z2456 u47 47) u64 64),Z917,Z917⟩,⟨(R u18 Z1303 18),Z3003,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u23 Z308 23),Z1644,Z3787,(R u23 Z308 23)⟩,⟨Z719,(R (R Z2217 u111 111) u123 123),Z4121,Z719⟩,⟨Z1057,(R u56 (R u51 Z2652 51) 56),Z1057,Z1057⟩,⟨Z1370,(R Z3123 u128 128),Z1370,Z1370⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1826 98),Z3870,(R u65 Z440 65)⟩,⟨Z781,(R Z2271 u76 76),Z781,Z781⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u56 Z2768 56),(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨Z1427,Z3325,Z1427,Z1427⟩⟩⟩,⟨⟨⟨Z88,Z1500,Z3572,Z88⟩,⟨Z556,Z2011,Z3970,Z556⟩,⟨Z819,(R u109 Z2361 109),Z819,Z819⟩,⟨Z1262,(R (R Z2961 u123 123) u125 125),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z225 65),Z1542,Z3722,(R u65 Z225 65)⟩,⟨Z652,(R Z2114 u97 97),Z4064,Z652⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),Z2472,(R (R (R Z966 u81 81) u87 87) u115 115),(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨(R u82 Z1323 82),(R Z3016 u114 114),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z331,(R (R Z1655 u95 95) u128 128),Z3826,Z331⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2222 u111 111) u123 123),Z4139,(R (R Z747 u31 31) u47 47)⟩,⟨Z1076,(R u119 (R u117 Z2729 117) 119),Z1076,Z1076⟩,⟨(R (R Z1393 u95 95) u123 123),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1837 98),Z3902,(R u65 Z449 65)⟩,⟨Z786,(R u109 Z2309 109),Z786,Z786⟩,⟨(R u56 (R u23 Z1186 23) 56),Z2799,(R u56 (R u23 Z1186 23) 56),(R u56 (R u23 Z1186 23) 56)⟩,⟨(R Z1441 u76 76),Z3335,(R Z1441 u76 76),(R Z1441 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1528,Z3579,(R u65 Z127 65)⟩,⟨(R Z560 u76 76),(R u56 Z2031 56),Z4034,(R Z560 u76 76)⟩,⟨(R Z826 u76 76),(R u109 Z2365 109),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1273,Z2977,Z1273,Z1273⟩⟩,⟨⟨(R u65 Z237 65),Z1551,Z3760,(R u65 Z237 65)⟩,⟨Z658,(R u98 Z2154 98),Z4077,Z658⟩,⟨(R u82 Z1000 82),(R (R Z2485 u111 111) u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),(R (R Z3093 u59 59) u64 64),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z400,(R u98 Z1735 98),Z3832,Z400⟩,⟨Z751,(R u12 Z2242 12),Z4167,Z751⟩,⟨(R u82 Z1109 82),(R u117 Z2736 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u12 Z1400 12),Z3222,(R u12 Z1400 12),(R u12 Z1400 12)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R u117 (R u109 Z1886 109) 117),Z3915,(R (R Z509 u66 66) u76 76)⟩,⟨Z793,(R (R u109 Z2324 109) u111 111),Z793,Z793⟩,⟨(R u56 Z1200 56),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u61 Z1465 61),Z3463,(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩⟩,⟨⟨⟨Z139,Z1533,Z3617,Z139⟩,⟨Z621,(R (R Z2060 u103 103) u120 120),Z4048,Z621⟩,⟨(R u82 Z906 82),Z2370,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1282 u81 81),Z2994,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z276,(R (R Z1629 u31 31) u64 64),Z3764,Z276⟩,⟨(R u109 Z664 109),(R u98 Z2161 98),(R (R Z4111 u39 39) u103 103),(R u109 Z664 109)⟩,⟨(R u82 Z1011 82),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3118 u123 123) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z405,Z1746,Z3860,Z405⟩,⟨(R (R Z776 u95 95) u111 111),Z2255,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R u117 Z2745 117),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u12 Z1414 12),(R (R Z3226 u125 125) u128 128),(R u12 Z1414 12),(R u12 Z1414 12)⟩⟩,⟨⟨(R u12 Z519 12),(R u98 Z1936 98),Z3946,(R u12 Z519 12)⟩,⟨Z805,(R (R (R u109 Z2328 109) u111 111) u125 125),Z805,Z805⟩,⟨(R (R Z1231 u87 87) u120 120),(R u61 Z2918 61),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1479,Z3488,Z1479,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1497 u95 95) u125 125),Z3540,(R u65 Z25 65)⟩,⟨Z551,(R u98 Z1948 98),Z3965,Z551⟩,⟨Z813,(R u109 Z2357 109),Z813,Z813⟩,⟨Z1248,Z2948,Z1248,Z1248⟩⟩,⟨⟨(R u1 Z205 1),Z1539,Z3641,(R u1 Z205 1)⟩,⟨Z647,(R u109 Z2103 109),Z4056,Z647⟩,⟨(R u51 (R u23 Z935 23) 51),(R (R Z2458 u47 47) u64 64),(R u51 (R u23 Z935 23) 51),(R u51 (R u23 Z935 23) 51)⟩,⟨(R u82 Z1316 82),Z3004,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u23 Z314 23),Z1646,Z3789,(R u23 Z314 23)⟩,⟨Z720,(R (R Z2219 u111 111) u123 123),Z4122,Z720⟩,⟨(R u117 Z1058 117),Z2693,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u61 Z3125 61) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1827 98),Z3881,(R u65 Z443 65)⟩,⟨(R u12 Z782 12),(R Z2273 u76 76),(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u117 Z2787 117),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨Z1429,Z3327,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1503,Z3575,(R u65 Z116 65)⟩,⟨Z557,(R u56 Z2025 56),Z3972,Z557⟩,⟨Z823,(R u109 Z2362 109),Z823,Z823⟩,⟨Z1265,(R Z2963 u125 125),Z1265,Z1265⟩⟩,⟨⟨(R u65 Z231 65),Z1545,Z3724,(R u65 Z231 65)⟩,⟨(R u109 Z654 109),(R u98 Z2145 98),(R (R Z4067 u39 39) u103 103),(R u109 Z654 109)⟩,⟨(R u82 Z997 82),Z2474,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R Z3017 u114 114),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z1656 u95 95) u128 128),Z3829,(R (R Z349 u87 87) u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),Z2223,Z4140,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R u119 (R u117 Z2730 117) 119),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1394,Z3177,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1839 98),Z3903,(R u65 Z450 65)⟩,⟨(R u12 Z788 12),(R u109 Z2311 109),(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R u56 (R u23 Z1189 23) 56),(R (R Z2805 u114 114) u120 120),(R u56 (R u23 Z1189 23) 56),(R u56 (R u23 Z1189 23) 56)⟩,⟨(R Z1444 u76 76),Z3337,(R Z1444 u76 76),(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1529,Z3613,(R u65 Z128 65)⟩,⟨(R Z561 u76 76),Z2052,(R (R Z4038 u39 39) u103 103),(R Z561 u76 76)⟩,⟨Z827,Z2367,Z827,Z827⟩,⟨Z1274,Z2978,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z238 65),Z1552,Z3761,(R u65 Z238 65)⟩,⟨(R u109 Z659 109),(R u98 Z2157 98),Z4078,(R u109 Z659 109)⟩,⟨(R u82 Z1007 82),(R (R Z2486 u111 111) u128 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z401,(R u98 Z1736 98),Z3848,Z401⟩,⟨(R (R Z773 u95 95) u111 111),Z2250,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u119 (R u117 Z2738 117) 119),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1401,Z3223,Z1401,Z1401⟩⟩,⟨⟨Z512,(R u109 Z1887 109),Z3917,Z512⟩,⟨(R u12 Z794 12),(R (R (R u109 Z2325 109) u111 111) u125 125),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨Z1222,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1222,Z1222⟩,⟨(R u61 Z1466 61),Z3464,(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩⟩,⟨⟨⟨Z173,Z1534,Z3618,Z173⟩,⟨Z630,Z2064,Z4049,Z630⟩,⟨(R u82 Z907 82),Z2371,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1285 u81 81),Z2995,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1630 u31 31) u64 64),Z3771,(R Z296 u66 66)⟩,⟨Z665,Z2170,(R (R Z4112 u39 39) u103 103),Z665⟩,⟨(R u82 Z1012 82),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3119 u123 123) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),Z1781,Z3861,(R u1 Z423 1)⟩,⟨Z777,Z2257,Z777,Z777⟩,⟨(R u82 Z1120 82),(R (R u117 Z2751 117) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1421,(R (R Z3227 u125 125) u128 128),Z1421,Z1421⟩⟩,⟨⟨(R u12 Z522 12),(R u98 Z1937 98),(R (R Z3949 u39 39) u103 103),(R u12 Z522 12)⟩,⟨Z806,Z2329,Z806,Z806⟩,⟨Z1235,(R u61 Z2919 61),Z1235,Z1235⟩,⟨Z1481,Z3496,Z1481,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1498 u125 125),Z3543,(R u65 Z28 65)⟩,⟨Z554,(R u98 Z1949 98),Z3966,Z554⟩,⟨Z817,(R u109 Z2358 109),Z817,Z817⟩,⟨Z1251,(R (R Z2959 u123 123) u125 125),Z1251,Z1251⟩⟩,⟨⟨(R u1 Z206 1),Z1540,Z3716,(R u1 Z206 1)⟩,⟨(R u109 Z648 109),Z2106,Z4062,(R u109 Z648 109)⟩,⟨Z951,(R (R Z2459 u47 47) u64 64),Z951,Z951⟩,⟨(R u82 Z1319 82),(R Z3013 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u23 Z317 23),Z1649,Z3792,(R u23 Z317 23)⟩,⟨Z721,(R Z2220 u123 123),Z4123,Z721⟩,⟨(R u117 Z1069 117),(R (R (R Z2696 u114 114) u115 115) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u61 Z3128 61) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1828 98),Z3896,(R u65 Z446 65)⟩,⟨(R u12 Z783 12),(R Z2275 u76 76),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u117 Z2788 117),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨Z1433,Z3328,Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1516,Z3577,(R u65 Z125 65)⟩,⟨Z558,(R u56 Z2028 56),Z3978,Z558⟩,⟨(R Z824 u76 76),(R u109 Z2363 109),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1267,(R (R Z2964 u123 123) u125 125),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z232 65),Z1546,Z3756,(R u65 Z232 65)⟩,⟨Z656,(R u98 Z2148 98),Z4068,Z656⟩,⟨(R u82 Z998 82),(R (R Z2482 u111 111) u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),Z3071,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R Z1657 u95 95) u128 128),Z3830,(R (R Z350 u87 87) u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),(R u12 Z2230 12),Z4165,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R u117 Z2732 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1395,Z3220,Z1395,Z1395⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1840 98),(R (R Z3906 u39 39) u103 103),(R u65 Z452 65)⟩,⟨(R u12 Z789 12),(R u109 Z2320 109),(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u56 (R u23 Z1191 23) 56),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u56 (R u23 Z1191 23) 56),(R u56 (R u23 Z1191 23) 56)⟩,⟨(R Z1446 u76 76),Z3339,(R Z1446 u76 76),(R Z1446 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1530,Z3614,(R u65 Z129 65)⟩,⟨(R Z562 u76 76),Z2055,Z4039,(R Z562 u76 76)⟩,⟨(R Z829 u76 76),Z2368,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1277,(R Z2990 u50 50),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z239 65),Z1606,Z3762,(R u65 Z239 65)⟩,⟨(R u109 Z660 109),(R u98 Z2158 98),(R (R Z4103 u39 39) u103 103),(R u109 Z660 109)⟩,⟨(R u82 Z1009 82),Z2488,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1337,(R (R Z3096 u59 59) u64 64),Z1337,Z1337⟩⟩,⟨⟨Z402,(R u98 Z1739 98),Z3854,Z402⟩,⟨(R (R Z774 u95 95) u111 111),Z2252,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R u119 (R u117 Z2739 117) 119),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u12 Z1404 12),(R (R Z3224 u125 125) u128 128),(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨(R u12 Z513 12),(R u117 (R u109 Z1898 109) 117),Z3940,(R u12 Z513 12)⟩,⟨(R u12 Z795 12),(R (R (R u109 Z2326 109) u111 111) u125 125),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨Z1225,Z2912,Z1225,Z1225⟩,⟨(R u61 Z1467 61),Z3465,(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩⟩,⟨⟨⟨Z174,Z1535,Z3619,Z174⟩,⟨Z632,(R u109 Z2091 109),Z4050,Z632⟩,⟨(R u82 Z910 82),Z2381,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1286 u81 81),Z2997,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1631 u31 31) u64 64),Z3774,(R Z298 u66 66)⟩,⟨Z701,(R (R Z2193 u47 47) u59 59),(R (R Z4113 u39 39) u103 103),Z701⟩,⟨Z1023,(R (R (R u51 Z2620 51) u55 55) u59 59),Z1023,Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3120 u123 123) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z1793 u97 97) u103 103) u115 115),Z3864,(R u65 Z434 65)⟩,⟨(R u12 Z778 12),Z2261,(R u12 Z778 12),(R u12 Z778 12)⟩,⟨(R u82 Z1121 82),Z2753,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1424,Z3317,Z1424,Z1424⟩⟩,⟨⟨Z524,(R u98 Z1942 98),Z3952,Z524⟩,⟨Z807,Z2342,Z807,Z807⟩,⟨Z1236,Z2922,Z1236,Z1236⟩,⟨Z1490,Z3521,Z1490,Z1490⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
