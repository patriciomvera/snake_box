import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2546959 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10604068894) (lf 155655) (lf 155655)) (lf 10846928731713944436742) (lf 13490512007) (lf 138005018599635)) (node (node (lf 113809185431687) (lf 123158187999296) (lf 113809185431687) (lf 113809185431687)) (lf 1360112928808026126) (lf 123709085573265) (lf 139104664395965)) (node (lf 12282159239) (lf 12416622771) (lf 53332555817037) (lf 3473729)) (node (lf 87971601793174) (lf 1548349) (lf 16040648871) (lf 3539325))) (node (node (node (lf 11208302727) (lf 1876131) (lf 11208302727) (lf 11208302727)) (lf 3825541129) (lf 58829979623499) (lf 136905641320661)) (node (node (lf 1187857) (lf 16242032754) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 14295916691) (lf 3416479)) (node (lf 50031738740763) (lf 11437233557518980268054) (lf 121510733389981) (lf 3359067)) (node (lf 35736342732825) (lf 139100906021045) (lf 136904835670185) (lf 133050571571216))) (node (node (node (lf 9597722763) (lf 11677769774) (lf 9597722763) (lf 9597722763)) (lf 58827831894059) (lf 14832738507) (lf 8121131113)) (node (node (lf 3422724115) (lf 1876074) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 14295916693) (lf 3359007)) (node (lf 120409073868939) (lf 35737953443865) (lf 53332555800657) (lf 3211625)) (node (lf 123705863938193) (lf 9298023808193998979228) (lf 1080994217999302828) (lf 1875992))) (node (node (node (lf 112710479093899) (lf 133053121708086) (lf 112710479093899) (lf 112710479093899)) (lf 7315234829) (lf 1071971074416623758) (lf 16846315739)) (node (node (lf 46731190542357) (lf 138554706460786) (lf 46731190542357) (lf 46731190542357)) (lf 102816619585683) (lf 12691900403601361141784) (lf 3457327)) (node (lf 6936696433977169445004) (lf 33539064422427) (lf 860261) (lf 3309941)) (node (lf 434211) (lf 680003) (lf 1085498367919587536) (lf 10469851164)))) (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (lf 12282306727) (lf 5973352521) (lf 1126034063570518226)) (node (node (lf 96217938911371) (lf 133053792796736) (lf 96217938911371) (lf 96217938911371)) (lf 8781442908838841073806) (lf 132505178579089) (lf 1139548160517701820)) (node (lf 84628054252200188107210772) (lf 12685090997) (lf 68725718605853) (lf 3178821)) (node (lf 1318945) (lf 68723839311931) (lf 130857454583974) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 16241279011) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 113813212455051) (lf 139104933028053)) (node (node (lf 97317584773263) (lf 15369715802) (lf 97317584773263) (lf 97317584773263)) (lf 97318524526737) (lf 16309182611) (lf 3383707)) (node (lf 120407194837147) (lf 100617327796375) (lf 139103322218701) (lf 3244381)) (node (lf 53330676293661) (lf 106115557138589) (lf 1630362445917470762) (lf 10603446296))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 15906513101) (lf 8121032761)) (node (node (lf 5570453523) (lf 16242221170) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497320616) (lf 1098999269653364884) (lf 3490079)) (node (lf 8043618172539944263818) (lf 136901614297269) (lf 1585320401054597152) (lf 3391851)) (node (lf 1008894837821505680) (lf 1441187618913452064) (lf 16175194287) (lf 16643981336))) (node (node (node (lf 918820095555379338) (lf 13825949754) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906218155) (lf 53331750395921) (lf 2072701)) (node (lf 116560313360530) (lf 6863008549520194945170) (lf 1558296054712582170) (lf 3277107)) (node (lf 8117414155484147122316) (lf 1414162721943142426) (lf 1908965) (lf 3277175)) (node (lf 1384611) (lf 696397) (lf 1085497268139327664) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 12282290311) (lf 14027399367) (lf 1126033512673722546)) (node (node (lf 113810124955783) (lf 16241279043) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 132506252353681) (lf 3162371)) (node (lf 32437673631771) (lf 9002857885867424759956) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 53328528793629) (lf 68723839311917) (lf 13282196222757233557544) (lf 102264245534736))) (node (node (node (lf 9740205152083657170950) (lf 16912769148) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637815465) (lf 113263389532298) (lf 9150688575524852891828)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 7852433491) (lf 3457297)) (node (lf 120407060603019) (lf 101167352037526) (lf 139103053652125) (lf 3473761)) (node (lf 53330676293649) (lf 139101174472861) (lf 68727060930667) (lf 12214255640))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 837764100167843978) (lf 15906480269) (lf 16712106216)) (node (node (lf 10403111059) (lf 16107044970) (lf 10403111059) (lf 10403111059)) (lf 8855301943827363070096) (lf 1720470) (lf 3260709)) (node (lf 85837127663781805736280084) (lf 136902151184565) (lf 15101296800) (lf 3285391)) (node (lf 319523) (lf 106115557171377) (lf 1974385) (lf 95667980976156))) (node (node (node (lf 25840603766799) (lf 15369453626) (lf 25840603766799) (lf 25840603766799)) (lf 12684992653) (lf 62128917192721) (lf 1711436585662906428)) (node (lf 30238650343447) (lf 3825639475) (lf 138003407855819) (lf 3359035)) (node (lf 1288047087694594070) (lf 102816351084699) (lf 15638225095) (lf 3449251)) (node (lf 1482921) (lf 1876169) (lf 7852679219) (lf 100066161770526)))) (node (node (node (node (lf 1543626759) (lf 1687587) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 14027399305) (lf 68727329415221)) (node (node (lf 7600770206283894702214) (lf 1687653) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 62125695688721) (lf 1728595) (lf 3260675)) (node (lf 32437673615379) (lf 3825655831) (lf 123709890977949) (lf 3162451)) (node (lf 35736342749201) (lf 106115557187757) (lf 16712016073) (lf 123154966773776))) (node (node (node (lf 2885787659) (lf 11677491246) (lf 2885787659) (lf 2885787659)) (lf 1400875) (lf 5436448781) (lf 991287)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 5973385237) (lf 3424537)) (node (lf 102815008776331) (lf 66524816023607) (lf 9298167940976811278492) (lf 3195235)) (node (lf 106113677910161) (lf 9298023808194401697964) (lf 139104396091565) (lf 1687576))) (node (node (node (lf 9887797121270329483274) (lf 12214640694) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3020251149) (lf 131405532684431) (lf 16712007864)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 53332287332377) (lf 3211559)) (node (lf 103914386186381) (lf 1116994424628740264) (lf 1859683) (lf 3482023)) (node (lf 1368227) (lf 106115490054304) (lf 1657386792259289136) (lf 13825703964))) (node (node (node (lf 96216999387275) (lf 136351925076026) (lf 96216999387275) (lf 96216999387275)) (lf 1433647) (lf 123709085573321) (lf 139105067180221)) (node (lf 12282159251) (lf 3825639445) (lf 1126020867820175514) (lf 3522875)) (node (lf 88521357615255) (lf 1126003273486450858) (lf 15637995687) (lf 3391869)) (node (lf 1876149) (lf 125358554317000) (lf 138005152948435) (lf 119857371365406))))) (node (node (node (node (node (lf 548871) (lf 131951999451166) (lf 548871) (lf 548871)) (lf 100617059377319) (lf 1695943) (lf 138005018599603)) (node (node (lf 96217938927759) (lf 15369502784) (lf 96217938927759) (lf 96217938927759)) (lf 97318524477583) (lf 132505178595473) (lf 1139548161054703836)) (node (lf 819742003734659206) (lf 12685058227) (lf 68725987057755) (lf 3506497)) (node (lf 87971601793166) (lf 35738222026805) (lf 130857454813382) (lf 3383707))) (node (node (node (lf 13355786375) (lf 1335402) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 58829979607051) (lf 136905641320629)) (node (node (lf 82209907429036952849072140) (lf 16644685944) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695639569) (lf 133605361361107) (lf 3482023)) (node (lf 87421711769747) (lf 101717107957927) (lf 139103053766813) (lf 3391835)) (node (lf 53328528777241) (lf 103916399599773) (lf 9150666052578913616040) (lf 136349106503696))) (node (node (node (lf 10403029131) (lf 15369355310) (lf 10403029131) (lf 10403029131)) (lf 58827831861259) (lf 15906480331) (lf 8121131097)) (node (node (lf 1812127763) (lf 16107044965) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 16443482325) (lf 3408159)) (node (lf 6862900449933387776138) (lf 66524816023593) (lf 1585320401323098192) (lf 3309929)) (node (lf 123708011454621) (lf 1581121) (lf 1135037413527748780) (lf 868376))) (node (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 1071970524325265550) (lf 16846315707)) (node (node (lf 99516339626131) (lf 138555109113976) (lf 99516339626131) (lf 99516339626131)) (lf 133603213631667) (lf 1794139) (lf 3506479)) (node (lf 8117288054694580748428) (lf 1414163272303001642) (lf 893029) (lf 3342709)) (node (lf 368681) (lf 811075) (lf 1085498367919587504) (lf 131951865233436)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 7047094345) (lf 1126034063570518194)) (node (node (lf 113810124955787) (lf 136352327729216) (lf 113810124955787) (lf 113810124955787)) (lf 1071953480082866318) (lf 132506252353737) (lf 1139544861982818492)) (node (lf 1269787) (lf 12416622741) (lf 68725987057749) (lf 3195205)) (node (lf 18144022470681) (lf 68723570860077) (lf 130857051930790) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 16241680498) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 120410282221707) (lf 139104933028021)) (node (node (lf 114909770817679) (lf 14630600794) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849709) (lf 133605361344659) (lf 3293449)) (node (lf 102814874558611) (lf 101167352135846) (lf 123709890863261) (lf 3318163)) (node (lf 35736342700049) (lf 139101174472885) (lf 1630362445917274154) (lf 286744))) (node (node (node (lf 11476787339) (lf 136351119769646) (lf 11476787339) (lf 11476787339)) (lf 102816082649227) (lf 14027432077) (lf 8120901689)) (node (node (lf 10134659219) (lf 16643981413) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 14161600663) (lf 3522847)) (node (lf 8043618171440365453450) (lf 106115288719529) (lf 12986944727638820388896) (lf 3457387)) (node (lf 1008911880453079196) (lf 1441187618913386528) (lf 1958095) (lf 16912449560))) (node (node (node (lf 918828891648401546) (lf 119859250413626) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 62128917192777) (lf 68726792364093)) (node (lf 1237015) (lf 8929043885775664726162) (lf 1558295504352788506) (lf 3309875)) (node (lf 8117414157133615890572) (lf 103916399648923) (lf 1941733) (lf 3309943)) (node (lf 1417379) (lf 11953940565911115726914) (lf 1990771) (lf 10603487262)))) (node (node (node (node (lf 89070240874630) (lf 12482723875) (lf 89070240874630) (lf 89070240874630)) (lf 6715398561535624495238) (lf 15638012103) (lf 2007157)) (node (node (lf 113811198697607) (lf 16643981379) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688745) (lf 8265082710607389065360) (lf 3187075)) (node (lf 50029859676187) (lf 1499191) (lf 123709890978005) (lf 3342661)) (node (lf 18144022437905) (lf 68723839311901) (lf 16712081641) (lf 105562780467216))) (node (node (node (lf 92368641532038) (lf 100067235512366) (lf 92368641532038) (lf 92368641532038)) (lf 12416524425) (lf 119860459298954) (lf 9298262528114529304756)) (node (node (lf 7674566190327676371080) (lf 138553095848026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 5704933397) (lf 3490065)) (node (lf 120409073885339) (lf 100617260679318) (lf 9298167940976811344076) (lf 3490145)) (node (lf 88521357631633) (lf 139100905971869) (lf 62129722712141) (lf 12482723864))) (node (node (node (lf 13624500363) (lf 13825916982) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 131405666967751) (lf 136905574121656)) (node (node (lf 12013723795) (lf 16241279082) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 1622166) (lf 3309861)) (node (lf 85837127663781805736280076) (lf 136902151184553) (lf 123709823778976) (lf 3375473)) (node (lf 352291) (lf 106115557171361) (lf 1657386792527921232) (lf 100066027552796))) (node (node (node (lf 25840603750411) (lf 12483117114) (lf 25840603750411) (lf 25840603750411)) (lf 15906349229) (lf 123709085573325) (lf 1711436585126035516)) (node (lf 10256632912558071889926) (lf 4094074931) (lf 1126020867820241098) (lf 3391803)) (node (lf 1288047087694594062) (lf 138001260109979) (lf 15638225063) (lf 3187075)) (node (lf 1876137) (lf 1745101) (lf 64329148424243) (lf 102265185058846)))) (node (node (node (node (lf 2617368583) (lf 1687715) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 15638012041) (lf 68727597867061)) (node (node (lf 7600842263877932630150) (lf 1876174) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 62126769446957) (lf 12470512450370236071954) (lf 3293443)) (node (lf 50029859659795) (lf 30239992635415) (lf 139103053766869) (lf 3277139)) (node (lf 53328528793617) (lf 106115557187741) (lf 16712016041) (lf 15369109520))) (node (node (node (lf 1812062219) (lf 13825851438) (lf 1812062219) (lf 1812062219)) (lf 32438747504683) (lf 7315628109) (lf 942135)) (node (node (lf 7674638256168252833928) (lf 133055940280416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 7852433429) (lf 3391773)) (node (lf 120407194820747) (lf 66524279136281) (lf 9298154428528259072156) (lf 3309923)) (node (lf 123705863954577) (lf 9298023808194401697948) (lf 132507057627309) (lf 14630469656))) (node (node (node (lf 86321394720907) (lf 15369420854) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 1071971074416656582) (lf 16980599027)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 100617462112403) (lf 66526963769417) (lf 3309863)) (node (lf 121508719730843) (lf 1116998273120780456) (lf 13060808269526108487714) (lf 3506545)) (node (lf 1400995) (lf 106115489988768) (lf 132507057856721) (lf 119857237147676))) (node (node (node (lf 113809185431691) (lf 138550948364346) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417126) (lf 132505178595529) (lf 139105067049149)) (node (lf 100615985488007) (lf 7852204085) (lf 1126020317460381850) (lf 3350935)) (node (lf 88521357615247) (lf 1126003273486450842) (lf 16040878279) (lf 3416479)) (node (lf 1026919682631073954) (lf 13893181639) (lf 138005152948403) (lf 123155906297886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051511095326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745435815) (lf 13893165191) (lf 138005018468531)) (node (node (lf 113810124972175) (lf 12885770304) (lf 113810124972175) (lf 113810124972175)) (lf 96218744414351) (lf 132506252353741) (lf 1139548161054703804)) (node (lf 48929945346057) (lf 12148170901) (lf 53332555816989) (lf 3522881)) (node (lf 87971601760398) (lf 35738222026797) (lf 130857454813350) (lf 9663873040))) (node (node (node (lf 10134610055) (lf 16107044899) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 12175256454401242972170) (lf 139104664576213)) (node (node (lf 82209907429036952849072136) (lf 16913121404) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446929) (lf 16309248211) (lf 3514795)) (node (lf 87421711769739) (lf 101717107957911) (lf 139103322218709) (lf 3490139)) (node (lf 35736342732817) (lf 139100906021037) (lf 59930564976683) (lf 138548129792016))) (node (node (node (lf 11476770955) (lf 11677810734) (lf 11476770955) (lf 11476770955)) (lf 102816082665643) (lf 13758980237) (lf 8121131065)) (node (node (lf 3422740499) (lf 16108003440) (lf 3422740499) (lf 3422740499)) (lf 132504104607889) (lf 14832803989) (lf 3440927)) (node (lf 8043492070650799079562) (lf 66524816023577) (lf 1585320401323098144) (lf 3342697)) (node (lf 123708011454609) (lf 11806208974138999439392) (lf 1974511) (lf 16107044888))) (node (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 1712209) (lf 16846119099)) (node (lf 117110136348821) (lf 133602945163411) (lf 1558296054712647754) (lf 3522863)) (node (lf 8117414157133615939732) (lf 1414163272303001626) (lf 958565) (lf 3211639)) (node (lf 434217) (lf 630857) (lf 1085498367919390896) (lf 133051376877596)))) (node (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (lf 12282355879) (lf 7047159881) (lf 1126034063570387122)) (node (node (lf 113811198697611) (lf 138551351017536) (lf 113811198697611) (lf 113811198697611)) (lf 1071953480082833550) (lf 123709085524113) (lf 2056431)) (node (lf 17044376608787) (lf 16443187381) (lf 68725987057741) (lf 3227973)) (node (lf 18144022470673) (lf 68723570860061) (lf 1908841) (lf 95667175669776))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 120410416439435) (lf 136905641074869)) (node (node (lf 114910844559503) (lf 131956025983066) (lf 114910844559503) (lf 114910844559503)) (lf 106114751783081) (lf 1089990970819895442) (lf 3244301)) (node (lf 120407060603027) (lf 101167352135830) (lf 139103322218653) (lf 3375457)) (node (lf 53328528744465) (lf 106115557073053) (lf 1630361895557480490) (lf 1335320))) (node (node (node (lf 13624270987) (lf 138550143057966) (lf 13624270987) (lf 13624270987)) (lf 837765199746654370) (lf 15906611405) (lf 13872496542763149099064)) (node (node (lf 10403094675) (lf 16644874360) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 1720518) (lf 3178789)) (node (lf 8043618172539877081226) (lf 136902151184567) (lf 123709890896033) (lf 3539307)) (node (lf 1008911880453079184) (lf 1441187618644951072) (lf 1958063) (lf 86871887822876))) (node (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 53331750363153) (lf 1711436585663037532)) (node (lf 17044108140563) (lf 8929061900174174208146) (lf 121510733439179) (lf 3326259)) (node (lf 1302559) (lf 138001394393267) (lf 2007269) (lf 3342711)) (node (lf 1482915) (lf 1679561) (lf 7852679267) (lf 10940039198)))) (node (node (node (node (lf 1543577607) (lf 12483584058) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 13490512009) (lf 68727597867123)) (node (node (lf 113811198828687) (lf 14631419994) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622097) (lf 8855378520966094717072) (lf 3195139)) (node (lf 50029725442067) (lf 3825655859) (lf 123709890977997) (lf 3162443)) (node (lf 35736342749209) (lf 68723570810909) (lf 16175145161) (lf 13825605648))) (node (node (node (lf 109962438189190) (lf 102266258800686) (lf 109962438189190) (lf 109962438189190)) (lf 15637881001) (lf 1679437) (lf 9298276040562678857908)) (node (node (lf 7674638247921714299016) (lf 15369764960) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 6241853525) (lf 3522833)) (node (lf 102815008776339) (lf 1515577) (lf 8265136760400524181660) (lf 3514795)) (node (lf 106113677910173) (lf 139100905906333) (lf 110016382146554406048989228) (lf 12885426200))) (node (node (node (lf 7453250302387237781643) (lf 119858981978166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 131405532717255) (lf 16712106168)) (node (node (lf 14161207443) (lf 16643981418) (lf 14161207443) (lf 14161207443)) (lf 63225878437907) (lf 14094483606) (lf 3326245)) (node (lf 103914654638235) (lf 864792845495992488) (lf 15101198496) (lf 3408241)) (node (lf 417827) (lf 106115288670369) (lf 1657386792527921200) (lf 102265050841116))) (node (node (node (lf 25840603750407) (lf 131953878499386) (lf 25840603750407) (lf 25840603750407)) (lf 15906218125) (lf 132505178595533) (lf 139105067245789)) (node (lf 100615985488019) (lf 7852171315) (lf 990912328639266970) (lf 3473723)) (node (lf 1288047087694561294) (lf 138001260044443) (lf 16040927431) (lf 3219847)) (node (lf 1482925) (lf 1876173) (lf 7718330419) (lf 105563719991326)))) (node (node (node (node (lf 2617434119) (lf 14631067738) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 1044949476249747592) (lf 112434528969722038816768052)) (node (node (lf 7600842271574581174410) (lf 1687658) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62125695672337) (lf 14698586323) (lf 3326211)) (node (lf 32437673615371) (lf 3691405351) (lf 121510733455517) (lf 3211609)) (node (lf 53330676293663) (lf 139101174472891) (lf 136905372803273) (lf 9664544784))) (node (node (node (lf 2885804043) (lf 119858445107246) (lf 2885804043) (lf 2885804043)) (lf 58827026571307) (lf 7315496973) (lf 205616728391734)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 14832804051) (lf 3490077)) (node (lf 120409073901723) (lf 35737953542169) (lf 9298167940976408625308) (lf 3342691)) (node (lf 123708011454623) (lf 9298023808194401632412) (lf 139104127393965) (lf 15033171992))) (node (node (node (lf 95117487743115) (lf 12214681654) (lf 95117487743115) (lf 95117487743115)) (lf 3288702989) (lf 936862535504150670) (lf 16980599003)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 133602945179827) (lf 53332287234073) (lf 3359023)) (node (lf 103914654638221) (lf 1116998273120764072) (lf 133056209641634) (lf 3539313)) (node (lf 1466531) (lf 106115221553312) (lf 132507057660081) (lf 123155772080156))) (node (node (node (lf 87420906365063) (lf 13825998912) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417102) (lf 114912858284177) (lf 139104664527069)) (node (lf 10671546503) (lf 7852236853) (lf 1810525) (lf 3375425)) (node (lf 88521357582479) (lf 1126003273486385306) (lf 16040878247) (lf 3473789)) (node (lf 1368103) (lf 13893181639) (lf 134706483716307) (lf 10604027934))))) (node (node (node (node (node (lf 1138823) (lf 136350046027806) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 1630343) (lf 133605898215603)) (node (node (lf 113811198713999) (lf 131954281152576) (lf 113811198713999) (lf 113811198713999)) (lf 1071953480082866342) (lf 123709085556881) (lf 1139548161054572732)) (node (lf 48932092846103) (lf 16443154611) (lf 68725718605909) (lf 3547567)) (node (lf 87421510402190) (lf 35738222026781) (lf 127558517047462) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 120410416455883) (lf 139104664576181)) (node (node (lf 88520417992841) (lf 123159932829786) (lf 88520417992841) (lf 88520417992841)) (lf 106114751783085) (lf 14698569875) (lf 3547567)) (node (lf 102815008792731) (lf 101717107859607) (lf 123709890928797) (lf 3539291)) (node (lf 53328528777233) (lf 139100906021021) (lf 1630362445917470794) (lf 10469212184))) (node (node (node (lf 13624254603) (lf 131953073193006) (lf 13624254603) (lf 13624254603)) (lf 96218878664843) (lf 14832771277) (lf 8121032793)) (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 7084346957107568115856) (lf 16443416725) (lf 3473695)) (node (lf 8043618172539944263826) (lf 106115288719541) (lf 1585320401323032608) (lf 3359083)) (node (lf 864779649745649808) (lf 1441187618913452080) (lf 16175194319) (lf 16241279000))) (node (node (node (lf 112711552966797) (lf 105565599039546) (lf 112711552966797) (lf 112711552966797)) (lf 11611234445) (lf 62128917192781) (lf 1135045111048782010)) (node (lf 98966516703378) (lf 133603213598867) (lf 1558296054712647706) (lf 3162419)) (node (lf 8117414157133615939724) (lf 1414163272302936090) (lf 1876195) (lf 3252619)) (node (lf 10773348927599370633250) (lf 696393) (lf 1085498367650955440) (lf 136349911810076)))) (node (node (node (node (lf 1335435) (lf 12214255651) (lf 1335435) (lf 1335435)) (lf 11745419399) (lf 5973286921) (lf 1099011914909499570)) (node (node (lf 96217938911367) (lf 1687619) (lf 96217938911367) (lf 96217938911367)) (lf 1071952929991475342) (lf 132505178546321) (lf 2048238)) (node (lf 17044376608779) (lf 16443220149) (lf 68725987057693) (lf 3260741)) (node (lf 35736342749213) (lf 68723839311925) (lf 66528037642281) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 119860593524939) (lf 9298276040563618513076)) (node (node (lf 114910844690577) (lf 133055537627226) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 1744981) (lf 3326221)) (node (lf 102814874558603) (lf 828762948696850582) (lf 139103053717661) (lf 3408225)) (node (lf 53330676293657) (lf 139101174472877) (lf 1941613) (lf 11677319192))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 783720904639398026) (lf 14832738445) (lf 136905641238713)) (node (node (lf 12013707411) (lf 16913309820) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497287824) (lf 14094483606) (lf 3195173)) (node (lf 1286173) (lf 136901614297257) (lf 15101296848) (lf 3260781)) (node (lf 1008911880453062800) (lf 11806208974138999439392) (lf 16040714415) (lf 10940022812))) (node (node (node (lf 17043571204103) (lf 12483076154) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 62127843385361) (lf 1711436585663037500)) (node (lf 17044108140551) (lf 1482805) (lf 121510733439131) (lf 3359031)) (node (lf 17044242358287) (lf 138001394393259) (lf 16040927459) (lf 3424633)) (node (lf 1417385) (lf 1745097) (lf 7852679251) (lf 95668115193886)))) (node (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (lf 3288670247) (lf 15638077641) (lf 68727329415253)) (node (node (lf 6420178585566483398790) (lf 15034073184) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446959) (lf 8855446076609772716176) (lf 3227907)) (node (lf 50031738724379) (lf 3825655847) (lf 139103322218715) (lf 3244363)) (node (lf 53328528793625) (lf 106115557187765) (lf 16175145129) (lf 119856431841296))) (node (node (node (lf 1006739467) (lf 105564793733166) (lf 1006739467) (lf 1006739467)) (lf 15637749897) (lf 5436448843) (lf 991347)) (node (node (lf 7674638256168252850316) (lf 15033253984) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 7852466261) (lf 3211543)) (node (lf 120407194820755) (lf 35737953558553) (lf 9298167940976811344028) (lf 3539297)) (node (lf 123705863954589) (lf 7084401006900703232156) (lf 139104396091597) (lf 548888))) (node (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 113813078204559) (lf 136905574121656)) (node (node (lf 12013756563) (lf 16912449642) (lf 12013756563) (lf 12013756563)) (lf 92487031301390908245950482) (lf 66526963769429) (lf 3162407)) (node (lf 121506840682651) (lf 1116998273120780468) (lf 123709823778976) (lf 3457393)) (node (lf 811043) (lf 106115490054320) (lf 1657386792527724592) (lf 105563585773596))) (node (node (node (lf 87420906365067) (lf 133053390143546) (lf 87420906365067) (lf 87420906365067)) (lf 8707709976289488486540) (lf 114912858316945) (lf 139105067180253)) (node (lf 10671546515) (lf 4094107701) (lf 1126020867820241050) (lf 3506491)) (node (lf 1288046537603203086) (lf 846779546229620890) (lf 16040927399) (lf 3375485)) (node (lf 1876141) (lf 1876181) (lf 138005152948451) (lf 13825720350)))) (node (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (lf 7046832169) (lf 1663051) (lf 139104933028083)) (node (node (lf 7600842271574581174406) (lf 16107815024) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 35737416572945) (lf 16309199059) (lf 3350935)) (node (lf 50029859659787) (lf 3691405335) (lf 139103053766861) (lf 3277145)) (node (lf 18143888220177) (lf 103916399665309) (lf 136905372803241) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 123156980039726) (lf 2885902347) (lf 2885902347)) (lf 58827831877675) (lf 14027432139) (lf 2039929)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 16443416787) (lf 3522845)) (node (lf 120409073868947) (lf 66524816023605) (lf 1843297) (lf 3178857)) (node (lf 106113677893777) (lf 9298010295745849426076) (lf 1135039063399366860) (lf 827416))) (node (node (node (lf 95118293049483) (lf 131953610063926) (lf 95118293049483) (lf 95118293049483)) (lf 7315365933) (lf 1071971074416656526) (lf 16980598971)) (node (node (lf 15944596496403) (lf 136355683172466) (lf 15944596496403) (lf 15944596496403)) (lf 133603213615283) (lf 66526963769369) (lf 3408175)) (node (lf 121508719763613) (lf 1531963) (lf 827491) (lf 3277173)) (node (lf 1859747) (lf 614467) (lf 132506789224625) (lf 15369207836))) (node (node (node (lf 96216999387271) (lf 119859653066816) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899384334) (lf 132506252353743) (lf 139104664527037)) (node (lf 12282224791) (lf 7852171285) (lf 53332555817045) (lf 3408193)) (node (lf 87421577519247) (lf 1126002723126591642) (lf 15235342503) (lf 3506557)) (node (lf 30239724216359) (lf 1646791) (lf 134706483585203) (lf 15369224222))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fa472c4a50999 0x20da473c7990532 0x1e4a474c299054a 0x23a6474878d052e) (w 0x1bf4475c7830d81 0x1bf2477c17111db 0x23b41e548f18f06 0x22e426f87c491e7)) (q (w 0x4840b848f591b6 0x1c16353870491ef 0x1b241e686a50e05 0x1dbe3b8876e91f3) (w 0x1b7247dc12110d9 0x6742a448fd8f06 0x2406475872c91ff 0x1e0c378490382ea))) (q (q (w 0x1e22482c72d0de3 0x1b72483c80308e2 0xcd419646dd91e2 0x242611585a291e3) (w 0x13ca485c63910b9 0x94230490d894a 0x11dc23e83f8921f 0x244e21483f89223)) (q (w 0x1aca365c6a70d95 0x1d4a359c75b0e6a 0xa5c1e6491591fa 0x1b843ac86c6922f) (w 0x246e1c387e29233 0x5ca48ec0eb0659 0x90413e491f8242 0x6740cc87989243)))) (q (q (q (w 0x77417380129247 0x249e2408460924b 0x1b9a494c1bb0309 0xb5c36686e78ee6) (w 0x3fc0c3492b83ce 0x24be1c483c6925b 0x178a498c30d0c69 0x24ce34685e70892)) (q (w 0xa4e149858f0ba9 0x134a010c0210069 0x1604269458f8822 0x5ca49bc68f126b) (w 0xc0417449399232 0x99413486849277 0x24fe37886fc927b 0x9fa4a0c1bd0309))) (q (q (w 0x1b1c4a1c6a30dc2 0x16124a3c175128b 0x187c3064949841a 0xf2c47681749297) (w 0x253e4818546929b 0x25463bc877b0e5d 0x4a4a9c09510a5 0x2556418884d0112)) (q (w 0x1cca354c6a90eed 0x256638189578e6a 0xb041ee495b8a8e 0x1aa635486c092bb) (w 0x1bfa360c9010a8d 0xf2c4afc7790ef6 0x1c863c1872092c3 0x1a9437b49638e5a))))) (q (q (q (q (w 0x259e3bd86f292cb 0x259439249698d86 0x207640e801292cb 0x4a4b5c7210eed) (w 0x205c009496d9062 0x207e40f8012902f 0x49440ac8150025 0x1a7c389496f8246)) (q (w 0xfe24b8c6d507d6 0x14a4292897388f2 0x116a4bac5510aaa 0x14544b949778806) (w 0x14a429283f892e7 0x25ee120880092f3 0x197428f842709f1 0xad4106828692fb))) (q (q (w 0x260635186e092ff 0x51a4a1c9430e01 0xfe20a3c149001a 0x2084009414988e6) (w 0x1bba4c1c3f91043 0x15b434146ef8f06 0x1a9c3ae49858ad6 0x18e442949878bb2)) (q (w 0x204400949899146 0x262e35386e49023 0xcca4c6c2470515 0x1734347498f841a) (w 0x147e28f83f89323 0x1b223bcc77b0ef1 0x8ac0fd46a58d4a 0x4e404581828d93)))) (q (q (q (w 0x265615381fa9327 0xfaa4cbc0950515 0x15b434249998e12 0x20c40fd499b8ad6) (w 0x18e44034831919e 0x1a7c36a499d8fe2 0xbe4389869f83ce 0x2240c142f987d6)) (q (w 0x267e30f86548dab 0xde24cac2ad1329 0x26861cc83d704c6 0x19642b686230d91) (w 0x182a364c1d90caa 0x12c1bf49a38ada 0x269e47e872c934b 0x205a4d4c4a709a1))) (q (q (w 0x22441d49ab8116 0x77419949ad8116 0x2240c349af83b2 0x21f24d9c1391363) (w 0x2540c349ab9356 0x214431c888a936b 0x215c31c88bc936f 0x26ee15a83d69373)) (q (w 0x182a2a5c9510a95 0x197434749bd8c3e 0x27064a183ca937f 0x25e24e1c1370301) (w 0x1dec39149c58916 0x27262018460938f 0x11fc245889b12f1 0x21944e2885e9397)))))) (q (q (q (q (q (w 0x187c32849c590b6 0x273e15d83da939b 0x77419549d1875e 0x5d43fb49d383b2) (w 0x1b8637086a30d8e 0x118422d804d012d 0x275e181832a93ab 0x110428a814700a9)) (q (w 0x8344eb899493b3 0x10b4279499593a6 0x8342e6858893a7 0x276e106828e93af) (w 0x27761c483870fd1 0x277e3f2838710ed 0x4a4f0c8f902e9 0x26bc00949e3901a))) (q (q (w 0x206e40d8012935f 0x27962b3856d0c11 0x13424f3c24b0515 0x17ec17644a18942) (w 0xb641bc49e9860e 0x15b432949eb872e 0x1a8c3ab49ed8ad2 0x229a4f8c5d913df)) (q (w 0x27ce3ee88bf0a12 0x27d61f783f3092d 0xd9a3a3c7830e8d 0xd5a3c1c38d0482) (w 0xd621abc35b03e2 0xf321adc1ef03ea 0x250c1e649f7852a 0x11402580b093f3)))) (q (q (q (w 0x13ec220843093f7 0x257c1e449fd89ee 0x280618483be93ff 0x280e07e80f70025) (w 0xdea502c56b0b85 0xd92503c3010612 0x282e1e48a09927e 0x1b34506c7730d21)) (q (w 0x1792507c1e7000a 0x9041404a118522 0x9f436e83ca9427 0x1a4c34880048dbb) (w 0x1a4e3bc87548d23 0x1b7a50ac26304a1 0x28663798a178ef6 0x286e19b83390f91))) (q (q (w 0xd9a50ec93f0791 0x9044254a1f927e 0x11ec1fc4a2190f2 0x1a9e35386f89447) (w 0x1f6a37cc5af0ce5 0x1bc43bb4a25871a 0x28a60488184944f 0x1c02515c50f0cd9)) (q (w 0x147a351c7570d46 0x1d643a5451f8a36 0xc3c341474b8dea 0x9ac14547578d12) (w 0x8941454a2d84ca 0x16ac3a58366945f 0x28c63bd87488e97 0xd9a2eec5dd0b81))))) (q (q (q (q (w 0x1a8635083810de6 0x1d22379c91504f9 0x130c3444749942e 0x1c243b98718922b) (w 0x1c243b987148e33 0x60238ac3eb084a 0x144c4b94a17837a 0x28ce23f854e92e7)) (q (w 0x28d6048809513c5 0x28de42382950f3d 0x28da51cc279052e 0x16c43394a3791d2) (w 0x28f62c686509477 0x222a51fc2d30659 0xfec269433b8676 0x198425284fa9483))) (q (q (w 0x29162d885d69487 0x291e2e5840308c5 0xfe24bbc5cb12ed 0xe343eb4a498a2a) (w 0x29361fd845a9497 0x26ae43e80911355 0x2842527c1f505a1 0x7bc1ae4a118b5e)) (q (w 0x294e25e83f894a3 0x194432c830d0c65 0x29262898a4894ab 0xb3616781ef0599) (w 0x1942167c22d06a9 0x29662c68a578c26 0xcd452dc58d0cb1 0x297e118865894bb)))) (q (q (q (w 0xa3c12382d1045a 0x11e40a44a61851a 0x1bd44c0827c8293 0x173c04a846294c7) (w 0x171c23f845a94cb 0x1b964c386e494cf 0xf6a3d6c7ad0025 0x1c224c3c3dd0612)) (q (w 0x1c261f58005141a 0x24ec174830307b1 0x1a041878634941b 0x134425e855094d3) (w 0x7a60f4801294d7 0xf6c1ec822d06b1 0x29be24583f894db 0x29c6328856d14a9))) (q (q (w 0xcca539c0770305 0x111c2a84a7585c6 0x3444a04a778aaa 0xb8c1bf4a798306) (w 0xe641be4a7b8d1a 0x79a53fc68d14fb 0x9ac1ec497192e2 0x6ec0c14a8187ba)) (q (w 0xfcc29c4a8380ee 0x11c42a445378a6e 0x2a1639a875a8a73 0x1822543c4a509a1) (w 0x128c27b8a898986 0x194411a86549517 0x111c22780b4951b 0x2a464808544951f))))))) (q (q (q (q (q (q (w 0x42c27e8a9382e2 0x12943308a4309e6 0x13ec22084f6952b 0x35c1b58142952f) (w 0x198c17186109533 0x2a763bd86c29537 0x2a7e20b84110b11 0x10c2550c96906cd)) (q (w 0x2a8e27b84f300a2 0x18c2552c3930791 0x1252553c3070bfe 0xfbc2a785510382) (w 0x11342e14aa987e6 0x2aae26584c88b87 0x169a556c2c10bc5 0x105401a4aaf8b62))) (q (q (w 0x164c2f340238046 0x1c8e54e8722882b 0x2a7609084e911ee 0x170a242c48514dd) (w 0x29be2f385e104de 0x1522558c5bb07f1 0x4440b84ab39202 0x2ade331868e956b)) (q (w 0x2ae63c2818d0f4d 0xd255dc65b0d05 0x2af605d80b7003e 0x13a255fc40309a9) (w 0x28bc1474ac18a06 0x118401389d4945f 0x144024845e9587 0x139c4b18544958b)))) (q (q (q (w 0x1cce5428732958f 0x60a542c2e30c15 0x65c3d74ac98252 0x2ace55981709597) (w 0x68c3f781250fa1 0x165c2c24acd832e 0x137c2a24acf8412 0x2b4e1d883d895a3)) (q (w 0x1fba56ac6391065 0x137c3d74acb9596 0x1c4e38983ea95af 0xf2456cc95f0ce5) (w 0x5d256dc389035e 0x11942a34add80da 0x2b860c4818295bf 0x2b8e266802d09a1))) (q (q (w 0x150a572c38d06c9 0xf5a573c5d30e66 0xd3c32c4ae98582 0x1f440db87ee95d7) (w 0x2bbe224854e95db 0x2bce1fc8af1889a 0xcaa57ac22d0661 0x89c32c4af78696)) (q (w 0x161257cc59b0b0a 0x1c341f54afb8412 0x174c349866c8e1b 0x160c484858a95fb) (w 0x2bfe2c986509213 0x2aea580c34d0661 0x280c5654b038c3e 0x4841b4480d901a))))) (q (q (q (q (w 0x1c4638883ea9407 0x18d2565c5590c11 0x2c163048611060e 0xfaa583c1bd14ed) (w 0x1cd439247198e32 0x2c260a084fa8e4b 0xf5a55dc5251575 0x100c2664b0b846a)) (q (w 0x2c3e2c985e0961b 0x1952588c3370799 0x8a40104b13869a 0x8a60ee82ec8043) (w 0x18c2109c1d90425 0x15b431942ed8ada 0x15760ef855c8c63 0x932175c1dd05d5))) (q (q (w 0x76c128424d83b6 0x93e0ed824e84a3 0xba2317c56d0c5d 0x15b449842e983ba) (w 0x18d62b686348c67 0x168a2e0c56b0b81 0x15ac2df45a38ad2 0x24c60ee893a8b7f)) (q (w 0x28da49dc1dd13d1 0x22c51a49e98786 0x28560ed8a14946b 0x29a251bc56d154d) (w 0xf7c2124a698986 0x10962b0859087bf 0xb5a2c8c5650c39 0x158c2da42d783aa)))) (q (q (q (w 0x126e1f0849a8b6b 0x156a100c1d10401 0x15ac2ee41d783ae 0x17760ee8a0c8ab7) (w 0x24aa30ec6611515 0xf444ca492b83aa 0x28362938aa8932b 0x29824ecc52b13b1)) (q (w 0x1a6c0024a618112 0x1a7634e80048d37 0x1234ac6950009 0x1a6400246978d2e) (w 0x1a6636681e6800b 0x79a366c6cf03cd 0x1b4c0f346cf8da2 0x1b4638583ea83cf))) (q (q (w 0x18f21f5c70f07d5 0x1d9431e46d38ed2 0x1c3e3b5863c8e17 0x1aea31ec76d0c79) (w 0x1dc435c46bb8ef6 0x1ac63ac86b08d73 0x1ad235ec7350d79 0x1c1c35f46b58e0e)) (q (w 0x1b5e3b986d68d7f 0x1a52383c7750e71 0x1dd436646958eea 0x1b463ba86d08d9b) (w 0x1c3234bc7670d2d 0x1d443a7470d8ece 0x163a880048e6b 0xfaa367c7510d9d)))))) (q (q (q (q (q (w 0x1cac35543eb8ea2 0x1a6e395869a8d57 0x1aba388c72b0e21 0x1bec37646af8df6) (w 0x1a7637d869c8ddb 0x4a0ecc1d90025 0x77c00941ed83da 0x76e0ed801283bf)) (q (w 0x4a0eec1dd0025 0x1fb400941eb83d6 0x1cae41580128df7 0x4a39cc8270025) (w 0x20bc009474f8f9e 0x1d6641180128ea3 0x7ea009c78b0025 0x3c0fd400b8016))) (q (q (w 0x4600881fa801f 0x75e2af83e303ad 0x28da0fdc5670ab9 0x15b453443e3897e) (w 0x156e224855a8abb 0x7723b2c44f13b1 0x2b923b3c0db080e 0xc944984769822e)) (q (w 0x1db632d868e8ed7 0x1dc6007800b03b9 0x93a3b9c3870791 0x9941274775809e) (w 0x3643bdc37f06f6 0xd842d5478b801a 0xf2c35185d68f9f 0x208e25e8a888fdb)))) (q (q (q (w 0x209e30584bf0c21 0x20ec415c5cb0d1d 0x27662e2868e905f 0x118422d804d0865) (w 0x179c1378a04946f 0x2c3441d4a698bc2 0x2a2e39184ea9513 0x2a9e34382730b81)) (q (w 0x23a42eb4aa99576 0x13a255dc4650902 0x142408b867312d6 0x188457f4ae5871a) (w 0x2c5e1d683da962b 0xf2a58cc6a90ce5 0x2aec58dc3890d46 0x2c76240883711d2))) (q (q (w 0x20ec58fc49f1619 0x2b2a590c84307f2 0x27bc2eb4acb8932 0x2c9656c83ca9647) (w 0x14ac24381c10aa5 0x2ca6025824e964f 0x20ea595c6930cdd 0x2cbe20f8b2d92ee)) (q (w 0x3c008800b13c5 0x2cce24c860c9663 0x20ea59ac0090295 0x2cb259bcb2108e6) (w 0x2cb65908441088e 0x28fa59ccb37165d 0x20cc2f2836507aa 0x3ac07888470d4e))))) (q (q (q (q (w 0x2a742d785b10e4e 0x14241c68ae509d2 0x70c3f787d10242 0x5ca51fc189037a) (w 0x1e343f7800500de 0x126c59381b70e36 0x141c28480c90fa2 0xd9427484eb0486)) (q (w 0x624405883906ce 0x48408b8aec800b 0x23ac3788721000a 0xe241a283c90dfa) (w 0x2ce43d78a3f106e 0x2cb459b85530312 0x2c8442285eb1096 0x20d432d884d0d1a))) (q (q (w 0x29ba002c82f0cc6 0xb4c478406f8b26 0x16bc1488b248a0f 0x20e62c985e10bce) (w 0x1f4442385b115c9 0x2114421852b00de 0x2cdc597854f109a 0x196c3318835000a)) (q (w 0x16590882f0d1a 0x2432478c39d0d11 0x109c41d490d887e 0x145433084a509e6) (w 0x3e408089e2947f 0x1451f883c95cb 0x24342a740059642 0x1352486c5150cc2)))) (q (q (q (w 0x101c26a4a3f8952 0x2c8631b884a95db 0x1a3a592c0051092 0x1c141e74b278aea) (w 0x17cc27343cf8f02 0xf22596c6710ed2 0x2ce60b88b3791da 0x210c1fc84bd1511)) (q (w 0xe4c4b086709513 0x134a4b0c6150a12 0x9c0ec4b3b81d6 0x2476169891c967b) (w 0x61259fc04d13c5 0x1444f14b4180fa 0x2b8c27984f701a2 0x2d1624e8b4389a2))) (q (q (w 0xf741ec826b0595 0x2d263bc866e968f 0x2d2e15d839907b5 0x1a0a5a6c5b10ba5) (w 0x2d3e3148aa7954e 0x2d4620f810b09f1 0x19525a9c49909a1 0xc9c2684b558c26)) (q (w 0x2d6632c8b578b0a 0x14242c6861315f9 0xd343e886590caa 0x45c5964afd8386) (w 0x18ec4194b2d8a12 0x2c3257ecafd16b7 0x2d7e32a8b5d897e 0x1d7438283cd066a)))))))) (q (q (q (q (q (q (q (w 0x2bf441b88e91576 0x11940c488450b62 0x2d6a55dc8470902 0x1a8c2ec4afd869a) (w 0x20dc4748b61879a 0x194419a858d15fa 0x2aec42686290caa 0x20ec5198481108e)) (q (w 0x15440c480051092 0xfe4544854f08ca 0x19ba55dcb251086 0x259c3bc83650be2) (w 0x134407581710d86 0x20dc0888393093a 0x6ec0e287d10fde 0x211c24a8a0d0b62))) (q (q (w 0x6242a780051092 0xfe42a88665106a 0x19744268a891086 0x20bc55d883d108a) (w 0x2d8e19385848be3 0x20cc24e859316b1 0x2c9442485f10c76 0x7ec346884307f2)) (q (w 0x144178abb107a 0x184c59585d28be3 0x196432a838d0b1a 0x2c740e18afd0fa2) (w 0x17c451988470b62 0x19744228835109a 0x119455d883d0cca 0x20bc2a8854f0312)))) (q (q (q (w 0x2c9454480051092 0x44c28484e68be3 0x2a261a582ca905f 0x5ac0b380cd01d1) (w 0x2bf601484d49577 0x126a58ec8431661 0x7f42c247198e32 0x14bc29883f8964b)) (q (w 0x2d660d783c89663 0x12b25b2c5b10cd9 0x2d9e26984cd01aa 0xffc2e285950b05) (w 0x2dae16283da96d3 0x178a5b6c3ff0b05 0xcc25b7c5e5082e 0x1ca42884b718412))) (q (q (w 0x4c44f145118e1a 0x1ca627984f9094e 0xf725b9c3a9001d 0x2bb25bac1bf058a) (w 0x12945a14aed8202 0x1a7c3a24b438cc2 0x2dde1ff84cc8e8b 0x15125bcc66113b1)) (q (w 0x2df61e48b7b92b2 0x16125bfc2110665 0x29d25c0c58b0826 0xe941274b838422) (w 0x29ec55b4b8586fe 0x2e1e1ce837c94f7 0xbaa5c4c40709a5 0x2e2e1bf837d0606))))) (q (q (q (q (w 0xdf25c6c6c102e1 0x35c1964b8f825e 0xa841a1892e9723 0x1f3e3e784e89727) (w 0x2d9a3c5c0db0f15 0x2d9a5cac3ef0822 0x29a25cbc3ef07fe 0x2e661f685c50b2a)) (q (w 0x1f425cdc2e30655 0x14741fc4b9d8252 0x194a290c5210a3b 0xf2433883350c26) (w 0x1cdc39787050ef2 0x20e641c84650a8e 0x20e25cfc0fd1711 0x6b43c648398b26))) (q (q (w 0x60c40687af00ee 0x2e860c487ef0302 0xf5a200c40109a5 0x25443394ba3869a) (w 0x2546287838d0a8e 0x16142c1802f0425 0xcc41808228974b 0x3ec1088ba78666)) (q (w 0x1be2e2806e9753 0xfe25d5c3ff09a5 0x16642c14bad8b3a 0x2db62cc8b6c975f) (w 0x29525d8c1011711 0x164c57f8bb38986 0xfbc2ce8a54976b 0x2940828174976f)))) (q (q (q (w 0x2eee1c483c89773 0x129c5dec12d09ed 0x1ca6394842b13c6 0x84a5dfc3890795) (w 0x161c0158227064e 0x2c9c2694bc189a6 0x18ac1a48652964f 0xffc5e086589787)) (q (w 0x2f1e0158102978b 0x2f261f7841714a9 0x3e45e5c2e10665 0x19b452c85d2979b) (w 0x1cbc3bc873113de 0x2f3e1a4865494b3 0x19425e8c30f0c61 0x166c5754bd38c52))) (q (q (w 0xfbc1f985f097ab 0x10fc220854e97af 0x2c6e58d85d897b3 0x2f3a5edca590a8d) (w 0x27fc3384bcf8c46 0x2f76255861093ff 0x17a25efc5990ca1 0x20e22f4c5bb057a)) (q (w 0x25642a44be18712 0x2f96139868697c7 0x10925f3c7330a8d 0x1d7c3a0859107ce) (w 0x96c1f3c6cf0d9a 0x2fa607881708ebf 0x2fae226844309e5 0xfe25f6c9570a91)))))) (q (q (q (q (q (w 0x3a40b44bef888e 0x2fce171837a97e3 0x2fd631182df0c19 0xf5a5fbc5b90d09) (w 0x5bc2734bf98732 0x2e662428b9882df 0x2cb25fdc0070205 0x6cc0c14b2d871a)) (q (w 0x2e745d04bfd810a 0x2e760cb81a30fde 0x2ffe2e584030b05 0x2b34042880d0309) (w 0x6b43f78ba10f1a 0x162a3c6c189032e 0x1954193880d83f6 0x100c5b384d3097e))) (q (q (w 0x18ec41985cb161a 0x1e343d74acd9092 0x300631686549743 0x243e202890f09a5) (w 0x151a601c4bf07f1 0x18a41fc4c059742 0x20ec2718acc980f 0x1194036894e9813)) (q (w 0x1fbc22d8463173a 0x3ac07f842d0f5e 0x2ec425384d313c6 0x20cc2e58b0d0806) (w 0x253e424883b0c76 0x20fa5a7cb4f07f1 0x253e604883d129e 0x25dc4878b3f08c1)))) (q (q (q (w 0x34c1bd4b3f8806 0x302639985d6973b 0x134a605c52109f1 0x2c342018b3f01aa) (w 0xfbc1fd8b66967f 0x303e07c8abe981b 0x19c2608c5cb167d 0x2e842a24c138c2a)) (q (w 0xa6c150869e982b 0x21244a78b208543 0x163414885d4929f 0x1392590c65307ae) (w 0x1d7a565caaf1596 0xbf42e985d7043e 0x1d7e2328b3e843f 0x202c42085cb043e))) (q (q (w 0x19cc39889ef0bd6 0x16c439787790cda 0x6fc1ec421f908a 0x213410f883a9017) (w 0x21061a683d8843f 0x1d8638887610b21 0x87c2a28ba11075 0x87e423894f107e)) (q (w 0x305e41d865b1055 0x2cba10fc94f043e 0x1f3c573cae708ca 0x1de433686730c82) (w 0x1cb439787210e8e 0x211c41d8c150b62 0x198441a883d108a 0x2b9c56547cf8cc6))))) (q (q (q (q (w 0x1de433686130c82 0x1cb439787210e8e 0x211c4228c150b62 0x253c10f884d0f9e) (w 0x2a523e7c83b107e 0x1ebc21687ef0f1a 0x3ac41d8ae501fe 0x20f42528abf15aa)) (q (w 0x87c4a7883f0f9e 0x1db44a7421f9076 0x87e10f883b0b96 0x20ec2e5875f14b1) (w 0x30123afc8450b62 0x1d7c2e58b3f08ca 0x212c426883b108e 0xbf425b87608ebf))) (q (q (w 0x12a407c84d0896f 0x19cc25b866c8f1b 0x305c3af883e896f 0x20fc10f8ad7129e) (w 0x11d623a8a22843f 0x134223dc47b1499 0x8b42f3475f8952 0x20d62018a368f9f)) (q (w 0x118c511c0510305 0x2cfc24f8474949b 0x2a562e38843161a 0x20ea565c3fb146d) (w 0xc0c1744a95952a 0x2b5e0da83da95ab 0xdfa572c5971559 0x2a544a74ae785ce)))) (q (q (q (w 0x1104529421f843e 0x174c3998548929f 0x2ffc2c68c1108ca 0x118c3658adc952b) (w 0x174c27880eb0eba 0x16342a084cd09a6 0x20fc2018bff152a 0x16c4346883b043e)) (q (w 0x140c41e8845108e 0x2ffa2a0c83f043e 0x18dc42588458b26 0x135422b84f4908f) (w 0xf7e1ef85a688af 0x21340fd88470a81 0x2e222a0c83b1092 0x1ca41fc45a7804a))) (q (q (w 0x134c2c584170056 0x100c5ff8b45167e 0x13f442181fb0b96 0x140c41e850f0fa2) (w 0x20ec41f821f109a 0x129c22b45418a82 0x2d6a22bca3501ee 0x4a422b818701fe)) (q (w 0x143c3e885410fde 0x212441e883b09fa 0x20fc426821f0a06 0x115c27e8b4288af) (w 0x87c4268503107a 0x12ac5de4457907e 0x2b3442545418cc2 0x2c32394c8490c6e))))))) (q (q (q (q (q (q (w 0x1f4620184d301aa 0x1fbe06c80d1157d 0x118a394c7291075 0x109c4be89e30092) (w 0x1f4426983f90056 0x162c6088417168a 0x210c20181fb17fe 0x1ca432e821f09fa)) (q (w 0x87e41d85cb08ae 0x20f62e583fd175d 0x87a423c2250425 0x194a10fc4570eda) (w 0x170222bc59b069e 0x172c10f49e387e6 0x1ccc2ec421f9076 0x2a562388539146b))) (q (q (w 0x20ec41f8ba1043d 0x20fe0a48554843f 0x2b36421883b17ae 0x133256ec21f0382) (w 0xdea597c3fb0952 0x5242a74b3f924a 0x20ec10f8bd71687 0x3d40c04b459086)) (q (w 0x2b36566821e96b7 0x6dc1fd890f13a9 0x2d1429585f1159a 0x20ec10f8bd70292) (w 0x25da566cadd1086 0x153c566853b0882 0x20ec4218bd70292 0x25941b34acd843e)))) (q (q (q (w 0x116c27684cc92cb 0x20ec5eb814907f6 0x87c28a85f11086 0x210c5eb81490a9e) (w 0x13b610f8acd1076 0x13b22f8c6610d1d 0x1a3a276c83b0b96 0xb4c1954acd8cbe)) (q (w 0x13b43b6872895bb 0x1a3a394c83b0b96 0x145c2a74b458b8e 0x2f5c0a484ed0e52) (w 0x87e421883b043e 0x2952276c62b0ca9 0x9bc34247298cc2 0x2e8614883d69087))) (q (q (w 0x2ebe2388c090a71 0x61251aca350a91 0x11140354bbd810a 0x2f5e08b84e6888b) (w 0x762602c58d0bb1 0x134a604c02b01aa 0x12e417c4c11880a 0x54410e825d0872)) (q (w 0x6ac3d8425d82a6 0x12e61a2886285f3 0x2efa60ac04f03b5 0x1ec260bc50312b6) (w 0x6843d84c198346 0x30761c988649837 0x291260fc38d0ce5 0xd145be4c218d46))))) (q (q (q (q (w 0x47434e4c2389be 0xbec3384c258232 0x2efa17dc38f0792 0x1382613c389143e) (w 0x47c34d4c2981de 0x149c1fc4c2b8236 0x30be2a78c2d8a56 0x2042618c66313b1)) (q (w 0x30ce42d8011001e 0x14ac2948c1d0fa5 0x9c1418846983b 0x30d62548abe908f) (w 0xa32619c00b1865 0xadc1454c3780fe 0x30ee04684629873 0x28561468a15051d))) (q (q (w 0x49c61ec1b70305 0x310604a8460987f 0x310e09c81351021 0x2c5a619c85b1865) (w 0xb9c1bd4b178572 0x31161d483d885cf 0x2cc05b822f0045 0xeb41d48c328047)) (q (w 0x59c066816a845f 0x8dc20d8abc819b 0x24945ee4c478176 0xa42694bdd9022) (w 0xf72625c1851893 0xe5c6194c4d8372 0x35c1bc4c4f8732 0x45c3c14c5186fa)))) (q (q (q (w 0x3156089817298a7 0x28ea62bc1a70f99 0x289e1c68783144e 0x206202808108b9) (w 0x101632e851f09ed 0x152e238854b1475 0x175a5d9cbb30ca1 0x30242694c598b5e)) (q (w 0x940ee4c5b899a 0x19945844c5d81a6 0x317e372827e9613 0x1bce52282410de5) (w 0x772630ca1f0795 0x12f45f74c6381a6 0xba25f7c4fb09f2 0x31963088609060e))) (q (q (w 0x319e147804f1429 0x18424e1c0f71385 0xc1c3084c69894a 0x283a635c4a50c12) (w 0xba43084a0f84ae 0x1ee2635c4a518d6 0x30845df4c6d866e 0x8341984c21854a)) (q (w 0x76c0ec828e98df 0x31ce2e789c898e3 0x2072526c08b1499 0x84a63ac0fd01ee) (w 0x31de2c1858b0456 0xf2a63cca1906cd 0x1e6263dc387034a 0xa5c14a88b90906)))))) (q (q (q (q (q (w 0xdfc1cb82ea98fb 0xd8a63fc66506fa 0x1d242d54a199432 0x320607b81808e93) (w 0x162a641c0f70f59 0x4ec0c14c858806 0x32261ff83f8990f 0x31aa645c40318ed)) (q (w 0x113429a4c6b8cc2 0x1e42646c6870d0a 0x2cac2ea4c8f8532 0x196432a858d0c26) (w 0x32464f688cc9657 0x324e2b3856917fd 0x134a588c2971621 0x100c2c44c958806))) (q (q (w 0x326620984d2992f 0x1a5e34b86ad00b1 0x2f42356c38d0fc5 0xa42c546818d02) (w 0x163c5654bd1804e 0x2e141bd4acb87da 0xd8c0fe8adc970b 0x2b764c586a704f6)) (q (w 0x52264dc5930b09 0x1a2264ec5550a4e 0x9dc0074c9f8b7a 0x328e09281829943) (w 0x37e08a80df02a1 0x45632f861f1509 0x32963fb80710f29 0x22043fa819b0f25)))) (q (q (q (w 0x32a60938180994f 0x21a43fb81110fb1 0x200c08887e29957 0xa5c43e4cad90ea) (w 0x23c2658c5d5195f 0x2c39548f18cbe 0x2a659c8c9001e 0x1dc265ac2ad054e)) (q (w 0x94265bc2ad054e 0x205265cc28704ca 0x32ee438800f0016 0x32f609e866506fd) (w 0xa1a65fc5cd0515 0x3c00581db03b2 0xa1c0248b3c9983 0x4465d4b3d8516))) (q (q (w 0xddc33182ea9977 0x4466042eb86fa 0x13bc25e84ac9983 0x2c00786fa9987) (w 0x33163ff80110ffe 0x69428483cf1475 0x4440b4cc78726 0x3326441800b001e)) (q (w 0x2cf62e482ab1679 0x332e30588270c65 0x2812666c5c9050d 0x333e2f185e70892) (w 0x3346044808f03d9 0xa34123808f03b5 0x334e1558ccd0b92 0x335609a8139102d))))) (q (q (q (q (w 0xa1a66bc30906f1 0xbb266cc22d044e 0x17242e04915922a 0x1a1c342824f089a) (w 0xcca66dc68d127a 0x199427c4cdd81ae 0xc0466b4cdf89fa 0x245648a862e99af)) (q (w 0x1fa2670c471113d 0x1762671c5030a0a 0x12940a54be797ce 0x1f9c26f87a699cb) (w 0x22c426f87ba99cf 0x33ae24285e699d3 0xd521e7c3cf1825 0x1cf40eb4c1387aa))) (q (q (w 0x48c640473d8d3e 0x154c225816a99db 0x4d46404cef8a56 0x20c04480129903) (w 0xbc2694cf1811e 0x3f4047818699e7 0x33de07f89ae99eb 0x2a67cc20b0665)) (q (w 0x26ba67dc35106a6 0x33f607f807700fa 0x312609c8c49135d 0x134c67fc029030d) (w 0x340e04d81869a03 0x3f467f4d0598c6 0xfcc25684d099ff 0xb9e33182e69a0f)))) (q (q (q (w 0x338c3ed850f1165 0x342630a88d299c7 0x4e40c1804b06f9 0x154453b853a9a17) (w 0x343e18083769a1b 0x31760c18c5d06f5 0x3172688c61f0d09 0x1de437c4c5d9a16)) (q (w 0x344e0cf878e8df3 0xa3a68ac39707b1 0x17021bac68f06ea 0x113c0354d17889a) (w 0x2cca68cc16102ca 0xfbc29d4b338c26 0x338c4f94d1b87da 0x347668d855093e7))) (q (q (w 0x200268fc35307b9 0x345c3434d218b62 0x2eba691c6851a2f 0x40a692c4df035a) (w 0x1bea693c4d115c6 0x1612694c07f00f2 0xfe2695c66303f6 0xa32696c487091a)) (q (w 0xc2697c0250056 0x79a00bc40f002e 0x29412c80170d56 0xfcc24940178146) (w 0x28e027837a8063 0x966146804b04a1 0x8b411381ef19b2 0x33661ce83d68d57))))))))) (q (q (q (q (q (q (q (q (w 0x178a5ccc3ef1731 0x34ce2c98d318b8a 0x133269ac5c50bc9 0x1440a14d378ae2) (w 0x34e62e285e68287 0x153a69dc1af0f51 0x1b8413f4d3d890a 0x34fe18486528dc3)) (q (w 0x1a2a6a0c3530ca5 0x72269fc62b1a7e 0x123c1fc4d438906 0x179423f8d429a8b) (w 0x15442618d0c9a87 0x352625f81489a8f 0xb5a1d9c3b30d0d 0x1b6c375820103ca))) (q (q (w 0xd9c00d80c70d36 0x1bc413d827d06c6 0x9041e386fd11fa 0x9f401d8366818f) (w 0x1bf401dc8fd0de2 0x31e12083c7018e 0x16a201dc2410075 0x140c3fc41e58482)) (q (w 0x1f340d187a89a97 0x353e2cd85849a9b 0xfe26a8c4a90c21 0x171c2f34d538b32) (w 0xeec0fa83bc9aab 0xef61a68bf88777 0x355e59883b50d15 0xcaa4dec65b1379)))) (q (q (q (w 0xbc62d4d59869a 0x105c2d14d5b800e 0x357e1a686589abb 0x2d6a6b0c34b07b9) (w 0x8a266ec0f519ba 0x358e18385ff01b6 0x153c1f783f30929 0x29565d98a551acb)) (q (w 0x359e09b813b03b1 0xcb26b4c3070655 0x17344ed4d6b9ac6 0x35b607c86fa93b7) (w 0xa1a6b7c00f03b1 0x34c1144d718096 0x33126b9c3310656 0x31ca6bac3ad0752))) (q (q (w 0x35c41464c73811a 0xb0415d8cc49ae3 0x11fc2488ca49aef 0xd4c1a88cc49af3) (w 0x35cc1b6832a9af7 0x8c4115828c9afb 0x360607b8c709aff 0x24b409c8135135d)) (q (w 0x167c6674d8381fe 0x2fa60c58be89b0b 0x361e26684130cb1 0x279a688c65b1a21) (w 0x92c6314d898112 0x8026c5c37b06fa 0x1d0436b86d10006 0x158410d84250e7e))))) (q (q (q (q (w 0x1e240d887fa8007 0xaec61947419246 0xafc61949238582 0x34b41654d8d8572) (w 0x184c1884d8f890a 0xd9433880dd05a6 0x1aec4b3877902a2 0x9bc2ad4d91871a)) (q (w 0x1a0626186808ab7 0x1112661c0d91985 0x15ac2e14445808e 0x2c3e2e28b0e8b87) (w 0x2b923a0c741194d 0x19846344ae58b8a 0x17a624485e898d3 0x1dc2573c66315cd))) (q (q (w 0x1a3469547718022 0x32162e58c84994f 0x2eda67cc10119f1 0x27945824bb787e2) (w 0xf861f08718960b 0x1d8238cc0091751 0x172c64547618aca 0x322e0fb8d569753)) (q (w 0x2f72695c1ef1b09 0x17243474bdd8cc6 0x2aa632d8aa89aaf 0x20e26c2cabf13f9) (w 0x1c04f48398b8a 0x171c23d409d813a 0x11ee32f8b86813f 0x1ca241ac5cb1069)))) (q (q (q (w 0x6bc61147298cba 0x308e1528cc6970f 0x32ea663c2690b81 0x18d4305487190e2) (w 0x9457e4827904e 0x32ee1058ba695fb 0x34626c9c39313fd 0x341d480e30246)) (q (w 0x25c612f897081c7 0x151259ac0071669 0xeac1eb4d1992ae 0xd1c1eb4d95868e) (w 0xd2c1a38cc09b2f 0xd2c1a38b1c9b33 0x15a42b585e29b37 0x367e01283309b3b))) (q (q (w 0x2d6a6d0c0ab0391 0xb941994da38246 0x1f5a6d3c0f51b4b 0x2e042d14da98346) (w 0x2e445ad4dab8b0a 0x2246514b9181ea 0x36be6b3892c9b5b 0xfcc25e84950a9d)) (q (w 0x6d45694db187de 0x1d163a2842495a7 0x31126d9c57d0c15 0xc3c3294db5836a) (w 0x24a604189289b6f 0x36e6049808d0df5 0xcb26ddc1ad0f51 0xcaa6dec653060e)))))) (q (q (q (q (q (w 0x446384dbf841a 0xab465a800f1b83 0x443a84cb5854e 0x23346e1c00b001e) (w 0x371e2d88bae9b8b 0x2626e4c4bf09a1 0x372e1468d71004a 0x25ae417896b0ce1)) (q (w 0xdea20dc41b0069 0xe5c0fa89eb0eea 0x3736331837893d7 0x2e6a6e7c2e31995) (w 0x24545fb4dd18412 0x18544674bf78b72 0x32ca467c8cd1192 0x443a8896d0c2a))) (q (q (w 0x233e467800b001e 0x1a62df806904ed 0x32d2359c6b30149 0x77a6e9c2b30132) (w 0x159c005800f0022 0x375e16c87709bab 0x3c6ecc01103b1 0x37761538bf89bb7)) (q (w 0x22c26efc4bf0c61 0x1a3a6f0c7e70a12 0x173c3474de38cca 0x379e2528ae29bcb) (w 0x436087810d0d39 0x43e51d86931489 0x375a349c5c91871 0x30e61bf837d0746)))) (q (q (q (w 0x37a61cf82d906ed 0x37ae15c82bf1bad 0xdda6e6c2e31b99 0x37be1cd8ded8256) (w 0xb8c5cd802b0659 0x81c6eb832c9be3 0xa843894df38056 0x37d60df82ca8543)) (q (w 0x1bea6fbc65f0d09 0x24546fb4df98092 0xf8c6618686922b 0x37f602182769bf7) (w 0x37da6b6ccf91ad9 0xbb268bc65f1a2e 0x345c32f891513c6 0x367e0138d9e93c7))) (q (q (w 0x18c26ffc4170cb1 0x37e2700c2e305b2 0x9bc48a4df9804a 0xa643c44e0393c6) (w 0x381e07c832c9c0b 0xcb419882091bad 0xe5c1048cc49c13 0x2ccc3384e0b8732)) (q (w 0x382c1954b3389ce 0xe641cb8cc50696 0x18dc5ea88069c17 0xe641cb8cc5100a) (w 0x18dc4034e0d85c6 0x382e7068e0a9c1f 0xd4c706c59b0cb1 0xe5c662899d1c23))))) (q (q (q (q (w 0x31ba705ce0b0732 0xd446ea4e1381fe 0x37526a0c6531a82 0x93a70ac349069e) (w 0x38661348e178b9a 0x386e32f83a106f5 0x387602780531485 0x320a70fc3550ca9)) (q (w 0x443d64c8381fa 0x1f0400587c1001e 0x3c00587589c43 0x3142460c8c10022) (w 0x2c0ed4e23848a 0x37544134e258022 0x206a713c34d0696 0x226c008800f0016))) (q (q (w 0x38ae08887da9c53 0x2514716c173123e 0x38c62c986529c5f 0x1d2612087491241) (w 0xde2491c32b1245 0x18ec4914e338cbe 0x3c0058cb303b2 0x187c31587710022)) (q (w 0xaec5748e310ada 0x18ec659492387ae 0x446ea8771137a 0xeac1d7863f1922) (w 0xcac6194ae99246 0x4400581d915d2 0x18fc648800f0ee2 0x2ba649183ab075e)))) (q (q (q (w 0xd9412081110fc1 0x38b4361896706c6 0x194c33f8ae49c6b 0x19fe57489230b3e) (w 0x1d2a491c61f0ca5 0x484715474b8482 0xd3431d8c3295cb 0x3c008800b0e56)) (q (w 0x37542b58771137a 0x19fc1a983510b72 0x38de2e28ba495d3 0x37da71cc39d1c65) (w 0x164c71b4e3b873a 0x37541a682791c7b 0x38fe33f835106a6 0xad42e48d9d1981))) (q (q (w 0xd4c1a88e3f163a 0x294c5714b1d8cfe 0x38fe2e4821e94a7 0x1a1432782bb1a61) (w 0x2ba458e83af0cfe 0x213c120885c8cff 0x1a342c985e29a63 0x2ba458e82bb0cfe)) (q (w 0x1cac31b87508cff 0xc3400780110016 0x178c34582bb0ada 0x196c346867f155a) (w 0x370c1a38e3695d3 0x7ec71b4b1d83f6 0x4431b8cb29b87 0x2c746e183471c83))))))) (q (q (q (q (q (q (w 0x207c282881c963b 0x3c008800b0e9e 0x44005881e9c87 0x68c3c24e45801e) (w 0x10c03541a7834e 0x2c72035c16b02ca 0x5962b5822d056a 0x7ec58e82270b09)) (q (w 0x237c31d8862963b 0x18dc31c88609c8f 0x18dc3e34e479c8e 0x22ec31b88bc9c93) (w 0x2c746cc8e469c97 0x1f3258ec56b0d1a 0x22c26ccc1170242 0x1f52726c8af0c6e))) (q (q (w 0x59458e4e4f8226 0x196c33f8ae90b72 0x2ba633c85e282cb 0x1e6258ec68d07a2) (w 0x247a728c193032e 0x1e8a729c27d1232 0x394c038879b1c82 0x35dc4e58e511c9a)) (q (w 0xa4432d865d0cfe 0x23041208e21058a 0x1e6e15d865f10e2 0x2d8e0368b630309) (w 0x9f2720c8b51c89 0x137c5b18543134e 0x39022a1c46509fa 0x1e6c6e285431396)))) (q (q (q (w 0x23044388e210482 0x197c33f83471b36 0xa44556865b03f6 0x178c15d82b507aa) (w 0x2c740b286770bc2 0x178c15a8ba50d1a 0x2c740b28677155a 0x59632d81fb0d1a)) (q (w 0x5943468ae907ad 0x1e6e31b88ba8a87 0x32ca4d3c3ab07b1 0x298c1b349cb8022) (w 0x298e1208d991af2 0xad4160865b1b85 0x18dc43c4aad8a86 0x315258ec87715d3))) (q (q (w 0x1fcc3ea8071128a 0xf640c481bd0386 0x25163c888710756 0x1a941b4891f12f5) (w 0x9fc36f86e312ce 0x25ec2018ca492f7 0x160c0c481c31b32 0x7ec2c281fd128a)) (q (w 0xad410f868d0cb6 0xa4416082c50576 0x25ee32f81650a86 0x19e44608a630bc1) (w 0x19e61c083b10756 0x7f44a2897b07b2 0x1a3432d81fb0b0a 0xb1415d82b5043e))))) (q (q (q (q (w 0x5942a182910582 0x19ec2a8497b8cbe 0x19ee0b281bd07b2 0xaec148868d0cf1) (w 0x150c16082b5043e 0x11fc6bc86e08cf3 0x178433b854e8dc3 0x19e41ec81890dc2)) (q (w 0x25ec169832d01d6 0x16140fe89450cf6 0xa4432d81fb0d1a 0xad410f82bb058a) (w 0x197c0b285430582 0xec471583668cef 0x70c71646798702 0x1a9433c83d90312))) (q (q (w 0x248436f86e312ce 0x90433d87f900e2 0x19dc455886b0f2e 0x59432e865f043e) (w 0x150c15a82c50522 0x19e60388e528cef 0x19fc55686771c95 0x2c9413d46778cb6)) (q (w 0x90437a89810cf7 0xb4c07f832c8dc3 0x1b8612086e106d2 0x45c3f386370fc9) (w 0x2352370ce370dc2 0x1b8437ac8d30c6e 0x196c0fd868d0cfe 0xad410f82c10522)))) (q (q (q (w 0x2c740b28ad30a86 0x393432f865b0cfe 0x59632d865d0cfe 0x904370c19b0cf1) (w 0x234c3d08805128b 0x1e8c4a2880692f7 0xa444bd863711aa 0x5947268b1d058a)) (q (w 0x150c15a8677043e 0x19fc32f865d0cb6 0x150e2e2858482cb 0x239233bc4831aa9) (w 0x6e41ed4a638822 0x2c760128180955b 0x1ef25b1c2970795 0x6541e44cb3832a))) (q (q (w 0x86c2124d55866e 0xa5403889e08437 0x164437687629b37 0x19422c8c2f505ae) (w 0x3282376c56d0ad2 0x221a3b1c04b0082 0x351a474ca3911d2 0x24ba33ac5510cea)) (q (w 0x8b41644ad995b2 0x32862d881e48593 0x37326a3c2b307b5 0x25aa6e1c3990492) (w 0x18324b5c3930a12 0xae41ed4e2b85c6 0x29460fa8a509c6f 0x31a4b2c96509d1)))))) (q (q (q (q (q (w 0x18dc31c8383067e 0xcfe0388172818f 0x6f40c14e458242 0x395e12086789cab) (w 0x60272cc50b0e21 0x143472c4c5d98ba 0x286650c827a9cb3 0x1cf272dc5eb1ae5)) (q (w 0xfe230ac6150c36 0x6c100461b8c3a 0x152200dc27b04fa 0x174e23585d3081a) (w 0x1c5230ec12717f9 0x174c281850d0a16 0x1de44f789571476 0xf2c37f87010e06))) (q (q (w 0x1b5c00d47158b62 0x1e44f346d78d32 0x94652882508e7b 0x1bfa4f3c5030a8d) (w 0x4945394b499692 0x2ff62168c0894e7 0x346272ec6430ce1 0x19c44ff877f0c96)) (q (w 0x19143218b7c8eff 0x35c412846438efe 0x2d442d64251850e 0x1dfe378874706ce) (w 0xe6c09381b518b9 0x47608e869096a3 0xf2a102c2051a9d 0x1552508c6731422)))) (q (q (q (w 0x16942744b7d8902 0x2c542424d198ce6 0x1de44e38b329a9f 0x188c1a886549667) (w 0x39860158a149cbf 0x36d24f3c47113cd 0x34b42aa4e6386a2 0x6420487089ccb)) (q (w 0x10e401b84bb017e 0x5c42a285470ce2 0x1ddc0a9815102e6 0x1bc435e86a512ae) (w 0x44428783650dee 0x140c5c64037871a 0x9b40b040bf8242 0xa8623382a08873))) (q (q (w 0x1a1a25dc50517ad 0xd9235ec65b0c3e 0x265a384c3c9062a 0x166c49149978b9e) (w 0x9ec18e83629ccf 0x39a62d781e4863b 0xc7647e86f10639 0x24bc18a83171431)) (q (w 0xc5e1c4831d0dfa 0x47218ec2c50ced 0xd441ec41198232 0x19de2818670823b) (w 0xba2497c29104fd 0x102c2124a1981b6 0x96c12f85d70baa 0x39ae4bc8550884b))))) (q (q (q (q (w 0x9f2736c1fb0b0d 0x34641b34e6f9232 0x1bc439087791ce3 0x1b4e1f586d29ce7) (w 0x1386368871d09c1 0x16c401d87150b55 0xf2c37e87470482 0x2eb201dc389052e)) (q (w 0x16ae2f285e70b76 0x16ac244c4891a89 0x18f6612863c8b77 0x318a368c24106c5) (w 0x31bc1958d711a5e 0x24741b24715841a 0x1bf447586f111ee 0x2bea38ec1210796))) (q (q (w 0x123c2f3491d846a 0x19242ea448f8b2a 0xc0c184832a95f7 0x309632085d4975b) (w 0x35ca6a2c5091665 0x18ac6b94e758406 0x19ee120867a9cef 0x39e629384850aa9)) (q (w 0x31e61208c791241 0x39ee2818a911c89 0x10f401c82610d2d 0xd9c33980ed01de) (w 0x1a9c3bc8ab502a6 0x1cdc39786cb0d7e 0x22c201cc111071a 0x1522130c8e30a06)))) (q (q (q (w 0x92c5c746979206 0xdfc13283c0971f 0x11c446e4e7d86f6 0x3a06038894c9cff) (w 0x34ca741c3930fb1 0xa3a742c27304d6 0xa547404e878126 0x3a262c9885e9d03)) (q (w 0x2a4a670cce10f29 0x1d46154a938226 0x3a362618e009d17 0x3a3e2a285031129) (w 0xa2a748c22d0519 0x1ec2749c2450552 0x1ed225cca1b0972 0x196219dca1b0676))) (q (q (w 0x3c7124a1b8b26 0x15b42b58df69c4b 0x4400781449bef 0x3cc34a86b69d2b) (w 0x1a562828a9281e7 0x1b1a35bc8c91395 0x76419549cb9646 0x1e9428187969527)) (q (w 0x3a5e22384929647 0x23726a5cd4b1011 0x22b274cc7e30726 0x245a74dc7e30226) (w 0x45c3ec495992b2 0x8246b94e9d912a 0x7f419a83309d3f 0x1f9a750c27f079a)))))))) (q (q (q (q (q (q (q (w 0x1a62751c7d30c72 0x1752110c6910442 0x301432c4ea593de 0x1c00481449d4f) (w 0x3c6eb8e1a9d53 0x50409f881a9c37 0x3ab628787e49d57 0x3abe3f3839311c5)) (q (w 0x395a758c6290ca9 0x4b440d4eb3852a 0x774549412d8262 0x288651088d48263) (w 0x1c22549c6371141 0x1b0c47589670dfa 0x3ad616f837a8e13 0x3ade1d1839f1989))) (q (q (w 0x3ae644e85b1113d 0x228a75dc7531809 0x1d3a19cc8530672 0x3af6007800b0022) (w 0x3c00580110e71 0x235c28188aa9d7f 0x38c63118e309d83 0x1f5a329c6230ca5)) (q (w 0x9045014ec38322 0x3b162db8b0e9407 0x13aa763c2730bc5 0x3892211c11f0846) (w 0x18ec3954ec984c6 0x30cc005800f0022 0x2fde1d78bf69d97 0x1e52766c11102e5)))) (q (q (q (w 0x3752767c7f71c8a 0xeac6ea4ed18576 0x1b0462a4ed3875e 0x18e442a46c18a0a) (w 0x166c7694ed59162 0x6440cd87869daf 0xebc1d58dc49db3 0x7d41d58d229db7)) (q (w 0x381670288029dbb 0x238c3f38c531161 0x1e0a76fc87911aa 0x1f9c4038ee18222) (w 0x2252771c87911c6 0x248444e4ee598aa 0x2342774c8691dcf 0x1e7a775c8750482))) (q (q (w 0x1e443ce87a50de6 0x219431c88e29ddb 0x7c40fa82ca9ddf 0x3b6462b87889de3) (w 0x18dc4bd887698af 0x323e647887492f7 0x3b6644f82990f29 0x1792779c1911569)) (q (w 0x3b943ea46f98df2 0x18e443c4ee59c5a 0x6343ee4ef5909e 0x1e4408887869def) (w 0x1f6277cccad0532 0x223c44c88a5006e 0x3bf672b87a29df7 0x336277fc3991c6d))))) (q (q (q (q (w 0x35d41ec4f018582 0x39ee0cd8e7a9e07 0x1642782c2bb07ad 0x2cb433880c10966) (w 0x1de40a88769105e 0x1b0c35d8967138e 0xe34038818d18aa 0x6740cb87b48183)) (q (w 0x16460ce8d3a8967 0x20be42f863911b5 0xae415f83471b89 0x2072596c3db07b2) (w 0x2076008800f0016 0x34ee45886950fcd 0x3c1e0cb81910f4d 0xb140e44d4d9a9a))) (q (q (w 0x3afa784c3d907ae 0x137c45148c5918a 0x18dc4024ebf8f72 0x2076454881c9e17) (w 0x3712454c4df10f1 0x3afc2a24f0d89be 0x1b2c35a8bb89e1f 0x3c461a484ec9773)) (q (w 0x38e2789c2b91559 0x37dc6eb8e399c4a 0x1e9c0d687869e2b 0xebc78941a7834e) (w 0x1f2c26f88e29e27 0x22a645487b29e2f 0x229278cc50f0fcd 0x229278dc7d90a1e)))) (q (q (q (w 0x3c7e2a28f1d8a06 0x3c5a790c5931abd 0x238a791cf0f0a06 0x3c8c78f4f199e32) (w 0x2a4e54988a29e3f 0x1ada791cf0b100d 0x6fc68f4f258c6e 0x6fc1ee4f27857e)) (q (w 0x36ea795c2bf1e53 0x65c3c24dbb8336 0x2572796cdbb0f12 0x152c46a495d8696) (w 0x9fa2a5c7a311b6 0x3ae44524f2f8532 0x1ee40d187d89e63 0x229475c86729e67))) (q (q (w 0x59c26280e89e6b 0x2a4447b416182c2 0x32443b84a918a06 0x3ce62e585f09e6f) (w 0x207279dc1bf1501 0x225279ec3ad0752 0x1a5a548c8691522 0x371a34bcca519c2)) (q (w 0x2c8c76088ad0532 0x202a334c6690a06 0x1dc44de480b8762 0x3a7e0f88e9e9b8f) (w 0x38925fbc1f517ed 0x2fdc6eb8e3313d6 0xe746fb865f0cfe 0x5c44808f0e97ef)))))) (q (q (q (q (q (w 0x2406279810b09fa 0x2392760c57d0c21 0x135279fcd5f0aea 0x3d0e1988f418b02) (w 0x13ea760cec10655 0x15ec30d49019202 0x10ac02888e507fe 0x3cfc7608c631202)) (q (w 0x2bb44f28f4301d6 0x186e33085f1094a 0x186a79fccab02e1 0x15ec4724f45832e) (w 0x3d263308ccb1e8f 0x3d247a5c32509a1 0x3d361a685f1094a 0x18cc1f984c31545))) (q (q (w 0x3d167a68f449e9f 0x1c423882990de5 0xf5c15f81c89e9b 0x7bc0f883bf07b2) (w 0x3d1679c8f449ea3 0x3d4e43488f71129 0x5a27aac7370d96 0x7241d683d704da)) (q (w 0x40467983309eaf 0x27cc7aa8f0e9eb3 0x5bc44a4f558a7e 0x1cb436587211dca) (w 0x27cc7aa8f0f0e6e 0x3c7c674416f8a7e 0x5cc475872d0a92 0x42c0df8ca519c2)))) (q (q (q (w 0x357a772c16902d6 0x3d766ac8f5b8aee 0x3d747afcd631625 0x15d42664f618d1e) (w 0x3d847b2cd5f1ec7 0x107c54e4f618d1e 0x22cc6748e8e9ecf 0x2b4476f4f1f9e3e)) (q (w 0x1b0c47589670e5a 0x5ba568c53f13e6 0x37d41ec416f832e 0x182c0fa830f1b2e) (w 0x1714195857d104e 0x48426f8ac69beb 0x21c479b8ac78a06 0x3cde0cb881d1062))) (q (q (w 0x14cc0ab844100a9 0xf5c772809d04c6 0x2a041d6805f037e 0x3a47ac81dd1e6e) (w 0x12a429f8df505ba 0x3d8424c816f093e 0x17147a28279032e 0xae45474df58d1e)) (q (w 0x3afc0ba869700da 0xfb439b80350d96 0x3b9427e85331e1e 0x3ac08081eb00be) (w 0x389c2be83ad0666 0x3a42e2853f1996 0x2b1c6e24f37868e 0x65c40e883110e2))))) (q (q (q (q (w 0xeb41ea8438958f 0x8e476c827c8873 0x3b94299844d04ee 0x262c65283ad0a7e) (w 0x161a7accf1f0e6e 0xfe43b38f699932 0x19e0fb806700be 0x3d640b9810b0871)) (q (w 0x3c3c39b86cb194a 0x10e61d68ee509fa 0x10e415c81bf1579 0x3b94299844707da) (w 0xc9456383ad00ce 0x3a479b86070646 0x14fc2e28df5068e 0x5bc24f84a90d1e))) (q (q (w 0x3d140cb8f610932 0x1cdc5dc8eec80cf 0x338478f86970522 0xeb40df83d7194a) (w 0xb743b88f551502 0x3d847a18ec101d6 0x19c4f28f45032e 0x389a21cc68f0b8a)) (q (w 0x13323b3c3470ee2 0x10e47a58ccb0af6 0x19e0338f610d1e 0x10e665289031e3d) (w 0x240e4528ebf1521 0x2a461968a8181d6 0x2ee66528ed904fd 0x2c4a6fac57f09a9)))) (q (q (q (w 0xeb45d04f378bf2 0x2d1c65281c9128e 0x15e46af4ba184f2 0x3cde79b8d59099a) (w 0x3cde79b85fb1625 0x2a02548c1971521 0x17c7724a81832e 0x2a042684ee5875a)) (q (w 0x3d1479b8a910c0a 0x132c2c54a8180ce 0x15e44994a91864e 0x2da415d83f909a6) (w 0x6fc05d493383ee 0x844c58bb90572 0x111c78783ed0e6e 0x24cc77284fd0a66))) (q (q (w 0x7f410881d900be 0x2b1c0748a910666 0x12a424f860102de 0x65c7a2853f0932) (w 0xd341a380670d1a 0x65c48140219502 0x3ac01084d082df 0x3d14540834d02de)) (q (w 0x3b9630284d08043 0xd340b780eb0042 0x860338f451502 0x384421c8f2b1ea9) (w 0xd2c104833101d6 0xafc7948f5080cf 0x65c033802082df 0x13741f040219e8a))))))) (q (q (q (q (q (q (w 0x139c2a280c909b2 0x259c4e3872d1406 0x2fc36188eb086e 0x140c0cb88f7153a) (w 0x19a473f40678242 0x10e62a485451646 0x1e8a334cf371055 0x137c47a88d51e9a)) (q (w 0x339a540c8a91e2e 0x8254ec8a91de6 0x3941884b239056 0x177c5ff85f708ea) (w 0x2ffa072c3a907ae 0x39fe15d85df1baa 0x3cf441880bf10e1 0x39473f83d7075a))) (q (q (w 0x3d9c3c84e7f88ca 0x1b403884630f2e 0x14fc4f98ad102ea 0x18045864ef3832e) (w 0x39fc6ae8bff1e53 0x100c5618c931de6 0x3d140cb82790656 0x39fe591868d0042)) (q (w 0x3bce19486031909 0x843348b231cfe 0x110c2f24e7f81d6 0x120c162883512ee) (w 0x35be1d48d6e9e57 0x3d2e79d81bf07b2 0x21cc45580bf11ad 0x16b4120887a9eab)))) (q (q (q (w 0x24242ac8f55155e 0x107c232847d0e8e 0x151423184610e5a 0x5c454e806d1d36) (w 0x3d2c4f98ad102ea 0xcac2018c931e56 0x40407581970a7e 0x1a3473f8ef301f2)) (q (w 0x3d1401086691646 0x2a766ae89d48cd3 0x33a447a89e70f45 0x23d629f8f1709be) (w 0x2b464158605157d 0x843348b23865a 0x39fe08581688cd3 0xc9c4158f291909))) (q (q (w 0x11d2779c0210cd2 0x126424f8ac703ee 0x3ca62238532958f 0xcca58bc1bf162d) (w 0x100c7958ac71586 0x9e42e38abf15a2 0xd1c1a68ef30042 0x2422563cf450cd2)) (q (w 0x324c5658ad18c02 0x172c4158abf0806 0x10e647a84389597 0x3d147798ac71595) (w 0x19a6334834d0042 0x15247ac20915ed 0x115422c815d02aa 0x1a3c5d18d1f03d2))))) (q (q (q (q (w 0x357c26685fb0462 0x93447a8f5f1626 0x3e4080827903de 0x5762cb8cce82ab) (w 0x11560f782c10b8e 0x1c43cb81210f21 0x1b2c22cc17502e2 0x55422a84390e6e)) (q (w 0x847a2819701d6 0x19a41a5816f1ea2 0x19a41a58b710a7e 0x5561a38e268043) (w 0x10e655b82e31eb9 0x34422ac10103bd 0x37541cc8dc306f6 0x198c4f58439104e))) (q (q (w 0x15f46e7443985c6 0x198c1968a75069a 0x2adc21c85fb85c6 0x115607c84548873) (w 0x8417188f50871 0xea46cb402184f2 0x7d45a382cb0392 0x2b1e7ad868e8cd3)) (q (w 0x2e840074b719ab2 0x1f62713c2790cd2 0x3c6c6558ef3944e 0x227443488a5113e) (w 0x3c8440d8e271e96 0xd344f6853f1c0e 0x3ac6ac802b03fa 0x27d43188b129c4f)))) (q (q (q (w 0xac1a689d50cd2 0x143c0888a269e8b 0x1ce43ac874f1ea3 0x291a7aac81512da) (w 0x3d2c7aa842d00f6 0x381c79084031e8a 0x2dc434686671c4e 0x14fc13c8d590056)) (q (w 0xd344f68021032e 0x8a41838b1296e3 0x2dc60108b7101a6 0x2c5c713cf251b89) (w 0x7241d68b729eab 0xa446ce83d707ba 0x23525b9cca5128e 0x3ab44704ee39dc6))) (q (q (w 0x137c31b85451d5b 0x23ac4b3872d1dc6 0x2dcc5ba8f3f0d86 0x65c29f80f91036) (w 0x35ba5b9c02101d6 0xf5c1ee8d43075a 0x324c4ea85df0bb6 0x9e407c840317fe)) (q (w 0x1714015802103f6 0x2814213845a8bb7 0x17941eb857904e6 0x176c24182c5063a) (w 0x27642e2866716e6 0xac0fe8b710042 0x1a5c5d08f0c863b 0x65c29f82790cd2)))))) (q (q (q (q (q (w 0x1cb478d8f0e884f 0x2322502cf3f11d6 0x28125b9cc910c6e 0x3e42138b731e96) (w 0x845b880eb032e 0x2ffa213c02b03fa 0x172c13c8403153a 0x35742788976953b)) (q (w 0x199c2018bff099a 0xcac18e84271056 0xc7601081fb16e2 0x11945558ab10bc9) (w 0x389c2a480dd0576 0x37631780eb0212 0x2da42b4858b1d7e 0x3c3c27e85430b8a))) (q (q (w 0x1b1447586b90e5a 0x3ac0cb8ca502ea 0xcd401081fb16e2 0x42618e8327068e) (w 0x1e8a213c1fb1909 0x2aae3d0862f8c6e 0xc9c01084270211 0x13f406e4109863a)) (q (w 0x23ac35c872d0a8a 0x389c58b8f3f0d8a 0x3b8a06ec0eb032e 0x3afc06e46b992d2) (w 0x17145c0858b0ad2 0x42464281fb0a86 0xcd401081fb16e2 0x37618e8327068e)))) (q (q (q (w 0x1a5a084c53f1501 0x65c0808109153a 0x28124b4c1fb01d6 0x25a464281971eaa) (w 0xc741a3832701ba 0x2dc4075802103f6 0x1b1c4c08ee881bb 0x65c6528175063b)) (q (w 0xa44162842701d6 0x8a41948bad1b2e 0x28124b4c02101a6 0x19a40df8c85032e) (w 0x2eb41ec81fb12d2 0x34c19283290452 0x9e40758b7101ba 0x134a06ec0210a7e))) (q (q (w 0x28166af89698af2 0x2252540c34d0662 0x1b2c54ec8691d9e 0x65c558cf1f0e6e) (w 0x7b403083f896e3 0x12740fc821116d2 0x13f40b4844509ea 0x255c0b98f0f0216)) (q (w 0xa4413f86e30d4a 0xb6c1828d971e12 0xcb429f81f50606 0x32940fd833103fa) (w 0xc144d48228860b 0xcb40cb8a8116e2 0x2ffa182c02101ba 0x26bc21689770bbe))))) (q (q (q (q (w 0xc0c16d8d970422 0x129c55f444583f6 0x199c222c4450452 0x13d61968331168a) (w 0x13547a185790bc5 0x8a41df80db04e6 0xb145ba83d70606 0xcb419884f5060a)) (q (w 0x1342182c02101ba 0x26a619984f581b6 0x12742684b45974e 0x199c0fd8e271266) (w 0xc141a38b4513b2 0xc1601080dd1502 0x232c47180370fcd 0xde43c8893105a))) (q (q (w 0x13d619684f50451 0x15125b8c63711b1 0x74c77d4b739e36 0x2dca5d0c27b10d2) (w 0xa445d086e312ae 0xc0c1ec83d7037e 0xd1c334832d05a6 0x1f9a371c53f04f2)) (q (w 0x20b44718f190072 0x224e0cb88791126 0x3406d868d1b09 0x2e865d383331b56) (w 0x42c5d081fd1771 0x1cdc4c586cb02e6 0x4246528ce10a92 0x374540830503f6)))) (q (q (q (w 0xda084c1970042 0x1b8c16d84df1e96 0x7f410884f503f2 0xc14196833105a6) (w 0x65c01080dd1502 0x1f942878038806f 0x224443b882911c2 0xe60cb88930c6e)) (q (w 0x3c3c5b984df1e31 0xd1c7138b170072 0x37454080a1006e 0x2ac201bc021032e) (w 0x37454080370212 0xde06e8c95032e 0xe643d824111ad 0x2c345cb8bfd12ed))) (q (q (w 0x324c5ff89091aba 0x238206ecdab0806 0x8444d741098c6e 0x3a7a27acba7060b) (w 0x8401b86e38696 0x847908a92806f 0x109c19385da9127 0x171479545db8042)) (q (w 0x3252558c6651213 0x27644498ab10bb6 0xb644f545db806e 0x375c6f583bc9127) (w 0x1f64089889493d7 0x151439b86cb02e2 0x3d2c563866513e6 0x40407c89eb1ab2)))))))))) (q (q (q (q (q (q (w 0x27b429f80eb0d2e 0x25a41984ab1869a 0x111c2258e7e96e7 0x125c1cd8ab301d2) (w 0x2b0c0e4846513ea 0x19a629f8b470cd2 0x118423b8b5f07f1 0x1cdc365817500da)) (q (w 0x19a47a589f30a8a 0x100c642810101f2 0x20f42e5882b0cca 0x7ec54080eb1562) (w 0x14fc13c834d13da 0x176c0cb8a930cd3 0xf5a540c021006e 0x2e244d7492f925e))) (q (q (w 0xdf417082491563 0x2dc446d4ab386f6 0x172c0fd80dc96bf 0x19a45408b71992a) (w 0x176c01b8021032e 0x27b44f58d588cd3 0x35f44ec4a81869a 0xb041eb81f10412)) (q (w 0x32145494ba18696 0x82470881fb1773 0x3d92334c0210cd2 0x1a3c4498631097e) (w 0x2ff61a6865504f2 0x18b46a1c57916cd 0x27b46eb800f1ab2 0x18b61a686551abe)))) (q (q (q (w 0x131c0e4812f02d1 0x210415c826d0986 0x7d41cc83bd0c62 0x2ec407c881b0c5a) (w 0x195429f8bfd0cca 0x131c7ab43bd869a 0xdcc7468e01168e 0xcb47048ac713d6)) (q (w 0x27b432a83bd0662 0x3afc29f8279069a 0x176c33480370042 0x2c3425f8b66877b) (w 0x20ac332862d8806 0xd34563c65513d7 0xdc01083bd16e2 0x109c45140378bb6))) (q (q (w 0x137c01b82091c22 0x3c12010c0210cd2 0x17143b64037875e 0x55c2778ea8877b) (w 0xa4433c87a289df 0x22c469d83d71016 0x9e476d88791442 0xa444bd8e4c8bb7)) (q (w 0x14fc78483d71016 0x3762334c65d0cfe 0x35f433cc00f0016 0xdc2ed86690756) (w 0x15a432e8ba10cfe 0x2ee201bc9d902ca 0x19fc0758037064e 0x2a4a01bc3bd03f6))))) (q (q (q (q (w 0x19fc01b85db992a 0xde0cb8021077a 0xdc5fb834b1e01 0xde0108279077a) (w 0xf5c40582911df9 0x2a4a334c67f1e12 0x3afa4bdca91161a 0x33a4334897b192a)) (q (w 0x17145d0865d1db6 0x19fc46a853f13b2 0x19fc45483bd03f6 0x25ee2e28acc8cd3) (w 0x65c01b84df0cd2 0x14463140378042 0x1294760890109ee 0x1f62334c10101d6))) (q (q (w 0x19a4480c8950d2a 0x23ac396854509fa 0x3ac34b880b1e7e 0x1db44cf865b1056) (w 0x19a449a83308cd3 0x3d1c63446698eda 0x39a444e49358eda 0x151427e868910d2)) (q (w 0x1b0c4758a310e5a 0x15646ea8b171e7e 0x48444a4a918d2e 0x16345e04b7190d2) (w 0x184430984cb0c9a 0x196c13c8a910d0e 0x13f4362876f066a 0x3d4c475872d0a8a)))) (q (q (q (w 0xebc721464d81d6 0x13f44c2864d0762 0x3d4c475872d0a8a 0x14fc0758325126a) (w 0xd2c1a3865b1056 0x24dc199464d8cd2 0xffc7b446c58cb6 0x1a1c342844d07f2)) (q (w 0x358c71481f7075e 0x127c36283230c0e 0xd2c451864d09a2 0x20ac3348347069a) (w 0x8432d8037032e 0x1b164218d228c9b 0x196c415899f1d7d 0x210e1a68ebe8edf))) (q (q (w 0x193432d882b0ede 0x15dc73b464d8042 0x26fc3b7cd5f0caa 0x1a5c40589011526) (w 0xd34549469781d6 0x840cb86971203 0x12b234bc64d006e 0x26fc07c8b0d1d62)) (q (w 0x172c74f80dd0b96 0xc9c6d5493583f6 0x7ec49a834d0696 0xdc01086970b96) (w 0x12f434546978c9a 0x12b40fa83ab0b82 0x36c6b182291a0e 0xeac3628d96926b)))))) (q (q (q (w 0x358c49a82290cba 0x193419684d101b6 0x240401b80210d2e 0x1a5e34b8c950c9a) (w 0x18a44df8d431ae5 0x357c32a876f0c56 0x2cea480cebf0edf 0x210c480493587fe)) (q (w 0x26fc31686549087 0x3a7c64a80dd0b96 0x3252480c5cb03f6 0x24041a6834b01ba) (w 0x7ec34b88430b96 0x193632680370042 0x134234bcdc905d9 0x29d410881d90f16))) (q (q (w 0x1cdc365817101d6 0x386447884fd0a8a 0x13c085876d04f2 0x373432f82e306f6) (w 0x2ec43a84843873a 0x210c68884df0f1a 0x13c3b681971c32 0x373432f82e306f6)) (w 0x843873a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,1094498417932353582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,203543699398976242476939802418115188018589915515330574),(13,91284746309640615218200616),(16,623980117222848017455126929433),(17,7674741838959682371724),(24,8265100726655300206736),(27,596745436358569651407346196505),(28,1135009369000632363),(29,20771479611373918284407259527203119136),(51,170160127129874611701270693198220056797206),(52,41875550150666088433361839619449159818),(53,544755279439118145865691332752),(55,9298280541963283046608),(64,936862535503716487),(78,927837191354318991),(79,132505044336841),(81,9224218816401005437067),(95,309514329630138465305336471574),(96,170161123746613011926532778396934891323409),(99,2454436501159933558788927737159714),(102,8117414157133615882380),(110,614091408353144437765641142423),(111,703177750965524787600633831443),(113,477899565403894972799394144400),(114,341683876577619462448846160784378293534877),(121,163424406938721689829441093638),(132,138554706460793),(134,123615100178952994481725446),(135,37783101309053563100954672),(138,9335174031210079281335),(140,117570471193471488694116358),(142,1121502422705283232),(150,986401578629161094),(152,828762946549137542),(161,7490215850328657715346),(163,981886983952629915),(164,1026944424327389391),(170,623997346629544489140610285740),(174,9298244511513506578601),(176,56826155070416369027793036),(178,1139548710609158337),(183,623989486767011060931932438673),(211,85771571437601),(235,23757471843),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(242,13355929156955920621615),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(253,1982691),(256,1324087979945549830),(258,1121527164266995881),(265,819750800968704134),(269,1621361843598065703),(271,1425454),(272,16616688727486171559200521059907477510),(276,1089973376486105234),(279,7121294492848293650486),(294,102266259734699),(295,95669055742090),(296,614090197656203182337657528486),(300,71937949248595609076981926),(302,212523165492200682788326650029407069528578917757329434),(304,9298276025712023183453),(329,13577348635934796931113),(336,153824247165813226898073070772647151149090),(356,8855301948225745174700),(358,1080969475564880016),(359,864792845495992497),(363,11289920813158069854226),(371,1094478076094660755),(372,837769598330101906),(373,56826413423925238221193362),(374,1117027414004367540),(380,819690869933482001),(381,114859759342597481028821024),(386,824250551097245834),(395,37781330205429361757511722),(398,10589358942090323943438),(412,1117005969499889721),(413,136352327213111),(415,10551749296938616569873),(427,136352328261814),(429,136351858475181),(442,8781492448434473623694),(473,9335178535359059763357),(477,1135012671898730652),(478,16980533489),(487,2535600816705977672617048215519264),(495,896368328807712184897381171210),(496,34458075586179676921987090),(497,136355885244595),(499,2434178864865653355518960026845218),(501,14794739153262386675778),(512,13490110599),(514,9335079442422691332250),(522,1121528814340014256),(525,128104380047494),(529,12765628834200420605963),(530,111234457600773036735569960),(531,16242040998),(540,76171292622639005550624936),(546,40214035475488491447354934926553440406),(554,124806851911818),(555,136905573720233),(556,708167595791243854139286085654),(570,1085492868750647503),(573,1139516821147566234),(578,1085492869623087313),(580,1085492868750647441),(583,1085498365570318481),(589,1522279351851835410),(592,14295416979),(601,105559626096671),(603,517249969341432039186687935647780430217282),(604,136351656190009),(605,12765583798204147130397),(624,297135835857880420980431011864),(630,139104932528309),(631,8154411228622287495303),(634,8929061901821495361674),(643,100615380738099),(648,2515266406971510306941989988876316),(654,8412710713539419504797),(655,1139536064883155144),(656,1026942225773822109),(667,1135030266232520860),(668,12987016787981636993041),(672,1094495670428213395),(673,132506722255014),(677,41210936004201783134627719979244945440),(685,15906513073),(686,136355885326525),(711,14027399318),(712,86867928686625),(721,1117024664621220008),(723,1171591),(725,616566986126428274670519582893),(730,13429734148749316948012),(733,616566986126428274668372074641),(735,138554573168844),(736,131957301805228),(737,138554371711148),(745,111234162421339913628229664),(749,16644980886),(750,7121280982050149761170),(756,1085495067303846033),(760,16309403867),(765,76171292829807887213060246),(778,309521584144376938896866738210),(781,4929167813691363891708385523138591),(782,932347937874485393),(790,134706416533711),(791,136349106462736),(792,1135041812513849524),(793,1135043461982617785),(794,1135043461982617780),(798,2434171422716610500231499920662534),(801,37783396411922745173442592),(806,477901076966988819415974535193),(809,1121529913448792245),(820,23112704507539667507290502555223353693533255237663),(826,9261369030620589850780),(827,14020088509750865256508),(828,1026919682631073959),(829,747787723374943879019815632943),(831,139104932995265),(832,134706416558269),(840,14351864145614343323654),(841,1085463728873414798),(842,29319808829410534100279318),(843,1117027414004105366),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,1878104952422088730),(849,3023169),(850,3514655),(851,3547451),(852,3121439),(853,1071958978312134825),(854,8855139785649448001595),(855,3350797),(856,3481873),(857,111526358554691710335696904),(858,3547409),(859,1089970077414260850),(860,710653754026866816392620867631),(861,3416349),(862,1139547611231649980),(863,3547421),(864,29319808793381737081315342),(866,9335178535360401998001),(868,1121529910227468455),(869,3547423),(870,14499591230488700059682),(871,14794739135668052885538),(872,11585037196439035723823),(873,297140067504077441804152619062),(874,788217906391629963),(875,50180385215554181418736295569766285346),(878,19647258394225192691040270),(880,240187872860692005465337618449),(881,1089977225179488425),(882,1364652816480206896),(883,3186995),(886,2040037),(887,3383607),(888,3383611),(889,309519165923712734181814820878),(890,16644980842),(892,1032514839326225955247297888316),(893,711649014735487006),(898,3547457),(899,3219811),(900,86742825904327642453377050),(901,215512333041718),(902,14647165200672710262850),(903,222109402808374),(904,14942313105852063088706),(905,15052993570294320398402),(906,1071957878666297519),(908,1089973376687267975),(910,3732416480631746550397719739105311),(912,3383643),(913,2842911),(914,3514715),(916,9261387048868061602004),(917,1089951383434608754),(921,3023201),(922,3285357),(924,1080944184179867760),(926,8781492448984833335435),(928,1008911880251637793),(930,297137347420929252496962289698),(931,3383659),(932,32644945066125572801159182),(933,32644945066126123295170586),(935,702641815480746012),(936,1116972981198831736),(939,1139548160517701813),(940,80273610948714),(943,16308682899),(944,297140974714950986839901093940),(945,584376614251204040031361687691),(946,557139818393957665187208216715),(947,5111786263590519763154935995531432),(948,11585118278274758623261),(949,837771247530205330),(950,16980533486),(951,76473745659151227836367031),(952,1026919683100868776),(953,11806208973589243494429),(954,95669055742107),(956,3416445),(957,9224214307853307166858),(959,8377254202826782809875593961103402),(961,94905289007684416478355482),(965,1126015917870137491),(966,16308953235),(973,133055940337760),(982,80273610948632),(999,8892402627796627038377),(1000,1695891),(1014,34156139261156903793066016),(1015,13892804755),(1029,1139516820946133137),(1030,133056880492710),(1032,819735405792378934),(1034,837749804301860922),(1035,864771402066083904),(1037,113259496685702),(1038,981883686357368922),(1039,1008886590141939808),(1040,125903880405126),(1041,1126033512673812693),(1043,76171551124784806201032882),(1045,2048207),(1047,136355549462640),(1048,1135006073687965820),(1050,119860727767244),(1052,616566981956874076480680198176),(1054,136904365957321),(1055,1026944424327372960),(1056,1121502422705299616),(1057,5132051326920536014973741878730777),(1058,136905372745935),(1059,100067437764751),(1080,837768498281513018),(1097,9224241334399477915822),(1108,1116994968679555130),(1120,98967590600810),(1122,1080962878159519856),(1127,76171477310752275358351477),(1138,16309248198),(1139,8264925050529462878257),(1140,8855301942176215605295),(1141,3383583),(1142,2629919),(1143,1445673074652561430),(1144,1139540462862344379),(1145,1292568831210160160),(1146,106115154460841),(1147,10551947470165694996502),(1148,1292568830941724704),(1149,8264979067335235330075),(1150,3383599),(1151,12986944725439260139551),(1153,5111781304273764560729574799040534),(1154,2892091),(1155,8855148803293056737310),(1156,1085487370856833169),(1157,12214804586),(1158,133605764063437),(1159,130855844044935),(1160,1026937277300465809),(1161,8412670174545636294795),(1162,626473226892803394847127330996),(1163,11806425149669892284448),(1164,2482463),(1165,8855139778499468304443),(1166,1071980968544755881),(1167,10551947470165694996494),(1168,11142315338119512449038),(1169,1139547611231748280),(1170,1094477525801844870),(1171,8781663602814647148686),(1172,1013406134097330321),(1173,282280554095039643588122443794),(1174,100615985512590),(1175,91281020670894842747076622),(1176,837771247731761298),(1177,621518745840775869959339565206),(1178,1646615),(1179,16778584214),(1180,1364608281359892494),(1181,1130538209128112274),(1182,1139548161054187691),(1183,2629947),(1184,1013416029701980302),(1185,1445681871819423758),(1186,264948488215770193770485899281),(1187,14508844000472858901004302),(1188,1071984269831102639),(1189,9335178538109382574258),(1190,19647258394216945615552526),(1191,1026942225236975816),(1192,37782916796570231252451357),(1193,819751350120341558),(1194,76168193357941247314985006),(1195,3514721),(1196,13023910258534722691104),(1197,1445708812874547232),(1198,1085473625350676640),(1199,3121473),(1200,309521584070549411513952895005),(1201,2892123),(1202,27808651491857247890653210),(1203,3416379),(1204,15637733526),(1205,37783211917454912755327005),(1206,1134987379708313724),(1207,6862904954082770862138),(1208,18112759891526742782501747786997104674),(1209,8412728729038447321295),(1210,1139536065151492256),(1211,13960339658),(1212,1139536065151606984),(1213,16980517051),(1214,1139531116141191322),(1215,8892402606354472493226),(1216,3481903),(1217,7822338331537795268742),(1219,106115020226720),(1220,16644686006),(1221,3547439),(1222,8781442908839042203787),(1223,100617260753046),(1224,2048175),(1225,932347937941610635),(1226,8412584596255769239727),(1227,932341891634380959),(1228,14315123807345938333762),(1229,139105000005820),(1230,136351656951838),(1231,139104933011640),(1232,9224241334399545000109),(1233,1126033512875180210),(1234,9224214307851964899467),(1235,1139516820946329760),(1236,100616455241875),(1237,864778549428609088),(1238,87420772114478),(1239,824241204979908742),(1240,788217356300238987),(1241,842269348257251467),(1242,932341340804694166),(1243,136352328237120),(1244,136354475720800),(1245,1085473625686343855),(1246,1139547611231699122),(1247,16980492507),(1248,19647258394225192422604814),(1249,120407261962387),(1250,68010231755555856700014646),(1251,3416411),(1252,130855844044942),(1253,1292595222710714416),(1254,139104933011688),(1255,1085473625686253728),(1256,1139543209829310624),(1257,9224362949183415115915),(1258,589322330480304826479157575814),(1259,127556637876399),(1260,2048241),(1261,100617059385486),(1262,1134992872366907451),(1263,8929061886975671803965),(1264,19647110820264355939139598),(1265,626472622208523625060424384684),(1266,137455262802130),(1267,106390084321065885076029457),(1268,1080959577744744497),(1269,134706416443579),(1270,16711983288),(1271,3481969),(1272,1914091971019407408),(1273,1135030266030686301),(1274,1080987070167130256),(1275,11806208971939372072977),(1276,19647110820272602746191886),(1277,6494024117452704669832),(1278,9224358440635716550794),(1279,37783211921949166198521888),(1280,9298010295746184970396),(1281,94904624852840169098043423),(1282,1121502422369624214),(1283,1126002723596443802),(1284,1445688469694595098),(1285,19647258443769736931311642),(1286,1080987619922919581),(1287,16616688737389691836617105506075492358),(1288,63144820767615710193695396619493015584),(1289,11142315338119445266446),(1290,8781487944834846146698),(1291,1013416029702013078),(1292,950361788171845811),(1293,16712081592),(1294,1418669620776599584),(1295,1445688469694529562),(1296,1116994973847191595),(1297,914318695957905547),(1298,8043483046404751335483),(1299,309519165923766777377276010522),(1300,932333094467453063),(1301,14020088509751603503133),(1302,1071960626908471438),(1303,1071952929991499918),(1304,3416427),(1305,132506252443855),(1306,34155991763778153507848224),(1307,8781632078167615832262),(1308,1080943079768596527),(1309,14020088508102268911676),(1310,16712106089),(1311,133603951558803),(1312,13893181590),(1313,133605361270938),(1314,13577366650333239574576),(1315,13893189774),(1316,1026944424931451080),(1317,7084252354570109820987),(1318,8781582533071002132619),(1319,8855301946026721869968),(1320,136352328261805),(1321,1026942224767189127),(1322,5111783787408652635012525719142544),(1323,16712007797),(1324,106696890622551815101317200),(1325,16711614569),(1326,16710967353),(1327,136901547139241),(1328,5050914274466293523110762439114891),(1329,133605361328329),(1330,932356186829086879),(1331,1085491219147604166),(1332,9298244511517264969932),(1333,123709353623702),(1334,9150454358654328406176),(1335,76171219038349435975999696),(1336,1135044011537268948),(1337,720663362090967179),(1338,1094477526070509718),(1339,15101173920),(1340,8301904115868982468750),(1341,1094477526070542490),(1342,9224241334398806737050),(1343,8818412964777196601498),(1344,75262753556496864920256657),(1345,1013397337668722827),(1346,9224471048769685119159),(1347,16309248150),(1348,594269556353898501132059508880),(1349,1292583126337929242),(1350,16712106153),(1351,8154384215269987958920),(1353,16644980942),(1354,34155991763778151360233489),(1355,1126020317460406426),(1356,6973675491067398676618),(1357,1094498968359362743),(1358,708167596529302829302429376544),(1359,130855911104678),(1360,1292566082363932698),(1361,9224362949183415107788),(1362,11806479192865420607517),(1363,9335178535360402260172),(1364,626471413319597518921848758476),(1365,136355683368976),(1366,869298093987979409),(1367,13356005721448725102666),(1368,100615381467274),(1369,75564800543959785453863062),(1370,10551803340134145040406),(1371,16309403835),(1372,702640708921843736),(1373,66498742345067554189582476),(1374,62871522110316105037914252),(1375,14094557334),(1376,12765709902292852490266),(1377,589322330480304826479761670288),(1378,1071971074416271499),(1379,1121529362015281336),(1380,986376289995956366),(1381,9150679567225415393430),(1382,16980492475),(1383,1085498367248097449),(1384,5091498902227153875753282787934406),(1385,1139516820946149533),(1386,851282596369686674),(1387,869298093987979421),(1388,309517654212968340240143417392),(1389,309517654397557380915957006361),(1390,1072111691360620170398830813226),(1391,1585381974309830688),(1392,87421510336545),(1393,1720455),(1394,981870484633411611),(1395,1094477525197996179),(1396,136351925035066),(1397,136904768413865),(1398,14094360711),(1399,130307229188301),(1400,15906644173),(1401,1067478471113605320),(1402,824256049930616982),(1403,869295345343209638),(1404,136905171419305),(1405,13577348635934797013040),(1406,14094033031),(1407,16712106225),(1408,1121502422369616022),(1409,1139547611231781084),(1410,76171551124784806201295058),(1411,123708817023135),(1412,986403780672577675),(1413,1049444828667314345),(1414,1720527),(1415,136905372827856),(1416,96718234826095207838384153),(1417,136905573802167),(1418,136905507086549),(1419,106114483200145),(1420,1292601819780579388),(1421,309519165813032273038830600224),(1422,720663361889624199),(1423,16309199055),(1424,911199133549191299056666550380),(1425,1094488521254035606),(1426,130857454813223),(1427,16779124886),(1428,95669055742095),(1429,75262421235841874316984368),(1430,74960522106096806716907640),(1431,133604555956371),(1432,1139536064882999453),(1433,8458383848191200402402953375744026),(1434,981886983818403975),(1435,1292568831210225696),(1436,19647258430245742634549270),(1438,8892118868581959295122),(1439,75566829690313690879967366),(1440,720663361621205127),(1441,1026944424864284879),(1442,1089973376687325334),(1443,72542670448848202592682128),(1444,1445724207648178236),(1445,1085473625619144864),(1446,13577366650333239771216),(1447,626473226929687871399392805064),(1448,1126006022265364637),(1449,1228883),(1450,16711614581),(1451,8781695138458204840119),(1452,11806353092076122865689),(1453,824246703410593939),(1454,16443416783),(1455,136355684155504),(1456,34155991687204313848217632),(1457,11806425149670160719904),(1458,14020088509751939129436),(1459,133055538430150),(1460,16175087817),(1461,1085473625686147217),(1462,136905171419337),(1463,1085498367919333552),(1464,981897980946931739),(1465,128105454166166),(1466,1085473625417687185),(1467,1720521),(1468,16309428443),(1469,1445708812874612768),(1470,123708950970513),(1471,100617260548231),(1472,130857051955366),(1473,1094477526070378631),(1474,76473782304933148607332490),(1475,4464548965583463874585),(1476,1228935),(1477,75566792792319196128297106),(1478,29319845686869884500394006),(1479,9224218816400803995787),(1480,828762947488833683),(1481,96718677800186443045756969),(1482,133055538405577),(1483,16242131145),(1484,1135039612551176393),(1485,1094477526137757862),(1486,9224218816399394660499),(1487,1302663),(1488,1090003613928317097),(1489,1121502422705299632),(1490,8781695138456325701800),(1491,8929061901822569136274),(1492,1017927327454445702),(1493,1646742),(1494,103916131229862),(1495,34156139337730741036646417),(1496,1499271),(1497,9298280542513307353309),(1498,9298280542513911333085),(1499,1135044011537342665),(1501,11806479192865622130720),(1502,932333094467453073),(1503,11806479192865622065184),(1504,1044959371652964526),(1505,1139547610493149365),(1506,1121523865732325550),(1507,819746952006787218),(1508,9298280542513038762185),(1509,842273746773524627),(1510,102816619479187),(1511,136905506611381),(1512,130857051480199),(1513,139104932921557),(1514,16711606441),(1515,12765561280206010277917),(1516,15101173963),(1517,616531922665432936812076728352),(1518,601707171482019217629267410998),(1519,16712106185),(1520,5050916750343899878843975983390752),(1521,1445708812606111776),(1522,9335178535360200933549),(1523,34155991763780352531103776),(1524,10551785325185745502233),(1525,1126030213669077197),(1526,1932097572362125344),(1527,75566276427615165891543194),(1528,544757697290793402271590924428),(1529,9224466514930870706330),(1530,9224493566766748229813),(1532,869297544769175725),(1533,819742003734659211),(1535,15571108047),(1536,136903493353653),(1537,1103507267192979656),(1538,1657452763560935472),(1539,9335174032309725266120),(1540,116009685147786),(1541,75566276427611317466275994),(1542,133055538389193),(1543,115462613950611),(1544,13892763783),(1545,6826115061372641673377),(1546,94018647244934),(1547,309514329630138468605683433504),(1548,819708462119526429),(1549,819690869933482013),(1550,68010231737541454230691894),(1551,14020088505352482938909),(1552,309519165923712737481087778833),(1553,309519165923762277076787503121),(1554,13577348638134156230704),(1555,37781330205425513064038426),(1556,851739018086828855079337123847),(1557,122407096840658888262115334),(1558,1026944424931295389),(1559,1026944424058880157),(1560,16309428411),(1561,819754099772031030),(1562,133604555538579),(1563,8781442908838572466311),(1564,619038935314314707081465405594),(1565,8781582535272575656075),(1566,1013397337870123150),(1567,1013412731167154318),(1568,8781587041620982096031),(1569,6899902026121131114550),(1570,869295895300276381),(1571,8597119583838905966732),(1572,56524034291472454583992463),(1573,87971601760391),(1574,869295894964723857),(1575,7121294495598012334134),(1576,1126003273486385299),(1577,94905289007702009469853725),(1578,10551947455322220896270),(1579,711654512695975969),(1580,1657454962584191024),(1581,13288923274),(1582,9224218816399797379226),(1583,34155991687194967395319822),(1584,19647258443765338347929626),(1585,98416425255046),(1586,75566829861463123251609746),(1587,8781487944834846253198),(1588,133605831172274),(1589,8966135553747634798738),(1590,113254060204087),(1591,101167352111254),(1592,8781438389294415822982),(1593,114363102257291),(1594,981872140075745370),(1595,8781668101465398689926),(1596,32340979549718945017839630),(1597,11806208973588706598929),(1598,67707557569739948162424879),(1599,599229174824033439647664390290),(1600,102815075917971),(1601,87421308977176),(1602,15168299174),(1603,986376289995833483),(1604,125358554316999),(1605,9335151509361906786461),(1606,626473226745148367570164220060),(1607,8855274904080005603375),(1608,15369437304),(1609,1876175),(1610,1695894),(1611,130857454657702),(1612,15638012054),(1613,1121528814340161702),(1614,8412728729037641613469),(1615,9335178522163913654445),(1616,109412398870107956040917039),(1617,720663362090942603),(1618,927828394320977935),(1619,138004280074406),(1620,842261101920100502),(1621,927843788424183835),(1622,8855274911783164182555),(1623,927847083938291759),(1624,111228776327857510518947887),(1625,1008859097451470879),(1626,71939498851661743459262606),(1627,68915892971992665942253714),(1628,71938059974096597565096074),(1629,73146875099735434166681735),(1630,986391134678106271),(1631,96768768688270),(1632,71939498793112749145948328),(1633,133055739748507),(1634,810742502202261534),(1635,131957301805227),(1636,864790096045736000),(1637,76171551124784806201073842),(1638,1085464278964977830),(1639,9298244511517264707756),(1640,815247750492995727),(1641,8892118868581690892434),(1642,7084391984856363483200),(1643,1126002723596443818),(1644,1139516821147680944),(1645,9335151511010368905354),(1646,824250002012627091),(1647,986399381619163229),(1648,1080977169931051089),(1649,1135026963334570077),(1650,73450028905343130795131018),(1651,1116978476005138460),(1652,1117012560865607769),(1653,72846562326920966499369136),(1654,87971601817747),(1655,8301958174457740894356),(1656,788217355763310608),(1657,11208409223),(1658,96217939001479),(1659,824246152782233734),(1660,100617260753031),(1661,9187505475537685807239),(1662,824246152782291087),(1663,109412078534791),(1664,87421510402183),(1665,510083890325488161882828259462),(1666,510085402036187522577743298694),(1667,1089990970349633682),(1668,1089939837421527146),(1669,9224218816399797379211),(1670,9298172442926768193692),(1671,6936818046562083356826),(1672,1139547611231781052),(1673,6715263390865646919705),(1674,869297544769216672),(1675,9335151511560124850348),(1676,7708172341677700124820318760296474),(1677,1135028616763613340),(1678,9298172442926029996188),(1679,1121502421899878560),(1680,711637468185468958),(1681,9335178535360401997996),(1682,36574175493945280184918033),(1683,115460936024210),(1684,6457072074813548388382),(1685,9298280541963953766569),(1686,1026944424327389329),(1687,1071953480082710663),(1688,837769589873303595),(1689,136905372827824),(1690,132506990543024),(1691,15638225106),(1692,132506722107568),(1694,1085492869623152852),(1695,9335174027362191507637),(1696,9187577554575019221164),(1697,1089999217559765159),(1698,8458383848191200402402401539301402),(1699,869298093920878737),(1700,9039931540541940572367),(1701,9298140884736309698590),(1702,86871888371745),(1703,9187573055923261546705),(1704,1126033512673460371),(1705,1121524415622447308),(1706,11806208974138932191257),(1707,16779190447),(1708,1121502422369714342),(1709,1368199),(1710,1117024664621293736),(1711,136904768495799),(1712,869295345208991904),(1714,8855450586257318068368),(1715,986380138286637190),(1716,1103483076057931942),(1717,9039854957905986379926),(1718,55314924076476331686182942),(1720,1071953480082833547),(1721,8929061902373466046630),(1722,7121294485151041167390),(1723,8892199937224012447774),(1724,8892344068353730928655),(1725,9187347845151808798750),(1727,1071984816164249742),(1728,71937543343651597648478342),(1729,842273746303697030),(1730,9224358440632226857098),(1731,136903292166328),(1732,8781492448984833450123),(1733,75564800543955386132258950),(1734,7121262966551994310710),(1735,564568667813847565138505597096),(1736,69289822828910869351608530264234631194),(1737,37783211921949165929889821),(1738,1139516820879220912),(1739,869298094457921712),(1740,711654509138894875),(1741,19647110815760756311769105),(1742,132507124932784),(1743,101167351849095),(1744,8265082685865290072207),(1745,824246703410618515),(1746,1094475325906272403),(1747,1094475325906346131),(1748,7084252339176946802713),(1749,9150666055327558205606),(1750,788217906391654539),(1751,8080498154836484800646),(1752,8855450582408893153424),(1753,9224471048770557460647),(1754,869295895300268189),(1755,1121523863249158325),(1756,7637740263321761865758),(1757,86867928424465),(1758,9187523484988258820246),(1759,101167352135855),(1760,4827778040735130712100415426609286),(1761,8965986917367544127627),(1762,1116991675178483832),(1763,626472924476817994559859818664),(1765,589321724873593299405102047376),(1766,1094478076094898346),(1767,623997346814237132399331188919),(1768,1094477526137757865),(1769,39549157774080513297743099020107137158),(1770,124806650757288),(1771,8412557571359201657000),(1773,8412526040113757872262),(1774,869297544769167533),(1775,1135041812513841332),(1776,9150566931049000927325),(1777,15973703867),(1778,16778911919),(1779,16309248135),(1780,6899906541816393212058),(1781,68915893003520062491336849),(1782,6936818042713054355603),(1783,7121285483450149871763),(1784,1094477526137757831),(1785,68915671629080378624761991),(1786,124808663982230),(1787,139103590383803),(1788,5829869268257387700254),(1789,626473226892803381103231918235),(1790,71333560125763489681858699),(1791,136903225057464),(1792,9298262511619103187123),(1793,5132068674705845428602065605001393),(1794,8855148803289835233310),(1795,101167352135827),(1797,869298644481982494),(1798,16711614633),(1799,136350045986846),(1800,16711688361),(1801,101167352111263),(1802,1121521114201645228),(1803,131403183644810),(1805,626466575550026989830371754123),(1806,133605361016971),(1807,9187577532581766660264),(1808,98967590600728),(1809,9224218816400804126867),(1810,1026919682631098536),(1811,1117025760575848616),(1812,113261778665640),(1813,9224471048768611377335),(1814,86446239585456102966550542),(1815,4421951548721748129503201106059278),(1816,1121529914052772021),(1817,1139514072368562346),(1818,4421951549024385426292226694307854),(1819,869298093786661009),(1820,626466575771405937512113602728),(1821,1139544861982597307),(1822,9187564040474582171816),(1823,16175194158),(1824,1008905284121591904),(1826,86441553675605619815735313),(1827,16644980918),(1828,16241336344),(1829,136355684024416),(1831,6862891406993494630427),(1832,1008885483583037465),(1833,225322920576877649162462814222),(1834,1013416029702013070),(1835,264946673646399610962649014289),(1836,122408351372412926619615298),(1837,6863017558368784269427),(1838,14020088512499308765244),(1839,136905506693301),(1840,71937949244078813296541831),(1841,1121502422235340957),(1842,1026944424326987921),(1843,1139547611231355049),(1845,1139536065151434912),(1846,133056477839526),(1847,1292559484488859662),(1848,63145348290970494991996903881989120026),(1849,8458787380978076171463203540656154),(1850,73146875104243433854066857),(1852,8892357587952934846621),(1853,309514329630174494103362068497),(1854,623997344747949569275357003930),(1856,19647258389713345988182033),(1857,927827293534429245),(1858,136905372442797),(1859,8781582520427289559175),(1860,1121524412534620214),(1861,1002758937318736161087940681743),(1862,9298262516566905512115),(1863,106393515834313753963986976),(1864,8781483441235420299406),(1865,8781492448434943303822),(1866,564566551012904980684949651611),(1867,8265136755452319170704),(1868,9298239962829606625341),(1869,8855419025868774957083),(1870,981897978933895195),(1871,1089973376754573481),(1872,6491118844266153468700924303376398),(1873,136351656935452),(1874,1914091971288039472),(1875,13577925135720098955312),(1876,981871590655615111),(1877,986401580642427014),(1878,9298248970028995846237),(1879,9298275991627162460221),(1880,139104932765880),(1881,264946673867810079443064709137),(1882,9224466514930870689946),(1883,6973711525362110013470),(1884,131955220783213),(1885,1855611147165237296),(1886,8412526040113757782044),(1887,136353267064921),(1888,75566829920009918273216690),(1889,7084252339176946802719),(1890,1139547611097333965),(1891,8892402627795351896237),(1892,1026919682966642856),(1893,8929251052458102587560),(1894,10551803340134145040398),(1895,708163967980767366315094958112),(1896,8892353066758370107560),(1897,1139535513248047272),(1898,136354073067610),(1899,9335174025712588300477),(1900,1080977169930657839),(1902,9335178535360402038965),(1903,777502516148421481818412220463),(1904,94905289007684416478371869),(1905,777502516148277351237173575727),(1906,138005018206358),(1907,11142761194482622128142),(1909,1080966172666880043),(1910,5111761487559441564054505501360142),(1911,138555109589116),(1912,1080963428250927248),(1913,4178562653427602455032463983239194),(1914,136351925583930),(1915,8264843959342521901073),(1916,4868238866329340970683740094455835),(1919,869297544030847121),(1921,58337459954917691727519774),(1923,85768416796703),(1925,133051511152670),(1927,12987624833855320195104),(1928,139104932520117),(1929,1139516820207952017),(1930,626455997486016870419141066920),(1931,1135043453861503065),(1932,9298275991627162722397),(1933,1135020366264803421),(1934,1135020362305347675),(1935,106394770402113085168689184),(1936,136905372475575),(1937,136355683483678),(1938,1089970077414260857),(1939,1121502421430018193),(1940,9298167940976811344081),(1941,8892402620099978600593),(1942,86871083065377),(1943,11142342353119535570958),(1944,138554572914797),(1945,113260167438369),(1946,14020660535080577105980),(1947,1130540411976687799),(1948,16309248207),(1949,869295894763380881),(1950,8043649714780571410522),(1951,708163969013848120569928867862),(1952,131405733748886),(1953,1076475772011995286),(1954,12656163645206074895697641135404218630583149204101421228810384),(1956,76171477315288313732997298),(1957,4624867290104531573915252033724550),(1958,309519165923789295375412879377),(1959,623997346814246135751838908601),(1960,309519165923789295375412879389),(1961,86446239810705903323439126),(1962,74962329909532379659346065),(1965,1121527711808282791),(1969,16040927442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546959,get4 s2546959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c41ed84ef03b5 0x84421864c89df 0xc946fd84d09087 0x33641348e3308f6) (w 0x240670189e3122a 0x9bc61c815711e1 0x2a046eb81c904c6 0x38446af85771ab2)) (q (w 0x37dc32f8ba31082 0x2b344498901073a 0xe7432f853f04f2 0xcc41128dd68aef) (w 0xe746fb8cd9065a 0x193401b857691e3 0x1fdc010c8430042 0x2dac1a58d74806f))) (q (q (w 0x3c9c6ba457796ea 0x5bc6ba464d9082 0x2c5c662484387b2 0x19324c2c3470696) (w 0x2ebc3c4464d837e 0x3d124f1c8031c0a 0x35641fc897708ee 0x24ec269849d09e2)) (q (w 0x3cdc201862d161a 0x172c3e88e110b32 0xd3432a8d5f1056 0x1ffc29f82791e42) (w 0x39223bc0370042 0x4046bb89d505ba 0x1ffc6ba8b2307ae 0x39620185c713b2)))) (q (q (q (w 0x13c60f782c102b9 0x25dc69a8443146d 0x11d2221c4030b8e 0x35dc2218a81963e) (w 0x1f3427880e5068e 0x151439b86a718a6 0x17c440087f91a96 0x20243f987ff04f2)) (q (w 0x8423b880709be 0x3212072c0370b8e 0x39478547ff9586 0x3960108477100e) (w 0x3c2c2e385f11e55 0x11dc403803701ca 0x15dc3c440e58042 0x3940c48d4d1b76))) (q (q (w 0xe2c30a40e58042 0x32841498a3b0cda 0x1cbc3a389ef0ef2 0x16c42a2872d0e62) (w 0xa4c79c8d4a8527 0x20243fe87eb1002 0x383c4028803100e 0x210a149c80709be)) (q (w 0x35346dd8789130a 0x11dc07282930312 0x14fc01087f3006e 0x1dbc1a6899e806f) (w 0x1fda072c34d006e 0x8401b876d0b96 0x8407288071e16 0xcb40688c14806f))))) (q (q (q (q (w 0x37c4705837b06f2 0x383a072c66305c6 0xe0459042939e42 0x1de43368a3b0c26) (w 0x1514398872f13de 0x16c432687cd0a1e 0x200c2d889e31c1e 0x39440488050526)) (q (w 0xa4e01080371002 0x201c32a89eb0fed 0xdc072829309be 0xe6c1ec40e58042) (w 0xdc07281891a9a 0x373c22a85fa81cb 0x20143318dc3156e 0xd2c1a38cc50c6e))) (q (q (w 0x39401b834d100e 0x20ac3fb40e58042 0x36427742938cbe 0x2a6c1bd826304d2) (w 0x197c1718dc31b9a 0xa4c072438b873a 0x31e2010c021006e 0x1f8c3cf838d00e2)) (q (w 0x237443a88d1195a 0x38841d48d4c806f 0x1e1473d87ba81cb 0xa4e4ec82c50cc2) (w 0x3d443c281bf0f4d 0xf5c14987c51e9a 0xd9a149c7c307b2 0x140c0908545120a)))) (q (q (q (w 0x1984415861a88ef 0xa4c1c084770f76 0x1ecc3e587c30482 0x5bc07242938042) (w 0xf74135853f0f0a 0xa4c0cd818907b2 0x9bc16540e58042 0x1f54089886a8527)) (q (w 0x13be31b87c888ef 0x15de01087c71e42 0x3114710461581ca 0x1e143d38f3b037e) (w 0x1f143e18f4d1ea2 0x185430dc7b30f96 0x3960728e9f0042 0xa4436186a107ad))) (q (q (w 0x9040cd8e571c8a 0x3cac75f46158242 0x1f0c3dd86150f0a 0x8433085c50f66) (w 0x3960728f2113b2 0x1f9c45881110181 0x30647188790f46 0x1e0a072c0e50aed)) (q (w 0xc3c5d1457792ce 0x3d343c246159de2 0x1ecc3e587c50f86 0x14fc0b7861a8c9b) (w 0x39601080e50c9a 0x1ea20b7c5b11a11 0xf82072c02101ca 0x2b0427384210192)))))) (q (q (q (q (q (w 0x1b0c4b389c71406 0x48472284d709b6 0x1eea1f0c5031cf6 0x1e140c483e116f2) (w 0xaec58b87c307b6 0xd343e487a90f7e 0x38841d687b30f96 0x84072834b068e)) (q (w 0x2c5c32643e18bd6 0xd2c1a38e210f52 0x392401080e507c2 0x84072834d0f92) (w 0x1ddc72e854487c3 0x1e0c37b86f112ae 0x4443e1838d0a1e 0x1f241f08f070f4e))) (q (q (w 0xd343d487b30f96 0x3922072c02101ca 0x19fc01087c9077a 0x1b9449043e181ca) (w 0x1ecc33487c30c8e 0xf5c14883d90312 0x1e1423887a900e2 0x1f241f087c51016)) (q (w 0x3941d88021133e 0x23f475d8d5e8843 0x1c46b981fd04fe 0x10843e384ef08e2) (w 0x202c14887851de2 0x1f143d4827907ae 0x8407283b107c2 0x1db42e587b887c3)))) (q (q (q (w 0x1f2431b87c70843 0x39401083e1069a 0x8421080e487c3 0x38843158b128843) (w 0xf641eb81c90572 0x3a7c1f080e50a7e 0x38820e4c4210042 0x3a7c0e483af0756)) (q (w 0x13bc010842101ca 0x39601084210f8e 0x39220e4c82b0f71 0x3941a687c90842) (w 0xa6454a40e58042 0x2ad447b87da87c3 0x224c4d08e208843 0xd3433182e31c22))) (q (q (w 0x2b1c01087b889af 0x8407284d7069a 0x135e01087c904f2 0x224c760800f1811) (w 0x198c6488ab71342 0x2e6c10482e3065a 0x1f1c6e8843889b7 0x135c07282790c6e)) (q (w 0x10e4724461b8042 0x186c1a584d704f2 0x209a21cc02101ca 0x2e6c55b88930afa) (w 0x161226bc66305c6 0x9f230dc2090462 0x1f7c75e464d9272 0x10e432f81c88cd3))))) (q (q (q (q (w 0xcb2010c0e50042 0x844ec80ff1dca 0x72607f818081cb 0x3ab221cc1b50252) (w 0x24ba350cf190c6e 0x1cdc114898b0606 0x9e404d8f0f001a 0x1114350830380da)) (q (w 0xcc40fe8d67030e 0x69c38c80ff065a 0x3c8401086670872 0x186a072c0e513b2) (w 0xcc221cc68d0c06 0x3945a3820901fe 0x111601081b504f2 0x1ab2372c5b11a49))) (q (q (w 0x1ab61208add148a 0x1dbe3c384710fc5 0x2b2a3f5ca3b1159 0x84415866101fe) (w 0x134430289368ffb 0x8407f832d0662 0x210e2d889509017 0x1f843f182990d59)) (q (w 0xa6437246ad8f0e 0x1e44439887510f2 0x241643d86e58f66 0x18c42bc84bf0999) (w 0x357c32a86151ae6 0x185640580e504f2 0x19ca318c76f0d59 0xe34338854b02de)))) (q (q (q (w 0x1cbc4f787790c62 0x1a842a287370e62 0x5be0d386e516be 0x4260b7810911c5) (w 0x100c33383031b5d 0xcc426981fd126e 0x339c28780ff065a 0x1c6430a81091e2e)) (q (w 0x202c22281a70042 0x1dc64340e581ca 0x5be03b8a228213 0x612181c0fb1681) (w 0x2e44222ccfd01fe 0x39607280210372 0x840da8da319ed 0x6d409281c88a97))) (q (q (w 0x17143018bd08393 0x3ec625461593b2 0x840e4854b036a 0x152e07f80208393) (w 0x152c318c78d135d 0x1f6460f88a48d43 0x24ca356c72f0ef2 0x178c249857307e6)) (q (w 0x1ab42d785e516de 0xcca249c9f30b8a 0x19841ea84931dca 0x1514434849393b2) (w 0x276433089f3034e 0xd2c00781c90a7e 0x17146ce8c95068e 0x152c35080e507aa))))))) (q (q (q (q (q (q (w 0x3c7c24988a88ae7 0x36740078c950ae6 0x14fc4ec85c50cc2 0x69c1a5834d068e) (w 0x152c07283d50392 0x15f466544938d42 0x314c3ef45738666 0x3c418881d1182)) (q (w 0x24b40278dfc8bc7 0x16bc2f181f70ec6 0x3c7c39b86ad0d4e 0x24143fe8a8713e6) (w 0xd341a380210a7e 0xf4c0e481a70696 0x1a842a580e507aa 0xf6a249cbb10926))) (q (q (w 0x26ba2a5c2bb1d8e 0x178e024809b0fde 0x178c0048ce515d9 0x3fc0c081850092) (w 0x124c0e4802104f2 0xd2c0f587668393 0x106401a44939042 0x1112058c0b1016e)) (q (w 0x840e481b90f1a 0x72607f85da816f 0x84072834d016e 0x3961d689ce816f) (w 0x3fc0c085e30309 0x61a2edc7190833 0x8445e8833306e6 0x3c840e4802086e7)))) (q (q (q (w 0x106a0e4c0b71862 0x2546dc4237846e 0x178e3318e2a8837 0x37e2350c27911d1) (w 0x171456746ad82fe 0x1ca637687288dcb 0x2a123b1c3f11731 0x17344a447678cc6)) (q (w 0x1ff63318bf48edf 0x3a1a247c5c5091d 0x6cc539480b8b9e 0x24161a48dbc91d3) (w 0x35b2071c1f501c5 0x173438a492f81fe 0x24ce2928aa88e2b 0x2e121f8c3f11791))) (q (q (w 0x198c6e749398cbe 0x1d162b087449293 0x3a0248ac65f1229 0x6646cd49518332) (w 0x273e77c8e04930b 0x1092063c1e1018d 0x7dc2d541e183c6 0x10960fb85ba83c7)) (q (w 0xdca2d5c65f1c05 0x74c00b43738d1a 0x16ee0da8ac8802f 0x3102356c0d10d59) (w 0x6f453c49e38b9e 0x38e0da80e293d7 0x2b62499c6251265 0xaf42124a238712))))) (q (q (q (q (w 0x1a560c88694884b 0x2f82360c1910d81 0x4e44d74a738b8a 0x3fc640818106e6) (w 0xc61f7803086e7 0x32040c08c490309 0x2fe41318a7e94f3 0x19a42d88a2a94ff)) (q (w 0x23044628831119e 0x3ec07a81da9063 0x2a1679885d6919f 0x6d453e82091061) (w 0x2a1444f48318662 0x20c41b683d70522 0x1cc439789ef0ef2 0x22c670804b05b2))) (q (q (w 0xcb41708d9f03b2 0x6e449680ff0662 0x3c3c66f8f1e9063 0x764045804d1062) (w 0xcc40c4892d1b3e 0x20c607f832d05c2 0x3fc0bd8cf31b05 0x3fc198883114fb)) (q (w 0x20c607f8331140a 0x3fc1be8ab31651 0x9dc7134a05925a 0x33fc4d780410096) (w 0x3fc68384d30b7e 0x325404d45bf925a 0x2a1613c8009001a 0x281454286650b7d)))) (q (q (q (w 0xd1c1a580ff125a 0x389a2dfc279069a 0x341c199837100d2 0x4f409c813514fa) (w 0x6e40da80ff0b7e 0xd341ea83470696 0x2dc010883107a6 0x3fc05b8a790392)) (q (w 0x4d424940698042 0xe646e1837b0422 0xb8c53a832d02aa 0x2dc07f80690cc6) (w 0x14143c340698042 0x9a471240b78f2e 0x7263b88e3882ab 0xeae1d58ef11b2d))) (q (q (w 0x93a1e9c2991241 0x37341ed8d0b04c6 0x35822dfc65b073a 0xd1c4d34831857e) (w 0x281466184d0934f 0xeac07f86970d0e 0xc12502c65f073a 0x37341bd804f026a)) (q (w 0x197c50282e314ea 0xc160dc80ff073a 0x35c06d8abf1a09 0x2a4a502c229001a) (w 0x2aac1f0858d17fe 0x7ec0dc818916be 0x258c78743e18042 0x197467485050976)))))) (q (q (q (q (q (w 0x100c5028333126e 0x134c26884990e32 0x3fc1f08ce71152 0x6e41d581b50312) (w 0x9e40108069060a 0x225425d87d887c3 0x21a42a4872d0e42 0x20ac24c84a519c2)) (q (w 0x6d40c480ff09a2 0x9e401083050372 0x24de03483e10cb6 0x1c843968acb1e1d) (w 0x129467484bb0a0a 0x339c45484d10932 0x9e418283e1126e 0x6d40c480ff00d2))) (q (q (w 0x3fc5b943e18042 0xcca454c9d902ca 0x22a41a38a0512d2 0x27643b681650e32) (w 0x9e41f0897b0b8a 0x840dc80ff00d2 0x23c453e8a7e87c3 0x22a607f8331159a)) (q (w 0x22a411480091409 0xeac07f834d065a 0xd344cf81b90cfe 0x84034827907c2) (w 0x9bc67e8a888757 0x245464083d907b6 0x13421f0c9a7073a 0xf8427a88a981b2)))) (q (q (q (w 0x3fc0c081850092 0x2e446cf89ae87c3 0x3fc0c081850092 0x1a1414983da91e3) (w 0xccc0a585ff0762 0x26bc57e8027094a 0x6040c2804919fa 0x196c478834b01fe)) (q (w 0xf842df875f0527 0x15a400843e181fe 0x269c4ec84f502ca 0x3fc0c081850092) (w 0xef44e888f10696 0x23c41a683e112f6 0x9e401080690756 0x1fcc62987f88043))) (q (q (w 0x50a1d5c6630cc2 0x184427b84f305ca 0x3bac14c879c87c3 0x259c1b384f58482) (w 0x207a2dfc3810d86 0xd1c68a45ff91d2 0x245608b87e88d0b 0x24de43585090fa9)) (q (w 0x37ba4b1c5130909 0x149c2a8496985c2 0x29e60c98786940b 0x1f94038818d18a9) (w 0x29f640287a1115e 0x1ea253fc12118f1 0xe5c6e24a859572 0xea46e24a898732))))) (q (q (q (q (w 0x62c53c4a91962e 0x36cc2f84a79950a 0x4443264a958cc2 0x2ace08b8a269553) (w 0x37341ed82631e29 0x77255cc9a7073a 0x17346d54ac185c2 0x2b1e10f8ac3841a)) (q (w 0xf62567c715043d 0x37544ca8ad9868e 0xa9c1568ac30ace 0x1e6477b87fa932b) (w 0x173410f4add98ae 0xf6c6b88cb89643 0x2c8e4ca820d0b9a 0x233e4678da519a5))) (q (q (w 0xa3469786150665 0x185615a85c5041a 0x2502594c18b0fb9 0x1b4038880701fe) (w 0x347453185549677 0x2e160f88e7496e7 0x2e661d682a707ad 0x3725d7c0210f35)) (q (w 0x2ffc6428c950456 0x7ec54980dd8b96 0x2ee60fd8ac28457 0x209c6ea8dc30925) (w 0x224c26b810101f2 0x198c2e685fb11ea 0x225a249cab705c6 0x135e07f81bd192a)))) (q (q (q (w 0x17ee252866109e5 0x1d2c27e89f3083e 0xe3408885b1144e 0x1f7443687fb116e) (w 0xb4c6a288aa8e97 0xe340888e350f06 0x1f6471686c312ce 0xe340888364904f)) (q (w 0x1f841e9878691eb 0x1b1c4b3898111ea 0x3ac1698f3f0d86 0x209c2528f431d82) (w 0x20ac65287f710d2 0x142455943d38d1e 0x1fcc40087cd0ff2 0x27bc612866c9793))) (q (q (w 0x315436186c70ef2 0x24dc43585b100e2 0x1f544398c8f0f22 0x11e45688b0c97c3) (w 0x324c565810113aa 0x2b46330868d0806 0x1e0c0fe8f2f0f39 0x44471a82d30656)) (q (w 0x26043618967071a 0x32943ec8e2d0d8e 0x19845e48be115a2 0x6243a581c507a6) (w 0x124c10f802109ae 0x1a9419f43d38456 0x1e0c0e286f70f3e 0x234465688031172)))))))) (q (q (q (q (q (q (q (w 0xf4c19fc8750fc6 0x87c01084d70312 0x19321e9c22b0926 0x7143d2829900e2) (w 0x22fc3cec8090222 0x237443d87e90072 0x840c484d707a6 0xf4e1158493043e)) (q (w 0x6f444b8f391595 0x3ce43fb44d781fe 0x20ac4344bf59792 0x2fdc3308be097ef) (w 0x2ff610f8bf50312 0xc94304857b09a9 0x1294612cf491e9e 0x1a3c4158ca5104e))) (q (q (w 0x1f644e787829883 0x260444e8ca51242 0x38b436186c712ce 0x31043308ad1194a) (w 0x1d2c0e28bf517fa 0x8426b83d30312 0xcfc1158493043e 0x87c010818909ae)) (q (w 0x1e7219fc22b0926 0x1fa401c88bf037a 0x8419f88dd10f6 0x8ac2498189043e) (w 0x180c1568daa867f 0x1734106832b0e2a 0x180c22a833287a7 0xd2c1ea8ac31ae2)))) (q (q (q (w 0x264410685cd07a6 0x392a19fc22b067e 0x160434744d78042 0x4dc06c866709aa) (w 0x60420c844519ba 0x38a22c0c71901fe 0x29ac696479d8572 0x29ae5e488028fd3)) (q (w 0x1d2e45f874b1171 0x2272568c68d1b65 0x44479f86c30aee 0x2f260c587b88aef) (w 0x29ac3ec88690aee 0x3ac3a58b7d114a 0xc3c778832d152a 0x9ac1df82dd175a))) (q (q (w 0x8447883d907ba 0x339457e43bf843e 0x12431880490012 0x15de07f8181030a) (w 0x3ce42c483271595 0x3cfa318c5cb0806 0x2a565358ca5063a 0x209c34686031b55)) (q (w 0x2a54075833317c2 0x209e5358ca5006e 0x273c1ed85bf1c59 0x38ba2dfc291191e) (w 0xdc4138be103fa 0x32945358a790b7e 0x19846124037914a 0x3cd2413c5f1094a))))) (q (q (q (q (w 0x2a5636189cf8ef2 0x21a454a8ae502ed 0x2c4036855109fa 0x15543f480eb0202) (w 0xe04500827103ee 0xd1c535879d07b6 0x87c010874b0696 0x209c01b88a50f3b)) (q (w 0x1d2c5b985a30c62 0x841df834b0aee 0xcfc1158493043e 0xdbc1328a00806f) (w 0x26541ee83db050e 0xdc10689910b9a 0x2ebc10f4037867e 0x1caa1b7c1c3067f))) (q (q (w 0x28142568aed0c6e 0x584099812f0f36 0xb2c136826312d2 0x841ed834b068e) (w 0xe6c1b783d9043e 0xf641a3834b1eaa 0xdc249839b06de 0x395c79c88a686df)) (q (w 0x18dc45d88b7112e 0x1fec45c879911ce 0x70c0df81b510da 0x87c01080370312) (w 0x2b64662474b86de 0x49455849699aea 0x3fc6d18181132b 0x132c5068b04952b)))) (q (q (q (w 0x181c26645878b0e 0x161e44b85870af6 0x1e9445981931ca5 0xe643d80390f96) (w 0x10e4347882b0b0d 0x82457b82310662 0x20d221cc3dd168e 0x18c42d18d5d07da)) (q (w 0x2eac1fc45879e72 0x12a419280e919de 0x18c631986091996 0x1bcc4e384e71155) (w 0x5dc27e84650d86 0x1264085816b0aaa 0x3e4306816101d2 0x2ac650280eb064a))) (q (q (w 0x2ac426a86070ae5 0x281431986310af6 0xf44165826d03ee 0x209c54a8ca5068e) (w 0x15ce347834b0b0e 0xeb479e8a7f1181 0x2ddc1fc46318702 0x3a43008cef14ff)) (q (w 0x1a3419380f91b56 0x134c53b8c889563 0x15cc0fb8a051562 0x21a431883db0596) (w 0x209c6528347112e 0x10e41a585870fee 0x3b6410f8a950042 0x8421c834b0b0e)))))) (q (q (q (q (q (w 0xa6401c4573843e 0x209c65285730f4a 0x10e41a585870fee 0xe610f8a950042) (w 0x64c1ed82911cad 0x1f143cf88ad075a 0xe443a88d1118a 0xd2c2c388270fee)) (q (w 0x87c0108439068e 0x1dc41954039952a 0x40407c83a91e96 0x3ce42c38acb07b2) (w 0xeb658b88311926 0x2c5c1ec83a91c51 0x10e41a38e288873 0xe44188b17075a))) (q (q (w 0xdc1b7874b0456 0xd2c1568714806f 0x8ae01b8bb90073 0x2c8c1ea8d7108a9) (w 0x180c24983d30666 0xe4561822b06df 0xdc10689910b9a 0x7ec06e88a2806f)) (q (w 0x25dc451422b806e 0x1bcc3a48465083e 0xeb62d882991676 0x1e721e9ca950aed) (w 0x20c41df8587104e 0xeb43d181c507a6 0x238c46d88d510f2 0xdc4258021117a)))) (q (q (q (w 0x20c4548822b0926 0xeb43d181c5165a 0x8ac24988d510f2 0x238c4258021117a) (w 0x8aa01bc03711b6 0x173401c8dab06de 0xde01b820d1322 0x8ae4268021117d)) (q (w 0x31121b7ce450f31 0x3b8446943ad868e 0x37121dfc7e510ee 0x25745a58a8915b2) (w 0x840de879a8873 0x35e44e48ca48ae7 0x299a2c3c5c500da 0x18c620f86038806))) (q (q (w 0x44c4e384e91142 0x29f445786c30a12 0x18dc47087e5100a 0x19942b9879b038a) (w 0x1d2601b802113b2 0x1d243a5c1c30f35 0x87a3a4c21f0042 0x259c1df45738ae6)) (q (w 0x201408881730d86 0xefe47087e510ee 0x1e6e201847f0ffd 0x161c1dfc637077d) (w 0xdc2b9833f038a 0x1d2c3a4821f0312 0x228a2b9c21f0042 0x1b0c4e384e90c62))))) (q (q (q (q (w 0x22c46f0811318aa 0x5ca3a4c7e70cca 0x1d2443c81110d72 0x7143f388070b0e) (w 0x8445e81c3037a 0x6242b988e31096 0xdca2b9c03713b2 0xdce2c089d903f6)) (q (w 0x2e845a586851e49 0x161c53c83be8b03 0x28021dfc5811e16 0xf7455e85e504ea) (w 0x2dac162848f0922 0xcfc1df82758b8a 0x15cc1b98ba10b02 0x35e42aa433f806e))) (q (q (w 0x3941d68f24877f 0xdc2b98ba1067e 0x14543b183f8867f 0x9d406045818a26) (w 0x160427e84390626 0x8445e88cd0aa2 0xeb46e240c1806e 0xcfc40380c101ca)) (q (w 0x2e842b98373043e 0x1c462a40c1806e 0xcfe43587d50f22 0x1c9455f849917ad) (w 0x27cc62986f7112e 0x8ac3ee88b7114e 0x3fc0de81b510da 0xdba1b9c21f0042)))) (q (q (q (w 0x1bdc44b86a51212 0x1f7445b88a718a6 0x84436822b0ff6 0xdbe1b98189043e) (w 0x1a9420f86031d9d 0x366428486f712ca 0x1fe4120838d0756 0x1fcc3e688091002)) (q (w 0x13a431888688757 0xcfc08986c3138e 0x21ec43589370faa 0x1b640008200867f) (w 0x60ea86cd1256 0x42af856303c9 0xa0412d82f3042e 0x9044908a0306ce))) (q (q (w 0x16d439a86e88003 0x8ec21e82ff05ae 0x54406f86730ce2 0x23d4284836702a6) (w 0x235c3f087c3071a 0x1f6a0f2c00101bf 0x79445988ab0f06 0x28c43bc898115ca)) (q (w 0x1b0c36386bb12ce 0xeac0f2c33f1c5a 0xc4c1b781c50b0e 0x62410f85eb0ba2) (w 0x2604000421786e6 0x1b0c36389671462 0x4840388e450003 0x1fec45b88a70f32))))))) (q (q (q (q (q (q (w 0x85c0e181bf10da 0x17ac189818906e6 0x2f4210bc21f0042 0x12407289af1baa) (w 0x6141a385770246 0x13c407f88f10302 0x2b74722423b8b8a 0x225c35289090f32)) (q (w 0x22dc4538c530dee 0x21b411587fb0fba 0xeaa115c21f0042 0x1f343d48789033e) (w 0x96c53c81e484b7 0xc4c11582750b0e 0x87c27885eb0ba2 0x27642e285f1042e))) (q (q (w 0x6090800083cb 0x5dc0758c951c51 0x20741df81210002 0x21c44b488c11c82) (w 0x8ec0f280e5075a 0x17c410f8021042e 0x17144ec849309e2 0xdc18980c10bd6)) (q (w 0x3061a58b848003 0x2f4404c80ff1689 0x303a0bbc1fb190a 0x76c04c81e58952) (w 0x2ac0bb8615119e 0x9141328d3507b6 0x1c541a38cc102aa 0x33341468d710072)))) (q (q (q (w 0xad42e48d9d041a 0x2402000c0370002 0xde1ce865f1126 0x193201cc51707c1) (w 0x1f9c3d181111676 0xe20bbc21f1442 0x5da01cc65b094a 0x87c46d87a30532)) (q (w 0x1f340cf878882ef 0xa1a10bca79150a 0xdc000422b84b2 0x11542fe84d4806f) (w 0x336c182838b0af6 0x37341bd804f049e 0x197c566803705c6 0x87a01bc001073a))) (q (q (w 0x172c44b423b89ae 0x87c010823b0eda 0xd2c55c423b8002 0xe741ed83d90b56) (w 0x3b643264259934e 0x2aa212dcca51956 0x18dc55587e50532 0x904791817716be)) (q (w 0x5de37a821f194a 0x6240fd80dd10d2 0x8ec0de81c50386 0x6f43fb4275806e) (w 0x14422a84d485e7 0xe427b84f30af6 0xe632d84a50a2e 0x624120825b05e5))))) (q (q (q (q (w 0x22740de81c50386 0x9d432d882b10d2 0x8ec0008037043e 0x176c7898e26806f) (w 0x96e3718001134e 0x38da13ac52d0aa1 0x85c0bb42f3875e 0x21a413a8e2705e6)) (q (w 0x7ec37180dd04b6 0xdc12c89a70476 0x3d0466e41778002 0x96e07f82930952) (w 0x193213ac65b17ed 0x9043fb85bf15ca 0xe410b889d194a 0x87c3b6825b04ea))) (q (q (w 0x8ec415803704b2 0xe600081770cb6 0x154c1ed855b0d11 0x38a212cc52d0762) (w 0x96401c883105e6 0x269c0bb865b1056 0xde000823b006e 0x2b340fd80c11585)) (q (w 0x401b85cd0eda 0x2a4c2e2879a806f 0x7ec11d81bd038a 0x401b85c50eda) (w 0x27447358e408073 0x87c0108039134e 0x15a42e2876d1742 0x44ec81650b2a)))) (q (q (q (w 0x3e44d44039806e 0xa3401481eb0183 0x3654660858b1ae2 0x15a401c82b5041a) (w 0x1db40b28ba103f6 0x401b85c513b2 0xe61708e06806f 0x1c5417082d9196d)) (q (w 0x1f220b2c20d0656 0x16443fa4177832e 0x6b43c9423b8966 0x96e0d98b5a84b3) (w 0x9d60ef89490261 0xa4e19980db174d 0x197c1be83a51c35 0xbfe23e845c85e7))) (q (q (w 0xbce17982491c35 0xc161fd897d07f1 0xcfe09c812f0f99 0xd1e09a81270e9d) (w 0x25621a5c705122d 0x19241a5436f868a 0xa5c2a48a350e6e 0xdce35189168697)) (q (w 0xa5c323864b0bb2 0xefe12c87b48717 0x33da1f0cec30fe9 0x127c3064439826e) (w 0x7a40f6835c887b 0x6743e6447d8262 0x1fda1f0c3e10352 0x13da259c87d033a)))))) (q (q (q (q (q (w 0x22449644d78a46 0x131e26381688abf 0x190a2b9c0790d25 0x80c14345778712) (w 0x116a2c0c5c90562 0x4ec21c458788ea 0x35c06c86108873 0x6c40d787848b2b)) (q (w 0x135e32e84d68b57 0x1bdc1e4850706c9 0x90461345078e06 0x16fe0db81848b6b) (w 0x176e2e7809518e1 0x10f2301c42b09f1 0x134230443d8c4a 0x32d44c6800e8c2b))) (q (q (w 0x18c61728d508c4b 0x192609f82e11271 0x1f62215c42b09e5 0xa2c4f44673871a) (w 0xfc424a46858522 0x15a42b585e087e3 0x178609d86028ad7 0x307a301c5c30bc9)) (q (w 0x22543ec88690a12 0x1a8e35383668d27 0x1a9648b82971285 0x1f4462d81df1909) (w 0x115451f46b98806 0x2a8a36cc1fb03be 0xa5c2ea442b8856 0x1a4e75c86928dc7)))) (q (q (q (w 0x360c17181391349 0x18142bc83328dd3 0x3a7a37ac4d109a6 0x111420c4735923a) (w 0x1d261528b608833 0x20d23a5c1fb01b9 0x1e123c1c9770882 0x3f45a0479b834a)) (q (w 0x1ffe0d087c08f3b 0x19841f984a31545 0x6840d587868947 0x1d7e07b875e903b) (w 0x36aa3cdc79b0f4d 0x28ea413c1d903d2 0x6ac009484b8726 0x2392438c7ad109b))) (q (q (w 0x184c4ff48939912 0x22de32c8651066a 0x127c32a89310c1d 0x212c43d48cf8c42) (w 0x23c63ea887310ea 0x164c2a182251a55 0x130c30745439c7a 0x6f42a84901897a)) (q (w 0x24de25e8b0c9213 0x2d8249cc0fd1895 0x42c1b24943866e 0x256609c8a829293) (w 0x219442f8b1b109d 0x259667d83d892bb 0x238c43c8a21184d 0xa4414789698c72))))) (q (q (q (q (w 0x25f653785e50af2 0x3b52342c68d0d09 0xf3437e872109ce 0xc4c19d897d0d0a) (w 0x214a4bec68d09fa 0x196c3468a6f0dea 0x1c842738894931b 0xcd41e689a58dfa)) (q (w 0x26344298685065a 0x134c33184fd12fa 0x14ec1fa86050932 0x1a1632d84d1097a) (w 0x21f24bec9db043d 0x3a641e246858d0a 0x221a4c6c9a5122e 0x1f5c442888d144e))) (q (q (w 0x87c350898d10ce 0x194419a857914c2 0x2bc43428aff0caa 0x17e40a5853b009e) (w 0x134c24c84a9097a 0x6f40bd817909a2 0x15540c481b70376 0x198c32d868d09fa)) (q (w 0x3dc25046858216 0x269e686814b134b 0xe244f4810f1189 0x1d644b6848b091a) (w 0x7a463881ed03d6 0x3f40bf8983102a 0xa44c1448b88ca 0x163c269818513a3)))) (q (q (q (w 0x269c29381230916 0x122e223854d09fa 0x215442787690fa5 0x1bbc3788321138a) (w 0xc4416983cd0dfa 0x28bc147800f03fa 0x124027800d167a 0x17441e181250776)) (q (w 0xc444b488528623 0xa543ca43118216 0xc86148828b043e 0xc441ddc81d0f35) (w 0x13c09284910642 0x12e41e183570092 0x2884120890a8623 0x15fc1abc28f043e))) (q (q (w 0xd941b382d31202 0x1bc43bc88f113ba 0x13f41e686fd0dfe 0x1bbe331865b0d1a) (w 0xa2c10f8297105d 0x28241e347698522 0x6843ea479b93ba 0xd5c1b348f18f66)) (q (w 0x1bf448086f10afe 0x27743cd83c705a6 0xc443b486ef11e2 0x3ac07f84cd0972) (w 0x6141fb84bd098a 0x13c0248d0d0cea 0x196c346848b024a 0x1a142a6810b0cc6))))))))) (q (q (q (q (q (q (q (q (w 0x205c1ac83d88623 0x3fc07e81e903da 0x27442694357830a 0x56c1ab86ad0b1e) (w 0x5b44d385270246 0x21421abc4470a9a 0x289c3f343598676 0x122e46a88e311b6)) (q (w 0x21743e98a2710bd 0x122c31c84c590ca 0x163e07f89888917 0xc441ab8049030a) (w 0x1a142a686630cb6 0x19442fc84cc8623 0x233a1abc4170822 0x1344266857101fe))) (q (q (w 0x269c25e8651001a 0xd5c61683f90cea 0x153422383110dda 0xc46331865b0d0a) (w 0x45c10f83210b69 0x31c440b875912da 0x31d440a81db0e9e 0x6240be80f701fa)) (q (w 0x204431c87508643 0x134c0c384a90052 0x196c346832109a2 0x34044d743578cc6) (w 0xd5a2dac0ff0f1a 0xd5e2da81bb037a 0x1a1663181df1201 0x60468680f701fa)))) (q (q (q (w 0x7b41aa46ef8cb6 0x17e40148655151a 0x134426981870952 0x6ec0de83570642) (w 0x198c32d868d0dde 0x260a014c3110b6a 0x3dc07e81d9153e 0x149c29585550302)) (q (w 0xc443468029036e 0xc8648a88b28053 0x21d21abc441085d 0x1e4443d87d51846) (w 0x3b7a217c86b10e6 0x23f437889211216 0x3bd44ee83c50dfa 0xa442f28a38878b))) (q (q (w 0xf164db84b9078a 0x219c43f8bd70fad 0x23f44e386fd079a 0x7f4350827f0dbe) (w 0xcb41998a6f066a 0xfd457883c50dea 0x181403680050a76 0x61c4d88499097a)) (q (w 0x1a3427e858f09a2 0x196c68d8a830cc6 0xf160de854d0312 0x15341fac65b00dd) (w 0xc4401483c50dda 0x28bc13682d08883 0xd9a2dac0550516 0x1fac45546ef943a))))) (q (q (q (q (w 0x8e474e86ee8ed3 0x54a2dac9dd0b6a 0x90402a87e100ae 0x15e4ee86ef0472) (w 0x45c3f08a3b0fc5 0x1de402b83210ed2 0x27a41e386ff0d76 0x2a0c4ee85b5000a)) (q (w 0x214c6368a83085e 0x198c34684fd0882 0x62432d8d1b06ae 0x21f41888029037a) (w 0x3a742174057837a 0x2acc4434321931a 0x21fc3eb8885111a 0xcd4350832110ce))) (q (q (w 0x12642fc865515fe 0x5f404484d1000a 0x2a0c33184fd00ae 0x6f40c4865b1a36) (w 0x15e1888029078a 0x13442fc86f50ca1 0xc441e2805701fe 0x2c544c440578052)) (q (w 0x604686849501fe 0x346c02b855514ee 0xc440148a830cb6 0xc8644d848480af) (w 0x22941e2c4e70ed1 0x160a217c779138e 0x105c20884cd0c02 0xc842dac4950883)))) (q (q (q (w 0x6dc293852b0aaa 0xc440148a8300ae 0x15e462d40298d1a 0x15ac037898880af) (w 0xc462a6865b0d1a 0x2b943618d911d45 0x22940c4899d0842 0x24042ae86330c6a)) (q (w 0x13440758c630c1e 0x356c0ec84a90afe 0x1a3427e8a1518b6 0x1e6e33180290cb6) (w 0x87c4ce8ae50915 0xa432d84fd0f36 0x874367448b8622 0xbec12a85650e36))) (q (q (w 0x19c4258849b177e 0x75445282558792 0x1bf41b283670192 0x23ac4b38779085e) (w 0x26745728e2d0d86 0x198c77a85eb13ba 0x169c04c41d58cb6 0x1b40ea89b7038a)) (q (w 0x198c27e8ef50916 0x75618881890052 0x309c245c2411139 0x3bac19b86ee8937) (w 0x131424d82970f8a 0x285410f8a6b15ca 0x62434688b700ae 0xd9a24dc8a513ba)))))) (q (q (q (q (q (w 0x108436189670ce6 0x3ac11c84b195ca 0x12a41ea84d10516 0x356c02b81d90cb2) (w 0x624331868d142a 0xc7618e8e2c80af 0xa04258831b06d1 0x259c4c0831d09ea)) (q (w 0x131471686c30d8e 0x2b9402b821f194a 0x198c0c4865b0fee 0x126c43e81c5114a) (w 0x95202bc6630cb6 0x10bc1b281d30192 0x1de44b389dd06ce 0x95636188eb0dfa))) (q (q (w 0xc6e3fb8ae51c5a 0x2640e2887d114a 0x17ac02b806d0b4e 0x75443481890cb6) (w 0x198c01484fd0622 0x8e43b2853a80af 0x349c37784bd03ab 0x27744ce8ae50972)) (q (w 0x3433181890cb6 0x98c15a824c8623 0x14ec57887650bca 0x342a68d27097a) (w 0x93418889b6849b 0x936331865b0d1a 0x23ac3bc86fd1421 0x27744ce8e2d0d86)))) (q (q (q (w 0x35c2188c65b0d1a 0x27426982b50af2 0x1c34681c50206 0xc44452431d801a) (w 0x934036831d136e 0x15ac537818909fa 0x9362a6865b0d1a 0xc46346856b07e9)) (q (w 0x1534188824d1de9 0x93602b86630052 0x2892188c42f0dfd 0xc764e3842f09ce) (w 0x1bc439287770789 0x19cc1b4c3670dee 0x12f429d87650472 0x196c27e8d270932))) (q (q (w 0x1fdc572800d0cc6 0xc7424c8d26878b 0xf140368e2d0d86 0x196c27e87f715ca) (w 0xda218ec00d0312 0x75624c84bd03aa 0x21a432d831d1149 0xa43318057049a)) (q (w 0x936080881a80af 0x13444d7860516fd 0x22aa126c78d049a 0x2b9410f824101be) (w 0x15cc4bf81c681bf 0x1aec4b3877901be 0x108425886c30472 0x17ac37a80eb0fee))))) (q (q (q (q (w 0x934189865b0d1a 0x71a06fc5d10312 0x37c452431d9626 0x196c346856b14de) (w 0x37e01480570a9a 0x108407581d509a1 0x277418d806d04aa 0x198c32d85eb09fa)) (q (w 0xda0eac7f715ca 0x9340ea887d1e6e 0xa406f88a50312 0x198c43480570cb6) (w 0xeac24584b080af 0x37e24886630cb6 0x26450a857f1201 0x756331868d18c6))) (q (q (w 0x87c0ea800d1a4d 0x29dc1fb8a5301be 0x346c24884d101d6 0x196c68684bd099a) (w 0x75601480570aaa 0x9360cc818f0f0d 0x1244014821703a9 0x196c45280570aaa)) (q (w 0x1b0c3bc869283ab 0x95645287f70842 0x3a8c18dcbc90fed 0x196c33180eb04aa) (w 0x233c069890086d3 0x133433186510ae2 0xda21d5c4bd09a2 0xeac268802903aa)))) (q (q (q (w 0x15c6868675097a 0x2efc43e41d58cb6 0xa1c37e8291056a 0x87c4758239041a) (w 0x1fdc06f84210962 0x229433188690d1a 0x37e32d8491042e 0x37c12a831b0fb1)) (q (w 0x1344075886903aa 0x15c2aa8d0d097a 0x15e01486630cb6 0x37e2b587631859) (w 0x15c32d868d0a9a 0x95631c88cc83ab 0x121418dc85b0dda 0x15c29381d50aaa))) (q (q (w 0xce41528a2283ab 0x3ae444f879510fa 0xda631c88d48673 0xffc266860116d9) (w 0x13f444d8c2d0672 0x15c0e181c10d1a 0x48427341d583aa 0xeae34684408673)) (q (w 0x15541d5831b1859 0x196c452805703aa 0xce20eac66310d2 0x37a18dc8f70e46) (w 0x288a06fc5270642 0x21f43dc82a5068a 0x3ae444f87951146 0x288c19a871c8643))))))) (q (q (q (q (q (q (w 0x1e5443e8389054a 0x1fdc75c889f112a 0x13f40c481c30382 0xa402b80df03aa) (w 0x16d2014c68d0cb6 0x226c69641d58d1a 0x149c014855503aa 0x196c02b80df0a56)) (q (w 0x21a432d88a50d1a 0x29cc45140298cc6 0x21f43dc8389170e 0x15e01484fd112e) (w 0x1c0c4ab8f1f1371 0x1be437f40df977e 0x12e406f83c90522 0x1bd206fc9b70712))) (q (q (w 0x1a3406f81d581fe 0x15ac537806f0cb6 0x14dc0da868d09fa 0x37e0c4865b0052) (w 0x37c1d5c0311e51 0x196c01485370366 0x21f40d8805681bf 0xf1601488970f2a)) (q (w 0x26221b4c36910b9 0x15ac537806f03aa 0x1ee20eac65b0d1a 0xb1430143d5970e) (w 0x90418b43f581ca 0x134407b8684862f 0x14cc01884bd11d2 0x37c49c81d5088e)))) (q (q (q (w 0x229432d80290a6e 0xa40e680df8cb6 0xfde037890283ab 0x17e4217cb13006d) (w 0x3ac07884d110a6 0x225c3fb87b907ee 0x15ac06f80290cc6 0x6240ea865b0d1a)) (q (w 0x75632d80290756 0x227444a89450f29 0xad410f88970fee 0x39443fd43f78522) (w 0x1792220cf2d0f7a 0xf1407285c307ee 0xeac06f853703aa 0x229432d868d0052))) (q (q (w 0x12cc44b40e58cb6 0x37c014805703ab 0x111c480898280af 0x37540078b6f0ee2) (w 0x8d41fa80110016 0x36744c385c3199e 0xb1458b8b75037e 0x229206fc65b0d1a)) (q (w 0x14dc07280df00ae 0xf2202bc65b0052 0x3cd43c0870518da 0x37e43e88530712) (w 0x225c43e81b10f29 0x394474881a81cb 0xc821d5c1891272 0x76447486f50ca2))))) (q (q (q (q (w 0x18142fc83331ab6 0xeac06f80ff09a2 0x15c29b84fd0ebe 0x24aa06fc0290cb6) (w 0xa6c1788319018a 0xf2447b8365043a 0x1c1436586a7177e 0x4841c48f350f02)) (q (w 0x226444f889510fa 0x196c2f5821d8fee 0x15c27e80df03aa 0x37e32d88a50052) (w 0x87c0368ed90de5 0x23a436a8ca319c2 0x227444f881b024a 0x6d414dc939112e))) (q (q (w 0x126419c43ab8ebe 0x3ac39684d10e42 0x4721e2c0bf0a8e 0x384471483f58752) (w 0x38a21fbc6391146 0xfdc42983ad1062 0xf146708b17037e 0xeac44b87f7112a)) (q (w 0xeb632d853709fa 0x1ee214dc75f0535 0x225c14d87f7032e 0x196c29b83ad0312) (w 0xa402b80df114a 0xa633188690cb6 0x1fd202bc95f1775 0x37e3eb87b50316)))) (q (q (q (w 0x1e9a14dc241043d 0xdc4c443ad832a 0x21fc1c48768878b 0x22940ea821c87ef) (w 0x126e31c884e843b 0x87a258c0fd18c5 0x121403744b38556 0xa44ec406f962a)) (q (w 0x1be376806e898b 0x13d66aa80f111dd 0x14ca2a6c0290d1d 0x2bfa2b2c3ed07de) (w 0x6ac3cc456b8c46 0x347a2b9c5ab0f7a 0x190c45142c18582 0x24fc5dd457f912e))) (q (q (w 0x261c72045ab86ca 0x170e2cf8aea8b6b 0x180e43e83891e69 0x214c1e981bb0641) (w 0xd7c3fb88a30c72 0x18164f28a7e8643 0xc8626284fd0641 0x24ac26182ef0c69)) (q (w 0xb4c06484990c1a 0xd9c1b28339047e 0x1c1435387211726 0xe2431c87810eee) (w 0x227443e88a30c06 0x17ac27e8899113e 0x6543c242ef8242 0x18d64c8821e8c07)))))) (q (q (q (q (q (w 0x131401482ef0641 0x2efc4c889e885df 0xd7c1e981890376 0x6541a28bba8643) (w 0x3b5419087f90f76 0xfdc45887810e0a 0xa427e82ef10fe 0xf4c42942ef898a)) (q (w 0x228c2bf86390312 0xe241af85eb043a 0x1314177887d09fa 0x12a4174421d878a) (w 0x1ee40cb8f0e85d3 0x1942177c8970fee 0x149c29586ed1aa6 0x227c779889c8643))) (q (q (w 0x288c19a8b2a87a7 0x3ae444f887d052e 0x21f21fbc991043e 0xa427e83f70712) (w 0x1daa1fbc21d098a 0x27402a457f81a6 0x208c2b7865080ab 0x17f45e046738986)) (q (w 0x19d62cc83ff1bfe 0x14ec1fc86050642 0x155437689910ce6 0xfdc34781bd160e) (w 0x14da339c029043a 0xfdc26286730756 0x26441e9821e8757 0x13146cc802909fa)))) (q (q (q (w 0x19d42aa43d38756 0x70c61683210c0a 0x26441e985270a56 0x8741fb86ed0052) (w 0x904351878087a7 0x1fdc44e8f350242 0x111c2278c468ce7 0x87c27e86728ceb)) (q (w 0x1822339c0291322 0x19b2342c6510ae2 0x1a1430986939d72 0x1de419c8499099a) (w 0x329448f86c3138e 0x87c0c481bf0fee 0x3c403346a39322 0x1fdc44e87b910a6))) (q (q (w 0x21042f588971132 0x87c33983810d46 0x14dc01484fd1322 0x19ce690880280cf) (w 0xfdc26283d300cd 0xba2033c3ab043a 0x1954304860b06a2 0x29644f3421d9626)) (q (w 0x227c75c879519c2 0x297c68f42e9912e 0x1a14266435386a6 0xf4e25e84c30757) (w 0x2db2033c0671129 0xfde32c8bc10b9a 0xeb2033c0671149 0x368c22243ad831e))))) (q (q (q (q (w 0x1b3e01b89b88d47 0x1bba37acb171c51 0xe1c0d083450482 0x3a743ec87b9113a) (w 0x18d4377c87d1146 0x1bde03380290a5a 0x1be644a831b0fed 0x159c0f985691749)) (q (w 0x157c02789da83e7 0x206c10f89ad1312 0x1bbe3af8b9f0dde 0x2cc41ff858f09a5) (w 0x18e43e4458f9136 0x19c2c786ee8e37 0x1f641c383d48b1f 0xf5644b887d1146))) (q (q (w 0x22043ee818f0ff5 0x13f41ea43e187c2 0x34c30843d58dee 0x2cc2308c4d118ca) (w 0x13f444d86f9126a 0x14c429786050932 0x1fea297c02900ce 0x8ec298c8811966)) (q (w 0x163c37b852f0ddf 0x40420043d587aa 0x14be2cc89788803 0x163e30f86510dda) (w 0xd5237bc0ff164d 0x24c421e8c8d0612 0x2a34328899f0dee 0x7aa37bc75f0c3e)))) (q (q (q (w 0x2ec44c8867500aa 0x24f422781cb06aa 0x323418483b704d6 0xeac25484bd0a6a) (w 0x19444cf8357151a 0x163c37b81470c3e 0xd7c014806707aa 0x1542cc8b3080ab)) (q (w 0xf5430f86510dda 0x2cdc55a405580ce 0x15cc1df8880828f 0xefe1e2805486af) (w 0x15c41fc84bd0999 0x3b4c688844d0b32 0x1bb43288a8d043a 0xa402a83bf0c3e))) (q (q (w 0x221a02ac06706be 0xafc68f40679236 0x20bc4258ea2843b 0x1bfc3bc8eef06d2) (w 0xefe4db84b90792 0x26dc60e86391d5d 0xefe0c484fd077e 0xd145528b330dfd)) (q (w 0x1f8c3e288031d36 0x273c37f43d591b6 0x21f41ea82970796 0x28c6e643d5914a) (w 0x9d437483d50702 0xefc3c68bb105c6 0x1429d8d0d0312 0x13f402a88691322)))))))) (q (q (q (q (q (q (w 0x28e68d85370052 0x320420c80ff16fd 0x1eb44ac878484eb 0x20721dfc1a1034a) (w 0x1e9c3a7833f1506 0x1f3219fc16d077e 0xeea1dfc7a90342 0xcfc07e818500fa)) (q (w 0xeb41df433f9902 0x131405140df81be 0xeb674188a48147 0xefe266857b0a99) (w 0xa405184bd1046 0xf560d087ba8147 0xa44226c3350e29 0x141e583c91daa))) (q (q (w 0x1c1429b8d1b16c6 0x1f6c1c987690f02 0x22b427e887f1166 0x21fc3ed84c507aa) (w 0x424d40a38146 0x6051805510f2 0x28c00084931311 0x28e0898be88003)) (q (w 0xf563ec8c550fed 0x1be000806f0a6d 0x214c3ca83371845 0x1f6444e889f0f72) (w 0x26ba227c8a510fa 0x113c249c0ff0dd2 0x6ec3af8b9f10d2 0xeb458c83d4889f)))) (q (q (q (w 0x2294652887d1d72 0xeb408984f48937 0x1f643dc87f710a6 0x9ac6e6454d90fa) (w 0x3a54024804f151e 0x2ec473e8035028a 0x2f545e782e30f1a 0x113c434849b0a9a)) (q (w 0x15427e8991000a 0x62403786ed1a36 0x14dc00083d30a76 0x257c5b140358052) (w 0xe4c4258005089f 0x21fc45588ad1322 0x13f401a88b30fb6 0x1bc29b8d1b0052))) (q (q (w 0x11bc3a240358312 0x19b452285d505fa 0x1de44f781ff1a32 0x1b1c4a3823d138e) (w 0x44c078864d0d86 0x214c76c879507aa 0x3ae444f87b90fee 0x329440c87d9113a)) (q (w 0xd3426d41ff8312 0x18fc452886903fe 0x7144c88005112a 0x14ec6868035160e) (w 0xa427e806f07a6 0x14dc0008d1b00aa 0x17140f7815c8003 0xd65c78b3e800b))))) (q (q (q (q (w 0x1dea037c20f186d 0x40453a415d924a 0x4ac0ed41ff8422 0x8f66e68bf3009e) (w 0xbf6293852b0c09 0x329413e89cf0dbd 0xb2411989fb0d42 0xdfc00782391ba2)) (q (w 0xe7c1d1815f043e 0x1b6411e812f0702 0x134c4c481ff01fe 0x30b417e83ff0c0e) (w 0xbf64c884fd0ace 0x7fc3b3855d0479 0xbf617e83d39312 0x21f21eac12b03bd))) (q (q (w 0x1a843a08ca50dba 0x8cc11c89fb043e 0x29ec6ea82750592 0xe8c0af86d91736) (w 0x15f41c0815b073e 0x7fc55b823d0af6 0xbf44c8898905c6 0x15400084c510d2)) (q (w 0xa443483d30052 0xfda13ac00100aa 0x17f4616859907fe 0x14ac19086050dda) (w 0x3ae42d442c98a4e 0xde217ec8a5113a 0xc86492812b03b6 0x81201acb8f006a)))) (q (q (q (w 0xa44c842058b9a 0x6bc5bd8b1087a7 0x21f444f88530f72 0x4bc1ea43f7912e) (w 0x1de425b43d586f6 0x75458884dd0dfe 0x227c42987b907ee 0x223c452887d1d72)) (q (w 0x2e7c1fbc8971132 0x7fc10f863f09fa 0x181c299843507aa 0x21a42f583bf097a) (w 0x413a82c907a6 0xefe02a84c50052 0x6bc0c088e91905 0x1c146708b6303aa))) (q (q (w 0x3cd414b8781021e 0x21f444e889f1076 0x13f4087c897114a 0x3854104832a83ab) (w 0xe040ea43d585c6 0xb241df815f02b6 0x9d426280290002 0x256c58841d587a6)) (q (w 0x6cc3dc818919c2 0xefe44f812718ba 0x11be097812b1035 0xfda227c44f1475) (w 0x18fc2f58853077e 0xefe41d887d112e 0xefe1df81ff0479 0xe040ad815f021d)))))) (q (q (q (w 0x43e16484fd077e 0x43a0adc12f0641 0x572087c869086a 0x43c299415f82b6) (w 0xb241e981d51046 0x402a802904ea 0xd6c6c7410f898a 0x75611685270aaa)) (q (w 0xf640ea825510b5 0x264477a839b07b6 0x2c2a0eac1c3006e 0x83c2c485a3055a) (w 0x21a41cd8035080e 0x1a477a40358b9a 0x2622034c86d043e 0xd4034839b047a))) (q (q (w 0x15426281d50aca 0x956000810f0052 0x15403481ff1311 0x40ea8565006a) (w 0xa402a84c5021e 0xba4452403584aa 0x5840c481bf00d3 0xb9c1bd804505be)) (q (w 0xe6c0ad815f06fa 0x6fc77f896482b7 0x1fdc3dc819700d2 0x56c1cd88971136) (w 0x21a44c88b5109fa 0x43c01a88950592 0x131400080550052 0x3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135040711592984782),(1,36271648783038509220282407),(2,138554639777961),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,24846642993039092099235815724867576661325478240270),(13,91284746309640615218200616),(16,106115153797167),(17,7674741838959682371724),(20,1130537111965614286),(24,1008923428546789520),(27,16644579511),(28,102816686727315),(29,20771479611373918284407259527203119136),(42,1094496220117319739),(43,14056981969858187427872),(51,8855301932278463569979),(53,544755279439118145865691332752),(55,1071953480082661511),(64,936862535503716487),(78,927837191354318991),(79,132505044336841),(81,10551947467966604615705),(88,53198934889708114599313542),(91,8043483056850581823504),(95,309514329630138465305336471574),(96,12282282131),(99,299613830707999702000601530415),(102,8117414157133615882380),(110,1117025764602822863),(111,105563720744993),(113,7121258451406152687760),(114,1008919579114733601),(121,163424406938721689829441093638),(132,986376289995858059),(134,123615100178952994481725446),(138,9335174031210079281335),(140,117570471193471488694116358),(142,1121502422705283232),(150,986401578629161094),(152,828762946549137542),(161,7490215850328657715346),(163,160950341171361675045633237014),(164,1026944424327389391),(170,1067478468093370536),(174,75566829685802944427016326),(176,56826155070416369027793036),(178,8412584595156324769967),(183,914318695957930123),(187,1116958684795379743),(211,85771571437601),(228,76472970675220451356410024),(235,23757471843),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,13578425000094364835885),(241,75264524673627467636146349),(242,133604555808915),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(249,130857253126318),(253,1982691),(255,133603213631623),(256,1324087979945549830),(258,136904365695145),(265,819750800968704134),(267,86871888756769),(269,1621361843598065703),(270,1121502421430042769),(271,1425454),(272,16616688727486171559200521059907477510),(276,1089973376486105234),(277,8781487945385206186150),(279,7121294492848293650486),(283,15637487750),(285,105563720261665),(286,75566829690313692826280070),(294,702640711069343775),(295,95669055742090),(296,614090197656203182337657528486),(300,7084198295981418356761),(301,6752224489640446550161),(302,212523165492200682788326650029407069528578917757329434),(304,9298276025712023183453),(329,8929174493463661822102),(333,95664692748331),(336,153824247165813226898073070772647151149090),(352,1121528811319795872),(358,1080969475564880016),(359,864792845495992497),(363,11289920813158069854226),(373,56826413423925238221193362),(374,1117027414004367540),(375,12987624843758240251996),(377,76472970648196653763477643),(380,819690869933482001),(381,114859759342597481028821024),(382,13356577748427033296938),(383,7637861884154690543758),(385,824246703410520199),(386,76472970792327787375550618),(392,6511277477095578922831610944913434),(395,37782879758955350617096239),(397,27808651527885493341773846),(398,75264635106365889485963408),(412,12765561280206010277919),(413,136352327213111),(415,68008977156269820472729633),(419,6899798441129537486876),(421,299615645240530850851462701088),(425,136902151053472),(427,123158188392481),(428,1116998272918487097),(436,16644489322),(439,106692168201999357554458649),(441,13614206068893428342816),(442,8781492448434473623694),(453,36574175408367542557073440),(469,1126036812416835794),(470,1135020366264541245),(473,9335178535359059763357),(477,85771571175457),(478,16980533489),(482,16644686017),(487,2535600816705977672617048215519264),(490,75264598411050421000175785),(495,896368328807712184897381171210),(496,1008911880251736097),(497,136355885244595),(499,2434178864865653355518960026845218),(501,14794739153262386675778),(504,623997044361407779714067169424),(506,1121502422235349149),(512,13490380935),(514,9335079442422691332250),(522,1121528814340014256),(524,6752292045284460085382),(525,932341339932188702),(528,86446239585456102966550550),(529,12765628834200420605963),(530,9187564047073665196177),(531,16242040998),(533,9224362949183415107723),(535,16376144055),(540,986388934379659398),(542,1139548160987406514),(544,123155906691105),(545,1085487370924056752),(546,824246703410528401),(550,100617126535225),(551,309519165923766780676683456544),(554,124806851911818),(555,136905573720233),(556,708167595791243854139286085654),(567,927844338112880774),(570,1085492868750647503),(571,8043618171433854951451),(573,1139516821147566234),(574,9150449852303505703046),(578,1085492869623087313),(580,1085492868750647441),(581,113253657468971),(583,132504641470609),(585,75566829685807892564951174),(592,14295416979),(593,1094495670428672206),(600,98416962232458),(601,132503030833198),(603,517249969341432039186687935647780430217282),(604,136351656190009),(605,12765583798204147130397),(611,74054823978158554413744268),(619,1139531116342124698),(624,297135835857880420980431011864),(630,139104932528309),(631,16643940376),(632,1135039613222002857),(634,19647258425742143007178777),(643,1059731987518848873676346228762),(648,2515266406971510306941989988876316),(654,8412710713539419504797),(655,1139536064883155144),(656,1026942225773822109),(663,9335174025712655671517),(664,1008911880251244577),(668,12987016787981636993041),(672,1094495670428213395),(673,76171514199768712611283118),(677,8892402627795620307104),(685,15906513073),(686,136355885326525),(687,824254949747802251),(690,1135030266232520905),(693,136905507086517),(697,123154966519841),(699,37783396411922745173434400),(703,102266997989527),(704,1085468127255675049),(707,72846562308897770688823494),(711,1139547611231690973),(712,86867928686625),(714,1126033512673271955),(723,1171591),(725,309504657079788838461712367642),(730,67706967134359789363265632),(733,986394431937814670),(735,1013397337870090382),(736,131957301805228),(737,136905372393641),(745,111234162421339913628229664),(749,7637740263871517638790),(750,7121280982050149761170),(752,9224362949183079178379),(753,1099011913835569335),(756,1085495067303846033),(760,16309403867),(765,133605428519114),(767,67705712670180088998838368),(769,648554082684100624),(770,1126033511734198476),(776,9224466535823135162550),(778,8781587041621317828747),(781,1071980968410489001),(782,932347937874485393),(786,589328374592813001318297878667),(790,134706416533711),(791,136349106462736),(792,1126033512673501331),(793,1135043461982617785),(794,2048046),(798,2434171422716610500231499920662534),(801,37783396411922745173442592),(804,76472638606803327394144394),(806,14508844018487257410519054),(809,1121529913448792245),(820,810742502202245148),(825,1080950780377014302),(827,14020088509750865256508),(828,1026919682631073959),(829,747787723374943879019815632943),(831,139104932995265),(832,134706416558269),(834,9224493567318718824647),(840,14351864145614343323654),(841,14020606473187915366492),(842,3579078226246335963158),(843,1117027414004105366),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,1080969473349263407),(849,824246703410618513),(850,34154552733070276633559054),(851,3547451),(852,3121439),(853,1071958978312134825),(854,85222285762590),(855,3350797),(856,3481873),(857,111526358554691710335696904),(858,3547409),(859,1089970077414260850),(860,13892665478),(861,3416349),(862,1139547611231649980),(863,3547421),(864,3579078221848289452046),(866,9335178535360401998001),(868,1121529910227468455),(869,3547423),(870,14499591230488700059682),(871,136354475810912),(872,11585037196439035723823),(873,297140067504077441804152619062),(874,788217906391629963),(875,50180385215554181418736295569766285346),(880,240187872860692005465337618449),(881,13577312604388730609711),(882,132506319249577),(883,3186995),(884,75566829685807892564893830),(886,2040037),(887,123158188507169),(888,3383611),(889,309519165923712734181814820878),(890,7600927852063739846801),(893,711649014735487006),(898,3547457),(899,3219811),(900,86742825904327642453377050),(901,215512333041718),(902,14647165200672710262850),(903,222109402808374),(904,14942313105852063088706),(905,15052993570294320398402),(906,101167352119471),(908,1089973376687267975),(909,16643448856),(912,3383643),(914,3514715),(916,1130540411238703316),(917,1089951383434608754),(921,3023201),(922,8929296112644034846889),(924,1080944184179867760),(926,8781492448984833335435),(928,1008911880251637793),(930,36271648728982117673140258),(931,3383659),(932,34155991687204313848086545),(933,136355684155599),(935,702641815480746012),(936,1116972981198831736),(939,1139548160517701813),(940,80273610948714),(943,16308756627),(944,297140974714950986839901093940),(945,138554640179401),(947,1099011914909311159),(950,16980533486),(951,127558516924591),(952,1026919683100868776),(953,11806208973589243494429),(954,95669055742107),(956,3416445),(957,9224214307853307166858),(959,8377254202826782809875593961103402),(961,121510666305743),(965,1126015917870137491),(966,16308953235),(974,87971601719431),(982,80273610948632),(999,8892402627796627038377),(1000,1695891),(1012,8412728722437417648273),(1014,34156139261156903793066016),(1015,13892804755),(1022,1121529911972421813),(1023,125898443726877),(1029,932341341542989959),(1030,133056880492710),(1032,819735405792378934),(1034,837749804301860922),(1035,864771402066083904),(1037,113259496685702),(1039,1008886590141939808),(1040,125903880405126),(1041,1126033512673812693),(1043,74962256325243355343700102),(1045,2048207),(1047,136355549462640),(1048,869295344739156113),(1050,119860727767244),(1052,616566981956874076480680198176),(1054,136904365957321),(1055,1026944424327372960),(1056,1121502422705299616),(1057,309519165923789306921090285597),(1058,136905372745935),(1059,100067437764751),(1062,44131105699797613446176793),(1080,5387097863744825860129),(1097,1094500068475175116),(1108,10403102867),(1115,75264192123261402676166688),(1120,98967590600810),(1122,1080962878159519856),(1138,16309248198),(1139,8264925050529462878257),(1140,87421711687819),(1141,3383583),(1142,2629919),(1145,1292568831210160160),(1146,11585118260681968443421),(1147,10551947470165694996502),(1148,1292568830941724704),(1149,8264979067335235330075),(1150,3383599),(1151,12986944725439260139551),(1154,1121523862846480534),(1155,8855148803293056737310),(1156,123709823656095),(1158,133605764063437),(1159,130855844044935),(1160,1026937277300465809),(1161,8412670174545636294795),(1163,11806425149669892284448),(1164,2482463),(1166,1071980968544755881),(1167,10551947470165694996494),(1168,11142315338119512449038),(1169,1139547611231748280),(1171,8781663602814647148686),(1172,1013406134097330321),(1174,100615985512590),(1175,6752310067928769839134),(1177,9335147007962980720844),(1179,14832804047),(1181,1130538209128112274),(1184,1013416029701980302),(1185,279805883901577738494843027481),(1187,14508844000472858901004302),(1188,1414215499172503602),(1189,9335178538109382574258),(1190,19647258394216945615552526),(1191,1026942225236975816),(1192,2398346971400487747601),(1193,819751350120341558),(1194,76168193357941247314985006),(1195,3514721),(1198,41875550106098430973608688668591390752),(1200,309521584070549411513952895005),(1201,8892357587952935330001),(1203,3416379),(1205,37783211917454912755327005),(1206,1134987379708313724),(1207,6862904954082770862138),(1208,18112759891526742782501747786997104674),(1209,8412728729038447321295),(1210,1139536065151492256),(1211,13960339658),(1212,1139536065151606984),(1213,16980517051),(1214,100616723611694),(1217,7822338331537795268742),(1218,2398328957001978265617),(1219,106115020226720),(1220,16644686006),(1221,3547439),(1223,100617260753046),(1224,2048175),(1225,932347937941610635),(1226,6752224489640513683602),(1227,932341891634380959),(1228,14315123807345938333762),(1229,139105000005820),(1230,136351656951838),(1231,139104933011640),(1232,9224241334399545000109),(1233,1126033512875180210),(1234,14295490707),(1236,100616455241875),(1237,864778549428609088),(1238,87420772114478),(1239,824241204979908742),(1240,788217356300238987),(1241,842269348257251467),(1242,932341340804694166),(1243,136352328237120),(1244,136354475720800),(1245,1085473625686343855),(1246,1139547611231699122),(1247,16980492507),(1248,19647258394225192422604814),(1249,120407261962387),(1251,3416411),(1252,130855844044942),(1253,1292595222710714416),(1254,139104933011688),(1257,9224362949183415115915),(1258,589322330480304826479157575814),(1259,127556637876399),(1260,2048241),(1261,100617059385486),(1262,1134992872366907451),(1263,8929061886975671803965),(1264,19647110820264355939139598),(1265,936862535235526815),(1267,106390084321065885076029457),(1268,1080959577744744497),(1269,1013416029701955726),(1270,16711983288),(1271,3481969),(1272,1914091971019407408),(1273,1135030266030686301),(1274,1080987070167130256),(1275,11806208971939372072977),(1276,19647110820272602746191886),(1278,9224358440635716550794),(1280,9298010295746184970396),(1281,94904624852840169098043423),(1283,1126002723596443802),(1285,19647258443769736931311642),(1286,1080987619922919581),(1287,16616688737389691836617105506075492358),(1289,11142315338119445266446),(1291,1013416029702013078),(1292,950361788171845811),(1293,16712081592),(1295,1445688469694529562),(1296,1116994973847191595),(1299,309519165923766777377276010522),(1300,932333094467453063),(1301,14020088509751603503133),(1302,1071960626908471438),(1303,1071952929991499918),(1304,3416427),(1305,132506252443855),(1306,34155991763778153507848224),(1307,8781632078167615832262),(1309,14020088508102268911676),(1310,16712106089),(1312,13893181590),(1313,133605361270938),(1314,13577366650333239574576),(1315,13893189774),(1316,1026944424931451080),(1317,7084252354570109820987),(1318,8781582533071002132619),(1319,8855301946026721869968),(1320,136352328261805),(1322,5111783787408652635012525719142544),(1323,16712007797),(1325,16711614569),(1326,16710967353),(1329,133605361328329),(1330,932356186829086879),(1331,1085491219147604166),(1332,9298244511517264969932),(1334,9150454358654328406176),(1336,1135044011537268948),(1338,1094477526070509718),(1339,15101173920),(1341,1094477526070542490),(1344,1094507215904710863),(1345,1013397337668722827),(1347,16309248150),(1349,1292583126337929242),(1350,16712106153),(1353,16644980942),(1355,1126020317460406426),(1356,6973675491067398676618),(1357,1094498968359362743),(1358,708167596529302829302429376544),(1359,130855911104678),(1360,1292566082363932698),(1361,9224362949183415107788),(1362,11806479192865420607517),(1363,9335178535360402260172),(1365,136355683368976),(1366,869298093987979409),(1367,13356005721448725102666),(1370,10551803340134145040406),(1371,16309403835),(1373,66498742345067554189582476),(1375,14094557334),(1376,842273747645841542),(1377,9150666048727602815144),(1378,1071971074416271499),(1379,9150666048727602757678),(1380,986376289995956366),(1382,16980492475),(1383,101167352119342),(1384,1099011915781652647),(1385,1139516820946149533),(1386,851282596369686674),(1387,869298093987979421),(1389,309517654397557380915957006361),(1391,1585381974309830688),(1392,87421510336545),(1393,1720455),(1394,981870484633411611),(1395,1094477525197996179),(1396,136351925035066),(1398,14094360711),(1399,130307229188301),(1400,15906644173),(1401,1067478471113605320),(1402,824256049930616982),(1404,136905171419305),(1405,13577348635934797013040),(1406,14094033031),(1407,16712106225),(1408,1121502422369616022),(1409,1139547611231781084),(1410,76171551124784806201295058),(1411,123708817023135),(1412,986403780672577675),(1414,1720527),(1415,136905372827856),(1416,96718234826095207838384153),(1417,136905573802167),(1418,136905507086549),(1419,106114483200145),(1421,309519165813032273038830600224),(1422,720663361889624199),(1423,16309199055),(1424,1957934),(1426,130857454813223),(1428,8264843959342521901081),(1429,75262421235841874316984368),(1431,133604555956371),(1432,1139536064882999453),(1434,981886983818403975),(1436,19647258430245742634549270),(1441,1026944424864284879),(1442,1089973376687325334),(1443,72542670448848202592682128),(1444,1445724207648178236),(1446,13577366650333239771216),(1447,626473226929687871399392805064),(1448,1126006022265364637),(1449,1228883),(1450,16711614581),(1451,8781695138458204840119),(1452,11806353092076122865689),(1454,16443416783),(1455,136355684155504),(1456,34155991687204313848217632),(1457,11806425149670160719904),(1458,14020088509751939129436),(1459,133055538430150),(1460,16175087817),(1461,1085473625686147217),(1462,136905171419337),(1464,981897980946931739),(1468,16309428443),(1470,123708950970513),(1472,130857051955366),(1473,1094477526070378631),(1474,8929061902373466005673),(1476,1228935),(1477,75566792792319196128297106),(1478,29319845686869884500394006),(1480,828762947488833683),(1482,133055538405577),(1483,16242131145),(1484,869295894897729693),(1485,1094477526137757862),(1486,9224218816399394660499),(1487,1302663),(1489,1121502422705299632),(1490,8781695138456325701800),(1491,8929061901822569136274),(1492,1017927327454445702),(1493,1646742),(1494,103916131229862),(1496,1499271),(1497,9298280542513307353309),(1498,9298280542513911333085),(1499,1135044011537342665),(1501,11806479192865622130720),(1502,932333094467453073),(1503,11806479192865622065184),(1505,1139547610493149365),(1506,1121523865732325550),(1507,819746952006787218),(1509,842273746773524627),(1510,102816619479187),(1511,136905506611381),(1512,130857051480199),(1513,139104932921557),(1514,16711606441),(1515,12765561280206010277917),(1516,15101173963),(1517,616531922665432936812076728352),(1518,601707171482019217629267410998),(1519,16712106185),(1521,1445708812606111776),(1522,9335178535360200933549),(1523,34155991763780352531103776),(1525,1126030213669077197),(1526,1932097572362125344),(1527,75566276427615165891543194),(1528,544757697290793402271590924428),(1529,9224466514930870706330),(1532,869297544769175725),(1533,819742003734659211),(1535,15571108047),(1536,136903493353653),(1537,1103507267192979656),(1538,1657452763560935472),(1539,9335174032309725266120),(1540,116009685147786),(1541,75566276427611317466275994),(1542,133055538389193),(1544,13892763783),(1545,6826115061372641673377),(1546,94018647244934),(1547,309514329630138468605683433504),(1548,819708462119526429),(1549,819690869933482013),(1551,14020088505352482938909),(1552,309519165923712737481087778833),(1553,309519165923762277076787503121),(1556,851739018086828855079337123847),(1557,122407096840658888262115334),(1558,1026944424931295389),(1559,1026944424058880157),(1560,16309428411),(1561,819754099772031030),(1562,133604555538579),(1564,619038935314314707081465405594),(1565,8781582535272575656075),(1566,1013397337870123150),(1567,1013412731167154318),(1569,6899902026121131114550),(1574,869295894964723857),(1575,7121294495598012334134),(1576,1126003273486385299),(1578,10551947455322220896270),(1580,1657454962584191024),(1581,13288923274),(1583,34155991687194967395319822),(1584,19647258443765338347929626),(1585,98416425255046),(1587,8781487944834846253198),(1588,133605831172274),(1589,8966135553747634798738),(1591,101167352111254),(1592,8781438389294415822982),(1593,114363102257291),(1595,8781668101465398689926),(1597,11806208973588706598929),(1598,67707557569739948162424879),(1599,599229174824033439647664390290),(1600,102815075917971),(1601,87421308977176),(1602,15168299174),(1605,9335151509361906786461),(1606,626473226745148367570164220060),(1609,1876175),(1610,1695894),(1611,130857454657702),(1612,15638012054),(1613,1121528814340161702),(1614,8412728729037641613469),(1615,9335178522163913654445),(1617,720663362090942603),(1618,927828394320977935),(1619,138004280074406),(1620,842261101920100502),(1621,927843788424183835),(1623,927847083938291759),(1624,111228776327857510518947887),(1627,68915892971992665942253714),(1629,73146875099735434166681735),(1630,986391134678106271),(1631,96768768688270),(1632,71939498793112749145948328),(1635,131957301805227),(1636,864790096045736000),(1638,1085464278964977830),(1640,815247750492995727),(1642,7084391984856363483200),(1643,1126002723596443818),(1644,1139516821147680944),(1646,824250002012627091),(1648,1080977169931051089),(1649,1135026963334570077),(1653,72846562326920966499369136),(1654,87971601817747),(1655,8301958174457740894356),(1656,788217355763310608),(1657,11208409223),(1658,96217939001479),(1659,824246152782233734),(1660,100617260753031),(1662,824246152782291087),(1664,87421510402183),(1665,510083890325488161882828259462),(1671,6936818046562083356826),(1672,1139547611231781052),(1673,6715263390865646919705),(1674,869297544769216672),(1675,9335151511560124850348),(1677,1135028616763613340),(1679,1121502421899878560),(1681,9335178535360401997996),(1683,115460936024210),(1684,6457072074813548388382),(1685,9298280541963953766569),(1686,1026944424327389329),(1688,837769589873303595),(1689,136905372827824),(1691,15638225106),(1692,132506722107568),(1694,1085492869623152852),(1695,9335174027362191507637),(1696,9187577554575019221164),(1697,1089999217559765159),(1698,8458383848191200402402401539301402),(1699,869298093920878737),(1700,9039931540541940572367),(1702,86871888371745),(1703,9187573055923261546705),(1705,1121524415622447308),(1707,16779190447),(1708,1121502422369714342),(1710,1117024664621293736),(1711,136904768495799),(1714,8855450586257318068368),(1716,1103483076057931942),(1717,9039854957905986379926),(1720,1071953480082833547),(1721,8929061902373466046630),(1725,9187347845151808798750),(1727,1071984816164249742),(1728,71937543343651597648478342),(1729,842273746303697030),(1730,9224358440632226857098),(1731,136903292166328),(1732,8781492448984833450123),(1733,75564800543955386132258950),(1734,7121262966551994310710),(1735,564568667813847565138505597096),(1737,37783211921949165929889821),(1740,711654509138894875),(1742,132507124932784),(1744,8265082685865290072207),(1747,1094475325906346131),(1748,7084252339176946802713),(1749,9150666055327558205606),(1750,788217906391654539),(1752,8855450582408893153424),(1754,869295895300268189),(1755,1121523863249158325),(1759,101167352135855),(1760,4827778040735130712100415426609286),(1763,626472924476817994559859818664),(1765,589321724873593299405102047376),(1766,1094478076094898346),(1769,39549157774080513297743099020107137158),(1770,124806650757288),(1771,8412557571359201657000),(1773,8412526040113757872262),(1774,869297544769167533),(1775,1135041812513841332),(1776,9150566931049000927325),(1777,15973703867),(1778,16778911919),(1779,16309248135),(1780,6899906541816393212058),(1781,68915893003520062491336849),(1782,6936818042713054355603),(1784,1094477526137757831),(1785,68915671629080378624761991),(1786,124808663982230),(1787,139103590383803),(1792,9298262511619103187123),(1795,101167352135827),(1798,16711614633),(1800,16711688361),(1801,101167352111263),(1803,131403183644810),(1806,133605361016971),(1807,9187577532581766660264),(1808,98967590600728),(1809,9224218816400804126867),(1810,1026919682631098536),(1812,113261778665640),(1814,86446239585456102966550542),(1816,1121529914052772021),(1821,1139544861982597307),(1822,9187564040474582171816),(1823,16175194158),(1824,1008905284121591904),(1827,16644980918),(1831,6862891406993494630427),(1834,1013416029702013070),(1835,264946673646399610962649014289),(1836,122408351372412926619615298),(1837,6863017558368784269427),(1839,136905506693301),(1840,71937949244078813296541831),(1841,1121502422235340957),(1842,1026944424326987921),(1843,1139547611231355049),(1845,1139536065151434912),(1846,133056477839526),(1847,1292559484488859662),(1848,63145348290970494991996903881989120026),(1849,8458787380978076171463203540656154),(1852,8892357587952934846621),(1854,623997344747949569275357003930),(1858,136905372442797),(1860,1121524412534620214),(1861,1002758937318736161087940681743),(1862,9298262516566905512115),(1863,106393515834313753963986976),(1864,8781483441235420299406),(1865,8781492448434943303822),(1867,8265136755452319170704),(1870,981897978933895195),(1872,6491118844266153468700924303376398),(1873,136351656935452),(1874,1914091971288039472),(1875,13577925135720098955312),(1876,981871590655615111),(1877,986401580642427014),(1880,139104932765880),(1881,264946673867810079443064709137),(1882,9224466514930870689946),(1883,6973711525362110013470),(1884,131955220783213),(1890,1139547611097333965),(1892,1026919682966642856),(1893,8929251052458102587560),(1894,10551803340134145040398),(1896,8892353066758370107560),(1898,136354073067610),(1899,9335174025712588300477),(1900,1080977169930657839),(1902,9335178535360402038965),(1905,777502516148277351237173575727),(1907,11142761194482622128142),(1909,1080966172666880043),(1910,5111761487559441564054505501360142),(1911,138555109589116),(1919,869297544030847121),(1921,58337459954917691727519774),(1927,12987624833855320195104),(1928,139104932520117),(1929,1139516820207952017),(1933,1135020366264803421),(1934,1135020362305347675),(1936,136905372475575),(1939,1121502421430018193),(1944,138554572914797),(1945,113260167438369),(1946,14020660535080577105980),(1948,16309248207),(1951,708163969013848120569928867862),(1952,131405733748886),(1961,86446239810705903323439126),(1965,1121527711808282791),(1969,16040927442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178a01ac24b03b5 0x387a034c4bd0986 0x12f426187fd151a 0x15602a8868821f) (w 0x56e24681bb0aa9 0xcfa0afc7ff0fbd 0x6943c441d58312 0x1b2c3a641a58f9a)) (q (w 0x9d630f8a8c84ab 0x9d41d283a11c51 0x187c02a810f191a 0xa400089890b1e) (w 0xab66ea8dc6821f 0x25e475481031931 0x12f41d542c9837a 0x31441ed82c9191a))) (q (q (w 0xd440aa86c508f6 0x266c4cf8651151a 0x43c33f839d1c76 0x262430f80550052) (w 0x187c5ef410f8002 0x43c1d3899b1662 0x401480551312 0x37342008c14821f)) (q (w 0x15b42ae897917e6 0x1fda0aac6310ece 0x1a84164c87d13c2 0x8cc20e8d2d194a) (w 0x37c68b83a11baa 0x87c075833514a2 0x124c26985fd1736 0x18142be856f0f1a)))) (q (q (q (w 0x17144bc81ff07fe 0x14a40aa85670b9a 0x2adc03480010052 0x37c2034c055021e) (w 0x93e127815594a2 0x227c3dc836f05dd 0x373216fc87d1146 0xb7a027cbf3009e)) (q (w 0x7fc249821f07c2 0x1a461884fd1322 0x1e34014810f00aa 0x33e41274069821e) (w 0xe9c11e8dcd009e 0xa402a82e300d2 0x43c01b810f0002 0xe941ea8dd480d3))) (q (q (w 0x7fc0ef804f0742 0x187c2f184a9022a 0x4087806900aa 0x9340d240018052) (w 0x18e431d88de8053 0x1a65cb8c2c80ab 0xccc67c80f903b5 0xcd41698a0a821f)) (q (w 0x4561068c6f0666 0x30020d2c22d0d6d 0x64c3c941ff86a2 0x5c447b8e4e847b) (w 0xd346b58b12849b 0xb7e2e588a0849f 0xb9e523807b0d71 0x100c0fd8c5b1909))))) (q (q (q (q (w 0x32fa177c00705d3 0xcd432a43218522 0x134029832116c2 0x7ec5ff858d18ee) (w 0x1543168aff11b2 0xbbc35c8a3708ca 0x172c2018b6707e6 0x58c3f243218626)) (q (w 0x1441908189031e 0x253c17786b9008e 0x2d9c2608c0d1192 0x250a023cb0d0806) (w 0xa2c3e381890522 0x119402388050daa 0xfcc57f88d9146e 0x14c02a8b670c5a))) (q (q (w 0x100c63b8051009a 0x7ec5ff858d0b96 0x10b418982ef0d72 0xba2023c2ef0d72) (w 0x7fc312428b885a 0xfe463b820505d3 0x1ae4214804d03f6 0x11c444828b181a)) (q (w 0x172c02a88c905de 0x1ae2023c3130806 0x7ec5d440558b4e 0x291c2d380551876) (w 0xc4c2e58403008e 0xbbe1228276808f 0xc8618f83191415 0x377a19fc65f11c1)))) (q (q (q (w 0xd6e57f8a1b061a 0x26421b7c5171729 0x146403443ab8cbe 0x1c4a1dfc8c900d3) (w 0x2be21e9c4d909ba 0xc341aa43d583f6 0xf8602388a086ab 0x2d5a1fbc0f70309)) (q (w 0x218432c835b03f6 0x126e2c985c507c2 0x1adc24285b9161d 0x2f0c57f85c30c52) (w 0x218446485930936 0x12fc589449b87c2 0x1ec4bb81c70292 0x23245868055009a))) (q (q (w 0xc72261c3e110c2 0x118414584810c5a 0x21842e58403148e 0x3032145c4c307c2) (w 0x23242a78c2f0a32 0xcd42c68b60863b 0x12fc32a86510987 0xc742328149161a)) (q (w 0x70444487a1054a 0x23240c4828b0386 0x522145c49b11b2 0x15442aa831d926e) (w 0x2b3a145c8c90516 0x2d8c1e483350522 0x35a432a449b8796 0xa2c45044c58692)))))) (q (q (q (q (q (w 0x136e20188a08517 0x218407f852b89a6 0xa2e145853387c2 0x80229bc0ff1929) (w 0x1b6c5288dd7042a 0x7f434d83310666 0x5cc13f827d007e 0x3b407788eb11fa)) (q (w 0xf344c286fd01d6 0x8060cc8071052a 0x375c29dc1fb1239 0x1734637833314a2) (w 0x1b44f0454d841a 0x35c4125829113b6 0x3ac08080f90e56 0x87c2e6820d0a9a))) (q (q (w 0x23243e383450402 0x66446f88291122 0x218414580371112 0x2aac299880507c2) (w 0x83412842018516 0x27dc148821f0e2a 0x23ac37e82df079a 0xd1429988050332)) (q (w 0x218401b88890f8e 0x94614588df07c2 0x2afc1ae80991d21 0xa4c1808009001a) (w 0x8346378333174e 0x248446942df8b9a 0xa544fb86fd11fa 0x66416f884900e2)))) (q (q (q (w 0xd1443b8533100a 0x218401b88890f8e 0xa2c55588df07c2 0x22bc2168a4685bf) (w 0x23dc39588a100da 0x3ac08080f902ea 0x80443b825105be 0xdc4448aab0332)) (q (w 0x20141f088610516 0x172c49342018a66 0x1182128c06d1142 0xcfc4ef42df80f6) (w 0xcfe3f283c9154a 0x444457866510ed 0x1bf4475817318aa 0x20140ca87e5067e))) (q (q (w 0xdc44483450a66 0xa2c46f83e110c2 0x7041df8550867f 0x1f1c10089d9067e) (w 0xa2c3a588a0867f 0x136c128428b867e 0x2282100c2010516 0x381a128c06d1392)) (q (w 0x3e4250428b85b6 0x8414b888885b7 0x80445d83e110c2 0x2d403181ca867f) (w 0x1b1c4f78ea6877f 0x13146b944a182e2 0x151c21d85d689b7 0x14ce233872d0ea6))))) (q (q (q (q (w 0x18f22a6c1011821 0x5c403a88291122 0x84444819d01d6 0x80445d83e110c2) (w 0x163e02982e68abb 0x14041be8665115d 0x255c5b185470702 0x22243ae875b0e0a)) (q (w 0x119c1f088610042 0x234a2d1c2011176 0x163c2d185d70b66 0x163e10088bb08ce) (w 0x2c2460584cb05fd 0x1f944578665085a 0x1c4c348810d0236 0x157443b858f1332))) (q (q (w 0x3e40b8872b0216 0x2324475852b01d6 0x6744148891118e 0x80445d80211112) (w 0x1cc03a806d0c7e 0x22842a680710f42 0xbfe1f08861100a 0x79c12f8a5b0ba9)) (q (w 0x1c4419a833d0682 0x1d4c299891716c6 0x20a444888c70dfa 0xf8443080211112) (w 0x27c212fc2011176 0x2664380821b08ce 0xfc34883cd0e7e 0x9f407680ef020e)))) (q (q (q (w 0xbfc0ba827f02e6 0x1f1c12f88eb11fa 0x20a444888c70c7e 0x21840108889033a) (w 0x80445d880507c2 0x237c26f87c68437 0x80445d821b04bf 0x80412f88ba8437)) (q (w 0x19542ce8c0285ff 0x10dc2a3455d8cb2 0x228221bc50109ca 0x22bc24e83f907f6) (w 0x1c0c3908957086e 0x157419a83cd0dfa 0x22240ce88c9086a 0x22ec1f088610042))) (q (q (w 0x134424c84d30402 0xbfc31f88050da6 0x22441f0821b11b2 0x120c20a44e5918e) (w 0x1e8415e88a10b8e 0xcd41a489850d6e 0xf8443080211112 0x286c07582011176)) (q (w 0xbfc2e1880509ca 0xf84430821b11b2 0xf3419a8a1a8437 0x1c7c6148690857b) (w 0x108c21b83eb1332 0x231c33288d3115e 0x80445d88291122 0x3ac2688499100a))))))) (q (q (q (q (q (q (w 0xfac106829287d7 0xf84430868f09a2 0x30c075863f0b92 0x22ec0ce817302ea) (w 0x255c1f5c8050402 0x1bf438188eb0e42 0x80445d819d057a 0xaf610d821f100a)) (q (w 0x2e641398da10bc9 0xc3c1ee86b7145a 0xd3458989bb056a 0x218410082bd1112) (w 0x86c10f85c907c2 0x97e10088bb04be 0xbba15ec4710149 0x21dc3f283a300c6))) (q (q (w 0x26643898119021a 0x151c2eb85af0876 0x22ec4148891118e 0x21da031c2a90402) (w 0x173c04381191d26 0x18c23388a11332 0x255c0b982bd0f42 0x41447589ef0d62)) (q (w 0x1bf4380870301de 0xf344f086b70f8e 0x224446383350692 0x6741f088611052) (w 0x377a031c2011176 0x3be19684d1060e 0x224446384670da5 0x22ec31f88d907c2)))) (q (q (q (w 0x25c42eb41058402 0xcf41a089ef0a66 0x27844a686c711d6 0x2d82086c19d02ea) (w 0x231c086810714b6 0x22ec0ce88291122 0x236417f80630402 0x201410d821f04be)) (q (w 0x1f1c12f82ff020a 0x8340b284da80c7 0x22ec010821f1192 0x2184444834d0402) (w 0xdc444410587c2 0x41608283e110c2 0x2282086c0f90e55 0x13f451d4119811a))) (q (q (w 0x97e0298a4682cb 0x2032086c1010219 0x8341958c63005a 0xaf61f088610b9a) (w 0x276c12584c50451 0x34106832b0232 0x31bc1f08861057a 0x2d1215ec3e110c2)) (q (w 0x218415e83250646 0x43419942ef87c2 0xbfe10683e110c2 0xbbe1f0886105de) (w 0xc8c395880b1141 0xe9432f83791c46 0xd2435b82ef048a 0xf8443082bd069e))))) (q (q (q (q (w 0x228404689da85df 0xd2435b82ef048e 0xf8443082bd069e 0xf844ed886085df) (w 0x1adc12389da860f 0x218415e834f0692 0x1a7208cc11907c2 0x24c450442381da)) (q (w 0x136e15288d8886f 0x137426c806307d6 0xd3c08282011176 0xf8443082bd0f8e) (w 0x255c37e872111d6 0xb6c0f140638e06 0x14e423288d90556 0x2642e7806311fe))) (q (q (w 0xd3c1a486b7100a 0x218415e87c7035e 0x41410088bb07c2 0x1cac381895700da) (w 0x21c45040638f42 0x18c04a88a0810f 0x18e08c8437010e 0x1e82043c2e11bd9)) (q (w 0x9c03f8ccd09b6 0xe0412280870e56 0xf2414887e510ee 0x18c1e68aa51776) (w 0xd3c1a486b7066a 0x218415e87c7035e 0x41410088bb07c2 0xc1c08c82ef11c2)))) (q (q (q (w 0xd8c16982fe804f 0xe245dd86fd0de2 0x9c11c824510ee 0xcd417788e10232) (w 0x6bc1a783490d6e 0xf8443082bd0f8e 0x9e08282011176 0x2e12031c1331871)) (q (w 0xd144f0407f845a 0x3ac402823b0f8e 0x80445d8c6f1c26 0x1b446f81050786) (w 0x1734143829113b6 0xf844308027041a 0x201411d89e0810f 0xf8443080eb01fe))) (q (q (w 0x4141e182011176 0x1c0c3238bec8233 0x6c423883cd16c2 0xaac15488d90f42) (w 0xccc11683010d6e 0xa4404383350232 0x22ec4ed828700da 0x173446f81050402)) (q (w 0xf844308027041a 0x21e13181a4804f 0x4660b48b3111c1 0x35c5c089df0712) (w 0x2e9c0fd8363019e 0x914133826510ee 0x8e42e681051192 0x83419982d3004e)))))) (q (q (q (q (q (w 0x1ada099c3e110c2 0x1bf437881330a76 0xcc419983010b9a 0x4ce1f08861041a) (w 0x83419885cd0a75 0x4620d2c3e110c2 0x2eec06780d71702 0x21dc5d389df03f6)) (q (w 0x69435b824504ce 0x232409983c90702 0xcd401385cd020a 0x83419883330602) (w 0x1e82067c3e110c2 0x6740d888050106 0xc04043828d019e 0x80445d83310666))) (q (q (w 0x218410685cd020a 0x2282043c02707c2 0x4340258053148e 0xf844308027010e) (w 0x21e7378174804f 0x6bc3e340cf80e2 0x46608282011176 0xf8443080ff1009)) (q (w 0x67610c827a8267 0xc9c3878c2b0941 0x7ec06e8c850c7e 0x2244523842d115e) (w 0x43408c80eb1052 0x1d403683e110c2 0x236419f81331142 0x119424180271092)))) (q (q (q (w 0x136410d41a59142 0x212410088bb09ba 0x172c12841e3804e 0x78a0d2c8a1034a) (w 0x120c2a488d9067e 0x172c201846108ca 0x212410088bb00f6 0x1f1c086816d004e)) (q (w 0x23ac39683e110c2 0x46407581a502ea 0x22ba0d2c8a10266 0x2b1425784ff060a) (w 0x171c38988e113aa 0x1194450846d1cb2 0x1f1c0f185490a8a 0x2244464810d0202))) (q (q (w 0x80445d83e110c2 0xbdc0f3869f02da 0x20a44c289470432 0x254414a80cf04ae) (w 0x23ac39688c7020a 0x6943d0807102ea 0x46407580271092 0x78c00b410d8266)) (q (w 0x22ec463853908e2 0xbdc067816d0402 0xa544a3821912a2 0x1b1c3588105130a) (w 0x1c40ba88eb0e5a 0x9c42481a50f42 0x5e099811901d6 0xfa4234821b0a91))))) (q (q (q (q (w 0x5c46c810d07ca 0x1c40ba88eb0e5a 0x5b40d287a1052a 0x22ec07581190266) (w 0x9c42481050402 0x5600a8220802f 0xfc00e8219141d 0x5cc13f827d0186)) (q (w 0xbdc365898b02ea 0x9e2e28414803b 0x2bfa05cc3bf0171 0x5c29540cf8c52) (w 0x2c3c1378026802f 0x4365f189f6820b 0x1d1208cc38b0695 0x197c34441338446))) (q (q (w 0x6760ce86d6834b 0xf2a0f1c1fd13f1 0x7638283cd003a 0x806382898b1d41) (w 0x30b210ccd5f006d 0x32a210dc55102b6 0x2340ee4221836e 0x3441bf42239016)) (q (w 0x3544fe425185c2 0x59212bc665027e 0xd3c19641658702 0x9f6106858a84cf) (w 0x125a15ec375030d 0x2c6e042ef815e 0x1db440642ff801e 0x196c30442838506)))) (q (q (q (w 0xc1e32e8aa2860b 0x154a19fc4b906b1 0x15421a5c1bb1a5a 0xdd629683598382) (w 0xdfe0dd815b1cd5 0x12121c5c64f1ae5 0xf521dfcb0f0ada 0xf562cf89cd0b8a)) (q (w 0xf960908a8b123d 0xefe57f80cf077d 0x21a40fd867b1139 0x151c27e86890cbe) (w 0x1bf438188fd12ae 0xa44155883b13ee 0x11943ca889701ca 0x109474283bf1a66))) (q (q (w 0x21f471485b9020a 0xf542c985c5019e 0xcd457f861f0c56 0x20f44c140e59436) (w 0x44007800b0b6e 0x11d40828b0f1baa 0xf542b6862b01ca 0xbca008caff019e)) (q (w 0x93443540e58272 0x335c32a424d8842 0x65427a43e98c56 0x105614b8b6087d7) (w 0x1f62210c3a5193d 0xe041d183c9031e 0x10de3318bf2884b 0x11a60938b1d187d)))))))) (q (q (q (q (q (q (q (w 0x36da236c5971a71 0x15c432844a18612 0x136e1a88652895f 0xd5632883550cb1) (w 0x13a2272c35107ad 0x83c40544f58a0a 0x7d43158d228a57 0x14e642384608a67)) (q (w 0xdee1bd877506f1 0x14ee1d1839f1981 0xf6c1ec822d1d91 0x13d608b84f48aa7) (w 0x50e279814309ed 0x89c053801f0065 0x196420e858908c2 0x172c2cc83fd0aaa))) (q (q (w 0xce0c78772803f 0x1734147808d113d 0xda053c20d0496 0x2d7a1fec20d1602) (w 0x276a20ec20d14ea 0x29d40fd85cd17a2 0x10741a788c5048a 0xb8439c82d918de)) (q (w 0x834199820d014e 0xa3c03c82d0883b 0x1ce2279c24b1ae2 0x10742aec0f90202) (w 0x14243f040a7814e 0x48443a441d91ae 0x14c65f4589915a 0x31cc5ff8a470bbe)))) (q (q (q (w 0xa5c13d458f8112 0x4fc3c589fc84f7 0x3445ce413f801a 0x167603889468b2f) (w 0x12423d8ddf1619 0x98c6f58097013a 0x2f543b88bf91bba 0x9416c82e31626)) (q (w 0x225a04ec32513da 0x27bc2ec847b99c2 0x16343fb81750d8e 0x9ac0538d8b194e) (w 0x1c5450d84f30522 0x9403680eb0b9a 0x2243a0808d0092 0xca41928bd500f2))) (q (q (w 0x1dc204ec089013a 0xb642c08ccd0556 0x3a346b28e0089e7 0xc944f684f30caa) (w 0x23404e83290496 0x55c0e5409d80f2 0x9b41be81a50166 0xe9405c8ec904de)) (q (w 0x2cc6f58cd88167 0x166432c40b385b2 0x1bbc6f583dc82af 0x2b02279c1890882) (w 0xa5c52245818202 0xd6661683588b47 0x200c40486730ba9 0x145c29484328b67))))) (q (q (q (q (w 0x14a432f84208bc7 0x17962e28c9a8843 0x181619482e303f6 0x3802303c12f1871) (w 0x113a263ce8d098e 0x92c4ed444f8726 0xbca315c5810c13 0x18ac024809d040a)) (q (w 0xc944f6858103f6 0x12fc256409d85c6 0x27604e821e8c57 0x59c1be8451198d) (w 0x37c296812f034a 0x3fc30285810cbe 0x18b6192818907b2 0x18402d83f10aad))) (q (q (w 0x37c0978c2d02ce 0xb8c31686590b32 0x181407f89ed0b02 0x13cc192818907b2) (w 0x16e19289ed01fe 0x19642d08b3117e1 0x11468b862913da 0x4bc179837d03de)) (q (w 0x1dc2022c65f13da 0x27b416c85bd17aa 0x19543148d53064a 0x69419289ed0cb2) (w 0x197c11b80b280c3 0xc9416682d90ee2 0x1dc413b88970042 0x10c29a844717aa)))) (q (q (q (w 0x1c1be80490282 0x195433e86590c52 0x9e4022806113da 0xb641928605013a) (w 0x160407f865f05c2 0xdc45ea82f2808b 0xc944f68581008a 0x1861248276808b)) (q (w 0x3832059c4c70ca9 0x1aa40b84277864a 0x1f6445281130d26 0x184c4f987f7112a) (w 0x3ac2ba86551bc6 0x1b1c4f78cb086e3 0x225c0b88eb90042 0x42c3fb889f114a))) (q (q (w 0xdc42c5868d06fa 0x1964124858d01d6 0x17c059437183f6 0x9dc3b88371025e) (w 0x160419482d905c6 0xc944f680ff0c0a 0x116022805b013a 0x229443e83ad1655)) (q (w 0x227a02dcf31113e 0x16e02d805f995e 0xf5c6f583f10a9d 0xfcc74689ed0c0a) (w 0xb8c02286551c02 0x16c04e40b3864a 0x283405983250c0a 0x181419286551c02)))))) (q (q (q (q (q (w 0x2bbc663405b808a 0x11402d81a50c0a 0x18ac6c38af2813b 0x18a404e837d0282) (w 0xb841718687034a 0x11419289ed0b02 0x25e204ec05b0cbe 0x11402d809d02ae)) (q (w 0x1952022c32513da 0xbcc6ef405b8d02 0x27b427b8bd50caa 0x2ce3158654813b) (w 0x27434786591ec6 0x1141b5836d00b6 0xb8c17082d90b02 0xca46424045864a))) (q (q (w 0x11602282e303f6 0x16e003805d0161 0xfe202ecca5128d 0x27624684811136) (w 0x11120abc6ed1cc9 0xaa410f42778376 0x7dc6a7810485b3 0xca641f8852864b)) (q (w 0x4ce2ea840b0265 0xdae1138a071c49 0xdc63a3841f155d 0xf721ebc3491c61) (w 0x32da205c1c50566 0x34c1a689ed098a 0x83438a80371ab2 0xff61fe8037069a)))) (q (q (q (w 0x10fe231843f08c1 0x15e421f8b5d07f1 0x27b421782190b32 0x1fea10cc037069a) (w 0x10be45c88e7128e 0x19544bb8d491619 0x5f404b804d085e 0x27b41048b470312)) (q (w 0xac0fe80eb069a 0x10be10f802100da 0x131e5d180a91081 0x840e280f9103d) (w 0xac07c81ec89e7 0x172c10c842f00f6 0x9ac6ed4535806e 0x14d4279883107ba))) (q (q (w 0x864217807b098e 0xd344f6802b0b96 0x1b12015c21f006e 0x195210cc65b0c3e) (w 0x34c1a6882b1276 0xae01580371ab2 0xac01b824f09a1 0x93e0dc8bbc8057)) (q (w 0x32ac652848b0c99 0x6240e181bd0fee 0x3b64010889710d2 0x10be1fe821f0056) (w 0xd342178353168d 0x1fda217c03707fa 0xc3c589405d80ba 0xf74418826b1c52))))) (q (q (q (q (w 0x225c21781c51082 0xff410f80210056 0xda010c037069a 0x19da010c0211e42) (w 0xcaa015c3390be6 0x3bc26680450af2 0xe405986591626 0xdc6f18acd069a)) (q (w 0x11419840ef8042 0xf761a68d590673 0xdc1ee8f5b01dd 0x268436440ef8042) (w 0xf74077866305c6 0x860108037069a 0x127c23a86150b0d 0x29d201bc403161a))) (q (q (w 0x165a016c02f005a 0x2252017c25104ca 0x1fdc0b88e1d1856 0x3be0758819111e) (w 0x9941b58dd51345 0x89c171866314f6 0x165c0ed434d8612 0x385a1b5c6631b9a)) (q (w 0x343318251005e 0xccc1a68436805f 0x1652128c2e3065a 0xbc19982510afa) (w 0x2ada017c2e30cc6 0xd3617183330afa 0x22943ec896b0fed 0x172c1d2889510fa)))) (q (q (q (w 0x13c09781390282 0x845c181d91bb6 0x89c1288ab7005e 0x184c54d84990666) (w 0xd34305830d0ada 0x4be171832d0cc6 0x109475583351be1 0x23ac6a286fd112a)) (q (w 0x1fdc0c781710d86 0xe0443e87d9114a 0xb8c1d18e7d0216 0x198c01081f5074a) (w 0x63e07f80eb0b96 0x89e1878ad11759 0x6a128c0ff025d 0x29ec11c80ef0db6))) (q (q (w 0x25340b880750216 0x1bf40ca88eb11fa 0x2e6c19a83c70f72 0x206c14b82150412) (w 0x227c43e8e290fee 0x89c2e685cb043e 0xbc17180210626 0x4bc0c7838101d6)) (q (w 0x4041288c31156e 0x4041b5401b825e 0x198c097801b009e 0x3be19c832a8037) (w 0xfe2097c00d0c91 0xd3c077418f8802 0x171c2c34207840e 0x31a42528df4842b))))))) (q (q (q (q (q (q (w 0x1fd40c68792844f 0x11a014c0290fae 0x18ec1f040478c76 0x94609c8346831b) (w 0xc12027c663009d 0x19fc00843058c3e 0x7e23c801e8023 0x24ca04ec4870139)) (q (w 0x1714278430f87e6 0xce632d843c8657 0x17821a3c5cf1875 0x48c12d434d8a2a) (w 0x1be2e6806e84b7 0x10aa1b5c1bd08d1 0x1c37443dd93a6 0x95e006825687c3))) (q (q (w 0x16a031c66500c5 0x1bb45d9405b83de 0x10960b68f3e87fb 0xfa2215c6630925) (w 0x199409f43e98cbe 0x576331815c827f 0xca210dc1b30435 0x172c22f432990b6)) (q (w 0xf82217c481010a 0x17142a143e18cc6 0xa0e2e68282886f 0x1c414a88f302e5) (w 0x117e2fe84cc887b 0x722234c1c30aa1 0x5820e4c39d1bee 0x19844c844938082)))) (q (q (q (w 0x13c62bf860c898f 0x13ce08080f903d5 0x1ef229ac6210d09 0x1c4a2a1cd4d1652) (w 0x90c07080590d5e 0xd9c0a88153047e 0x38607887b880b3 0x1610982250009)) (q (w 0x5463e486390f61 0x1e4c3d28c170f2d 0x305c3fa41538f22 0x84e3fc87f31012) (w 0x1a0a121cb710fed 0x347c11d455797ca 0x347c298423b8312 0x5ca11dc1890476))) (q (q (w 0x2bd223bce2d08ee 0x3404c4531844a 0x9cc58140998012 0x33840a942738d7a) (w 0xa943c441538f32 0x84c2b6c7f51006 0x1f541c9887a8427 0x189c1d9457d93ba)) (q (w 0x160678e88948767 0xa3a2c3c6631bc9 0x6cc18142238446 0x165e79885d48b2b) (w 0x201a200c40103d5 0x1ea22d0c7a9068a 0x102412e45e181fe 0x11d430a809e84bb))))) (q (q (q (q (w 0xd6204fc5c707f6 0xf1a204c555091a 0x1df438289ef15f6 0x18544bb43c78f02) (w 0x100c58684bd0292 0x144c44945f38b96 0x253c0a489768bfb 0x2bc42e04605897a)) (q (w 0xb441ac83b68c2b 0x1a0c1e883090cbe 0x8c42b4864f0d16 0x17345838dd286b3) (w 0x34b40a48d8f05a2 0x8c42b4800b001e 0x13b475883f90a9e 0x164c2b4897906b2))) (q (q (w 0x395c44e43598b32 0x225443487950fee 0xa4458382a7043e 0x153c2a880af0312) (w 0x8341c5876e854f 0x7d41f982ed03f6 0x18ac693438b859a 0xd546a1828f0132)) (q (w 0xbb413181ef0716 0xb3423981f507e6 0x18ec429438b815e 0x384a316c01707a3) (w 0xe2c316876f0c9e 0x197434681a5059a 0xbb42a880af03f6 0x7d432d868b07e6)))) (q (q (q (w 0x9bc344854f08e6 0x69423982a704d6 0x9bc344854f0cba 0x301c6ae41a584d6) (w 0xa9e0fb81ef082e 0xa9c32d8bd31c8d 0x1a2c344854f034a 0x19621c5c26b04de)) (q (w 0x7d41c582ed1826 0xa9c2a8865b03de 0x1a2c344854f034a 0xb32176c26b04de) (w 0xa9c17680210ede 0x196c0fd868b034a 0x1a242a78551015e 0x1720d2c26b04de))) (q (q (w 0x7f434b80eb01fe 0x2f4c10f8585174a 0x34f42ef82ab08fe 0x7bc0fa8291034a) (w 0x7ec346868b03ee 0x154405781890cb6 0x9ac13786890a9e 0x2d9c1ff897880bb)) (q (w 0x9ac13781f71a22 0x69602e85170a4a 0x7dc4bc8517172d 0x1e0a135c05d03df) (w 0x7dc13580010292 0x17602e85170a4a 0x9ae0898d990fa9 0x21aa153c88312f1)))))) (q (q (q (q (q (w 0x29b2135cae504d6 0x7d41d783db034a 0x14bc4e642ed8042 0x1f641c3887c8717) (w 0x155c31584d088e7 0x9a41bc804518a2 0x149632f83a50d12 0x14940a08401169d)) (q (w 0x31442dc842103ee 0x197c344826906fa 0xa5c2eb41f7874a 0x13342298a928803) (w 0x7dc1f1854f0d1e 0x1a2413483790aae 0x25e20fbc3a50cbe 0x7bc0fb43e3972e))) (q (q (w 0x76c688815483df 0x3734027802f04d2 0x841d281ef156e 0x118402686b8805f) (w 0x1512027c90f12ee 0xf2c1e4854704ba 0x23ac35d86fd0e5a 0x20aac3870d86)) (q (w 0x17ac5db41ef9486 0x34cc224802683ef 0x103c35985d884bb 0xc241564269881a) (w 0x1af44cf82750dda 0xe1c50f803284eb 0x222c19d8b588067 0xcac76843098f92)))) (q (q (q (w 0x1ef40d487b48677 0x6843ee41a98f4e 0x10863e8887c881f 0x26aa229c6371115) (w 0x9d2210c92d0842 0xe5c75a427584e6 0x4a458e8ac88a4b 0xa54038801c8a5f)) (q (w 0xccc11a8dd68aaf 0x23da198c5690662 0x32ea316cbbb11da 0xa5c51a46318012) (w 0x191e528832e8c7b 0x192637687e90aa9 0x36aa329c1f1149d 0x350211ac585046a))) (q (q (w 0x30843fa46759dae 0x325442946779006 0x286c723467b81d6 0x18fc385467d8bd6) (w 0xa22340c3350cfa 0xf74408820f15fa 0x13ac42a8661094a 0x19bc33885a509fa)) (q (w 0x32434088630c8a 0x19f400b82d7017a 0x1b3442f86e70b92 0xa7c15283350d32) (w 0x8e411f82f10522 0xd9c1b28bbf0792 0x259c4e387790dfa 0x19ec0b886c311d6))))) (q (q (q (q (w 0x10f410f8859101e 0xc840b840bd8712 0x2f61c480bd0e12 0x32607e80f70ea1) (w 0x198427d842d1145 0x2a1c064813b094a 0x83e31d80170c72 0x5a11fc5f1002d)) (q (w 0xa7e31d82899862 0xbc631c8c951145 0x31cc6bf858f1ab9 0x3f42e58bff1752) (w 0xc4c17880c91146 0x291c45142f18c72 0x60c0c280c900a2 0x228a2e4c6390643))) (q (q (w 0x6d418445f18c72 0x13d42d683610fce 0x1c14390874709d2 0x11942a387370e5a) (w 0x100c5238461083e 0x156446a8ed50be2 0x9842e4818905e2 0x18ec00b85c50eda)) (q (w 0xc2631c820f0626 0x18e4184829f10f1 0x1bfc08b8e72853f 0x2a941c988790dfa) (w 0xcfc7518de11862 0x26e40de81b71116 0x3bbc2e48189053e 0x18ec00b85c50eda)))) (q (q (q (w 0x2354189820f1daa 0x20ac451429f8c72 0x308c777865b0613 0x222c19f8ea30f46) (w 0x5c0de81b70376 0xc4c1078ed50c76 0x18e414f88db11aa 0xc2631c830886c3)) (q (w 0x13a631d80170cb6 0x26243968371148d 0x23541898ed513ce 0x198c43c43718c72) (w 0x222c184833f15b6 0x16c41b887a30372 0x1f242748eef04c2 0xc4c0c483611372))) (q (q (w 0x2354107863b002e 0xa7c46d82f10ab2 0x83e31c83210c72 0x22c0648c350ea1) (w 0x98610788a30122 0xa7e31c863b002e 0x5c31c8261100d 0x153c23d42618c76)) (q (w 0x6b400942f188ca 0xc2607b80fd1906 0x9d45cf8005153d 0x7cc018844907f2) (w 0x17dc6ab40058b8a 0x12241fc800516d2 0x4699802704ba 0x117c5b4400596f2))))))))) (q (q (q (q (q (q (q (q (w 0x171453483f90822 0x15ac19d835483e7 0x286c1168593139a 0x10dc15586788643) (w 0x171411683210b0a 0x164c4e6856b1436 0x11d400243218dda 0x1bb41908ceb004e)) (q (w 0xa7c2c98b1515fe 0x171431d80170626 0x2bfc4e681f2800b 0x17146ce825d162a) (w 0x37542f241f38b26 0x48405e429f8cf2 0xc4c19081f2867f 0x3b52190c63b002e))) (q (q (w 0x196c3308eef067e 0x66431d80170626 0xd861de8016867f 0xffc28e43718c76) (w 0x12944728a9709ee 0x44409087e71daa 0x66419f80bd0216 0xadc15a87a31116)) (q (w 0x23544668005100e 0x3bbc31c863b002e 0x2f6190831306e2 0xad64dc86e11da9) (w 0x159219fcc2d0a42 0xfb41f787631126 0x18ec00b8313067e 0x1b7c4b38ee3119a)))) (q (q (q (w 0x235440380711242 0xd7c00283210c72 0x11a42fd82b4867f 0x3b8c2d6841f067e) (w 0x248436f89671462 0x26dc16287a300e2 0x2f410f8a21062e 0x156446a83711dde)) (q (w 0xd7c31d80170626 0x1431c8321100e 0x177c29c40bd8522 0x17142018bff190a) (w 0xc8418980bd1146 0xe2438440bd8c72 0xc7c18c85aa856b 0xc7e1c482b511ee))) (q (q (w 0x6242a881771371 0x5de31c88070626 0x2a1a19fc43f07f1 0x198425284f701a2) (w 0x3446f3875081a3 0x18e433084a507ba 0x228a068c63b002e 0xdc61908639161a)) (q (w 0x5de190800502ed 0x118420f806d07c9 0x228c2018475042a 0xdc424c849f02ee) (w 0x5c18980d11daa 0x1440385c50c76 0x34631c8321119a 0x2a040bbc7830001))))) (q (q (q (q (w 0x15c42f343718002 0x17141af88e50c22 0xdc42528661017a 0x18e419088cd01a2) (w 0xef631d80170626 0x3ac75181111719 0x258c26885211372 0x201c1de846514c6)) (q (w 0xdc425284fd000a 0x18e419088cd01a2 0xef631d80170626 0x14844dc81911d45) (w 0x5c1898a6312c6 0x117e31c88cd0c76 0x1f9c3d1848f0a41 0x15544dc81910336))) (q (q (w 0xdc41de818908be 0x201c46680bd01a2 0xc4c31c80050642 0x1952002c63b002e) (w 0x15fc30740bd89e2 0x2f426840d18caa 0x134205ec49f0c42 0x64624f862101a2)) (q (w 0x66e2cf87cf0cb1 0xc1430584a915a9 0x77a190c61f0cb6 0x2a5c07e80f70276) (w 0xdc633084a5150e 0xf3446e82a50f49 0xc8435e43bd9776 0x3407b8d848643)))) (q (q (q (w 0x19842528c6b026e 0x23a46c08184826f 0x10fa22fc0830366 0x22d41fc88970806) (w 0x324c19f448f8b9a 0x6d4651433f8806 0x31cc4fa833e89d3 0x160422f86b9011a)) (q (w 0x14fc2e68b9f19c6 0x1afc353805888bf 0x1ee41c68c1f0f02 0x11ec47487d91d3a) (w 0x146398899111e 0x33c4638405988ca 0x119c235847100b2 0x142d8845f17b6))) (q (q (w 0x17345b6875f173e 0xd7c09b816d04c2 0x14fc189863b002e 0x2c3424f833e80b3) (w 0x91c2bc828e88bf 0x188c31282ff06aa 0x173426884cd01a2 0x34604486ed040a)) (q (w 0x227a123ce5f0c49 0x16439c808908be 0x2db43af8b9f000a 0x98431d80170b9a) (w 0x117c452405982da 0x1d7c5cf805912aa 0x9842e68b6d04f2 0x16631d801702da)))))) (q (q (q (q (q (w 0x1d64044845f1139 0x2db45cf875f00b2 0x98431d80170b9a 0xa943ca405982da) (w 0xd2c232887d16c2 0x4123848f0a9e 0x81409b808908be 0x2db4376835f0322)) (q (w 0x195419a80590b9a 0x5c2fc86510b1a 0x98418989910c76 0x1ae440d420582da) (w 0x5c5cf875f040a 0x142418842058c76 0x1f8c03383bd022e 0x6dc0dd8887148e))) (q (q (w 0x29dc5838bd90112 0x237445c88ad0e72 0x17e432a8335040a 0x145cf875f0932) (w 0x6441fc8991026e 0x17345b686ed06be 0x5c189816d04c2 0x206a02cc0590c76)) (q (w 0x1d7c02c8b0d01a2 0xd7c0b68261173e 0x166189863b002e 0x18042fb84af0999) (w 0x13c432b40d19322 0x1db40688058826f 0x5c0b682610b9a 0x6e402d40598c76)))) (q (q (q (w 0x34dc0c8405b80ee 0x14d426640d1893e 0x173413e419187f2 0x218c25c83ce840b) (w 0x9f60da8cec848f 0x8472386631321 0xc461d38dcc85ff 0x15521a5c1c10811)) (q (w 0x154a1e7c55112c6 0x137c086411d823a 0x52086c1af068a 0xbec1c880c3023e) (w 0xf2c0ba8173014a 0x1b2c35a877913ee 0x151c39b872f0e0a 0x5603882950a06))) (q (q (w 0xf4a052c301131d 0x8345e540c38846 0x6942ad8358823f 0x2ffc06e828308c2) (w 0x6960fd85cd0806 0xa0e0108cd50841 0x8340fd8c8510f9 0x205a17dc021106e)) (q (w 0x20dc049808d03ca 0x8443e82fb0042 0x275c201887c83cb 0x276c13182d10462) (w 0x173410681e5051a 0x21f2118c021106e 0x79412fc9db04be 0xb740878021106e))))) (q (q (q (q (w 0x98c11882b11992 0x8340f289db051a 0x8417d88370b9a 0x115403c825e83cb) (w 0xd241068235131e 0x332417d82dd1b7e 0xadc2e682a9055e 0x8c60f28021106e)) (q (w 0x1bc40b82e5021d 0x79411882871ae2 0x20dc10685cd05f6 0x172c64b406f8042) (w 0x8c674283b883cb 0xdf212fc4930305 0x107c11c84f902ca 0x19942d88aaf0b52))) (q (q (w 0x98e2e289be82cb 0x19bc38086411d49 0x27e1f7809e8553 0x11fc16ec403009d) (w 0xb4c6df42fb8b8a 0xc0617d87b885a7 0x26cc08f8bb10f59 0x6321acc7b101fe)) (q (w 0xd641bec9910cc6 0xee65cf87ac86b3 0x1f4404d4421826a 0x26a211c5a7135e) (w 0x1ec4004875f008e 0x28421081870846 0x1eb21acc3591906 0x10840c383590b4e)))) (q (q (q (w 0x32043d643599906 0xd643c281bb0f3a 0x108604587b886b3 0x20aa211ca470f71) (w 0x1ee43d880470cc6 0xd6400384211b06 0xd661c58274808f 0xa5c3e183170f96)) (q (w 0x16413080170f5e 0xc043e287c10c76 0x11c3d9816d0f6a 0x17f4000438b8f62) (w 0x298c524447f8be6 0xe2e570838a891f 0xe2e1c580510845 0x11943f685a50f85))) (q (q (w 0x13ac5eb84fd0a9e 0xe1c37e8c610e42 0x1eec3d382a518f6 0x4943c281890932) (w 0x614268810b0276 0xe2c07f892d04ee 0x3402387b30f6a 0x11e21083010f8a)) (q (w 0x60402a81bb0135 0x9e40238c830b4e 0x87c4da87b884ef 0x61c0238c8304ee) (w 0xee213bc0471906 0x11c64184d101b2 0x1a42a8404784ee 0x11c3e0818901be))))))) (q (q (q (q (q (q (w 0xf416a80f284ef 0x23d401ec3670032 0x3ce0888ab51d9a 0x29c43288b5d14a9) (w 0xa942328b1b0b1a 0xd2c03487850a9e 0x23ac37880f30f4e 0x1f2c1c4849b0dfa)) (q (w 0x1f143e087b70f56 0x11c3d487b50602 0x18dc3e4863b0f62 0x1eea079c01704ee) (w 0x1a2439487af1cae 0x16342d78bd30ede 0x11c3d485d90bae 0x1ed418087c5054a))) (q (q (w 0xf34226821e85ab 0xb543ae87050aae 0xa9423287c303f6 0x14b41da87850a9e) (w 0x1efc3db87ab0696 0x1ed418087c50f82 0x17413b80470f52 0x1765ea8f111c42)) (q (w 0x2ad4766803d06c9 0x126c37e88eb0de2 0x1743d383870222 0x1ec43e4827701e6) (w 0x1edc3d5863b0c6e 0x1ea43da83010f8a 0xf63d98017008e 0x6643c287c10695)))) (q (q (q (w 0x1ed402380df0f52 0x1f2413a87ca80bb 0xc6c31c82b509fa 0x1ec4075812111ee) (w 0x2ec45c484990f76 0x5da079cae31bce 0x16641fc8a49088e 0xe2427e88b701a2)) (q (w 0x9de5a187b88223 0xf43e086510c42 0x34b4152878485ab 0xb542c680d11636) (w 0x1f2c088854f08ca 0x1ecc3da87c106b2 0xc043e2803d00ba 0x17542d887c281a3))) (q (q (w 0x1c046b889ef0522 0x1e3424d820d0f5a 0x1f143da838902a2 0x1f2a088c58d0b9a) (w 0xc0407981110eda 0x1ea43d9803d00ba 0x173406887b5008e 0x8340f287b88223)) (q (w 0x346068811102a2 0x145c23f86b90001 0x1f0418782770a52 0x1ecc01e805d01e6) (w 0xc043da80470f52 0x129447b87ba81e7 0x1ee464a8b0d01d6 0x1f2c5df86fd11d6))))) (q (q (q (q (w 0x3443d7829701e6 0x1ecc02387a90f6a 0xc043e2803d00ba 0x1de451d87c2807b) (w 0x3460b886c300bb 0x2a1c28c80eb01be 0x11c3d483010f8a 0x7c22f40f389fa)) (q (w 0x17cc2e587c900aa 0x400d87b10c72 0x1f2c01e87c101e6 0x4463028b0c81e7) (w 0x1ee213bc18d0f61 0x3cc3e08b970222 0x134c07580d081e7 0x146452480df07fe))) (q (q (w 0xc043e287c101e6 0x1f2c27e80470f52 0x126c02e86fe81a3 0x1f2c27e87c504ee) (w 0x1ed4180851901be 0x29c43e4405d808e 0x149c5b384130c6e 0x1eec08987a7185a)) (q (w 0x1ea43e0801700ba 0x1ee202ec0d1008e 0x1eec4728a4907f6 0x1ea43e087a70226) (w 0x11e40bb40f3808e 0x44628c8c2d0002 0x1f04068805d01e6 0xe4c08887a680bb)))) (q (q (q (w 0x1f043e587b500ba 0x1741c987a700d2 0x1763da87c10f96 0x17428b87c107c5) (w 0x1c2f1808081a3 0x25d400d8103038e 0x423c8b2f1482 0x14b44bc851701a2)) (q (w 0xf402387c100ba 0x17413a815080bb 0x1a245788cc68103 0x34b40e383a70622) (w 0x1f0404082e30672 0xf432f80470602 0x20602e85510a9e 0x71c1d386150d11))) (q (q (w 0x11c18087c11a5a 0x1742a8854f0cbe 0x13ba068c03d005e 0x197c18087c1169e) (w 0xf4040801700ba 0x9dc06883f307de 0x2c7c0a440818102 0x1742a787c10f72)) (q (w 0xcd410680ee81a3 0x1c142ab83cd043e 0x3ce1528a450eba 0x1fb414b8609043d) (w 0x1e9c16d83930f5a 0x1e141a58d2d0156 0x2ec43e185b101e6 0x63431b87b10f92)))))) (q (q (q (q (q (w 0x11940c480d1002e 0x1edc3d5854f0aa2 0x1ea43da87c10f7e 0xc043e2803d008e) (w 0xf602e80810f96 0x11e1e583c70551 0xd4c17683e90391 0x202ec39d023a)) (q (w 0xdbc24a4081891e 0xb72055c44707e2 0x3ce3dc80d18b96 0x524586849f0319) (w 0x1ec43e087b901e6 0x2662079c03d0042 0x1eb2088c4ff0a02 0x476474879d19da))) (q (q (w 0xf0c0d485910312 0x5a0a8c5730f7a 0x3c9c710417798d2 0x6a6346880c831b) (w 0x1eb403b816f0845 0x2143dc41c98f3a 0x35340e480f7030a 0x2ed20e4c7bd0312)) (q (w 0x5a13bc6ed0102 0x3c407942a98cc6 0x10dc26d81fa85ab 0x5a16ec0210b26) (w 0x86400b42ed8eda 0x196c3138edc8433 0x27ac0a58e54861f 0xc6e4a580168623)))) (q (q (q (w 0xd1a19cc0011605 0x1fbc201875100a2 0x177c6ae436f8a56 0x32521c5c58308c2) (w 0x276c431820f0206 0x40e003800d011a 0x391c2958ae70ea1 0x2f343a8420f8206)) (q (w 0x83c4ed8093041a 0x391a081c36f0206 0x40c1428587179a 0x228c04680930ea2) (w 0x4142b5829e8127 0x83e1d68f348207 0x1ed21b7c3eb0f71 0x6b43d643a782a2))) (q (q (w 0x1fcc0d58676876b 0x1ea43fa88090f12 0xf0e33988088773 0x1ea21e3c6030f11) (w 0x6661e381ab0332 0xf1e090838906c9 0x3bbc51385091da9 0x20bc3e9884f0212)) (q (w 0x310c408830f06d2 0x42c07e82c50696 0x6f44f589410f1e 0x26e4130899d1caa) (w 0x55a0dec1f90042 0x34520abc1c503fe 0x129400b41f986a2 0x8a62f5822883ff))))) (q (q (q (q (w 0x5a162c661002d 0x183400b43698c16 0x7ee2f581fa87c7 0x5a1f4c601002d) (w 0x17ac25643f18bee 0x104e32d801687f7 0x5a210c61f002d 0x12ac00b4423893e)) (q (w 0x11fe2548016889b 0x5a249c5eb0ccd 0x188400b42e385c6 0xb961728016893f) (w 0x29c2252ca43002d 0x2c1400b44a98bd6 0x12b653a80168957 0x2d9a257c90d002d))) (q (q (w 0x2c5400b44b98bd6 0x13ae411801689bf 0x2e5a277c5eb1769 0x239400b44f18bd6) (w 0x14762f5871889eb 0x5a290c5eb1729 0x2f3c00b45298f1a 0x14d62a080168a57)) (q (w 0x2e9a29ccc6b002d 0x17ac63f45418bd6 0x156e5ee80168aa7 0x5a1fec5eb07f9) (w 0x379c00b4565937a 0x160e49180168aff 0x5a2c2ca87002d 0x17ac76545918d7a)))) (q (q (q (w 0x3762f580dc8b3f 0xa4a2d2c5eb1525 0x17ac39a42938bd6 0xf861f080168b53) (w 0x5a2d5c5eb1c8d 0x128c00b40018002 0x10ae21580168947 0x5a2b5c56b002d)) (q (w 0x1d7c00b45ad9126 0x5760ae80168b93 0x39b21adc5eb06b5 0x29ec00b45df8bd6) (w 0x1fe2f5807e8bc7 0x5a182c305002d 0x397c00b45e7939a 0x17ce2f58dde8be3))) (q (q (w 0x5a26dc4db002d 0xf5c00b401b8036 0x131e263801687af 0x5a059c5eb0165) (w 0xdc00b4325864a 0x17de2f58b8a806f 0x109a113c227002d 0x17ac31544278bd6)) (q (w 0xb601680168bf3 0x5a139c273002d 0xab400b45878b0e 0x7be0f78016855b) (w 0x5a1d9c3b3002d 0x149400b43218642 0x17ee5bc80168a4b 0x18c20c8c191002d)))))))) (q (q (q (q (q (q (w 0x4dc00b45fd8bd6 0x117e22f8016826f 0x5a13ac275002d 0x7cc00b40bd817a) (w 0xdc61b8801683e7 0x692300cda7002d 0x17ac03441a58bd6 0x180e79c801680d3)) (q (w 0x5a247c48f002d 0x20400b435986b2 0x2ae2f580aa8103 0x5a0d4c5eb0351) (w 0xc3c00b45eb9cce 0xce619c8016861f 0x5a081c103002d 0x19c43a4017837a))) (q (q (w 0x6f60d7825880cf 0x96607e8cf30579 0x96215ecdb107f5 0x264212cc5cd011e) (w 0x841e846058552 0xcfa305c6050c13 0x38446388c9305d2 0x173c07b81fb16da)) (q (w 0x182c04a89b50b0e 0x206a174c25905fe 0xba409a81390bb6 0x108413042e984b2) (w 0xda462183790782 0xba40b6842b0552 0x77401a81df024e 0x4e412c81eb03da)))) (q (q (q (w 0xeac1e042ff826a 0x7ac0f6812705d2 0xeae09a813904b2 0x31c40bf89af0b3d) (w 0x7a40f688210d1a 0x4d409c825903d6 0xeac1bc417f85fe 0x4d401a81dd02fe)) (q (w 0x27f201ac13904b2 0x11fc268417f83fe 0xde667b881085ff 0x3dc01a8953030d) (w 0xdf41bc80f7023e 0x28ec42f425984b2 0x1bfc12387791072 0x219442b83cb0a06))) (q (q (w 0xdf4428885d10aa 0x197c15486d50312 0x199401a855f05d2 0x26443468d890522) (w 0x3a241aa424784b2 0x1bfc43187791476 0x1f4c1e589610a12 0x214442e885510ca)) (q (w 0x6241238c3d0c76 0x197c1548a2f0daa 0x3624148866505d2 0x264434680350abe) (w 0x91e12c80890496 0x23a4329858f10a5 0x214443283930fa6 0x1a346c4865f05d2))))) (q (q (q (q (w 0xbac4c882a903f6 0xd42af82470702 0x18ec12c824b001a 0x39c201ac9910552) (w 0x91e08b8509071a 0x265a12cc1251361 0x25452385db00a6 0x2bc0d2849685d3)) (q (w 0x163c526842d0a42 0x291c4f1843f05d2 0x3400385cd0806 0x5340b340078112) (w 0x4cc2eb4089819a 0x33623582a0815f 0x3904099c1af02a1 0x1e742ff414d9992))) (q (q (w 0x59e68987b082a3 0x215a0d2cc1b10a1 0x2cc44bc87d30346 0x23a440842a190b6) (w 0x1f4c13ec79d04fa 0x68c3f888510f1e 0x6240cb81af035a 0x1e3c0ad87f086fb)) (q (w 0x14b43e9819f0316 0x1ec4150837d10ae 0x1fc41bf88568543 0x216c3e9818b0346) (w 0x11442e0437d8f62 0xc34185868b02d6 0x2b4c5568b6b1b1a 0x215a0b5c3b11e26)))) (q (q (q (w 0x21440d7838d86ea 0x1ec4150818902d6 0x65c1c6416b86fa 0x1ec41be816b0fe2) (w 0x6b4234885682d7 0x5ac3c782a10f62 0xa8417c88508543 0x1ec2150c16b0f1e)) (q (w 0x1e3c15087d3033e 0x62c3d8416b82d6 0x306442b418b8fe2 0x68c2a888568543) (w 0xbe63e981890f62 0x1922150c2a10fa5 0xc4403e881101ee 0x313c6198a4900b6))) (q (q (w 0x216c2aa8d1f091a 0x6244c382a105f2 0x18dc040437d955a 0xa8417c885b0aaa) (w 0x2df40c4837d10c6 0x5a17cc2a10312 0x6242aa80ad0b56 0x284150816d0a7e)) (q (w 0xbe415988331b1a 0xa8417c8d8d02ae 0x1f4c0c587d302ce 0x204200bc7d3034a) (w 0xf8a050c07700fa 0x216c1a540ad81ae 0x2d9420b8a5681af 0x1d5427e8c2d0ef2)))))) (q (q (q (q (q (w 0x21742328a450aa2 0x5ac2aa829110ca 0x55e42d80170312 0x15440ab8e7910bd) (w 0x55e00b818910b6 0x146423c86370001 0x15544318167985a 0x62442d81570aa2)) (q (w 0x59c2aa4157802e 0x5c0c4885b0aa2 0x347c117416790c6 0x1e3c0d5885115ae) (w 0x5c0c4885b0436 0xd4c619418b8f62 0x64c428878f162e 0x59c0c587f1032a))) (q (q (w 0x1ec400b818902ae 0x6b413e878e82af 0x21440c481970fe2 0x55c0b3c857035e) (w 0x2b5a0abc0170f62 0x59c00b418b8752 0x9f400b41678f62 0x39844a041958312)) (q (w 0x36b46688811187e 0x5c0b381890b9a 0x363c2aa41a582ae 0x38c0358527034a) (w 0x36d41858cef032a 0x5c0c4885b0752 0x59c0ab81f503e2 0x6ac1a5878e80d7)))) (q (q (q (w 0x216c03580e390a2 0x1ae0b387b1002e 0x1ec400b885b01c5 0x5c035818b02ce) (w 0x35c0b3406b82ae 0x1ac3f881930f1e 0x11a200bc0170f62 0x522035c1c3193a)) (q (w 0x133402780e38846 0x16ac0abc4030b96 0x149c194416790b6 0x65664e85508317) (w 0x195432882a50985 0xbec5a184bf10be 0x119400b885b161a 0x146400041a58a9e))) (q (q (w 0x62e0c5855083e3 0x70c42881a50f1d 0x35e06b81670316 0x216c06b801f1859) (w 0xe9a00fc85302ce 0x35343fd40d7835e 0x18ec0b541678a86 0x1e7440b416b8042)) (q (w 0x6f40c5cced11d2 0x62437783a71102 0x1a8c00b41a58a5a 0x1bbc0d285730c76) (w 0x6960c4852d02d6 0x22020dec1af081d 0x6f61d381bd1b52 0xa9c0cf815b0f25))))) (q (w 0x6f406f87d70f6a 0x57c1bf415b834a 0x37c0de815b0776 0x16120adc16b034a) (w 0x34e29c817701a6 0x7fc1628a970b59 0x15f90b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666289266),(1,36271648783038509220282407),(2,16173719607),(3,76472896951287952822067315),(5,1026919682631073927),(7,1026919682631073931),(8,16980582641),(9,657604719695413264),(10,1393932703973667667987760962823637930990624785),(11,12214255649),(13,12550856818),(14,71946493676246668789299004826024402958),(15,123707273224246),(16,1581239),(17,7674741838959682371724),(19,136905372598448),(20,864778000343892001),(21,517286689366230118061172669833153459150879),(22,896319142465953906),(23,1139534413333717165),(24,1008923428546789520),(25,19647221536763092773609498),(26,12550791327),(27,8892402625597536297074),(28,102816686727315),(29,20771479611373918284407259527203119136),(30,15101067288),(34,1121499123834839191),(35,309521583996838996413585424416),(39,130855844044998),(42,13892706442),(43,14056981969858187427872),(44,788217349924118560),(45,7121235941104731431051),(46,76473745596118425709011104),(47,1080977173151883311),(48,71333560175304735051579531),(49,68916852234211894783967389),(51,8855301948774091194429),(52,1026944424930943091),(53,1026944423991713949),(55,12281446446),(63,6863013051470286495859),(64,8412728729037776207986),(67,14508844018487257410486286),(68,4462669911486872350414054800588938),(73,1116995523670302840),(76,927828394523099279),(78,123709286916241),(79,1085492868415037579),(80,6715330995445109481526),(81,10551947467966604615705),(82,833266548525621398),(83,1080966727188471920),(85,616566683415326498249984049267),(86,9224471030622978203762),(87,7464223873909382364845528995692578),(88,53198934889708114599313542),(89,9187460449436949430387),(91,8043483056850581823504),(92,4543774792309250267784295157448840),(94,1126036810335993970),(95,309514329630138465305336471574),(96,12282282131),(97,136129065463146919049809389030130734678022),(99,299613830707999702000601530415),(100,1116980128896860280),(102,18777373921608059924054163248659177506),(103,139104932995285),(104,1704143),(105,1017933924792713330),(107,1008911876157349921),(110,1117024664151515251),(111,105563720744993),(112,113253388902423),(113,8412728723540218077298),(114,76472970648196653763518603),(119,1121499123901980838),(121,1843224),(129,9187564041575838580850),(130,136905372598445),(132,986376289995858059),(134,36573585072016539659739153),(135,6752310067930112245898),(136,117269494288334069109948482),(138,453138950417373309717425946650),(140,36574175444396339576037408),(142,720663362090967064),(143,842273747377504403),(150,986401578629161094),(151,9335038892432046801043),(152,828762946549137542),(153,123151812403233),(155,619045284278017206660703117426),(159,986401580642582675),(161,619036518643388704525888225426),(163,160950341171361675045633237014),(164,1026944424327389391),(166,8265006135117924859937),(168,67705749572681483053834336),(169,343044507239979073989135416893476788502544),(170,390660774542806199975480254115423709274138),(171,125359426756722),(173,139103052914721),(174,6899865994574192230514),(175,8080628767471679979574),(176,56826155070416369027793036),(178,7708211984171665776226566818062434),(179,123155906789409),(183,914318695957930123),(187,124259512238194),(191,9224358438433203503218),(197,7084270387666558787648),(198,75262753524965619476340760),(199,1026937276964724871),(200,75567051231399208229077106),(202,1026944423991443613),(204,86871082803233),(205,1121528814340014249),(206,50180385222982426264936842372453842978),(211,85771571437601),(212,138001998200947),(222,123158188490785),(228,1008892088169013272),(234,8301877093721260433441),(235,23757471843),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,13578425000094364835885),(241,50475051297868320851886094),(242,15570952358),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(247,995408780903792754),(248,1013431426018943090),(249,136905372336242),(251,1135044011469906035),(252,1121502422638174368),(253,1859699),(255,14698569842),(256,1072111387911702669827462397966),(258,124258102993071),(259,1121499123834757255),(263,114857251103380091947417665),(265,343044507118220237439298888728319677956126),(266,8892357580805170086086),(267,86871888756769),(268,9335174029558261620850),(270,1121502421430042769),(271,1425454),(272,1013412731167154326),(273,71938724025357503626002578),(275,986386186137419890),(276,837768498751094899),(277,8781487945385206186150),(280,76171514199743421360849076),(282,9150666055327558344870),(283,15637487750),(285,9187487451792253632545),(286,7084198277837396107289),(287,15973703794),(289,981897980947972123),(291,940939013525403961419945697309),(294,86446239720617418101612566),(295,932351236409311377),(296,842260551895662620),(298,2973983),(299,986401580642394259),(300,788217356501565579),(301,824246153520504977),(302,136905372573872),(303,465519862336859903924739653771),(304,16643448862),(305,16980517083),(307,1121496924475957398),(308,279801350429790208583092281358),(309,8043618172539943247899),(313,1139547609687761010),(314,139104932823154),(315,76171514199761565450379470),(317,11142342363015744405542),(321,842273746303631424),(324,16174768242),(325,101167352160403),(329,7785363769252576936051),(333,95664692748331),(335,9187564041573959565480),(340,16845856882),(342,76473745596093685287944306),(346,86745039536134485736423450),(350,594279228978066643760893263987),(352,1121528811319795872),(354,16846119026),(356,510089330454341530720602865678),(358,1080969475564880016),(359,864792845495992497),(361,101167352111155),(362,123698749366295),(363,11289920813158069854226),(364,97318390079534),(365,14295687315),(366,9298280541960933908654),(367,8781587041620981850251),(369,102816619585650),(370,100617327632498),(371,113813010653318),(372,7637744776268110512262),(373,56826413423925238221193362),(374,16980492402),(375,72543814259587258091184289),(376,1080984870673580113),(377,76472970648196653763477643),(381,16175079631),(382,13356577748427033296938),(383,10067533938),(384,16175079448),(385,824246703410520199),(386,1139547610090717298),(387,9335043413625672417484),(388,5866744738157469376545),(391,1139542660073562226),(392,557138911256871090398849777802),(395,37782879758955350617096239),(397,9335178538107167719538),(398,1026944424931369167),(399,309512515282083773737479692314),(400,76473745587108477205397618),(402,1121528813467312242),(405,138554639917225),(408,8597025012095827361942),(412,9335174027361251868786),(413,9298244505467333542065),(415,1071973273439895694),(419,932356186829086859),(421,125359426347153),(422,9224385467181216030859),(425,136902151053472),(426,1121523863450468520),(427,123158188392481),(428,1139547610225057906),(429,1135044011469987955),(432,16980516978),(436,1126034062429274226),(437,8301904130712389525639),(439,7600351325333154422810),(440,1022437525694963826),(441,13614206068893428342816),(442,139103321694353),(444,716152614362857526),(445,9224218816401005461676),(447,1139536065151099025),(453,614090198910676362088974450830),(467,123158187483160),(470,1135020366264541245),(473,9335178522162302787698),(474,5387070839945555091473),(476,5111761489374380171312192385843230),(477,85771571175457),(478,792357796324364807038459904032),(479,1139547611097563361),(481,1135039058096791582),(482,16644686017),(483,94905288935630121780789279),(487,1085492869623144608),(488,13825917043),(489,123314123386405014953541657),(490,139104932995241),(491,1121528810648805490),(494,1126020867820241035),(495,896368328807712184897381171210),(496,842273746303672434),(498,27506087995559712257204238),(499,2434178864865653355518960026845218),(500,138003944726642),(501,2398346975798534291481),(504,138005152817266),(506,1121502422235349149),(507,87971601735822),(509,981901281160478835),(510,1135044010866090099),(512,13577312604387119996975),(514,9335079442422691332250),(516,1026944420837302417),(517,1013416031379906705),(521,16980598898),(522,34155991687204313848209440),(524,6752292045284460085382),(525,932341339932188702),(526,1134992875118633051),(528,139104933027954),(529,14295916658),(530,86445796998759649072373782),(531,13892894835),(535,1013423729169129617),(539,9298280541963148509358),(540,986388934379659398),(542,19647258389713345988214801),(543,1071970524526592142),(544,123155906691105),(545,1085487370924056752),(546,824246703410528401),(550,120410684416114),(551,309519165923766780675810918429),(553,136352327688256),(554,124806851911818),(555,136905573720233),(556,708167595791243854139286085654),(559,1071970524190589042),(564,123709823656093),(566,132505111232681),(567,927844338112880774),(569,927847086824071227),(570,1085492868750647503),(571,86446239720617418101612558),(573,1080987069696835665),(574,9150449852303505703046),(575,14161174642),(578,1085492869623087313),(580,1085492868750647441),(581,113253657468971),(583,8412728729038447321202),(585,1135045109437907059),(589,11806740428032691372064),(591,136905641074802),(592,136904768463029),(593,990912328840626290),(594,120410080493682),(596,1135044010866016371),(597,76171551124775459412918386),(598,842273746773524594),(599,123709756645490),(600,98416962232458),(601,132503030833198),(603,517249969341432039186687935647780430217282),(604,119860996128883),(605,12765583798204147130397),(610,136901480063142),(611,14698274930),(619,1139531116342124698),(621,1121523863517569138),(623,136905372639346),(624,297135835857880420980431011864),(626,1121502422705283248),(628,869282149794168971),(629,1126024166489366642),(630,139104932528309),(631,9298280541963283046515),(632,14631379059),(633,100616925012106),(634,14698463346),(643,1059731987518848873676346228762),(648,2515266406971510306941989988876316),(654,837770146676269171),(655,1139536064883155144),(656,119860794826867),(658,9224241334399343476850),(660,12282126450),(661,136901480063090),(663,986376289995956359),(664,100617193595030),(665,9335178538109181067445),(666,990912325082046578),(667,13893034143),(669,589328374445270574476238848157),(672,6863013045421294633075),(677,8892402627795620307104),(678,13893034119),(681,542276074777694998431874039923),(683,8782530966338704681682979587874833),(685,559615093345517799776568885302),(686,1080964526017429616),(690,1139547610090455154),(693,136905372377202),(694,8855301933380122583070),(699,37783396411922745173434400),(702,1135009371148263485),(703,14697947250),(704,1135026966690013277),(705,1139547610493157490),(706,14698070130),(708,8855419042361449373723),(712,1139547609687883890),(714,824246153520488583),(715,111230473644536201537716272),(718,14508844000472858901004305),(720,1116979573369020446),(721,111225787599529898595065903),(722,16644685939),(723,1171591),(724,8781668094868395991155),(725,16644489331),(726,1026941125792465010),(729,111230473644509812654211102),(730,67706967134359789363265632),(733,986394431937814670),(735,1013397337870090382),(737,136905372393641),(740,10671513714),(745,111234162421339913628229664),(749,7637740263871517638790),(750,7121280982050149761170),(751,127556637737075),(752,100615447625752),(753,842273747041992818),(754,136905372745894),(755,139104932921458),(756,1085495067303846033),(757,1139547607271809138),(760,136902151151730),(761,1135041810433212531),(763,75564763627946491797192819),(764,1103501769634365555),(765,16175030386),(766,6863013050369096867955),(768,824250001945419890),(769,14698537074),(770,12550791282),(771,619038935314314707081465405579),(772,13826007155),(781,1071980968410489001),(782,932347937874485393),(790,309512515282083774287235506198),(791,136349106462736),(793,1135043461982617785),(794,2048046),(798,279805884528870633537433624608),(801,37783396411922745173442592),(803,74960485190087913254469782),(804,1121520013012025489),(806,14508844018487257410519054),(809,1080969475833340048),(820,810742502202245148),(825,1080950780377014302),(826,76473745668177119258583212),(828,1026919682631073959),(831,139104932995265),(840,14351864145614343323654),(842,3579078226246335963158),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,1080969473349263407),(849,824246703410618513),(850,34154552733070276633559054),(851,3547451),(853,1071958978312134825),(854,85222285762590),(860,13892665478),(864,3579078221848289452046),(869,3547423),(871,136354475810912),(872,11585037196439035723823),(874,788217906391629963),(881,13577312604388730609711),(882,132506319249577),(887,123158188507169),(888,3383611),(889,309519165923712734181814820878),(890,7600927852063739846801),(893,711649014735487006),(898,3547457),(899,3219811),(901,215512333041718),(902,14647165200672710262850),(904,14942313105852063088706),(905,15052993570294320398402),(909,16643448856),(912,3383643),(914,3514715),(916,1130540411238703316),(921,3023201),(924,1080944184179867760),(926,8781492448984833335435),(928,1008911880251637793),(931,3383659),(932,34155991687204313848086545),(935,702641815480746012),(939,1139548160517701813),(944,297140974714950986839901093940),(951,127558516924591),(953,11806208973589243494429),(956,3416445),(957,9224214307853307166858),(959,8377254202826782809875593961103402),(961,121510666305743),(965,1126015917870137491),(974,87971601719431),(1000,1695891),(1014,34156139261156903793066016),(1015,13892804755),(1032,819735405792378934),(1034,837749804301860922),(1035,864771402066083904),(1037,113259496685702),(1039,1008886590141939808),(1043,74962256325243355343700102),(1045,2048207),(1050,119860727767244),(1052,616566981956874076480680198176),(1055,1026944424327372960),(1057,309519165923789306921090285597),(1058,136905372745935),(1062,44131105699797613446176793),(1080,5387097863744825860129),(1108,10403102867),(1120,98967590600810),(1140,87421711687819),(1141,3383583),(1147,10551947470165694996502),(1148,1292568830941724704),(1149,8264979067335235330075),(1150,3383599),(1151,12986944725439260139551),(1154,1121523862846480534),(1155,8855148803293056737310),(1156,123709823656095),(1160,1026937277300465809),(1161,8412670174545636294795),(1163,11806425149669892284448),(1164,2482463),(1167,10551947470165694996494),(1172,1013406134097330321),(1174,100615985512590),(1175,6752310067928769839134),(1187,14508844000472858901004302),(1188,1414215499172503602),(1190,19647258394216945615552526),(1195,3514721),(1198,41875550106098430973608688668591390752),(1203,3416379),(1206,1134987379708313724),(1207,6862904954082770862138),(1209,8412728729038447321295),(1211,13960339658),(1213,16980517051),(1214,100616723611694),(1218,2398328957001978265617),(1220,16644686006),(1221,3547439),(1224,2048175),(1225,932347937941610635),(1226,6752224489640513683602),(1230,136351656951838),(1234,14295490707),(1236,100616455241875),(1237,864778549428609088),(1238,87420772114478),(1239,824241204979908742),(1244,136354475720800),(1248,19647258394225192422604814),(1249,120407261962387),(1251,3416411),(1253,1292595222710714416),(1260,2048241),(1261,100617059385486),(1264,19647110820264355939139598),(1267,106390084321065885076029457),(1268,1080959577744744497),(1271,3481969),(1273,1135030266030686301),(1276,19647110820272602746191886),(1280,9298010295746184970396),(1281,94904624852840169098043423),(1289,11142315338119445266446),(1291,1013416029702013078),(1292,950361788171845811),(1293,16712081592),(1296,1116994973847191595),(1300,932333094467453063),(1301,14020088509751603503133),(1305,132506252443855),(1309,14020088508102268911676),(1310,16712106089),(1314,13577366650333239574576),(1315,13893189774),(1316,1026944424931451080),(1317,7084252354570109820987),(1318,8781582533071002132619),(1326,16710967353),(1330,932356186829086879),(1331,1085491219147604166),(1345,1013397337668722827),(1349,1292583126337929242),(1355,1126020317460406426),(1356,6973675491067398676618),(1358,708167596529302829302429376544),(1359,130855911104678),(1360,1292566082363932698),(1361,9224362949183415107788),(1363,9335178535360402260172),(1366,869298093987979409),(1373,66498742345067554189582476),(1375,14094557334),(1376,842273747645841542),(1377,9150666048727602815144),(1379,9150666048727602757678),(1382,16980492475),(1383,101167352119342),(1391,1585381974309830688),(1393,1720455),(1396,136351925035066),(1398,14094360711),(1407,16712106225),(1411,123708817023135),(1414,1720527),(1416,96718234826095207838384153),(1419,106114483200145),(1424,1957934),(1426,130857454813223),(1434,981886983818403975),(1436,19647258430245742634549270),(1444,1445724207648178236),(1446,13577366650333239771216),(1447,626473226929687871399392805064),(1448,1126006022265364637),(1449,1228883),(1450,16711614581),(1456,34155991687204313848217632),(1457,11806425149670160719904),(1458,14020088509751939129436),(1462,136905171419337),(1470,123708950970513),(1476,1228935),(1478,29319845686869884500394006),(1480,828762947488833683),(1487,1302663),(1492,1017927327454445702),(1493,1646742),(1496,1499271),(1505,1139547610493149365),(1506,1121523865732325550),(1507,819746952006787218),(1510,102816619479187),(1514,16711606441),(1523,34155991763780352531103776),(1525,1126030213669077197),(1527,75566276427615165891543194),(1528,544757697290793402271590924428),(1533,819742003734659211),(1535,15571108047),(1538,1657452763560935472),(1540,116009685147786),(1541,75566276427611317466275994),(1552,309519165923712737481087778833),(1558,1026944424931295389),(1567,1013412731167154318),(1569,6899902026121131114550),(1574,869295894964723857),(1580,1657454962584191024),(1581,13288923274),(1583,34155991687194967395319822),(1584,19647258443765338347929626),(1585,98416425255046),(1587,8781487944834846253198),(1591,101167352111254),(1592,8781438389294415822982),(1595,8781668101465398689926),(1598,67707557569739948162424879),(1600,102815075917971),(1601,87421308977176),(1602,15168299174),(1605,9335151509361906786461),(1610,1695894),(1617,720663362090942603),(1618,927828394320977935),(1621,927843788424183835),(1630,986391134678106271),(1631,96768768688270),(1638,1085464278964977830),(1646,824250002012627091),(1648,1080977169931051089),(1654,87971601817747),(1658,96217939001479),(1659,824246152782233734),(1662,824246152782291087),(1664,87421510402183),(1665,510083890325488161882828259462),(1671,6936818046562083356826),(1677,1135028616763613340),(1683,115460936024210),(1684,6457072074813548388382),(1685,9298280541963953766569),(1688,837769589873303595),(1689,136905372827824),(1695,9335174027362191507637),(1696,9187577554575019221164),(1699,869298093920878737),(1702,86871888371745),(1707,16779190447),(1714,8855450586257318068368),(1720,1071953480082833547),(1725,9187347845151808798750),(1730,9224358440632226857098),(1737,37783211921949165929889821),(1765,589321724873593299405102047376),(1770,124806650757288),(1771,8412557571359201657000),(1777,15973703867),(1780,6899906541816393212058),(1785,68915671629080378624761991),(1800,16711688361),(1810,1026919682631098536),(1812,113261778665640),(1822,9187564040474582171816),(1823,16175194158),(1824,1008905284121591904),(1836,122408351372412926619615298),(1837,6863017558368784269427),(1841,1121502422235340957),(1852,8892357587952934846621),(1858,136905372442797),(1861,1002758937318736161087940681743),(1863,106393515834313753963986976),(1867,8265136755452319170704),(1870,981897978933895195),(1877,986401580642427014),(1881,264946673867810079443064709137),(1883,6973711525362110013470),(1884,131955220783213),(1890,1139547611097333965),(1892,1026919682966642856),(1900,1080977169930657839),(1907,11142761194482622128142),(1909,1080966172666880043),(1910,5111761487559441564054505501360142),(1919,869297544030847121),(1921,58337459954917691727519774),(1927,12987624833855320195104),(1928,139104932520117),(1933,1135020366264803421),(1939,1121502421430018193),(1944,138554572914797),(1945,113260167438369),(1946,14020660535080577105980),(1952,131405733748886),(1961,86446239810705903323439126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae0a0857f0ab5 0x13ac0af41a581a6 0x13da0afc1a5058a 0xb14069815f02d6) (w 0x15ec11f415f83fe 0xa7a0afc15f09ea 0xaac50d8aff061a 0xf541aa416b8562)) (q (w 0x15f4525888c834b 0x159c5ff889a8437 0x1dbc10f422f8ad2 0xa8608085fc84fb) (w 0x7f4401858d18bd 0x7ec642884517fe 0x11942f0810d100e 0x9437d804d12ee))) (q (q (w 0x1e2401087f5052a 0x1b406a841b043e 0xdc1768212821b 0x119408681ff0036) (w 0x1fd40d885cb12ee 0x1bec02687890042 0xde11780d5004a 0x342086c22f02ad)) (q (w 0x16820abc22f0292 0x201a0d8c3350caa 0x6c431b8b61147a 0x119424081990ada) (w 0x12f451988030a9e 0x1fd40ab8423097e 0xc9c32a41578042 0x201c109c4270363)))) (q (q (q (w 0xa9621184bf0c6e 0x8bc04f89130429 0x8bc48880d0813f 0x179c08c8806854f) (w 0x3444ed8417043e 0x178c15389070772 0x1441fc83fb1002 0x10a42168053009a)) (q (w 0x55c37787fb0fea 0xa9404f88030042 0x132c06a854d0df6 0xdc523409f845e) (w 0xde04f81570ff6 0xdc03d891108b9 0x132c37d82a5013e 0xde11780d50a9a))) (q (q (w 0xa1a04fc54d05cd 0x76c0f484f305a2 0x3542e7808d1812 0x792046c54d0042) (w 0x7f477589ef180a 0x5d44a380870d8e 0x43406886ef08ca 0x1a8403680eb0036)) (q (w 0x27c010808d043e 0x21e1178215006e 0x3440d48a9f17dd 0x251c0fe822f0b96) (w 0x62441f8740821b 0x12425c810d045e 0x87c04b86a1010e 0x840758215011a))))) (q (q (q (q (w 0x1b401b809f0a9a 0x1b043eb4087845e 0x108a086c87f1102 0x21c4a381fd084e) (w 0xdc1a3821f01d6 0x58c014415780da 0x2dc2a340298312 0x58c0868c7d052a)) (q (w 0x299c22d81cd08ca 0x23ac350872d0b8e 0x87c014817502ae 0x3ac1a380490082) (w 0x1b401b809f0042 0x21c25e84c1093a 0x21e14889e08053 0x2340988ccd066a))) (q (q (w 0x76c40b80970332 0x3ac03680291812 0x27c2a6802101aa 0x2a2a014ca47006e) (w 0x1e5c3c884590242 0x66411e80f2811b 0x6c4229409f8e82 0x219c00d85f9084e)) (q (w 0x1e4c43f807107ca 0x1ae4216841f0932 0x35401b8021013e 0x117a038c0290a9a) (w 0x167205bc427153e 0x2cc317410d852a 0x434193808d0036 0x10b403880b703fa)))) (q (q (q (w 0x27c20f84990d72 0xa42e584610042 0x3ac06a80370a9a 0x31c402989da80e3) (w 0x87c06a854d0b96 0xa1a038c02900e2 0x25c0988335010e 0x13460481db102e)) (q (w 0x172c04f807100da 0xdc01080d501d6 0x1ae2014c0290a9a 0x2dc23040378a9a) (w 0xa403d83270b96 0x84c06e4037806e 0x120c21181fb097e 0xa403d84611222))) (q (q (w 0xdc09885cb045e 0xa626580d50a9a 0xde10d857d10cd 0x302402a8a9f067d) (w 0x13e2e584cb009e 0x15606a8029178d 0xa601480d517f5 0x1560fd80551909)) (q (w 0x1542118029009d 0x1a3c00384928053 0xd424e8c7103f6 0x173c0a480d501fa) (w 0x108c1178029012a 0x38a003c22f0292 0x7ec5d44055845e 0x154003802901fa)))))) (q (q (q (q (q (w 0x3fc014400781a2 0xa407f800680ab 0xba417786d4800f 0x1c65ff8ba9082e) (w 0x1ee522873313cd 0x13e24e842d009d 0x1184219847500e1 0x3540be8179087e)) (q (w 0x1a3407e8055000e 0xa426584b907d2 0x293435c4087845e 0x132c07e868d010e) (w 0x21e415804f0052 0x16ac0688aff00e1 0x108c21981fb00a2 0x13c04383f3097e))) (q (q (w 0x3f402a800701aa 0x9463b40078052 0x77a027c05508c6 0x13c23180250116) (w 0x132c53280d50b96 0x1ea003c029000e 0x22c274402588e2 0x13e1fd80008053)) (q (w 0xfe202ac22f0695 0x8bc28f4071845e 0x21e117848480f7 0x2a007c22f001d) (w 0x8bc277400b845e 0x2561178b4e811b 0x25ca04bc22f0809 0x8bc6eb409f845e)))) (q (q (q (w 0x2de1178df28167 0x302a068c22f1c49 0x8bc17940d5845e 0x43611785ac81c7) (w 0x30b2098c22f1491 0x8bc2444149845e 0x58e117837e82af 0x392031c22f00c5)) (q (w 0x8bc29d40e5845e 0x5f61178ec882f3 0x19e20d4c22f0c0d 0x8bc0c741b1845e) (w 0x79611782ac831f 0x642109c22f0811 0x8bc14f4191845e 0x86e11783ce842b))) (q (q (w 0x17211ec22f06b1 0x8bc034405d845e 0xa56117831c80d3 0x123a040c22f0101) (w 0x8bc081429f845e 0xa961178e788207 0x652035c22f00d5 0x8bc0b54195845e)) (q (w 0x32540038b0c82d7 0x3ba153c897045f 0x2de0fa8349016e 0x10dc69982dd0675) (w 0xac6117888e855b 0x25216ec4131321 0x3fc2c242e78a36 0xbbe355835c85d3))))) (q (q (q (q (w 0x3252179c4df010d 0xffc03842f981d6 0xc7629e8aa28617 0x205a194c1fb0551) (w 0x9d219dc59511d2 0x96c19d433f8002 0x2e103800a8677 0x36120b9c8f902e5)) (q (w 0x61a103c4a701f2 0x6cc351434780fa 0xd6655081708697 0x1ed43c981930fe9) (w 0x96c68141938332 0x3d4091800d0012 0xd760d087728247 0x5c21bec91908ed))) (q (q (w 0x5d615881751d16 0x227a005c0b70015 0x227a05bc2a91056 0x2afc44f437f8fde) (w 0x3442f84a70aba 0x2a5c3e88430871b 0x18ec162844d094a 0xdfe1bf800d071a)) (q (w 0x78a1c6c20d0c01 0x3dc64a41e3866a 0xea631d85c88727 0x8341d5c29309a1) (w 0x3d41af8123071a 0xec61c983a910be 0x22b445c8b530975 0x26c49643b98fc6)))) (q (q (q (w 0x2426880d9022a 0xd7c0338393001a 0x8444381a1022e 0x3d445687c50fc6) (w 0x23421c9c37f0762 0xf2437e88fd1426 0x87c036833503fa 0x24a40c28b9119ba)) (q (w 0x1c941dc83930376 0x221c03381a10a0e 0xd7c3e2802101ea 0x22b41d887e3022e) (w 0x18ec17f406786fe 0x19e03380f710be 0x27e43508085113d 0x2f34141833503fa))) (q (q (w 0xea442f80210072 0x61c10f818900da 0x2407b80351902 0x19e0338875026a) (w 0xc6a17fc22f113d 0xac434d431b8826 0xe4e158869c86ff 0x1c321d4c2b10a21)) (q (w 0xac438843b18562 0xf0615887128773 0x12da1e7c2b10d21 0xac43b043e38562) (w 0xfa61588e5887cb 0xea063c2b1018d 0xac400e403b8562 0xf4e15883d2803b))))))) (q (q (q (q (q (q (w 0x3321fcc2b109c1 0xac40aa40cd8562 0x56158801482ab 0x4421fdc2b10aad) (w 0xac406141118562 0xac607e8a168187 0x1492135c16d04d5 0x104c1d943ff8552)) (q (w 0xcee010833a8767 0x1772202c0210aa5 0xa942a844098042 0x103e010847c854b) (w 0x97a111c5cf0445 0x172c1c5425f801a 0x105e1a486588717 0x106e16281ff09ed))) (q (q (w 0xfe1b1803f06c9 0x2bfa1b1c3b50025 0x31ba186ca1b061a 0x1b40b940a5814a) (w 0x396c0be833513b6 0x1fe106807f0522 0x77a1b2c2c308d9 0x2d4427d80d3009a)) (q (w 0x8409485bb0a5e 0xed64e181ff058a 0x8400b819704c1 0x4c1848a28883f) (w 0x110458b8d7a8027 0x109c7938f02884f 0x624213c4411a9a 0x10a620f81970a7e)))) (q (q (q (w 0xae40108dd51751 0x2802215c5f10566 0x2ab4058827102b2 0x18ec18d842b189a) (w 0x1c07b8409043a 0x2143ce824f0306 0xa4009400786be 0x4e0c481a719da)) (q (w 0x60c128896f0fa9 0x4c042879d000e 0x8400b81890852 0x1e20f81a3035a) (w 0x8740038e630de9 0x1c799841f0312 0x61465183088027 0x4c3ca40b18312))) (q (q (w 0x107c2138007035a 0x1e29f8189032e 0x6346a6818907e9 0x14fc0038d4d0882) (w 0x353429f8441162e 0x1c01080170e36 0x14fc0e481a68027 0xa4048836282b3)) (q (w 0x47467680b10f72 0x1c009818902b2 0x4e07987bc800f 0xa9a014cced02a1) (w 0x1ab44544091800e 0x2c60b683110296 0x77c08ec63b01a5 0x52e00b81891386))))) (q (q (q (q (w 0x840a580550161 0x2c60c4879d0122 0x2140a5c0011211 0x3dc0ef811d0c76) (w 0x5c0588a170306 0x6243ce80910042 0x32f42588a16810b 0x42a840b1827a)) (q (w 0x2c45be811d8c76 0x2143ce8c8103b6 0x24401080170312 0x242431d8000810b) (w 0x5bc084842f02a3 0x8400b8189010a 0x291c0a540858122 0x12409d80510c76))) (q (q (w 0x1460488021002e 0x22c04881ef1211 0x6240288183009a 0x14601080170c76) (w 0x22e3cf819f0fc5 0x18ba09dc22f0fb1 0x24242aa80810156 0x174409d819f0312)) (q (w 0x1c00980850122 0x2cd41584159845e 0x22c10d83110136 0x4c0c4822f02b2) (w 0x21413c8091000e 0x18dc064408b80a2 0x13c20880ab099e 0x5240f88519010e)))) (q (q (q (w 0x1ac23485550a4e 0x624028808b19da 0x5a027c0850122 0x2c2028c0210c72) (w 0x22e09e82b103b6 0x12c026840503dd 0x60c2a8808b045e 0x1e8a045cc81027a)) (q (w 0x1252058c7e7033e 0x17414a8d1b04ee 0x2c44848b070aaa 0x22c04280070026) (w 0x1440c48091009e 0x12c687825e80a3 0xdac03583d90136 0x14461f81270736))) (q (q (w 0x21413c80910312 0x18ec0f8404f809e 0x176035890900a3 0x2c2042c2770155) (w 0x56c042808b8c6e 0x8400b805d0102 0x6242aa80070026 0x4e11780911212)) (q (w 0x58c5008265197d 0x351c159808300aa 0x87c01a80130816 0x4e0c48091009e) (w 0x1c0c48b170b69 0x8411d89b8809f 0x1540278013000e 0x39041fa86ce809f)))))) (q (q (q (q (q (w 0x13c15f82b900aa 0x202003c0070312 0x15442aa8b7d0c76 0x59c0c48021002e) (w 0x5a003c013000e 0x85c035802100a2 0x154400980070882 0x62400980070882)) (q (w 0x4e23f80ac800f 0x3cc4d581ab0f29 0x1e74514818506ae 0x3f400480070312) (w 0x1e4c0cf87d68013 0x1540c9404f8776 0x24003805181be 0x2600480070dde))) (q (q (w 0x14600380510ddd 0xa34147822d02f9 0x1ae28c855080bb 0xa7c04e80ab0115) (w 0x1554289821b013e 0x1ac07981890aa2 0x35c40b406b8312 0x270c0048007103e)) (q (w 0x206028806b0312 0x2040c4810906ad 0x1ae028806b000e 0xa2040c0070379) (w 0x62a042c0810312 0x20400381890266 0x2160038357010a 0x154400085210291)))) (q (q (q (w 0x13c079408b832a 0x624003808b009f 0x13e003804e8123 0x24404fc1890aa9) (w 0x19a2048c08500d6 0x7ac0f481a10426 0x1c0c4881703da 0x2b60c483f70012)) (q (w 0x1ce414b86f31181 0x7b40f581e912da 0x87c4d28817102a 0x58c056806d0106) (w 0x11940048007013a 0x21404f80f30922 0xa5c18b40838122 0x1ac0c4811c815b))) (q (q (w 0x6240068445002e 0x120404280910106 0x1ae0428091013e 0x1ac003805501bd) (w 0x1bbc03580070326 0x1542035c06b000e 0x2a0c027863b03e2 0x4e40c080ff002e)) (q (w 0x13e028818900d6 0x1446408871102d 0x24003818900d6 0x205c02a81d48107) (w 0x62403580511902 0x13c0418009000e 0x20e0458554809f 0x88430e884d1905))))) (q (q (q (q (w 0x32040278993102e 0x1c0c4806b00a2 0x264c40b81d50012 0x32040048007009e) (w 0x260c4806b00a2 0x6bc0c5404f8102 0x13c1d383570052 0x62400380510012)) (q (w 0x77c2ed8ba8800f 0x1e74676881b0696 0x1342004c8e90366 0x432014c4a701ee) (w 0x1460c8804f87de 0x1ea035c22f1139 0x91410f40818b32 0x22e0a080e2810b))) (q (q (w 0x20613a80810bcd 0xf6a048c2910455 0x229a04fc3af0432 0x16a456140b191f6) (w 0x74c0e882808193 0x29402e8c6e81af 0xd141ae4109841a 0x4560758114823b)) (q (w 0xb4a04cc0990a81 0x259c31683c7066a 0xe2408a88f70d86 0xbe447b41158242) (w 0x49e090850502aa 0x222099c20d1909 0xe2c16f80650152 0x100c41a84430f06)))) (q (q (q (w 0x3182032c4830b8a 0x19422183810522 0x1f9c759862f0906 0x22f446a8a21024e) (w 0x5b431b88cb105a 0x114c090821f03f6 0x169409986e515d2 0x8bc2d2406583f6)) (q (w 0x169417d80648113 0x190a032c3610b56 0xca054c8a50b02 0x1f6401e8241068a) (w 0x2a444b8055113a 0x45410f843d0f2a 0x21f445283891146 0xcc1b788528067))) (q (q (w 0x21a412188a50712 0x8bc032816d10fa 0x9ac01b8b388067 0xcc117889480cb) (w 0x7ec06e4033800e 0x49e2d2803301bb 0x173463780a505dd 0xcc44f40a5843e)) (q (w 0x4262e681088067 0x15140f384ff0771 0x119c235864b0686 0x264410f8119122e) (w 0xe241c188a50826 0x1bf4396849b070a 0x1baa099c8191132 0x31c06282d706fe)))))))) (q (q (q (q (q (q (q (w 0x87c14b80731406 0x64075889d0212 0x1bc448f88f700da 0x206444b813311d6) (w 0x262418988691146 0x660198127112a 0x26443ca8eb3043d 0x11cc452841306ea)) (q (w 0x90405240c58712 0x1bc447b836701d6 0x31424d86fd11d6 0x5b44348243113a) (w 0x225409380190066 0x175200cc22f1312 0x21f2019c5610ac6 0x66003822f0032))) (q (q (w 0x26610680990211 0xa4a062c0c9043d 0x172c17640c78996 0x228c30180188193) (w 0x355c14d41278112 0x2274655847306b2 0x6404482c502da 0x3ac2c2413390d2)) (q (w 0x4ce04480190266 0x14d41ee81df0955 0x22920a0c2c50946 0x106c26b84fd0aee) (w 0x21a40938133025a 0x22400c81ff15da 0xa5c630412d912e 0x32ac239889f0482)))) (q (q (q (w 0x5da099c16d113a 0x14d41ee81dd03be 0x5260ff82c50a46 0x87c0ff8aed0266) (w 0x22920aac019098e 0x1cbc3bc8f350712 0x4cc0a084fd1e1e 0x131c10f81ff15da)) (q (w 0x21a4044801902aa 0x131c10f412d825a 0x1bbc09688968267 0x18e40af412d82da) (w 0x4b409380890032 0x49e117887d045e 0xedc07c82270c8d 0x1d5c34481431532))) (q (q (w 0x2bb41ee8beb0292 0xb140ff841b1546 0x642d281270a2e 0x1454086412d82da) (w 0x18cc19741498a26 0x11541728013044e 0xf740a084ab0286 0x2bb40a484a30836)) (q (w 0x49c09682c503fe 0x8bc0b680190b4a 0xf02009c22f1312 0xac1e340198a02) (w 0x1bfc37887210ef2 0xf22015c3890dfa 0x4b62d781279692 0x1c20a0c4710e91))))) (q (q (q (q (w 0xdf413f4143819e 0x87c0e68ca51576 0x34fc0d88e850556 0x111c2258291044a) (w 0xfcc12e8ec50b6e 0x17140b68b6d0286 0x4c2f281fd0b26 0x526249868e8287)) (q (w 0x50e0fd85c50286 0x85415b8bc31c79 0x164c082802706ca 0x9c0678156804f) (w 0x7ec0a18149004f 0x40a067c0130b8a 0x2a72081c5c50336 0xf3410f86fd11d6))) (q (q (w 0x5b40f9829102d6 0x4c0678a1b066a 0x21a400288528287 0x4141b2821507ae) (w 0x5260a18013019e 0x27cc01b8839112d 0x52426f815682ab 0x33e00980cf0286)) (q (w 0x15e431d8e5b10a5 0x195427686290972 0x83402e41438026 0x1e520a4c5cd1e22) (w 0x16340a183350282 0x31c2684141913e 0x1a944f081fd01d6 0x1dbc10f89e9194a)))) (q (q (q (w 0x12e41e8833502da 0x1964328862903f6 0x33c44b889f0282 0x35c00e41418026) (w 0x2d842c4401d9316 0x194c72d807f066a 0x83404c8dcb0522 0x230c00a407f82da)) (q (w 0x5645688dd104a 0x54c00a858117cd 0x33c23d821f13d2 0x26403f83d08133) (w 0x16340a080cf08f6 0x1fc2e6809880ff 0x1fe0a088970b1a 0xfe44fc8107128d))) (q (q (w 0x10ec20684b50006 0x1d7420088ff0a8e 0x158400e80150e6e 0x27a404c8ca502a6) (w 0x225c31f816d043e 0x5600980cf08f6 0x5404cc1fb0edd 0x50403f863b10a6)) (q (w 0x13442798e28802b 0x8140a480c700f2 0x3c4410681fb1cb6 0x12e42bc8e5a80ff) (w 0x9bc64586290c9e 0x318403684730172 0x38a444e82410c9a 0x5b414b88690486)))))) (q (q (q (q (q (w 0x8dc10f859908ca 0x3c442cd807f1762 0x4c00a863b10a6 0x151205cc0cf113e) (w 0x3b406183cf0222 0x1d4475895711ee 0x5cc37e870300e6 0x21a440c82430f72)) (q (w 0x11ac14b89171132 0x1fc10f889f02da 0x225c0098bd5112a 0x196419a8015019e) (w 0x18a42788071086a 0xf4400980b90ca2 0x13cc04889e080ff 0x1b403c84d101d6))) (q (q (w 0x1742c580c7066a 0x173410681fb1cb6 0x2f9c34f80188123 0x137426c8341067a) (w 0x18f420a829704a6 0x227c40c87b91c52 0x3c445ea88951132 0x3d4c06188fe8033)) (q (w 0x1cc03a88eb12ae 0x245c0b986fd0e06 0x206412187b9052e 0x18a40388435113e) (w 0x163432c8651066a 0x13c40b680190ac2 0x3c44048821f112e 0x33c00a807f07a2)))) (q (q (q (w 0xac24d40158026 0x21a445285810712 0xf4444b8895113e 0x17aa00ac0cf002a) (w 0x9cc1d981e5069e 0x87c01d889c8033 0x227c44c88a5022a 0xcfc44b889510d2)) (q (w 0xae00980cf002a 0x23dc18c80571e69 0x22941c48121056a 0x214c44a88690b02) (w 0x4c0678015067e 0xc7c42b40578056 0x21b445380b1117e 0x5419f802b00ae))) (q (q (w 0xd2414540158026 0x2bfc2f984d08057 0x286c186832700af 0x98c0fd807f8bca) (w 0x162a058c013002a 0x16f471440b9818e 0x1b42061c5330d12 0x1bf4378877f0bea)) (q (w 0x25406183810936 0x19745ea889f00f6 0x2f1204ac89d0482 0x264410f80950b32) (w 0x33204ac1fb0cba 0x2d342cb850b0c32 0x27bc2c68f350cde 0x1bfc380876f0ef2))))) (q (q (q (q (w 0xec2d8849b043e 0x227404a88a50712 0x206444f889903f6 0x21a400a80130162) (w 0x13e1f6804e812b 0xbd40eb803f07bd 0xec41f2873b0e2e 0x174c286850b07d2)) (q (w 0x27bc4ab8f350cde 0x1c0c37887470ef2 0x126c37e86ff0e02 0x20445283891d72) (w 0x227444c85fb113e 0x4c31f8869012a 0xfe44b801509c6 0x692013c1fb004d))) (q (q (w 0x4b469940958b26 0xe2419a86130163 0x219450d8aff02d6 0x33601f83d0818f) (w 0xc5454b86a71291 0x19bc093810d0f02 0x15c409b8613093e 0x7fc162858509ea)) (q (w 0x21a44528eb90712 0x57c06980810bf6 0x4c066803f002a 0x9340e18082802b) (w 0x84429403f85aa 0x227412387d88107 0x8f444a88a5019b 0x271c4b3800108d2)))) (q (q (q (w 0x182401f86c30ef2 0x844298869078a 0x7fc2578050807f 0xfc1e28051858a) (w 0xfe01088530c76 0x1cb42a28eb907c5 0x11ac36188eb0ef2 0x23dc05f850308ce)) (q (w 0x226444b88a5113e 0x1431f803f112a 0x16441398674800b 0xfe01084210642) (w 0x401f80e10009 0x8442983c510d2 0x1601088530c76 0x1344269849d0615))) (q (q (w 0x5c412a82fc807f 0x1ac08582ad0482 0x6442ac8a9717d6 0x7fc0698081009e) (w 0xb144c8821f0042 0xf1431d80e110d2 0x161178083000a 0x1de44e389670199)) (q (w 0x160038004817f 0x2292066c46707c5 0x102205fc895017e 0x33e2b2830501b6) (w 0xf6206bc2990049 0x152c10a83510942 0x350206dc2c10b26 0x33c210856f013e))))))) (q (q (q (q (q (q (w 0x1413084130d1e 0x14130409f8c76 0x38600287f6819f 0x34c0ff83710639) (w 0xb1401080bd076a 0x18ec11780cf01c2 0xae402d40bd813e 0x38a440d80d70f2a)) (q (w 0xd4c2e48b9f043e 0x229444a80590be2 0x33c0708869113e 0x1ac31d822f017a) (w 0x16e1178897013e 0x21a204fc67f04c1 0x171406d40bd817e 0x8bc041805b019e))) (q (q (w 0x159450c830480b7 0xbb42b785e68107 0x33c010830f0106 0x8bc3fb40838c76) (w 0xf9a069c005017f 0x28ec151829d072a 0x1de45a68a451456 0x151c398872f13de)) (q (w 0x1e442d8850f08e2 0x36e437881310f6 0x8bc23d88431149 0x6d431f813b01b6) (w 0x20c02d80d30372 0xbfc31d806b019e 0x1404f805b854e 0x7cc15d82148107)))) (q (q (q (w 0x9842c9863b09b6 0x16c041832b000a 0x16e0ef8826800b 0x87a041c203043d) (w 0x23c10f409f8416 0x26e13c809a811f 0xb1a06dc287043d 0x92c10f40e184f2)) (q (w 0x436106821e820f 0x87a088c285043d 0xabc10f407980f2 0x48613c82cc822b) (w 0x1e2a093c2790595 0x35c410f412d84f2 0x4ee497821e826f 0x10da0a0c2790831))) (q (q (w 0x9e43bd414384f2 0x54e13c815c8293 0x87a087c10f043d 0x9e41bd415782f2) (w 0x29e053821e82b3 0x87a09fc279027d 0x9e4097415b8c0a 0x57639e821e825f)) (q (w 0x87a0b3c223043d 0x16410f416f9a52 0x5de67a821e80b3 0x87a08fc11f043d) (w 0x5ac10f40938126 0xd601a821e82d7 0x87a0bcc259043d 0xb7410f417d98ce))))) (q (q (q (q (w 0x48e13c81228317 0x87a0c6c38d043d 0x9e45e2405d80ba 0x26604c821e8327) (w 0x87a048c091043d 0x42410f41959b96 0x65e150821e8213 0x12063c0c7043d)) (q (w 0x8bc4294005800e 0x1601080050337 0x1420cfc63b0315 0x1406781a18c76) (w 0x14069822f02a2 0x352002c0210336 0xfbc17340cf8252 0x16c41c880ae81a7))) (q (q (w 0x3561178868815f 0x4a6002801304c1 0x2064c63b0191 0x68e13a81518102) (w 0x326094863b0192 0x696002822f10f9 0x694002822f0029 0x1640d3c0bf002b)) (q (w 0x8bc45241ab81aa 0xc5c03541ad8192 0x69406a8297035a 0x6ae00382ff0356) (w 0x20043c48c211005 0x3cc12183ea835b 0x14411788a50712 0x164094863b0356)))) (q (q (q (w 0x6b40d280d5033e 0x1640cf81a5114a 0x8bc000854f08ca 0x18ec0d580d500a2) (w 0x32c693419f8252 0x127c21184c909a2 0x42a7819f013a 0x4a402c8051045e)) (q (w 0x6ac06a863b0626 0x32e002887c80b3 0x23ac0e086fd0779 0x1416a8f5300ca) (w 0xcdc0008551047a 0x354028822f0196 0x6ac07981290c76 0x2004056880880cb))) (q (q (w 0x8f406580651006 0x35431d8129045e 0x1bfa032c0590356 0xdc43e83cb017a) (w 0x15440dd81b70d42 0x8f4028822f0002 0x164032816d04c2 0x1c0d5863b000a)) (q (w 0x1960db82a480b3 0x164094816b03e5 0x15ac16740ad8c76 0x7ec00281f31436) (w 0x32402c80ad0286 0x179202cc1290626 0x34a056c1df03b2 0x7ec06240c987e6)))))) (q (q (q (q (q (w 0x7dc16d8070818b 0xd1c2ca8b3480e3 0x23a43ee40d381f6 0x50a079c357103e) (w 0xbdc05740118022 0x77c0ee8368815f 0x50e2cc81928253 0x2e42688c630275)) (q (w 0x4ee0868b21032e 0x164002806f10a1 0x8bc02c885282d7 0x43405c84d08327) (w 0x64c0d380ff1642 0x1341bc419f83f6 0x1ec04b84f9094e 0x19ac1d4404d8cba))) (q (q (w 0x9a40a784b50876 0x27042a485470bae 0x7f423d8eed039e 0x138c002854119fa) (w 0x1d7439b80330302 0x24b4026806d0402 0x147407f8bab0872 0x69414b8059034e)) (q (w 0xce0cf8193045e 0xdc3468b251381 0xcc0068123040e 0x1340fd85970b1a) (w 0x24b403682010eba 0xa5c02c80050872 0x8bc0d28bab0a3a 0x64c0d380ff033e)))) (q (q (q (w 0x8bc24588688067 0x1bf447e827b009b 0x8a41968335122e 0x134c0fe8579082e) (w 0x318204bc0ff0a82 0x21a474e804d08e6 0x48c0d5c22f000a 0xcc14b822f012e)) (q (w 0x64c0cf8089034a 0x1a841004033834e 0x25e07f806d19fa 0xce153803305fd) (w 0x42404789ad135d 0x64c084c0ff031a 0x6b60d38033033f 0x11ec1a585850355))) (q (q (w 0xa5c11788a30232 0x6b40d2819301fe 0x229208cc033034e 0x22740d5803b0032) (w 0xa5c11788691132 0x6940c982e90002 0x8bc0d681a70232 0x8bc44b82ff0066)) (q (w 0x1e54610889c8033 0xee0bb8cf68067 0x24409d807900b9 0xbb40fd84c51cb6) (w 0x2c840028055006e 0x24600c806f021a 0xa441c48673008d 0xbb402d81371012))))) (q (q (q (q (w 0x29407c8101021a 0x200c3f987f50c6e 0x4c02c88070fe2 0x312023cb21000a) (w 0x11c0c981091642 0x1400980be808f 0x34c408b8c608027 0x1f4c0af838710aa)) (q (w 0x213c00f85ab052e 0x7e02c800510a2 0x50202dc2970355 0x48c0db85bf0b4e) (w 0x8bc17480ff00b6 0x694044805b8032 0x4c0238019003e 0x153a00fc22f113e))) (q (q (w 0x2eac01f8131090e 0x20540a3874e808f 0x154048807902de 0x1e6037801f0032) (w 0x1e40ca82910591 0x2e426880eb01f2 0xcd402e806d03f6 0x140cb84c51cb6)) (q (w 0x434590801f045e 0x127c26440798326 0x153c073809d0846 0x8bc00085290a56) (w 0x1e400f813300aa 0x352048c0190326 0x417888a50066 0x62c099806f045e)))) (q (q (q (w 0xce048819300f2 0x1bf447584250785 0xc1c01b8b630fda 0x119404e8487093a) (w 0x11c09880eb0a9e 0x6402a822f000a 0x50c0d58033052e 0x1540d2829703f6)) (q (w 0xde00c801f0066 0x11e2aa80ab0aa1 0x1d4c48b8a5d0bb1 0x23f477340798dfa) (w 0x71c03482f100f2 0x32940d280d5008e 0x8bc00280370d42 0xde00c8033003e))) (q (q (w 0x1e43a3804d05f9 0x153c0eb829708ca 0x8f400087070196 0x8bc02c80510e16) (w 0x64019801f0c7e 0xce117889f006e 0x64c07f810d0755 0x15e439440378066)) (q (w 0xfc2a0849d069a 0x3fc67b84d109a6 0x7c5cf80290326 0x2572014c0330032) (w 0x3fc2c68851052e 0x1544324846507fa 0x140dd81630aaa 0x6400f803300b2))))))))) (q (q (q (q (q (q (q (w 0x26c496401f806e 0x134415e800d01b2 0xa400f819301fe 0x641178b9f006e) (w 0x16c0d240198066 0xcc00c819f0326 0x66003822f113e 0x96c19d81af01e5)) (q (w 0xc0c1d381bd029e 0x5c00283570312 0x26404a401f80b2 0xa600c8593000a) (w 0x6402c80c7109d 0x164c04c802902d6 0x16e410a40298032 0x164c5e185c3077e))) (q (q (w 0x3ac4c287948067 0xd6c248833509a2 0x8bc046854f1436 0x540c980330052) (w 0xde0d280190026 0xdc26f80870205 0x1fdc00c8013002a 0xa943774013845e)) (q (w 0x14009818901be 0x19400c40138032 0x7c01440158026 0x224009801900ca) (w 0xf541168d2a806f 0x164c2e28a1b06aa 0xfe00c8089000a 0x3a140188e9717e1)))) (q (q (q (w 0x24140208215020a 0x164c5d58209030e 0x3fc67b8541024a 0x8bc09180190012) (w 0xfc044801900ca 0xfc28e80370026 0x1c01440378026 0x2c443240298112)) (q (w 0x184c1aa83d5045a 0xe1c50d8aff066a 0x14428884f0fa6 0xfe00c859300b2) (w 0x5040c2800d0135 0x3fc1178005039e 0xcc1ad84d0809b 0x2414013805680b7))) (q (q (w 0xfc00c859301fe 0x9e0098089006e 0x3fc013805b0099 0x224009803f0a3a) (w 0x9e01480370032 0x7c2a880330119 0x2240138189002e 0x5e009801900b2)) (q (w 0xec047809f02f9 0x171400b823e804f 0xe2405440298032 0x8bc43488a3114a) (w 0xbb411781a5112e 0xa400c85c5002e 0x47200ac0150067 0x228c3ec80bd0dfe))))) (q (q (q (q (w 0x8fc18080d5045e 0xbb400a81a50066 0x1c00c85c5002e 0x5c1b08018802b) (w 0x16401383788067 0x6471f81930026 0x5c07f8179031a 0x2b2013c0130326)) (q (w 0x5400c80d311d2 0x5a201bc0130326 0x41401880e9132a 0x7cc29880e104da) (w 0x1411880ff0002 0x5400b83d70066 0x9c09180370032 0xa40c98013045e))) (q (q (w 0xcc0aa88a4804f 0x7c0d28029004e 0x54009822f000a 0xfc437240058032) (w 0x2764192821508ae 0x540c9800507ae 0x2b34002c019002e 0x561cb80048027)) (q (w 0x1200bc3a10009 0x4f40024019873e 0x9e09c8004803f 0x12014c1350009) (w 0x197c00240318256 0xde1bb80048067 0x1201dc6650009 0xb8c002403f8552)))) (q (q (q (w 0x15e0428004809b 0x1202cc1070009 0xe64002405b873a 0x1a6170800480cb) (w 0x1203cc36d0009 0xe9400240858492 0x2261d18004810f 0x12046c4ad0009)) (q (w 0x310c002408f825a 0x25614480048123 0x1204cc2eb0009 0x2cc00240a59902) (w 0x2ae6f480048153 0x12058ceab0009 0x3bfc00240b39d6e 0x2f607180048173))) (q (q (w 0x1201cc0390009 0x2d4400240bf88de 0x31e0a48004818b 0x12065c1530009) (w 0x178c00240d392f6 0x3666f1800481ab 0x12070c2570009 0x394002406380c6)) (q (w 0x3960ab800481c7 0x12073c1590009 0x4fc00240a7814e 0x3ce0d4800481d3) (w 0x1200dc01b0009 0x3bc002410182b6 0x116022800481df 0x12030c0610009)))))) (q (q (q (q (q (w 0x4bc00241038bee 0xb60168004820b 0x12083c15d0009 0xffc002402f805e) (w 0x45e19880048213 0x1208cc3e10009 0x47c002411d8506 0x48e0b28004823f)) (q (w 0x12092c1f90009 0xd400240938126 0x4ae5608004806b 0x12096c3290009) (w 0x2dc002400b8016 0x160458004816f 0x20e1a7808301dd 0x15c08884c501a1))) (q (q (w 0xaf4268408b8106 0x19603280988223 0x266072808905a1 0x39608a82d90151) (w 0x41c06d809f0255 0x18dc049409f81ca 0x3962d581008127 0x6604480190361)) (q (w 0x2b1c11a861b159d 0x1a3a083c10d1642 0x3945908107025a 0x1b94054810e820f) (w 0x43402b805903f6 0x25f202bc0e5020e 0x40407280570126 0x166019863480af)))) (q (q (q (w 0x2042049c22f07a1 0x24c08040e58c76 0x58408881cc8203 0x27c03c816704da) (w 0x8408f8333022e 0x7ec13e80d90d1e 0x17404580d501b6 0x15c08680ef0692)) (q (w 0x253203cc1011642 0x2640598055029a 0x11401b83810112 0x1bc010807901d6) (w 0x20c06d829100da 0x3bc1a4805d0116 0x4045908057021a 0x2d84023847a808b))) (q (q (w 0xccc04f8167038e 0x16cc4f080eb023e 0x37c1e6870113de 0x7ec13e858d008a) (w 0x1bc010805901aa 0x36c148806d066a 0x3bc1a4805d0116 0x29c590810d00ae)) (q (w 0x169c37d40458202 0x662023c06d02e6 0xc402386ef00aa 0xa4419a806f0042) (w 0x124085808b01b6 0xd24590805d008a 0x404086805701de 0x47c06c81448063))))) (q (q (q (q (w 0xc406f81730d5a 0x84022810b0092 0xa44036833500de 0xd2402e808b01b6) (w 0x404086805701de 0x12cc10a40319642 0x17404580db0062 0x43404180ef0692)) (q (w 0xd459080570202 0xd601d84f88063 0x38a200ac01509c9 0x79a022c21d0172) (w 0x112023c74303c2 0x78c01c4045824a 0x21f201cc0f91352 0x12f434340498042))) (q (q (w 0xcc26684b90bf2 0x2c04380c280af 0x32403d881b031e 0x1962002c033000a) (w 0x15c0b98575066a 0x38a405e80870216 0x4c5d88f111036 0x2f5414b8039000a)) (q (w 0x2e01881fb0286 0x1601881050009 0x72c2828adf0045 0x21c05f80570fb2) (w 0x206c71480bd0086 0x225c0108bb11e22 0x2f540a18005112a 0x8e04981fb0062)))) (q (q (q (w 0x3e40478f410181 0xdfc07681748073 0x245c17b8341008e 0x1c1436589ef0936) (w 0xe401187370e62 0x1cc03a8005112a 0x1ee4005806d194a 0xcc0a188991032)) (q (w 0x7ec5ea863f0092 0x169401880930026 0x2bc3524005913e 0x19b2005c2971382) (w 0x119c00186170a16 0x165c20085d30016 0x7439b875d0f02 0x84420385de8007))) (q (q (w 0xd402980f28017 0x17b433684fd1e36 0x3a440d80b10246 0x4e44e88a50076) (w 0xe4c2f7811b09cd 0x3a3c2c083d316ca 0x1ee40058013112a 0x165c200858d08ce)) (q (w 0x1cdc3a6875d0f02 0x1d40398bd50e4e 0x226444b8f310006 0x21f402f889d0626) (w 0x18fc40c88a50042 0x16045aa8b648007 0x1d5411c877900c6 0xe4419a80af033a))))))) (q (q (q (q (q (q (w 0x126c48b838f075a 0xc4c00187051316 0x206444c8bd50c7e 0x8402f887d114a) (w 0x24c44e88970062 0xe44f85a5000a 0x2a407380171c51 0x153a002c033005e)) (q (w 0x1b8c232858d07fa 0x1541d6400b8b46 0x1c141fd849b0f2a 0x2274798800b0eba) (w 0x226440c88a510fa 0xc40108bd5000a 0x227c2d280930006 0x5c29940038fee))) (q (q (w 0x7ec069807e800b 0xe2d280030126 0xa005c323006d 0x242001c007045e) (w 0x5e5cf80138c76 0xe400ecbb119ed 0x1a3c1e88bd501c6 0x8e01980030062)) (q (w 0x217c42e850f089d 0x215c42887d310ca 0xc01880090c76 0x3dc072402f8046) (w 0xc018809b030e 0x9406788548067 0x217c3c7885d0286 0x73c31d885710ca)))) (q (q (q (w 0x40c029804b0306 0xd600681fb0d42 0x1e3c42e802510a9 0x18ec42b886510be) (w 0xc01980350076 0xbc01886a10046 0xc00b8003173e 0x25c14b80668047)) (q (w 0x9603680ff0402 0x2240308c59113d 0x1d740e780ab001e 0x9409086a108f6) (w 0x33dc03b804b0082 0x2f54496811d0282 0xcd4352811c804b 0x24b419681fd00da))) (q (q (w 0x1a403380f51352 0xc0188b9f004a 0x7400140258046 0x9400ec0270052) (w 0x8e11780030046 0x8a012c5370005 0x3742d28023800e 0x3ec5c440238046)) (q (w 0xbe0138029081e 0x7ec008c0110061 0x340201ac5ab0046 0x196201bc00301fa) (w 0x12c0e780190016 0x33f45ea85e50b26 0x604496831306f2 0x17a410a400b81fe))))) (q (q (q (q (w 0x1c404d82670b26 0x2c00680690056 0x24b407f80230062 0x34c0fd85a50006) (w 0x3402005c023006a 0xc01a800b01f6 0x442d5400b845e 0xc00e800a8023)) (q (w 0x54068400b806a 0x28200cce11024e 0x840dc81830c76 0x660428018803b) (w 0x8e01081f500c9 0x8c0938015001d 0xcc2d58e110032 0xc0188021003a))) (q (q (w 0x7ec01080110016 0x6e404d40118016 0x3407b80a5030e 0x2c00180310022) (w 0x840094011806e 0x2e00180110016 0xa008c1b90f39 0x2e117800b173e)) (q (w 0x12a2009c09b030d 0x4a00ac3fd1aca 0x3405280f70376 0x38c5ea85a4801b) (w 0x4e00680ff135e 0x5415e857501b1 0x3fc26884d306b6 0x4c2d2892d19fa)))) (q (q (q (w 0xc00583d1001a 0x3601b822f0062 0x6ec00b830319ed 0x3401480270016) (w 0x9c40d40138006 0xa415e8ae30052 0x2c001800d003e 0xa401380ac8017)) (q (w 0x4c001800d0016 0x5410885e4802b 0x7ec00980930016 0x2c01785aa8017) (w 0x5a005c003001a 0x2c001800d004a 0x1ee419b88528007 0x3600180808017))) (q (q (w 0x4e00181a31311 0x16140bf80e117f5 0xf8c7474015807e 0x42c23380150b02) (w 0x255c0b88a450ba6 0x1c0c475877913de 0x2c4437e86ff0e02 0xc405b805f1e62)) (q (w 0x226443e86ef0006 0x3c444e88a5112e 0x5642986390f72 0x7cc2c982c306a9) (w 0x3c44c28795002a 0x1ee442989890016 0x4c001887d0062 0x108c0c840138fee)))))) (q (q (q (q (q (w 0x153c04e848d090e 0x1444c280010f2a 0x214c4c4800b05aa 0xc4001803f10fa) (w 0xdcc200400b8026 0x11941798673016e 0x8f400088090a9e 0xc4001899d00a2)) (q (w 0x1c3f887a9066e 0x6c009800b0fea 0xc04a400b8006 0x1dc03e80ca8027) (w 0x8b405d80b502f6 0x166c17885830466 0x79422884490fda 0x1a1c1398aa70702))) (q (q (w 0x3419c80010b5e 0x1c01f8421000a 0xc400180b7052e 0x2478d820e800b) (w 0x1de44f78a4519c2 0x227458886ff0e02 0x225c3dc8853114a 0xa5c003800b000a)) (q (w 0xc443e8003016e 0x684004c0131312 0x9840af400d90a6 0x34005816d0006) (w 0x22ac20e8d92801b 0x194452286130fc2 0x2d844f7858d114a 0x2c4423281b70e02)))) (q (q (q (w 0xcdc2a78551052e 0xc401e8001016e 0x21f400480050006 0x214c003800d0016) (w 0x164c48003012a 0xa40ec802d18b5 0x46407f80c7011a 0xc026803f0062)) (q (w 0x20aa002c0050016 0x160018005007e 0x2600181510b21 0x2e002805b078a) (w 0xc407481ff1a4d 0x3600280210006 0x13745c687790199 0x28c34a81130d86))) (q (q (w 0x1e5402281bf0fb2 0xc444a858101ae 0x2264078863f0006 0x1444b800d114a) (w 0x272a006c00b113a 0x1f640e280a31db2 0x153c234855108ca 0xc40288001112a)) (q (w 0xfc34785c5113e 0x3cc444f800d0006 0x1434785c50016 0x214c3dc8003007e) (w 0x600280210fee 0x8bc00083c50009 0x7fc54b81908003 0x2e001803f009e))))) (q (q (q (w 0x1a3c2e5805b0011 0x2a004c003007e 0x214011400b803e 0x38445cf80cb001e) (w 0xc08485c90062 0x206c0088ce0801b 0x139c3cb400f8a8e 0x135452284990532)) (q (w 0x4407e840708f6 0x22945b286130252 0x1cbc39089ef0ef2 0xa4007872d0e62) (w 0xc4006810b004e 0x2dc34785cb00d6 0x31400589f3012a 0x225c0048003007e))) (q (q (w 0xc01f868f0b96 0x5b413080050002 0x2c0a540098002 0x14001803f1056) (w 0x40b6800904c2 0x14010819a8003 0x70002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h59 h76 h95 h97 h107 h108 h111 h115 h117 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2546959 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3976 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z941 u51 51),(R u107 Z1781 107),Z2955⟩,⟨⟨Z333,Z4070,Z333,Z333⟩,(R (R Z1155 u31 31) u55 55),Z2046,Z3222⟩,⟨(R u107 Z558 107),(R u82 Z1316 82),Z2331,Z3617⟩,⟨(R (R Z773 u95 95) u111 111),Z1500,(R u115 Z2639 115),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z984 18),Z1860,Z2994⟩,⟨⟨Z353,(R Z4111 u39 39),Z353,Z353⟩,Z1200,(R u107 Z2094 107),Z3331⟩,⟨Z634,(R Z1362 u31 31),Z2364,Z3733⟩,⟨Z789,Z1533,Z2693,Z3915⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4026,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1038,(R u98 Z1936 98),(R u59 Z3073 59)⟩,⟨⟨(R u1 Z414 1),(R Z4144 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1226,(R u98 Z2152 98),Z3460⟩,⟨Z664,Z1411,Z2446,Z3794⟩,⟨Z818,Z1552,(R Z2802 u117 117),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z282,Z4047,Z282,Z282⟩,(R u18 Z1095 18),(R Z2009 u111 111),(R u127 Z3162 127)⟩,⟨⟨Z472,Z4166,Z472,Z472⟩,Z1273,(R Z2247 u43 43),Z3540⟩,⟨Z718,Z1455,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u18 Z887 18),(R u34 (R u1 Z1668 1) 34),(R Z2906 u128 128),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u115 Z952 115),(R u34 Z1810 34),(R Z2959 u123 123)⟩,⟨⟨Z340,Z4076,Z340,Z340⟩,Z1178,Z2053,(R Z3227 u128 128)⟩,⟨Z588,(R u82 Z1325 82),Z2339,Z3632⟩,⟨Z777,Z1504,(R (R u115 Z2645 115) u123 123),Z3897⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4011,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),Z1882,Z3003⟩,⟨⟨Z387,Z4126,Z387,Z387⟩,Z1211,(R u107 Z2106 107),Z3341⟩,⟨Z648,Z1381,Z2369,Z3745⟩,⟨Z793,Z1538,(R (R Z2722 u55 55) u61 61),(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,(R u98 Z1943 98),(R u59 Z3080 59)⟩,⟨⟨(R u1 Z426 1),Z4148,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1230,(R Z2166 u108 108),Z3465⟩,⟨Z668,Z1424,(R (R Z2460 u47 47) u64 64),Z3803⟩,⟨(R Z825 u76 76),(R (R Z1629 u31 31) u64 64),(R u127 Z2841 127),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4053 u39 39),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1109 82),Z2026,Z3177⟩,⟨(R (R Z509 u66 66) u76 76),Z1282,(R (R Z2300 u47 47) u61 61),Z3559⟩,⟨Z722,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3855⟩,⟨(R u82 Z901 82),(R u34 Z1723 34),(R Z2911 u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z963 115),(R u98 Z1826 98),(R Z2964 u123 123)⟩,⟨⟨Z344,Z4097,Z344,Z344⟩,Z1182,Z2057,Z3317⟩,⟨Z621,Z1337,Z2354,Z3639⟩,⟨Z781,Z1515,(R Z2671 u51 51),Z3902⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4016,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1009 82),(R (R Z1901 u97 97) u117 117),Z3015⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,Z1215,(R u34 Z2125 34),Z3395⟩,⟨Z653,(R (R Z1392 u95 95) u123 123),Z2375,Z3761⟩,⟨Z797,Z1542,Z2755,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1074 u117 117),(R u98 Z1950 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4158 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1234,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3493⟩,⟨Z694,Z1433,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3823⟩,⟨(R u18 (R u1 Z833 1) 18),Z1643,Z2859,Z3943⟩⟩,⟨⟨⟨Z308,Z4058,Z308,Z308⟩,(R u82 Z1119 82),Z2031,(R (R Z3200 u61 61) u64 64)⟩,⟨Z518,(R u18 Z1290 18),Z2319,Z3589⟩,⟨(R (R Z747 u31 31) u47 47),Z1490,(R u115 Z2623 115),Z3861⟩,⟨(R u82 Z907 82),(R u98 Z1737 98),(R u59 Z2916 59),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3993 u39 39),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u98 Z1838 98),Z2972⟩,⟨⟨Z348,(R Z4106 u39 39),Z348,Z348⟩,Z1192,Z2064,Z3323⟩,⟨Z630,(R u59 Z1351 59),Z2359,Z3697⟩,⟨Z785,Z1528,(R u115 Z2681 115),Z3909⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1023,(R u34 Z1918 34),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,Z1222,(R u34 Z2132 34),Z3434⟩,⟨Z658,Z1401,Z2379,Z3767⟩,⟨Z811,Z1548,Z2794,(R (R Z3928 u39 39) u76 76)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4042,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1082 18),Z2003,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,Z2236,Z3500⟩,⟨Z705,(R Z1444 u76 76),Z2488,Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1655 u95 95) u128 128),(R (R Z2884 u55 55) u64 64),(R Z3949 u39 39)⟩⟩,⟨⟨⟨Z329,Z4063,Z329,Z329⟩,Z1129,Z2042,Z3212⟩,⟨(R u107 Z554 107),(R u18 Z1302 18),(R Z2326 u111 111),Z3596⟩,⟨Z751,(R Z1495 u95 95),(R u115 Z2630 115),Z3874⟩,⟨(R u82 Z914 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2944,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3977,(R u1 Z11 1),(R u1 Z11 1)⟩,Z948,(R u115 (R u107 Z1789 107) 115),Z2956⟩,⟨⟨Z334,Z4072,Z334,Z334⟩,Z1161,Z2047,(R Z3224 u128 128)⟩,⟨(R Z559 u76 76),(R u82 Z1319 82),Z2332,Z3618⟩,⟨(R (R Z774 u95 95) u111 111),Z1501,(R (R u115 Z2641 115) u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4008 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),Z1872,Z2995⟩,⟨⟨Z377,(R Z4112 u39 39),Z377,Z377⟩,Z1201,Z2096,Z3335⟩,⟨Z645,Z1369,Z2365,Z3735⟩,⟨Z790,Z1534,Z2699,Z3916⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4027,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1043,(R u98 Z1937 98),(R u59 Z3074 59)⟩,⟨⟨(R u1 Z417 1),Z4145,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,(R u98 Z2160 98),Z3462⟩,⟨Z665,Z1412,(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨Z819,Z1606,(R Z2804 u117 117),(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,(R u82 Z1103 82),(R Z2010 u111 111),(R u127 Z3163 127)⟩,⟨⟨Z491,Z4167,Z491,Z491⟩,Z1274,Z2276,Z3542⟩,⟨Z719,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u18 Z890 18),(R u34 (R u1 Z1669 1) 34),(R Z2907 u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,Z960,(R u34 Z1811 34),(R Z2960 u123 123)⟩,⟨⟨Z341,Z4077,Z341,Z341⟩,(R Z1179 u95 95),Z2054,(R Z3229 u128 128)⟩,⟨Z618,(R u82 Z1328 82),Z2341,Z3633⟩,⟨Z778,Z1509,(R (R u115 Z2646 115) u123 123),Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z1887,Z3004⟩,⟨⟨Z388,(R Z4128 u117 117),Z388,Z388⟩,Z1212,Z2109,Z3357⟩,⟨Z650,(R (R Z1389 u95 95) u123 123),Z2370,Z3756⟩,⟨Z794,Z1539,(R (R Z2724 u55 55) u61 61),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1063,(R u98 Z1944 98),(R u59 Z3081 59)⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1231,(R u107 Z2211 107),Z3467⟩,⟨Z669,Z1425,(R Z2461 u64 64),Z3806⟩,⟨(R Z826 u76 76),(R (R Z1630 u31 31) u64 64),(R u127 (R u115 Z2849 115) 127),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4055,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),Z2028,Z3197⟩,⟨Z512,Z1285,(R (R Z2302 u47 47) u61 61),Z3560⟩,⟨Z723,Z1479,(R u98 (R u82 Z2586 82) 98),Z3856⟩,⟨(R u82 Z902 82),(R u34 (R Z1729 u2 2) 34),Z2912,Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3985,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z964,(R u98 Z1828 98),Z2965⟩,⟨⟨Z345,Z4099,Z345,Z345⟩,Z1189,Z2059,Z3318⟩,⟨Z622,Z1341,Z2356,Z3641⟩,⟨Z782,Z1516,(R u115 Z2678 115),Z3903⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4017,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u82 Z1010 82),(R (R Z1903 u97 97) u117 117),Z3016⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,Z1216,(R u34 Z2126 34),Z3397⟩,⟨Z654,(R (R Z1393 u95 95) u123 123),Z2376,Z3762⟩,⟨Z805,Z1545,Z2756,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4038 u39 39),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,Z1990,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4159 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3495⟩,⟨Z695,Z1438,(R (R Z2485 u111 111) u128 128),Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),Z1644,(R (R Z2880 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨Z314,(R Z4060 u117 117),Z314,Z314⟩,(R u82 Z1120 82),Z2039,(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z536 u43 43),(R u18 Z1293 18),(R Z2323 u111 111),Z3591⟩,⟨(R (R Z748 u31 31) u47 47),Z1492,(R u115 Z2624 115),Z3866⟩,⟨(R u82 Z909 82),(R u98 Z1739 98),Z2922,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3994 u39 39),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),(R u98 Z1841 98),Z2978⟩,⟨⟨Z349,(R Z4107 u39 39),Z349,Z349⟩,Z1197,(R Z2088 u43 43),Z3325⟩,⟨Z631,Z1355,Z2361,Z3703⟩,⟨Z786,Z1529,(R u115 Z2682 115),Z3911⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4022 u39 39),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1025,(R u34 Z1922 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,Z1223,(R u34 Z2137 34),Z3452⟩,⟨Z659,Z1404,Z2380,Z3773⟩,⟨Z812,Z1549,Z2795,(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z275,Z4043,Z275,Z275⟩,(R u18 Z1087 18),(R Z2005 u111 111),(R u127 Z3151 127)⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1264,Z2240,Z3505⟩,⟨Z707,(R Z1445 u76 76),(R Z2512 u51 51),Z3831⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1656 u95 95) u128 128),Z2897,Z3951⟩⟩,⟨⟨⟨Z330,Z4064,Z330,Z330⟩,(R (R Z1151 u31 31) u55 55),Z2043,Z3213⟩,⟨Z555,(R u18 Z1303 18),(R Z2328 u111 111),Z3613⟩,⟨Z752,(R Z1496 u95 95),(R u115 Z2632 115),Z3875⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z1777 107),Z2945,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3978,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u115 Z950 115),(R u107 Z1790 107),Z2957⟩,⟨⟨Z335,(R Z4074 u117 117),Z335,Z335⟩,Z1167,Z2051,(R Z3225 u128 128)⟩,⟨Z574,(R u82 Z1322 82),Z2333,Z3619⟩,⟨(R (R Z775 u95 95) u111 111),Z1502,(R (R u115 Z2642 115) u123 123),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4009,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R Z1874 u39 39),Z2997⟩,⟨⟨Z378,(R Z4113 u39 39),Z378,Z378⟩,Z1202,(R u107 Z2102 107),Z3337⟩,⟨Z646,Z1370,Z2367,Z3739⟩,⟨Z791,Z1535,Z2710,Z3917⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4029 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1051,(R u98 Z1938 98),(R u59 Z3075 59)⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1228,(R u98 Z2161 98),Z3463⟩,⟨Z666,Z1413,(R (R Z2458 u47 47) u64 64),Z3800⟩,⟨Z823,(R Z1627 u31 31),(R u127 (R u115 Z2837 115) 127),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z288,Z4049,Z288,Z288⟩,(R u82 Z1107 82),Z2011,(R u127 Z3166 127)⟩,⟨Z504,Z1277,(R (R Z2297 u47 47) u61 61),Z3543⟩,⟨Z720,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3852⟩,⟨(R u18 Z891 18),(R u34 Z1719 34),(R Z2909 u128 128),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u115 Z961 115),(R u34 Z1813 34),(R Z2961 u123 123)⟩,⟨⟨Z342,Z4078,Z342,Z342⟩,(R Z1180 u95 95),Z2055,(R u127 Z3254 127)⟩,⟨Z619,(R u82 Z1329 82),Z2343,Z3635⟩,⟨Z779,Z1510,Z2647,Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),Z1893,Z3007⟩,⟨⟨Z389,Z4129,Z389,Z389⟩,Z1213,(R Z2115 u97 97),Z3375⟩,⟨Z651,(R (R Z1390 u95 95) u123 123),Z2371,Z3758⟩,⟨Z795,Z1540,(R (R Z2726 u55 55) u61 61),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4033,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1071 u117 117),(R u98 Z1948 98),(R Z3097 u64 64)⟩,⟨⟨(R u65 Z437 65),Z4150,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1232,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3488⟩,⟨Z670,Z1427,Z2476,Z3809⟩,⟨(R Z828 u76 76),(R (R Z1631 u31 31) u64 64),(R u127 (R u115 Z2850 115) 127),Z3940⟩⟩,⟨⟨⟨Z300,Z4056,Z300,Z300⟩,(R u82 Z1114 82),Z2029,(R (R Z3198 u61 61) u64 64)⟩,⟨Z513,Z1286,Z2307,Z3561⟩,⟨Z724,Z1480,(R u98 (R u82 Z2587 82) 98),Z3857⟩,⟨(R u82 Z903 82),(R u98 Z1735 98),(R u59 Z2914 59),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3986,(R u1 Z90 1),(R u1 Z90 1)⟩,Z970,(R u98 Z1829 98),Z2966⟩,⟨⟨Z346,(R Z4104 u39 39),Z346,Z346⟩,Z1190,Z2060,Z3319⟩,⟨Z625,(R u59 Z1345 59),Z2357,Z3661⟩,⟨Z783,Z1519,(R u115 Z2679 115),(R Z3906 u39 39)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4018,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1011 82),Z1905,Z3017⟩,⟨⟨Z402,Z4134,Z402,Z402⟩,Z1217,(R u34 Z2128 34),Z3399⟩,⟨Z656,Z1394,Z2377,Z3763⟩,⟨Z806,Z1546,Z2776,(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z244,Z4040,Z244,Z244⟩,(R u18 Z1077 18),Z1996,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4160 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1254,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3496⟩,⟨Z700,(R Z1441 u76 76),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3827⟩,⟨(R u18 (R u1 Z838 1) 18),Z1649,(R (R Z2881 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨Z317,Z4061,Z317,Z317⟩,(R u82 Z1121 82),Z2040,Z3209⟩,⟨Z550,(R u18 Z1297 18),(R Z2324 u111 111),Z3594⟩,⟨(R (R Z749 u31 31) u47 47),Z1493,(R u115 Z2626 115),Z3868⟩,⟨(R u82 Z910 82),(R u98 Z1740 98),(R u59 Z2927 59),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),(R Z1850 u108 108),Z2989⟩,⟨⟨Z350,(R (R Z4109 u39 39) u117 117),Z350,Z350⟩,Z1198,(R u107 Z2091 107),Z3327⟩,⟨Z632,(R u59 Z1356 59),Z2362,Z3726⟩,⟨Z787,Z1530,Z2690,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1027,(R u34 Z1924 34),(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,Z1224,(R u98 Z2148 98),Z3456⟩,⟨Z660,Z1406,Z2381,Z3774⟩,⟨Z813,Z1550,Z2799,(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z276,(R Z4045 u117 117),Z276,Z276⟩,(R u18 Z1088 18),(R Z2006 u111 111),(R u127 Z3153 127)⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,Z1265,Z2241,Z3536⟩,⟨Z711,(R Z1446 u76 76),(R (R Z2539 u97 97) u117 117),Z3832⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1657 u95 95) u128 128),Z2901,Z3952⟩⟩,⟨⟨⟨Z331,(R Z4067 u39 39),Z331,Z331⟩,(R (R Z1153 u31 31) u55 55),Z2044,Z3220⟩,⟨(R u107 Z556 107),(R u18 Z1306 18),Z2329,Z3614⟩,⟨Z755,(R Z1497 u95 95),(R u115 Z2633 115),Z3877⟩,⟨Z917,(R u115 Z1778 115),Z2946,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3979,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,(R u115 (R u107 Z1792 107) 115),Z2958⟩,⟨⟨Z336,Z4075,Z336,Z336⟩,(R Z1177 u95 95),Z2052,(R Z3226 u128 128)⟩,⟨Z575,(R u82 Z1323 82),Z2335,Z3620⟩,⟨(R (R Z776 u95 95) u111 111),Z1503,(R (R u115 Z2644 115) u123 123),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4010,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),Z1880,Z2998⟩,⟨⟨Z384,Z4124,Z384,Z384⟩,Z1210,(R u107 Z2103 107),Z3339⟩,⟨Z647,Z1375,Z2368,Z3741⟩,⟨Z792,Z1536,(R (R Z2721 u55 55) u61 61),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1052,(R u98 Z1942 98),(R u59 Z3079 59)⟩,⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1229,(R u98 Z2163 98),Z3464⟩,⟨Z667,Z1421,(R (R Z2459 u47 47) u64 64),Z3801⟩,⟨(R Z824 u76 76),(R (R Z1628 u31 31) u64 64),(R u127 Z2840 127),(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z293,Z4050,Z293,Z293⟩,(R u82 Z1108 82),Z2025,(R Z3175 u117 117)⟩,⟨(R (R Z506 u66 66) u76 76),Z1280,(R (R Z2299 u47 47) u61 61),Z3553⟩,⟨Z721,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1720 34),(R Z2910 u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u115 Z962 115),(R u34 Z1814 34),(R Z2962 u123 123)⟩,⟨⟨Z343,(R Z4079 u39 39),Z343,Z343⟩,(R Z1181 u95 95),Z2056,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z620,(R u82 Z1332 82),Z2345,Z3637⟩,⟨Z780,Z1513,Z2665,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),(R (R Z1899 u97 97) u117 117),Z3013⟩,⟨⟨Z399,Z4130,Z399,Z399⟩,Z1214,Z2117,Z3380⟩,⟨Z652,(R Z1391 u123 123),Z2374,Z3759⟩,⟨Z796,Z1541,Z2753,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1072 u117 117),(R u98 Z1949 98),Z3112⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1233,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3489⟩,⟨Z671,Z1429,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3814⟩,⟨(R Z829 u76 76),(R Z1632 u64 64),(R u127 Z2852 127),Z3942⟩⟩,⟨⟨⟨Z305,Z4057,Z305,Z305⟩,(R u82 Z1115 82),Z2030,(R (R Z3199 u61 61) u64 64)⟩,⟨Z517,Z1288,Z2309,Z3572⟩,⟨Z735,Z1482,(R u115 Z2621 115),Z3860⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),(R u59 Z2915 59),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3988,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z971 18),(R u98 Z1837 98),Z2971⟩,⟨⟨Z347,(R Z4105 u39 39),Z347,Z347⟩,Z1191,Z2063,Z3321⟩,⟨Z628,(R u59 Z1350 59),Z2358,Z3665⟩,⟨Z784,Z1527,(R u115 Z2680 115),Z3908⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4019,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z403,(R Z4136 u117 117),Z403,Z403⟩,Z1218,(R u34 Z2131 34),Z3424⟩,⟨Z657,Z1400,Z2378,Z3764⟩,⟨Z807,Z1547,Z2793,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z247,Z4041,Z247,Z247⟩,(R u18 Z1081 18),Z1997,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u65 Z449 65),(R Z4161 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1259,Z2235,Z3498⟩,⟨Z701,(R Z1443 u76 76),(R (R Z2487 u108 108) u128 128),Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1654 u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z3946⟩⟩,⟨⟨⟨Z328,Z4062,Z328,Z328⟩,Z1126,Z2041,Z3211⟩,⟨(R u107 Z551 107),(R u18 Z1299 18),(R Z2325 u111 111),Z3595⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1494 u95 95),(R u115 Z2627 115),Z3873⟩,⟨(R u82 Z912 82),(R u98 Z1742 98),Z2943,(R Z3969 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4000,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z983 18),Z1852,Z2992⟩,⟨⟨Z351,(R Z4110 u39 39),Z351,Z351⟩,Z1199,(R u107 Z2093 107),Z3328⟩,⟨Z633,(R u59 Z1357 59),Z2363,Z3729⟩,⟨Z788,Z1532,Z2691,Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4025,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1032,(R u98 Z1932 98),Z3071⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,(R u98 Z2151 98),Z3458⟩,⟨Z663,Z1407,Z2435,Z3793⟩,⟨Z817,Z1551,(R Z2800 u117 117),(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z281,Z4046,Z281,Z281⟩,(R u18 Z1094 18),(R Z2008 u111 111),(R u127 Z3154 127)⟩,⟨⟨Z460,Z4165,Z460,Z460⟩,Z1268,Z2242,Z3538⟩,⟨Z713,Z1447,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),Z2904,Z3954⟩⟩,⟨⟨⟨Z332,Z4069,Z332,Z332⟩,(R (R Z1154 u31 31) u55 55),Z2045,Z3221⟩,⟨(R u107 Z557 107),(R u18 Z1308 18),Z2330,Z3615⟩,⟨Z761,(R Z1499 u95 95),(R u115 Z2636 115),Z3878⟩,⟨Z922,(R u115 (R u107 Z1780 107) 115),Z2948,Z3974⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
